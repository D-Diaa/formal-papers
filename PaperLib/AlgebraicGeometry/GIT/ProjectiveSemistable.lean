module

public import PaperLib.AlgebraicGeometry.Stability.HilbertMumford

/-!
# Projective Semistable Loci, Graded Group Actions, and the Binary Quadric Discriminant

Given an `ℕ`-graded commutative ring `𝒜` with underlying ring `A` and `F : Finset A`, this module
defines the projective semistable open locus `U^{\mathrm{ss}}_F = ⨆ f ∈ F, D₊(f)` in `Proj 𝒜`, its
open immersion, and the complementary Zariski-closed projective nullcone `N_F = V₊(F)`. Building
directly on `FixedPoints.subring`, `TauCeti.AffineInvariantQuotient`, and the graded action
infrastructure in `PaperLib.AlgebraicGeometry.Stability.HilbertMumford`, we establish:

1. **Graded group actions, semi-invariants, and affine chart quotients**:
   `Proj.IsUnitSemiInvariant`, bridges `Proj.semistableOpen_le_gitSemistableOpens` and
   `Proj.semistableOpen_eq_gitSemistableOpens_of_le_radical`, functoriality and semi-invariant
   pullback invariance for `gradedActionHom` and `projActionIso`, induced monoid actions
   `Proj.awayMulSemiringAction` on `HomogeneousLocalization.Away 𝒜 f`, and `G`-invariant chart
   projections via `TauCeti.AffineInvariantQuotient.projection`.
2. **Coordinate projective space `ℙⁿ_R` (`AlgebraicGeometry`)**: `MvProjSpace`, `mvProjToSpec`,
   diagonal unit scaling `mvDiagScaleGradedHom` / `mvProjDiagMap` / `mvProjDiagIso` over `Spec R`,
   and `k`-th coordinate-vertex sections `mvProjVertexSection` with quadratic basic-open pullback
   dichotomy `mvProjVertexSection_preimage_quadricBasicOpen`.
3. **Homogeneous ray points and binary quadric discriminant (`AlgebraicGeometry`)**:
   `mvProjRayPoint`, `mvProjRayPoint_mem_basicOpen_iff`, `rayCoordSupport`,
   `binaryQuadricDiscriminant`, `binaryQuadricSemistableOpen`, and the `[0 : 1 : 0]`, `[1 : 0 : 0]`,
   and `[1 : 0 : 1]` (`(2 : K) ≠ 0`) witnesses on `ℙ²_K`.

## Main declarations

- `AlgebraicGeometry.Proj.semistableOpen`, `AlgebraicGeometry.Proj.semistableSubscheme`,
  `AlgebraicGeometry.Proj.semistableInclusion`, `AlgebraicGeometry.Proj.nullcone`,
  `AlgebraicGeometry.Proj.isClosed_nullcone`,
  `AlgebraicGeometry.Proj.nullcone_eq_compl_semistableOpen`,
  `AlgebraicGeometry.Proj.semistableOpen_le_gitSemistableOpens`,
  `AlgebraicGeometry.Proj.semistableOpen_eq_gitSemistableOpens_of_le_radical`.
- `AlgebraicGeometry.Proj.IsUnitSemiInvariant`, `AlgebraicGeometry.gradedActionHom_one`,
  `AlgebraicGeometry.gradedActionHom_mul`, `AlgebraicGeometry.projActionIso_one`,
  `AlgebraicGeometry.projActionIso_mul`, `AlgebraicGeometry.projActionIso_hom_preimage_basicOpen`,
  `AlgebraicGeometry.projActionIso_hom_preimage_semistableOpen`,
  `AlgebraicGeometry.projActionIso_hom_preimage_nullcone`,
  `AlgebraicGeometry.Proj.awayMulSemiringAction`,
  `AlgebraicGeometry.Proj.away_specComap_projection`.
- `AlgebraicGeometry.MvProjSpace`, `AlgebraicGeometry.mvProjToSpec`,
  `AlgebraicGeometry.mvDiagScaleGradedHom`, `AlgebraicGeometry.mvProjDiagMap`,
  `AlgebraicGeometry.mvProjDiagIso`, `AlgebraicGeometry.mvAwayVertexEval`,
  `AlgebraicGeometry.mvProjVertexSection`,
  `AlgebraicGeometry.mvProjVertexSection_preimage_quadricBasicOpen`.
- `AlgebraicGeometry.mvProjRayPoint`, `AlgebraicGeometry.mvProjRayPoint_mem_basicOpen_iff`,
  `AlgebraicGeometry.rayCoordSupport`, `AlgebraicGeometry.binaryQuadricDiscriminant`,
  `AlgebraicGeometry.binaryQuadricSemistableOpen`,
  `AlgebraicGeometry.binaryQuadricPoint_mem_semistableOpen_iff`,
  `AlgebraicGeometry.hyperbolicQuadricPoint_mem_semistableOpen`,
  `AlgebraicGeometry.doubleRootQuadricPoint_mem_nullcone`,
  `AlgebraicGeometry.nondegenerateQuadricPoint_mem_semistableOpen`.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open scoped Pointwise

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

namespace AlgebraicGeometry.Proj

section SemistableAndNullcone

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The projective semistable open locus `U^{\mathrm{ss}}_F = ⨆ f ∈ F, D₊(f)` in `Proj 𝒜`. -/
noncomputable def semistableOpen (F : Finset A) : (Proj 𝒜).Opens :=
  ⨆ f ∈ F, Proj.basicOpen 𝒜 f

/-- Definitional expansion of `semistableOpen 𝒜 F` as `⨆ f ∈ F, Proj.basicOpen 𝒜 f`. -/
lemma semistableOpen_def (F : Finset A) :
    semistableOpen 𝒜 F = ⨆ f ∈ F, Proj.basicOpen 𝒜 f := (rfl)

/-- A point `x : Proj 𝒜` lies in `semistableOpen 𝒜 F` iff it lies in `D₊(f)` for some `f ∈ F`. -/
@[simp, grind =]
lemma mem_semistableOpen_iff (F : Finset A) (x : Proj 𝒜) :
    x ∈ semistableOpen 𝒜 F ↔ ∃ f ∈ F, x ∈ Proj.basicOpen 𝒜 f := by simp [semistableOpen_def]

/-- The projective semistable open locus associated to the empty finset is `⊥`. -/
@[simp, grind =]
lemma semistableOpen_empty : semistableOpen 𝒜 (∅ : Finset A) = ⊥ := by simp [semistableOpen_def]

/-- The projective semistable open locus of a singleton `{f}` is the basic open `D₊(f)`. -/
@[simp, grind =]
lemma semistableOpen_singleton (f : A) :
    semistableOpen 𝒜 ({f} : Finset A) = Proj.basicOpen 𝒜 f := by simp [semistableOpen_def]

/-- The open subscheme of `Proj 𝒜` cut out by `semistableOpen 𝒜 F`. -/
@[expose]
noncomputable def semistableSubscheme (F : Finset A) : Scheme.{u} :=
  (semistableOpen 𝒜 F).toScheme

/-- Definitional expansion of `semistableSubscheme 𝒜 F` as `(semistableOpen 𝒜 F).toScheme`. -/
lemma semistableSubscheme_def (F : Finset A) :
    semistableSubscheme 𝒜 F = (semistableOpen 𝒜 F).toScheme := (rfl)

/-- Canonical open-subscheme inclusion `semistableSubscheme 𝒜 F ⟶ Proj 𝒜`. -/
noncomputable def semistableInclusion (F : Finset A) :
    semistableSubscheme 𝒜 F ⟶ Proj 𝒜 :=
  (semistableOpen 𝒜 F).ι

/-- Definitional expansion of `semistableInclusion 𝒜 F` as `(semistableOpen 𝒜 F).ι`. -/
lemma semistableInclusion_def (F : Finset A) :
    semistableInclusion 𝒜 F = (semistableOpen 𝒜 F).ι := (rfl)

/-- The canonical inclusion `semistableInclusion 𝒜 F` is an open immersion of schemes. -/
instance instIsOpenImmersionSemistableInclusion (F : Finset A) :
    IsOpenImmersion (semistableInclusion 𝒜 F) :=
  inferInstanceAs (IsOpenImmersion (semistableOpen 𝒜 F).ι)

/-- The open range of `semistableInclusion 𝒜 F` equals `semistableOpen 𝒜 F`. -/
@[simp, grind =]
lemma opensRange_semistableInclusion (F : Finset A) :
    (semistableInclusion 𝒜 F).opensRange = semistableOpen 𝒜 F :=
  (semistableOpen 𝒜 F).opensRange_ι

/-- The projective nullcone `N_F = V₊(F) ⊆ Proj 𝒜` cut out by `F : Finset A`. -/
def nullcone (F : Finset A) : Set (Proj 𝒜) :=
  ProjectiveSpectrum.zeroLocus 𝒜 (F : Set A)

/-- Definitional expansion of `nullcone 𝒜 F` as `ProjectiveSpectrum.zeroLocus 𝒜 (F : Set A)`. -/
lemma nullcone_def (F : Finset A) :
    nullcone 𝒜 F = ProjectiveSpectrum.zeroLocus 𝒜 (F : Set A) := (rfl)

/-- A point `x : Proj 𝒜` lies in `nullcone 𝒜 F` iff `f ∈ x.asHomogeneousIdeal` for all `f ∈ F`. -/
@[simp, grind =]
lemma mem_nullcone_iff (F : Finset A) (x : Proj 𝒜) :
    x ∈ nullcone 𝒜 F ↔ ∀ f ∈ F, f ∈ x.asHomogeneousIdeal := by
  change (F : Set A) ⊆ x.asHomogeneousIdeal ↔ ∀ f ∈ F, f ∈ x.asHomogeneousIdeal
  simp [Set.subset_def]

/-- The projective nullcone `nullcone 𝒜 F` is Zariski-closed in `Proj 𝒜`. -/
theorem isClosed_nullcone (F : Finset A) : IsClosed (nullcone 𝒜 F) :=
  ProjectiveSpectrum.isClosed_zeroLocus 𝒜 (F : Set A)

/-- Complement duality: `nullcone 𝒜 F` is the complement of `semistableOpen 𝒜 F` in `Proj 𝒜`. -/
theorem nullcone_eq_compl_semistableOpen (F : Finset A) :
    nullcone 𝒜 F = (semistableOpen 𝒜 F : Set (Proj 𝒜))ᶜ := by ext x; simp

/-- The underlying set of `semistableOpen 𝒜 F` is the complement of `nullcone 𝒜 F` in `Proj 𝒜`. -/
theorem coe_semistableOpen_eq_compl_nullcone (F : Finset A) :
    (semistableOpen 𝒜 F : Set (Proj 𝒜)) = (nullcone 𝒜 F)ᶜ := by
  rw [nullcone_eq_compl_semistableOpen, compl_compl]

variable {𝒜}

/-- Every finite family `F` of positive-degree homogeneous `G`-invariants cuts out an open sublocus
`semistableOpen 𝒜 F` of the full GIT semistable locus `gitSemistableOpens G 𝒜`. -/
theorem semistableOpen_le_gitSemistableOpens {G : Type*} [Monoid G] [MulSemiringAction G A]
    {F : Finset A} (hF : ∀ f ∈ F, f ∈ posHomogeneousInvariants G 𝒜) :
    semistableOpen 𝒜 F ≤ gitSemistableOpens G 𝒜 := by
  rw [semistableOpen_def]
  exact iSup₂_le fun f hf ↦ basicOpen_le_gitSemistableOpens (hF f hf)

/-- If `F` consists of positive-degree homogeneous `G`-invariants and the GIT nullcone ideal is
contained in the radical of `Ideal.span F`, then `semistableOpen 𝒜 F` equals
`gitSemistableOpens G 𝒜`. -/
theorem semistableOpen_eq_gitSemistableOpens_of_le_radical {G : Type*} [Monoid G]
    [MulSemiringAction G A] {F : Finset A}
    (hF : ∀ f ∈ F, f ∈ posHomogeneousInvariants G 𝒜)
    (hrad : (gitNullconeIdeal G 𝒜).toIdeal ≤ (Ideal.span (F : Set A)).radical) :
    semistableOpen 𝒜 F = gitSemistableOpens G 𝒜 := by
  refine le_antisymm (semistableOpen_le_gitSemistableOpens hF) fun x hx ↦ ?_
  by_contra hxF
  have hsub : (F : Set A) ⊆ x.asHomogeneousIdeal.toIdeal := fun f hf ↦
    by_contra fun hnot ↦ hxF ((mem_semistableOpen_iff 𝒜 F x).mpr ⟨f, hf, hnot⟩)
  have hle : (Ideal.span (F : Set A)).radical ≤ x.asHomogeneousIdeal.toIdeal :=
    x.isPrime.radical ▸ Ideal.radical_mono (Ideal.span_le.mpr hsub)
  exact (mem_gitSemistableOpens_iff.mp hx) (hrad.trans hle)

end SemistableAndNullcone

section SemiInvariants

/-- An element `f : A` is a *`G`-semi-invariant up to units* if for every `g : G` there exists a
unit `u : Aˣ` such that `g • f = u * f`. -/
def IsUnitSemiInvariant (G : Type*) {A : Type*} [Monoid A] [SMul G A] (f : A) : Prop :=
  ∀ g : G, ∃ u : Aˣ, g • f = (u : A) * f

/-- Definitional expansion of `IsUnitSemiInvariant G f`. -/
lemma isUnitSemiInvariant_def (G : Type*) {A : Type*} [Monoid A] [SMul G A] (f : A) :
    IsUnitSemiInvariant G f = ∀ g : G, ∃ u : Aˣ, g • f = (u : A) * f := (rfl)

/-- Characterization of `IsUnitSemiInvariant G f` in terms of unit multipliers for each `g : G`. -/
@[grind =]
lemma isUnitSemiInvariant_iff {G A : Type*} [Monoid A] [SMul G A] {f : A} :
    IsUnitSemiInvariant G f ↔ ∀ g : G, ∃ u : Aˣ, g • f = (u : A) * f := Iff.rfl

/-- Every `G`-invariant element in `FixedPoints.subring A G` is a `G`-semi-invariant up to units. -/
theorem isUnitSemiInvariant_of_mem_fixedPoints {G A : Type*} [Ring A] [Monoid G]
    [MulSemiringAction G A] {f : A} (hf : f ∈ FixedPoints.subring A G) :
    IsUnitSemiInvariant G f := fun g ↦ ⟨1, by simpa using hf g⟩

/-- Products of `G`-semi-invariants up to units are `G`-semi-invariants up to units. -/
theorem IsUnitSemiInvariant.mul {G A : Type*} [CommSemiring A] [Monoid G] [MulSemiringAction G A]
    {f₁ f₂ : A} (h₁ : IsUnitSemiInvariant G f₁) (h₂ : IsUnitSemiInvariant G f₂) :
    IsUnitSemiInvariant G (f₁ * f₂) := fun g ↦ by
  rcases h₁ g, h₂ g with ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
  exact ⟨u₁ * u₂, by rw [smul_mul', hu₁, hu₂, Units.val_mul, mul_mul_mul_comm]⟩

/-- Multiplying an element by a unit in `Aˣ` leaves its projective basic open `D₊(f)` unchanged. -/
@[simp, grind =]
theorem basicOpen_unit_mul {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (u : Aˣ) (f : A) :
    Proj.basicOpen 𝒜 ((u : A) * f) = Proj.basicOpen 𝒜 f := by
  ext x; exact (Ideal.unit_mul_mem_iff_mem x.asHomogeneousIdeal.toIdeal u.isUnit).not

end SemiInvariants

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry

section GradedActionHom

variable {A σ : Type*} [Semiring A] [SetLike σ A]
  {G : Type*} [Monoid G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [IsGradedMulSemiringAction G 𝒜]

/-- The identity element `1 : G` induces the identity graded ring homomorphism on `𝒜`. -/
@[simp, grind =]
theorem gradedActionHom_one :
    gradedActionHom 𝒜 (1 : G) = GradedRingHom.id 𝒜 := by
  ext a; simp

/-- Composition of `gradedActionHom 𝒜` follows the monoid law `(g * h) • a = g • (h • a)`. -/
theorem gradedActionHom_mul (g h : G) :
    (gradedActionHom 𝒜 g).comp (gradedActionHom 𝒜 h) = gradedActionHom 𝒜 (g * h) := by
  ext a; simp [mul_smul]

end GradedActionHom

section GroupActionOnProjScheme

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (G : Type v) [Group G] [MulSemiringAction G A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  [IsGradedMulSemiringAction G 𝒜]

/-- The identity group element induces the identity scheme automorphism on `Proj 𝒜`. -/
@[simp]
theorem projActionIso_one : projActionIso G 𝒜 1 = Iso.refl (Proj 𝒜) := by
  ext1
  rw [projActionIso_hom_def, Iso.refl_hom, inv_one]
  exact (Proj.map_congr (gradedActionHom_one 𝒜) _ (by simp)).trans Proj.map_id

/-- Functoriality of `projActionIso G 𝒜` under group multiplication. -/
theorem projActionIso_mul (g h : G) :
    projActionIso G 𝒜 (g * h) = projActionIso G 𝒜 h ≪≫ projActionIso G 𝒜 g := by
  ext1
  rw [Iso.trans_hom, projActionIso_hom_def, projActionIso_hom_def, projActionIso_hom_def,
    ← Proj.map_comp, mul_inv_rev]
  exact Proj.map_congr (gradedActionHom_mul 𝒜 h⁻¹ g⁻¹).symm _ _

/-- Pulling back a basic open `D₊(f)` along `(projActionIso G 𝒜 g).hom` yields `D₊(g⁻¹ • f)`. -/
@[simp, grind =]
theorem projActionIso_hom_preimage_basicOpen (g : G) (f : A) :
    (projActionIso G 𝒜 g).hom ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen 𝒜 (g⁻¹ • f) := by
  rw [projActionIso_hom_def, Proj.map_preimage_basicOpen, gradedActionHom_apply]

variable {G}

/-- If `f` is a `G`-semi-invariant up to units, `D₊(f)` is invariant under `projActionIso`. -/
theorem projActionIso_hom_preimage_basicOpen_of_isUnitSemiInvariant
    {f : A} (hf : Proj.IsUnitSemiInvariant G f) (g : G) :
    (projActionIso G 𝒜 g).hom ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen 𝒜 f := by
  obtain ⟨u, hu⟩ := hf g⁻¹
  rw [projActionIso_hom_preimage_basicOpen, hu, Proj.basicOpen_unit_mul]

/-- If `f ∈ FixedPoints.subring A G`, `D₊(f)` is invariant under `projActionIso`. -/
theorem projActionIso_hom_preimage_basicOpen_of_mem_fixedPoints
    {f : A} (hf : f ∈ FixedPoints.subring A G) (g : G) :
    (projActionIso G 𝒜 g).hom ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen 𝒜 f :=
  projActionIso_hom_preimage_basicOpen_of_isUnitSemiInvariant 𝒜
    (Proj.isUnitSemiInvariant_of_mem_fixedPoints hf) g

/-- If every `f ∈ F` is a `G`-semi-invariant up to units, `Proj.semistableOpen 𝒜 F` is invariant
under pullback by `(projActionIso G 𝒜 g).hom`. -/
theorem projActionIso_hom_preimage_semistableOpen
    {F : Finset A} (hF : ∀ f ∈ F, Proj.IsUnitSemiInvariant G f) (g : G) :
    (projActionIso G 𝒜 g).hom ⁻¹ᵁ Proj.semistableOpen 𝒜 F = Proj.semistableOpen 𝒜 F := by
  ext x
  change (projActionIso G 𝒜 g).hom.base x ∈ Proj.semistableOpen 𝒜 F ↔ x ∈ Proj.semistableOpen 𝒜 F
  rw [Proj.mem_semistableOpen_iff, Proj.mem_semistableOpen_iff]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  change x ∈ (projActionIso G 𝒜 g).hom ⁻¹ᵁ Proj.basicOpen 𝒜 f ↔ x ∈ Proj.basicOpen 𝒜 f
  rw [projActionIso_hom_preimage_basicOpen_of_isUnitSemiInvariant 𝒜 (hF f hf) g]

/-- If every `f ∈ F` is a `G`-semi-invariant up to units, `Proj.nullcone 𝒜 F` is invariant under
preimage by `(projActionIso G 𝒜 g).hom`. -/
theorem projActionIso_hom_preimage_nullcone
    {F : Finset A} (hF : ∀ f ∈ F, Proj.IsUnitSemiInvariant G f) (g : G) :
    (projActionIso G 𝒜 g).hom.base ⁻¹' Proj.nullcone 𝒜 F = Proj.nullcone 𝒜 F := by
  rw [Proj.nullcone_eq_compl_semistableOpen, Set.preimage_compl]
  exact congrArg compl (congrArg SetLike.coe (projActionIso_hom_preimage_semistableOpen 𝒜 hF g))

end GroupActionOnProjScheme

end AlgebraicGeometry

namespace AlgebraicGeometry.Proj

section AwayChartQuotient

private lemma powers_le_comap_gradedActionHom {G A σ : Type*} [CommRing A] [SetLike σ A]
    (𝒜 : ℕ → σ) [Monoid G] [MulSemiringAction G A] [IsGradedMulSemiringAction G 𝒜]
    {f : A} (hf : f ∈ FixedPoints.subring A G) (g : G) :
    Submonoid.powers f ≤ (Submonoid.powers f).comap (gradedActionHom 𝒜 g) := by
  rintro _ ⟨m, rfl⟩; refine ⟨m, ?_⟩; dsimp only; rw [map_pow, gradedActionHom_apply, hf g]

/-- Induced `MulSemiringAction` of a monoid `G` on `HomogeneousLocalization.Away 𝒜 f` for a
degree-preserving action and `f ∈ FixedPoints.subring A G`, acting via
`g • (r / f^m) = (g • r) / f^m`. -/
@[instance_reducible]
noncomputable def awayMulSemiringAction {G A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] [Monoid G] [MulSemiringAction G A]
    [IsGradedMulSemiringAction G 𝒜] {f : A} (hf : f ∈ FixedPoints.subring A G) :
    MulSemiringAction G (Away 𝒜 f) where
  smul g z := HomogeneousLocalization.map (gradedActionHom 𝒜 g)
    (powers_le_comap_gradedActionHom 𝒜 hf g) z
  one_smul z := by
    obtain ⟨c, rfl⟩ := mk_surjective z
    apply val_injective
    change (HomogeneousLocalization.map (gradedActionHom 𝒜 1) _ (mk c)).val = (mk c).val
    simp
  mul_smul g h z := by
    obtain ⟨c, rfl⟩ := mk_surjective z
    apply val_injective
    change (HomogeneousLocalization.map (gradedActionHom 𝒜 (g * h)) _ (mk c)).val =
      (HomogeneousLocalization.map (gradedActionHom 𝒜 g) _
        (HomogeneousLocalization.map (gradedActionHom 𝒜 h) _ (mk c))).val
    simp [HomogeneousLocalization.map_mk, mul_smul]
  smul_zero g := map_zero _
  smul_add g x y := map_add _ x y
  smul_one g := map_one _
  smul_mul g x y := map_mul _ x y

/-- Explicit formula `g • (r / f^m) = (g • r) / f^m` for `awayMulSemiringAction` on `Away.mk`. -/
theorem awaySMul_mk {G A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] [Monoid G] [MulSemiringAction G A]
    [IsGradedMulSemiringAction G 𝒜] {f : A} (hf : f ∈ FixedPoints.subring A G)
    {d : ℕ} (hfd : f ∈ 𝒜 d) (g : G) (m : ℕ) (r : A) (hr : r ∈ 𝒜 (m • d)) :
    let := awayMulSemiringAction 𝒜 hf
    g • Away.mk 𝒜 hfd m r hr =
      Away.mk 𝒜 hfd m (g • r) (IsGradedMulSemiringAction.smul_mem g (m • d) hr) := by
  let := awayMulSemiringAction 𝒜 hf
  apply val_injective
  change (HomogeneousLocalization.map (gradedActionHom 𝒜 g)
      (powers_le_comap_gradedActionHom 𝒜 hf g) (Away.mk 𝒜 hfd m r hr)).val =
    (Away.mk 𝒜 hfd m (g • r) (IsGradedMulSemiringAction.smul_mem g (m • d) hr)).val
  rw [Away.mk, HomogeneousLocalization.map_mk, val_mk, Away.val_mk]; simp [map_pow, hf g]

/-- The affine invariant quotient morphism `Spec A_{(f)} ⟶ Spec (A_{(f)})^G` induced by
`awayMulSemiringAction` and `TauCeti.AffineInvariantQuotient.projection` is `G`-invariant. -/
theorem away_specComap_projection {G : Type*} {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] [Monoid G] [MulSemiringAction G A]
    [IsGradedMulSemiringAction G 𝒜] {f : A} (hf : f ∈ FixedPoints.subring A G) (g : G) :
    let := awayMulSemiringAction 𝒜 hf
    TauCeti.AffineInvariantQuotient.specComap (Away 𝒜 f) G g ≫
      TauCeti.AffineInvariantQuotient.projection (Away 𝒜 f) G =
      TauCeti.AffineInvariantQuotient.projection (Away 𝒜 f) G := by
  let := awayMulSemiringAction 𝒜 hf
  exact TauCeti.AffineInvariantQuotient.specComap_projection (Away 𝒜 f) G g

/-- Universal affine descent on `Spec A_{(f)}`: every `G`-invariant morphism to an affine scheme
`Y` factors uniquely through `TauCeti.AffineInvariantQuotient.projection (Away 𝒜 f) G`. -/
theorem away_existsUnique_desc {G : Type*} {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] [Monoid G] [MulSemiringAction G A]
    [IsGradedMulSemiringAction G 𝒜] {f : A} (hf : f ∈ FixedPoints.subring A G)
    {Y : Scheme.{u}} [IsAffine Y] (φ : Spec (.of (Away 𝒜 f)) ⟶ Y)
    (hφ : let := awayMulSemiringAction 𝒜 hf
      ∀ g : G, TauCeti.AffineInvariantQuotient.specComap (Away 𝒜 f) G g ≫ φ = φ) :
    let := awayMulSemiringAction 𝒜 hf
    ∃! ψ : TauCeti.AffineInvariantQuotient.quotient (Away 𝒜 f) G ⟶ Y,
      TauCeti.AffineInvariantQuotient.projection (Away 𝒜 f) G ≫ ψ = φ := by
  let := awayMulSemiringAction 𝒜 hf
  exact TauCeti.AffineInvariantQuotient.existsUnique_desc φ hφ

end AwayChartQuotient

section Witnesses

private noncomputable def swapCoordsRingAut : RingAut (MvPolynomial (Fin 2) ℚ) :=
  (MvPolynomial.renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

private lemma swapCoordsRingAut_sq : swapCoordsRingAut ^ (2 : ℤ) = 1 := by
  change swapCoordsRingAut * swapCoordsRingAut = 1; ext p : 1
  change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p) = p
  have hid : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id :=
    funext (Equiv.swap_apply_self 0 1)
  rw [MvPolynomial.rename_rename, hid, MvPolynomial.rename_id_apply]

private lemma swapCoordsZpowers_eq_one_or (g : Subgroup.zpowers swapCoordsRingAut) :
    g.1 = 1 ∨ g.1 = swapCoordsRingAut := by
  obtain ⟨m, hm⟩ := g.2; rw [← hm]
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; dsimp only; rw [← two_mul, zpow_mul, swapCoordsRingAut_sq, one_zpow]
  · right; dsimp only; rw [zpow_add, zpow_mul, swapCoordsRingAut_sq, one_zpow, one_mul, zpow_one]

/-- Domain-authentic `[Nontrivial]` witness on `ℚ[X₀, X₁]`: there exists a nontrivial group `G`
acting degree-preservingly on `ℚ[X₀, X₁]` such that `X₀ - X₁` is a `G`-semi-invariant up to units
while `X₀ - X₁ ∉ FixedPoints.subring (ℚ[X₀, X₁]) G`, and `X₀` is not a `G`-semi-invariant up to
units. -/
theorem exists_nontrivial_gradedAction_and_semiInvariant :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G)
      (_ : MulSemiringAction G (MvPolynomial (Fin 2) ℚ)),
      IsGradedMulSemiringAction G (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) ∧
      IsUnitSemiInvariant G (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∧
      (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ∉
        FixedPoints.subring (MvPolynomial (Fin 2) ℚ) G ∧
      ¬ IsUnitSemiInvariant G (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) := by
  let G := Subgroup.zpowers swapCoordsRingAut
  let σ : G := ⟨swapCoordsRingAut, Subgroup.mem_zpowers _⟩
  refine ⟨G, inferInstance, ⟨⟨1, σ, ?_⟩⟩, inferInstance, ⟨?_⟩, ?_, ?_, ?_⟩
  · intro h
    have hX := congrArg (fun g : G ↦ MvPolynomial.eval (![(1 : ℚ), 0]) (g.1 (MvPolynomial.X 0))) h
    have hlhs : MvPolynomial.eval (![(1 : ℚ), 0]) ((1 : G).1 (MvPolynomial.X 0)) = 1 := by simp
    have hrhs : MvPolynomial.eval (![(1 : ℚ), 0]) (σ.1 (MvPolynomial.X 0)) = 0 := by
      change MvPolynomial.eval (![(1 : ℚ), 0])
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0)) = 0; simp
    linarith
  · intro g d x hx
    rcases swapCoordsZpowers_eq_one_or g with hg | hg
    · have h1 : g = 1 := Subtype.ext hg; rwa [h1, one_smul]
    · rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
      change (g.1 x).IsHomogeneous d; rw [hg]; exact hx.rename_isHomogeneous
  · intro g
    rcases swapCoordsZpowers_eq_one_or g with hg | hg
    · have h1 : g = 1 := Subtype.ext hg; exact ⟨1, by rw [h1]; simp⟩
    · refine ⟨-1, ?_⟩
      change g.1 (MvPolynomial.X 0 - MvPolynomial.X 1) = _; rw [hg]
      change MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)
        (MvPolynomial.X 0 - MvPolynomial.X 1) = _; simp
  · intro hfix
    have hval := congrArg (MvPolynomial.eval (![(1 : ℚ), 0])) (hfix σ)
    have hlhs : MvPolynomial.eval (![(1 : ℚ), 0]) (σ • (MvPolynomial.X 0 - MvPolynomial.X 1)) =
        -1 := by
      change MvPolynomial.eval (![(1 : ℚ), 0])
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0 - MvPolynomial.X 1)) = -1
      simp
    have hrhs : MvPolynomial.eval (![(1 : ℚ), 0])
        (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) = 1 := by simp
    linarith
  · intro hsemi
    obtain ⟨u, hu⟩ := hsemi σ
    have hval := congrArg (MvPolynomial.eval (![(0 : ℚ), 1])) hu
    have hlhs : MvPolynomial.eval (![(0 : ℚ), 1]) (σ • MvPolynomial.X 0) = 1 := by
      change MvPolynomial.eval (![(0 : ℚ), 1])
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (MvPolynomial.X 0)) = 1; simp
    have hrhs : MvPolynomial.eval (![(0 : ℚ), 1])
        ((u : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 0) = 0 := by simp
    linarith

/-- Negative witness for `IsGradedMulSemiringAction`: `RingAut (ℚ[X₀])` does not preserve degrees
because the translation `X₀ ↦ X₀ + 1` sends `X₀ ∈ 𝒜 1` outside `𝒜 1`. -/
theorem not_isGradedMulSemiringAction_ringAut_mvPolynomial :
    ¬ IsGradedMulSemiringAction (RingAut (MvPolynomial (Fin 1) ℚ))
      (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) := by
  intro hdeg
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) ℚ
  let φ : MvPolynomial (Fin 1) ℚ →+* MvPolynomial (Fin 1) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun _ : Fin 1 ↦ MvPolynomial.X 0 + 1
  let ψ : MvPolynomial (Fin 1) ℚ →+* MvPolynomial (Fin 1) ℚ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun _ : Fin 1 ↦ MvPolynomial.X 0 - 1
  have hφψ : ∀ p, φ (ψ p) = p := fun p ↦ by
    change (φ.comp ψ) p = RingHom.id _ p; congr 1
    apply MvPolynomial.ringHom_ext <;> [intro r; intro i] <;> simp [φ, ψ, Fin.eq_zero]
  have hψφ : ∀ p, ψ (φ p) = p := fun p ↦ by
    change (ψ.comp φ) p = RingHom.id _ p; congr 1
    apply MvPolynomial.ringHom_ext <;> [intro r; intro i] <;> simp [φ, ψ, Fin.eq_zero]
  let τ : RingAut (MvPolynomial (Fin 1) ℚ) :=
    { toFun := φ, invFun := ψ, left_inv := hψφ, right_inv := hφψ,
      map_mul' := φ.map_mul', map_add' := φ.map_add' }
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ∈ 𝒜 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℚ 0)
  have hτ : τ • (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ∈ 𝒜 1 := hdeg.smul_mem τ 1 hX
  have hτX : τ • (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) = MvPolynomial.X 0 + 1 := by
    change φ (MvPolynomial.X 0) = MvPolynomial.X 0 + 1; simp [φ]
  rw [hτX] at hτ
  have h1_mem1 : (1 : MvPolynomial (Fin 1) ℚ) ∈ 𝒜 1 := by simpa using Submodule.sub_mem (𝒜 1) hτ hX
  have h1_mem0 : (1 : MvPolynomial (Fin 1) ℚ) ∈ 𝒜 0 := SetLike.GradedOne.one_mem
  exact one_ne_zero ((DirectSum.decompose_of_mem_same 𝒜 h1_mem1).symm.trans
    (DirectSum.decompose_of_mem_ne 𝒜 h1_mem0 (by decide : (0 : ℕ) ≠ 1)))

end Witnesses

end AlgebraicGeometry.Proj

namespace AlgebraicGeometry

section MvProjSpace

/-- Coordinate projective `n`-space `ℙⁿ_R = Proj R[X₀, …, Xₙ]` over a commutative ring `R`. -/
noncomputable abbrev MvProjSpace (n : ℕ) (R : Type u) [CommRing R] : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)

/-- Canonical structure morphism `mvProjToSpec n R : ℙⁿ_R ⟶ Spec R`. -/
noncomputable def mvProjToSpec (n : ℕ) (R : Type u) [CommRing R] :
    MvProjSpace n R ⟶ Spec (.of R) :=
  Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)

/-- Factorization of `mvProjToSpec n R` through `Proj.toSpecZero` and the degree-`0` structure
morphism. -/
lemma mvProjToSpec_def (n : ℕ) (R : Type u) [CommRing R] :
    mvProjToSpec n R =
      Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0))) := by
  rw [mvProjToSpec, Proj.toSpecCoeff_def]

section MvDiagScale

variable {n : ℕ} {R : Type u} [CommRing R]

/-- Graded `R`-algebra endomorphism of `R[X₀, …, Xₙ]` scaling `Xᵢ ↦ uᵢ Xᵢ` for a unit tuple `u`. -/
noncomputable def mvDiagScaleGradedHom (u : Fin (n + 1) → Rˣ) :
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R where
  toRingHom := MvPolynomial.eval₂Hom MvPolynomial.C fun i ↦
    MvPolynomial.C (u i : R) * MvPolynomial.X i
  map_mem {d f} hf := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hf ⊢
    simpa only [MvPolynomial.coe_eval₂Hom, one_mul] using
      hf.eval₂ MvPolynomial.C (fun i ↦ MvPolynomial.C (u i : R) * MvPolynomial.X i)
        (fun r ↦ MvPolynomial.isHomogeneous_C _ r)
        (fun i ↦ MvPolynomial.isHomogeneous_C_mul_X (u i : R) i)

/-- Definitional expansion of the underlying ring homomorphism of `mvDiagScaleGradedHom u`. -/
lemma mvDiagScaleGradedHom_def (u : Fin (n + 1) → Rˣ) :
    (mvDiagScaleGradedHom u).toRingHom =
      MvPolynomial.eval₂Hom MvPolynomial.C fun i ↦
        MvPolynomial.C (u i : R) * MvPolynomial.X i := (rfl)

/-- Diagonal coordinate scaling `mvDiagScaleGradedHom u` fixes constant polynomials. -/
@[simp, grind =]
lemma mvDiagScaleGradedHom_C (u : Fin (n + 1) → Rˣ) (r : R) :
    mvDiagScaleGradedHom u (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.eval₂Hom_C _ _ r

/-- Diagonal coordinate scaling `mvDiagScaleGradedHom u` maps `X i` to `C (u i) * X i`. -/
@[simp, grind =]
lemma mvDiagScaleGradedHom_X (u : Fin (n + 1) → Rˣ) (i : Fin (n + 1)) :
    mvDiagScaleGradedHom u (MvPolynomial.X i) = MvPolynomial.C (u i : R) * MvPolynomial.X i :=
  MvPolynomial.eval₂Hom_X' _ _ i

/-- Diagonal coordinate scaling by the unit tuple `1` is the identity graded ring homomorphism. -/
@[simp, grind =]
lemma mvDiagScaleGradedHom_one :
    mvDiagScaleGradedHom (1 : Fin (n + 1) → Rˣ) =
      GradedRingHom.id (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) := by
  apply GradedRingHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext <;> intro x <;> simp

/-- Composition of diagonal coordinate scalings corresponds to pointwise multiplication of units. -/
lemma mvDiagScaleGradedHom_mul (u v : Fin (n + 1) → Rˣ) :
    (mvDiagScaleGradedHom u).comp (mvDiagScaleGradedHom v) = mvDiagScaleGradedHom (u * v) := by
  apply GradedRingHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; simp [mul_comm, mul_left_comm]

/-- Every diagonal unit scaling `mvDiagScaleGradedHom u` preserves the irrelevant ideal. -/
theorem irrelevant_le_map_mvDiagScaleGradedHom (u : Fin (n + 1) → Rˣ) :
    HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≤
      (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).map
        (mvDiagScaleGradedHom u) := by
  refine HomogeneousIdeal.irrelevant_le_map_of_surjective _ fun f ↦ ⟨mvDiagScaleGradedHom u⁻¹ f, ?_⟩
  simpa [mvDiagScaleGradedHom_one] using DFunLike.congr_fun (mvDiagScaleGradedHom_mul u u⁻¹) f

/-- Contravariant scheme morphism `ℙⁿ_R ⟶ ℙⁿ_R` induced by diagonal coordinate scaling `u`. -/
noncomputable def mvProjDiagMap (u : Fin (n + 1) → Rˣ) : MvProjSpace n R ⟶ MvProjSpace n R :=
  Proj.map (mvDiagScaleGradedHom u) (irrelevant_le_map_mvDiagScaleGradedHom u)

/-- Definitional expansion of `mvProjDiagMap u` as `Proj.map` of `mvDiagScaleGradedHom u`. -/
lemma mvProjDiagMap_def (u : Fin (n + 1) → Rˣ) :
    mvProjDiagMap u =
      Proj.map (mvDiagScaleGradedHom u) (irrelevant_le_map_mvDiagScaleGradedHom u) := (rfl)

/-- Diagonal scaling by the unit tuple `1` induces the identity morphism on `ℙⁿ_R`. -/
@[simp, grind =]
theorem mvProjDiagMap_one : mvProjDiagMap (1 : Fin (n + 1) → Rˣ) = 𝟙 (MvProjSpace n R) := by
  rw [mvProjDiagMap_def]
  exact (Proj.map_congr mvDiagScaleGradedHom_one _ (by simp)).trans Proj.map_id

/-- Contravariant functoriality of `mvProjDiagMap` in diagram composition order `≫`. -/
theorem mvProjDiagMap_mul (u v : Fin (n + 1) → Rˣ) :
    mvProjDiagMap (u * v) = mvProjDiagMap u ≫ mvProjDiagMap v := by
  rw [mvProjDiagMap_def, mvProjDiagMap_def, mvProjDiagMap_def, ← Proj.map_comp]
  exact Proj.map_congr (mvDiagScaleGradedHom_mul u v).symm _ _

/-- Scheme automorphism `ℙⁿ_R ≅ ℙⁿ_R` induced by diagonal coordinate scaling `u`. -/
noncomputable def mvProjDiagIso (u : Fin (n + 1) → Rˣ) : MvProjSpace n R ≅ MvProjSpace n R where
  hom := mvProjDiagMap u
  inv := mvProjDiagMap u⁻¹
  hom_inv_id := by rw [← mvProjDiagMap_mul, mul_inv_cancel, mvProjDiagMap_one]
  inv_hom_id := by rw [← mvProjDiagMap_mul, inv_mul_cancel, mvProjDiagMap_one]

/-- The forward morphism of `mvProjDiagIso u` is `mvProjDiagMap u`. -/
@[simp, grind =]
lemma mvProjDiagIso_hom (u : Fin (n + 1) → Rˣ) : (mvProjDiagIso u).hom = mvProjDiagMap u := (rfl)

/-- The inverse morphism of `mvProjDiagIso u` is `mvProjDiagMap u⁻¹`. -/
@[simp, grind =]
lemma mvProjDiagIso_inv (u : Fin (n + 1) → Rˣ) : (mvProjDiagIso u).inv = mvProjDiagMap u⁻¹ := (rfl)

/-- Every diagonal scaling morphism `mvProjDiagMap u` is a scheme isomorphism. -/
instance instIsIsoMvProjDiagMap (u : Fin (n + 1) → Rˣ) : IsIso (mvProjDiagMap u) :=
  (mvProjDiagIso u).isIso_hom

/-- Diagonal coordinate scaling `mvProjDiagMap u` commutes with `mvProjToSpec n R`. -/
@[reassoc (attr := simp), grind =]
theorem mvProjDiagMap_toSpec (u : Fin (n + 1) → Rˣ) :
    mvProjDiagMap u ≫ mvProjToSpec n R = mvProjToSpec n R := by
  rw [mvProjDiagMap_def, mvProjToSpec, Proj.map_toSpecCoeff]
  exact fun r ↦ Subtype.ext (mvDiagScaleGradedHom_C u r)

/-- Pulling back the basic open `D₊(f)` on `ℙⁿ_R` along `mvProjDiagMap u` yields
`D₊(mvDiagScaleGradedHom u f)`. -/
@[simp, grind =]
theorem mvProjDiagMap_preimage_basicOpen (u : Fin (n + 1) → Rˣ)
    (f : MvPolynomial (Fin (n + 1)) R) :
    mvProjDiagMap u ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) f =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (mvDiagScaleGradedHom u f) := by
  rw [mvProjDiagMap_def, Proj.map_preimage_basicOpen]

/-- Pulling back the zero locus `V₊(s)` on `ℙⁿ_R` along `mvProjDiagMap u` yields
`V₊(mvDiagScaleGradedHom u '' s)`. -/
theorem mvProjDiagMap_preimage_zeroLocus (u : Fin (n + 1) → Rˣ)
    (s : Set (MvPolynomial (Fin (n + 1)) R)) :
    (mvProjDiagMap u).base ⁻¹'
      ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) s =
      ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (mvDiagScaleGradedHom u '' s) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  ext x
  change (∀ g ∈ s, g ∈ ((mvProjDiagMap u).base x).asHomogeneousIdeal) ↔
    ∀ f ∈ mvDiagScaleGradedHom u '' s, f ∈ x.asHomogeneousIdeal
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun g _ ↦ not_iff_not.mp ?_
  change x ∈ mvProjDiagMap u ⁻¹ᵁ Proj.basicOpen 𝒜 g ↔
    x ∈ Proj.basicOpen 𝒜 (mvDiagScaleGradedHom u g)
  rw [mvProjDiagMap_preimage_basicOpen]

end MvDiagScale

/-- Ring homomorphism `R[X₀, …, Xₙ]_{(Xₖ)} →+* R` evaluating `Xₖ ↦ 1` and `Xᵢ ↦ 0` (`i ≠ k`). -/
noncomputable def mvAwayVertexEval (n : ℕ) (R : Type u) [CommRing R] (k : Fin (n + 1)) :
    Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k) →+* R :=
  Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
    (MvPolynomial.eval fun i ↦ if i = k then (1 : R) else 0) (by simp)

/-- Definitional expansion of `mvAwayVertexEval n R k` via `Away.lift`. -/
lemma mvAwayVertexEval_def (n : ℕ) (R : Type u) [CommRing R] (k : Fin (n + 1)) :
    mvAwayVertexEval n R k =
      Away.lift (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.eval fun i ↦ if i = k then (1 : R) else 0) (by simp) := (rfl)

/-- Evaluation formula for `mvAwayVertexEval n R k` on a homogeneous fraction `a / Xₖᵐ`. -/
@[simp, grind =]
lemma mvAwayVertexEval_mk (n : ℕ) (R : Type u) [CommRing R] (k : Fin (n + 1))
    (hXk : (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1)
    (m : ℕ) (a : MvPolynomial (Fin (n + 1)) R)
    (ha : a ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (m • 1)) :
    mvAwayVertexEval n R k (Away.mk _ hXk m a ha) =
      MvPolynomial.eval (fun i ↦ if i = k then (1 : R) else 0) a := by
  have hunit : IsUnit ((MvPolynomial.eval fun i ↦ if i = k then (1 : R) else 0)
      (MvPolynomial.X k)) := by simp
  rw [mvAwayVertexEval_def, Away.lift_mk _ hunit]
  have hu : hunit.unit = 1 := Units.ext (by simp)
  rw [hu, one_pow, inv_one, Units.val_one, mul_one]

/-- The `k`-th coordinate-vertex section `sₖ : Spec R ⟶ ℙⁿ_R` on the chart `D₊(Xₖ)`. -/
noncomputable def mvProjVertexSection (n : ℕ) (R : Type u) [CommRing R] (k : Fin (n + 1)) :
    Spec (.of R) ⟶ MvProjSpace n R :=
  Spec.map (CommRingCat.ofHom (mvAwayVertexEval n R k)) ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k)
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R k))
      Nat.one_pos

/-- Definitional expansion of `mvProjVertexSection n R k` factoring through the chart `D₊(Xₖ)`. -/
lemma mvProjVertexSection_def (n : ℕ) (R : Type u) [CommRing R] (k : Fin (n + 1)) :
    mvProjVertexSection n R k =
      Spec.map (CommRingCat.ofHom (mvAwayVertexEval n R k)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X k)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R k))
          Nat.one_pos := (rfl)

/-- Each coordinate-vertex map `mvProjVertexSection n R k` is a section of `mvProjToSpec n R`. -/
@[reassoc (attr := simp), grind =]
theorem mvProjVertexSection_toSpec (n : ℕ) (R : Type u) [CommRing R] (k : Fin (n + 1)) :
    mvProjVertexSection n R k ≫ mvProjToSpec n R = 𝟙 (Spec (.of R)) := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R
  rw [mvProjVertexSection_def, mvProjToSpec, Category.assoc, Proj.awayι_toSpecCoeff,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hid : (mvAwayVertexEval n R k).comp (algebraMap R (Away 𝒜 (MvPolynomial.X k))) =
      RingHom.id R := by
    ext r
    rw [RingHom.comp_apply, RingHom.id_apply, HomogeneousLocalization.algebraMap_eq_comp,
      RingHom.comp_apply, mvAwayVertexEval_def]
    change Away.lift 𝒜 _ _ (algebraMap (𝒜 0) (Away 𝒜 (MvPolynomial.X k)) (algebraMap R (𝒜 0) r)) = r
    rw [Away.lift_algebraMap]; simp [SetLike.GradeZero.coe_algebraMap]
  rw [hid, CommRingCat.ofHom_id, Spec.map_id]

/-- Pulling back `D₊(Xᵢ Xⱼ) ⊆ ℙⁿ_R` along `mvProjVertexSection n R k` yields `⊤` when
`i = k ∧ j = k` and `⊥` otherwise. -/
theorem mvProjVertexSection_preimage_quadricBasicOpen (n : ℕ) (R : Type u) [CommRing R]
    (k i j : Fin (n + 1)) :
    mvProjVertexSection n R k ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i * MvPolynomial.X j) =
      if i = k ∧ j = k then ⊤ else ⊥ := by
  have hXk : (MvPolynomial.X k : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X R k)
  have hXij : (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) ∈
      MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 2 :=
    (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
      ((MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R j))
  rw [mvProjVertexSection_def, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ hXk Nat.one_pos hXij (by decide), SpecMap_preimage_basicOpen]
  have helem : mvAwayVertexEval n R k (Away.isLocalizationElem hXk hXij) =
      if i = k ∧ j = k then 1 else 0 := by
    rw [Away.isLocalizationElem, mvAwayVertexEval_mk, pow_one, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_X]
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  change (PrimeSpectrum.basicOpen (mvAwayVertexEval n R k (Away.isLocalizationElem hXk hXij)) :
      (Spec (.of R)).Opens) = _
  rw [helem]; split_ifs
  · exact PrimeSpectrum.basicOpen_one
  · exact PrimeSpectrum.basicOpen_zero

end MvProjSpace

section RayPointsAndBinaryQuadrics

private lemma aeval_C_mul_X_of_isHomogeneous {σ K : Type*} [CommSemiring K] (v : σ → K)
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.aeval (fun i : σ ↦ Polynomial.C (v i) * Polynomial.X) p =
      Polynomial.C (MvPolynomial.eval v p) * Polynomial.X ^ d := by
  rw [MvPolynomial.IsHomogeneous] at hp
  induction hp using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb, add_mul]
  | monomial m c hm =>
    have hsum : (m.sum fun _ k ↦ k) = d := by simpa [Finsupp.weight_apply] using hm
    have hmul : (fun i k ↦ (Polynomial.C (v i) * Polynomial.X) ^ k) =
        fun i k ↦ Polynomial.C (v i ^ k) * Polynomial.X ^ k := by ext i k; rw [mul_pow, map_pow]
    have hXpow : (m.prod fun _ k ↦ (Polynomial.X : Polynomial K) ^ k) = Polynomial.X ^ d := by
      rw [← hsum, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Polynomial.algebraMap_eq,
      map_mul, mul_assoc, hmul, Finsupp.prod_mul, ← map_finsuppProd, hXpow]

private lemma coeff_aeval_C_mul_X_eq_eval_homogeneousComponent {σ K : Type*} [CommSemiring K]
    (v : σ → K) (p : MvPolynomial σ K) (d : ℕ) :
    (MvPolynomial.aeval (fun i : σ ↦ Polynomial.C (v i) * Polynomial.X) p).coeff d =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have hm : (MvPolynomial.monomial m c).IsHomogeneous (m.sum fun _ k ↦ k) := by
      rw [MvPolynomial.IsHomogeneous]
      refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
      simp [Finsupp.weight_apply]
    rw [aeval_C_mul_X_of_isHomogeneous v hm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      MvPolynomial.homogeneousComponent_of_mem hm]
    split_ifs <;> simp
  | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]

/-- Point `[v₀ : … : vₙ] ∈ ℙⁿ_K` associated to a nonzero coordinate vector `v : Fin (n + 1) → K`
over a field `K`, defined as the homogeneous prime kernel of `Xᵢ ↦ vᵢ T` in `K[T]`. -/
noncomputable def mvProjRayPoint {n : ℕ} (K : Type u) [Field K] (v : Fin (n + 1) → K)
    (hv : ∃ i, v i ≠ 0) : MvProjSpace n K := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
  let vec : Fin (n + 1) → Polynomial K := fun i ↦ Polynomial.C (v i) * Polynomial.X
  let φ : MvPolynomial (Fin (n + 1)) K →+* Polynomial K := (MvPolynomial.aeval vec).toRingHom
  have hhom : (RingHom.ker φ).IsHomogeneous 𝒜 := by
    intro d p hp
    rw [RingHom.mem_ker] at hp ⊢
    have hcomp : ((DirectSum.decompose 𝒜 p d : 𝒜 d) : MvPolynomial (Fin (n + 1)) K) =
        MvPolynomial.homogeneousComponent d p := MvPolynomial.decomposition.decompose'_apply p d
    rw [hcomp]
    change MvPolynomial.aeval vec (MvPolynomial.homogeneousComponent d p) = 0
    rw [aeval_C_mul_X_of_isHomogeneous v (MvPolynomial.homogeneousComponent_isHomogeneous d p)]
    have hcoeff0 : (MvPolynomial.aeval vec p).coeff d = 0 := by
      change (φ p).coeff d = 0; rw [hp, Polynomial.coeff_zero]
    rw [← coeff_aeval_C_mul_X_eq_eval_homogeneousComponent v p d, hcoeff0, map_zero, zero_mul]
  exact
    { asHomogeneousIdeal := ⟨RingHom.ker φ, hhom⟩
      isPrime := RingHom.ker_isPrime φ
      not_irrelevant_le := fun hle ↦ by
        obtain ⟨i₀, hi₀⟩ := hv
        have hdeg1 : MvPolynomial.X i₀ ∈ 𝒜 1 :=
          (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X i₀)).mpr
            (MvPolynomial.isHomogeneous_X K i₀)
        have hmem_irr : MvPolynomial.X i₀ ∈ HomogeneousIdeal.irrelevant 𝒜 := by
          simp [-ZeroMemClass.coe_eq_zero, DirectSum.decompose_of_mem_ne 𝒜 hdeg1 one_ne_zero]
        have hker : φ (MvPolynomial.X i₀) = 0 := hle hmem_irr
        have hval : φ (MvPolynomial.X i₀) = Polynomial.C (v i₀) * Polynomial.X := by simp [φ, vec]
        rw [hval] at hker
        have hc1 := congrArg (fun q : Polynomial K ↦ q.coeff 1) hker
        simp [hi₀] at hc1 }

/-- For any degree-`d` homogeneous polynomial `f ∈ K[X₀, …, Xₙ]`, `mvProjRayPoint K v hv ∈ D₊(f)`
holds if and only if `f(v₀, …, vₙ) ≠ 0`. -/
theorem mvProjRayPoint_mem_basicOpen_iff {n : ℕ} (K : Type u) [Field K]
    (v : Fin (n + 1) → K) (hv : ∃ i, v i ≠ 0)
    {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    mvProjRayPoint K v hv ∈
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) f ↔
      MvPolynomial.eval v f ≠ 0 := by
  rw [Proj.mem_basicOpen]
  change MvPolynomial.aeval (fun i : Fin (n + 1) ↦ Polynomial.C (v i) * Polynomial.X) f ≠ 0 ↔
    MvPolynomial.eval v f ≠ 0
  rw [aeval_C_mul_X_of_isHomogeneous v hf]
  refine ⟨fun h hev ↦ h (by simp [hev]), fun hev h ↦ hev ?_⟩
  simpa using congrArg (fun q : Polynomial K ↦ q.coeff d) h

/-- For any degree-`d` homogeneous polynomial `f`, membership in
`(mvProjRayPoint K v hv).asHomogeneousIdeal` is equivalent to `f(v₀, …, vₙ) = 0`. -/
theorem mem_asHomogeneousIdeal_mvProjRayPoint_iff {n : ℕ} (K : Type u) [Field K]
    (v : Fin (n + 1) → K) (hv : ∃ i, v i ≠ 0)
    {f : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ (mvProjRayPoint K v hv).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0 :=
  not_iff_not.mp (mvProjRayPoint_mem_basicOpen_iff K v hv hf)

/-- Active coordinate index support `{j ∈ {0, …, m - 1} | v j ≠ 0} ⊆ ℕ` of `v : Fin m → K`. -/
noncomputable def rayCoordSupport {m : ℕ} {K : Type*} [Zero K] (v : Fin m → K) : Finset ℕ := by
  classical exact (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).image Fin.val

/-- Explicit `Finset` description of `rayCoordSupport v` for any decidable nonvanishing
predicate. -/
lemma rayCoordSupport_def {m : ℕ} {K : Type*} [Zero K] (v : Fin m → K)
    [DecidablePred fun i : Fin m ↦ v i ≠ 0] :
    rayCoordSupport v = (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).image Fin.val := by
  dsimp only [rayCoordSupport]; congr!

/-- A natural number `j` lies in `rayCoordSupport v` iff `j = i` for some `i : Fin m` with
`v i ≠ 0`. -/
@[simp, grind =]
theorem mem_rayCoordSupport_iff {m : ℕ} {K : Type*} [Zero K] (v : Fin m → K) (j : ℕ) :
    j ∈ rayCoordSupport v ↔ ∃ i : Fin m, v i ≠ 0 ∧ (i : ℕ) = j := by
  classical rw [rayCoordSupport_def]; simp

/-- The binary quadric discriminant `Δ = a₁² - 4 a₀ a₂ ∈ R[a₀, a₁, a₂]` on `ℙ²_R`. -/
noncomputable def binaryQuadricDiscriminant (R : Type u) [CommRing R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 0 * MvPolynomial.X 2

/-- Definitional expansion of `binaryQuadricDiscriminant R` as `X₁² - 4 X₀ X₂`. -/
lemma binaryQuadricDiscriminant_def (R : Type u) [CommRing R] :
    binaryQuadricDiscriminant R =
      MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 0 * MvPolynomial.X 2 := (rfl)

/-- `binaryQuadricDiscriminant R` is homogeneous of total degree `2`. -/
theorem isHomogeneous_binaryQuadricDiscriminant (R : Type u) [CommRing R] :
    (binaryQuadricDiscriminant R).IsHomogeneous 2 := by
  rw [binaryQuadricDiscriminant_def]
  have h1 : (MvPolynomial.X (1 : Fin 3) ^ 2 : MvPolynomial (Fin 3) R).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X R (1 : Fin 3)).pow 2
  have h4 : (4 : MvPolynomial (Fin 3) R).IsHomogeneous 0 := by
    rw [← map_ofNat MvPolynomial.C 4]; exact MvPolynomial.isHomogeneous_C _ _
  have h02 : (4 * MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (2 : Fin 3) :
      MvPolynomial (Fin 3) R).IsHomogeneous 2 := by
    simpa using (h4.mul (MvPolynomial.isHomogeneous_X R 0)).mul (MvPolynomial.isHomogeneous_X R 2)
  exact h1.sub h02

/-- Evaluation of `binaryQuadricDiscriminant R` at `v : Fin 3 → R` is `v 1 ^ 2 - 4 * v 0 * v 2`. -/
@[simp, grind =]
theorem eval_binaryQuadricDiscriminant {R : Type u} [CommRing R] (v : Fin 3 → R) :
    MvPolynomial.eval v (binaryQuadricDiscriminant R) = v 1 ^ 2 - 4 * v 0 * v 2 := by
  simp [binaryQuadricDiscriminant_def]

/-- The discriminant semistable open locus `U^{\mathrm{ss}}_Δ = D₊(Δ) ⊆ ℙ²_R`. -/
noncomputable def binaryQuadricSemistableOpen (R : Type u) [CommRing R] :
    (MvProjSpace 2 R).Opens :=
  Proj.semistableOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) {binaryQuadricDiscriminant R}

/-- Definitional expansion of `binaryQuadricSemistableOpen R` via `Proj.semistableOpen`. -/
lemma binaryQuadricSemistableOpen_def (R : Type u) [CommRing R] :
    binaryQuadricSemistableOpen R =
      Proj.semistableOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        {binaryQuadricDiscriminant R} := (rfl)

/-- The binary quadric semistable open locus equals the basic open `D₊(Δ)` in `ℙ²_R`. -/
@[simp, grind =]
theorem binaryQuadricSemistableOpen_eq_basicOpen (R : Type u) [CommRing R] :
    binaryQuadricSemistableOpen R =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R)
        (binaryQuadricDiscriminant R) := by
  simp [binaryQuadricSemistableOpen_def]

/-- Over a field `K`, `[v₀ : v₁ : v₂] ∈ ℙ²_K` lies in `binaryQuadricSemistableOpen K` if and only if
`v₁² - 4 v₀ v₂ ≠ 0`. -/
theorem binaryQuadricPoint_mem_semistableOpen_iff (K : Type u) [Field K] (v : Fin 3 → K)
    (hv : ∃ i : Fin 3, v i ≠ 0) :
    mvProjRayPoint K v hv ∈ binaryQuadricSemistableOpen K ↔
      v 1 ^ 2 - 4 * v 0 * v 2 ≠ 0 := by
  rw [binaryQuadricSemistableOpen_eq_basicOpen,
    mvProjRayPoint_mem_basicOpen_iff K v hv (isHomogeneous_binaryQuadricDiscriminant K),
    eval_binaryQuadricDiscriminant]

/-- Over a field `K`, `[v₀ : v₁ : v₂] ∈ ℙ²_K` lies in the discriminant nullcone `V₊(Δ)` if and only
if `v₁² - 4 v₀ v₂ = 0`. -/
theorem binaryQuadricPoint_mem_nullcone_iff (K : Type u) [Field K] (v : Fin 3 → K)
    (hv : ∃ i : Fin 3, v i ≠ 0) :
    mvProjRayPoint K v hv ∈
        Proj.nullcone (MvPolynomial.homogeneousSubmodule (Fin 3) K)
          {binaryQuadricDiscriminant K} ↔
      v 1 ^ 2 - 4 * v 0 * v 2 = 0 := by
  rw [Proj.nullcone_eq_compl_semistableOpen, Set.mem_compl_iff, ← binaryQuadricSemistableOpen_def,
    SetLike.mem_coe, binaryQuadricPoint_mem_semistableOpen_iff, not_not]

/-- Over every field `K`, the hyperbolic form `[0 : 1 : 0]` (`X₀ X₁`) lies in
`binaryQuadricSemistableOpen K` with active coordinate support `{1}`. -/
theorem hyperbolicQuadricPoint_mem_semistableOpen (K : Type u) [Field K] :
    mvProjRayPoint K ![0, 1, 0] ⟨1, one_ne_zero⟩ ∈ binaryQuadricSemistableOpen K ∧
      rayCoordSupport (![(0 : K), 1, 0]) = {1} := by
  refine ⟨by rw [binaryQuadricPoint_mem_semistableOpen_iff]; simp, ?_⟩
  ext j; simp only [mem_rayCoordSupport_iff, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi, h⟩ ↦ by subst h; fin_cases i <;> simp at hi ⊢,
    fun h ↦ by subst h; exact ⟨1, one_ne_zero, rfl⟩⟩

/-- Over every field `K`, the double-root square `[1 : 0 : 0]` (`X₀²`) lies in the discriminant
nullcone outside `binaryQuadricSemistableOpen K` with active coordinate support `{0}`. -/
theorem doubleRootQuadricPoint_mem_nullcone (K : Type u) [Field K] :
    mvProjRayPoint K ![1, 0, 0] ⟨0, one_ne_zero⟩ ∈
        Proj.nullcone (MvPolynomial.homogeneousSubmodule (Fin 3) K)
          {binaryQuadricDiscriminant K} ∧
      mvProjRayPoint K ![1, 0, 0] ⟨0, one_ne_zero⟩ ∉ binaryQuadricSemistableOpen K ∧
      rayCoordSupport (![(1 : K), 0, 0]) = {0} := by
  refine ⟨by rw [binaryQuadricPoint_mem_nullcone_iff]; simp,
    by rw [binaryQuadricPoint_mem_semistableOpen_iff]; simp, ?_⟩
  ext j; simp only [mem_rayCoordSupport_iff, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi, h⟩ ↦ by subst h; fin_cases i <;> simp at hi ⊢,
    fun h ↦ by subst h; exact ⟨0, one_ne_zero, rfl⟩⟩

/-- Over every field `K` with `(2 : K) ≠ 0`, the nondegenerate form `[1 : 0 : 1]` (`X₀² + X₁²`)
lies in `binaryQuadricSemistableOpen K` with active coordinate support `{0, 2}`. -/
theorem nondegenerateQuadricPoint_mem_semistableOpen (K : Type u) [Field K]
    (hchar : (2 : K) ≠ 0) :
    mvProjRayPoint K ![1, 0, 1] ⟨0, one_ne_zero⟩ ∈ binaryQuadricSemistableOpen K ∧
      rayCoordSupport (![(1 : K), 0, 1]) = {0, 2} := by
  refine ⟨?_, ?_⟩
  · rw [binaryQuadricPoint_mem_semistableOpen_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h4 : (4 : K) = 2 * 2 := by norm_num
    rw [zero_pow two_ne_zero, zero_sub, mul_one, mul_one, neg_ne_zero, h4]
    exact mul_ne_zero hchar hchar
  · ext j; simp only [mem_rayCoordSupport_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨i, hi, h⟩ ↦ by subst h; fin_cases i <;> simp at hi ⊢, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, one_ne_zero, rfl⟩
    · exact ⟨2, one_ne_zero, rfl⟩

end RayPointsAndBinaryQuadrics

end AlgebraicGeometry
