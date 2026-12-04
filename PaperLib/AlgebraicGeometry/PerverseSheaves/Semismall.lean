module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension

import TauCeti.AlgebraicGeometry.Birational.Irreducible

/-!
# Fiber-Dimension Strata, Semismall and Small Morphisms, and Birational Loci

This module develops the geometric theory of fiber-dimension strata, Goresky–MacPherson semismall
and small scheme morphisms, and birational dense open isomorphism loci avoiding proper closed
families:

* **Fiber-dimension strata (`AlgebraicGeometry.fiberDimLocus`)**:
  For a morphism of schemes `f : X ⟶ Y` and `k : ℕ`, `AlgebraicGeometry.fiberDimLocus f k` is the
  upper-level set `{y : Y | (k : WithBot ℕ∞) ≤ topologicalKrullDim (f.fiber y)}` of scheme-theoretic
  fibers of Krull dimension at least `k`. Via `f.fiberHomeo y`, membership is equivalent to the
  set-theoretic fiber bound `(k : WithBot ℕ∞) ≤ topologicalKrullDim (f ⁻¹' {y})`, the strata nest
  antitonically (`k₁ ≤ k₂ → fiberDimLocus f k₂ ⊆ fiberDimLocus f k₁`), `fiberDimLocus f 0 =
  Set.range f`, and `fiberDimLocus f k = ∅` whenever `TauCeti.AlgebraicGeometry.RelativeDimensionLE
  d f` and `d < k`.
* **Semismall and small morphisms (`AlgebraicGeometry.IsSemismall`,
  `AlgebraicGeometry.IsSmallMorphism`)**:
  `IsSemismall f` asserts `∀ k : ℕ, topologicalKrullDim (fiberDimLocus f k) + 2 * k ≤
  topologicalKrullDim X` in `WithBot ℕ∞` (where `⊥ + 2 * k = ⊥` handles empty strata without
  totalized clamping), while `IsSmallMorphism f` extends `IsSemismall f` with strict inequality
  `topologicalKrullDim (fiberDimLocus f k) + 2 * k < topologicalKrullDim X` for every `k ≥ 1` with
  `(fiberDimLocus f k).Nonempty`. Every semismall morphism satisfies `topologicalKrullDim
  (Set.range f) ≤ topologicalKrullDim X` (hence `topologicalKrullDim Y ≤ topologicalKrullDim X`
  when surjective), and every morphism with `RelativeDimensionLE 0 f` and `topologicalKrullDim
  (Set.range f) ≤ topologicalKrullDim X`—in particular every preimmersion, open immersion, closed
  immersion, and isomorphism—is small and semismall.
* **Irreducible dimension rigidity and birational isomorphism loci avoiding proper closeds**:
  On an irreducible topological space `Y` of finite Krull dimension (`topologicalKrullDim Y ≠ ⊤`),
  any closed subset `C ⊆ Y` with `topologicalKrullDim C = topologicalKrullDim Y` equals `Set.univ`.
  When `Y` is also Noetherian and `Z : ι → Set Y` (`[Finite ι]`) is a finite family of proper closed
  subsets, `(⋃ i, Z i)ᶜ` is open, dense, and nonempty with `topologicalKrullDim (⋃ i, Z i) <
  topologicalKrullDim Y`. Consequently, for any modification `f : X ⟶ Y`
  (`TauCeti.AlgebraicGeometry.IsModification f`) over such a scheme `Y`, there exists a dense open
  subscheme `U : Y.Opens` disjoint from every `Z i` with dense preimage `f ⁻¹ᵁ U` over which
  `f ∣_ U` is an isomorphism.
* **Sharpness witnesses**:
  (i) The open immersion `𝔾_{m,ℚ} = Spec(ℚ[T, T⁻¹]) ↪ 𝔸¹_ℚ = Spec(ℚ[T])` is small and semismall on
  a `1`-dimensional source; (ii) the structural projection `𝔸¹_ℚ → Spec(ℚ)` is not semismall;
  (iii) `Spec.map` of `RingHom.prodMap (algebraMap ℚ ℚ[X]) (RingHom.id (MvPolynomial (Fin 2) ℚ))`
  from `Spec(ℚ[X] × ℚ[X₁, X₂])` to `Spec(ℚ × ℚ[X₁, X₂])` is semismall (`dim X = 2`, `dim Y₁ + 2 =
  0 + 2 ≤ 2`) yet not small (`2 ≮ 2`).

## Main declarations

* `AlgebraicGeometry.fiberDimLocus`, `AlgebraicGeometry.mem_fiberDimLocus_iff`,
  `AlgebraicGeometry.mem_fiberDimLocus_iff_preimage`,
  `AlgebraicGeometry.fiberDimLocus_anti`, `AlgebraicGeometry.fiberDimLocus_zero`,
  `AlgebraicGeometry.fiberDimLocus_eq_empty_of_relativeDimensionLE`:
  fiber-dimension strata and their nesting, range, and vanishing laws.
* `AlgebraicGeometry.IsSemismall`, `AlgebraicGeometry.isSemismall_iff`,
  `AlgebraicGeometry.IsSmallMorphism`, `AlgebraicGeometry.isSmallMorphism_iff`,
  `AlgebraicGeometry.IsSemismall.topologicalKrullDim_range_le`,
  `AlgebraicGeometry.IsSemismall.topologicalKrullDim_target_le_of_surjective`,
  `AlgebraicGeometry.IsSmallMorphism.of_relativeDimensionLE_zero`,
  `AlgebraicGeometry.IsSmallMorphism.of_isPreimmersion`,
  `AlgebraicGeometry.IsSemismall.of_isPreimmersion`:
  semismall and small morphism classes, range/surjective dimension bounds, and preimmersion
  instances.
* `TopologicalSpace.eq_univ_of_isClosed_of_topologicalKrullDim_eq`,
  `TopologicalSpace.isOpen_dense_nonempty_compl_iUnion_of_proper_isClosed`,
  `AlgebraicGeometry.exists_dense_opens_disjoint_and_isIso_morphismRestrict`:
  irreducible closed-subset rigidity, finite proper-closed avoidance, and birational modification
  isomorphism loci avoiding proper closed families.
* `AlgebraicGeometry.torusToAffineLineRat`,
  `AlgebraicGeometry.topologicalKrullDim_torusRat`,
  `AlgebraicGeometry.isSmallMorphism_torusToAffineLineRat`,
  `AlgebraicGeometry.isSemismall_torusToAffineLineRat`,
  `AlgebraicGeometry.affineLineToSpecRat`,
  `AlgebraicGeometry.not_isSemismall_affineLineToSpecRat`,
  `AlgebraicGeometry.prodLinePlaneToPointPlaneRat`,
  `AlgebraicGeometry.isSemismall_prodLinePlaneToPointPlaneRat`,
  `AlgebraicGeometry.not_isSmallMorphism_prodLinePlaneToPointPlaneRat`:
  concrete sharpness witnesses separating small, semismall, and non-semismall morphisms.
-/

public section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Order Polynomial

universe u

/-! ### Irreducible Krull dimension rigidity and proper-closed avoidance -/

namespace TopologicalSpace

section IrreducibleRigidity

variable {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y]

/-- On an irreducible topological space `Y` of finite Krull dimension (`topologicalKrullDim Y ≠ ⊤`),
every closed subset `C ⊆ Y` satisfying `topologicalKrullDim C = topologicalKrullDim Y` equals
`Set.univ`. -/
theorem eq_univ_of_isClosed_of_topologicalKrullDim_eq (hY : topologicalKrullDim Y ≠ ⊤)
    {C : Set Y} (hC : IsClosed C) (hdim : topologicalKrullDim C = topologicalKrullDim Y) :
    C = Set.univ := by
  by_contra hne
  exact (hC.topologicalKrullDim_lt hne hY).ne hdim

/-- On an irreducible topological space `Y` of finite Krull dimension
(`topologicalKrullDim Y ≠ ⊤`), for any finite family `Z : ι → Set Y` of proper closed subsets of
`Y`, the complement `(⋃ i, Z i)ᶜ` is open, dense, and nonempty, and
`topologicalKrullDim (⋃ i, Z i) < topologicalKrullDim Y`. -/
theorem isOpen_dense_nonempty_compl_iUnion_of_proper_isClosed
    (hY : topologicalKrullDim Y ≠ ⊤) {ι : Type*} [Finite ι] {Z : ι → Set Y}
    (hZ : ∀ i, IsClosed (Z i)) (hproper : ∀ i, Z i ≠ Set.univ) :
    IsOpen (⋃ i, Z i)ᶜ ∧ Dense (⋃ i, Z i)ᶜ ∧ ((⋃ i, Z i)ᶜ : Set Y).Nonempty ∧
      topologicalKrullDim ↥(⋃ i, Z i) < topologicalKrullDim Y := by
  have hclosed : IsClosed (⋃ i, Z i) := isClosed_iUnion_of_finite hZ
  have hopen : IsOpen (⋃ i, Z i)ᶜ := hclosed.isOpen_compl
  have hne_univ : (⋃ i, Z i) ≠ Set.univ := by
    classical
    let : Fintype ι := Fintype.ofFinite ι
    intro huniv
    obtain ⟨W, hW, hWuniv⟩ := isIrreducible_iff_sUnion_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ Y) (Finset.univ.image Z)
      (by simp [hZ]) (by simp [huniv])
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hW
    obtain ⟨i, rfl⟩ := hW
    exact hproper i (Set.univ_subset_iff.mp hWuniv)
  have hne : ((⋃ i, Z i)ᶜ : Set Y).Nonempty := Set.nonempty_compl.mpr hne_univ
  have hdense : Dense (⋃ i, Z i)ᶜ := hopen.dense hne
  exact ⟨hopen, hdense, hne, hclosed.topologicalKrullDim_lt hne_univ hY⟩

end IrreducibleRigidity

end TopologicalSpace

/-! ### Fiber-dimension strata and semismall and small scheme morphisms -/

namespace AlgebraicGeometry

section FiberDimLocus

variable {X Y : Scheme.{u}}

/-- The `k`-th *fiber-dimension locus* `Y_k(f) = {y ∈ Y | dim f⁻¹(y) ≥ k}` of a morphism of
schemes `f : X ⟶ Y`, measured using the topological Krull dimension of the scheme-theoretic fiber
`f.fiber y`. -/
def fiberDimLocus (f : X ⟶ Y) (k : ℕ) : Set Y :=
  {y : Y | ((k : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (f.fiber y)}

/-- Unfolded definition of `AlgebraicGeometry.fiberDimLocus`. -/
theorem fiberDimLocus_def (f : X ⟶ Y) (k : ℕ) :
    fiberDimLocus f k = {y : Y | ((k : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (f.fiber y)} := by
  rfl

/-- Membership characterization of `AlgebraicGeometry.fiberDimLocus`: a point `y : Y` lies in
`fiberDimLocus f k` if and only if the scheme-theoretic fiber `f.fiber y` has Krull dimension at
least `k`. -/
@[simp, grind =]
theorem mem_fiberDimLocus_iff {f : X ⟶ Y} {k : ℕ} {y : Y} :
    y ∈ fiberDimLocus f k ↔ ((k : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (f.fiber y) := by
  rfl

/-- Via the homeomorphism `f.fiberHomeo y : f.fiber y ≃ₜ f ⁻¹' {y}`, a point `y : Y` lies in
`fiberDimLocus f k` if and only if the set-theoretic fiber `f ⁻¹' {y}` has Krull dimension at least
`k`. -/
theorem mem_fiberDimLocus_iff_preimage {f : X ⟶ Y} {k : ℕ} {y : Y} :
    y ∈ fiberDimLocus f k ↔ ((k : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (f ⁻¹' {y}) := by
  rw [mem_fiberDimLocus_iff, (f.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq]

/-- Set-theoretic fiber characterization of `AlgebraicGeometry.fiberDimLocus`. -/
theorem fiberDimLocus_eq_preimage (f : X ⟶ Y) (k : ℕ) :
    fiberDimLocus f k = {y : Y | ((k : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (f ⁻¹' {y})} := by
  ext y
  exact mem_fiberDimLocus_iff_preimage

/-- Antitonicity of fiber-dimension strata: `k₁ ≤ k₂` implies
`fiberDimLocus f k₂ ⊆ fiberDimLocus f k₁`. -/
theorem fiberDimLocus_anti (f : X ⟶ Y) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    fiberDimLocus f k₂ ⊆ fiberDimLocus f k₁ := by
  intro y hy
  rw [mem_fiberDimLocus_iff] at hy ⊢
  exact (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hk)).trans hy

/-- The `0`-th fiber-dimension locus `fiberDimLocus f 0` coincides with the set-theoretic image
`Set.range f`. -/
@[simp]
theorem fiberDimLocus_zero (f : X ⟶ Y) :
    fiberDimLocus f 0 = Set.range f := by
  ext y
  rw [mem_fiberDimLocus_iff_preimage]
  change (0 : WithBot ℕ∞) ≤ Order.krullDim (IrreducibleCloseds (f ⁻¹' {y})) ↔ y ∈ Set.range f
  rw [Order.krullDim_nonneg_iff]
  constructor
  · rintro ⟨Z⟩
    obtain ⟨⟨x, hx⟩, -⟩ := Z.isIrreducible.nonempty
    exact ⟨x, Set.mem_singleton_iff.mp hx⟩
  · rintro ⟨x, rfl⟩
    let pt : f ⁻¹' {f x} := ⟨x, rfl⟩
    exact ⟨⟨closure ({pt} : Set (f ⁻¹' {f x})), isIrreducible_singleton.closure, isClosed_closure⟩⟩

/-- If `f : X ⟶ Y` has relative dimension at most `d`
(`TauCeti.AlgebraicGeometry.RelativeDimensionLE d f`), then `fiberDimLocus f k = ∅` for `k > d`. -/
theorem fiberDimLocus_eq_empty_of_relativeDimensionLE {d k : ℕ} (f : X ⟶ Y)
    [TauCeti.AlgebraicGeometry.RelativeDimensionLE d f] (hdk : d < k) :
    fiberDimLocus f k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_fiberDimLocus_iff] at hy
  have hle := TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le (d := d)
    (f := f) y
  have hk := hy.trans hle
  exact (not_le_of_gt hdk) (Nat.cast_le.mp (WithBot.coe_le_coe.mp hk))

end FiberDimLocus

section SemismallAndSmall

variable {X Y : Scheme.{u}}

private lemma topologicalKrullDim_empty_set {α : Type*} [TopologicalSpace α] :
    topologicalKrullDim (∅ : Set α) = ⊥ := by
  change Order.krullDim (IrreducibleCloseds (∅ : Set α)) = ⊥
  have : IsEmpty (IrreducibleCloseds (∅ : Set α)) :=
    ⟨fun Z ↦ by obtain ⟨x, -⟩ := Z.isIrreducible.nonempty; exact x.2⟩
  exact Order.krullDim_eq_bot

private lemma topologicalKrullDim_singleton_eq_zero {α : Type*} [TopologicalSpace α] (a : α) :
    topologicalKrullDim ({a} : Set α) = 0 := by
  have : Subsingleton ({a} : Set α) := inferInstance
  have : DiscreteTopology ({a} : Set α) := Subsingleton.discreteTopology
  refine le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) ?_
  let pt : ({a} : Set α) := ⟨a, rfl⟩
  change 0 ≤ Order.krullDim (IrreducibleCloseds ({a} : Set α))
  have : Nonempty (IrreducibleCloseds ({a} : Set α)) :=
    ⟨⟨closure ({pt} : Set ({a} : Set α)), isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- A morphism of schemes `f : X ⟶ Y` is *semismall* (in the sense of Goresky–MacPherson) if
`topologicalKrullDim (fiberDimLocus f k) + 2 * k ≤ topologicalKrullDim X` holds in `WithBot ℕ∞`
for every `k : ℕ`. -/
@[mk_iff]
class IsSemismall (f : X ⟶ Y) : Prop where
  /-- Every fiber-dimension stratum `fiberDimLocus f k` satisfies `dim Y_k(f) + 2 k ≤ dim X`. -/
  topologicalKrullDim_fiberDimLocus_add_le :
    ∀ k : ℕ,
      topologicalKrullDim (fiberDimLocus f k) + ((2 * k : ℕ∞) : WithBot ℕ∞) ≤
        topologicalKrullDim X

/-- A morphism of schemes `f : X ⟶ Y` is *small* (in the sense of Goresky–MacPherson) if `f` is
semismall and every nonempty positive-dimensional fiber stratum (`1 ≤ k`) satisfies the strict
inequality `topologicalKrullDim (fiberDimLocus f k) + 2 * k < topologicalKrullDim X`. -/
@[mk_iff]
class IsSmallMorphism (f : X ⟶ Y) : Prop extends IsSemismall f where
  /-- Every nonempty stratum `fiberDimLocus f k` (`1 ≤ k`) satisfies `dim Y_k(f) + 2 k < dim X`. -/
  topologicalKrullDim_fiberDimLocus_add_lt :
    ∀ k : ℕ, 1 ≤ k → (fiberDimLocus f k).Nonempty →
      topologicalKrullDim (fiberDimLocus f k) + ((2 * k : ℕ∞) : WithBot ℕ∞) <
        topologicalKrullDim X

/-- If `f : X ⟶ Y` is semismall, its image `Set.range f` has Krull dimension at most
`topologicalKrullDim X`. -/
theorem IsSemismall.topologicalKrullDim_range_le (f : X ⟶ Y) [IsSemismall f] :
    topologicalKrullDim (Set.range f) ≤ topologicalKrullDim X := by
  have h0 := IsSemismall.topologicalKrullDim_fiberDimLocus_add_le (f := f) 0
  rw [fiberDimLocus_zero, Nat.cast_zero, mul_zero, WithBot.coe_zero, add_zero] at h0
  exact h0

/-- If `f : X ⟶ Y` is semismall and surjective, then `topologicalKrullDim Y ≤
topologicalKrullDim X`. -/
theorem IsSemismall.topologicalKrullDim_target_le_of_surjective (f : X ⟶ Y) [IsSemismall f]
    [Surjective f] :
    topologicalKrullDim Y ≤ topologicalKrullDim X := by
  have hrange : Set.range f = Set.univ := Set.range_eq_univ.mpr f.surjective
  rw [← (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq, ← hrange]
  exact IsSemismall.topologicalKrullDim_range_le f

/-- Any morphism `f : X ⟶ Y` of relative dimension at most `0` whose image satisfies
`topologicalKrullDim (Set.range f) ≤ topologicalKrullDim X` is small (and hence semismall). -/
theorem IsSmallMorphism.of_relativeDimensionLE_zero (f : X ⟶ Y)
    [TauCeti.AlgebraicGeometry.RelativeDimensionLE 0 f]
    (hrange : topologicalKrullDim (Set.range f) ≤ topologicalKrullDim X) :
    IsSmallMorphism f where
  topologicalKrullDim_fiberDimLocus_add_le k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [fiberDimLocus_zero, Nat.cast_zero, mul_zero, WithBot.coe_zero, add_zero]
      exact hrange
    · rw [fiberDimLocus_eq_empty_of_relativeDimensionLE f hk,
        topologicalKrullDim_empty_set, WithBot.bot_add]
      exact bot_le
  topologicalKrullDim_fiberDimLocus_add_lt k hk hne := by
    rw [fiberDimLocus_eq_empty_of_relativeDimensionLE f hk] at hne
    exact absurd hne Set.not_nonempty_empty

/-- Every preimmersion `f : X ⟶ Y` (including every open immersion, closed immersion, and
isomorphism) is a small morphism. -/
instance (priority := 100) IsSmallMorphism.of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] :
    IsSmallMorphism f := by
  have hrel : TauCeti.AlgebraicGeometry.RelativeDimensionLE 0 f := by
    rw [TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_topologicalKrullDim_preimage_le]
    intro y
    have : Subsingleton (f ⁻¹' {y}) :=
      ⟨fun a b ↦ Subtype.ext (f.isEmbedding.injective (a.2.trans b.2.symm))⟩
    have : DiscreteTopology (f ⁻¹' {y}) := Subsingleton.discreteTopology
    exact_mod_cast topologicalKrullDim_zero_of_discreteTopology (f ⁻¹' {y})
  exact IsSmallMorphism.of_relativeDimensionLE_zero f
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion f).le

/-- Every preimmersion `f : X ⟶ Y` (including every open immersion, closed immersion, and
isomorphism) is semismall. -/
instance (priority := 100) IsSemismall.of_isPreimmersion (f : X ⟶ Y) [IsPreimmersion f] :
    IsSemismall f :=
  inferInstance

end SemismallAndSmall

/-! ### Birational modification isomorphism loci avoiding proper closed families -/

section BirationalModificationLoci

/-- Given a modification `f : X ⟶ Y` (`TauCeti.AlgebraicGeometry.IsModification f`) onto an
irreducible scheme `Y` of finite Krull dimension (`topologicalKrullDim Y ≠ ⊤`) and any
finite family `Z : ι → Set Y` of proper closed subsets of `Y`, there exists a dense open subscheme
`U : Y.Opens` disjoint from every `Z i` whose preimage `f ⁻¹ᵁ U` is dense in `X` and over which
`f ∣_ U` is an isomorphism. -/
theorem exists_dense_opens_disjoint_and_isIso_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    [TauCeti.AlgebraicGeometry.IsModification f] [IrreducibleSpace Y]
    (hY : topologicalKrullDim Y ≠ ⊤) {ι : Type*} [Finite ι] {Z : ι → Set Y}
    (hZ : ∀ i, IsClosed (Z i)) (hproper : ∀ i, Z i ≠ Set.univ) :
    ∃ U : Y.Opens, (∀ i, Disjoint (U : Set Y) (Z i)) ∧ Dense (U : Set Y) ∧
      Dense (f ⁻¹ᵁ U : Set X) ∧ IsIso (f ∣_ U) := by
  have hirrX : IrreducibleSpace X :=
    (TauCeti.AlgebraicGeometry.IsModification.birational f).irreducibleSpace
  obtain ⟨U₀, hdU₀, _, hIso₀⟩ :=
    TauCeti.AlgebraicGeometry.IsModification.exists_isIso_morphismRestrict (f := f)
  obtain ⟨hWopen, hWdense, _, _⟩ :=
    TopologicalSpace.isOpen_dense_nonempty_compl_iUnion_of_proper_isClosed hY hZ hproper
  let W : Y.Opens := ⟨(⋃ i, Z i)ᶜ, hWopen⟩
  let U : Y.Opens := U₀ ⊓ W
  have hdU : Dense (U : Set Y) := hdU₀.inter_of_isOpen_left hWdense U₀.isOpen
  have hdisj : ∀ i, Disjoint (U : Set Y) (Z i) := by
    intro i
    refine Set.disjoint_left.mpr fun y hyU hyZ ↦ hyU.2 ?_
    exact Set.mem_iUnion.mpr ⟨i, hyZ⟩
  obtain ⟨y, hyU⟩ := hdU.nonempty
  let y₀ : U₀ := ⟨y, hyU.1⟩
  let x₀ : (f ⁻¹ᵁ U₀ : X.Opens) := (asIso (f ∣_ U₀)).inv y₀
  have hx₀_eq : (f ∣_ U₀) x₀ = y₀ := by
    have hcomp := (asIso (f ∣_ U₀)).inv_hom_id
    exact congr(($hcomp : U₀.toScheme ⟶ U₀.toScheme) y₀)
  have hx₀U : x₀.1 ∈ f ⁻¹ᵁ U := by
    have hfx : f x₀.1 = y := by
      have := congrArg (U₀.ι ·) hx₀_eq
      rwa [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply] at this
    change f x₀.1 ∈ (U : Set Y)
    rwa [hfx]
  have hdfU : Dense (f ⁻¹ᵁ U : Set X) := (f ⁻¹ᵁ U).isOpen.dense ⟨x₀.1, hx₀U⟩
  have hle : U ≤ U₀ := inf_le_left
  let V : U₀.toScheme.Opens := U₀.ι ⁻¹ᵁ U
  have hUV : U₀.ι ''ᵁ V = U := by
    ext z
    simp only [V, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hle h, h⟩⟩
  have hIsoV : IsIso (f ∣_ U₀ ∣_ V) := inferInstance
  have hIsoU : IsIso (f ∣_ U) :=
    (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict f U₀ V ≪≫ morphismRestrictEq f hUV) |>.mp hIsoV
  exact ⟨U, hdisj, hdU, hdfU, hIsoU⟩

end BirationalModificationLoci

/-! ### Sharpness witnesses separating small, semismall, and non-semismall morphisms -/

section Witnesses

/-- The canonical open immersion `𝔾_{m,ℚ} = Spec(ℚ[X, X⁻¹]) ↪ 𝔸¹_ℚ = Spec(ℚ[X])`. -/
noncomputable def torusToAffineLineRat :
    Spec (.of (Localization.Away (Polynomial.X : ℚ[X]))) ⟶ Spec (.of ℚ[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))))

/-- Unfolded definition of `AlgebraicGeometry.torusToAffineLineRat`. -/
theorem torusToAffineLineRat_def :
    torusToAffineLineRat =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X])))) := by
  rfl

/-- `torusToAffineLineRat` is an open immersion of schemes. -/
scoped instance instIsOpenImmersionTorusToAffineLineRat : IsOpenImmersion torusToAffineLineRat :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of ℚ[X]) Polynomial.X

/-- The structural projection `𝔸¹_ℚ = Spec(ℚ[X]) ⟶ Spec(ℚ)`. -/
noncomputable def affineLineToSpecRat : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X]))

/-- Unfolded definition of `AlgebraicGeometry.affineLineToSpecRat`. -/
theorem affineLineToSpecRat_def :
    affineLineToSpecRat = Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])) := by
  rfl

private lemma locallyOfFiniteType_affineLineToSpecRat :
    LocallyOfFiniteType affineLineToSpecRat := by
  rw [affineLineToSpecRat_def, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The multiplicative group scheme `𝔾_{m,ℚ} = Spec(ℚ[X, X⁻¹])` is nonempty and has Krull
dimension `1`. -/
theorem topologicalKrullDim_torusRat :
    topologicalKrullDim (Spec (.of (Localization.Away (Polynomial.X : ℚ[X])))) = 1 := by
  have hft : LocallyOfFiniteType affineLineToSpecRat := locallyOfFiniteType_affineLineToSpecRat
  have hnt : Nontrivial (Localization.Away (Polynomial.X : ℚ[X])) := by
    refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
    rw [← map_zero (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))),
      ← map_one (algebraMap ℚ[X] (Localization.Away (Polynomial.X : ℚ[X]))),
      IsLocalization.eq_iff_exists (Submonoid.powers (Polynomial.X : ℚ[X]))] at h
    obtain ⟨⟨_, n, rfl⟩, hc⟩ := h
    simp only [mul_zero, mul_one] at hc
    exact pow_ne_zero n Polynomial.X_ne_zero hc.symm
  have hne : Nonempty (Spec (.of (Localization.Away (Polynomial.X : ℚ[X])))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Localization.Away (Polynomial.X : ℚ[X]))))
  have hirr : IrreducibleSpace (Spec (.of ℚ[X])) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum ℚ[X]))
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
    affineLineToSpecRat torusToAffineLineRat.isOpenEmbedding]
  change topologicalKrullDim (PrimeSpectrum ℚ[X]) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  rfl

/-- Witness (i): the open immersion `𝔾_{m,ℚ} ↪ 𝔸¹_ℚ` is a small morphism on a `1`-dimensional
source. -/
theorem isSmallMorphism_torusToAffineLineRat : IsSmallMorphism torusToAffineLineRat :=
  inferInstance

/-- Witness (i): the open immersion `𝔾_{m,ℚ} ↪ 𝔸¹_ℚ` is semismall. -/
theorem isSemismall_torusToAffineLineRat : IsSemismall torusToAffineLineRat :=
  inferInstance

/-- Witness (ii): the structural projection `𝔸¹_ℚ ⟶ Spec(ℚ)` is *not* semismall (`dim Y₁ + 2 = 2 >
1 = dim 𝔸¹_ℚ`). -/
theorem not_isSemismall_affineLineToSpecRat : ¬ IsSemismall affineLineToSpecRat := by
  intro hss
  have hdimX : topologicalKrullDim (Spec (.of ℚ[X])) = 1 := by
    change topologicalKrullDim (PrimeSpectrum ℚ[X]) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    rfl
  have hy1 : fiberDimLocus affineLineToSpecRat 1 = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true, mem_fiberDimLocus_iff_preimage]
    have hpre : affineLineToSpecRat ⁻¹' {y} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ Subsingleton.elim (α := PrimeSpectrum ℚ) _ _
    rw [hpre, (Homeomorph.Set.univ (Spec (.of ℚ[X]))).isHomeomorph.topologicalKrullDim_eq, hdimX]
    rfl
  have hdimY : topologicalKrullDim (Spec (.of ℚ)) = 0 := by
    change topologicalKrullDim (PrimeSpectrum ℚ) = 0
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  have hbound := IsSemismall.topologicalKrullDim_fiberDimLocus_add_le
    (f := affineLineToSpecRat) 1
  rw [hy1, (Homeomorph.Set.univ (Spec (.of ℚ))).isHomeomorph.topologicalKrullDim_eq,
    hdimY, hdimX] at hbound
  exact absurd hbound (by decide)

/-- The morphism `Spec(ℚ[X] × ℚ[X₁, X₂]) ⟶ Spec(ℚ × ℚ[X₁, X₂])` induced by
`RingHom.prodMap (algebraMap ℚ ℚ[X]) (RingHom.id (MvPolynomial (Fin 2) ℚ))`. -/
noncomputable def prodLinePlaneToPointPlaneRat :
    Spec (.of (ℚ[X] × MvPolynomial (Fin 2) ℚ)) ⟶
      Spec (.of (ℚ × MvPolynomial (Fin 2) ℚ)) :=
  Spec.map (CommRingCat.ofHom
    (RingHom.prodMap (algebraMap ℚ ℚ[X]) (RingHom.id (MvPolynomial (Fin 2) ℚ))))

/-- Unfolded definition of `AlgebraicGeometry.prodLinePlaneToPointPlaneRat`. -/
theorem prodLinePlaneToPointPlaneRat_def :
    prodLinePlaneToPointPlaneRat =
      Spec.map (CommRingCat.ofHom
        (RingHom.prodMap (algebraMap ℚ ℚ[X]) (RingHom.id (MvPolynomial (Fin 2) ℚ)))) := by
  rfl

private lemma topologicalKrullDim_sum_sameUniv {α β : Type u}
    [tα : TopologicalSpace α] [tβ : TopologicalSpace β] :
    topologicalKrullDim (α ⊕ β) = max (topologicalKrullDim α) (topologicalKrullDim β) := by
  let Y : Bool → Type u := fun b ↦ cond b α β
  let instT : ∀ b, TopologicalSpace (Y b) := fun b ↦ by cases b <;> assumption
  let emb : ∀ b, Y b → α ⊕ β := fun b ↦ by
    cases b
    · exact Sum.inr
    · exact Sum.inl
  have hemb : ∀ b, IsOpenEmbedding (emb b) := fun b ↦ by
    cases b
    · exact IsOpenEmbedding.inr
    · exact IsOpenEmbedding.inl
  have hcover : ∀ x : α ⊕ β, ∃ b : Bool, x ∈ Set.range (emb b) := by
    rintro (a | b)
    · exact ⟨true, a, rfl⟩
    · exact ⟨false, b, rfl⟩
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding emb hemb hcover, iSup_bool_eq]
  rfl

private lemma topologicalKrullDim_spec_prod {R S : Type u} [CommRing R] [CommRing S] :
    topologicalKrullDim (Spec (.of (R × S))) =
      max (ringKrullDim R) (ringKrullDim S) := by
  change topologicalKrullDim (PrimeSpectrum (R × S)) = max (ringKrullDim R) (ringKrullDim S)
  rw [PrimeSpectrum.primeSpectrumProdHomeo.isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_sum_sameUniv, PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]

private lemma ringKrullDim_mvPoly_fin2_rat :
    ringKrullDim (MvPolynomial (Fin 2) ℚ) = 2 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

private lemma topologicalKrullDim_source_prodLinePlane :
    topologicalKrullDim (Spec (.of (ℚ[X] × MvPolynomial (Fin 2) ℚ))) = 2 := by
  rw [topologicalKrullDim_spec_prod, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, ringKrullDim_mvPoly_fin2_rat]
  decide

private lemma topologicalKrullDim_target_prodLinePlane :
    topologicalKrullDim (Spec (.of (ℚ × MvPolynomial (Fin 2) ℚ))) = 2 := by
  rw [topologicalKrullDim_spec_prod, ringKrullDim_eq_zero_of_field, ringKrullDim_mvPoly_fin2_rat]
  decide

private lemma comap_prodMap_symm_inl {R₁ R₂ S₁ S₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    [CommSemiring S₁] [CommSemiring S₂] (φ₁ : R₁ →+* S₁) (φ₂ : R₂ →+* S₂)
    (q₁ : PrimeSpectrum S₁) :
    PrimeSpectrum.comap (RingHom.prodMap φ₁ φ₂)
      ((PrimeSpectrum.primeSpectrumProd S₁ S₂).symm (Sum.inl q₁)) =
      (PrimeSpectrum.primeSpectrumProd R₁ R₂).symm (Sum.inl (PrimeSpectrum.comap φ₁ q₁)) := by
  rw [PrimeSpectrum.primeSpectrumProd_symm_inl, PrimeSpectrum.primeSpectrumProd_symm_inl]
  ext ⟨a, b⟩
  simp

private lemma comap_prodMap_symm_inr {R₁ R₂ S₁ S₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    [CommSemiring S₁] [CommSemiring S₂] (φ₁ : R₁ →+* S₁) (φ₂ : R₂ →+* S₂)
    (q₂ : PrimeSpectrum S₂) :
    PrimeSpectrum.comap (RingHom.prodMap φ₁ φ₂)
      ((PrimeSpectrum.primeSpectrumProd S₁ S₂).symm (Sum.inr q₂)) =
      (PrimeSpectrum.primeSpectrumProd R₁ R₂).symm (Sum.inr (PrimeSpectrum.comap φ₂ q₂)) := by
  rw [PrimeSpectrum.primeSpectrumProd_symm_inr, PrimeSpectrum.primeSpectrumProd_symm_inr]
  ext ⟨a, b⟩
  simp

private noncomputable def targetInlPoint (y₀ : PrimeSpectrum ℚ) :
    Spec (.of (ℚ × MvPolynomial (Fin 2) ℚ)) :=
  (PrimeSpectrum.primeSpectrumProd ℚ (MvPolynomial (Fin 2) ℚ)).symm (Sum.inl y₀)

private noncomputable def targetInrPoint (q₂ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) :
    Spec (.of (ℚ × MvPolynomial (Fin 2) ℚ)) :=
  (PrimeSpectrum.primeSpectrumProd ℚ (MvPolynomial (Fin 2) ℚ)).symm (Sum.inr q₂)

private noncomputable def sourceInrPoint (q₂ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) :
    Spec (.of (ℚ[X] × MvPolynomial (Fin 2) ℚ)) :=
  (PrimeSpectrum.primeSpectrumProd ℚ[X] (MvPolynomial (Fin 2) ℚ)).symm (Sum.inr q₂)

private lemma preimage_prodLinePlane_inl (y₀ : PrimeSpectrum ℚ) :
    prodLinePlaneToPointPlaneRat ⁻¹' {targetInlPoint y₀} =
      (Set.range (PrimeSpectrum.comap (RingHom.fst ℚ[X] (MvPolynomial (Fin 2) ℚ))) :
        Set (Spec (.of (ℚ[X] × MvPolynomial (Fin 2) ℚ)))) := by
  ext p
  change PrimeSpectrum.comap
    (RingHom.prodMap (algebraMap ℚ ℚ[X]) (RingHom.id (MvPolynomial (Fin 2) ℚ))) p =
      (PrimeSpectrum.primeSpectrumProd ℚ (MvPolynomial (Fin 2) ℚ)).symm (Sum.inl y₀) ↔
      p ∈ Set.range (PrimeSpectrum.comap (RingHom.fst ℚ[X] (MvPolynomial (Fin 2) ℚ)))
  obtain ⟨q, rfl⟩ :=
    (PrimeSpectrum.primeSpectrumProd ℚ[X] (MvPolynomial (Fin 2) ℚ)).symm.surjective p
  rcases q with q₁ | q₂
  · rw [comap_prodMap_symm_inl]
    constructor
    · intro _
      exact ⟨q₁, (PrimeSpectrum.primeSpectrumProd_symm_inl q₁).symm⟩
    · intro _
      congr 2
      exact Subsingleton.elim (α := PrimeSpectrum ℚ) _ _
  · rw [comap_prodMap_symm_inr]
    constructor
    · intro h
      have hinj := (PrimeSpectrum.primeSpectrumProd ℚ (MvPolynomial (Fin 2) ℚ)).symm.injective h
      exact absurd hinj Sum.inr_ne_inl
    · rintro ⟨q₁, hq⟩
      rw [← PrimeSpectrum.primeSpectrumProd_symm_inl] at hq
      have hinj :=
        (PrimeSpectrum.primeSpectrumProd ℚ[X] (MvPolynomial (Fin 2) ℚ)).symm.injective hq
      exact absurd hinj Sum.inl_ne_inr

private lemma preimage_prodLinePlane_inr (q₂ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) :
    prodLinePlaneToPointPlaneRat ⁻¹' {targetInrPoint q₂} = {sourceInrPoint q₂} := by
  ext p
  change PrimeSpectrum.comap
    (RingHom.prodMap (algebraMap ℚ ℚ[X]) (RingHom.id (MvPolynomial (Fin 2) ℚ))) p =
      (PrimeSpectrum.primeSpectrumProd ℚ (MvPolynomial (Fin 2) ℚ)).symm (Sum.inr q₂) ↔
      p = (PrimeSpectrum.primeSpectrumProd ℚ[X] (MvPolynomial (Fin 2) ℚ)).symm (Sum.inr q₂)
  obtain ⟨q, rfl⟩ :=
    (PrimeSpectrum.primeSpectrumProd ℚ[X] (MvPolynomial (Fin 2) ℚ)).symm.surjective p
  rcases q with q₁ | q₂'
  · rw [comap_prodMap_symm_inl]
    constructor
    · intro h
      exact absurd ((PrimeSpectrum.primeSpectrumProd ℚ _).symm.injective h) Sum.inl_ne_inr
    · intro h
      exact absurd ((PrimeSpectrum.primeSpectrumProd ℚ[X] _).symm.injective h) Sum.inl_ne_inr
  · rw [comap_prodMap_symm_inr]
    have hid : PrimeSpectrum.comap (RingHom.id (MvPolynomial (Fin 2) ℚ)) q₂' = q₂' := by
      ext x; rfl
    rw [hid]
    exact ⟨fun h ↦ by
        have := Sum.inr.inj ((PrimeSpectrum.primeSpectrumProd ℚ _).symm.injective h)
        rw [this],
      fun h ↦ by
        have := Sum.inr.inj ((PrimeSpectrum.primeSpectrumProd ℚ[X] _).symm.injective h)
        rw [this]⟩

private lemma topologicalKrullDim_preimage_prodLinePlane_inl (y₀ : PrimeSpectrum ℚ) :
    topologicalKrullDim (prodLinePlaneToPointPlaneRat ⁻¹' {targetInlPoint y₀}) = 1 := by
  rw [preimage_prodLinePlane_inl]
  change topologicalKrullDim
    (Set.range (PrimeSpectrum.comap (RingHom.fst ℚ[X] (MvPolynomial (Fin 2) ℚ)))) = 1
  have hemb : IsClosedEmbedding (PrimeSpectrum.comap (RingHom.fst ℚ[X] (MvPolynomial (Fin 2) ℚ))) :=
    PrimeSpectrum.isClosedEmbedding_comap_fst
  rw [← hemb.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  rfl

private lemma topologicalKrullDim_preimage_prodLinePlane_inr
    (q₂ : PrimeSpectrum (MvPolynomial (Fin 2) ℚ)) :
    topologicalKrullDim (prodLinePlaneToPointPlaneRat ⁻¹' {targetInrPoint q₂}) = 0 := by
  rw [preimage_prodLinePlane_inr]
  exact topologicalKrullDim_singleton_eq_zero (sourceInrPoint q₂)

private lemma exists_targetInl_or_targetInr (y : Spec (.of (ℚ × MvPolynomial (Fin 2) ℚ))) :
    (∃ y₀, y = targetInlPoint y₀) ∨ (∃ q₂, y = targetInrPoint q₂) := by
  obtain ⟨s, hs⟩ :=
    (PrimeSpectrum.primeSpectrumProd ℚ (MvPolynomial (Fin 2) ℚ)).symm.surjective y
  rcases s with y₀ | q₂
  · exact Or.inl ⟨y₀, hs.symm⟩
  · exact Or.inr ⟨q₂, hs.symm⟩

private lemma fiberDimLocus_one_prodLinePlane :
    fiberDimLocus prodLinePlaneToPointPlaneRat 1 =
      {targetInlPoint (IsLocalRing.closedPoint ℚ)} := by
  ext y
  rw [mem_fiberDimLocus_iff_preimage, Set.mem_singleton_iff]
  rcases exists_targetInl_or_targetInr y with ⟨y₀, rfl⟩ | ⟨q₂, rfl⟩
  · rw [topologicalKrullDim_preimage_prodLinePlane_inl]
    have hy₀ : y₀ = IsLocalRing.closedPoint ℚ := Subsingleton.elim (α := PrimeSpectrum ℚ) _ _
    rw [hy₀]
    exact ⟨fun _ ↦ rfl, fun _ ↦ le_rfl⟩
  · rw [topologicalKrullDim_preimage_prodLinePlane_inr]
    refine ⟨fun h ↦ absurd h (by decide), fun h ↦ ?_⟩
    exact absurd ((PrimeSpectrum.primeSpectrumProd ℚ _).symm.injective h) Sum.inr_ne_inl

private lemma fiberDimLocus_ge_two_prodLinePlane {k : ℕ} (hk : 2 ≤ k) :
    fiberDimLocus prodLinePlaneToPointPlaneRat k = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  rw [mem_fiberDimLocus_iff_preimage] at hy
  rcases exists_targetInl_or_targetInr y with ⟨y₀, rfl⟩ | ⟨q₂, rfl⟩
  · rw [topologicalKrullDim_preimage_prodLinePlane_inl] at hy
    have hk1 : k ≤ 1 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hy)
    omega
  · rw [topologicalKrullDim_preimage_prodLinePlane_inr] at hy
    have hk0 : k ≤ 0 := Nat.cast_le.mp (WithBot.coe_le_coe.mp hy)
    omega

/-- Witness (iii): `prodLinePlaneToPointPlaneRat` is semismall (`dim X = 2`, `dim Y₀ + 0 = 2 ≤ 2`,
`dim Y₁ + 2 = 0 + 2 ≤ 2`, and `Y_k = ∅` for `k ≥ 2`). -/
theorem isSemismall_prodLinePlaneToPointPlaneRat :
    IsSemismall prodLinePlaneToPointPlaneRat where
  topologicalKrullDim_fiberDimLocus_add_le k := by
    rw [topologicalKrullDim_source_prodLinePlane]
    rcases k with _ | _ | k
    · rw [fiberDimLocus_zero, Nat.cast_zero, mul_zero, WithBot.coe_zero, add_zero]
      exact (topologicalKrullDim_subspace_le _ _).trans
        topologicalKrullDim_target_prodLinePlane.le
    · rw [fiberDimLocus_one_prodLinePlane, topologicalKrullDim_singleton_eq_zero]
      decide
    · rw [fiberDimLocus_ge_two_prodLinePlane (by omega),
        topologicalKrullDim_empty_set, WithBot.bot_add]
      exact bot_le

/-- Witness (iii): `prodLinePlaneToPointPlaneRat` is *not* small, because its `1`-dimensional fiber
stratum `Y₁` is a nonempty singleton of Krull dimension `0` satisfying `dim Y₁ + 2 = 2 = dim X`. -/
theorem not_isSmallMorphism_prodLinePlaneToPointPlaneRat :
    ¬ IsSmallMorphism prodLinePlaneToPointPlaneRat := by
  intro hsmall
  have hne : (fiberDimLocus prodLinePlaneToPointPlaneRat 1).Nonempty := by
    rw [fiberDimLocus_one_prodLinePlane]
    exact Set.singleton_nonempty _
  have hlt := IsSmallMorphism.topologicalKrullDim_fiberDimLocus_add_lt
    (f := prodLinePlaneToPointPlaneRat) 1 le_rfl hne
  rw [fiberDimLocus_one_prodLinePlane, topologicalKrullDim_singleton_eq_zero,
    topologicalKrullDim_source_prodLinePlane] at hlt
  exact absurd hlt (by decide)

end Witnesses

end AlgebraicGeometry
