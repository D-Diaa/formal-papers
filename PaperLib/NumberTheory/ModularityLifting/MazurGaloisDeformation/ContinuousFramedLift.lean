module

public import PaperLib.AlgebraicGeometry.ArtinModuli.VersalHull
public import PaperLib.NumberTheory.GaloisDeformation.FramedLift
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Continuous Residual Representations, Framed Lifts, and Profinite Deformation Functors

Under standard Lean axioms, this module formalizes Mazur's continuous framed and unframed Galois
deformation functors on `TauCeti.Deformation.ArtinLocalAlg` following B. Mazur, *Deforming Galois
representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ. 16, Springer (1989), Sections
1.1–1.2, and G. Böckle, *Deformations of Galois representations*, in *Elliptic Curves, Hilbert
Modular Forms and Galois Deformations*, Birkhäuser (2013), Section 1.2 (Definition 1.1 and
Proposition 1.3):

1. **$\mathfrak{m}_A$-adic discreteness and open-kernel continuity**: nilpotency of
   $\mathfrak{m}_A$, equality `(maximalIdeal A.obj.left).adicTopology = ⊥`, openness of
   super-subgroups, equivalence `Continuous ρ ↔ IsOpenKerRep ρ` into discrete `GL_n(R)`, and
   `ContinuousResidualRep` with finite-index kernels over finite residue fields.
2. **Continuous framed lifts, strict equivalence, and deformation functors**: `ContFramedLift`,
   functorial pushforward, `kerAugmentationGL` conjugation preserving open kernels, strict
   equivalence `AreContStrictlyEquivalent`, `ContDeformation` injecting into discrete
   `GaloisDeformation.Deformation`, `contFramedDeformationFunctor`, `contDeformationFunctor`,
   `toContDeformationNatTrans`, and `contFramedSubfunctor`.
3. **Unconditional Schlessinger conditions**: pullback kernel identity `ker(ρ' × ρ'') = ker ρ' ⊓
   ker ρ''`, strong subfunctor descent, unconditional `HasSchlessingerH0`,
   `PreservesSchlessingerPullbacks`, `HasSchlessingerH1`, `HasSchlessingerH2`, and
   `HasSchlessingerH4` on `contFramedDeformationFunctor`, formal smoothness of
   `toContDeformationNatTrans`, unconditional `HasSchlessingerH0`, `HasSchlessingerH1`, and
   `HasSchlessingerH2` (plus centralizer-lifting) on `contDeformationFunctor`, bridges to
   `IsPredeformationFunctor`/`SatisfiesH1`–`SatisfiesH4`, and discrete natural isomorphisms.
4. **Profinite non-vacuity and sharpness**: non-discrete rank-two witnesses on
   `Multiplicative ℤ_[p]` and an ultrafilter discontinuous dual-number lift on
   `ℕ → Multiplicative (ZMod 2)` proving `contFramedSubfunctor < ⊤`.

## Main declarations

* `MazurDeformation.exists_maximalIdeal_pow_eq_bot`,
  `MazurDeformation.adicTopology_eq_bot_of_pow_eq_bot`,
  `MazurDeformation.maximalIdeal_adicTopology_eq_bot`,
  `MazurDeformation.discreteTopology_maximalIdeal_adicTopology`,
  `MazurDeformation.isOpen_subgroup_of_le_isOpen`, `MazurDeformation.IsOpenKerRep`,
  `MazurDeformation.continuous_iff_isOpenKerRep`, `MazurDeformation.ContinuousResidualRep`,
  `MazurDeformation.ContinuousResidualRep.ofDiscrete`, `MazurDeformation.trivialResidualRep`,
  `MazurDeformation.ContinuousResidualRep.instFiniteIndexKer`.
* `MazurDeformation.ContFramedLift`, `MazurDeformation.ContFramedLift.map`,
  `MazurDeformation.ker_smul_framedLift`, `MazurDeformation.AreContStrictlyEquivalent`,
  `MazurDeformation.contStrictEquivSetoid`, `MazurDeformation.ContDeformation`,
  `MazurDeformation.ContDeformation.toDeformation_injective`,
  `MazurDeformation.contFramedDeformationFunctor`, `MazurDeformation.contDeformationFunctor`,
  `MazurDeformation.toContDeformationNatTrans`, `MazurDeformation.contFramedSubfunctor`.
* `MazurDeformation.contFramedPullbackEquiv`,
  `MazurDeformation.instHasSchlessingerH0ContFramedDeformationFunctor`,
  `MazurDeformation.instPreservesSchlessingerPullbacksContFramedDeformationFunctor`,
  `MazurDeformation.instIsFormallySmoothNatTransToContDeformation`,
  `MazurDeformation.instHasSchlessingerH0ContDeformationFunctor`,
  `MazurDeformation.instHasSchlessingerH1ContDeformationFunctor`,
  `MazurDeformation.instHasSchlessingerH2ContDeformationFunctor`,
  `MazurDeformation.bijective_schlessingerPullbackMap_contDeformationFunctor_of_centralizer_surj`,
  `MazurDeformation.contFramedDeformationFunctorIsoOfDiscrete`,
  `MazurDeformation.contDeformationFunctorIsoOfDiscrete`.
* `MazurDeformation.padicUnipotentResidualRep`,
  `MazurDeformation.exists_padicInt_areContStrictlyEquivalent_and_ne`,
  `MazurDeformation.exists_padicInt_not_areContStrictlyEquivalent`,
  `MazurDeformation.exists_discontinuous_framedLift_pi_zmod_two`,
  `MazurDeformation.exists_discontinuous_framedLift_pi_zmod_two_gl1`,
  `MazurDeformation.contFramedSubfunctor_pi_zmod_two_lt_top`.
-/

@[expose] public section

open CategoryTheory IsLocalRing TauCeti.Deformation
open scoped Topology DualNumber

universe u v uG un

namespace MazurDeformation

/-! ### 1. Discreteness of $\mathfrak{m}_A$-adic topology and open-kernel continuity -/

section AdicAndOpenKernel
variable {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]

/-- For every `A : ArtinLocalAlg O k`, `maximalIdeal A.obj.left` is nilpotent. -/
theorem isNilpotent_maximalIdeal (A : ArtinLocalAlg O k) :
    IsNilpotent (maximalIdeal A.obj.left) :=
  IsLocalRing.ringJacobson_eq_maximalIdeal A.obj.left ▸ IsArtinianRing.isNilpotent_jacobson _

/-- For every `A : ArtinLocalAlg O k`, some power `maximalIdeal A.obj.left ^ N` vanishes. -/
theorem exists_maximalIdeal_pow_eq_bot (A : ArtinLocalAlg O k) :
    ∃ N : ℕ, maximalIdeal A.obj.left ^ N = ⊥ := isNilpotent_maximalIdeal A

/-- Whenever `I ^ N = ⊥` in a commutative ring `R`, `I.adicTopology` equals `⊥` (discrete). -/
theorem adicTopology_eq_bot_of_pow_eq_bot {R : Type*} [CommRing R] {I : Ideal R} {N : ℕ}
    (hN : I ^ N = ⊥) : I.adicTopology = ⊥ := by
  let _ : TopologicalSpace R := I.adicTopology
  refine eq_bot_iff.mpr fun s _ ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦
    (I.hasBasis_nhds_adic x).mem_iff.mpr ⟨N, trivial, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  simpa [Ideal.mem_bot.mp (hN ▸ hy)] using hx

/-- On every `A : ArtinLocalAlg O k`, `(maximalIdeal A.obj.left).adicTopology` equals `⊥`. -/
theorem maximalIdeal_adicTopology_eq_bot (A : ArtinLocalAlg O k) :
    (maximalIdeal A.obj.left).adicTopology = ⊥ :=
  let ⟨_, hN⟩ := exists_maximalIdeal_pow_eq_bot A
  adicTopology_eq_bot_of_pow_eq_bot hN

/-- Equipped with `(maximalIdeal A.obj.left).adicTopology`, `A.obj.left` is discrete. -/
theorem discreteTopology_maximalIdeal_adicTopology (A : ArtinLocalAlg O k) :
    @DiscreteTopology A.obj.left (maximalIdeal A.obj.left).adicTopology :=
  @DiscreteTopology.mk A.obj.left (maximalIdeal A.obj.left).adicTopology
    (maximalIdeal_adicTopology_eq_bot A)

/-- In a topological group `G`, any subgroup `H` containing an open subgroup `U ≤ H` is open. -/
theorem isOpen_subgroup_of_le_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U H : Subgroup G} (hU : IsOpen (U : Set G)) (hUH : U ≤ H) :
    IsOpen (H : Set G) := by
  have hcov : (H : Set G) = ⋃ h ∈ (H : Set G), (fun g : G ↦ h⁻¹ * g) ⁻¹' (U : Set G) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨x, hx, by simp [U.one_mem]⟩, fun ⟨h, hh, hmul⟩ ↦ by
      simpa using H.mul_mem hh (hUH hmul)⟩
  rw [hcov]
  exact isOpen_biUnion fun _ _ ↦ hU.preimage (continuous_const.mul continuous_id)

/-- Every open subgroup of a topological group is also closed. -/
theorem isClosed_of_isOpen_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} (hU : IsOpen (U : Set G)) : IsClosed (U : Set G) := by
  rw [← isOpen_compl_iff]
  have hcov : (U : Set G)ᶜ = ⋃ x ∈ (U : Set G)ᶜ, (fun g : G ↦ x⁻¹ * g) ⁻¹' (U : Set G) := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun hy ↦ ⟨y, hy, by simp [U.one_mem]⟩, fun ⟨x, hx, hxy⟩ hy ↦ hx <| by
      simpa using U.mul_mem hy (U.inv_mem hxy)⟩
  rw [hcov]
  exact isOpen_biUnion fun _ _ ↦ hU.preimage (continuous_const.mul continuous_id)

/-- A homomorphism from a topological group `G` into discrete `H` is continuous iff `f.ker` is open.
-/
theorem continuous_monoidHom_iff_isOpen_ker {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [DiscreteTopology H] (f : G →* H) :
    Continuous f ↔ IsOpen (f.ker : Set G) := by
  refine ⟨fun hf ↦ (isOpen_discrete ({1} : Set H)).preimage hf,
    fun hker ↦ continuous_discrete_rng.mpr fun y ↦ ?_⟩
  by_cases hy : ∃ g₀ : G, f g₀ = y
  · obtain ⟨g₀, hg₀⟩ := hy
    have hpre : f ⁻¹' {y} = (fun g : G ↦ g₀⁻¹ * g) ⁻¹' (f.ker : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, inv_mul_eq_one, hg₀]
      exact eq_comm
    exact hpre ▸ hker.preimage (continuous_const.mul continuous_id)
  · have hpre : f ⁻¹' {y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ hy ⟨g, hg⟩
    exact hpre ▸ isOpen_empty

/-- Open-kernel continuity predicate `IsOpen (ρ.ker : Set G)` on `ρ : G →* GL_n(R)`. -/
def IsOpenKerRep {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (ρ : G →* Matrix.GeneralLinearGroup n R) : Prop :=
  IsOpen (ρ.ker : Set G)

/-- Equivalence characterization of `IsOpenKerRep`. -/
@[simp, grind =] theorem isOpenKerRep_iff {G : Type*} [Group G] [TopologicalSpace G] {n : Type*}
    [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    {ρ : G →* Matrix.GeneralLinearGroup n R} : IsOpenKerRep ρ ↔ IsOpen (ρ.ker : Set G) := Iff.rfl

/-- The trivial representation `1 : G →* GL_n(R)` has open kernel `⊤`. -/
theorem isOpenKerRep_one {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n]
    [DecidableEq n] {R : Type*} [CommRing R] :
    IsOpenKerRep (1 : G →* Matrix.GeneralLinearGroup n R) := by
  rw [isOpenKerRep_iff]
  convert isOpen_univ (X := G)
  ext
  simp

/-- On a discrete group `G`, every representation `ρ : G →* GL_n(R)` satisfies `IsOpenKerRep ρ`. -/
theorem isOpenKerRep_of_discrete {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (ρ : G →* Matrix.GeneralLinearGroup n R) : IsOpenKerRep ρ := isOpen_discrete _

/-- For discrete `R`, `ρ : G →* Matrix.GeneralLinearGroup n R` is continuous iff `IsOpenKerRep ρ`.
-/
theorem continuous_iff_isOpenKerRep {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (ρ : G →* Matrix.GeneralLinearGroup n R) :
    Continuous ρ ↔ IsOpenKerRep ρ := continuous_monoidHom_iff_isOpen_ker ρ

/-- Under `(maximalIdeal A.obj.left).adicTopology`, `ρ : G →* GL_n(A)` is continuous iff
`IsOpenKerRep ρ`. -/
theorem continuous_adicTopology_iff_isOpenKerRep {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n] (A : ArtinLocalAlg O k)
    (ρ : G →* Matrix.GeneralLinearGroup n A.obj.left) :
    (let _ : TopologicalSpace A.obj.left := (maximalIdeal A.obj.left).adicTopology
     Continuous ρ) ↔ IsOpenKerRep ρ := by
  let _ : TopologicalSpace A.obj.left := (maximalIdeal A.obj.left).adicTopology
  have : DiscreteTopology A.obj.left := discreteTopology_maximalIdeal_adicTopology A
  exact continuous_iff_isOpenKerRep ρ
end AdicAndOpenKernel

/-- Continuous residual representation `ρ₀ : G →* GL_n(k)` over a discrete residue field `k`. -/
@[ext] structure ContinuousResidualRep (G : Type uG) [Group G] [TopologicalSpace G]
    (n : Type*) [Fintype n] [DecidableEq n] (k : Type v) [Field k] where
  /-- The underlying residual group homomorphism `G →* GL_n(k)`. -/
  hom : G →* Matrix.GeneralLinearGroup n k
  /-- Openness of `ker(hom)` in `G`. -/
  isOpen_ker : IsOpen (hom.ker : Set G)

section ResidualRepAPI
variable {G : Type uG} [Group G] [TopologicalSpace G] {n : Type un} [Fintype n] [DecidableEq n]
  {k : Type v} [Field k]
/-- Every `ρ₀ : ContinuousResidualRep G n k` satisfies `IsOpenKerRep ρ₀.hom`. -/
theorem ContinuousResidualRep.isOpenKerRep (ρ₀ : ContinuousResidualRep G n k) :
    IsOpenKerRep ρ₀.hom := ρ₀.isOpen_ker

/-- When `G` is a topological group and `k` is discrete, `ρ₀.hom` is continuous. -/
theorem ContinuousResidualRep.continuous_hom [IsTopologicalGroup G] [TopologicalSpace k]
    [DiscreteTopology k] (ρ₀ : ContinuousResidualRep G n k) :
    Continuous ρ₀.hom := (continuous_iff_isOpenKerRep ρ₀.hom).mpr ρ₀.isOpen_ker

/-- In a topological group `G`, `ρ₀.hom.ker` is clopen (hence closed). -/
theorem ContinuousResidualRep.isClosed_ker [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G n k) : IsClosed (ρ₀.hom.ker : Set G) :=
  isClosed_of_isOpen_subgroup ρ₀.isOpen_ker

/-- Construct a `ContinuousResidualRep` from any group homomorphism on a discrete group `G`. -/
def ContinuousResidualRep.ofDiscrete [DiscreteTopology G]
    (hom : G →* Matrix.GeneralLinearGroup n k) : ContinuousResidualRep G n k :=
  ⟨hom, isOpen_discrete _⟩

/-- Underlying homomorphism of `ContinuousResidualRep.ofDiscrete`. -/
@[simp, grind =] theorem ContinuousResidualRep.ofDiscrete_hom [DiscreteTopology G]
    (hom : G →* Matrix.GeneralLinearGroup n k) :
    (ContinuousResidualRep.ofDiscrete hom).hom = hom := rfl

/-- Construct a `ContinuousResidualRep` from a continuous homomorphism into discrete `GL_n(k)`. -/
def ContinuousResidualRep.ofContinuous [TopologicalSpace k] [DiscreteTopology k]
    (hom : G →* Matrix.GeneralLinearGroup n k) (hcont : Continuous hom) :
    ContinuousResidualRep G n k :=
  ⟨hom, (isOpen_discrete ({1} : Set (Matrix.GeneralLinearGroup n k))).preimage hcont⟩

/-- Underlying homomorphism of `ContinuousResidualRep.ofContinuous`. -/
@[simp, grind =] theorem ContinuousResidualRep.ofContinuous_hom [TopologicalSpace k]
    [DiscreteTopology k] (hom : G →* Matrix.GeneralLinearGroup n k) (hcont : Continuous hom) :
    (ContinuousResidualRep.ofContinuous hom hcont).hom = hom := rfl

variable (G n k) in
/-- The trivial continuous residual representation `1 : G →* GL_n(k)`. -/
def trivialResidualRep : ContinuousResidualRep G n k :=
  ⟨1, by
    convert isOpen_univ (X := G)
    ext
    simp⟩

/-- Underlying homomorphism of `trivialResidualRep` is `1`. -/
@[simp, grind =] theorem trivialResidualRep_hom : (trivialResidualRep G n k).hom = 1 := rfl

/-- Restriction of a `ContinuousResidualRep` along a continuous group homomorphism `ι : H →* G`. -/
def ContinuousResidualRep.restrict {H : Type uG} [Group H] [TopologicalSpace H] {ι : H →* G}
    (hι : Continuous ι) (ρ₀ : ContinuousResidualRep G n k) : ContinuousResidualRep H n k :=
  ⟨ρ₀.hom.comp ι, ρ₀.isOpen_ker.preimage hι⟩

/-- Underlying homomorphism of `ContinuousResidualRep.restrict`. -/
@[simp, grind =] theorem ContinuousResidualRep.restrict_hom {H : Type uG} [Group H]
    [TopologicalSpace H] {ι : H →* G} (hι : Continuous ι) (ρ₀ : ContinuousResidualRep G n k) :
    (ρ₀.restrict hι).hom = ρ₀.hom.comp ι := rfl

/-- Over a finite residue field `k`, `ρ₀.hom.ker` has finite index in `G`. -/
scoped instance ContinuousResidualRep.instFiniteIndexKer
    [Finite k] (ρ₀ : ContinuousResidualRep G n k) :
    ρ₀.hom.ker.FiniteIndex where
  index_ne_zero := by
    have : Finite (Matrix.GeneralLinearGroup n k) :=
      Finite.of_injective (Units.val : Matrix.GeneralLinearGroup n k → Matrix n n k)
        Units.val_injective
    exact (Subgroup.index_ker ρ₀.hom).symm ▸ Nat.card_pos.ne'
end ResidualRepAPI

/-! ### 2. Continuous framed lifts, strict equivalence, and deformation functors -/

section ContinuousFramedAndDeformations
variable {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
  {G : Type uG} [Group G] [TopologicalSpace G] {n : Type un} [Fintype n] [DecidableEq n]

/-- Continuous framed lift of `ρ₀ : ContinuousResidualRep G n k` to `A : ArtinLocalAlg O k`. -/
@[ext] structure ContFramedLift (ρ₀ : ContinuousResidualRep G n k) (A : ArtinLocalAlg O k) extends
    GaloisDeformation.FramedLift ρ₀.hom A where
  /-- Openness of `ker(hom)` in `G` (continuity into discrete `GL_n(A)`). -/
  isOpen_ker : IsOpen (toFramedLift.hom.ker : Set G)

section ContFramedLiftAPI
variable {ρ₀ : ContinuousResidualRep G n k} {A B C : ArtinLocalAlg O k}
/-- Forgetting continuity from `ContFramedLift ρ₀ A` to `FramedLift ρ₀.hom A` is injective. -/
theorem ContFramedLift.toFramedLift_injective :
    Function.Injective (ContFramedLift.toFramedLift (O := O) (ρ₀ := ρ₀) (A := A)) :=
  fun _ _ h ↦ ContFramedLift.ext (congrArg GaloisDeformation.FramedLift.hom h)

/-- Equality of continuous framed lifts via `toFramedLift`. -/
@[simp, grind =] theorem ContFramedLift.toFramedLift_eq_iff {ρ₁ ρ₂ : ContFramedLift ρ₀ A} :
    ρ₁.toFramedLift = ρ₂.toFramedLift ↔ ρ₁ = ρ₂ := ContFramedLift.toFramedLift_injective.eq_iff

/-- Applying `GL_n(A.augmentation)` to `ρ.hom g` recovers `ρ₀.hom g`. -/
@[grind =] theorem ContFramedLift.map_augmentation_hom (ρ : ContFramedLift ρ₀ A) (g : G) :
    Matrix.GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) (ρ.hom g) = ρ₀.hom g :=
  ρ.augmentation_map g

/-- Every `ρ : ContFramedLift ρ₀ A` satisfies `IsOpenKerRep ρ.hom`. -/
theorem ContFramedLift.isOpenKerRep (ρ : ContFramedLift ρ₀ A) :
    IsOpenKerRep ρ.hom := ρ.isOpen_ker

/-- Under `(maximalIdeal A.obj.left).adicTopology`, `ρ.hom` is continuous. -/
theorem ContFramedLift.continuous_hom [IsTopologicalGroup G] (ρ : ContFramedLift ρ₀ A) :
    let _ : TopologicalSpace A.obj.left := (maximalIdeal A.obj.left).adicTopology
    Continuous ρ.hom := (continuous_adicTopology_iff_isOpenKerRep A ρ.hom).mpr ρ.isOpen_ker

/-- Functorial pushforward of a continuous framed lift along `f : A ⟶ B` in `ArtinLocalAlg O k`. -/
def ContFramedLift.map [IsTopologicalGroup G] (f : A ⟶ B) (ρ : ContFramedLift ρ₀ A) :
    ContFramedLift ρ₀ B where
  toFramedLift := GaloisDeformation.FramedLift.map f ρ.toFramedLift
  isOpen_ker := isOpen_subgroup_of_le_isOpen ρ.isOpen_ker fun _ hg ↦ by
    simp only [MonoidHom.mem_ker] at hg ⊢
    rw [GaloisDeformation.FramedLift.map_hom_apply, hg, map_one]

/-- Underlying discrete framed lift of `ContFramedLift.map f ρ`. -/
@[simp, grind =] theorem ContFramedLift.toFramedLift_map [IsTopologicalGroup G] (f : A ⟶ B)
    (ρ : ContFramedLift ρ₀ A) :
    (ContFramedLift.map f ρ).toFramedLift = GaloisDeformation.FramedLift.map f ρ.toFramedLift := rfl

/-- Evaluating `(ContFramedLift.map f ρ).hom` at `g` applies `Matrix.GeneralLinearGroup.map`. -/
@[grind =] theorem ContFramedLift.map_hom_apply [IsTopologicalGroup G] (f : A ⟶ B)
    (ρ : ContFramedLift ρ₀ A) (g : G) : (ContFramedLift.map f ρ).hom g =
      Matrix.GeneralLinearGroup.map f.hom.left.hom.toRingHom (ρ.hom g) :=
  GaloisDeformation.FramedLift.map_hom_apply f ρ.toFramedLift g

/-- Pushforward of a continuous framed lift along `𝟙 A` is the identity. -/
@[simp] theorem ContFramedLift.map_id [IsTopologicalGroup G] (ρ : ContFramedLift ρ₀ A) :
    ContFramedLift.map (𝟙 A) ρ = ρ :=
  ContFramedLift.toFramedLift_injective (GaloisDeformation.FramedLift.map_id ρ.toFramedLift)

/-- Pushforward of continuous framed lifts respects composition in `ArtinLocalAlg O k`. -/
@[simp] theorem ContFramedLift.map_comp [IsTopologicalGroup G] (f : A ⟶ B) (f' : B ⟶ C)
    (ρ : ContFramedLift ρ₀ A) :
    ContFramedLift.map (f ≫ f') ρ = ContFramedLift.map f' (ContFramedLift.map f ρ) :=
  ContFramedLift.toFramedLift_injective (GaloisDeformation.FramedLift.map_comp f f' ρ.toFramedLift)
end ContFramedLiftAPI

omit [TopologicalSpace G] in
/-- Conjugating a framed lift by `u : GaloisDeformation.kerAugmentationGL n A` preserves `hom.ker`.
-/
@[scoped simp] theorem ker_smul_framedLift {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    {A : ArtinLocalAlg O k} (u : GaloisDeformation.kerAugmentationGL n A)
    (ρ : GaloisDeformation.FramedLift ρ₀ A) : (u • ρ).hom.ker = ρ.hom.ker := by
  ext g
  simp only [MonoidHom.mem_ker, GaloisDeformation.FramedLift.smul_hom_apply]
  refine ⟨fun h ↦ mul_left_cancel (a := u.1) ?_, fun h ↦ by simp [h]⟩
  simpa using mul_inv_eq_iff_eq_mul.mp h

/-- Conjugation action `(u • ρ)(g) = u ρ(g) u⁻¹` of `kerAugmentationGL n A` on `ContFramedLift`. -/
scoped instance instMulActionKerAugmentationGLContFramedLift (ρ₀ : ContinuousResidualRep G n k)
    (A : ArtinLocalAlg O k) :
    MulAction (GaloisDeformation.kerAugmentationGL n A) (ContFramedLift ρ₀ A) where
  smul u ρ := ⟨u • ρ.toFramedLift, (ker_smul_framedLift u ρ.toFramedLift).symm ▸ ρ.isOpen_ker⟩
  one_smul ρ := ContFramedLift.toFramedLift_injective (one_smul _ ρ.toFramedLift)
  mul_smul u v ρ := ContFramedLift.toFramedLift_injective (mul_smul u v ρ.toFramedLift)

section ContStrictEquivalence
variable {ρ₀ : ContinuousResidualRep G n k} {A B : ArtinLocalAlg O k}
/-- Forgetting continuity commutes with `kerAugmentationGL n A` conjugation. -/
@[simp, grind =] theorem ContFramedLift.toFramedLift_smul
    (u : GaloisDeformation.kerAugmentationGL n A) (ρ : ContFramedLift ρ₀ A) :
    (u • ρ).toFramedLift = u • ρ.toFramedLift := rfl

/-- Evaluating `(u • ρ).hom` at `g` conjugates `ρ.hom g` by `u.1`. -/
@[grind =] theorem ContFramedLift.smul_hom_apply
    (u : GaloisDeformation.kerAugmentationGL n A) (ρ : ContFramedLift ρ₀ A) (g : G) :
    (u • ρ).hom g = u.1 * ρ.hom g * u.1⁻¹ :=
  GaloisDeformation.FramedLift.smul_hom_apply u ρ.toFramedLift g

/-- Conjugating a continuous framed lift by `u : kerAugmentationGL n A` preserves its kernel. -/
theorem ContFramedLift.ker_smul (u : GaloisDeformation.kerAugmentationGL n A)
    (ρ : ContFramedLift ρ₀ A) : (u • ρ).hom.ker = ρ.hom.ker := ker_smul_framedLift u ρ.toFramedLift

/-- Pushforward along `f : A ⟶ B` is equivariant with respect to `mapKerAugmentationGL f`. -/
@[simp, grind =] theorem ContFramedLift.map_smul [IsTopologicalGroup G] (f : A ⟶ B)
    (u : GaloisDeformation.kerAugmentationGL n A) (ρ : ContFramedLift ρ₀ A) :
    ContFramedLift.map f (u • ρ) =
      GaloisDeformation.mapKerAugmentationGL f u • ContFramedLift.map f ρ :=
  ContFramedLift.toFramedLift_injective (GaloisDeformation.FramedLift.map_smul f u ρ.toFramedLift)

/-- Scalar congruence elements `(1 + m) I_n` act trivially on every continuous framed lift. -/
@[scoped simp] theorem ContFramedLift.scalarOneAddMaximal_smul (m : A.obj.left)
    (hm : m ∈ maximalIdeal A.obj.left) (ρ : ContFramedLift ρ₀ A) :
    GaloisDeformation.scalarOneAddMaximal (n := n) A m hm • ρ = ρ :=
  ContFramedLift.toFramedLift_injective
    (GaloisDeformation.FramedLift.scalarOneAddMaximal_smul m hm ρ.toFramedLift)

/-- Strict equivalence of continuous framed lifts under `kerAugmentationGL n A` conjugation. -/
def AreContStrictlyEquivalent (ρ₁ ρ₂ : ContFramedLift ρ₀ A) : Prop :=
  GaloisDeformation.AreStrictlyEquivalent ρ₁.toFramedLift ρ₂.toFramedLift

/-- `AreContStrictlyEquivalent` agrees definitionally with discrete `AreStrictlyEquivalent`. -/
@[simp, grind =] theorem areContStrictlyEquivalent_iff_toFramedLift
    {ρ₁ ρ₂ : ContFramedLift ρ₀ A} : AreContStrictlyEquivalent ρ₁ ρ₂ ↔
      GaloisDeformation.AreStrictlyEquivalent ρ₁.toFramedLift ρ₂.toFramedLift := Iff.rfl

/-- Intrinsic conjugation characterization of `AreContStrictlyEquivalent` on `ContFramedLift`. -/
theorem areContStrictlyEquivalent_iff {ρ₁ ρ₂ : ContFramedLift ρ₀ A} :
    AreContStrictlyEquivalent ρ₁ ρ₂ ↔
      ∃ u : GaloisDeformation.kerAugmentationGL n A, u • ρ₁ = ρ₂ := by
  rw [areContStrictlyEquivalent_iff_toFramedLift, GaloisDeformation.areStrictlyEquivalent_iff]
  exact exists_congr fun u ↦ ContFramedLift.toFramedLift_eq_iff (ρ₁ := u • ρ₁) (ρ₂ := ρ₂)

/-- `AreContStrictlyEquivalent` is reflexive. -/
theorem AreContStrictlyEquivalent.refl (ρ : ContFramedLift ρ₀ A) :
    AreContStrictlyEquivalent ρ ρ := GaloisDeformation.AreStrictlyEquivalent.refl ρ.toFramedLift

/-- Conjugating any `ρ : ContFramedLift ρ₀ A` by `u : kerAugmentationGL n A` yields a strictly
equivalent lift `u • ρ`. -/
theorem AreContStrictlyEquivalent.smul_right (u : GaloisDeformation.kerAugmentationGL n A)
    (ρ : ContFramedLift ρ₀ A) : AreContStrictlyEquivalent ρ (u • ρ) :=
  areContStrictlyEquivalent_iff.mpr ⟨u, rfl⟩

/-- `AreContStrictlyEquivalent` is symmetric. -/
theorem AreContStrictlyEquivalent.symm {ρ₁ ρ₂ : ContFramedLift ρ₀ A}
    (h : AreContStrictlyEquivalent ρ₁ ρ₂) : AreContStrictlyEquivalent ρ₂ ρ₁ :=
  GaloisDeformation.AreStrictlyEquivalent.symm h

/-- `AreContStrictlyEquivalent` is transitive. -/
theorem AreContStrictlyEquivalent.trans {ρ₁ ρ₂ ρ₃ : ContFramedLift ρ₀ A}
    (h₁₂ : AreContStrictlyEquivalent ρ₁ ρ₂) (h₂₃ : AreContStrictlyEquivalent ρ₂ ρ₃) :
    AreContStrictlyEquivalent ρ₁ ρ₃ := GaloisDeformation.AreStrictlyEquivalent.trans h₁₂ h₂₃

/-- Morphisms in `ArtinLocalAlg O k` preserve `AreContStrictlyEquivalent`. -/
theorem AreContStrictlyEquivalent.map [IsTopologicalGroup G] (f : A ⟶ B)
    {ρ₁ ρ₂ : ContFramedLift ρ₀ A} (h : AreContStrictlyEquivalent ρ₁ ρ₂) :
    AreContStrictlyEquivalent (ContFramedLift.map f ρ₁) (ContFramedLift.map f ρ₂) :=
  GaloisDeformation.AreStrictlyEquivalent.map f h
end ContStrictEquivalence

/-- Strict equivalence forms a `Setoid` on `ContFramedLift ρ₀ A`. -/
def contStrictEquivSetoid (ρ₀ : ContinuousResidualRep G n k) (A : ArtinLocalAlg O k) :
    Setoid (ContFramedLift ρ₀ A) :=
  ⟨AreContStrictlyEquivalent,
    ⟨AreContStrictlyEquivalent.refl,
     AreContStrictlyEquivalent.symm,
     AreContStrictlyEquivalent.trans⟩⟩

/-- Underlying relation of `contStrictEquivSetoid ρ₀ A` is `AreContStrictlyEquivalent`. -/
@[simp] theorem contStrictEquivSetoid_rel {ρ₀ : ContinuousResidualRep G n k} {A : ArtinLocalAlg O k}
    {ρ₁ ρ₂ : ContFramedLift ρ₀ A} :
    contStrictEquivSetoid ρ₀ A ρ₁ ρ₂ ↔ AreContStrictlyEquivalent ρ₁ ρ₂ := Iff.rfl

/-- Continuous unframed Galois deformations `D_{ρ₀}(A)`: continuous framed lifts modulo strict
equivalence. -/
def ContDeformation (ρ₀ : ContinuousResidualRep G n k) (A : ArtinLocalAlg O k) : Type _ :=
  Quotient (contStrictEquivSetoid ρ₀ A)

section ContDeformationAPI
variable {ρ₀ : ContinuousResidualRep G n k} {A B C : ArtinLocalAlg O k}
/-- Strict equivalence class of a continuous framed lift in `ContDeformation ρ₀ A`. -/
def ContDeformation.mk (ρ : ContFramedLift ρ₀ A) : ContDeformation ρ₀ A :=
  Quotient.mk (contStrictEquivSetoid ρ₀ A) ρ

/-- Every element of `ContDeformation ρ₀ A` is represented by a `ContFramedLift`. -/
theorem ContDeformation.mk_surjective :
    Function.Surjective (ContDeformation.mk (O := O) (ρ₀ := ρ₀) (A := A)) := Quotient.mk_surjective

/-- Quotient induction principle for `ContDeformation ρ₀ A`. -/
@[elab_as_elim] theorem ContDeformation.ind {motive : ContDeformation ρ₀ A → Prop}
    (mk : ∀ ρ : ContFramedLift ρ₀ A, motive (ContDeformation.mk ρ)) (x : ContDeformation ρ₀ A) :
    motive x := Quotient.ind mk x

/-- Two continuous framed lifts define the same deformation iff they are strictly equivalent. -/
@[simp, grind =] theorem ContDeformation.mk_eq_mk_iff {ρ₁ ρ₂ : ContFramedLift ρ₀ A} :
    ContDeformation.mk ρ₁ = ContDeformation.mk ρ₂ ↔ AreContStrictlyEquivalent ρ₁ ρ₂ := Quotient.eq

/-- Conjugating a continuous framed lift by `kerAugmentationGL n A` preserves its deformation class.
-/
@[simp, grind =] theorem ContDeformation.mk_smul (u : GaloisDeformation.kerAugmentationGL n A)
    (ρ : ContFramedLift ρ₀ A) : ContDeformation.mk (u • ρ) = ContDeformation.mk ρ :=
  ContDeformation.mk_eq_mk_iff.mpr (areContStrictlyEquivalent_iff.mpr ⟨u⁻¹, inv_smul_smul u ρ⟩)

/-- Forgetful map from `ContDeformation ρ₀ A` to discrete `GaloisDeformation.Deformation ρ₀.hom A`.
-/
def ContDeformation.toDeformation (x : ContDeformation ρ₀ A) :
    GaloisDeformation.Deformation ρ₀.hom A :=
  Quotient.map ContFramedLift.toFramedLift
    (fun _ _ h ↦ GaloisDeformation.strictEquivSetoid_rel.mpr h) x

/-- Evaluating `ContDeformation.toDeformation` on `ContDeformation.mk ρ`. -/
@[simp, grind =] theorem ContDeformation.toDeformation_mk (ρ : ContFramedLift ρ₀ A) :
    (ContDeformation.mk ρ).toDeformation = GaloisDeformation.Deformation.mk ρ.toFramedLift :=
  (GaloisDeformation.Deformation.mk_def ρ.toFramedLift).symm

/-- Forgetting continuity from `ContDeformation ρ₀ A` to `GaloisDeformation.Deformation ρ₀.hom A` is
injective. -/
theorem ContDeformation.toDeformation_injective :
    Function.Injective (ContDeformation.toDeformation (O := O) (ρ₀ := ρ₀) (A := A)) := by
  intro x₁ x₂ h
  obtain ⟨ρ₁, rfl⟩ := ContDeformation.mk_surjective x₁
  obtain ⟨ρ₂, rfl⟩ := ContDeformation.mk_surjective x₂
  rw [ContDeformation.toDeformation_mk, ContDeformation.toDeformation_mk] at h
  exact ContDeformation.mk_eq_mk_iff.mpr (GaloisDeformation.Deformation.mk_eq_mk_iff.mp h)

/-- Functorial pushforward of continuous deformations along `f : A ⟶ B` in `ArtinLocalAlg O k`. -/
def ContDeformation.map [IsTopologicalGroup G] (f : A ⟶ B) :
    ContDeformation ρ₀ A → ContDeformation ρ₀ B :=
  Quotient.map (ContFramedLift.map f) fun _ _ h ↦ h.map f

/-- Pushing `ContDeformation.mk ρ` along `f` equals `ContDeformation.mk (ContFramedLift.map f ρ)`.
-/
@[simp, grind =] theorem ContDeformation.map_mk [IsTopologicalGroup G] (f : A ⟶ B)
    (ρ : ContFramedLift ρ₀ A) :
    ContDeformation.map f (ContDeformation.mk ρ) = ContDeformation.mk (ContFramedLift.map f ρ) :=
  rfl

/-- Pushing a continuous deformation along `𝟙 A` fixes it. -/
@[simp] theorem ContDeformation.map_id [IsTopologicalGroup G] (x : ContDeformation ρ₀ A) :
    ContDeformation.map (𝟙 A) x = x := by
  obtain ⟨ρ, rfl⟩ := ContDeformation.mk_surjective x
  simp

/-- Pushing continuous deformations forward respects composition in `ArtinLocalAlg O k`. -/
@[simp] theorem ContDeformation.map_comp [IsTopologicalGroup G] (f : A ⟶ B) (f' : B ⟶ C)
    (x : ContDeformation ρ₀ A) :
    ContDeformation.map (f ≫ f') x = ContDeformation.map f' (ContDeformation.map f x) := by
  obtain ⟨ρ, rfl⟩ := ContDeformation.mk_surjective x
  simp

/-- Forgetting continuity commutes with functorial pushforward of deformations. -/
@[simp] theorem ContDeformation.toDeformation_map [IsTopologicalGroup G] (f : A ⟶ B)
    (x : ContDeformation ρ₀ A) : (ContDeformation.map f x).toDeformation =
      GaloisDeformation.Deformation.map f x.toDeformation := by
  obtain ⟨ρ, rfl⟩ := ContDeformation.mk_surjective x
  simp
end ContDeformationAPI

section FunctorDefs
variable (O) [IsTopologicalGroup G] (ρ₀ : ContinuousResidualRep G n k)
/-- Mazur's covariant continuous framed Galois deformation functor
`D^□_{ρ₀} : ArtinLocalAlg O k ⥤ Type _`. -/
def contFramedDeformationFunctor : ArtinLocalAlg O k ⥤ Type _ where
  obj A := ContFramedLift ρ₀ A
  map f := TypeCat.ofHom (ContFramedLift.map f)
  map_id _ := ConcreteCategory.hom_ext _ _ ContFramedLift.map_id
  map_comp f f' := ConcreteCategory.hom_ext _ _ (ContFramedLift.map_comp f f')

/-- Object evaluation of `contFramedDeformationFunctor O ρ₀`. -/
@[scoped simp, grind =] theorem contFramedDeformationFunctor_obj (A : ArtinLocalAlg O k) :
    (contFramedDeformationFunctor O ρ₀).obj A = ContFramedLift ρ₀ A := (rfl)

/-- Morphism evaluation of `contFramedDeformationFunctor O ρ₀`. -/
@[scoped simp, grind =] theorem contFramedDeformationFunctor_map_apply {A B : ArtinLocalAlg O k}
    (f : A ⟶ B) (ρ : ContFramedLift ρ₀ A) :
    (contFramedDeformationFunctor O ρ₀).map f ρ = ContFramedLift.map f ρ := (rfl)

/-- Mazur's covariant continuous unframed Galois deformation functor
`D_{ρ₀} : ArtinLocalAlg O k ⥤ Type _`. -/
def contDeformationFunctor : ArtinLocalAlg O k ⥤ Type _ where
  obj A := ContDeformation ρ₀ A
  map f := TypeCat.ofHom (ContDeformation.map f)
  map_id _ := ConcreteCategory.hom_ext _ _ ContDeformation.map_id
  map_comp f f' := ConcreteCategory.hom_ext _ _ (ContDeformation.map_comp f f')

/-- Object evaluation of `contDeformationFunctor O ρ₀`. -/
@[scoped simp, grind =] theorem contDeformationFunctor_obj (A : ArtinLocalAlg O k) :
    (contDeformationFunctor O ρ₀).obj A = ContDeformation ρ₀ A := (rfl)

/-- Morphism evaluation of `contDeformationFunctor O ρ₀`. -/
@[scoped simp, grind =] theorem contDeformationFunctor_map_apply {A B : ArtinLocalAlg O k}
    (f : A ⟶ B) (x : ContDeformation ρ₀ A) :
    (contDeformationFunctor O ρ₀).map f x = ContDeformation.map f x :=
  (rfl)

/-- Natural framing quotient transformation `π^□ : D^□_{ρ₀} ⟶ D_{ρ₀}`. -/
def toContDeformationNatTrans :
    contFramedDeformationFunctor O ρ₀ ⟶ contDeformationFunctor O ρ₀ where
  app _ := TypeCat.ofHom ContDeformation.mk

/-- Componentwise evaluation of `toContDeformationNatTrans O ρ₀`. -/
@[scoped simp, grind =] theorem toContDeformationNatTrans_app_apply (A : ArtinLocalAlg O k)
    (ρ : ContFramedLift ρ₀ A) : (toContDeformationNatTrans O ρ₀).app A ρ = ContDeformation.mk ρ :=
  (rfl)

/-- Every component of `toContDeformationNatTrans O ρ₀` is surjective. -/
theorem toContDeformationNatTrans_app_surjective (A : ArtinLocalAlg O k) :
    Function.Surjective ((toContDeformationNatTrans O ρ₀).app A) := ContDeformation.mk_surjective

/-- Forgetful natural transformation into `GaloisDeformation.framedDeformationFunctor ρ₀.hom`. -/
def forgetContFramedNatTrans : contFramedDeformationFunctor O ρ₀ ⟶
    GaloisDeformation.framedDeformationFunctor (Λ := O) ρ₀.hom where
  app _ := TypeCat.ofHom ContFramedLift.toFramedLift

/-- Componentwise evaluation of `forgetContFramedNatTrans O ρ₀`. -/
@[scoped simp, grind =] theorem forgetContFramedNatTrans_app_apply (A : ArtinLocalAlg O k)
    (ρ : ContFramedLift ρ₀ A) : (forgetContFramedNatTrans O ρ₀).app A ρ = ρ.toFramedLift := (rfl)

/-- Forgetful natural transformation into `GaloisDeformation.deformationFunctor ρ₀.hom`. -/
def forgetContDeformationNatTrans : contDeformationFunctor O ρ₀ ⟶
    GaloisDeformation.deformationFunctor (Λ := O) ρ₀.hom where
  app _ := TypeCat.ofHom ContDeformation.toDeformation
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (ContDeformation.toDeformation_map f)

/-- Componentwise evaluation of `forgetContDeformationNatTrans O ρ₀`. -/
@[scoped simp, grind =] theorem forgetContDeformationNatTrans_app_apply (A : ArtinLocalAlg O k)
    (x : ContDeformation ρ₀ A) : (forgetContDeformationNatTrans O ρ₀).app A x = x.toDeformation :=
  (rfl)

/-- Commutativity of quotienting by strict equivalence with forgetting continuity. -/
@[scoped simp] theorem toContDeformationNatTrans_comp_forget :
    toContDeformationNatTrans O ρ₀ ≫ forgetContDeformationNatTrans O ρ₀ =
      forgetContFramedNatTrans O ρ₀ ≫
        GaloisDeformation.toDeformationNatTrans (Λ := O) ρ₀.hom :=
  NatTrans.ext <| funext fun A ↦ ConcreteCategory.hom_ext _ _ fun ρ ↦ by
    let ρ' : ContFramedLift ρ₀ A := ρ
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
    exact (ContDeformation.toDeformation_mk ρ').trans
      (GaloisDeformation.toDeformationNatTrans_app_apply (Λ := O) ρ₀.hom A ρ'.toFramedLift).symm

/-- Continuous framed lifts as a `CategoryTheory.Subfunctor` of the discrete framed lift functor. -/
def contFramedSubfunctor :
    Subfunctor (GaloisDeformation.framedDeformationFunctor (Λ := O) ρ₀.hom) where
  obj A := { ρ : GaloisDeformation.FramedLift ρ₀.hom A | IsOpen (ρ.hom.ker : Set G) }
  map {U _} f ρ hρ := isOpen_subgroup_of_le_isOpen hρ fun g hg ↦ by
    let ρ' : GaloisDeformation.FramedLift ρ₀.hom U := ρ
    have hg' : ρ'.hom g = 1 := hg
    change ((GaloisDeformation.framedDeformationFunctor (Λ := O) ρ₀.hom).map f ρ').hom g = 1
    rw [GaloisDeformation.framedDeformationFunctor_map_apply,
      GaloisDeformation.FramedLift.map_hom_apply, hg', map_one]

/-- Membership characterization for `contFramedSubfunctor O ρ₀`. -/
@[scoped simp] theorem mem_contFramedSubfunctor_iff {A : ArtinLocalAlg O k}
    {ρ : GaloisDeformation.FramedLift ρ₀.hom A} :
    ρ ∈ (contFramedSubfunctor O ρ₀).obj A ↔ IsOpen (ρ.hom.ker : Set G) := Iff.rfl

/-- Natural isomorphism `contFramedDeformationFunctor O ρ₀ ≅ (contFramedSubfunctor O ρ₀).toFunctor`.
-/
def contFramedDeformationFunctorIsoSubfunctor :
    contFramedDeformationFunctor O ρ₀ ≅ (contFramedSubfunctor O ρ₀).toFunctor :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso ⟨fun ρ ↦ ⟨ρ.toFramedLift, ρ.isOpen_ker⟩, fun p ↦ ⟨p.1, p.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩)
    (fun _ ↦ rfl)
end FunctorDefs
end ContinuousFramedAndDeformations

/-! ### 3. Unconditional Schlessinger conditions $(H_0), (H_1), (H_2), (H_4)$ and bridges -/

section UnconditionalSchlessinger
variable {O : Type u} [CommRing O] {k : Type v} [Field k] [Algebra O k]
  {G : Type uG} [Group G] [TopologicalSpace G] {n : Type un} [Fintype n] [DecidableEq n]

variable (O) in
/-- The canonical continuous framed lift of `ρ₀` over `ArtinLocalAlg.residue O k`. -/
def residueContFramedLift (ρ₀ : ContinuousResidualRep G n k) :
    ContFramedLift ρ₀ (ArtinLocalAlg.residue O k) where
  toFramedLift := GaloisDeformation.residueFramedLift ρ₀.hom
  isOpen_ker := by
    rw [MonoidHom.ext (GaloisDeformation.residueFramedLift_hom_apply (Λ := O) ρ₀.hom)]
    exact ρ₀.isOpen_ker

variable (O) in
/-- Evaluating `(residueContFramedLift O ρ₀).hom` at `g` returns `ρ₀.hom g`. -/
@[scoped simp, grind =] theorem residueContFramedLift_hom_apply
    (ρ₀ : ContinuousResidualRep G n k) (g : G) :
    (residueContFramedLift O ρ₀).hom g = ρ₀.hom g :=
  GaloisDeformation.residueFramedLift_hom_apply ρ₀.hom g

/-- `residueContFramedLift O ρ₀` is the unique continuous framed lift over `residue O k`. -/
scoped instance instUniqueResidueContFramedLift (ρ₀ : ContinuousResidualRep G n k) :
    Unique (ContFramedLift ρ₀ (ArtinLocalAlg.residue O k)) :=
  ⟨⟨residueContFramedLift O ρ₀⟩, fun _ ↦
    ContFramedLift.toFramedLift_injective (Subsingleton.elim _ _)⟩

/-- Pushing any continuous framed lift along `toResidue A` yields `residueContFramedLift O ρ₀`. -/
@[simp] theorem ContFramedLift.map_toResidue [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k} {A : ArtinLocalAlg O k} (ρ : ContFramedLift ρ₀ A) :
    ContFramedLift.map (ArtinLocalAlg.toResidue A) ρ = residueContFramedLift O ρ₀ :=
  Subsingleton.elim _ _

variable (O) in
/-- The canonical continuous unframed deformation of `ρ₀` over `ArtinLocalAlg.residue O k`. -/
def residueContDeformation (ρ₀ : ContinuousResidualRep G n k) :
    ContDeformation ρ₀ (ArtinLocalAlg.residue O k) :=
  ContDeformation.mk (residueContFramedLift O ρ₀)

/-- `residueContDeformation O ρ₀` is the unique continuous deformation over `residue O k`. -/
scoped instance instUniqueResidueContDeformation (ρ₀ : ContinuousResidualRep G n k) :
    Unique (ContDeformation ρ₀ (ArtinLocalAlg.residue O k)) :=
  ⟨⟨residueContDeformation O ρ₀⟩, fun _ ↦
    ContDeformation.toDeformation_injective (Subsingleton.elim _ _)⟩

/-- Pushing any continuous deformation along `toResidue A` yields `residueContDeformation O ρ₀`. -/
@[simp] theorem ContDeformation.map_toResidue [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G n k} {A : ArtinLocalAlg O k} (x : ContDeformation ρ₀ A) :
    ContDeformation.map (ArtinLocalAlg.toResidue A) x = residueContDeformation O ρ₀ :=
  Subsingleton.elim _ _

omit [TopologicalSpace G] in
/-- On `ArtinLocalAlg.pullback f g hg`, `z.hom.ker` is the intersection of the projected kernels. -/
theorem ker_framedLift_pullback_eq_inf {ρ₀ : G →* Matrix.GeneralLinearGroup n k}
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (z : GaloisDeformation.FramedLift ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    z.hom.ker =
      (GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z).hom.ker ⊓
        (GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z).hom.ker := by
  ext γ
  simp only [MonoidHom.mem_ker, Subgroup.mem_inf, GaloisDeformation.FramedLift.map_hom_apply]
  refine ⟨fun hγ ↦ by simp [hγ], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  apply (GaloisDeformation.glPullbackMulEquiv n f g hg).injective
  rw [map_one]
  exact Subtype.ext (Prod.ext
    ((GaloisDeformation.glPullbackMulEquiv_apply_fst f g hg _).trans h₁)
    ((GaloisDeformation.glPullbackMulEquiv_apply_snd f g hg _).trans h₂))

section TopologicalPullbacks
variable [IsTopologicalGroup G] (ρ₀ : ContinuousResidualRep G n k)
/-- Unconditional Schlessinger condition $(H_0)$ for `contFramedDeformationFunctor O ρ₀`. -/
scoped instance instHasSchlessingerH0ContFramedDeformationFunctor :
    HasSchlessingerH0 (contFramedDeformationFunctor O ρ₀) := ⟨⟨instUniqueResidueContFramedLift ρ₀⟩⟩

/-- Unconditional Schlessinger condition $(H_0)$ for `contDeformationFunctor O ρ₀`. -/
scoped instance instHasSchlessingerH0ContDeformationFunctor :
    HasSchlessingerH0 (contDeformationFunctor O ρ₀) := ⟨⟨instUniqueResidueContDeformation ρ₀⟩⟩

/-- A discrete framed lift over `ArtinLocalAlg.pullback f g hg` has open kernel iff both projections
do. -/
theorem isOpen_ker_pullback_iff {ρ₁ : G →* Matrix.GeneralLinearGroup n k}
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (z : GaloisDeformation.FramedLift ρ₁ (ArtinLocalAlg.pullback f g hg)) :
    IsOpen (z.hom.ker : Set G) ↔
      IsOpen ((GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z).hom.ker :
        Set G) ∧
      IsOpen ((GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z).hom.ker :
        Set G) := by
  rw [ker_framedLift_pullback_eq_inf f g hg z, Subgroup.coe_inf]
  exact ⟨fun hz ↦ ⟨isOpen_subgroup_of_le_isOpen hz inf_le_left,
    isOpen_subgroup_of_le_isOpen hz inf_le_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.inter h₂⟩

/-- Strong subfunctor descent for `contFramedSubfunctor O ρ₀` along surjective pullbacks. -/
theorem mem_contFramedSubfunctor_pullback_iff {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (z : GaloisDeformation.FramedLift ρ₀.hom (ArtinLocalAlg.pullback f g hg)) :
    z ∈ (contFramedSubfunctor O ρ₀).obj (ArtinLocalAlg.pullback f g hg) ↔
      GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z ∈
        (contFramedSubfunctor O ρ₀).obj A' ∧
      GaloisDeformation.FramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z ∈
        (contFramedSubfunctor O ρ₀).obj A'' :=
  isOpen_ker_pullback_iff f g hg z

/-- Bijection between continuous framed lifts over `ArtinLocalAlg.pullback f g hg` and compatible
pairs `(ρ', ρ'')` over `A'` and `A''`. -/
def contFramedPullbackEquiv {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    ContFramedLift ρ₀ (ArtinLocalAlg.pullback f g hg) ≃
      { p : ContFramedLift ρ₀ A' × ContFramedLift ρ₀ A'' //
        ContFramedLift.map f p.1 = ContFramedLift.map g p.2 } where
  toFun := schlessingerPullbackMap (contFramedDeformationFunctor O ρ₀) f g hg
  invFun p :=
    let z := (GaloisDeformation.framedPullbackEquiv ρ₀.hom f g hg).symm
      ⟨(p.1.1.toFramedLift, p.1.2.toFramedLift), congrArg ContFramedLift.toFramedLift p.2⟩
    { toFramedLift := z
      isOpen_ker := by
        rw [isOpen_ker_pullback_iff f g hg z, GaloisDeformation.framedPullbackEquiv_symm_fst,
          GaloisDeformation.framedPullbackEquiv_symm_snd]
        exact ⟨p.1.1.isOpen_ker, p.1.2.isOpen_ker⟩ }
  left_inv z := by
    apply ContFramedLift.toFramedLift_injective
    have hpair : (⟨((ContFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z).toFramedLift,
        (ContFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z).toFramedLift),
        congrArg ContFramedLift.toFramedLift
          (schlessingerPullbackMap (contFramedDeformationFunctor O ρ₀) f g hg z).2⟩ :
        { q : GaloisDeformation.FramedLift ρ₀.hom A' × GaloisDeformation.FramedLift ρ₀.hom A'' //
          GaloisDeformation.FramedLift.map f q.1 = GaloisDeformation.FramedLift.map g q.2 }) =
        GaloisDeformation.framedPullbackEquiv ρ₀.hom f g hg z.toFramedLift :=
      Subtype.ext (Prod.ext
        ((ContFramedLift.toFramedLift_map (ArtinLocalAlg.pullbackFst f g hg) z).trans
          (congrArg (fun q ↦ q.1.1)
            (GaloisDeformation.framedPullbackEquiv_apply ρ₀.hom f g hg z.toFramedLift)).symm)
        ((ContFramedLift.toFramedLift_map (ArtinLocalAlg.pullbackSnd f g hg) z).trans
          (congrArg (fun q ↦ q.1.2)
            (GaloisDeformation.framedPullbackEquiv_apply ρ₀.hom f g hg z.toFramedLift)).symm))
    exact (congrArg (GaloisDeformation.framedPullbackEquiv ρ₀.hom f g hg).symm hpair).trans
      ((GaloisDeformation.framedPullbackEquiv ρ₀.hom f g hg).symm_apply_apply z.toFramedLift)
  right_inv _ := Subtype.ext <| Prod.ext
    (ContFramedLift.toFramedLift_injective
      (GaloisDeformation.framedPullbackEquiv_symm_fst ρ₀.hom f g hg _))
    (ContFramedLift.toFramedLift_injective
      (GaloisDeformation.framedPullbackEquiv_symm_snd ρ₀.hom f g hg _))

/-- Applying `contFramedPullbackEquiv` agrees with `schlessingerPullbackMap`. -/
@[simp] theorem contFramedPullbackEquiv_apply {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (z : ContFramedLift ρ₀ (ArtinLocalAlg.pullback f g hg)) :
    contFramedPullbackEquiv ρ₀ f g hg z =
      schlessingerPullbackMap (contFramedDeformationFunctor O ρ₀) f g hg z := rfl

/-- Pushing `(contFramedPullbackEquiv ρ₀ f g hg).symm p` along `pullbackFst` recovers `p.1.1`. -/
@[simp] theorem contFramedPullbackEquiv_symm_fst {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (p : { p : ContFramedLift ρ₀ A' × ContFramedLift ρ₀ A'' //
      ContFramedLift.map f p.1 = ContFramedLift.map g p.2 }) :
    ContFramedLift.map (ArtinLocalAlg.pullbackFst f g hg)
      ((contFramedPullbackEquiv ρ₀ f g hg).symm p) = p.1.1 :=
  congrArg (fun q ↦ q.1.1) ((contFramedPullbackEquiv ρ₀ f g hg).apply_symm_apply p)

/-- Pushing `(contFramedPullbackEquiv ρ₀ f g hg).symm p` along `pullbackSnd` recovers `p.1.2`. -/
@[simp] theorem contFramedPullbackEquiv_symm_snd {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A)
    (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (p : { p : ContFramedLift ρ₀ A' × ContFramedLift ρ₀ A'' //
      ContFramedLift.map f p.1 = ContFramedLift.map g p.2 }) :
    ContFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg)
      ((contFramedPullbackEquiv ρ₀ f g hg).symm p) = p.1.2 :=
  congrArg (fun q ↦ q.1.2) ((contFramedPullbackEquiv ρ₀ f g hg).apply_symm_apply p)

/-- `schlessingerPullbackMap` for `contFramedDeformationFunctor O ρ₀` is bijective along every
surjective `g` in `ArtinLocalAlg O k`. -/
theorem bijective_schlessingerPullbackMap_contFramedDeformationFunctor
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    Function.Bijective (schlessingerPullbackMap (contFramedDeformationFunctor O ρ₀) f g hg) :=
  (contFramedPullbackEquiv ρ₀ f g hg).bijective

/-- Unconditional `PreservesSchlessingerPullbacks` instance for `contFramedDeformationFunctor O ρ₀`
(supplying `HasSchlessingerH1`, `HasSchlessingerH2`, and `HasSchlessingerH4`). -/
scoped instance instPreservesSchlessingerPullbacksContFramedDeformationFunctor :
    PreservesSchlessingerPullbacks (contFramedDeformationFunctor O ρ₀) :=
  ⟨fun f g hg ↦ bijective_schlessingerPullbackMap_contFramedDeformationFunctor ρ₀ f g hg⟩

/-- Explicit theorem form of `HasSchlessingerH1` for `contFramedDeformationFunctor O ρ₀`. -/
theorem hasSchlessingerH1_contFramedDeformationFunctor :
    HasSchlessingerH1 (contFramedDeformationFunctor O ρ₀) := inferInstance

/-- Explicit theorem form of `HasSchlessingerH2` for `contFramedDeformationFunctor O ρ₀`. -/
theorem hasSchlessingerH2_contFramedDeformationFunctor :
    HasSchlessingerH2 (contFramedDeformationFunctor O ρ₀) := inferInstance

/-- Explicit theorem form of unconditional `HasSchlessingerH4` for `contFramedDeformationFunctor`.
-/
theorem hasSchlessingerH4_contFramedDeformationFunctor :
    HasSchlessingerH4 (contFramedDeformationFunctor O ρ₀) := inferInstance

/-- `toContDeformationNatTrans O ρ₀` is unconditionally formally smooth. -/
scoped instance instIsFormallySmoothNatTransToContDeformation :
    IsFormallySmoothNatTrans (toContDeformationNatTrans O ρ₀) where
  surjective_relativeLiftingMap p hp := by
    rintro ⟨⟨ρ, x'⟩, hcompat⟩
    obtain ⟨ρ', rfl⟩ := ContDeformation.mk_surjective x'
    obtain ⟨u, hu⟩ :=
      areContStrictlyEquivalent_iff.mp (ContDeformation.mk_eq_mk_iff.mp hcompat.symm)
    obtain ⟨u', hu'⟩ := GaloisDeformation.mapKerAugmentationGL_surjective_of_surjective (n := n) p
      hp u
    refine ⟨u' • ρ', Subtype.ext <| Prod.ext ?_ (ContDeformation.mk_smul u' ρ')⟩
    change ContFramedLift.map p (u' • ρ') = ρ
    rw [ContFramedLift.map_smul, hu', hu]

/-- Unconditional surjectivity of `schlessingerPullbackMap` for `contDeformationFunctor O ρ₀` along
every surjective `g` in `ArtinLocalAlg O k`. -/
theorem surjective_schlessingerPullbackMap_contDeformationFunctor {A' A'' A : ArtinLocalAlg O k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom) :
    Function.Surjective (schlessingerPullbackMap (contDeformationFunctor O ρ₀) f g hg) := by
  rintro ⟨⟨x', x''⟩, hp⟩
  obtain ⟨ρ', rfl⟩ := ContDeformation.mk_surjective x'
  obtain ⟨ρ'', rfl⟩ := ContDeformation.mk_surjective x''
  obtain ⟨u, hu⟩ := areContStrictlyEquivalent_iff.mp (ContDeformation.mk_eq_mk_iff.mp hp)
  obtain ⟨u'', hu''⟩ := GaloisDeformation.mapKerAugmentationGL_surjective_of_surjective (n := n) g
    hg u⁻¹
  have hglue : ContFramedLift.map f ρ' = ContFramedLift.map g (u'' • ρ'') := by
    rw [ContFramedLift.map_smul, hu'', ← hu, inv_smul_smul]
  let z := (contFramedPullbackEquiv ρ₀ f g hg).symm ⟨(ρ', u'' • ρ''), hglue⟩
  refine ⟨ContDeformation.mk z, Subtype.ext <| Prod.ext ?_ ?_⟩
  · change ContDeformation.map (ArtinLocalAlg.pullbackFst f g hg) (ContDeformation.mk z) =
      ContDeformation.mk ρ'
    rw [ContDeformation.map_mk, contFramedPullbackEquiv_symm_fst]
  · change ContDeformation.map (ArtinLocalAlg.pullbackSnd f g hg) (ContDeformation.mk z) =
      ContDeformation.mk ρ''
    rw [ContDeformation.map_mk, contFramedPullbackEquiv_symm_snd, ContDeformation.mk_smul]

/-- Unconditional Schlessinger condition $(H_1)$ for `contDeformationFunctor O ρ₀`. -/
scoped instance instHasSchlessingerH1ContDeformationFunctor :
    HasSchlessingerH1 (contDeformationFunctor O ρ₀) where
  surjective_pullback_of_isSmallExtension f g hg :=
    surjective_schlessingerPullbackMap_contDeformationFunctor ρ₀ f g hg.surjective

/-- Pullback injectivity on discrete `GaloisDeformation.Deformation` implies pullback bijectivity
for `contDeformationFunctor O ρ₀`. -/
theorem bijective_schlessingerPullbackMap_contDeformationFunctor_of_discrete_injective
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (hinj : Function.Injective (GaloisDeformation.deformationPullbackComparison ρ₀.hom f g hg)) :
    Function.Bijective (schlessingerPullbackMap (contDeformationFunctor O ρ₀) f g hg) := by
  refine ⟨fun x₁ x₂ hx ↦ ContDeformation.toDeformation_injective <| hinj ?_,
    surjective_schlessingerPullbackMap_contDeformationFunctor ρ₀ f g hg⟩
  have h₁ : ContDeformation.map (ArtinLocalAlg.pullbackFst f g hg) x₁ =
      ContDeformation.map (ArtinLocalAlg.pullbackFst f g hg) x₂ := congrArg (fun q ↦ q.1.1) hx
  have h₂ : ContDeformation.map (ArtinLocalAlg.pullbackSnd f g hg) x₁ =
      ContDeformation.map (ArtinLocalAlg.pullbackSnd f g hg) x₂ := congrArg (fun q ↦ q.1.2) hx
  exact Subtype.ext <| Prod.ext
    ((ContDeformation.toDeformation_map _ x₁).symm.trans
      ((congrArg ContDeformation.toDeformation h₁).trans (ContDeformation.toDeformation_map _ x₂)))
    ((ContDeformation.toDeformation_map _ x₁).symm.trans
      ((congrArg ContDeformation.toDeformation h₂).trans (ContDeformation.toDeformation_map _ x₂)))

/-- Centralizer-lifting criterion for pullback bijectivity of `contDeformationFunctor O ρ₀`. -/
theorem bijective_schlessingerPullbackMap_contDeformationFunctor_of_centralizer_surj
    {A' A'' A : ArtinLocalAlg O k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom)
    (hsurj : ∀ (ρ'' : ContFramedLift ρ₀ A'') (w : GaloisDeformation.kerAugmentationGL n A),
      w • ContFramedLift.map g ρ'' = ContFramedLift.map g ρ'' →
        ∃ v'' : GaloisDeformation.kerAugmentationGL n A'',
          v'' • ρ'' = ρ'' ∧ GaloisDeformation.mapKerAugmentationGL g v'' = w) :
    Function.Bijective (schlessingerPullbackMap (contDeformationFunctor O ρ₀) f g hg) := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, surjective_schlessingerPullbackMap_contDeformationFunctor ρ₀ f g hg⟩
  obtain ⟨z₁, rfl⟩ := ContDeformation.mk_surjective x₁
  obtain ⟨z₂, rfl⟩ := ContDeformation.mk_surjective x₂
  obtain ⟨u', hu'⟩ := areContStrictlyEquivalent_iff.mp
    (ContDeformation.mk_eq_mk_iff.mp (congrArg (fun q ↦ q.1.1) hx))
  obtain ⟨u'', hu''⟩ := areContStrictlyEquivalent_iff.mp
    (ContDeformation.mk_eq_mk_iff.mp (congrArg (fun q ↦ q.1.2) hx))
  set ρ'₁ := ContFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z₁
  set ρ''₁ := ContFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z₁
  have hbase₁ : ContFramedLift.map f ρ'₁ = ContFramedLift.map g ρ''₁ :=
    (schlessingerPullbackMap (contFramedDeformationFunctor O ρ₀) f g hg z₁).2
  have hbase₂ : ContFramedLift.map f (u' • ρ'₁) = ContFramedLift.map g (u'' • ρ''₁) :=
    hu' ▸ hu'' ▸ (schlessingerPullbackMap (contFramedDeformationFunctor O ρ₀) f g hg z₂).2
  obtain ⟨v'', hv''fix, hv''map⟩ := hsurj ρ''₁
    ((GaloisDeformation.mapKerAugmentationGL f u')⁻¹ *
      GaloisDeformation.mapKerAugmentationGL g u'')
    (by
      rw [mul_smul, ← ContFramedLift.map_smul g, ← hbase₂, ContFramedLift.map_smul f, hbase₁,
        inv_smul_smul])
  let u''tilde : GaloisDeformation.kerAugmentationGL n A'' := u'' * v''⁻¹
  have hu''tilde : u''tilde • ρ''₁ = ContFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z₂ := by
    have hv''inv : v''⁻¹ • ρ''₁ = ρ''₁ := by
      nth_rw 1 [← hv''fix]
      exact inv_smul_smul v'' ρ''₁
    rw [mul_smul, hv''inv, hu'']
  have hcompat : GaloisDeformation.mapKerAugmentationGL f u' =
      GaloisDeformation.mapKerAugmentationGL g u''tilde := by
    rw [map_mul, map_inv, hv''map, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  let u := (GaloisDeformation.kerAugmentationGLPullbackMulEquiv n f g hg).symm
    ⟨(u', u''tilde), GaloisDeformation.mem_kerAugmentationGLPullbackSubgroup_iff.mpr hcompat⟩
  refine ContDeformation.mk_eq_mk_iff.mpr (areContStrictlyEquivalent_iff.mpr ⟨u, ?_⟩)
  apply (bijective_schlessingerPullbackMap_contFramedDeformationFunctor ρ₀ f g hg).1
  refine Subtype.ext <| Prod.ext ?_ ?_
  · change ContFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) (u • z₁) =
      ContFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z₂
    rw [ContFramedLift.map_smul, GaloisDeformation.mapKerAugmentationGL_pullbackFst_symm, hu']
  · change ContFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) (u • z₁) =
      ContFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z₂
    rw [ContFramedLift.map_smul, GaloisDeformation.mapKerAugmentationGL_pullbackSnd_symm,
      hu''tilde]

/-- Over `residue O k`, `schlessingerPullbackMap` for `contDeformationFunctor O ρ₀` is bijective. -/
theorem bijective_schlessingerPullbackMap_contDeformationFunctor_residue
    (A' A'' : ArtinLocalAlg O k) :
    Function.Bijective
      (schlessingerPullbackMap (contDeformationFunctor O ρ₀)
        (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue A'')
        (ArtinLocalAlg.toResidue_surjective A'')) :=
  bijective_schlessingerPullbackMap_contDeformationFunctor_of_discrete_injective ρ₀
    (ArtinLocalAlg.toResidue A') (ArtinLocalAlg.toResidue A'')
    (ArtinLocalAlg.toResidue_surjective A'')
    (GaloisDeformation.deformationResiduePullbackBijective ρ₀.hom A' A'').1

/-- Unconditional Schlessinger condition $(H_2)$ for `contDeformationFunctor O ρ₀`. -/
scoped instance instHasSchlessingerH2ContDeformationFunctor :
    HasSchlessingerH2 (contDeformationFunctor O ρ₀) where
  bijective_pullback_dualNumbers A' :=
    bijective_schlessingerPullbackMap_contDeformationFunctor_residue ρ₀ A'
      (ArtinLocalAlg.dualNumbers O k)

/-- Bridge: `contFramedDeformationFunctor O ρ₀` satisfies `IsPredeformationFunctor` and
`PreservesSurjectivePullbacks` (hence `SatisfiesH1`, `SatisfiesH2`, and `SatisfiesH4`). -/
theorem isPredeformationFunctor_and_preservesSurjectivePullbacks_contFramed :
    IsPredeformationFunctor (contFramedDeformationFunctor O ρ₀) ∧
      PreservesSurjectivePullbacks (contFramedDeformationFunctor O ρ₀) :=
  ⟨⟨⟨residueContFramedLift O ρ₀⟩,
    ⟨fun _ _ ↦ Subsingleton.elim (α := ContFramedLift ρ₀ (ArtinLocalAlg.residue O k)) _ _⟩⟩,
   ⟨fun f g hg ↦ bijective_schlessingerPullbackMap_contFramedDeformationFunctor ρ₀ f g hg⟩⟩

/-- Bridge: `contDeformationFunctor O ρ₀` satisfies `IsPredeformationFunctor`,
`HasSurjectivePullbackLifting` (hence `SatisfiesH1`), and `SatisfiesH2`. -/
theorem isPredeformationFunctor_and_satisfiesH1_H2_contDeformation :
    IsPredeformationFunctor (contDeformationFunctor O ρ₀) ∧
      HasSurjectivePullbackLifting (contDeformationFunctor O ρ₀) ∧
      SatisfiesH2 (contDeformationFunctor O ρ₀) :=
  ⟨⟨⟨residueContDeformation O ρ₀⟩,
    ⟨fun _ _ ↦ Subsingleton.elim (α := ContDeformation ρ₀ (ArtinLocalAlg.residue O k)) _ _⟩⟩,
   ⟨fun f g hg ↦ surjective_schlessingerPullbackMap_contDeformationFunctor ρ₀ f g hg⟩,
   ⟨fun A' ↦ bijective_schlessingerPullbackMap_contDeformationFunctor_residue ρ₀ A'
     (ArtinLocalAlg.dualNumbers O k)⟩⟩
end TopologicalPullbacks

/-- When `G` carries the discrete topology, `ContFramedLift ρ₀ A ≃ FramedLift ρ₀.hom A`. -/
def contFramedLiftDiscreteEquiv [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k)
    (A : ArtinLocalAlg O k) : ContFramedLift ρ₀ A ≃ GaloisDeformation.FramedLift ρ₀.hom A :=
  ⟨ContFramedLift.toFramedLift, fun ρ ↦ ⟨ρ, isOpen_discrete _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (O) in
/-- Natural isomorphism `contFramedDeformationFunctor O ρ₀ ≅ framedDeformationFunctor ρ₀.hom` for
discrete `G`. -/
def contFramedDeformationFunctorIsoOfDiscrete
    [IsTopologicalGroup G] [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k) :
    contFramedDeformationFunctor O ρ₀ ≅
      GaloisDeformation.framedDeformationFunctor (Λ := O) ρ₀.hom :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (contFramedLiftDiscreteEquiv ρ₀ A)) (fun _ ↦ rfl)

variable (O) in
/-- Forward morphism of `contFramedDeformationFunctorIsoOfDiscrete` is `forgetContFramedNatTrans`.
-/
@[scoped simp] theorem contFramedDeformationFunctorIsoOfDiscrete_hom
    [IsTopologicalGroup G] [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k) :
    (contFramedDeformationFunctorIsoOfDiscrete O ρ₀).hom = forgetContFramedNatTrans O ρ₀ := rfl

/-- When `G` carries the discrete topology, `ContDeformation ρ₀ A ≃ Deformation ρ₀.hom A`. -/
def contDeformationDiscreteEquiv [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k)
    (A : ArtinLocalAlg O k) : ContDeformation ρ₀ A ≃ GaloisDeformation.Deformation ρ₀.hom A where
  toFun := ContDeformation.toDeformation
  invFun := Quotient.map (contFramedLiftDiscreteEquiv ρ₀ A).symm
    fun _ _ h ↦ areContStrictlyEquivalent_iff_toFramedLift.mpr
      (GaloisDeformation.strictEquivSetoid_rel.mp h)
  left_inv x := by
    obtain ⟨ρ, rfl⟩ := ContDeformation.mk_surjective x
    rfl
  right_inv y := by
    obtain ⟨ρ, rfl⟩ := GaloisDeformation.Deformation.mk_surjective y
    rw [GaloisDeformation.Deformation.mk_def]
    exact (ContDeformation.toDeformation_mk ⟨ρ, isOpen_discrete _⟩).trans
      (GaloisDeformation.Deformation.mk_def ρ)

variable (O) in
/-- Natural isomorphism `contDeformationFunctor O ρ₀ ≅ deformationFunctor ρ₀.hom` for discrete `G`.
-/
def contDeformationFunctorIsoOfDiscrete
    [IsTopologicalGroup G] [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k) :
    contDeformationFunctor O ρ₀ ≅ GaloisDeformation.deformationFunctor (Λ := O) ρ₀.hom :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso (contDeformationDiscreteEquiv ρ₀ A)) fun f ↦
    ConcreteCategory.hom_ext _ _ (ContDeformation.toDeformation_map f)

variable (O) in
/-- Forward morphism of `contDeformationFunctorIsoOfDiscrete` is `forgetContDeformationNatTrans`. -/
@[scoped simp] theorem contDeformationFunctorIsoOfDiscrete_hom
    [IsTopologicalGroup G] [DiscreteTopology G] (ρ₀ : ContinuousResidualRep G n k) :
    (contDeformationFunctorIsoOfDiscrete O ρ₀).hom = forgetContDeformationNatTrans O ρ₀ :=
  NatTrans.ext <| funext fun _ ↦ rfl
end UnconditionalSchlessinger

/-! ### 4. Profinite non-vacuity on $\mathbb{Z}_p$ and sharpness on $\prod \mathbb{F}_2$ -/

section ProfiniteWitnessesAndSharpness

/-- Upper-triangular unipotent `2 × 2` invertible matrix `[[1, a], [0, 1]]` over `R`. -/
def unipotentUpperGL2 {R : Type*} [CommRing R] (a : R) :
    Matrix.GeneralLinearGroup (Fin 2) R where
  val := Matrix.of ![![1, a], ![0, 1]]
  inv := Matrix.of ![![1, -a], ![0, 1]]
  val_inv := by
    ext i j
    revert i j
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    exact ⟨⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
            by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
           ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
            by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  inv_val := by
    ext i j
    revert i j
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    exact ⟨⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
            by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
           ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
            by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩

/-- Multiplicativity `unipotentUpperGL2 (a + b) = unipotentUpperGL2 a * unipotentUpperGL2 b`. -/
theorem unipotentUpperGL2_add {R : Type*} [CommRing R] (a b : R) :
    unipotentUpperGL2 (a + b) = unipotentUpperGL2 a * unipotentUpperGL2 b := by
  apply Units.ext
  ext i j
  revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two, add_comm]⟩,
         ⟨by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two],
          by simp [unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two]⟩⟩

/-- Identity evaluation `unipotentUpperGL2 0 = 1`. -/
@[simp] theorem unipotentUpperGL2_zero {R : Type*} [CommRing R] :
    unipotentUpperGL2 (0 : R) = 1 := by
  apply Units.ext
  ext i j
  revert i j
  rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private lemma dual_one_add_inr_mul {k : Type*} [Field k] (a b : k) :
    (1 + TrivSqZeroExt.inr a : k[ε]) * (1 + TrivSqZeroExt.inr b) =
      1 + TrivSqZeroExt.inr (a + b) := by
  rw [mul_add, mul_one, add_mul, one_mul, TrivSqZeroExt.inr_mul_inr, add_zero, add_assoc,
    TrivSqZeroExt.inr_add]

private noncomputable def dualScalarFramedLift (O : Type*) [CommRing O] {k : Type*} [Field k]
    [Algebra O k] {G : Type*} [Group G] [TopologicalSpace G] (n : Type*) [Fintype n]
    [DecidableEq n] (χ : G →* Multiplicative k) :
    GaloisDeformation.FramedLift (trivialResidualRep G n k).hom
      (ArtinLocalAlg.dualNumbers O k) :=
  let D := ArtinLocalAlg.dualNumbers O k
  let m (a : k) : D.obj.left := (TrivSqZeroExt.inr a : k[ε])
  let s (a : k) : GaloisDeformation.kerAugmentationGL n D :=
    GaloisDeformation.scalarOneAddMaximal (n := n) D (m a)
      (ArtinLocalAlg.inr_mem_maximalIdeal_dualNumbers O k a)
  { hom :=
      { toFun := fun g ↦ (s (Multiplicative.toAdd (χ g))).1
        map_one' := by
          have h0 : Multiplicative.toAdd (χ 1) = 0 := by
            rw [map_one, toAdd_one]
          rw [h0]
          exact congrArg Subtype.val (GaloisDeformation.scalarOneAddMaximal_zero (n := n) D)
        map_mul' := fun g h ↦ by
          apply Units.ext
          have hv (a : k) : ((s a).1 : Matrix n n D.obj.left) = Matrix.scalar n (1 + m a) :=
            GaloisDeformation.val_coe_scalarOneAddMaximal (n := n) D (m a) _
          rw [Units.val_mul, hv, hv, hv, ← map_mul (Matrix.scalar n)]
          congr 1
          rw [map_mul, toAdd_mul]
          exact (dual_one_add_inr_mul (Multiplicative.toAdd (χ g))
            (Multiplicative.toAdd (χ h))).symm }
    augmentation_map := fun g ↦
      GaloisDeformation.map_augmentation_kerAugmentationGL (s (Multiplicative.toAdd (χ g))) }

private lemma ker_dualScalarFramedLift (O : Type*) [CommRing O] {k : Type*} [Field k] [Algebra O k]
    {G : Type*} [Group G] [TopologicalSpace G] (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n]
    (χ : G →* Multiplicative k) : (dualScalarFramedLift O n χ).hom.ker = χ.ker := by
  ext g
  simp only [MonoidHom.mem_ker]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hsub : GaloisDeformation.scalarOneAddMaximal (n := n) (ArtinLocalAlg.dualNumbers O k)
        (TrivSqZeroExt.inr (Multiplicative.toAdd (χ g)) : k[ε])
        (ArtinLocalAlg.inr_mem_maximalIdeal_dualNumbers O k _) =
        GaloisDeformation.scalarOneAddMaximal (n := n) (ArtinLocalAlg.dualNumbers O k) 0
          (Ideal.zero_mem _) :=
      Subtype.ext (hg.trans (congrArg Subtype.val
        (GaloisDeformation.scalarOneAddMaximal_zero (n := n) (ArtinLocalAlg.dualNumbers O k))).symm)
    have hinr := (GaloisDeformation.scalarOneAddMaximal_eq_iff (n := n)
      (ArtinLocalAlg.dualNumbers O k) _ _).mp hsub
    exact Multiplicative.toAdd.injective
      ((congrArg TrivSqZeroExt.snd hinr).trans toAdd_one.symm)
  · dsimp only [dualScalarFramedLift, MonoidHom.coe_mk, OneHom.coe_mk]
    have h0 : Multiplicative.toAdd (χ g) = 0 := by
      rw [hg, toAdd_one]
    simp only [h0, TrivSqZeroExt.inr_zero]
    exact congrArg Subtype.val
      (GaloisDeformation.scalarOneAddMaximal_zero (n := n) (ArtinLocalAlg.dualNumbers O k))

/-- Reduction character `Multiplicative ℤ_[p] →* Multiplicative (ZMod p)` via `PadicInt.toZMod`. -/
noncomputable def padicToZModMulHom (p : ℕ) [Fact p.Prime] :
    Multiplicative ℤ_[p] →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (PadicInt.toZMod (Multiplicative.toAdd g))
  map_one' := by
    rw [toAdd_one, map_zero, ofAdd_zero]
  map_mul' g h := by
    rw [toAdd_mul, map_add, ofAdd_add]

/-- The kernel of `padicToZModMulHom p` is open in `Multiplicative ℤ_[p]`. -/
theorem isOpen_ker_padicToZModMulHom (p : ℕ) [Fact p.Prime] :
    IsOpen ((padicToZModMulHom p).ker : Set (Multiplicative ℤ_[p])) := by
  have hp1 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  have hsub : ∀ x : ℤ_[p], x ∈ Metric.ball (0 : ℤ_[p]) (p : ℝ)⁻¹ → PadicInt.toZMod x = 0 := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : ‖x‖ ≤ (p : ℝ) ^ (-1 : ℤ) := by
      simpa [zpow_neg_one] using hx.le
    have hmem : x ∈ Ideal.span {(p : ℤ_[p]) ^ 1} :=
      (PadicInt.norm_le_pow_iff_mem_span_pow x 1).mp hle
    rwa [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
  rw [isOpen_iff_mem_nhds]
  intro g hg
  have hcont : Continuous (fun h : Multiplicative ℤ_[p] ↦ Multiplicative.toAdd (g⁻¹ * h)) :=
    continuous_toAdd.comp (continuous_const.mul continuous_id)
  have hpre : (fun h : Multiplicative ℤ_[p] ↦ Multiplicative.toAdd (g⁻¹ * h)) ⁻¹'
      Metric.ball (0 : ℤ_[p]) (p : ℝ)⁻¹ ∈ 𝓝 g := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using Metric.ball_mem_nhds 0 hp1
  refine Filter.mem_of_superset hpre fun h hh ↦ ?_
  have hg0 : PadicInt.toZMod (Multiplicative.toAdd g) = 0 := by
    simpa [padicToZModMulHom] using congrArg Multiplicative.toAdd hg
  have hdiff : PadicInt.toZMod (Multiplicative.toAdd (g⁻¹ * h)) = 0 := hsub _ hh
  rw [toAdd_mul, toAdd_inv, map_add, map_neg, hg0, neg_zero, zero_add] at hdiff
  change Multiplicative.ofAdd (PadicInt.toZMod (Multiplicative.toAdd h)) = 1
  rw [hdiff, ofAdd_zero]

/-- The profinite group `Multiplicative ℤ_[p]` does not carry the discrete topology. -/
theorem not_discreteTopology_multiplicative_padicInt (p : ℕ) [hp : Fact p.Prime] :
    ¬ DiscreteTopology (Multiplicative ℤ_[p]) := by
  intro _
  have hopen : IsOpen ({(1 : Multiplicative ℤ_[p])} : Set (Multiplicative ℤ_[p])) :=
    isOpen_discrete _
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds rfl :
      Multiplicative.ofAdd ⁻¹' ({1} : Set (Multiplicative ℤ_[p])) ∈ 𝓝 (0 : ℤ_[p]))
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hr
    (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt : (1 : ℝ) < p))
  have hpm_mem : ((p : ℤ_[p]) ^ (m + 1)) ∈ Metric.ball (0 : ℤ_[p]) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖((p : ℤ_[p]) ^ (m + 1))‖ ≤ (p : ℝ) ^ (-(m + 1 : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow _ (m + 1)).mpr (Ideal.mem_span_singleton_self _)
    have hle : (p : ℝ) ^ (-(m + 1 : ℤ)) ≤ ((p : ℝ)⁻¹) ^ m := by
      rw [zpow_neg, ← inv_zpow, show (m + 1 : ℤ) = (m : ℤ) + 1 from rfl, zpow_add₀
        (inv_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)), zpow_natCast, zpow_one]
      exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) m)
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.out.pos))
    exact lt_of_le_of_lt (hnorm.trans hle) hm
  have hp0 : ((p : ℤ_[p]) ^ (m + 1)) = 0 :=
    Multiplicative.ofAdd.injective ((hball hpm_mem).trans ofAdd_zero.symm)
  exact pow_ne_zero (m + 1) (Nat.cast_ne_zero.mpr hp.out.ne_zero) hp0

/-- Non-trivial rank-two unipotent continuous residual representation
`x ↦ [[1, toZMod x], [0, 1]]` of `Multiplicative ℤ_[p]` over `ZMod p`. -/
noncomputable def padicUnipotentResidualRep (p : ℕ) [Fact p.Prime] :
    ContinuousResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p) where
  hom :=
    { toFun := fun g ↦ unipotentUpperGL2 (PadicInt.toZMod (Multiplicative.toAdd g))
      map_one' := by
        rw [toAdd_one, map_zero, unipotentUpperGL2_zero]
      map_mul' := fun g h ↦ by
        rw [toAdd_mul, map_add, unipotentUpperGL2_add] }
  isOpen_ker := isOpen_subgroup_of_le_isOpen (isOpen_ker_padicToZModMulHom p) fun g hg ↦ by
    have hg0 : PadicInt.toZMod (Multiplicative.toAdd g) = 0 := by
      simpa [padicToZModMulHom] using congrArg Multiplicative.toAdd hg
    change unipotentUpperGL2 (PadicInt.toZMod (Multiplicative.toAdd g)) = 1
    rw [hg0, unipotentUpperGL2_zero]

/-- Concrete non-discrete profinite ground witness: `padicUnipotentResidualRep p` satisfies
`IsOpenKerRep` on `Multiplicative ℤ_[p]`. -/
theorem isOpenKerRep_padicUnipotentResidualRep (p : ℕ) [Fact p.Prime] :
    IsOpenKerRep (padicUnipotentResidualRep p).hom :=
  (padicUnipotentResidualRep p).isOpen_ker

/-- Concrete profinite ground witness on `G = ℕ → Multiplicative (ZMod 2)`: the trivial rank-one
representation over `ZMod 2` satisfies `IsOpenKerRep`. -/
theorem isOpenKerRep_trivial_pi_zmod_two :
    IsOpenKerRep
      (1 : (ℕ → Multiplicative (ZMod 2)) →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 2)) :=
  isOpenKerRep_one

/-- On `Multiplicative ℤ_[p]`, `padicUnipotentResidualRep p` is nontrivial and admits two distinct
strictly equivalent continuous framed lifts over `ArtinLocalAlg.dualNumbers ℤ (ZMod p)`. -/
theorem exists_padicInt_areContStrictlyEquivalent_and_ne (p : ℕ) [Fact p.Prime] :
    (padicUnipotentResidualRep p).hom ≠ 1 ∧
      ∃ ρ₁ ρ₂ : ContFramedLift (padicUnipotentResidualRep p)
        (ArtinLocalAlg.dualNumbers ℤ (ZMod p)),
        AreContStrictlyEquivalent ρ₁ ρ₂ ∧ ρ₁ ≠ ρ₂ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let D := ArtinLocalAlg.dualNumbers ℤ (ZMod p)
  have hne1 : (padicUnipotentResidualRep p).hom ≠ 1 := fun h ↦ by
    have h01 := congrArg
      (fun f : Multiplicative ℤ_[p] →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) ↦
        (f (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
    have hL : (((padicUnipotentResidualRep p).hom (Multiplicative.ofAdd 1) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) = 1 := by
      change (unipotentUpperGL2 (PadicInt.toZMod (p := p) 1) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 1
      rw [map_one]
      rfl
    exact one_ne_zero (hL.symm.trans h01)
  let ρ₁ : ContFramedLift (padicUnipotentResidualRep p) D :=
    ContFramedLift.map (ArtinLocalAlg.fromResidueDualNumbers ℤ (ZMod p))
      (residueContFramedLift ℤ (padicUnipotentResidualRep p))
  let epsD : D.obj.left := (DualNumber.eps : (ZMod p)[ε])
  let E₀₀ : Matrix (Fin 2) (Fin 2) D.obj.left :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then epsD else 0
  let u : GaloisDeformation.kerAugmentationGL (Fin 2) D :=
    GaloisDeformation.oneAddMaximal D E₀₀ fun i j ↦ by
      simp only [E₀₀, Matrix.of_apply]
      split_ifs
      · exact ArtinLocalAlg.inr_mem_maximalIdeal_dualNumbers ℤ (ZMod p) 1
      · exact Ideal.zero_mem _
  refine ⟨hne1, ρ₁, u • ρ₁, areContStrictlyEquivalent_iff.mpr ⟨u, rfl⟩, fun h ↦ ?_⟩
  have hg1 : u.1 * ρ₁.hom (Multiplicative.ofAdd 1) * u.1⁻¹ =
      ρ₁.hom (Multiplicative.ofAdd 1) := by
    have hhom := congrArg (fun ρ ↦ ρ.hom (Multiplicative.ofAdd 1)) h.symm
    rwa [ContFramedLift.smul_hom_apply] at hhom
  have hcomm : (u.1 : Matrix (Fin 2) (Fin 2) D.obj.left) *
      (ρ₁.hom (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) D.obj.left) =
      (ρ₁.hom (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) D.obj.left) *
        (u.1 : Matrix (Fin 2) (Fin 2) D.obj.left) :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp hg1)
  have h01 := congrFun (congrFun hcomm 0) 1
  let U₁ : Matrix (Fin 2) (Fin 2) D.obj.left := Matrix.of ![![1, 1], ![0, 1]]
  have hρval : (ρ₁.hom (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) D.obj.left) = U₁ := by
    have hgl : ρ₁.hom (Multiplicative.ofAdd 1) =
        Matrix.GeneralLinearGroup.map
          (ArtinLocalAlg.fromResidueDualNumbers ℤ (ZMod p)).hom.left.hom.toRingHom
          ((residueContFramedLift ℤ (padicUnipotentResidualRep p)).hom
            (Multiplicative.ofAdd 1)) := ContFramedLift.map_hom_apply _ _ _
    have hres : (residueContFramedLift ℤ (padicUnipotentResidualRep p)).hom
        (Multiplicative.ofAdd 1) =
        (unipotentUpperGL2 1 :
          Matrix.GeneralLinearGroup (Fin 2) (ArtinLocalAlg.residue ℤ (ZMod p)).obj.left) := by
      refine (residueContFramedLift_hom_apply ℤ (padicUnipotentResidualRep p) _).trans ?_
      change unipotentUpperGL2 (PadicInt.toZMod (p := p) 1) = unipotentUpperGL2 1
      rw [map_one]
    rw [hgl, hres]
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply]
    revert i j
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    exact ⟨⟨map_one _, map_one _⟩, ⟨map_zero _, map_one _⟩⟩
  rw [GaloisDeformation.val_coe_oneAddMaximal D E₀₀ _, hρval] at h01
  have hL : ((1 + E₀₀) * U₁) 0 1 = 1 + epsD := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h00 : (1 + E₀₀) 0 0 = 1 + epsD := rfl
    have h01' : (1 + E₀₀) 0 1 = 0 := add_zero 0
    rw [h00, h01', show U₁ 0 1 = 1 from rfl, show U₁ 1 1 = 1 from rfl, mul_one, zero_mul, add_zero]
  have hR : (U₁ * (1 + E₀₀)) 0 1 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h01' : (1 + E₀₀) 0 1 = 0 := add_zero 0
    have h11 : (1 + E₀₀) 1 1 = 1 := add_zero 1
    rw [show U₁ 0 0 = 1 from rfl, show U₁ 0 1 = 1 from rfl, h01', h11, mul_zero, mul_one, zero_add]
  have heq : (1 : (ZMod p)[ε]) + DualNumber.eps = 1 := hL.symm.trans (h01.trans hR)
  exact DualNumber.eps_ne_zero (add_eq_left.mp heq)

/-- On `Multiplicative ℤ_[p]`, `trivialResidualRep` in rank two over `ZMod p` admits two
non-strictly-equivalent continuous framed lifts over `ArtinLocalAlg.dualNumbers ℤ (ZMod p)`. -/
theorem exists_padicInt_not_areContStrictlyEquivalent (p : ℕ) [Fact p.Prime] :
    ∃ ρ₁ ρ₂ : ContFramedLift (trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p))
      (ArtinLocalAlg.dualNumbers ℤ (ZMod p)),
      ¬ AreContStrictlyEquivalent ρ₁ ρ₂ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let D := ArtinLocalAlg.dualNumbers ℤ (ZMod p)
  let ρ₀ := trivialResidualRep (Multiplicative ℤ_[p]) (Fin 2) (ZMod p)
  let ρ₁ : ContFramedLift ρ₀ D :=
    ContFramedLift.map (ArtinLocalAlg.fromResidueDualNumbers ℤ (ZMod p))
      (residueContFramedLift ℤ ρ₀)
  let ρ₂ : ContFramedLift ρ₀ D :=
    { toFramedLift := dualScalarFramedLift ℤ (Fin 2) (padicToZModMulHom p)
      isOpen_ker := ker_dualScalarFramedLift ℤ (Fin 2) (padicToZModMulHom p) ▸
        isOpen_ker_padicToZModMulHom p }
  refine ⟨ρ₁, ρ₂, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := areContStrictlyEquivalent_iff.mp h
  have hg := congrArg (fun ρ ↦ ρ.hom (Multiplicative.ofAdd 1)) hu
  have hρ1 : ρ₁.hom (Multiplicative.ofAdd 1) = 1 := by
    dsimp only [ρ₁]
    rw [ContFramedLift.map_hom_apply]
    have hres1 : (residueContFramedLift ℤ ρ₀).hom (Multiplicative.ofAdd 1) =
        (1 : Matrix.GeneralLinearGroup (Fin 2) (ArtinLocalAlg.residue ℤ (ZMod p)).obj.left) :=
      residueContFramedLift_hom_apply ℤ ρ₀ (Multiplicative.ofAdd 1)
    rw [hres1, map_one]
  rw [ContFramedLift.smul_hom_apply, hρ1, mul_one, mul_inv_cancel] at hg
  have h00 := congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) D.obj.left ↦
    (M : Matrix (Fin 2) (Fin 2) D.obj.left) 0 0) hg
  have h1 : ((1 : Matrix.GeneralLinearGroup (Fin 2) D.obj.left) :
      Matrix (Fin 2) (Fin 2) D.obj.left) 0 0 = (1 : (ZMod p)[ε]) := rfl
  have h2 : (ρ₂.hom (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) D.obj.left) 0 0 =
      (1 : (ZMod p)[ε]) + DualNumber.eps := by
    refine (GaloisDeformation.scalarOneAddMaximal_apply (n := Fin 2) D
      (TrivSqZeroExt.inr (PadicInt.toZMod (p := p) 1) : (ZMod p)[ε])
      (ArtinLocalAlg.inr_mem_maximalIdeal_dualNumbers ℤ (ZMod p) _) 0 0).trans ?_
    rw [map_one]
    rfl
  exact DualNumber.eps_ne_zero (add_eq_left.mp (h2.symm.trans (h00.symm.trans h1)))

private noncomputable def hyperZModTwoVal (x : ℕ → Multiplicative (ZMod 2)) : ZMod 2 := by
  classical
  exact if {i : ℕ | Multiplicative.toAdd (x i) = 1} ∈ Filter.hyperfilter ℕ then 1 else 0

private lemma zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma eventually_eq_hyperZModTwoVal (x : ℕ → Multiplicative (ZMod 2)) :
    {i : ℕ | Multiplicative.toAdd (x i) = hyperZModTwoVal x} ∈ Filter.hyperfilter ℕ := by
  classical
  dsimp only [hyperZModTwoVal]
  split_ifs with h1
  · exact h1
  · refine Filter.mem_of_superset (f := (Filter.hyperfilter ℕ : Filter ℕ))
      (Ultrafilter.compl_mem_iff_notMem.mpr h1) fun i hi ↦ ?_
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd (x i)) with h0 | h1'
    · exact h0
    · exact False.elim (hi h1')

private noncomputable def hyperZModTwoHom :
    (ℕ → Multiplicative (ZMod 2)) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (hyperZModTwoVal x)
  map_one' := by
    classical
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, toAdd_one]
    dsimp only [hyperZModTwoVal]
    have hempty : {i : ℕ | Multiplicative.toAdd ((1 : ℕ → Multiplicative (ZMod 2)) i) = 1} = ∅ := by
      ext i
      simp
    rw [hempty]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (Filter.empty_notMem _ h)
  map_mul' x y := by
    classical
    apply Multiplicative.toAdd.injective
    rw [toAdd_ofAdd, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd]
    have hxy : {i : ℕ | Multiplicative.toAdd ((x * y) i) =
        hyperZModTwoVal x + hyperZModTwoVal y} ∈ (Filter.hyperfilter ℕ : Filter ℕ) := by
      refine Filter.mem_of_superset
        (Filter.inter_mem (eventually_eq_hyperZModTwoVal x) (eventually_eq_hyperZModTwoVal y))
        fun i ⟨hxi, hyi⟩ ↦ ?_
      change Multiplicative.toAdd (x i * y i) = _
      rw [toAdd_mul, hxi, hyi]
    rcases zmod_two_eq_zero_or_one (hyperZModTwoVal x + hyperZModTwoVal y) with h0 | h1
    · rw [h0] at hxy ⊢
      dsimp only [hyperZModTwoVal]
      refine ite_eq_right_iff.mpr fun hmem1 ↦ False.elim <|
        Filter.empty_notMem (f := (Filter.hyperfilter ℕ : Filter ℕ)) <|
          Filter.mem_of_superset (Filter.inter_mem hxy hmem1) ?_
      rintro i ⟨hi0, hi1⟩
      exact absurd (hi0.symm.trans hi1) zero_ne_one
    · rw [h1] at hxy ⊢
      dsimp only [hyperZModTwoVal]
      exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hxy)

private lemma not_isOpen_ker_hyperZModTwoHom :
    ¬ IsOpen (hyperZModTwoHom.ker : Set (ℕ → Multiplicative (ZMod 2))) := by
  classical
  intro hopen
  let y : ℕ → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds
    (hopen.mem_nhds hyperZModTwoHom.ker.one_mem) y
  have hker : hyperZModTwoVal (I.piecewise 1 y) = 0 := by
    have hm : hyperZModTwoHom (I.piecewise 1 y) = 1 := hI
    simpa [hyperZModTwoHom] using congrArg Multiplicative.toAdd hm
  have h1mem : {i : ℕ | Multiplicative.toAdd (I.piecewise 1 y i) = 1} ∈ Filter.hyperfilter ℕ := by
    refine Filter.mem_of_superset (f := (Filter.hyperfilter ℕ : Filter ℕ))
      I.finite_toSet.compl_mem_hyperfilter fun i hi ↦ ?_
    have hi' : i ∉ I := hi
    simp [Finset.piecewise_eq_of_notMem _ _ _ hi', y]
  have hval1 : hyperZModTwoVal (I.piecewise 1 y) = 1 := by
    dsimp only [hyperZModTwoVal]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h1mem)
  exact one_ne_zero (hval1.symm.trans hker)

/-- Sharpness counterexample on `G = ℕ → Multiplicative (ZMod 2)` (product topology): for every
nonempty finite index set `n`, there exists a discrete framed lift over
`ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2)` whose kernel is NOT open in `G`. -/
theorem exists_discontinuous_framedLift_pi_zmod_two (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    ∃ ρ : GaloisDeformation.FramedLift
      (trivialResidualRep (ℕ → Multiplicative (ZMod 2)) n (ZMod 2)).hom
      (ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2)),
      ¬ IsOpen (ρ.hom.ker : Set (ℕ → Multiplicative (ZMod 2))) :=
  ⟨dualScalarFramedLift (ZMod 2) n hyperZModTwoHom,
    ker_dualScalarFramedLift (ZMod 2) n hyperZModTwoHom ▸ not_isOpen_ker_hyperZModTwoHom⟩

/-- Explicit rank-one (`GL_1(𝔽_2[ε])`) discontinuous framed lift witness on
`G = ℕ → Multiplicative (ZMod 2)`, proving `forgetContFramedNatTrans` is not surjective. -/
theorem exists_discontinuous_framedLift_pi_zmod_two_gl1 :
    ∃ ρ : GaloisDeformation.FramedLift
      (trivialResidualRep (ℕ → Multiplicative (ZMod 2)) (Fin 1) (ZMod 2)).hom
      (ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2)),
      ¬ IsOpenKerRep ρ.hom ∧
      ¬ Function.Surjective
        ((forgetContFramedNatTrans (ZMod 2)
          (trivialResidualRep (ℕ → Multiplicative (ZMod 2)) (Fin 1) (ZMod 2))).app
          (ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2))) := by
  obtain ⟨ρ, hρ⟩ := exists_discontinuous_framedLift_pi_zmod_two (Fin 1)
  exact ⟨ρ, hρ, fun hsurj ↦ let ⟨ρc, hρc⟩ := hsurj ρ
    hρ (hρc ▸ ρc.isOpen_ker)⟩

/-- On `G = ℕ → Multiplicative (ZMod 2)` with the product topology, `contFramedSubfunctor` is a
strictly proper subfunctor (`< ⊤`) of the discrete framed deformation functor. -/
theorem contFramedSubfunctor_pi_zmod_two_lt_top (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    contFramedSubfunctor (ZMod 2)
      (trivialResidualRep (ℕ → Multiplicative (ZMod 2)) n (ZMod 2)) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  obtain ⟨ρ, hρ⟩ := exists_discontinuous_framedLift_pi_zmod_two n
  have hmem : ρ ∈ (contFramedSubfunctor (ZMod 2)
      (trivialResidualRep (ℕ → Multiplicative (ZMod 2)) n (ZMod 2))).obj
      (ArtinLocalAlg.dualNumbers (ZMod 2) (ZMod 2)) := htop ▸ trivial
  exact hρ hmem

end ProfiniteWitnessesAndSharpness

end MazurDeformation
