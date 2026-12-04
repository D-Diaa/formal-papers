module

public import PaperLib.Analysis.CStarAlgebra.QuasiLocalSpinAlgebra.Defs
public import Mathlib.Topology.Algebra.StarSubalgebra
public import TauCeti.Analysis.CStarAlgebra.Completion

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Basic.Real.Basic

/-!
# Quasi-Local Spin $C^*$-Algebras and Local Subalgebras

This module constructs the completed quasi-local spin $C^*$-algebra
`CStarAlgebra.QuasiLocalSiteAlgebra` over an arbitrary site index type $\Gamma$ with positive
on-site spin dimensions $d : \Gamma \to \mathbb{N}_+$, together with its canonical isometric
embeddings (`CStarAlgebra.strictEmbed`, `CStarAlgebra.finsetEmbed`, `CStarAlgebra.siteEmbed`),
its net of norm-closed local $*$-subalgebras `CStarAlgebra.localSubalgebra`, local commutativity on
disjoint regions, and qubit non-vacuity witnesses.

## Main declarations

- `CStarAlgebra.QuasiLocalSiteAlgebra`, `CStarAlgebra.strictEmbed`, `CStarAlgebra.finsetEmbed`,
  `CStarAlgebra.siteEmbed`: uniform completion of `CStarAlgebra.StrictSpinAlgebra` and its
  canonical isometric embeddings.
- `CStarAlgebra.localSubalgebra`, `CStarAlgebra.localSubalgebra_finset`,
  `CStarAlgebra.localSubalgebra_univ`, `CStarAlgebra.commute_localSubalgebra_of_disjoint`:
  norm-closed local $*$-subalgebras, finite-subset matrix identification, density, and Einstein
  locality.
- `CStarAlgebra.nonVacuity_site_noncomm`, `CStarAlgebra.nonVacuity_distinct_sites_comm`,
  `CStarAlgebra.nonVacuity_localSubalgebra_nontrivial`: explicit qubit chain witnesses.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Filter UniformSpace
open scoped ComplexOrder Topology

namespace CStarAlgebra

section QuasiLocalSiteAlgebra

variable {Γ : Type*} (d : Γ → ℕ+)

/-- Quasi-local spin $C^*$-algebra
$\mathcal{A}_\Gamma = \overline{\bigcup_{J} \mathcal{A}_J}$, constructed as the uniform
completion of `StrictSpinAlgebra d`. -/
@[expose] noncomputable def QuasiLocalSiteAlgebra (d : Γ → ℕ+) : Type _ :=
  UniformSpace.Completion (StrictSpinAlgebra d)

/-- Definitional unfolding of `CStarAlgebra.QuasiLocalSiteAlgebra`. -/
theorem quasiLocalSiteAlgebra_def (d : Γ → ℕ+) :
    QuasiLocalSiteAlgebra d = UniformSpace.Completion (StrictSpinAlgebra d) := (rfl)

noncomputable instance instCStarAlgebraQuasiLocalSiteAlgebra :
    CStarAlgebra (QuasiLocalSiteAlgebra d) :=
  let cr : CStarRing (UniformSpace.Completion (StrictSpinAlgebra d)) :=
    UniformSpace.Completion.cstarRing
      (fun (_ : StrictSpinAlgebra d) ↦ CStarRing.norm_star_mul_self.ge)
  let na : NormedAlgebra ℂ (UniformSpace.Completion (StrictSpinAlgebra d)) :=
    { toAlgebra := inferInstance, norm_smul_le := norm_smul_le }
  { toNormedRing := inferInstanceAs
      (NormedRing (UniformSpace.Completion (StrictSpinAlgebra d)))
    toStarRing := inferInstanceAs
      (StarRing (UniformSpace.Completion (StrictSpinAlgebra d)))
    toCompleteSpace := inferInstanceAs
      (CompleteSpace (UniformSpace.Completion (StrictSpinAlgebra d)))
    toCStarRing := cr
    toNormedAlgebra := na
    toStarModule := inferInstanceAs
      (StarModule ℂ (UniformSpace.Completion (StrictSpinAlgebra d))) }

noncomputable instance instPartialOrderQuasiLocalSiteAlgebra :
    PartialOrder (QuasiLocalSiteAlgebra d) :=
  CStarAlgebra.spectralOrder (QuasiLocalSiteAlgebra d)

noncomputable instance instStarOrderedRingQuasiLocalSiteAlgebra :
    StarOrderedRing (QuasiLocalSiteAlgebra d) :=
  CStarAlgebra.spectralOrderedRing (QuasiLocalSiteAlgebra d)

noncomputable instance instNormOneClassQuasiLocalSiteAlgebra :
    NormOneClass (QuasiLocalSiteAlgebra d) :=
  inferInstanceAs (NormOneClass (UniformSpace.Completion (StrictSpinAlgebra d)))

instance instNontrivialQuasiLocalSiteAlgebra : Nontrivial (QuasiLocalSiteAlgebra d) :=
  nontrivial_of_ne 1 0 fun h ↦ by
    have hnorm := congrArg norm h
    simp only [norm_one, norm_zero] at hnorm
    exact one_ne_zero hnorm

/-- Canonical isometric unital $*$-algebra embedding
`StrictSpinAlgebra d →⋆ₐ[ℂ] QuasiLocalSiteAlgebra d` with dense range. -/
noncomputable def strictEmbed : StrictSpinAlgebra d →⋆ₐ[ℂ] QuasiLocalSiteAlgebra d where
  toFun := (UniformSpace.Completion.coe' : StrictSpinAlgebra d → QuasiLocalSiteAlgebra d)
  map_one' := UniformSpace.Completion.coe_one _
  map_mul' := UniformSpace.Completion.coe_mul'
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' := UniformSpace.Completion.coe_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one (A := StrictSpinAlgebra d),
      UniformSpace.Completion.coe_smul, UniformSpace.Completion.coe_one,
      ← Algebra.algebraMap_eq_smul_one (A := UniformSpace.Completion (StrictSpinAlgebra d))]
    rfl
  map_star' := UniformSpace.Completion.coe_star

/-- Defining formula for `CStarAlgebra.strictEmbed`. -/
theorem strictEmbed_def :
    (strictEmbed d : StrictSpinAlgebra d → QuasiLocalSiteAlgebra d) =
      UniformSpace.Completion.coe' := (rfl)

/-- Evaluation of `CStarAlgebra.strictEmbed`. -/
theorem strictEmbed_apply (z : StrictSpinAlgebra d) :
    strictEmbed d z = (z : UniformSpace.Completion (StrictSpinAlgebra d)) := (rfl)

/-- `CStarAlgebra.strictEmbed` preserves norms. -/
@[simp]
theorem norm_strictEmbed (z : StrictSpinAlgebra d) : ‖strictEmbed d z‖ = ‖z‖ :=
  UniformSpace.Completion.norm_coe z

/-- `CStarAlgebra.strictEmbed` is an isometry. -/
theorem strictEmbed_isometry : Isometry (strictEmbed d) :=
  AddMonoidHomClass.isometry_of_norm (strictEmbed d) (norm_strictEmbed d)

/-- `CStarAlgebra.strictEmbed` is injective. -/
theorem strictEmbed_injective : Function.Injective (strictEmbed d) :=
  (strictEmbed_isometry d).injective

/-- `CStarAlgebra.strictEmbed` has dense range in `QuasiLocalSiteAlgebra d`. -/
theorem denseRange_strictEmbed : DenseRange (strictEmbed d) :=
  UniformSpace.Completion.denseRange_coe

/-- Topological induction principle on `QuasiLocalSiteAlgebra d` for closed predicates. -/
theorem quasiLocalSiteAlgebra_induction_on {C : QuasiLocalSiteAlgebra d → Prop}
    (x : QuasiLocalSiteAlgebra d) (hclosed : IsClosed {y | C y})
    (ih : ∀ z : StrictSpinAlgebra d, C (strictEmbed d z)) : C x :=
  UniformSpace.Completion.induction_on x hclosed ih

/-- Canonical unital $*$-algebra embedding of the finite-subset matrix algebra
`CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ` into `QuasiLocalSiteAlgebra d`. -/
noncomputable def finsetEmbed [DecidableEq Γ] (J : Finset Γ) :
    CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ →⋆ₐ[ℂ] QuasiLocalSiteAlgebra d :=
  (strictEmbed d).comp (strictOfFinset d J)

/-- Defining formula for `CStarAlgebra.finsetEmbed`. -/
theorem finsetEmbed_def [DecidableEq Γ] (J : Finset Γ) :
    (finsetEmbed d J : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ →
        QuasiLocalSiteAlgebra d) =
      fun M ↦ strictEmbed d (strictOfFinset d J M) := (rfl)

/-- Evaluation of `CStarAlgebra.finsetEmbed`. -/
theorem finsetEmbed_apply [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) :
    finsetEmbed d J M = strictEmbed d (strictOfFinset d J M) := (rfl)

/-- `CStarAlgebra.finsetEmbed` preserves norms. -/
@[simp]
theorem norm_finsetEmbed [DecidableEq Γ] (J : Finset Γ)
    (M : CStarMatrix (SpinConfig d J) (SpinConfig d J) ℂ) : ‖finsetEmbed d J M‖ = ‖M‖ := by
  rw [finsetEmbed_apply, norm_strictEmbed, norm_strictOfFinset]

/-- `CStarAlgebra.finsetEmbed` is an isometry. -/
theorem finsetEmbed_isometry [DecidableEq Γ] (J : Finset Γ) : Isometry (finsetEmbed d J) :=
  AddMonoidHomClass.isometry_of_norm (finsetEmbed d J) (norm_finsetEmbed d J)

/-- `CStarAlgebra.finsetEmbed` is injective. -/
theorem finsetEmbed_injective [DecidableEq Γ] (J : Finset Γ) :
    Function.Injective (finsetEmbed d J) := (finsetEmbed_isometry d J).injective

/-- `CStarAlgebra.finsetEmbed` intertwines `finsetMatrixTransition`. -/
@[simp]
theorem finsetEmbed_finsetMatrixTransition [DecidableEq Γ] {J₁ J₂ : Finset Γ} (h : J₁ ⊆ J₂)
    (M : CStarMatrix (SpinConfig d J₁) (SpinConfig d J₁) ℂ) :
    finsetEmbed d J₂ (finsetMatrixTransition d h M) = finsetEmbed d J₁ M := by
  rw [finsetEmbed_apply, strictOfFinset_finsetMatrixTransition, finsetEmbed_apply]

/-- Canonical unital $*$-algebra embedding of the on-site algebra `LocalSpinMat d i` into
`QuasiLocalSiteAlgebra d`. -/
noncomputable def siteEmbed (i : Γ) : LocalSpinMat d i →⋆ₐ[ℂ] QuasiLocalSiteAlgebra d :=
  (strictEmbed d).comp (strictSingle d i)

/-- Defining formula for `CStarAlgebra.siteEmbed`. -/
theorem siteEmbed_def (i : Γ) :
    (siteEmbed d i : LocalSpinMat d i → QuasiLocalSiteAlgebra d) =
      fun a ↦ strictEmbed d (strictSingle d i a) := (rfl)

/-- Evaluation of `CStarAlgebra.siteEmbed`. -/
theorem siteEmbed_apply (i : Γ) (a : LocalSpinMat d i) :
    siteEmbed d i a = strictEmbed d (strictSingle d i a) := (rfl)

/-- `CStarAlgebra.siteEmbed` preserves norms. -/
@[simp]
theorem norm_siteEmbed (i : Γ) (a : LocalSpinMat d i) : ‖siteEmbed d i a‖ = ‖a‖ := by
  rw [siteEmbed_apply, norm_strictEmbed, norm_strictSingle]

/-- `CStarAlgebra.siteEmbed` is an isometry. -/
theorem siteEmbed_isometry (i : Γ) : Isometry (siteEmbed d i) :=
  AddMonoidHomClass.isometry_of_norm (siteEmbed d i) (norm_siteEmbed d i)

/-- `CStarAlgebra.siteEmbed` is injective. -/
theorem siteEmbed_injective (i : Γ) : Function.Injective (siteEmbed d i) :=
  (siteEmbed_isometry d i).injective

/-- Operators at distinct sites commute in `QuasiLocalSiteAlgebra d`. -/
theorem commute_siteEmbed {i j : Γ} (hij : i ≠ j)
    (a : LocalSpinMat d i) (b : LocalSpinMat d j) :
    Commute (siteEmbed d i a) (siteEmbed d j b) := by
  simp only [siteEmbed_apply]
  exact (commute_strictSingle d hij a b).map (strictEmbed d)

/-- Every single-site operator at `i ∈ J` lies in the range of `finsetEmbed d J`. -/
theorem siteEmbed_mem_range_finsetEmbed [DecidableEq Γ] {i : Γ} {J : Finset Γ}
    (hi : i ∈ J) (a : LocalSpinMat d i) : siteEmbed d i a ∈ (finsetEmbed d J).range := by
  obtain ⟨M, hM⟩ := strictSingle_mem_range_strictOfFinset d hi a
  change strictOfFinset d J M = strictSingle d i a at hM
  refine ⟨M, ?_⟩
  change finsetEmbed d J M = siteEmbed d i a
  rw [finsetEmbed_apply, hM, siteEmbed_apply]

/-- The union of the ranges of `finsetEmbed d J` over all finite `J` is dense in
`QuasiLocalSiteAlgebra d`. -/
theorem dense_iUnion_range_finsetEmbed [DecidableEq Γ] :
    Dense (⋃ J : Finset Γ, ((finsetEmbed d J).range : Set (QuasiLocalSiteAlgebra d))) := by
  refine (denseRange_strictEmbed d).mono ?_
  rintro _ ⟨z, rfl⟩
  exact strictSpinAlgebra_induction_on d
    (C := fun y ↦ strictEmbed d y ∈ ⋃ J : Finset Γ, ((finsetEmbed d J).range : Set _)) z
    fun J M ↦ by
      refine Set.mem_iUnion.mpr ⟨J, ?_⟩
      exact ⟨M, (finsetEmbed_apply d J M).symm⟩

/-- Norm-closed local $*$-subalgebra generated by all sites in `X : Set Γ`. -/
noncomputable def localSubalgebra (d : Γ → ℕ+) (X : Set Γ) :
    StarSubalgebra ℂ (QuasiLocalSiteAlgebra d) :=
  (StarAlgebra.adjoin ℂ (⋃ i ∈ X, Set.range (siteEmbed d i))).topologicalClosure

/-- Defining formula for `CStarAlgebra.localSubalgebra`. -/
theorem localSubalgebra_def (X : Set Γ) :
    localSubalgebra d X =
      (StarAlgebra.adjoin ℂ (⋃ i ∈ X, Set.range (siteEmbed d i))).topologicalClosure := (rfl)

/-- Every `localSubalgebra d X` is norm-closed in `QuasiLocalSiteAlgebra d`. -/
theorem isClosed_localSubalgebra (X : Set Γ) :
    IsClosed (localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Every on-site operator at `i ∈ X` belongs to `localSubalgebra d X`. -/
theorem siteEmbed_mem_localSubalgebra {X : Set Γ} {i : Γ} (hi : i ∈ X) (a : LocalSpinMat d i) :
    siteEmbed d i a ∈ localSubalgebra d X :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_biUnion hi ⟨a, rfl⟩))

/-- `CStarAlgebra.localSubalgebra` is monotone with respect to subset inclusion. -/
theorem localSubalgebra_mono {X Y : Set Γ} (h : X ⊆ Y) :
    localSubalgebra d X ≤ localSubalgebra d Y :=
  StarSubalgebra.topologicalClosure_mono
    (StarAlgebra.adjoin_mono (Set.biUnion_subset_biUnion_left h))

/-- The local subalgebra of the empty site set is `⊥` (scalars). -/
@[simp]
theorem localSubalgebra_empty : localSubalgebra d ∅ = ⊥ := by
  refine le_antisymm ?_ bot_le
  have hsub : ((⊥ : StarSubalgebra ℂ (QuasiLocalSiteAlgebra d)) :
      Set (QuasiLocalSiteAlgebra d)) =
      (Submodule.span ℂ ({1} : Set (QuasiLocalSiteAlgebra d)) :
        Set (QuasiLocalSiteAlgebra d)) := by
    rw [← Submodule.one_eq_span, ← Algebra.toSubmodule_bot, ← StarSubalgebra.bot_toSubalgebra]
    rfl
  have hbot : IsClosed ((⊥ : StarSubalgebra ℂ (QuasiLocalSiteAlgebra d)) :
      Set (QuasiLocalSiteAlgebra d)) := by
    rw [hsub, ← Finset.coe_singleton (1 : QuasiLocalSiteAlgebra d)]
    exact (Submodule.span ℂ (({1} : Finset (QuasiLocalSiteAlgebra d)) :
      Set (QuasiLocalSiteAlgebra d))).isClosed_of_finiteDimensional
  exact StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (by simp)) hbot

/-- For any finite subset `J : Finset Γ`, `localSubalgebra d (J : Set Γ)` equals the range of
`finsetEmbed d J`. -/
theorem localSubalgebra_finset [DecidableEq Γ] (J : Finset Γ) :
    localSubalgebra d (J : Set Γ) = (finsetEmbed d J).range := by
  refine le_antisymm ?_ ?_
  · have hclosed : IsClosed (((finsetEmbed d J).range :
        StarSubalgebra ℂ (QuasiLocalSiteAlgebra d)) : Set (QuasiLocalSiteAlgebra d)) := by
      let f : Matrix (SpinConfig d J) (SpinConfig d J) ℂ →ₗ[ℂ] QuasiLocalSiteAlgebra d :=
        (finsetEmbed d J).toAlgHom.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap
      have hrange : (((finsetEmbed d J).range :
          StarSubalgebra ℂ (QuasiLocalSiteAlgebra d)) : Set (QuasiLocalSiteAlgebra d)) =
          (LinearMap.range f : Set (QuasiLocalSiteAlgebra d)) := by
        ext y
        constructor
        · rintro ⟨M, rfl⟩
          exact ⟨CStarMatrix.ofMatrixₗ.symm M,
            congrArg (finsetEmbed d J) (CStarMatrix.ofMatrixₗ.apply_symm_apply M)⟩
        · rintro ⟨M, rfl⟩
          exact ⟨CStarMatrix.ofMatrixₗ M, rfl⟩
      rw [hrange]
      exact (LinearMap.range f).isClosed_of_finiteDimensional
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hclosed
    rintro y hy
    simp only [Set.mem_iUnion, Set.mem_range, Finset.mem_coe] at hy
    obtain ⟨i, hi, a, rfl⟩ := hy
    exact siteEmbed_mem_range_finsetEmbed d hi a
  · rintro _ ⟨M, rfl⟩
    change finsetEmbed d J M ∈ localSubalgebra d (J : Set Γ)
    obtain ⟨x, rfl⟩ := (finsetMatrixEquiv d J).surjective M
    refine StarSubalgebra.le_topologicalClosure _ ?_
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c A =>
      rw [map_smul, map_smul]
      refine StarSubalgebra.smul_mem _ ?_ c
      have hsub : ∀ S : Finset J,
          finsetEmbed d J (finsetMatrixEquiv d J
            (PiTensorProduct.tprod ℂ fun i ↦ if i ∈ S then A i else 1)) ∈
              StarAlgebra.adjoin ℂ (⋃ i ∈ (J : Set Γ), Set.range (siteEmbed d i)) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          have h1 : (PiTensorProduct.tprod ℂ fun i : J ↦ (1 : LocalSpinMat d i.1)) = 1 :=
            (PiTensorProduct.one_def).symm
          simp only [Finset.notMem_empty, ↓reduceIte, h1, map_one]
          exact one_mem _
        | @insert i₀ S hi₀ ihS =>
          have hmul : (fun i : J ↦ if i ∈ insert i₀ S then A i else 1) =
              (MonoidHom.mulSingle (fun i : J ↦ LocalSpinMat d i) i₀ (A i₀)) *
                fun i : J ↦ if i ∈ S then A i else 1 := by
            ext1 i
            rw [Pi.mul_apply, MonoidHom.mulSingle_apply]
            by_cases hi : i = i₀ <;> [subst hi; skip] <;> simp [*]
          rw [hmul, ← PiTensorProduct.tprod_mul_tprod, ← PiTensorProduct.singleAlgHom_apply,
            map_mul, map_mul]
          refine mul_mem ?_ ihS
          have hsite : finsetEmbed d J
              (finsetMatrixEquiv d J (PiTensorProduct.singleAlgHom i₀ (A i₀))) =
              siteEmbed d i₀.1 (A i₀) := by
            rw [finsetEmbed_apply, strictOfFinset_finsetMatrixEquiv,
              PaperLib.InfiniteTensorAlgebra.ofFinset_singleAlgHom, ← strictSingle_apply,
              siteEmbed_apply]
          rw [hsite]
          exact StarAlgebra.subset_adjoin ℂ _ (Set.mem_biUnion i₀.2 ⟨A i₀, rfl⟩)
      simpa using hsub Finset.univ
    | add _ _ hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy

/-- The local subalgebra of `Set.univ` is the entire algebra `⊤`. -/
@[simp]
theorem localSubalgebra_univ : localSubalgebra d Set.univ = ⊤ := by
  classical
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hsub : (⋃ J : Finset Γ, ((finsetEmbed d J).range : Set (QuasiLocalSiteAlgebra d))) ⊆
      (localSubalgebra d Set.univ : Set (QuasiLocalSiteAlgebra d)) := by
    rintro y hy
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hy
    obtain ⟨J, hyJ⟩ := hy
    rw [← localSubalgebra_finset d J] at hyJ
    exact localSubalgebra_mono d (Set.subset_univ _) hyJ
  have huniv :
      closure (localSubalgebra d Set.univ : Set (QuasiLocalSiteAlgebra d)) = Set.univ :=
    Set.univ_subset_iff.mp ((dense_iUnion_range_finsetEmbed d).closure_eq ▸ closure_mono hsub)
  rw [(isClosed_localSubalgebra d Set.univ).closure_eq] at huniv
  change x ∈ (localSubalgebra d Set.univ : Set (QuasiLocalSiteAlgebra d))
  rw [huniv]
  trivial

/-- Elements of local subalgebras supported on disjoint subsets commute. -/
theorem commute_localSubalgebra_of_disjoint {X Y : Set Γ} (hXY : Disjoint X Y)
    {a b : QuasiLocalSiteAlgebra d}
    (ha : a ∈ localSubalgebra d X) (hb : b ∈ localSubalgebra d Y) : Commute a b := by
  let sY : Set (QuasiLocalSiteAlgebra d) := ⋃ j ∈ Y, Set.range (siteEmbed d j)
  have h1 : localSubalgebra d X ≤ StarSubalgebra.centralizer ℂ sY := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
      (by rw [StarSubalgebra.coe_centralizer]; exact Set.isClosed_centralizer _)
    rintro _ hx
    simp only [Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, hi, x, rfl⟩ := hx
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    rintro _ hy
    simp only [Set.mem_iUnion, Set.mem_range, sY] at hy
    obtain ⟨j, hj, y, rfl⟩ := hy
    have hij : j ≠ i := fun h ↦ Set.disjoint_left.mp hXY hi (h ▸ hj)
    exact ⟨(commute_siteEmbed d hij y x).eq,
      by rw [← map_star]; exact (commute_siteEmbed d hij (star y) x).eq⟩
  have h2 : localSubalgebra d Y ≤
      StarSubalgebra.centralizer ℂ (localSubalgebra d X : Set (QuasiLocalSiteAlgebra d)) := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
      (by rw [StarSubalgebra.coe_centralizer]; exact Set.isClosed_centralizer _)
    rintro _ hy
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨j, hj, y, rfl⟩ := hy
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]
    intro u hu
    have hmem := (StarSubalgebra.mem_centralizer_iff ℂ).mp (h1 hu) _
      (Set.mem_biUnion hj ⟨y, rfl⟩)
    have hmem' := (StarSubalgebra.mem_centralizer_iff ℂ).mp (h1 (star_mem hu)) _
      (Set.mem_biUnion hj ⟨y, rfl⟩)
    exact ⟨hmem.1.symm, hmem'.1.symm⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (h2 hb) a ha).1

end QuasiLocalSiteAlgebra

section NonVacuity

/-- Non-vacuity witness: two single-site operators at site `0` fail to commute. -/
theorem nonVacuity_site_noncomm :
    ∃ a b : LocalSpinMat (fun _ : ℕ ↦ (2 : ℕ+)) 0,
      ¬ Commute (siteEmbed (fun _ : ℕ ↦ (2 : ℕ+)) 0 a)
        (siteEmbed (fun _ : ℕ ↦ (2 : ℕ+)) 0 b) := by
  let d : ℕ → ℕ+ := fun _ ↦ (2 : ℕ+)
  let Xm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let Zm : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  let X : LocalSpinMat d 0 := CStarMatrix.ofMatrix Xm
  let Z : LocalSpinMat d 0 := CStarMatrix.ofMatrix Zm
  refine ⟨X, Z, fun hcomm ↦ ?_⟩
  have hXZ : X * Z = Z * X :=
    siteEmbed_injective d 0 (by rw [map_mul, map_mul]; exact hcomm.eq)
  have h01 := congrArg (fun M : LocalSpinMat d 0 ↦ M 0 1) hXZ
  have hsum (f : Fin (d 0) → ℂ) : (∑ j, f j) = f 0 + f 1 := Fin.sum_univ_two f
  have hL : (X * Z) 0 1 = (-1 : ℂ) := by
    rw [CStarMatrix.mul_apply, hsum]
    change Xm 0 0 * Zm 0 1 + Xm 0 1 * Zm 1 1 = -1
    simp [Xm, Zm]
  have hR : (Z * X) 0 1 = (1 : ℂ) := by
    rw [CStarMatrix.mul_apply, hsum]
    change Zm 0 0 * Xm 0 1 + Zm 0 1 * Xm 1 1 = 1
    simp [Xm, Zm]
  rw [hL, hR] at h01
  norm_num at h01

/-- Non-vacuity witness: operators at distinct lattice sites `0` and `1` commute. -/
theorem nonVacuity_distinct_sites_comm
    (a : LocalSpinMat (fun _ : ℕ ↦ (2 : ℕ+)) 0)
    (b : LocalSpinMat (fun _ : ℕ ↦ (2 : ℕ+)) 1) :
    Commute (siteEmbed (fun _ : ℕ ↦ (2 : ℕ+)) 0 a)
      (siteEmbed (fun _ : ℕ ↦ (2 : ℕ+)) 1 b) :=
  commute_siteEmbed (fun _ : ℕ ↦ (2 : ℕ+)) (by decide) a b

/-- Non-vacuity witness: the local subalgebra at site `{0}` is nontrivial and strictly larger
than scalars `⊥`. -/
theorem nonVacuity_localSubalgebra_nontrivial :
    Nontrivial (localSubalgebra (fun _ : ℕ ↦ (2 : ℕ+)) ({0} : Set ℕ)) ∧
      localSubalgebra (fun _ : ℕ ↦ (2 : ℕ+)) ({0} : Set ℕ) ≠ ⊥ := by
  refine ⟨inferInstance, fun hbot ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := nonVacuity_site_noncomm
  have ha : siteEmbed (fun _ : ℕ ↦ (2 : ℕ+)) 0 a ∈
      (⊥ : StarSubalgebra ℂ (QuasiLocalSiteAlgebra (fun _ : ℕ ↦ (2 : ℕ+)))) :=
    hbot ▸ siteEmbed_mem_localSubalgebra (fun _ : ℕ ↦ (2 : ℕ+)) (Set.mem_singleton 0) a
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp ha
  exact hab (by rw [← hc]; exact Algebra.commutes c _)

end NonVacuity

end CStarAlgebra
