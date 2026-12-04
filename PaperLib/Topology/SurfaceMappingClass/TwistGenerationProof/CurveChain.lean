module

public import PaperLib.Topology.SurfaceMappingClass.BaseCases
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.CurveOppSurgery

import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollarCrossing
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistRibbon

/-!
# Relative Curve-Chain Transitivity, Tuple Alignment, and Orientation Matching

Main curve-chain results on `TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

1. `TopologicalSpace.nonSepDehnTwistGeneratorSet`: the subset of `dehnTwistGeneratorSet`
   consisting of implanted Dehn twists along annular collars whose core circle represents a
   non-separating essential curve class, together with `nonSepDehnTwistGeneratorSet_def`,
   `mem_nonSepDehnTwistGeneratorSet_iff`, and
   `nonSepDehnTwistGeneratorSet_subset_dehnTwistGeneratorSet`.
2. `TopologicalSpace.exists_nonSepChain_rel`: any two curves `α, β` disjoint from a finite curve
   system `F` (with `Kᶜ`, `(A ∪ K)ᶜ`, `(B ∪ K)ᶜ` connected) are joined by a finite chain of curves
   disjoint from `F` in which consecutive geodesics intersect in exactly one point.
3. `TopologicalSpace.exists_dehnTwist_rel_transitivity_nonSep` and
   `TopologicalSpace.exists_dehnTwist_rel_transitivity`: any two such curves `α, β` are related by
   a product of implanted non-separating Dehn twists fixing `K = ⋃ E ∈ F, geodesicSet hg E`
   pointwise.
4. `TopologicalSpace.isConnected_compl_biUnion_subset`: connectedness of the complement of a finite
   geodesic union passes to subsets via nowhere-density (`dense_compl_biUnion_geodesicSet`).
5. `TopologicalSpace.exists_dual_inter_eq_one_rel`: every curve `α` non-separating relative to `F`
   admits a 1-crossing dual geodesic disjoint from `F`.
6. `TopologicalSpace.exists_dehnTwist_tuple_align_nonSep` and
   `TopologicalSpace.exists_dehnTwist_tuple_align`: any two `n`-tuples `α, β` of pairwise disjoint
   curves whose unions have connected complements are aligned by a product of implanted
   non-separating Dehn twists.
7. `TopologicalSpace.exists_dehnTwist_reverse_orientation_rel_nonSep` and
   `TopologicalSpace.exists_dehnTwist_reverse_orientation_rel`: any curve `α` non-separating
   relative to `F` admits a product of implanted non-separating Dehn twists fixing `K` pointwise
   and fixing `α` as a class while reversing the orientation of `geodesicSet hg α`
   (`circleOrientationHom = -1`).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Non-Separating Dehn Twist Generators and Relative Curve-Chain Transitivity -/

section CurveChainTransitivity

/-- The *non-separating Dehn twist generator set* of `HyperbolicSurface g hg` (`2 ≤ g`): all
extended mapping classes `[T_{ι, 1}] ∈ MappingClassGroup (HyperbolicSurface g hg)` obtained from
admissible annular collars `ι : C(CompactAnnulus, HyperbolicSurface g hg)` whose core circle is an
essential simple closed curve representing a non-separating curve class. -/
def nonSepDehnTwistGeneratorSet (g : ℕ) (hg : 2 ≤ g) :
    Set (Homeomorph.MappingClassGroup (HyperbolicSurface g hg)) :=
  {x | ∃ (γ : EssentialCurveClass (HyperbolicSurface g hg))
    (ι : C(CompactAnnulus, HyperbolicSurface g hg))
    (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι)
    (hcore : IsEssentialSimpleClosedCurve
      (ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}))),
    IsNonSeparatingCurve hg γ ∧
    EssentialCurveClass.mk _ hcore = γ ∧
    x = Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1)}

/-- Unfolding lemma for `nonSepDehnTwistGeneratorSet`. -/
theorem nonSepDehnTwistGeneratorSet_def (g : ℕ) (hg : 2 ≤ g) :
    nonSepDehnTwistGeneratorSet g hg =
      {x | ∃ (γ : EssentialCurveClass (HyperbolicSurface g hg))
        (ι : C(CompactAnnulus, HyperbolicSurface g hg))
        (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι)
        (hcore : IsEssentialSimpleClosedCurve
          (ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}))),
        IsNonSeparatingCurve hg γ ∧
        EssentialCurveClass.mk _ hcore = γ ∧
        x = Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1)} := rfl

/-- Membership characterization for `nonSepDehnTwistGeneratorSet`. -/
@[grind =]
theorem mem_nonSepDehnTwistGeneratorSet_iff {g : ℕ} {hg : 2 ≤ g}
    {x : Homeomorph.MappingClassGroup (HyperbolicSurface g hg)} :
    x ∈ nonSepDehnTwistGeneratorSet g hg ↔
      ∃ (γ : EssentialCurveClass (HyperbolicSurface g hg))
        (ι : C(CompactAnnulus, HyperbolicSurface g hg))
        (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι)
        (hcore : IsEssentialSimpleClosedCurve
          (ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}))),
        IsNonSeparatingCurve hg γ ∧
        EssentialCurveClass.mk _ hcore = γ ∧
        x = Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1) := Iff.rfl

/-- Every non-separating Dehn twist belongs to `dehnTwistGeneratorSet`. -/
theorem nonSepDehnTwistGeneratorSet_subset_dehnTwistGeneratorSet (g : ℕ) (hg : 2 ≤ g) :
    nonSepDehnTwistGeneratorSet g hg ⊆
      Homeomorph.MappingClassGroup.dehnTwistGeneratorSet (HyperbolicSurface g hg) := by
  rintro x hx
  obtain ⟨_, ι, hι, _, -, -, rfl⟩ := mem_nonSepDehnTwistGeneratorSet_iff.mp hx
  exact Homeomorph.MappingClassGroup.mem_dehnTwistGeneratorSet_iff.mpr ⟨ι, hι, rfl⟩

private lemma mk_twistHomeomorph_eq_zpow {g : ℕ} (hg : 2 ≤ g)
    {ι : C(CompactAnnulus, HyperbolicSurface g hg)}
    (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι) (k : ℤ) :
    Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph k) =
      (Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1)) ^ k := by
  have h := hι.mappingClassDehnTwistHom.map_zpow (Multiplicative.ofAdd 1) k
  rw [IsAnnularCollar.mappingClassDehnTwistHom_ofAdd,
    IsAnnularCollar.mappingClassDehnTwistHom_apply, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
    mul_one] at h
  exact h

private lemma mk_twistHomeomorph_mem_nonSepDehnTwistGeneratorSet {g : ℕ} (hg : 2 ≤ g)
    {γ : EssentialCurveClass (HyperbolicSurface g hg)}
    (hγ : IsNonSeparatingCurve hg γ)
    {ι : C(CompactAnnulus, HyperbolicSurface g hg)}
    (hι : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι)
    (hcore : ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg γ) :
    Homeomorph.MappingClassGroup.mk (hι.twistHomeomorph 1) ∈
      nonSepDehnTwistGeneratorSet g hg := by
  have hcore_ess : IsEssentialSimpleClosedCurve
      (ι '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩})) :=
    hcore ▸ geodesicSet_isEssential hg γ
  refine mem_nonSepDehnTwistGeneratorSet_iff.mpr ⟨γ, ι, hι, hcore_ess, hγ, ?_, rfl⟩
  rw [← mk_geodesicSet hg γ, EssentialCurveClass.mk_eq_mk_iff, hcore]
  exact IsAmbientlyIsotopicSet.refl _

private lemma mk_swap_mem_nonSep_closure {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1)
    {ι_α ι_β : C(CompactAnnulus, HyperbolicSurface g hg)}
    (hι_α : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι_α)
    (hι_β : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι_β)
    (hα_core : ι_α '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg α)
    (hβ_core : ι_β '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg β)
    (ε₁ ε₂ : ℤ) :
    Homeomorph.MappingClassGroup.mk
        (hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂) ∈
      Subgroup.closure (nonSepDehnTwistGeneratorSet g hg) := by
  have h1 : Homeomorph.MappingClassGroup.mk (hι_α.twistHomeomorph 1) ∈
      nonSepDehnTwistGeneratorSet g hg :=
    mk_twistHomeomorph_mem_nonSepDehnTwistGeneratorSet hg
      (isNonSeparatingCurve_of_inter_eq_one hg hcard) hι_α hα_core
  have h2 : Homeomorph.MappingClassGroup.mk (hι_β.twistHomeomorph 1) ∈
      nonSepDehnTwistGeneratorSet g hg :=
    mk_twistHomeomorph_mem_nonSepDehnTwistGeneratorSet hg
      (isNonSeparatingCurve_of_inter_eq_one hg (Set.inter_comm _ _ ▸ hcard)) hι_β hβ_core
  rw [map_mul, mk_twistHomeomorph_eq_zpow hg hι_α ε₁, mk_twistHomeomorph_eq_zpow hg hι_β ε₂]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure h1) ε₁)
    (Subgroup.zpow_mem _ (Subgroup.subset_closure h2) ε₂)

private lemma exists_dehnTwist_swap_of_inter_eq_one_rel_nonSep {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hβF : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E))
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1) :
    ∃ d : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg,
      Homeomorph.MappingClassGroup.mk d ∈
        Subgroup.closure (nonSepDehnTwistGeneratorSet g hg) ∧
      Homeomorph.MappingClassGroup.mk d • α = β ∧
      ∀ x ∈ ⋃ E ∈ F, geodesicSet hg E, d x = x := by
  set K : Set (HyperbolicSurface g hg) := ⋃ E ∈ F, geodesicSet hg E
  have hK_closed : IsClosed K := F.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet hg E
  have hdisj : Disjoint (geodesicSet hg α ∪ geodesicSet hg β) K :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_iUnion₂_right.mpr hαF, Set.disjoint_iUnion₂_right.mpr hβF⟩
  obtain ⟨ι_α, ι_β, hι_α, hι_β, ε₁, ε₂, -, -, hα_core, hβ_core, -, -, hsmul, hfix⟩ :=
    exists_dehnTwist_swap_of_inter_eq_one hg hcard hK_closed hdisj
  have hpow : Homeomorph.MappingClassGroup.mk
        (hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂) =
      (Homeomorph.MappingClassGroup.mk (hι_α.twistHomeomorph 1)) ^ ε₁ *
        (Homeomorph.MappingClassGroup.mk (hι_β.twistHomeomorph 1)) ^ ε₂ := by
    rw [map_mul, mk_twistHomeomorph_eq_zpow hg hι_α ε₁, mk_twistHomeomorph_eq_zpow hg hι_β ε₂]
  exact ⟨hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂,
    mk_swap_mem_nonSep_closure hg hcard hι_α hι_β hα_core hβ_core ε₁ ε₂, hpow ▸ hsmul, hfix⟩

/-- **Relative 1-crossing curve-chain connectivity**: given a finite curve system `F` with
connected complement `Kᶜ` (`K = ⋃ E ∈ F, geodesicSet hg E`) and two essential curve classes `α, β`
both disjoint from `F` with `(geodesicSet hg α ∪ K)ᶜ` and `(geodesicSet hg β ∪ K)ᶜ` connected,
`α` and `β` are joined by a finite sequence of 1-crossing steps `(u, v)` among curves disjoint from
`F`. -/
theorem exists_nonSepChain_rel {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (hK_conn : IsConnected ((⋃ E ∈ F, geodesicSet hg E)ᶜ))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hβF : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E))
    (hconn_α : IsConnected ((geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ))
    (hconn_β : IsConnected ((geodesicSet hg β ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)) :
    Relation.ReflTransGen (fun u v : EssentialCurveClass (HyperbolicSurface g hg) ↦
      (∀ E ∈ F, Disjoint (geodesicSet hg u) (geodesicSet hg E)) ∧
      (∀ E ∈ F, Disjoint (geodesicSet hg v) (geodesicSet hg E)) ∧
      (geodesicSet hg u ∩ geodesicSet hg v).ncard = 1) α β := by
  let R : EssentialCurveClass (HyperbolicSurface g hg) →
      EssentialCurveClass (HyperbolicSurface g hg) → Prop := fun u v ↦
    (∀ E ∈ F, Disjoint (geodesicSet hg u) (geodesicSet hg E)) ∧
    (∀ E ∈ F, Disjoint (geodesicSet hg v) (geodesicSet hg E)) ∧
    (geodesicSet hg u ∩ geodesicSet hg v).ncard = 1
  have hstep_le1 : ∀ {u v : EssentialCurveClass (HyperbolicSurface g hg)},
      (∀ E ∈ F, Disjoint (geodesicSet hg u) (geodesicSet hg E)) →
      (∀ E ∈ F, Disjoint (geodesicSet hg v) (geodesicSet hg E)) →
      IsConnected ((geodesicSet hg u ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ) →
      IsConnected ((geodesicSet hg v ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ) →
      (geodesicSet hg u ∩ geodesicSet hg v).ncard ≤ 1 →
      Relation.ReflTransGen R u v := by
    intro u v huF hvF hcu hcv hle1
    by_cases huv : u = v
    · subst huv; exact Relation.ReflTransGen.refl
    · by_cases h0 : (geodesicSet hg u ∩ geodesicSet hg v).ncard = 0
      · have hdisj : Disjoint (geodesicSet hg u) (geodesicSet hg v) :=
          Set.disjoint_iff_inter_eq_empty.mpr
            ((Set.ncard_eq_zero (finite_inter_geodesicSet hg huv)).mp h0)
        obtain ⟨ζ, -, hζF, hζu, hζv⟩ :=
          exists_common_dual_of_disjoint_of_connected hg F hdisj huF hvF hcu hcv
        exact (Relation.ReflTransGen.single ⟨huF, hζF, Set.inter_comm _ _ ▸ hζu⟩).trans
          (Relation.ReflTransGen.single ⟨hζF, hvF, hζv⟩)
      · exact Relation.ReflTransGen.single ⟨huF, hvF, by omega⟩
  have hmain : ∀ n : ℕ, ∀ u v : EssentialCurveClass (HyperbolicSurface g hg),
      (∀ E ∈ F, Disjoint (geodesicSet hg u) (geodesicSet hg E)) →
      (∀ E ∈ F, Disjoint (geodesicSet hg v) (geodesicSet hg E)) →
      IsConnected ((geodesicSet hg u ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ) →
      IsConnected ((geodesicSet hg v ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ) →
      (geodesicSet hg u ∩ geodesicSet hg v).ncard ≤ n →
      Relation.ReflTransGen R u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v huF hvF hcu hcv hle
      by_cases huv : u = v
      · subst huv; exact Relation.ReflTransGen.refl
      · by_cases hle1 : (geodesicSet hg u ∩ geodesicSet hg v).ncard ≤ 1
        · exact hstep_le1 huF hvF hcu hcv hle1
        · have hge2 : 2 ≤ (geodesicSet hg u ∩ geodesicSet hg v).ncard := by omega
          obtain ⟨γ, hγF, hconn_γ, hγu_le, hγv_lt⟩ :=
            exists_nonSeparatingRel_inter_lt hg F hK_conn huF hvF hcu huv hge2
          have h1 : Relation.ReflTransGen R u γ :=
            hstep_le1 huF hγF hcu hconn_γ (Set.inter_comm _ _ ▸ hγu_le)
          have h2 : Relation.ReflTransGen R γ v :=
            ih (geodesicSet hg γ ∩ geodesicSet hg v).ncard (lt_of_lt_of_le hγv_lt hle)
              γ v hγF hvF hconn_γ hcv le_rfl
          exact h1.trans h2
  exact hmain (geodesicSet hg α ∩ geodesicSet hg β).ncard α β hαF hβF hconn_α hconn_β le_rfl

/-- **Relative curve-chain transitivity by non-separating Dehn twists**: given a finite curve
system `F` with connected complement `Kᶜ` (`K = ⋃ E ∈ F, geodesicSet hg E`) and two essential
curve classes `α, β` both disjoint from `F` with `(geodesicSet hg α ∪ K)ᶜ` and
`(geodesicSet hg β ∪ K)ᶜ` connected, there exists a product `d` of implanted non-separating Dehn
twists fixing `K` pointwise and sending `α` to `β`. -/
theorem exists_dehnTwist_rel_transitivity_nonSep {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (hK_conn : IsConnected ((⋃ E ∈ F, geodesicSet hg E)ᶜ))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hβF : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E))
    (hconn_α : IsConnected ((geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ))
    (hconn_β : IsConnected ((geodesicSet hg β ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)) :
    ∃ d : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg,
      Homeomorph.MappingClassGroup.mk d ∈
        Subgroup.closure (nonSepDehnTwistGeneratorSet g hg) ∧
      Homeomorph.MappingClassGroup.mk d • α = β ∧
      ∀ x ∈ ⋃ E ∈ F, geodesicSet hg E, d x = x := by
  have hchain := exists_nonSepChain_rel hg F hK_conn hαF hβF hconn_α hconn_β
  clear hαF hconn_α
  induction hchain using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨1, by rw [map_one]; exact Subgroup.one_mem _, by rw [map_one, one_smul], fun _ _ ↦ rfl⟩
  | head hstep _ ih =>
    obtain ⟨d₁, hd₁_mem, hd₁_smul, hd₁_fix⟩ :=
      exists_dehnTwist_swap_of_inter_eq_one_rel_nonSep hg F hstep.1 hstep.2.1 hstep.2.2
    obtain ⟨d₂, hd₂_mem, hd₂_smul, hd₂_fix⟩ := ih
    refine ⟨d₂ * d₁, ?_, ?_, ?_⟩
    · rw [map_mul]; exact Subgroup.mul_mem _ hd₂_mem hd₁_mem
    · rw [map_mul, mul_smul, hd₁_smul, hd₂_smul]
    · intro x hx
      change d₂ (d₁ x) = x
      rw [hd₁_fix x hx, hd₂_fix x hx]

/-- **Relative curve-chain transitivity**: given a finite curve system `F` with connected
complement `Kᶜ` (`K = ⋃ E ∈ F, geodesicSet hg E`) and two essential curve classes `α, β` both
disjoint from `F` with `(geodesicSet hg α ∪ K)ᶜ` and `(geodesicSet hg β ∪ K)ᶜ` connected, there
exists a product `d` of implanted Dehn twists fixing `K` pointwise and sending `α` to `β`. -/
theorem exists_dehnTwist_rel_transitivity {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    (hK_conn : IsConnected ((⋃ E ∈ F, geodesicSet hg E)ᶜ))
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hβF : ∀ E ∈ F, Disjoint (geodesicSet hg β) (geodesicSet hg E))
    (hconn_α : IsConnected ((geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ))
    (hconn_β : IsConnected ((geodesicSet hg β ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)) :
    ∃ d : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg,
      Homeomorph.MappingClassGroup.mk d ∈
        Subgroup.closure (Homeomorph.MappingClassGroup.dehnTwistGeneratorSet
          (HyperbolicSurface g hg)) ∧
      Homeomorph.MappingClassGroup.mk d • α = β ∧
      ∀ x ∈ ⋃ E ∈ F, geodesicSet hg E, d x = x := by
  obtain ⟨d, hd_mem, hd_smul, hd_fix⟩ :=
    exists_dehnTwist_rel_transitivity_nonSep hg F hK_conn hαF hβF hconn_α hconn_β
  exact ⟨d, Subgroup.closure_mono
    (nonSepDehnTwistGeneratorSet_subset_dehnTwistGeneratorSet g hg) hd_mem, hd_smul, hd_fix⟩

end CurveChainTransitivity

/-! ### Section 2: Tuple Alignment and Orientation Matching -/

section TupleAndOrientation

/-- Passing to a sub-finset preserves connectedness of the complement of a finite geodesic union. -/
theorem isConnected_compl_biUnion_subset {g : ℕ} (hg : 2 ≤ g)
    {S F : Finset (EssentialCurveClass (HyperbolicSurface g hg))} (hSF : S ⊆ F)
    (hF : IsConnected ((⋃ E ∈ F, geodesicSet hg E)ᶜ)) :
    IsConnected ((⋃ E ∈ S, geodesicSet hg E)ᶜ) := by
  have hsub : (⋃ E ∈ F, geodesicSet hg E)ᶜ ⊆ (⋃ E ∈ S, geodesicSet hg E)ᶜ :=
    Set.compl_subset_compl.mpr (Set.biUnion_subset_biUnion_left hSF)
  have hcl : (⋃ E ∈ S, geodesicSet hg E)ᶜ ⊆ closure ((⋃ E ∈ F, geodesicSet hg E)ᶜ) := by
    rw [(dense_compl_biUnion_geodesicSet hg F).closure_eq]
    exact Set.subset_univ _
  exact ⟨hF.nonempty.mono hsub, hF.isPreconnected.subset_closure hsub hcl⟩

/-- Given `α` disjoint from `K = ⋃ E ∈ F, geodesicSet hg E` with `(geodesicSet hg α ∪ K)ᶜ`
connected, there exists an essential curve class `δ` disjoint from every `E ∈ F` with
`(geodesicSet hg α ∩ geodesicSet hg δ).ncard = 1`. -/
theorem exists_dual_inter_eq_one_rel {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hconn_α : IsConnected ((geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)) :
    ∃ δ : EssentialCurveClass (HyperbolicSurface g hg),
      (∀ E ∈ F, Disjoint (geodesicSet hg δ) (geodesicSet hg E)) ∧
      (geodesicSet hg α ∩ geodesicSet hg δ).ncard = 1 := by
  set K : Set (HyperbolicSurface g hg) := ⋃ E ∈ F, geodesicSet hg E
  have hK_closed : IsClosed K := F.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet hg E
  have hαK_disj : Disjoint (geodesicSet hg α) K := Set.disjoint_iUnion₂_right.mpr hαF
  obtain ⟨d, hd, hφ_oe, hφ_disj, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg α hK_closed hαK_disj
  set rA := geodesicRep hg α
  set eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set pA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  let φ : Circle × Set.Ioo (-d) d → HyperbolicSurface g hg :=
    fun q ↦ pA (eA.symm (q.1, q.2.1))
  change Topology.IsOpenEmbedding φ at hφ_oe
  change Disjoint (Set.range φ) K at hφ_disj
  change φ '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hd, hd⟩}) = geodesicSet hg α at hφ_core
  have hC_conn : IsConnected
      ((φ '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hd, hd⟩}) ∪ K)ᶜ) := by
    rw [hφ_core]; exact hconn_α
  obtain ⟨f, η, hη_pos, hη_lt, hf_inj, hf_disjK, hf_inter, hf_pos, hf_neg⟩ :=
    exists_crossing_loop_of_openCollar_connected hg hK_closed hd hφ_oe hφ_disj hC_conn
  rw [hφ_core] at hf_inter
  obtain ⟨hf_ess, _, hcard⟩ :=
    exists_essential_and_inter_eq_one_of_collar_crossing hg α hd hη_pos hη_lt hφ_oe hf_inj
      (posSide := true) hf_inter
      (fun t ht ↦ by simp only [one_mul, ↓reduceIte]; exact hf_pos t ht)
      (fun t ht ↦ by simp only [one_mul, ↓reduceIte]; exact hf_neg t ht)
  set δ := EssentialCurveClass.mk (Set.range f) hf_ess
  refine ⟨δ, fun E hEF ↦ ?_, Set.inter_comm _ _ ▸ hcard⟩
  have hδ_ne_E : δ ≠ E := by
    rintro rfl
    have h0 : (geodesicSet hg α ∩ geodesicSet hg δ).ncard = 0 := by
      rw [Set.disjoint_iff_inter_eq_empty.mp (hαF δ hEF), Set.ncard_empty]
    rw [Set.inter_comm] at h0; omega
  have hgi0 : geomIntersectionNum δ E = 0 := by
    apply le_antisymm _ zero_le
    have hdisj_fE : Disjoint (Set.range f) (geodesicSet hg E) :=
      hf_disjK.mono_right (Set.subset_biUnion_of_mem hEF)
    calc geomIntersectionNum δ E
        ≤ (Set.range f ∩ geodesicSet hg E).encard :=
          geomIntersectionNum_le_encard rfl (mk_geodesicSet hg E)
      _ = 0 := by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj_fE, Set.encard_empty]
  rw [geomIntersectionNum_eq_encard_geodesicSet hg hδ_ne_E] at hgi0
  exact Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp hgi0)

/-- **Tuple alignment by non-separating Dehn twists**: for any `n : ℕ`, given two `n`-tuples
`α, β` of pairwise disjoint essential curves on `HyperbolicSurface g hg` (`2 ≤ g`) whose unions
have connected complements, there exists a product `d` of implanted non-separating Dehn twists
sending `α i` to `β i` for every `i : Fin n`. -/
theorem exists_dehnTwist_tuple_align_nonSep {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    ∀ α β : Fin n → EssentialCurveClass (HyperbolicSurface g hg),
      (Pairwise fun i j ↦ Disjoint (geodesicSet hg (α i)) (geodesicSet hg (α j))) →
      (Pairwise fun i j ↦ Disjoint (geodesicSet hg (β i)) (geodesicSet hg (β j))) →
      IsConnected ((⋃ i : Fin n, geodesicSet hg (α i))ᶜ) →
      IsConnected ((⋃ i : Fin n, geodesicSet hg (β i))ᶜ) →
      ∃ d : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg,
        Homeomorph.MappingClassGroup.mk d ∈
          Subgroup.closure (nonSepDehnTwistGeneratorSet g hg) ∧
        ∀ i : Fin n, Homeomorph.MappingClassGroup.mk d • α i = β i := by
  classical
  induction n with
  | zero =>
    intro α β _ _ _ _
    exact ⟨1, by rw [map_one]; exact Subgroup.one_mem _, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro α β hα_disj hβ_disj hα_conn hβ_conn
    let α' : Fin n → EssentialCurveClass (HyperbolicSurface g hg) := α ∘ Fin.succ
    let β' : Fin n → EssentialCurveClass (HyperbolicSurface g hg) := β ∘ Fin.succ
    let F_α : Finset (EssentialCurveClass (HyperbolicSurface g hg)) := Finset.univ.image α'
    let F_β : Finset (EssentialCurveClass (HyperbolicSurface g hg)) := Finset.univ.image β'
    have hKα_eq : (⋃ E ∈ F_α, geodesicSet hg E) = ⋃ i : Fin n, geodesicSet hg (α' i) := by
      ext x; simp [F_α]
    have hKβ_eq : (⋃ E ∈ F_β, geodesicSet hg E) = ⋃ i : Fin n, geodesicSet hg (β' i) := by
      ext x; simp [F_β]
    have hKα_all : (⋃ i : Fin (n + 1), geodesicSet hg (α i)) =
        geodesicSet hg (α 0) ∪ ⋃ E ∈ F_α, geodesicSet hg E := by
      rw [hKα_eq]; ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]; rfl
    have hKβ_all : (⋃ i : Fin (n + 1), geodesicSet hg (β i)) =
        geodesicSet hg (β 0) ∪ ⋃ E ∈ F_β, geodesicSet hg E := by
      rw [hKβ_eq]; ext x; simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]; rfl
    have hα'_conn : IsConnected ((⋃ i : Fin n, geodesicSet hg (α' i))ᶜ) := by
      have hsub : Finset.univ.image α' ⊆ Finset.univ.image α :=
        Finset.image_subset_iff.mpr fun i _ ↦ Finset.mem_image_of_mem α (Finset.mem_univ _)
      have hF : IsConnected ((⋃ E ∈ Finset.univ.image α, geodesicSet hg E)ᶜ) := by
        simpa [Finset.mem_image] using hα_conn
      simpa [Finset.mem_image] using isConnected_compl_biUnion_subset hg hsub hF
    have hβ'_conn : IsConnected ((⋃ i : Fin n, geodesicSet hg (β' i))ᶜ) := by
      have hsub : Finset.univ.image β' ⊆ Finset.univ.image β :=
        Finset.image_subset_iff.mpr fun i _ ↦ Finset.mem_image_of_mem β (Finset.mem_univ _)
      have hF : IsConnected ((⋃ E ∈ Finset.univ.image β, geodesicSet hg E)ᶜ) := by
        simpa [Finset.mem_image] using hβ_conn
      simpa [Finset.mem_image] using isConnected_compl_biUnion_subset hg hsub hF
    obtain ⟨d₁, hd₁_mem, hd₁_align⟩ := ih α' β'
      (fun i j hij ↦ hα_disj (Fin.succ_injective _ |>.ne hij))
      (fun i j hij ↦ hβ_disj (Fin.succ_injective _ |>.ne hij))
      hα'_conn hβ'_conn
    have hα0F : ∀ E ∈ F_α, Disjoint (geodesicSet hg (α 0)) (geodesicSet hg E) := by
      rintro E hEF
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hEF
      exact hα_disj (Fin.succ_ne_zero i).symm
    have hconn_α0 : IsConnected ((geodesicSet hg (α 0) ∪ ⋃ E ∈ F_α, geodesicSet hg E)ᶜ) := by
      rwa [← hKα_all]
    obtain ⟨δ₀, hδ₀F, hδ₀_inter⟩ := exists_dual_inter_eq_one_rel hg F_α hα0F hconn_α0
    set α₀' := Homeomorph.MappingClassGroup.mk d₁ • α 0
    set δ₀' := Homeomorph.MappingClassGroup.mk d₁ • δ₀
    have hdisj_gi : ∀ {u v : EssentialCurveClass (HyperbolicSurface g hg)},
        u ≠ v → geomIntersectionNum u v = 0 →
        Disjoint (geodesicSet hg u) (geodesicSet hg v) := by
      intro u v huv hgi
      rw [geomIntersectionNum_eq_encard_geodesicSet hg huv] at hgi
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp hgi)
    have hα₀'F : ∀ E ∈ F_β, Disjoint (geodesicSet hg α₀') (geodesicSet hg E) := by
      rintro E hEF
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hEF
      have hdisj0i : Disjoint (geodesicSet hg (α 0)) (geodesicSet hg (α' i)) :=
        hα_disj (Fin.succ_ne_zero i).symm
      have hne0i : α₀' ≠ β' i := by
        intro h
        have h' : Homeomorph.MappingClassGroup.mk d₁ • α 0 =
            Homeomorph.MappingClassGroup.mk d₁ • α' i := by
          rw [← hd₁_align i] at h; exact h
        have heq0i : α 0 = α' i := MulAction.injective (Homeomorph.MappingClassGroup.mk d₁) h'
        obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg (α 0)).1.nonempty
        exact Set.disjoint_left.mp hdisj0i hx (heq0i ▸ hx)
      have hgi : geomIntersectionNum α₀' (β' i) = 0 := by
        rw [← hd₁_align i, geomIntersectionNum_smul]
        rw [geomIntersectionNum_eq_encard_geodesicSet hg (fun h ↦ by
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg (α 0)).1.nonempty
          exact Set.disjoint_left.mp hdisj0i hx (h ▸ hx))]
        rw [Set.disjoint_iff_inter_eq_empty.mp hdisj0i, Set.encard_empty]
      exact hdisj_gi hne0i hgi
    have hδ₀'F : ∀ E ∈ F_β, Disjoint (geodesicSet hg δ₀') (geodesicSet hg E) := by
      rintro E hEF
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hEF
      have hne_di : δ₀' ≠ β' i := by
        intro h
        have h' : Homeomorph.MappingClassGroup.mk d₁ • δ₀ =
            Homeomorph.MappingClassGroup.mk d₁ • α' i := by
          rw [← hd₁_align i] at h; exact h
        have heq_di : δ₀ = α' i := MulAction.injective (Homeomorph.MappingClassGroup.mk d₁) h'
        obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg δ₀).1.nonempty
        exact Set.disjoint_left.mp (hδ₀F (α' i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
          hx (heq_di ▸ hx)
      have hgi : geomIntersectionNum δ₀' (β' i) = 0 := by
        rw [← hd₁_align i, geomIntersectionNum_smul]
        have hmem_i : α' i ∈ F_α := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hne_ori : δ₀ ≠ α' i := by
          intro h
          obtain ⟨x, hx⟩ := (geodesicSet_isEssential hg δ₀).1.nonempty
          exact Set.disjoint_left.mp (hδ₀F (α' i) hmem_i) hx (h ▸ hx)
        rw [geomIntersectionNum_eq_encard_geodesicSet hg hne_ori,
          Set.disjoint_iff_inter_eq_empty.mp (hδ₀F (α' i) hmem_i), Set.encard_empty]
      exact hdisj_gi hne_di hgi
    have hα₀'_δ₀' : (geodesicSet hg α₀' ∩ geodesicSet hg δ₀').ncard = 1 := by
      have hne0d : α 0 ≠ δ₀ := by
        intro h
        rw [h, Set.inter_self] at hδ₀_inter
        obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hδ₀_inter
        exact not_isEssentialSimpleClosedCurve_singleton p (hp ▸ geodesicSet_isEssential hg δ₀)
      have hne0d' : α₀' ≠ δ₀' := fun h ↦ hne0d (MulAction.injective _ h)
      have hgi1 : geomIntersectionNum α₀' δ₀' = 1 := by
        rw [geomIntersectionNum_smul, geomIntersectionNum_eq_encard_geodesicSet hg hne0d]
        rw [← (finite_inter_geodesicSet hg hne0d).cast_ncard_eq, hδ₀_inter]
        simp
      rw [geomIntersectionNum_eq_encard_geodesicSet hg hne0d'] at hgi1
      have hfin := finite_inter_geodesicSet hg hne0d'
      have hcast : ((geodesicSet hg α₀' ∩ geodesicSet hg δ₀').ncard : ℕ∞) = 1 := by
        rwa [hfin.cast_ncard_eq]
      exact Nat.cast_injective hcast
    have hKβ_conn' : IsConnected ((⋃ E ∈ F_β, geodesicSet hg E)ᶜ) := by
      rwa [hKβ_eq]
    have hconn_α₀' : IsConnected ((geodesicSet hg α₀' ∪ ⋃ E ∈ F_β, geodesicSet hg E)ᶜ) :=
      isNonSeparatingRel_of_inter_eq_one hg F_β hKβ_conn' hα₀'F hδ₀'F hα₀'_δ₀'
    have hβ0F : ∀ E ∈ F_β, Disjoint (geodesicSet hg (β 0)) (geodesicSet hg E) := by
      rintro E hEF
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hEF
      exact hβ_disj (Fin.succ_ne_zero i).symm
    have hconn_β0 : IsConnected ((geodesicSet hg (β 0) ∪ ⋃ E ∈ F_β, geodesicSet hg E)ᶜ) := by
      rwa [← hKβ_all]
    obtain ⟨d₂, hd₂_mem, hd₂_smul, hd₂_fix⟩ :=
      exists_dehnTwist_rel_transitivity_nonSep hg F_β hKβ_conn' hα₀'F hβ0F hconn_α₀' hconn_β0
    refine ⟨d₂ * d₁, ?_, ?_⟩
    · rw [map_mul]; exact Subgroup.mul_mem _ hd₂_mem hd₁_mem
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [map_mul, mul_smul]; exact hd₂_smul
      · intro j
        rw [map_mul, mul_smul]
        change Homeomorph.MappingClassGroup.mk d₂ • (Homeomorph.MappingClassGroup.mk d₁ • α' j) =
          β' j
        rw [hd₁_align j]
        have hfix_j : d₂ '' geodesicSet hg (β' j) = geodesicSet hg (β' j) := by
          ext x
          have hsub : geodesicSet hg (β' j) ⊆ ⋃ E ∈ F_β, geodesicSet hg E :=
            Set.subset_biUnion_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hd₂_fix y (hsub hy)).symm ▸ hy,
            fun hx ↦ ⟨x, hx, hd₂_fix x (hsub hx)⟩⟩
        rw [← mk_geodesicSet hg (β' j), EssentialCurveClass.smul_mk,
          EssentialCurveClass.mk_eq_mk_iff, hfix_j]
        exact IsAmbientlyIsotopicSet.refl _

/-- **Tuple alignment by Dehn twists**: for any `n : ℕ`, given two `n`-tuples `α, β` of
pairwise disjoint essential curves on `HyperbolicSurface g hg` (`2 ≤ g`) whose unions have
connected complements, there exists a product `d` of implanted Dehn twists sending `α i` to `β i`
for every `i : Fin n`. -/
theorem exists_dehnTwist_tuple_align {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    ∀ α β : Fin n → EssentialCurveClass (HyperbolicSurface g hg),
      (Pairwise fun i j ↦ Disjoint (geodesicSet hg (α i)) (geodesicSet hg (α j))) →
      (Pairwise fun i j ↦ Disjoint (geodesicSet hg (β i)) (geodesicSet hg (β j))) →
      IsConnected ((⋃ i : Fin n, geodesicSet hg (α i))ᶜ) →
      IsConnected ((⋃ i : Fin n, geodesicSet hg (β i))ᶜ) →
      ∃ d : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg,
        Homeomorph.MappingClassGroup.mk d ∈
          Subgroup.closure (Homeomorph.MappingClassGroup.dehnTwistGeneratorSet
            (HyperbolicSurface g hg)) ∧
        ∀ i : Fin n, Homeomorph.MappingClassGroup.mk d • α i = β i := by
  intro α β hα_disj hβ_disj hα_conn hβ_conn
  obtain ⟨d, hd_mem, hd_align⟩ :=
    exists_dehnTwist_tuple_align_nonSep hg n α β hα_disj hβ_disj hα_conn hβ_conn
  exact ⟨d, Subgroup.closure_mono
    (nonSepDehnTwistGeneratorSet_subset_dehnTwistGeneratorSet g hg) hd_mem, hd_align⟩

/-- **Relative orientation matching by non-separating Dehn twists**: given `α` disjoint from `F`
with `(geodesicSet hg α ∪ K)ᶜ` connected (`K = ⋃ E ∈ F, geodesicSet hg E`), there exists a product
`h` of implanted non-separating Dehn twists fixing `K` pointwise and fixing `α` as a curve class
while reversing the orientation of `geodesicSet hg α` (`circleOrientationHom = -1`). -/
theorem exists_dehnTwist_reverse_orientation_rel_nonSep {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hconn_α : IsConnected ((geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)) :
    ∃ h : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg,
      Homeomorph.MappingClassGroup.mk h ∈
        Subgroup.closure (nonSepDehnTwistGeneratorSet g hg) ∧
      (∀ x ∈ ⋃ E ∈ F, geodesicSet hg E, h x = x) ∧
      Homeomorph.MappingClassGroup.mk h • α = α ∧
      (∀ (Φ : AmbientIsotopy (HyperbolicSurface g hg))
        (himg : (h.trans Φ.finalHomeomorph) '' geodesicSet hg α = geodesicSet hg α)
        (e : Circle ≃ₜ geodesicSet hg α),
        Homeomorph.circleOrientationHom
          ((e.trans (((h.trans Φ.finalHomeomorph).image (geodesicSet hg α)).trans
            (Homeomorph.setCongr himg))).trans e.symm) = -1) := by
  obtain ⟨β, hβF, hcard⟩ := exists_dual_inter_eq_one_rel hg F hαF hconn_α
  set K : Set (HyperbolicSurface g hg) := ⋃ E ∈ F, geodesicSet hg E
  have hK_closed : IsClosed K := F.finite_toSet.isClosed_biUnion fun E _ ↦ isClosed_geodesicSet hg E
  have hdisj : Disjoint (geodesicSet hg α ∪ geodesicSet hg β) K :=
    Set.disjoint_union_left.mpr
      ⟨Set.disjoint_iUnion₂_right.mpr hαF, Set.disjoint_iUnion₂_right.mpr hβF⟩
  obtain ⟨ι_α, ι_β, hι_α, hι_β, ε₁, ε₂, -, -, hα_core, hβ_core, -, -, hfix, hα_smul, horient⟩ :=
    exists_dehnTwist_reverse_orientation_of_inter_eq_one hg hcard hK_closed hdisj
  refine ⟨(hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂) ^ 3, ?_, hfix, hα_smul, horient⟩
  rw [map_pow]
  exact Subgroup.pow_mem _ (mk_swap_mem_nonSep_closure hg hcard hι_α hι_β hα_core hβ_core ε₁ ε₂) 3

/-- **Relative orientation matching**: given `α` disjoint from `F` with `(geodesicSet hg α ∪ K)ᶜ`
connected (`K = ⋃ E ∈ F, geodesicSet hg E`), there exists a product `h` of implanted Dehn twists
fixing `K` pointwise and fixing `α` as a curve class while reversing the orientation of
`geodesicSet hg α` (`circleOrientationHom = -1`). -/
theorem exists_dehnTwist_reverse_orientation_rel {g : ℕ} (hg : 2 ≤ g)
    (F : Finset (EssentialCurveClass (HyperbolicSurface g hg)))
    {α : EssentialCurveClass (HyperbolicSurface g hg)}
    (hαF : ∀ E ∈ F, Disjoint (geodesicSet hg α) (geodesicSet hg E))
    (hconn_α : IsConnected ((geodesicSet hg α ∪ ⋃ E ∈ F, geodesicSet hg E)ᶜ)) :
    ∃ h : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg,
      Homeomorph.MappingClassGroup.mk h ∈
        Subgroup.closure (Homeomorph.MappingClassGroup.dehnTwistGeneratorSet
          (HyperbolicSurface g hg)) ∧
      (∀ x ∈ ⋃ E ∈ F, geodesicSet hg E, h x = x) ∧
      Homeomorph.MappingClassGroup.mk h • α = α ∧
      (∀ (Φ : AmbientIsotopy (HyperbolicSurface g hg))
        (himg : (h.trans Φ.finalHomeomorph) '' geodesicSet hg α = geodesicSet hg α)
        (e : Circle ≃ₜ geodesicSet hg α),
        Homeomorph.circleOrientationHom
          ((e.trans (((h.trans Φ.finalHomeomorph).image (geodesicSet hg α)).trans
            (Homeomorph.setCongr himg))).trans e.symm) = -1) := by
  obtain ⟨h, hh_mem, hfix, hα_smul, horient⟩ :=
    exists_dehnTwist_reverse_orientation_rel_nonSep hg F hαF hconn_α
  exact ⟨h, Subgroup.closure_mono
    (nonSepDehnTwistGeneratorSet_subset_dehnTwistGeneratorSet g hg) hh_mem, hfix, hα_smul, horient⟩

end TupleAndOrientation

end TopologicalSpace
