module

public import PaperLib.Topology.Compactness.KappaCorson.Defs

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.UrysohnsLemma

/-!
# Continuous Images, Small-Weight Embeddings, and Quotient Heredity for $\kappa$-Corson Compacta

This module develops unconditional continuous-image, closed-embedding, small-weight, and
Boolean-algebra quotient results for $\kappa$-Corson compact spaces and $\kappa$-Corson Boolean
algebras under standard Lean axioms:

1. **Closed embeddings and continuous injections**: `TopologicalSpace.IsKappaCorsonCompact` is
   preserved under closed embeddings and under continuous injections from compact spaces.
2. **Degenerate and finite continuous-image stability**: at cardinal thresholds $\kappa < 2$, every
   surjective image of a $\kappa$-Corson compact space is $\kappa$-Corson compact; whenever
   $\aleph_0 \le \kappa$, every Hausdorff surjective image of a finite space is $\kappa$-Corson
   compact.
3. **Small-weight and second-countable continuous images ($\aleph_0 < \kappa$)**: every compact
   Hausdorff space admitting a topological basis of cardinality strictly below $\kappa$ is
   $\kappa$-Corson compact; consequently, every Hausdorff continuous surjective image of a compact
   space with basis cardinality below $\kappa$ (in particular, any second-countable compact space)
   is $\kappa$-Corson compact whenever $\aleph_0 < \kappa$.
4. **Boolean-algebra quotient and small-cardinality heredity**: surjective bounded lattice
   homomorphisms preserve `BooleanAlgebra.IsKappaCorson` at every cardinal $\kappa$, and every
   Boolean algebra of cardinality strictly below $\kappa$ (in particular, every countable Boolean
   algebra and its Boolean subalgebras) is $\kappa$-Corson whenever $\aleph_0 < \kappa$.
5. **Hausdorff sharpness**: no non-Hausdorff space (in particular, no nontrivial indiscrete space)
   is $\kappa$-Corson compact for any cardinal $\kappa$.

## Main declarations

- `PaperLib.isKappaCorsonCompact_of_isClosedEmbedding`,
  `PaperLib.isKappaCorsonCompact_of_continuous_injective`: closed-embedding and compact
  continuous-injection permanence.
- `PaperLib.isKappaCorsonCompact_of_continuous_surjective_of_card_lt_two`,
  `PaperLib.isKappaCorsonCompact_range_of_card_lt_two`,
  `PaperLib.isKappaCorsonCompact_image_of_isClosed_of_card_lt_two`,
  `PaperLib.isKappaCorsonCompact_of_surjective_of_finite`: degenerate and finite surjective-image
  stability.
- `PaperLib.isKappaCorsonCompact_of_isTopologicalBasis_card_lt`,
  `PaperLib.isKappaCorsonCompact_of_secondCountableTopology`,
  `PaperLib.isKappaCorsonCompact_of_continuous_surjective_of_isTopologicalBasis_card_lt`,
  `PaperLib.isKappaCorsonCompact_of_continuous_surjective_of_secondCountableTopology`,
  `PaperLib.isKappaCorsonCompact_range_of_continuous_of_secondCountableTopology`,
  `PaperLib.isKappaCorsonCompact_image_of_isClosed_of_secondCountableTopology`: small-weight and
  second-countable Hausdorff image stability for $\aleph_0 < \kappa$.
- `PaperLib.isKappaCorson_of_surjective_boundedLatticeHom`,
  `PaperLib.isKappaCorson_of_card_lt`,
  `PaperLib.isKappaCorson_booleanSubalgebra_of_card_lt`,
  `PaperLib.isKappaCorson_of_countable`,
  `PaperLib.isKappaCorson_booleanSubalgebra_of_countable`: Stone-duality quotient and
  small-cardinality results for Boolean algebras.
- `PaperLib.not_isKappaCorsonCompact_of_not_t2Space`,
  `PaperLib.not_isKappaCorsonCompact_top_of_nontrivial`: non-Hausdorff obstructions.
-/

public section

open Cardinal Function Set Topology

namespace PaperLib

universe u

/-! ### 1. Closed embeddings, continuous injections, and degenerate images -/

section EmbeddingsAndDegenerate

/-- Every topological space admitting a closed embedding into a $\kappa$-Corson compact space is
$\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_of_isClosedEmbedding
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (hK : TopologicalSpace.IsKappaCorsonCompact κ K) {e : L → K}
    (he : Topology.IsClosedEmbedding e) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  have hrange : TopologicalSpace.IsKappaCorsonCompact κ (Set.range e) :=
    hK.of_isClosed he.isClosed_range
  exact (Homeomorph.isKappaCorsonCompact_iff he.toHomeomorph).mpr hrange

/-- Every compact space admitting a continuous injection into a $\kappa$-Corson compact space is
$\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_of_continuous_injective
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace L] (hK : TopologicalSpace.IsKappaCorsonCompact κ K) {f : L → K}
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  have : T2Space K := hK.t2Space
  exact isKappaCorsonCompact_of_isClosedEmbedding hK (hf_cont.isClosedEmbedding hf_inj)

/-- Unconditional surjective-image stability at degenerate cardinals `κ < 2`. -/
theorem isKappaCorsonCompact_of_continuous_surjective_of_card_lt_two
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (hκ : κ < 2) (hK : TopologicalSpace.IsKappaCorsonCompact κ K) {f : K → L}
    (hf_surj : Function.Surjective f) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (hκ.trans Cardinal.ofNat_lt_aleph0)
  have hn : n < 2 := by exact_mod_cast hκ
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, TopologicalSpace.isKappaCorsonCompact_zero_iff] at hK ⊢
    exact ⟨fun y ↦ by obtain ⟨x, _⟩ := hf_surj y; exact isEmptyElim x⟩
  · rw [Nat.cast_one, TopologicalSpace.isKappaCorsonCompact_one_iff] at hK ⊢
    exact hf_surj.subsingleton
  · omega

/-- At degenerate cardinals `κ < 2`, the range `Set.range f` of any map from a $\kappa$-Corson
compact space is $\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_range_of_card_lt_two
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (hκ : κ < 2) (hK : TopologicalSpace.IsKappaCorsonCompact κ K) (f : K → L) :
    TopologicalSpace.IsKappaCorsonCompact κ (Set.range f) :=
  isKappaCorsonCompact_of_continuous_surjective_of_card_lt_two hκ hK
    Set.rangeFactorization_surjective

/-- At degenerate cardinals `κ < 2`, the image `f '' s` of any closed subset `s ⊆ K` of a
$\kappa$-Corson compact space is $\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_image_of_isClosed_of_card_lt_two
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (hκ : κ < 2) (hK : TopologicalSpace.IsKappaCorsonCompact κ K) {s : Set K}
    (hs : IsClosed s) (f : K → L) :
    TopologicalSpace.IsKappaCorsonCompact κ (f '' s) :=
  isKappaCorsonCompact_of_continuous_surjective_of_card_lt_two hκ (hK.of_isClosed hs)
    (Set.surjective_mapsTo_image_restrict f s)

/-- Whenever `ℵ₀ ≤ κ`, every Hausdorff surjective image of a finite space is $\kappa$-Corson
compact. -/
theorem isKappaCorsonCompact_of_surjective_of_finite
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace L]
    [Finite K] [T2Space L] (hκ : ℵ₀ ≤ κ) {f : K → L} (hf_surj : Function.Surjective f) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  have : Finite L := Finite.of_surjective f hf_surj
  exact TopologicalSpace.isKappaCorsonCompact_of_finite L hκ

end EmbeddingsAndDegenerate

/-! ### 2. Small-weight and second-countable Hausdorff continuous images ($\aleph_0 < \kappa$) -/

section SmallWeightImages

private lemma cardinal_mk_finset_lt {α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : #α < κ) : #(Finset α) < κ := by
  have hinj :
      Function.Injective (fun F : Finset α ↦ Quotient.out (F.1 : Quotient (List.isSetoid α))) := by
    intro F G hFG
    apply Finset.val_inj.mp
    have h1 : (⟦Quotient.out (F.1 : Quotient (List.isSetoid α))⟧ : Multiset α) = F.1 :=
      Quotient.out_eq (F.1 : Quotient (List.isSetoid α))
    have h2 : (⟦Quotient.out (G.1 : Quotient (List.isSetoid α))⟧ : Multiset α) = G.1 :=
      Quotient.out_eq (G.1 : Quotient (List.isSetoid α))
    rw [← h1, ← h2]
    exact congrArg (Quotient.mk (List.isSetoid α)) hFG
  have hle : #(Finset α) ≤ max ℵ₀ #α :=
    (Cardinal.mk_le_of_injective hinj).trans (Cardinal.mk_list_le_max α)
  exact hle.trans_lt (max_lt hκ hα)

private lemma isTopologicalBasis_image_complement_finset
    {K L : Type*} [TopologicalSpace K] [TopologicalSpace L] [CompactSpace K] [T2Space L]
    {B : Set (Set K)} (hB : TopologicalSpace.IsTopologicalBasis B)
    {f : K → L} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    TopologicalSpace.IsTopologicalBasis
      {U : Set L | ∃ F : Finset B, U = (f '' (⋃ b ∈ F, (b : Set K))ᶜ)ᶜ} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨F, rfl⟩
    have hclosed : IsClosed (⋃ b ∈ F, (b : Set K))ᶜ :=
      isClosed_compl_iff.mpr (isOpen_biUnion fun b _ ↦ hB.isOpen b.2)
    have hcomp : IsCompact (f '' (⋃ b ∈ F, (b : Set K))ᶜ) :=
      hclosed.isCompact.image hf_cont
    exact hcomp.isClosed.isOpen_compl
  · intro y V hyV hVo
    have hopen_pre : IsOpen (f ⁻¹' V) := hVo.preimage hf_cont
    have hcomp_fib : IsCompact (f ⁻¹' {y}) :=
      (isClosed_singleton.preimage hf_cont).isCompact
    let ι := {b : B // (b : Set K) ⊆ f ⁻¹' V}
    have hcov : f ⁻¹' {y} ⊆ ⋃ i : ι, (i.1 : Set K) := by
      intro x hx
      have hx_pre : x ∈ f ⁻¹' V := by
        simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hx] using hyV
      obtain ⟨b, hbB, hxb, hbV⟩ := hB.mem_nhds_iff.mp (hopen_pre.mem_nhds hx_pre)
      exact Set.mem_iUnion.mpr ⟨⟨⟨b, hbB⟩, hbV⟩, hxb⟩
    obtain ⟨t, ht_cov⟩ := hcomp_fib.elim_finite_subcover (fun i : ι ↦ (i.1 : Set K))
      (fun i ↦ hB.isOpen i.1.2) hcov
    let F : Finset B := t.image Subtype.val
    refine ⟨(f '' (⋃ b ∈ F, (b : Set K))ᶜ)ᶜ, ⟨F, rfl⟩, ?_, ?_⟩
    · intro hy_im
      obtain ⟨x, hx_not, hfx⟩ := hy_im
      have hx_cov := ht_cov (show x ∈ f ⁻¹' {y} from hfx)
      rw [Set.mem_iUnion₂] at hx_cov
      obtain ⟨i, hi_t, hxi⟩ := hx_cov
      apply hx_not
      exact Set.mem_iUnion₂.mpr ⟨i.1, Finset.mem_image_of_mem _ hi_t, hxi⟩
    · intro z hz
      obtain ⟨x, rfl⟩ := hf_surj z
      by_contra hzV
      apply hz
      refine ⟨x, fun hx_union ↦ ?_, rfl⟩
      rw [Set.mem_iUnion₂] at hx_union
      obtain ⟨b, hbF, hxb⟩ := hx_union
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hbF
      exact hzV (i.2 hxb)

/-- Every compact Hausdorff space `L` admitting a topological basis `B` of cardinality `#B < κ` is
$\kappa$-Corson compact whenever `ℵ₀ < κ`. -/
theorem isKappaCorsonCompact_of_isTopologicalBasis_card_lt
    {κ : Cardinal.{u}} {L : Type u} [TopologicalSpace L] [CompactSpace L] [T2Space L]
    (hκ : ℵ₀ < κ) {B : Set (Set L)} (hB : TopologicalSpace.IsTopologicalBasis B)
    (hB_card : #B < κ) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  let Γ' : Type u := {p : B × B // closure (p.1 : Set L) ⊆ (p.2 : Set L)}
  have hex : ∀ p : Γ', ∃ g : C(L, unitInterval),
      (∀ x ∈ closure (p.1.1 : Set L), g x = 0) ∧
      (∀ x ∈ (p.1.2 : Set L)ᶜ, g x = 1) := by
    intro p
    have hdisj : Disjoint (closure (p.1.1 : Set L)) (p.1.2 : Set L)ᶜ :=
      Set.disjoint_compl_right_iff_subset.mpr p.2
    obtain ⟨g, hg0, hg1, hg_range⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_closure (isClosed_compl_iff.mpr (hB.isOpen p.1.2.2)) hdisj
    refine ⟨⟨fun x ↦ ⟨g x, hg_range x⟩, g.continuous.subtype_mk _⟩, ?_, ?_⟩
    · intro x hx
      exact Subtype.ext (hg0 hx)
    · intro x hx
      exact Subtype.ext (hg1 hx)
  choose sel hsel0 hsel1 using hex
  let φ : L → Γ' → unitInterval := fun x p ↦ sel p x
  have hφ_cont : Continuous φ := continuous_pi fun p ↦ (sel p).continuous
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨V, hVB, hxV, hyV⟩ := hB.mem_nhds_iff.mp (isOpen_compl_singleton.mem_nhds hne)
    obtain ⟨U, hU_nhds, hU_cl, hUV⟩ :=
      exists_mem_nhds_isClosed_subset ((hB.isOpen hVB).mem_nhds hxV)
    obtain ⟨W, hWB, hxW, hWU⟩ := hB.mem_nhds_iff.mp hU_nhds
    have hclW : closure W ⊆ V := (closure_minimal hWU hU_cl).trans hUV
    let p : Γ' := ⟨(⟨W, hWB⟩, ⟨V, hVB⟩), hclW⟩
    have hval := congrFun hxy p
    have hx0 : φ x p = 0 := hsel0 p x (subset_closure hxW)
    have hy1 : φ y p = 1 := hsel1 p y fun hy ↦ hyV hy rfl
    rw [hx0, hy1] at hval
    exact zero_ne_one hval
  have hΓ_card : #Γ' < κ := by
    have hle : #Γ' ≤ #(B × B) := Cardinal.mk_subtype_le _
    have hprod : #(B × B) < κ := by
      rw [Cardinal.mk_prod, Cardinal.lift_id]
      rcases finite_or_infinite B with hfin | hinf
      · have := hfin
        exact (Cardinal.mul_lt_aleph0 (Cardinal.lt_aleph0_of_finite B)
          (Cardinal.lt_aleph0_of_finite B)).trans hκ
      · have := hinf
        rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk B)]
        exact hB_card
    exact hle.trans_lt hprod
  have hsupp : ∀ x : L,
      Cardinal.lift.{u, u} #{p : Γ' | φ x p ≠ 0} < Cardinal.lift.{u, u} κ := by
    intro x
    rw [Cardinal.lift_id, Cardinal.lift_id]
    exact (Cardinal.mk_subtype_le _).trans_lt hΓ_card
  exact TopologicalSpace.isKappaCorsonCompact_of_isEmbedding
    (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding hsupp

/-- Every compact Hausdorff second-countable space is $\kappa$-Corson compact whenever
`ℵ₀ < κ`. -/
theorem isKappaCorsonCompact_of_secondCountableTopology
    {κ : Cardinal.{u}} {L : Type u} [TopologicalSpace L]
    [CompactSpace L] [T2Space L] [SecondCountableTopology L] (hκ : ℵ₀ < κ) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  obtain ⟨B, hB_cnt, _, hB⟩ := TopologicalSpace.exists_countable_basis L
  exact isKappaCorsonCompact_of_isTopologicalBasis_card_lt hκ hB
    ((Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt).trans_lt hκ)

/-- Whenever `ℵ₀ < κ`, every Hausdorff continuous surjective image of a compact space admitting a
topological basis of cardinality below `κ` is $\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_of_continuous_surjective_of_isTopologicalBasis_card_lt
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [T2Space L] (hκ : ℵ₀ < κ)
    {B : Set (Set K)} (hB : TopologicalSpace.IsTopologicalBasis B) (hB_card : #B < κ)
    {f : K → L} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  let B' : Set (Set L) := {U : Set L | ∃ F : Finset B, U = (f '' (⋃ b ∈ F, (b : Set K))ᶜ)ᶜ}
  have hB' : TopologicalSpace.IsTopologicalBasis B' :=
    isTopologicalBasis_image_complement_finset hB hf_cont hf_surj
  have hcompL : CompactSpace L := hf_surj.compactSpace hf_cont
  have hB'_card : #B' < κ := by
    have hsurj : Function.Surjective
        (fun F : Finset B ↦
          (⟨(f '' (⋃ b ∈ F, (b : Set K))ᶜ)ᶜ, ⟨F, rfl⟩⟩ : B')) := by
      rintro ⟨U, F, rfl⟩
      exact ⟨F, rfl⟩
    have hle : #B' ≤ #(Finset B) := Cardinal.mk_le_of_surjective hsurj
    exact hle.trans_lt (cardinal_mk_finset_lt hκ hB_card)
  exact isKappaCorsonCompact_of_isTopologicalBasis_card_lt hκ hB' hB'_card

/-- Whenever `ℵ₀ < κ`, every Hausdorff continuous surjective image of a compact second-countable
space is $\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_of_continuous_surjective_of_secondCountableTopology
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [SecondCountableTopology K] [T2Space L] (hκ : ℵ₀ < κ)
    {f : K → L} (hf_cont : Continuous f) (hf_surj : Function.Surjective f) :
    TopologicalSpace.IsKappaCorsonCompact κ L := by
  obtain ⟨B, hB_cnt, _, hB⟩ := TopologicalSpace.exists_countable_basis K
  exact isKappaCorsonCompact_of_continuous_surjective_of_isTopologicalBasis_card_lt hκ hB
    ((Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt).trans_lt hκ) hf_cont hf_surj

/-- Whenever `ℵ₀ < κ`, the range `Set.range f` of any continuous map from a compact
second-countable space into a Hausdorff space is $\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_range_of_continuous_of_secondCountableTopology
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [SecondCountableTopology K] [T2Space L] (hκ : ℵ₀ < κ)
    {f : K → L} (hf_cont : Continuous f) :
    TopologicalSpace.IsKappaCorsonCompact κ (Set.range f) :=
  isKappaCorsonCompact_of_continuous_surjective_of_secondCountableTopology hκ
    hf_cont.rangeFactorization Set.rangeFactorization_surjective

/-- Whenever `ℵ₀ < κ`, the continuous image `f '' s` of any closed subset `s ⊆ K` of a compact
second-countable space into a Hausdorff space is $\kappa$-Corson compact. -/
theorem isKappaCorsonCompact_image_of_isClosed_of_secondCountableTopology
    {κ : Cardinal.{u}} {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    [CompactSpace K] [SecondCountableTopology K] [T2Space L] (hκ : ℵ₀ < κ)
    {s : Set K} (hs : IsClosed s) {f : K → L} (hf_cont : Continuous f) :
    TopologicalSpace.IsKappaCorsonCompact κ (f '' s) := by
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  exact isKappaCorsonCompact_of_continuous_surjective_of_secondCountableTopology hκ
    (hf_cont.continuousOn.mapsToRestrict (s.mapsTo_image f))
    (Set.surjective_mapsTo_image_restrict f s)

end SmallWeightImages

/-! ### 3. Boolean-algebra quotient and small-cardinality heredity -/

section BooleanAlgebras

/-- If `A` is a $\kappa$-Corson Boolean algebra and `g : BoundedLatticeHom A B` is surjective,
then `B` is $\kappa$-Corson. -/
theorem isKappaCorson_of_surjective_boundedLatticeHom
    {κ : Cardinal.{u}} {A B : Type u} [BooleanAlgebra A] [BooleanAlgebra B]
    (hA : BooleanAlgebra.IsKappaCorson κ A) {g : BoundedLatticeHom A B}
    (hg : Function.Surjective g) :
    BooleanAlgebra.IsKappaCorson κ B := by
  rw [BooleanAlgebra.isKappaCorson_iff] at hA ⊢
  exact isKappaCorsonCompact_of_continuous_injective hA
    (StoneSpectrum.comap g).continuous
    ((StoneSpectrum.injective_comap_iff_surjective g).mpr hg)

/-- Every Boolean algebra `B` of cardinality strictly below `κ` is $\kappa$-Corson whenever
`ℵ₀ < κ`. -/
theorem isKappaCorson_of_card_lt
    {κ : Cardinal.{u}} {B : Type u} [BooleanAlgebra B]
    (hκ : ℵ₀ < κ) (hB : #B < κ) :
    BooleanAlgebra.IsKappaCorson κ B := by
  rw [BooleanAlgebra.isKappaCorson_iff]
  have hbasis_card : #(Set.range (StoneSpectrum.basicSet (B := B))) < κ :=
    (Cardinal.mk_range_le).trans_lt hB
  exact isKappaCorsonCompact_of_isTopologicalBasis_card_lt hκ
    StoneSpectrum.isTopologicalBasis_range_basicSet hbasis_card

/-- Every Boolean subalgebra `S` of a Boolean algebra `B` of cardinality strictly below `κ` is
$\kappa$-Corson whenever `ℵ₀ < κ`. -/
theorem isKappaCorson_booleanSubalgebra_of_card_lt
    {κ : Cardinal.{u}} {B : Type u} [BooleanAlgebra B]
    (hκ : ℵ₀ < κ) (hB : #B < κ) (S : BooleanSubalgebra B) :
    BooleanAlgebra.IsKappaCorson κ S :=
  isKappaCorson_of_card_lt hκ ((Cardinal.mk_subtype_le _).trans_lt hB)

/-- Every countable Boolean algebra is $\kappa$-Corson whenever `ℵ₀ < κ`. -/
theorem isKappaCorson_of_countable
    {κ : Cardinal.{u}} {B : Type u} [BooleanAlgebra B] [Countable B] (hκ : ℵ₀ < κ) :
    BooleanAlgebra.IsKappaCorson κ B :=
  isKappaCorson_of_card_lt hκ ((Cardinal.mk_le_aleph0).trans_lt hκ)

/-- Every Boolean subalgebra of a countable Boolean algebra is $\kappa$-Corson whenever
`ℵ₀ < κ`. -/
theorem isKappaCorson_booleanSubalgebra_of_countable
    {κ : Cardinal.{u}} {B : Type u} [BooleanAlgebra B] [Countable B]
    (hκ : ℵ₀ < κ) (S : BooleanSubalgebra B) :
    BooleanAlgebra.IsKappaCorson κ S :=
  isKappaCorson_of_countable hκ

end BooleanAlgebras

/-! ### 4. Hausdorff sharpness -/

section NonHausdorffObstructions

/-- No non-Hausdorff topological space is $\kappa$-Corson compact for any cardinal `κ`. -/
theorem not_isKappaCorsonCompact_of_not_t2Space
    (κ : Cardinal.{u}) (L : Type u) [TopologicalSpace L] (hL : ¬ T2Space L) :
    ¬ TopologicalSpace.IsKappaCorsonCompact κ L :=
  fun h ↦ hL h.t2Space

/-- For any nontrivial type `L` equipped with the indiscrete topology `⊤`, `L` is not
$\kappa$-Corson compact for any cardinal `κ`. -/
theorem not_isKappaCorsonCompact_top_of_nontrivial
    (κ : Cardinal.{u}) (L : Type u) [Nontrivial L] :
    ¬ @TopologicalSpace.IsKappaCorsonCompact κ L ⊤ := by
  intro h
  have ht2 : @T2Space L ⊤ := @TopologicalSpace.IsKappaCorsonCompact.t2Space κ L ⊤ h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne L
  obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := @t2_separation L ⊤ ht2 x y hxy
  rw [@TopologicalSpace.isOpen_top_iff L] at hUo hVo
  rcases hUo with rfl | rfl
  · exact hxU
  · rcases hVo with rfl | rfl
    · exact hyV
    · exact hdisj.notMem_of_mem_left hxU (Set.mem_univ x)

end NonHausdorffObstructions

end PaperLib
