module

public import PaperLib.Topology.Algebra.RoelckeUniformity
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous

/-!
# Central Groups, Compact Overgroups of Abelian Groups, and Moore Groups

Building on `TopologicalGroup.IsSINGroup` from `PaperLib.Topology.Algebra.RoelckeUniformity`,
this module develops three classes of topological groups central to noncommutative harmonic analysis
and duality theory:

1. **Central groups** (`TopologicalGroup.IsCentralGroup G`, `[Z]`-groups): topological groups whose
   quotient `G ⧸ Subgroup.center G` by the center is compact.
2. **Compact overgroups of abelian groups** (`TopologicalGroup.IsCompactOvergroupOfAbelian G`):
   topological groups admitting closed subgroups `Z` (abelian) and `K` (compact) that commute
   elementwise and satisfy `G = Z · K`.
3. **Moore groups** (`TopologicalGroup.IsMooreGroup G`): topological groups for which every strongly
   continuous unitary topologically irreducible Hilbert-space representation is finite-dimensional.

We prove the structural implications
`IsCompactOvergroupOfAbelian G → IsCentralGroup G → IsSINGroup G`
(using a quotient-descent tube-lemma argument on `(G ⧸ Z(G)) × G`), product closure of
`IsCompactOvergroupOfAbelian` for `Z × K`, and that all finite topological groups are Moore groups
and quotients / continuous surjective images of Moore groups are Moore groups.

## Main declarations

* `TopologicalGroup.IsCentralGroup`, `TopologicalGroup.IsCentralGroup.of_commGroup`,
  `TopologicalGroup.IsCentralGroup.of_compactSpace`, `TopologicalGroup.IsCentralGroup.isSINGroup`:
  central topological groups (`CompactSpace (G ⧸ Subgroup.center G)`) and the theorem that every
  central topological group is a SIN group (`TopologicalGroup.IsSINGroup`).
* `TopologicalGroup.IsCompactOvergroupOfAbelian`,
  `TopologicalGroup.IsCompactOvergroupOfAbelian.isCentralGroup`,
  `TopologicalGroup.IsCompactOvergroupOfAbelian.isSINGroup`,
  `TopologicalGroup.instIsCompactOvergroupOfAbelianProd`: compact overgroups of abelian groups,
  their inclusion in central and SIN groups, and the product model `Z × K`.
* `TopologicalGroup.IsTopologicallyIrreducible`, `TopologicalGroup.IsMooreGroup`,
  `TopologicalGroup.IsMooreGroup.of_finite`, `TopologicalGroup.IsMooreGroup.of_surjective`,
  `TopologicalGroup.IsMooreGroup.quotient`: topologically irreducible continuous representations,
  Moore groups, finite-group theorem, and quotient permanence.
-/

public section

open Filter Function Set Topology

universe u v

namespace TopologicalGroup

section CentralAndCompactOvergroups

/-- A topological group `G` is a **central group** (`[Z]`-group) if its quotient
`G ⧸ Subgroup.center G` by its center is compact. -/
class IsCentralGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop where
  /-- Compactness of `G ⧸ Subgroup.center G`. -/
  compactSpace_quotient_center : CompactSpace (G ⧸ Subgroup.center G)

/-- Every commutative topological group is a central group. -/
theorem IsCentralGroup.of_commGroup (G : Type u) [CommGroup G] [TopologicalSpace G] :
    IsCentralGroup G where
  compactSpace_quotient_center := by
    have _ : Subsingleton (G ⧸ Subgroup.center G) :=
      ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        exact QuotientGroup.eq.mpr (Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _)⟩
    exact Finite.compactSpace

/-- Every compact topological group is a central group. -/
theorem IsCentralGroup.of_compactSpace (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] : IsCentralGroup G where
  compactSpace_quotient_center :=
    isCompact_univ_iff.mp <| by
      rw [← (QuotientGroup.mk_surjective (s := Subgroup.center G)).range_eq]
      exact isCompact_range QuotientGroup.continuous_mk

/-- **Central implies SIN**: every central topological group is a SIN group. -/
theorem IsCentralGroup.isSINGroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsCentralGroup G] : IsSINGroup G := by
  rw [isSINGroup_iff_forall_conj_mem]
  intro U hU
  let Z := Subgroup.center G
  have _ : CompactSpace (G ⧸ Z) := IsCentralGroup.compactSpace_quotient_center
  let conjQ : (G ⧸ Z) × G → G := fun qx ↦ Quotient.out qx.1 * qx.2 * (Quotient.out qx.1)⁻¹
  have hconj_mk : ∀ g x : G, conjQ (QuotientGroup.mk g, x) = g * x * g⁻¹ := by
    intro g x
    have hrel : g⁻¹ * Quotient.out (QuotientGroup.mk (s := Z) g) ∈ Z :=
      QuotientGroup.eq.mp (Quotient.out_eq (QuotientGroup.mk (s := Z) g)).symm
    have hcomm : ∀ y : G, y * (g⁻¹ * Quotient.out (QuotientGroup.mk (s := Z) g)) =
        (g⁻¹ * Quotient.out (QuotientGroup.mk (s := Z) g)) * y :=
      Subgroup.mem_center_iff.mp hrel
    set z := g⁻¹ * Quotient.out (QuotientGroup.mk (s := Z) g)
    have hout : Quotient.out (QuotientGroup.mk (s := Z) g) = g * z :=
      (mul_inv_cancel_left g _).symm
    calc
      conjQ (QuotientGroup.mk g, x) = (g * z) * x * (g * z)⁻¹ := by simp [conjQ, hout]
      _ = g * (z * x * z⁻¹) * g⁻¹ := by group
      _ = g * (x * z * z⁻¹) * g⁻¹ := by rw [← hcomm x]
      _ = g * x * g⁻¹ := by group
  have hid : IsOpenQuotientMap (id : G → G) :=
    ⟨surjective_id, continuous_id, fun _ hU ↦ by simpa using hU⟩
  have hqmap : Topology.IsQuotientMap
      (Prod.map (QuotientGroup.mk (s := Z)) (id : G → G)) :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := Z)).prodMap hid).isQuotientMap
  have hcontQ : Continuous conjQ := by
    rw [hqmap.continuous_iff]
    have heq : conjQ ∘ Prod.map (QuotientGroup.mk (s := Z)) id =
        fun p : G × G ↦ p.1 * p.2 * p.1⁻¹ := by
      ext ⟨g, x⟩; exact hconj_mk g x
    rw [heq]
    exact (continuous_fst.mul continuous_snd).mul continuous_fst.inv
  have hmem : conjQ ⁻¹' U ∈ 𝓝ˢ (Set.univ : Set (G ⧸ Z)) ×ˢ 𝓝 (1 : G) := by
    refine isCompact_univ.mem_nhdsSet_prod_of_forall fun q _ ↦ ?_
    rw [← nhds_prod_eq]
    exact hcontQ.continuousAt.preimage_mem_nhds (by simpa [conjQ] using hU)
  rcases Filter.mem_prod_iff.mp hmem with ⟨O, hO, W, hW, hOW⟩
  have hOuniv : (Set.univ : Set (G ⧸ Z)) ⊆ O := subset_of_mem_nhdsSet hO
  let V : Set G := {x : G | ∀ g : G, g * x * g⁻¹ ∈ U}
  have hWV : W ⊆ V := fun w hw g ↦ by
    rw [← hconj_mk g w]
    have hp : (QuotientGroup.mk (s := Z) g, w) ∈ O ×ˢ W := ⟨hOuniv trivial, hw⟩
    exact hOW hp
  refine ⟨V, Filter.mem_of_superset hW hWV, ?_, ?_⟩
  · intro x hx; simpa using hx 1
  · intro h x hx g; simpa [mul_assoc] using hx (g * h)

/-- A topological group `G` is a **compact overgroup of an abelian group** if there exist closed
subgroups `Z, K ≤ G` such that `Z` is abelian, `K` is compact, `Z` and `K` commute elementwise, and
`G = Z · K`. -/
class IsCompactOvergroupOfAbelian (G : Type u) [Group G] [TopologicalSpace G] : Prop where
  /-- Existence of commuting closed abelian `Z` and compact `K` multiplying to `G`. -/
  exists_abelian_compact_mul :
    ∃ Z K : Subgroup G,
      IsClosed (Z : Set G) ∧
      IsClosed (K : Set G) ∧
      (∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) ∧
      IsCompact (K : Set G) ∧
      (∀ a ∈ Z, ∀ y ∈ K, a * y = y * a) ∧
      (∀ x : G, ∃ a ∈ Z, ∃ y ∈ K, x = a * y)

/-- **Compact overgroup implies central**: every compact overgroup of an abelian group is a central
group (`CompactSpace (G ⧸ Subgroup.center G)`). -/
theorem IsCompactOvergroupOfAbelian.isCentralGroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsCompactOvergroupOfAbelian G] : IsCentralGroup G where
  compactSpace_quotient_center := by
    obtain ⟨Z, K, _, _, hZcomm, hKcomp, hZKcomm, hmul⟩ :=
      IsCompactOvergroupOfAbelian.exists_abelian_compact_mul (G := G)
    have hZcenter : Z ≤ Subgroup.center G := by
      intro a ha
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨b, hb, y, hy, rfl⟩ := hmul x
      calc
        (b * y) * a = b * (y * a) := mul_assoc b y a
        _ = b * (a * y) := by rw [hZKcomm a ha y hy]
        _ = (b * a) * y := (mul_assoc b a y).symm
        _ = (a * b) * y := by rw [hZcomm a ha b hb]
        _ = a * (b * y) := mul_assoc a b y
    have hsurj : (QuotientGroup.mk (s := Subgroup.center G)) '' (K : Set G) = Set.univ := by
      refine Set.eq_univ_of_forall fun q ↦ ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha, y, hy, rfl⟩ := hmul x
      refine ⟨y, hy, QuotientGroup.eq.mpr ?_⟩
      have hcomm : a * y = y * a := hZKcomm a ha y hy
      have hyinv : y⁻¹ * (a * y) = a := by rw [hcomm, inv_mul_cancel_left]
      rw [hyinv]
      exact hZcenter ha
    exact isCompact_univ_iff.mp (hsurj ▸ hKcomp.image QuotientGroup.continuous_mk)

/-- Every compact overgroup of an abelian topological group is a SIN group. -/
theorem IsCompactOvergroupOfAbelian.isSINGroup {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsCompactOvergroupOfAbelian G] : IsSINGroup G :=
  have _ : IsCentralGroup G := IsCompactOvergroupOfAbelian.isCentralGroup
  IsCentralGroup.isSINGroup

/-- For any Hausdorff abelian topological group `Z` and compact Hausdorff topological group `K`, the
product `Z × K` is a compact overgroup of an abelian group. -/
instance instIsCompactOvergroupOfAbelianProd {Z : Type u} {K : Type v}
    [CommGroup Z] [TopologicalSpace Z] [T1Space Z]
    [Group K] [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    IsCompactOvergroupOfAbelian (Z × K) where
  exists_abelian_compact_mul := by
    let Z' : Subgroup (Z × K) := MonoidHom.range (MonoidHom.inl Z K)
    let K' : Subgroup (Z × K) := MonoidHom.range (MonoidHom.inr Z K)
    have hZset : (Z' : Set (Z × K)) = (Set.univ : Set Z) ×ˢ ({1} : Set K) := by
      ext ⟨z, k⟩
      simp [Z', eq_comm]
    have hKset : (K' : Set (Z × K)) = ({1} : Set Z) ×ˢ (Set.univ : Set K) := by
      ext ⟨z, k⟩
      simp [K', eq_comm]
    refine ⟨Z', K', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hZset]; exact isClosed_univ.prod isClosed_singleton
    · rw [hKset]; exact isClosed_singleton.prod isClosed_univ
    · rintro ⟨a₁, k₁⟩ ha ⟨a₂, k₂⟩ hb
      have hk₁ : k₁ = 1 := by
        have hmem : (a₁, k₁) ∈ (Z' : Set (Z × K)) := ha
        simpa [hZset] using hmem
      have hk₂ : k₂ = 1 := by
        have hmem : (a₂, k₂) ∈ (Z' : Set (Z × K)) := hb
        simpa [hZset] using hmem
      subst hk₁ hk₂
      ext <;> simp [mul_comm]
    · rw [hKset]; exact isCompact_singleton.prod isCompact_univ
    · rintro ⟨a, k₁⟩ ha ⟨z₂, y⟩ hy
      have hk₁ : k₁ = 1 := by
        have hmem : (a, k₁) ∈ (Z' : Set (Z × K)) := ha
        simpa [hZset] using hmem
      have hz₂ : z₂ = 1 := by
        have hmem : (z₂, y) ∈ (K' : Set (Z × K)) := hy
        simpa [hKset] using hmem
      subst hk₁ hz₂
      ext <;> simp
    · rintro ⟨a, y⟩
      refine ⟨(a, 1), ⟨a, rfl⟩, (1, y), ⟨y, rfl⟩, ?_⟩
      ext <;> simp

end CentralAndCompactOvergroups

section MooreGroups

/-- A continuous representation `π : ContRepresentation ℂ G H` on a normed `ℂ`-module `H` is
**topologically irreducible** if `H` is nontrivial and every closed `G`-invariant `ℂ`-submodule of
`H` is either `⊥` or `⊤`. -/
structure IsTopologicallyIrreducible {G : Type u} [Monoid G] {H : Type v}
    [NormedAddCommGroup H] [Module ℂ H] (π : ContRepresentation ℂ G H) : Prop where
  /-- The representation space is nonzero. -/
  nontrivial : Nontrivial H
  /-- Every closed `G`-invariant submodule is `⊥` or `⊤`. -/
  eq_bot_or_eq_top :
    ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g : G, ∀ v ∈ W, π g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- A topological group `G` is a **Moore group** if every strongly continuous unitary topologically
irreducible Hilbert-space representation of `G` (in universe `u`) is finite-dimensional. -/
class IsMooreGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop where
  /-- Finite-dimensionality of every strongly continuous unitary topologically irreducible Hilbert
  representation. -/
  finiteDimensional_of_irreducible :
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : ContRepresentation ℂ G H),
      (∀ v : H, Continuous fun g : G ↦ π g v) →
      π.IsUnitary →
      IsTopologicallyIrreducible π →
      FiniteDimensional ℂ H

/-- **Finite cyclic span theorem**: any topologically irreducible representation of a finite group
on a Hausdorff `ℂ`-Hilbert space (in any universe) is finite-dimensional. -/
theorem finiteDimensional_of_finite_of_isTopologicallyIrreducible {G : Type u} [Group G]
    [Finite G] {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) (hirr : IsTopologicallyIrreducible π) :
    FiniteDimensional ℂ H := by
  have _ : Nontrivial H := hirr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  let S : Set H := Set.range fun g : G ↦ π g v₀
  let W : Submodule ℂ H := Submodule.span ℂ S
  have hWfin : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hWcomp : IsComplete (W : Set H) :=
    completeSpace_coe_iff_isComplete.mp (FiniteDimensional.completeSpace ℂ W)
  have hWclosed : IsClosed (W : Set H) := hWcomp.isClosed
  have hWinv : ∀ g : G, ∀ v ∈ W, π g v ∈ W := by
    intro g v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨h, rfl⟩
      refine Submodule.subset_span ⟨g * h, ?_⟩
      simp [map_mul]
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact W.smul_mem c hx
  have hWne : W ≠ ⊥ := by
    intro hbot
    have hvmem : v₀ ∈ W := by
      refine Submodule.subset_span ⟨1, ?_⟩
      simp
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hv₀ hvmem
  rcases hirr.eq_bot_or_eq_top W hWclosed hWinv with hbot | htop
  · exact absurd hbot hWne
  · exact (LinearEquiv.ofTop W htop).finiteDimensional

/-- **Finite Moore theorem**: every finite topological group is a Moore group. -/
theorem IsMooreGroup.of_finite (G : Type u) [Group G] [TopologicalSpace G] [Finite G] :
    IsMooreGroup G where
  finiteDimensional_of_irreducible _ _ _ _ π _ _ hirr :=
    finiteDimensional_of_finite_of_isTopologicallyIrreducible π hirr

/-- **Surjective permanence**: any continuous surjective group homomorphism `q : G →* Q` from a
Moore group `G` onto `Q` (in the same universe) makes `Q` a Moore group. -/
theorem IsMooreGroup.of_surjective {G Q : Type u} [Group G] [TopologicalSpace G] [IsMooreGroup G]
    [Group Q] [TopologicalSpace Q] (q : G →* Q) (hq_cont : Continuous q)
    (hq_surj : Function.Surjective q) : IsMooreGroup Q where
  finiteDimensional_of_irreducible H _ _ _ π hcont hunit hirr := by
    refine IsMooreGroup.finiteDimensional_of_irreducible (G := G) H (π.restrict q) ?_
      (hunit.restrict q) ⟨hirr.nontrivial, ?_⟩
    · intro v
      exact (hcont v).comp hq_cont
    · intro W hWclosed hWinv
      refine hirr.eq_bot_or_eq_top W hWclosed fun y v hv ↦ ?_
      obtain ⟨g, rfl⟩ := hq_surj y
      exact hWinv g v hv

/-- **Quotient permanence**: for every Moore group `G` and every normal subgroup `N` of `G`, the
quotient topological group `G ⧸ N` is a Moore group. -/
theorem IsMooreGroup.quotient {G : Type u} [Group G] [TopologicalSpace G] [IsMooreGroup G]
    (N : Subgroup G) [N.Normal] : IsMooreGroup (G ⧸ N) :=
  IsMooreGroup.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    QuotientGroup.mk_surjective

end MooreGroups

end TopologicalGroup
