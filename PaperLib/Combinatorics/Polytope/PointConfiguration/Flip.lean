module

public import PaperLib.Combinatorics.Polytope.PointConfiguration.Circuit

/-!
# Bistellar Flips, Flip Validity, Permutation Transport, and the Flip Graph

Geometric and combinatorial theory under standard Lean axioms of bistellar flips on triangulations
of finite point configurations $A : J \to \mathbb{R}^\iota$: flip link uniformity, Radon weight
elimination, validity and involutivity of flips, simplex counts, permutation equivariance, and
the bistellar flip graph `flipGraph` with corank-1 and unit-square witnesses.

## Main definitions

- `PaperLib.PointConfiguration.circuitTriangulation`, `PaperLib.PointConfiguration.flipMaxLink`,
  `PaperLib.PointConfiguration.SupportsFlip`, `PaperLib.PointConfiguration.flipTriangulation`:
  circuit-side facets, maximal links, flip support, and bistellar flip replacement.
- `PaperLib.PointConfiguration.mapSimplex`, `PaperLib.PointConfiguration.mapFamily`,
  `PaperLib.PointConfiguration.AreFlipAdjacent`, `PaperLib.PointConfiguration.flipGraph`:
  permutation action on simplices/families, flip adjacency, and the bistellar flip graph.

## Main results

- `PaperLib.PointConfiguration.supportsFlip_iff_maxLink`,
  `PaperLib.PointConfiguration.disjoint_of_mem_flipMaxLink`,
  `PaperLib.PointConfiguration.mem_join_of_radon_mem_simplexHull`: link uniformity and Radon
  perturbation exclusion.
- `PaperLib.PointConfiguration.isTriangulation_flipTriangulation`,
  `PaperLib.PointConfiguration.supportsFlip_flipTriangulation`,
  `PaperLib.PointConfiguration.flipTriangulation_flipTriangulation`,
  `PaperLib.PointConfiguration.card_flipTriangulation`: flip validity, involutivity, and counting.
- `PaperLib.PointConfiguration.flipTriangulation_mapFamily`,
  `PaperLib.PointConfiguration.isTriangulation_comp_symm`,
  `PaperLib.PointConfiguration.supportsFlip_comp_symm`: permutation and relabeling equivariance.
- `PaperLib.PointConfiguration.supportsFlip_corankOneTriangulation`,
  `PaperLib.PointConfiguration.flipGraph_adj_unitSquareTriangDiag_unitSquareTriangAntiDiag`:
  corank-1 flip realization and unit-square witness.

## References

- De Loera, Rambau, Santos, *Triangulations: Structures for Algorithms and Applications*, 2010.
- Gelfand, Kapranov, Zelevinsky, *Discriminants, Resultants, and Multidimensional Determinants*,
  1994, DOI 10.1007/978-0-8176-4771-1.
- Billera, Filliman, Sturmfels, *Constructions and complexity of secondary polytopes*, Adv. Math.
  83 (1990), 155–179, DOI 10.1016/0001-8708(90)90077-z.
- Edelsbrunner, Shah, *Incremental topological flipping works for regular triangulations*,
  Algorithmica 15 (1996), 223–241, DOI 10.1007/bf01975867.
-/

public section

open Filter Topology

namespace PaperLib.PointConfiguration

/-! ### 1. Circuit-Side Subcomplexes and Flip Maximal Links -/

section CircuitSubcomplex

variable {J : Type*} [DecidableEq J]

/-- Circuit-side facet collection $\{Z \setminus \{z\} \mid z \in \mathrm{side}\}$ obtained by
erasing each vertex of `side` from `Z`. -/
def circuitTriangulation (Z side : Finset J) : Finset (Finset J) := side.image fun z ↦ Z.erase z

/-- Definitional unfolding of `PaperLib.PointConfiguration.circuitTriangulation`. -/
theorem circuitTriangulation_def (Z side : Finset J) :
    circuitTriangulation Z side = side.image fun z ↦ Z.erase z := by rfl

@[simp, grind =]
lemma mem_circuitTriangulation {Z side σ : Finset J} :
    σ ∈ circuitTriangulation Z side ↔ ∃ z ∈ side, Z.erase z = σ := by simp [circuitTriangulation]

private lemma erase_injOn (Z : Finset J) : Set.InjOn (fun z ↦ Z.erase z) (Z : Set J) := by
  intro z₁ hz₁ z₂ _ h; dsimp at h; by_contra hne
  exact (Finset.notMem_erase z₁ Z) (h ▸ Finset.mem_erase.mpr ⟨hne, hz₁⟩)

/-- When `side ⊆ Z`, `circuitTriangulation Z side` has the same cardinality as `side`. -/
theorem card_circuitTriangulation_of_subset {Z side : Finset J} (h : side ⊆ Z) :
    (circuitTriangulation Z side).card = side.card :=
  Finset.card_image_of_injOn ((erase_injOn Z).mono h)

@[simp]
lemma circuitTriangulation_univ [Fintype J] (side : Finset J) :
    circuitTriangulation Finset.univ side = corankOneTriangulation side := by
  rw [circuitTriangulation_def, corankOneTriangulation_def]

/-- Union of maximal links $\bigcup_{z \in \mathrm{side}} \mathrm{link}^{\max}_T(Z \setminus \{z\})$
across the circuit facets indexed by `side`. -/
def flipMaxLink (T : Finset (Finset J)) (Z side : Finset J) : Finset (Finset J) :=
  side.biUnion fun z ↦ maxLink T (Z.erase z)

/-- Definitional unfolding of `PaperLib.PointConfiguration.flipMaxLink`. -/
theorem flipMaxLink_def (T : Finset (Finset J)) (Z side : Finset J) :
    flipMaxLink T Z side = side.biUnion fun z ↦ maxLink T (Z.erase z) := by rfl

@[simp, grind =]
lemma mem_flipMaxLink {T : Finset (Finset J)} {Z side η : Finset J} :
    η ∈ flipMaxLink T Z side ↔ ∃ z ∈ side, η ∈ maxLink T (Z.erase z) := by simp [flipMaxLink]

/-- **Bistellar flip** of a family `T` across an oriented circuit `(Zpos, Zneg)`, replacing the
positive-side join subcomplex with the negative-side join subcomplex over the common maximal
link. -/
def flipTriangulation (T : Finset (Finset J)) (Zpos Zneg : Finset J) : Finset (Finset J) :=
  (T \ join (circuitTriangulation (Zpos ∪ Zneg) Zpos) (flipMaxLink T (Zpos ∪ Zneg) Zpos)) ∪
    join (circuitTriangulation (Zpos ∪ Zneg) Zneg) (flipMaxLink T (Zpos ∪ Zneg) Zpos)

/-- Definitional unfolding of `PaperLib.PointConfiguration.flipTriangulation`. -/
theorem flipTriangulation_def (T : Finset (Finset J)) (Zpos Zneg : Finset J) :
    flipTriangulation T Zpos Zneg =
      (T \ join (circuitTriangulation (Zpos ∪ Zneg) Zpos) (flipMaxLink T (Zpos ∪ Zneg) Zpos)) ∪
        join (circuitTriangulation (Zpos ∪ Zneg) Zneg) (flipMaxLink T (Zpos ∪ Zneg) Zpos) := by rfl

end CircuitSubcomplex

/-! ### 2. Bistellar Flip Support and Maximal-Link Uniformity -/

section FlipSupport

variable {J ι : Type*} [DecidableEq J] [Fintype J] [Fintype ι]

/-- A triangulation `T` of `A` **supports a bistellar flip** on the oriented circuit `(Zpos, Zneg)`
if `T` is a triangulation of `A`, `(Zpos, Zneg)` is an oriented circuit of `A`, every positive-side
circuit facet belongs to `faceComplex T`, and all such facets share the same simplicial link in
`T`. -/
def SupportsFlip (A : J → (ι → ℝ)) (T : Finset (Finset J)) (Zpos Zneg : Finset J) : Prop :=
  IsTriangulation A T ∧ IsOrientedCircuit A Zpos Zneg ∧
    circuitTriangulation (Zpos ∪ Zneg) Zpos ⊆ faceComplex T ∧
    ∀ z₁ ∈ Zpos, ∀ z₂ ∈ Zpos,
      simplicialLink T ((Zpos ∪ Zneg).erase z₁) = simplicialLink T ((Zpos ∪ Zneg).erase z₂)

/-- Definitional unfolding of `PaperLib.PointConfiguration.SupportsFlip`. -/
theorem supportsFlip_def (A : J → (ι → ℝ)) (T : Finset (Finset J)) (Zpos Zneg : Finset J) :
    SupportsFlip A T Zpos Zneg = (IsTriangulation A T ∧ IsOrientedCircuit A Zpos Zneg ∧
      circuitTriangulation (Zpos ∪ Zneg) Zpos ⊆ faceComplex T ∧ ∀ z₁ ∈ Zpos, ∀ z₂ ∈ Zpos,
        simplicialLink T ((Zpos ∪ Zneg).erase z₁) =
          simplicialLink T ((Zpos ∪ Zneg).erase z₂)) := by rfl

lemma supportsFlip_iff {A : J → (ι → ℝ)} {T : Finset (Finset J)} {Zpos Zneg : Finset J} :
    SupportsFlip A T Zpos Zneg ↔ IsTriangulation A T ∧ IsOrientedCircuit A Zpos Zneg ∧
      circuitTriangulation (Zpos ∪ Zneg) Zpos ⊆ faceComplex T ∧ ∀ z₁ ∈ Zpos, ∀ z₂ ∈ Zpos,
        simplicialLink T ((Zpos ∪ Zneg).erase z₁) =
          simplicialLink T ((Zpos ∪ Zneg).erase z₂) := Iff.rfl

/-- Underlying triangulation witness of `SupportsFlip`. -/
theorem SupportsFlip.isTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) : IsTriangulation A T := h.1

/-- Underlying oriented-circuit witness of `SupportsFlip`. -/
theorem SupportsFlip.isOrientedCircuit {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) : IsOrientedCircuit A Zpos Zneg :=
  h.2.1

/-- Positive-side circuit facets lie in `faceComplex T` when `SupportsFlip A T Zpos Zneg`. -/
theorem SupportsFlip.circuitTriangulation_subset_faceComplex {A : J → (ι → ℝ)}
    {T : Finset (Finset J)} {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    circuitTriangulation (Zpos ∪ Zneg) Zpos ⊆ faceComplex T := h.2.2.1

/-- Link uniformity across `Zpos` when `SupportsFlip A T Zpos Zneg`. -/
theorem SupportsFlip.link_erase_eq {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) {z₁ z₂ : J}
    (hz₁ : z₁ ∈ Zpos) (hz₂ : z₂ ∈ Zpos) :
    simplicialLink T ((Zpos ∪ Zneg).erase z₁) = simplicialLink T ((Zpos ∪ Zneg).erase z₂) :=
  h.2.2.2 z₁ hz₁ z₂ hz₂

omit [Fintype J] [Fintype ι] in
private lemma eq_of_faceComplex_eq_of_card_eq {F₁ F₂ : Finset (Finset J)} {r : ℕ}
    (h₁ : ∀ η ∈ F₁, η.card = r) (h₂ : ∀ η ∈ F₂, η.card = r)
    (hfc : faceComplex F₁ = faceComplex F₂) : F₁ = F₂ := by
  have hsub : ∀ {G₁ G₂ : Finset (Finset J)}, (∀ η ∈ G₁, η.card = r) →
      (∀ η ∈ G₂, η.card = r) → faceComplex G₁ ⊆ faceComplex G₂ → G₁ ⊆ G₂ := by
    intro G₁ G₂ hc₁ hc₂ hs η hη
    rcases mem_faceComplex.mp (hs (subset_faceComplex G₁ hη)) with ⟨η', hη', hηsub⟩
    exact Finset.eq_of_subset_of_card_le hηsub (by rw [hc₁ η hη, hc₂ η' hη']) ▸ hη'
  exact Finset.Subset.antisymm (hsub h₁ h₂ hfc.subset) (hsub h₂ h₁ hfc.symm.subset)

omit [Fintype J] in
private lemma card_mem_maxLink_erase {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) {Z : Finset J} {z : J} (hz : z ∈ Z) {η : Finset J}
    (hη : η ∈ maxLink T (Z.erase z)) :
    η.card = (Fintype.card ι + 1) - (Z.card - 1) := by
  rcases mem_maxLink.mp hη with ⟨s, hsT, hsub, rfl⟩
  rw [Finset.card_sdiff_of_subset hsub, (hT.isFullSimplex hsT).card_eq, Finset.card_erase_of_mem hz]

/-- Under `IsTriangulation A T` and `IsOrientedCircuit A Zpos Zneg`, `SupportsFlip A T Zpos Zneg`
holds if and only if `flipMaxLink T (Zpos ∪ Zneg) Zpos` is nonempty and equals
`maxLink T ((Zpos ∪ Zneg).erase z)` for every `z ∈ Zpos`. -/
theorem supportsFlip_iff_maxLink {A : J → (ι → ℝ)} {T : Finset (Finset J)} {Zpos Zneg : Finset J}
    (hT : IsTriangulation A T) (hZ : IsOrientedCircuit A Zpos Zneg) :
    SupportsFlip A T Zpos Zneg ↔
      (flipMaxLink T (Zpos ∪ Zneg) Zpos).Nonempty ∧
        ∀ z ∈ Zpos, maxLink T ((Zpos ∪ Zneg).erase z) = flipMaxLink T (Zpos ∪ Zneg) Zpos := by
  let Z : Finset J := Zpos ∪ Zneg
  constructor
  · intro h
    have hml_eq : ∀ z₁ ∈ Zpos, ∀ z₂ ∈ Zpos, maxLink T (Z.erase z₁) = maxLink T (Z.erase z₂) := by
      intro z₁ hz₁ z₂ hz₂
      refine eq_of_faceComplex_eq_of_card_eq
        (fun η hη ↦ card_mem_maxLink_erase hT (Finset.mem_union_left Zneg hz₁) hη)
        (fun η hη ↦ card_mem_maxLink_erase hT (Finset.mem_union_left Zneg hz₂) hη) ?_
      rw [faceComplex_maxLink, faceComplex_maxLink, h.link_erase_eq hz₁ hz₂]
    have hall : ∀ z ∈ Zpos, maxLink T (Z.erase z) = flipMaxLink T Z Zpos := fun z hz ↦ by
      ext η; simp only [mem_flipMaxLink]
      exact ⟨fun hη ↦ ⟨z, hz, hη⟩, fun ⟨z', hz', hη⟩ ↦ hml_eq z' hz' z hz ▸ hη⟩
    obtain ⟨z₀, hz₀⟩ := hZ.nonempty_left
    rcases mem_faceComplex.mp (h.circuitTriangulation_subset_faceComplex
      (mem_circuitTriangulation.mpr ⟨z₀, hz₀, rfl⟩)) with ⟨s, hsT, hsub⟩
    exact ⟨⟨s \ Z.erase z₀, hall z₀ hz₀ ▸ mem_maxLink.mpr ⟨s, hsT, hsub, rfl⟩⟩, hall⟩
  · rintro ⟨hne, hall⟩
    refine ⟨hT, hZ, fun σ hσ ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    · rcases mem_circuitTriangulation.mp hσ with ⟨z, hz, rfl⟩
      obtain ⟨η, hη⟩ := (hall z hz).symm ▸ hne
      rcases mem_maxLink.mp hη with ⟨s, hsT, hsub, _⟩
      exact mem_faceComplex.mpr ⟨s, hsT, hsub⟩
    · rw [← faceComplex_maxLink, ← faceComplex_maxLink, hall z₁ hz₁, hall z₂ hz₂]

/-- Nonemptiness of `flipMaxLink T (Zpos ∪ Zneg) Zpos` under `SupportsFlip A T Zpos Zneg`. -/
theorem SupportsFlip.flipMaxLink_nonempty {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    (flipMaxLink T (Zpos ∪ Zneg) Zpos).Nonempty :=
  ((supportsFlip_iff_maxLink h.isTriangulation h.isOrientedCircuit).mp h).1

/-- Equality of `maxLink T ((Zpos ∪ Zneg).erase z)` with `flipMaxLink T (Zpos ∪ Zneg) Zpos` for
every `z ∈ Zpos`. -/
theorem SupportsFlip.maxLink_erase_eq {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) {z : J} (hz : z ∈ Zpos) :
    maxLink T ((Zpos ∪ Zneg).erase z) = flipMaxLink T (Zpos ∪ Zneg) Zpos :=
  ((supportsFlip_iff_maxLink h.isTriangulation h.isOrientedCircuit).mp h).2 z hz

/-- Every simplex `η` in `flipMaxLink T (Zpos ∪ Zneg) Zpos` is disjoint from `Zpos ∪ Zneg`. -/
theorem disjoint_of_mem_flipMaxLink {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg η : Finset J} (h : SupportsFlip A T Zpos Zneg)
    (hη : η ∈ flipMaxLink T (Zpos ∪ Zneg) Zpos) :
    Disjoint η (Zpos ∪ Zneg) := by
  let Z : Finset J := Zpos ∪ Zneg
  obtain ⟨z₀, hz₀⟩ := h.isOrientedCircuit.nonempty_left
  rcases mem_maxLink.mp ((h.maxLink_erase_eq hz₀).symm ▸ hη) with ⟨s, hsT, hsub, rfl⟩
  rw [Finset.disjoint_left]; intro x hx_sdiff hxZ
  rcases Finset.mem_sdiff.mp hx_sdiff with ⟨hxs, hx_not_er⟩
  have hxz₀ : x = z₀ := by by_contra hne; exact hx_not_er (Finset.mem_erase.mpr ⟨hne, hxZ⟩)
  have hZs : Z ⊆ s := fun y hyZ ↦
    if hy : y = z₀ then hy ▸ hxz₀ ▸ hxs else hsub (Finset.mem_erase.mpr ⟨hy, hyZ⟩)
  exact isAffinelyDependentSet_iff.mp
    (h.isOrientedCircuit.isCircuit_union.isAffinelyDependentSet.mono hZs)
    (h.isTriangulation.isFullSimplex hsT).affineIndependent

/-! ### 3. Flip Validity, Radon Exclusion, Involutivity, and Simplex Count -/

omit [Fintype J] [Fintype ι] in
private lemma apply_eq_zero_of_notMem_union {Zpos Zneg : Finset J} {w : J → ℝ}
    (hpos : ∀ j, 0 < w j ↔ j ∈ Zpos) (hneg : ∀ j, w j < 0 ↔ j ∈ Zneg)
    {j : J} (hj : j ∉ Zpos ∪ Zneg) : w j = 0 :=
  le_antisymm
    (not_lt.mp fun hp ↦ hj (Finset.mem_union_left Zneg ((hpos j).mp hp)))
    (not_lt.mp fun hn ↦ hj (Finset.mem_union_right Zpos ((hneg j).mp hn)))

/-- The positive-side join subcomplex sits inside `T` whenever `SupportsFlip A T Zpos Zneg`. -/
theorem join_circuitTriangulation_subset {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    join (circuitTriangulation (Zpos ∪ Zneg) Zpos)
      (flipMaxLink T (Zpos ∪ Zneg) Zpos) ⊆ T := by
  intro σ hσ
  rcases mem_join.mp hσ with ⟨a, ha, η, hη, rfl⟩
  rcases mem_circuitTriangulation.mp ha with ⟨z, hz, rfl⟩
  rcases mem_maxLink.mp ((h.maxLink_erase_eq hz).symm ▸ hη) with ⟨s, hsT, hsub, hsd⟩
  rw [← hsd, Finset.union_sdiff_of_subset hsub]
  exact hsT

/-- Every simplex in the negative-side join subcomplex is a full-dimensional simplex of `A`. -/
theorem isFullSimplex_of_mem_join_neg {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg s' : Finset J} (h : SupportsFlip A T Zpos Zneg)
    (hs' : s' ∈ join (circuitTriangulation (Zpos ∪ Zneg) Zneg)
      (flipMaxLink T (Zpos ∪ Zneg) Zpos)) :
    IsFullSimplex A s' := by
  let Z : Finset J := Zpos ∪ Zneg
  rcases mem_join.mp hs' with ⟨a, ha, η, hη, rfl⟩
  rcases mem_circuitTriangulation.mp ha with ⟨z₂, hz₂, rfl⟩
  have hdisj_η : Disjoint η Z := disjoint_of_mem_flipMaxLink h hη
  obtain ⟨z₁, hz₁⟩ := h.isOrientedCircuit.nonempty_left
  let s₁ : Finset J := Z.erase z₁ ∪ η
  have hs₁ : IsFullSimplex A s₁ := h.isTriangulation.isFullSimplex (join_circuitTriangulation_subset
    h (mem_join.mpr ⟨Z.erase z₁, mem_circuitTriangulation.mpr ⟨z₁, hz₁, rfl⟩, η, hη, rfl⟩))
  have hz_ne : z₁ ≠ z₂ := fun heq ↦
    Finset.disjoint_left.mp h.isOrientedCircuit.disjoint hz₁ (heq ▸ hz₂)
  have hz₁Z : z₁ ∈ Z := Finset.mem_union_left Zneg hz₁
  have hz₂Z : z₂ ∈ Z := Finset.mem_union_right Zpos hz₂
  have hz₂_mem : z₂ ∈ s₁ := Finset.mem_union_left η (Finset.mem_erase.mpr ⟨hz_ne.symm, hz₂Z⟩)
  have hz₁_notMem : z₁ ∉ s₁ := fun hm ↦ (Finset.mem_union.mp hm).elim
    (Finset.notMem_erase z₁ Z) (fun hηm ↦ Finset.disjoint_left.mp hdisj_η hηm hz₁Z)
  have hz₂_not_η : z₂ ∉ η := fun hm ↦ Finset.disjoint_left.mp hdisj_η hm hz₂Z
  have hs'_eq : Z.erase z₂ ∪ η = insert z₁ (s₁.erase z₂) := by
    ext j; simp only [s₁, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases hj₁ : j = z₁; · subst hj₁; simp [hz_ne, hz₁Z]
    · by_cases hj₂ : j = z₂; · subst hj₂; simp [hj₁, hz₂_not_η]
      · simp [hj₁, hj₂]
  rcases h.isOrientedCircuit with ⟨_, _, w, hw, hpos, hneg⟩
  have hsupp : ∀ j ∉ insert z₁ s₁, w j = 0 := fun j hj ↦
    apply_eq_zero_of_notMem_union hpos hneg fun hjZ ↦ hj (by
      by_cases hj₁ : j = z₁; · exact hj₁ ▸ Finset.mem_insert_self z₁ s₁
      · exact Finset.mem_insert_of_mem
          (Finset.mem_union_left η (Finset.mem_erase.mpr ⟨hj₁, hjZ⟩)))
  have hvol_eq := abs_mul_normalizedSimplexVolume_insert_erase_eq hs₁.card_eq hz₂_mem hz₁_notMem
    hw.sum_eq_zero hw.sum_smul_eq_zero hsupp
  rw [← hs'_eq] at hvol_eq
  have hwz₁_pos : 0 < |w z₁| := abs_pos.mpr ((hpos z₁).mpr hz₁).ne'
  have hrhs_pos : 0 < |w z₂| * normalizedSimplexVolume A s₁ :=
    mul_pos (abs_pos.mpr ((hneg z₂).mpr hz₂).ne) hs₁.normalizedSimplexVolume_pos
  have hvol_pos : 0 < normalizedSimplexVolume A (Z.erase z₂ ∪ η) := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonneg_of_nonpos hwz₁_pos.le hle]
  have hcard_s' : (Z.erase z₂ ∪ η).card = Fintype.card ι + 1 := by
    rw [hs'_eq, Finset.card_insert_of_notMem (fun hm ↦ hz₁_notMem (Finset.mem_of_mem_erase hm)),
      Finset.card_erase_of_mem hz₂_mem]
    have hc := hs₁.card_eq; omega
  exact isFullSimplex_iff_card_and_normalizedSimplexVolume_pos.mpr ⟨hcard_s', hvol_pos⟩

omit [Fintype ι] in
private lemma exists_radon_elim {A : J → (ι → ℝ)} {Zpos Zneg η : Finset J} {w α : J → ℝ}
    (hpos_ne : Zpos.Nonempty) (hw : IsAffineDepVec A w)
    (hpos : ∀ j, 0 < w j ↔ j ∈ Zpos) (hneg : ∀ j, w j < 0 ↔ j ∈ Zneg)
    (hα0 : ∀ j, 0 ≤ α j) (hαs : ∀ j ∉ (Zpos ∪ Zneg) ∪ η, α j = 0) (hα1 : ∑ j, α j = 1) :
    ∃ u₀ ∈ Zpos, ∃ t : ℝ, 0 ≤ t ∧ (∀ j, 0 ≤ (α - t • w) j) ∧
      (∀ j ∉ ((Zpos ∪ Zneg).erase u₀) ∪ η, (α - t • w) j = 0) ∧
      ∑ j, (α - t • w) j = 1 ∧ ∑ j, (α - t • w) j • A j = ∑ j, α j • A j := by
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := Zpos.exists_min_image (fun u ↦ α u / w u) hpos_ne
  let t : ℝ := α u₀ / w u₀
  have hwu₀ : 0 < w u₀ := (hpos u₀).mpr hu₀_mem
  have ht0 : 0 ≤ t := div_nonneg (hα0 u₀) hwu₀.le
  refine ⟨u₀, hu₀_mem, t, ht0, fun j ↦ ?_, fun j hj ↦ ?_,
    by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hα1, hw.sum_eq_zero],
    by simp [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hw.sum_smul_eq_zero]⟩
  · by_cases hj : j ∈ Zpos
    · have hmul : t * w j ≤ α j := (le_div_iff₀ ((hpos j).mpr hj)).mp (hu₀_min j hj)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · have hmul : t * w j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (not_lt.mp (mt (hpos j).mp hj))
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hα0 j]
  · rw [Finset.mem_union, not_or] at hj
    by_cases hju₀ : j = u₀; · subst hju₀; simp [t, div_mul_cancel₀ _ hwu₀.ne']
    · have hjZ : j ∉ Zpos ∪ Zneg := fun hm ↦ hj.1 (Finset.mem_erase.mpr ⟨hju₀, hm⟩)
      simp [hαs j (Finset.notMem_union.mpr ⟨hjZ, hj.2⟩),
        apply_eq_zero_of_notMem_union hpos hneg hjZ]

omit [Fintype ι] in
/-- Radon union identity on the positive side of an oriented circuit joined with any `η`. -/
theorem biUnion_simplexHull_erase_union_left {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hZ : IsOrientedCircuit A Zpos Zneg) (η : Finset J) :
    (⋃ z ∈ Zpos, simplexHull A (((Zpos ∪ Zneg).erase z) ∪ η)) =
      simplexHull A ((Zpos ∪ Zneg) ∪ η) := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun z _ ↦
    simplexHull_mono A (Finset.union_subset_union_left (Finset.erase_subset z _))) ?_
  have hpos_ne := hZ.nonempty_left
  rcases hZ with ⟨_, _, w, hw, hpos, hneg⟩
  intro x hx
  rcases mem_simplexHull_iff_fintype.mp hx with ⟨α, hα0, hαs, hα1, rfl⟩
  obtain ⟨u₀, hu₀, t, _, hα'0, hα's, hα'1, hα'eq⟩ :=
    exists_radon_elim hpos_ne hw hpos hneg hα0 hαs hα1
  exact Set.mem_iUnion₂.mpr ⟨u₀, hu₀, mem_simplexHull_iff_fintype.mpr ⟨_, hα'0, hα's, hα'1, hα'eq⟩⟩

omit [Fintype ι] in
/-- Radon union identity on the negative side of an oriented circuit joined with any `η`. -/
theorem biUnion_simplexHull_erase_union_right {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hZ : IsOrientedCircuit A Zpos Zneg) (η : Finset J) :
    (⋃ z ∈ Zneg, simplexHull A (((Zpos ∪ Zneg).erase z) ∪ η)) =
      simplexHull A ((Zpos ∪ Zneg) ∪ η) := by
  simpa [Finset.union_comm Zneg Zpos] using biUnion_simplexHull_erase_union_left hZ.symm η

/-- A bistellar flip preserves the union of simplex hulls (`configHull A`). -/
theorem biUnion_simplexHull_flipTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    (⋃ s ∈ flipTriangulation T Zpos Zneg, simplexHull A s) = configHull A := by
  let L := flipMaxLink T (Zpos ∪ Zneg) Zpos
  let Spos := join (circuitTriangulation (Zpos ∪ Zneg) Zpos) L
  let Sneg := join (circuitTriangulation (Zpos ∪ Zneg) Zneg) L
  have hside : ∀ side : Finset J,
      (⋃ s ∈ join (circuitTriangulation (Zpos ∪ Zneg) side) L, simplexHull A s) =
        ⋃ η ∈ L, ⋃ z ∈ side, simplexHull A (((Zpos ∪ Zneg).erase z) ∪ η) := fun side ↦ by
    ext x; simp only [Set.mem_iUnion, mem_join, mem_circuitTriangulation]
    exact ⟨fun ⟨_, ⟨_, ⟨z, hz, rfl⟩, η, hη, rfl⟩, hx⟩ ↦ ⟨η, hη, z, hz, hx⟩,
      fun ⟨η, hη, z, hz, hx⟩ ↦ ⟨_, ⟨_, ⟨z, hz, rfl⟩, η, hη, rfl⟩, hx⟩⟩
  have hjoin_eq : (⋃ s ∈ Spos, simplexHull A s) = ⋃ s ∈ Sneg, simplexHull A s := by
    rw [hside Zpos, hside Zneg]
    refine Set.iUnion₂_congr fun η _ ↦ ?_
    rw [biUnion_simplexHull_erase_union_left h.isOrientedCircuit η,
      biUnion_simplexHull_erase_union_right h.isOrientedCircuit η]
  rw [flipTriangulation_def, Finset.set_biUnion_union, ← hjoin_eq, ← Finset.set_biUnion_union,
    Finset.sdiff_union_of_subset (join_circuitTriangulation_subset h),
    h.isTriangulation.biUnion_simplexHull]

omit [DecidableEq J] [Fintype ι] in
private lemma eq_of_affine_comb_of_affineIndependent {A : J → (ι → ℝ)} {s : Finset J}
    (hind : AffineIndependent ℝ (fun j : s ↦ A j.1)) {α β : J → ℝ}
    (hαs : ∀ j ∉ s, α j = 0) (hβs : ∀ j ∉ s, β j = 0)
    (hsum : ∑ j, α j = ∑ j, β j) (hvec : ∑ j, α j • A j = ∑ j, β j • A j) : α = β := by
  by_contra hne
  have hdep : IsAffinelyDependentSet A s :=
    isAffinelyDependentSet_iff_exists_isAffineDepVec.mpr
      ⟨α - β, ⟨sub_ne_zero.mpr hne, by simp [Finset.sum_sub_distrib, hsum],
        by simp [sub_smul, Finset.sum_sub_distrib, hvec]⟩,
        fun j hj ↦ by by_contra hjs; exact hj (by simp [hαs j hjs, hβs j hjs])⟩
  exact isAffinelyDependentSet_iff.mp hdep hind

omit [DecidableEq J] [Fintype ι] in
private lemma subset_of_pos_weights_mem_simplexHull {A : J → (ι → ℝ)} {s f g : Finset J}
    (hind : AffineIndependent ℝ (fun j : s ↦ A j.1)) (hf : f ⊆ s) (hg : g ⊆ s)
    {α : J → ℝ} (hα_pos : ∀ j ∈ f, 0 < α j) (hα_out : ∀ j ∉ f, α j = 0)
    (hα1 : ∑ j, α j = 1) (hmem : (∑ j, α j • A j) ∈ simplexHull A g) : f ⊆ g := by
  rcases mem_simplexHull_iff_fintype.mp hmem with ⟨β, _, hβ_out, hβ1, hβeq⟩
  have heq : α = β := eq_of_affine_comb_of_affineIndependent hind
    (fun j hj ↦ hα_out j fun hjf ↦ hj (hf hjf))
    (fun j hj ↦ hβ_out j fun hjg ↦ hj (hg hjg)) (hα1.trans hβ1.symm) hβeq.symm
  exact fun j hjf ↦ by by_contra hjg; exact (hα_pos j hjf).ne' (heq ▸ hβ_out j hjg)

private lemma eq_of_convex_comb_of_isTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) {σ₁ σ₂ : Finset J} (hσ₁ : σ₁ ∈ T) (hσ₂ : σ₂ ∈ T)
    {α β : J → ℝ} (hα0 : ∀ j, 0 ≤ α j) (hαs : ∀ j ∉ σ₁, α j = 0) (hα1 : ∑ j, α j = 1)
    (hβ0 : ∀ j, 0 ≤ β j) (hβs : ∀ j ∉ σ₂, β j = 0) (hβ1 : ∑ j, β j = 1)
    (hvec : ∑ j, α j • A j = ∑ j, β j • A j) : α = β := by
  have hx_inter : (∑ j, α j • A j) ∈ simplexHull A (σ₁ ∩ σ₂) := by
    rw [← hT.simplexHull_inter hσ₁ hσ₂]
    exact ⟨mem_simplexHull_iff_fintype.mpr ⟨α, hα0, hαs, hα1, rfl⟩,
      mem_simplexHull_iff_fintype.mpr ⟨β, hβ0, hβs, hβ1, hvec.symm⟩⟩
  rcases mem_simplexHull_iff_fintype.mp hx_inter with ⟨γ, _, hγs, hγ1, hγeq⟩
  have hαγ := eq_of_affine_comb_of_affineIndependent (hT.isFullSimplex hσ₁).affineIndependent hαs
    (fun j hj ↦ hγs j fun hm ↦ hj (Finset.inter_subset_left hm)) (hα1.trans hγ1.symm) hγeq.symm
  have hβγ := eq_of_affine_comb_of_affineIndependent (hT.isFullSimplex hσ₂).affineIndependent hβs
    (fun j hj ↦ hγs j fun hm ↦ hj (Finset.inter_subset_right hm))
    (hβ1.trans hγ1.symm) (hvec.symm.trans hγeq.symm)
  exact hαγ.trans hβγ.symm

omit [Fintype J] in
private lemma exists_mem_triangulation_limit_and_point {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) {y r : ι → ℝ} (hy : y ∈ configHull A) (hr : r ∈ configHull A) :
    ∃ τ ∈ T, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧
      y ∈ simplexHull A τ ∧ (1 - ε₀) • y + ε₀ • r ∈ simplexHull A τ := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let q : ℕ → (ι → ℝ) := fun n ↦ (1 - ε n) • y + ε n • r
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_lt : ∀ n : ℕ, ε n < 1 := fun n ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hq_mem : ∀ n : ℕ, q n ∈ ⋃ τ ∈ T, simplexHull A τ := fun n ↦ by
    rw [hT.biUnion_simplexHull]
    exact (convex_configHull A) hy hr (by linarith [hε_lt n]) (hε_pos n).le (by ring)
  have hex_inf : ∃ τ ∈ T, Set.Infinite {n : ℕ | q n ∈ simplexHull A τ} := by
    by_contra hall_fin; push Not at hall_fin
    have huniv_sub : (Set.univ : Set ℕ) ⊆ ⋃ τ ∈ (T : Set (Finset J)),
        {n : ℕ | q n ∈ simplexHull A τ} := fun n _ ↦ by simpa using hq_mem n
    exact Set.infinite_univ ((T.finite_toSet.biUnion fun τ hτ ↦ hall_fin τ hτ).subset huniv_sub)
  rcases hex_inf with ⟨τ, hτT, hinf⟩
  obtain ⟨n₀, hn₀⟩ := hinf.nonempty
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hq_lim : Tendsto q atTop (𝓝 y) := by
    simpa [q] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim).smul_const y).add (hε_lim.smul_const r)
  have hy_cl : y ∈ closure (simplexHull A τ) := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rcases Filter.eventually_atTop.mp (hq_lim hU) with ⟨N, hN⟩
    obtain ⟨m, hm_mem, hm_gt⟩ := hinf.exists_gt N
    exact ⟨q m, hN m hm_gt.le, hm_mem⟩
  rw [(isCompact_simplexHull A τ).isClosed.closure_eq] at hy_cl
  exact ⟨τ, hτT, ε n₀, hε_pos n₀, hε_lt n₀, hy_cl, hn₀⟩

omit [Fintype ι] in
private lemma exists_radon_symm_weights {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hZ : IsOrientedCircuit A Zpos Zneg) :
    ∃ p : ι → ℝ, ∃ γ : J → ℝ,
      p ∈ simplexHull A Zpos ∩ simplexHull A Zneg ∧
      (∀ z ∈ Zpos ∪ Zneg, 0 < γ z) ∧
      ∑ z ∈ Zpos ∪ Zneg, γ z = 1 ∧
      ∑ z ∈ Zpos ∪ Zneg, γ z • A z = p := by
  have hpos_ne := hZ.nonempty_left
  rcases hZ with ⟨hdisj, _, w, hw, hpos, hneg⟩
  have hw_out : ∀ j ∉ Zpos ∪ Zneg, w j = 0 := fun _ hj ↦ apply_eq_zero_of_notMem_union hpos hneg hj
  let S : ℝ := ∑ u ∈ Zpos, w u
  have hS_pos : 0 < S := Finset.sum_pos (fun u hu ↦ (hpos u).mpr hu) hpos_ne
  have hsum_split : ∑ u ∈ Zpos, w u + ∑ v ∈ Zneg, w v = 0 := by
    rw [← Finset.sum_union hdisj,
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hw_out j hj, hw.sum_eq_zero]
  have hvec_split : ∑ u ∈ Zpos, w u • A u + ∑ v ∈ Zneg, w v • A v = 0 := by
    rw [← Finset.sum_union hdisj,
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hw_out j hj],
      hw.sum_smul_eq_zero]
  have hS_neg : ∑ v ∈ Zneg, -w v = S := by rw [Finset.sum_neg_distrib]; linarith
  have hvec_neg : ∑ v ∈ Zneg, (-w v) • A v = ∑ u ∈ Zpos, w u • A u := by
    ext i; have hi := congrFun hvec_split i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    simp_rw [neg_mul, Finset.sum_neg_distrib]; linarith
  let p : ι → ℝ := S⁻¹ • ∑ u ∈ Zpos, w u • A u
  let γ : J → ℝ := fun j ↦ |w j| / (2 * S)
  refine ⟨p, γ, ⟨?_, ?_⟩, fun z hz ↦ ?_, ?_, ?_⟩
  · refine mem_simplexHull_iff.mpr ⟨fun u ↦ w u / S,
      fun u hu ↦ div_nonneg ((hpos u).mpr hu).le hS_pos.le,
      by rw [← Finset.sum_div, div_self hS_pos.ne'], ?_⟩
    simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum]; rfl
  · refine mem_simplexHull_iff.mpr ⟨fun v ↦ -w v / S,
      fun v hv ↦ div_nonneg (neg_nonneg.mpr ((hneg v).mpr hv).le) hS_pos.le,
      by rw [← Finset.sum_div, hS_neg, div_self hS_pos.ne'], ?_⟩
    simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hvec_neg]; rfl
  · exact (Finset.mem_union.mp hz).elim
      (fun hz₁ ↦ div_pos (abs_pos.mpr ((hpos z).mpr hz₁).ne') (by linarith))
      (fun hz₂ ↦ div_pos (abs_pos.mpr ((hneg z).mpr hz₂).ne) (by linarith))
  · rw [Finset.sum_union hdisj]
    have h1 : ∑ u ∈ Zpos, γ u = S / (2 * S) := by
      rw [← Finset.sum_div]
      exact congrArg (· / (2 * S)) (Finset.sum_congr rfl fun u hu ↦ abs_of_pos ((hpos u).mpr hu))
    have h2 : ∑ v ∈ Zneg, γ v = (∑ v ∈ Zneg, -w v) / (2 * S) := by
      rw [← Finset.sum_div]
      exact congrArg (· / (2 * S)) (Finset.sum_congr rfl fun v hv ↦ abs_of_neg ((hneg v).mpr hv))
    rw [h1, h2, hS_neg]; field_simp [hS_pos.ne']; ring
  · rw [Finset.sum_union hdisj]
    have h1 : ∑ u ∈ Zpos, γ u • A u = (2 * S)⁻¹ • ∑ u ∈ Zpos, w u • A u := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        simp [γ, abs_of_pos ((hpos u).mpr hu), div_eq_inv_mul, mul_smul]
    have h2 : ∑ v ∈ Zneg, γ v • A v = (2 * S)⁻¹ • ∑ u ∈ Zpos, w u • A u := by
      rw [← hvec_neg, Finset.smul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by
        simp [γ, abs_of_neg ((hneg v).mpr hv), div_eq_inv_mul, mul_smul]
    rw [h1, h2, ← add_smul]; congr 1; field_simp [hS_pos.ne']; ring

omit [Fintype ι] in
private lemma barycenter_weights (A : J → (ι → ℝ)) {f : Finset J} (hf : f.Nonempty) :
    (∑ j, (if j ∈ f then (f.card : ℝ)⁻¹ else 0)) = 1 ∧
      (∑ j, (if j ∈ f then (f.card : ℝ)⁻¹ else (0 : ℝ)) • A j) =
        (f.card : ℝ)⁻¹ • ∑ j ∈ f, A j ∧
      (f.card : ℝ)⁻¹ • ∑ j ∈ f, A j ∈ simplexHull A f := by
  have hpos : (0 : ℝ) < (f.card : ℝ) := Nat.cast_pos.mpr hf.card_pos
  have hsum : (∑ j, (if j ∈ f then (f.card : ℝ)⁻¹ else 0)) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ f) fun j _ hj ↦ ite_eq_right hj,
      Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hpos.ne']
  have hvec : (∑ j, (if j ∈ f then (f.card : ℝ)⁻¹ else (0 : ℝ)) • A j) =
      (f.card : ℝ)⁻¹ • ∑ j ∈ f, A j := by
    rw [← Finset.sum_subset (Finset.subset_univ f) fun j _ hj ↦ by simp [hj], Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  refine ⟨hsum, hvec, mem_simplexHull_iff_fintype.mpr ⟨_, fun j ↦ ?_,
    fun j hj ↦ ite_eq_right hj, hsum, hvec⟩⟩
  by_cases hj : j ∈ f <;> simp [hj, hpos.le]

omit [Fintype J] [Fintype ι] in
private lemma exists_perturbed_radon_mem {A : J → (ι → ℝ)} {Z η_τ : Finset J}
    {p r : ι → ℝ} {γ : J → ℝ} {u₀ : J} {ε₀ : ℝ}
    (hu₀Z : u₀ ∈ Z) (her_ne : (Z.erase u₀).Nonempty) (hdisj_ηZ : Disjoint Z η_τ)
    (hγ_pos : ∀ z ∈ Z, 0 < γ z) (hγ1 : ∑ z ∈ Z, γ z = 1) (hγ_vec : ∑ z ∈ Z, γ z • A z = p)
    (hε₀_pos : 0 < ε₀)
    (hq_mem : (1 - ε₀) • (((Z.erase u₀).card : ℝ)⁻¹ • ∑ z ∈ Z.erase u₀, A z) + ε₀ • r ∈
      simplexHull A (Z.erase u₀ ∪ η_τ)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ (1 - θ) • p + θ • r ∈ simplexHull A (Z ∪ η_τ) := by
  have hm_pos : (0 : ℝ) < ((Z.erase u₀).card : ℝ) := Nat.cast_pos.mpr her_ne.card_pos
  let y : ι → ℝ := ((Z.erase u₀).card : ℝ)⁻¹ • ∑ z ∈ Z.erase u₀, A z
  rcases mem_simplexHull_iff.mp hq_mem with ⟨κ, hκ0, hκ1, hκ_vec⟩
  rw [Finset.sum_union (hdisj_ηZ.mono_left (Finset.erase_subset u₀ Z))] at hκ1 hκ_vec
  let b : J → ℝ := fun z ↦ if z = u₀ then 0 else κ z - (1 - ε₀) * ((Z.erase u₀).card : ℝ)⁻¹
  have hb_sum : ∑ z ∈ Z, b z + ∑ j ∈ η_τ, κ j = ε₀ := by
    rw [← Finset.add_sum_erase Z b hu₀Z]
    have hb_er : ∑ z ∈ Z.erase u₀, b z = ∑ z ∈ Z.erase u₀, κ z - (1 - ε₀) := by
      rw [Finset.sum_congr rfl fun z hz ↦ ite_eq_right (Finset.ne_of_mem_erase hz),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_comm ((Z.erase u₀).card : ℝ), mul_assoc, inv_mul_cancel₀ hm_pos.ne', mul_one]
    simp only [b, ↓reduceIte, zero_add, hb_er]; linarith
  have hb_vec : ∑ z ∈ Z, b z • A z + ∑ j ∈ η_τ, κ j • A j = ε₀ • r := by
    rw [← Finset.add_sum_erase Z (fun z ↦ b z • A z) hu₀Z]
    have hb_er : ∑ z ∈ Z.erase u₀, b z • A z = ∑ z ∈ Z.erase u₀, κ z • A z - (1 - ε₀) • y := by
      have hs : ∑ z ∈ Z.erase u₀, b z • A z =
          ∑ z ∈ Z.erase u₀, (κ z - (1 - ε₀) * ((Z.erase u₀).card : ℝ)⁻¹) • A z :=
        Finset.sum_congr rfl fun z hz ↦ by simp [b, Finset.ne_of_mem_erase hz]
      rw [hs]; ext i; simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    simp only [b, ↓reduceIte, zero_smul, zero_add, hb_er]
    ext i; have hi := congrFun hκ_vec i
    simp only [y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hi ⊢; linarith
  have hZ_ne : Z.Nonempty := ⟨u₀, hu₀Z⟩
  let γ_min : ℝ := (Z.image γ).min' (hZ_ne.image γ)
  have hγ_min_pos : 0 < γ_min := by
    obtain ⟨z, hz, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem (Z.image γ) (hZ_ne.image γ))
    change 0 < (Z.image γ).min' (hZ_ne.image γ); rw [← hmin]; exact hγ_pos z hz
  let B : ℝ := 1 + ∑ z ∈ Z, |b z - ε₀ * γ z|
  have hB_pos : 0 < B := by
    linarith [Finset.sum_nonneg (s := Z) fun z _ ↦ abs_nonneg (b z - ε₀ * γ z)]
  let δ : ℝ := min (1 / (2 * ε₀)) (γ_min / (2 * B))
  have hδ_pos : 0 < δ := lt_min (div_pos one_pos (by linarith)) (div_pos hγ_min_pos (by linarith))
  have hδε_lt : δ * ε₀ < 1 := by
    have hle := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * ε₀)) (γ_min / (2 * B))) hε₀_pos.le
    have heq : (1 / (2 * ε₀)) * ε₀ = 1 / 2 := by field_simp [hε₀_pos.ne']
    linarith
  refine ⟨δ * ε₀, mul_pos hδ_pos hε₀_pos, hδε_lt, ?_⟩
  let ξ : J → ℝ := fun j ↦ if j ∈ Z then (1 - δ * ε₀) * γ j + δ * b j else δ * κ j
  refine mem_simplexHull_iff.mpr ⟨ξ, fun j hj ↦ ?_, ?_, ?_⟩
  · rcases Finset.mem_union.mp hj with hjZ | hjη
    · simp only [ξ, hjZ, ↓reduceIte]
      have hγ_ge : γ_min ≤ γ j := Finset.min'_le _ _ (Finset.mem_image_of_mem γ hjZ)
      have habs_lt : |b j - ε₀ * γ j| < B := by
        have hle := Finset.single_le_sum (f := fun z ↦ |b z - ε₀ * γ z|)
          (fun _ _ ↦ abs_nonneg _) hjZ
        linarith
      have hprod_le : δ * |b j - ε₀ * γ j| ≤ (γ_min / (2 * B)) * B :=
        mul_le_mul (min_le_right _ _) habs_lt.le (abs_nonneg _)
          (div_nonneg hγ_min_pos.le (by linarith))
      have hcancel : (γ_min / (2 * B)) * B = γ_min / 2 := by field_simp [hB_pos.ne']
      have hlow : -(δ * |b j - ε₀ * γ j|) ≤ δ * (b j - ε₀ * γ j) := by
        nlinarith [neg_abs_le (b j - ε₀ * γ j)]
      linarith
    · simp only [ξ, Finset.disjoint_right.mp hdisj_ηZ hjη, ↓reduceIte]
      exact mul_nonneg hδ_pos.le (hκ0 j (Finset.mem_union_right _ hjη))
  · rw [Finset.sum_union hdisj_ηZ,
      Finset.sum_congr rfl fun z hz ↦ ite_eq_left hz, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum,
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.disjoint_right.mp hdisj_ηZ hj),
      ← Finset.mul_sum, hγ1]
    nlinarith [hb_sum]
  · rw [Finset.sum_union hdisj_ηZ]
    have hv₁ : ∑ z ∈ Z, ξ z • A z = (1 - δ * ε₀) • p + δ • ∑ z ∈ Z, b z • A z := by
      have hs : ∑ z ∈ Z, ξ z • A z = ∑ z ∈ Z, ((1 - δ * ε₀) * γ z + δ * b z) • A z :=
        Finset.sum_congr rfl fun z hz ↦ by simp [ξ, hz]
      rw [hs]; simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]; rw [hγ_vec]
    have hv₂ : ∑ j ∈ η_τ, ξ j • A j = δ • ∑ j ∈ η_τ, κ j • A j := by
      have hs : ∑ j ∈ η_τ, ξ j • A j = ∑ j ∈ η_τ, (δ * κ j) • A j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [ξ, Finset.disjoint_right.mp hdisj_ηZ hj]
      rw [hs]; simp_rw [mul_smul, ← Finset.smul_sum]
    rw [hv₁, hv₂, add_assoc, ← smul_add, hb_vec, smul_smul]

/-- **Radon Perturbation Exclusion Lemma**: if `SupportsFlip A T Zpos Zneg` and a simplex `s₂ ∈ T`
contains `simplexHull A Zpos ∩ simplexHull A Zneg` in `simplexHull A s₂`, then `s₂` belongs to the
positive-side join subcomplex. -/
theorem mem_join_of_radon_mem_simplexHull {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg s₂ : Finset J} (h : SupportsFlip A T Zpos Zneg) (hs₂T : s₂ ∈ T)
    (hsub : simplexHull A Zpos ∩ simplexHull A Zneg ⊆ simplexHull A s₂) :
    s₂ ∈ join (circuitTriangulation (Zpos ∪ Zneg) Zpos) (flipMaxLink T (Zpos ∪ Zneg) Zpos) := by
  let Z : Finset J := Zpos ∪ Zneg
  let L : Finset (Finset J) := flipMaxLink T Z Zpos
  have hT := h.isTriangulation
  have hZ := h.isOrientedCircuit
  have hs₂ : IsFullSimplex A s₂ := hT.isFullSimplex hs₂T
  obtain ⟨p, γ, hp_inter, hγ_pos, hγ1, hγ_vec⟩ := exists_radon_symm_weights hZ
  have hp_s₂ : p ∈ simplexHull A s₂ := hsub hp_inter
  obtain ⟨u₀, hu₀⟩ := hZ.nonempty_left
  have hu₀Z : u₀ ∈ Z := Finset.mem_union_left Zneg hu₀
  have her_ne : (Z.erase u₀).Nonempty := Finset.card_pos.mp (by
    have hc := Finset.card_erase_of_mem hu₀Z
    have h2 : 2 ≤ Z.card := hZ.isCircuit_union.two_le_card; omega)
  have hm_pos : (0 : ℝ) < ((Z.erase u₀).card : ℝ) := Nat.cast_pos.mpr her_ne.card_pos
  have hs₂_card_pos : (0 : ℝ) < (s₂.card : ℝ) := Nat.cast_pos.mpr hs₂.nonempty.card_pos
  obtain ⟨hwy_sum, hwy_vec, hy_hull⟩ := barycenter_weights A her_ne
  obtain ⟨hwr_sum, hwr_vec, hr_hull⟩ := barycenter_weights A hs₂.nonempty
  obtain ⟨τ, hτT, ε₀, hε₀_pos, _, hy_τ, hq_τ⟩ := exists_mem_triangulation_limit_and_point hT
    (simplexHull_subset_configHull A _ hy_hull) (simplexHull_subset_configHull A _ hr_hull)
  obtain ⟨η₀, hη₀⟩ := h.flipMaxLink_nonempty
  let σ₀ : Finset J := Z.erase u₀ ∪ η₀
  have hσ₀T : σ₀ ∈ T := join_circuitTriangulation_subset h
    (mem_join.mpr ⟨Z.erase u₀, mem_circuitTriangulation.mpr ⟨u₀, hu₀, rfl⟩, η₀, hη₀, rfl⟩)
  have hy_inter : ((Z.erase u₀).card : ℝ)⁻¹ • ∑ z ∈ Z.erase u₀, A z ∈ simplexHull A (σ₀ ∩ τ) := by
    rw [← hT.simplexHull_inter hσ₀T hτT]
    exact ⟨simplexHull_mono A Finset.subset_union_left hy_hull, hy_τ⟩
  have her_sub_τ : Z.erase u₀ ⊆ τ := (subset_of_pos_weights_mem_simplexHull
    (hT.isFullSimplex hσ₀T).affineIndependent Finset.subset_union_left Finset.inter_subset_left
    (fun j hj ↦ by simp [hj, hm_pos]) (fun j hj ↦ ite_eq_right hj) hwy_sum
    (hwy_vec.symm ▸ hy_inter)).trans Finset.inter_subset_right
  let η_τ : Finset J := τ \ Z.erase u₀
  have hη_τL : η_τ ∈ L := by
    change η_τ ∈ flipMaxLink T (Zpos ∪ Zneg) Zpos
    rw [← h.maxLink_erase_eq hu₀]; exact mem_maxLink.mpr ⟨τ, hτT, her_sub_τ, rfl⟩
  have hdisj_ηZ : Disjoint Z η_τ := (disjoint_of_mem_flipMaxLink h hη_τL).symm
  have hτ_eq : τ = Z.erase u₀ ∪ η_τ := (Finset.union_sdiff_of_subset her_sub_τ).symm
  obtain ⟨θ, hθ_pos, hθ_lt, hp_star_Zη⟩ := exists_perturbed_radon_mem hu₀Z her_ne hdisj_ηZ
    hγ_pos hγ1 hγ_vec hε₀_pos (hτ_eq ▸ hq_τ)
  rw [← biUnion_simplexHull_erase_union_left hZ η_τ] at hp_star_Zη
  rcases Set.mem_iUnion₂.mp hp_star_Zη with ⟨u_star, hu_star, hp_star_τ⟩
  let τ_star : Finset J := Z.erase u_star ∪ η_τ
  have hτ_star_Spos : τ_star ∈ join (circuitTriangulation Z Zpos) L :=
    mem_join.mpr ⟨Z.erase u_star, mem_circuitTriangulation.mpr ⟨u_star, hu_star, rfl⟩,
      η_τ, hη_τL, rfl⟩
  have hτ_starT : τ_star ∈ T := join_circuitTriangulation_subset h hτ_star_Spos
  rcases mem_simplexHull_iff_fintype.mp hp_s₂ with ⟨π_w, hπ0, hπ_out, hπ1, hπ_vec⟩
  let ψ : J → ℝ := fun j ↦ (1 - θ) * π_w j + θ * (if j ∈ s₂ then (s₂.card : ℝ)⁻¹ else 0)
  have hψ_pos : ∀ j ∈ s₂, 0 < ψ j := fun j hj ↦ by
    simp only [ψ, hj, ↓reduceIte]
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - θ) (hπ0 j),
      mul_pos hθ_pos (inv_pos.mpr hs₂_card_pos)]
  have hψ_out : ∀ j ∉ s₂, ψ j = 0 := fun j hj ↦ by simp [ψ, hπ_out j hj, hj]
  have hψ_sum : ∑ j, ψ j = 1 := by
    simp only [ψ, Finset.sum_add_distrib, ← Finset.mul_sum, hπ1, hwr_sum]; ring
  have hψ_vec : ∑ j, ψ j • A j = (1 - θ) • p + θ • ((s₂.card : ℝ)⁻¹ • ∑ j ∈ s₂, A j) := by
    simp_rw [ψ, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hπ_vec, hwr_vec]
  have hp_star_inter :
      (1 - θ) • p + θ • ((s₂.card : ℝ)⁻¹ • ∑ j ∈ s₂, A j) ∈ simplexHull A (s₂ ∩ τ_star) := by
    rw [← hT.simplexHull_inter hs₂T hτ_starT]
    exact ⟨(convex_simplexHull A s₂) hp_s₂ hr_hull (by linarith) hθ_pos.le (by ring), hp_star_τ⟩
  have hs₂_sub : s₂ ⊆ τ_star := (subset_of_pos_weights_mem_simplexHull hs₂.affineIndependent
    Finset.Subset.rfl Finset.inter_subset_left hψ_pos hψ_out hψ_sum
    (hψ_vec.symm ▸ hp_star_inter)).trans Finset.inter_subset_right
  exact Finset.eq_of_subset_of_card_le hs₂_sub
    (by rw [hs₂.card_eq, (hT.isFullSimplex hτ_starT).card_eq]) ▸ hτ_star_Spos

/-- When `SupportsFlip A T Zpos Zneg`, no simplex in `T` contains `Zpos`. -/
theorem not_zpos_subset_of_supportsFlip {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg s : Finset J} (h : SupportsFlip A T Zpos Zneg) (hsT : s ∈ T) :
    ¬ (Zpos ⊆ s) := by
  intro hsub
  have hmem := mem_join_of_radon_mem_simplexHull h hsT
    (Set.inter_subset_left.trans (simplexHull_mono A hsub))
  rcases mem_join.mp hmem with ⟨a, ha, η, hη, rfl⟩
  rcases mem_circuitTriangulation.mp ha with ⟨u, hu, rfl⟩
  exact (Finset.mem_union.mp (hsub hu)).elim (Finset.notMem_erase u _) fun hηu ↦
    Finset.disjoint_left.mp (disjoint_of_mem_flipMaxLink h hη) hηu (Finset.mem_union_left Zneg hu)

/-- Disjointness of `T` from the negative-side join subcomplex under `SupportsFlip`. -/
theorem disjoint_join_circuitTriangulation_neg {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    Disjoint T (join (circuitTriangulation (Zpos ∪ Zneg) Zneg)
      (flipMaxLink T (Zpos ∪ Zneg) Zpos)) := by
  rw [Finset.disjoint_left]
  intro s hsT hs_neg
  rcases mem_join.mp hs_neg with ⟨a, ha, η, _, rfl⟩
  rcases mem_circuitTriangulation.mp ha with ⟨z₂, hz₂, rfl⟩
  exact not_zpos_subset_of_supportsFlip h hsT fun u hu ↦
    Finset.mem_union_left η (Finset.mem_erase.mpr
      ⟨fun heq ↦ Finset.disjoint_left.mp h.isOrientedCircuit.disjoint hu (heq ▸ hz₂),
        Finset.mem_union_left Zneg hu⟩)

/-- Disjointness of `T \ Spos` from the negative-side join subcomplex `Sneg`. -/
theorem disjoint_sdiff_join_circuitTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    Disjoint (T \ join (circuitTriangulation (Zpos ∪ Zneg) Zpos)
        (flipMaxLink T (Zpos ∪ Zneg) Zpos))
      (join (circuitTriangulation (Zpos ∪ Zneg) Zneg)
        (flipMaxLink T (Zpos ∪ Zneg) Zpos)) :=
  (disjoint_join_circuitTriangulation_neg h).mono_left Finset.sdiff_subset

/-- No surviving simplex in `T \ Spos` contains `Zneg`. -/
theorem not_zneg_subset_of_mem_sdiff {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg s : Finset J} (h : SupportsFlip A T Zpos Zneg)
    (hs : s ∈ T \ join (circuitTriangulation (Zpos ∪ Zneg) Zpos)
      (flipMaxLink T (Zpos ∪ Zneg) Zpos)) : ¬ (Zneg ⊆ s) := by
  rcases Finset.mem_sdiff.mp hs with ⟨hsT, hs_not_Spos⟩
  exact fun hsub ↦ hs_not_Spos (mem_join_of_radon_mem_simplexHull h hsT
    (Set.inter_subset_right.trans (simplexHull_mono A hsub)))

private lemma exists_spos_elim_of_mem_sneg {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg s : Finset J} (h : SupportsFlip A T Zpos Zneg)
    (hs : s ∈ join (circuitTriangulation (Zpos ∪ Zneg) Zneg) (flipMaxLink T (Zpos ∪ Zneg) Zpos))
    {w α : J → ℝ} (hw : IsAffineDepVec A w) (hpos : ∀ j, 0 < w j ↔ j ∈ Zpos)
    (hneg : ∀ j, w j < 0 ↔ j ∈ Zneg) (hα0 : ∀ j, 0 ≤ α j) (hαs : ∀ j ∉ s, α j = 0)
    (hα1 : ∑ j, α j = 1) :
    ∃ z ∈ Zneg, ∃ σ ∈ T, ∃ t : ℝ, 0 ≤ t ∧ α z = 0 ∧
      (∀ j, 0 ≤ (α - t • w) j) ∧ (∀ j ∉ σ, (α - t • w) j = 0) ∧
      ∑ j, (α - t • w) j = 1 ∧ ∑ j, (α - t • w) j • A j = ∑ j, α j • A j := by
  rcases mem_join.mp hs with ⟨a, ha, η, hη, rfl⟩
  rcases mem_circuitTriangulation.mp ha with ⟨z, hz, rfl⟩
  obtain ⟨u, hu, t, ht0, h0, hout, h1, hvec⟩ := exists_radon_elim h.isOrientedCircuit.nonempty_left
    hw hpos hneg hα0 (fun j hj ↦ hαs j fun hm ↦ hj
      (Finset.union_subset_union_left (Finset.erase_subset z _) hm)) hα1
  have hz_not : z ∉ (Zpos ∪ Zneg).erase z ∪ η := Finset.notMem_union.mpr
    ⟨Finset.notMem_erase z _, fun hm ↦ Finset.disjoint_left.mp (disjoint_of_mem_flipMaxLink h hη)
      hm (Finset.mem_union_right Zpos hz)⟩
  exact ⟨z, hz, (Zpos ∪ Zneg).erase u ∪ η, join_circuitTriangulation_subset h
    (mem_join.mpr ⟨_, mem_circuitTriangulation.mpr ⟨u, hu, rfl⟩, η, hη, rfl⟩),
    t, ht0, hαs z hz_not, h0, hout, h1, hvec⟩

/-- **Validity of Bistellar Flips**: if `SupportsFlip A T Zpos Zneg`, then
`flipTriangulation T Zpos Zneg` is a triangulation of `A`. -/
theorem isTriangulation_flipTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    IsTriangulation A (flipTriangulation T Zpos Zneg) := by
  let Z : Finset J := Zpos ∪ Zneg
  let L : Finset (Finset J) := flipMaxLink T Z Zpos
  let Spos : Finset (Finset J) := join (circuitTriangulation Z Zpos) L
  let Sneg : Finset (Finset J) := join (circuitTriangulation Z Zneg) L
  have hT := h.isTriangulation
  rcases h.isOrientedCircuit with ⟨_, _, w, hw, hpos, hneg⟩
  rw [isTriangulation_iff]
  refine ⟨fun s hs ↦ ?_, biUnion_simplexHull_flipTriangulation h, ?_⟩
  · rw [flipTriangulation_def, Finset.mem_union] at hs
    exact hs.elim (fun hd ↦ hT.isFullSimplex (Finset.mem_sdiff.mp hd).1)
      (isFullSimplex_of_mem_join_neg h)
  · have hinter_nn : ∀ s₁ ∈ Sneg, ∀ s₂ ∈ Sneg,
        simplexHull A s₁ ∩ simplexHull A s₂ ⊆ simplexHull A (s₁ ∩ s₂) := by
      intro s₁ hs₁ s₂ hs₂ x ⟨hx₁, hx₂⟩
      rcases mem_simplexHull_iff_fintype.mp hx₁ with ⟨α, hα0, hαs, hα1, rfl⟩
      rcases mem_simplexHull_iff_fintype.mp hx₂ with ⟨β, hβ0, hβs, hβ1, hβeq⟩
      obtain ⟨z₁, hz₁, σ₁, hσ₁T, t₁, _, hαz₁, hα'0, hα's, hα'1, hα'eq⟩ :=
        exists_spos_elim_of_mem_sneg h hs₁ hw hpos hneg hα0 hαs hα1
      obtain ⟨z₂, hz₂, σ₂, hσ₂T, t₂, _, hβz₂, hβ'0, hβ's, hβ'1, hβ'eq⟩ :=
        exists_spos_elim_of_mem_sneg h hs₂ hw hpos hneg hβ0 hβs hβ1
      have hα'β' := eq_of_convex_comb_of_isTriangulation hT hσ₁T hσ₂T hα'0 hα's hα'1
        hβ'0 hβ's hβ'1 (hα'eq.trans (hβeq.symm.trans hβ'eq.symm))
      have hev₁ := congrFun hα'β' z₁
      have hev₂ := congrFun hα'β' z₂
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hαz₁, hβz₂] at hev₁ hev₂
      have ht_le : t₂ ≤ t₁ := by nlinarith [(hneg z₁).mpr hz₁, hβ0 z₁]
      have ht_ge : t₁ ≤ t₂ := by nlinarith [(hneg z₂).mpr hz₂, hα0 z₂]
      have hαβ : α = β := funext fun j ↦ by
        have hj := congrFun hα'β' j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, le_antisymm ht_ge ht_le] at hj
        linarith
      refine mem_simplexHull_iff_fintype.mpr ⟨α, hα0, fun j hj ↦ ?_, hα1, rfl⟩
      exact (not_and_or.mp (mt Finset.mem_inter.mpr hj)).elim
        (hαs j) (fun hj₂ ↦ hαβ.symm ▸ hβs j hj₂)
    have hinter_nd : ∀ s₁ ∈ Sneg, ∀ s₂ ∈ T \ Spos,
        simplexHull A s₁ ∩ simplexHull A s₂ ⊆ simplexHull A (s₁ ∩ s₂) := by
      intro s₁ hs₁ s₂ hs₂ x ⟨hx₁, hx₂⟩
      rcases mem_simplexHull_iff_fintype.mp hx₁ with ⟨α, hα0, hαs, hα1, rfl⟩
      rcases mem_simplexHull_iff_fintype.mp hx₂ with ⟨β, hβ0, hβs, hβ1, hβeq⟩
      obtain ⟨_, _, σ₁, hσ₁T, t, ht0, _, hα'0, hα's, hα'1, hα'eq⟩ :=
        exists_spos_elim_of_mem_sneg h hs₁ hw hpos hneg hα0 hαs hα1
      have hα'β := eq_of_convex_comb_of_isTriangulation hT hσ₁T (Finset.mem_sdiff.mp hs₂).1
        hα'0 hα's hα'1 hβ0 hβs hβ1 (hα'eq.trans hβeq.symm)
      have ht_zero : t = 0 := by
        by_contra ht_ne
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_ne)
        refine not_zneg_subset_of_mem_sdiff h hs₂ fun v hv ↦ ?_
        by_contra hvs₂
        have hev := congrFun hα'β v
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hβs v hvs₂] at hev
        nlinarith [(hneg v).mpr hv, hα0 v]
      rw [ht_zero, zero_smul, sub_zero] at hα'β
      refine mem_simplexHull_iff_fintype.mpr ⟨α, hα0, fun j hj ↦ ?_, hα1, rfl⟩
      exact (not_and_or.mp (mt Finset.mem_inter.mpr hj)).elim
        (hαs j) (fun hj₂ ↦ hα'β.symm ▸ hβs j hj₂)
    intro s₁ hs₁ s₂ hs₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (simplexHull_mono A Finset.inter_subset_left)
        (simplexHull_mono A Finset.inter_subset_right))
    rw [flipTriangulation_def, Finset.mem_union] at hs₁ hs₂
    rcases hs₁ with hd₁ | hn₁ <;> rcases hs₂ with hd₂ | hn₂
    · rw [hT.simplexHull_inter (Finset.mem_sdiff.mp hd₁).1 (Finset.mem_sdiff.mp hd₂).1]
    · rw [Set.inter_comm, Finset.inter_comm]; exact hinter_nd s₂ hn₂ s₁ hd₁
    · exact hinter_nd s₁ hn₁ s₂ hd₂
    · exact hinter_nn s₁ hn₁ s₂ hn₂

private lemma maxLink_flipTriangulation_erase {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) {z : J} (hz : z ∈ Zneg) :
    maxLink (flipTriangulation T Zpos Zneg) ((Zpos ∪ Zneg).erase z) =
      flipMaxLink T (Zpos ∪ Zneg) Zpos := by
  let Z : Finset J := Zpos ∪ Zneg
  ext η; simp only [mem_maxLink]
  constructor
  · rintro ⟨s, hs_flip, hsub, rfl⟩
    rw [flipTriangulation_def, Finset.mem_union] at hs_flip
    rcases hs_flip with hs_diff | hs_neg
    · exfalso
      exact not_zpos_subset_of_supportsFlip h (Finset.mem_sdiff.mp hs_diff).1 fun u hu ↦
        hsub (Finset.mem_erase.mpr
          ⟨fun heq ↦ Finset.disjoint_left.mp h.isOrientedCircuit.disjoint hu (heq ▸ hz),
            Finset.mem_union_left Zneg hu⟩)
    · rcases mem_join.mp hs_neg with ⟨a, ha, η', hη', rfl⟩
      rcases mem_circuitTriangulation.mp ha with ⟨z', hz', rfl⟩
      have hdisj_η' : Disjoint η' Z := disjoint_of_mem_flipMaxLink h hη'
      have hz'_eq : z' = z := by
        by_contra hne
        exact (Finset.mem_union.mp (hsub (Finset.mem_erase.mpr
          ⟨hne, Finset.mem_union_right Zpos hz'⟩))).elim (Finset.notMem_erase z' Z) fun hη'z ↦
            Finset.disjoint_left.mp hdisj_η' hη'z (Finset.mem_union_right Zpos hz')
      rw [hz'_eq,
        Finset.union_sdiff_cancel_left (hdisj_η'.symm.mono_left (Finset.erase_subset z Z))]
      exact hη'
  · intro hη
    have hdisj_η : Disjoint η Z := disjoint_of_mem_flipMaxLink h hη
    refine ⟨Z.erase z ∪ η, ?_, Finset.subset_union_left,
      Finset.union_sdiff_cancel_left (hdisj_η.symm.mono_left (Finset.erase_subset z Z))⟩
    rw [flipTriangulation_def]
    exact Finset.mem_union_right _
      (mem_join.mpr ⟨Z.erase z, mem_circuitTriangulation.mpr ⟨z, hz, rfl⟩, η, hη, rfl⟩)

/-- **Flip Maximal-Link Invariance**: performing a bistellar flip preserves the flip maximal link on
the reversed oriented circuit `(Zneg, Zpos)`. -/
theorem flipMaxLink_flipTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    flipMaxLink (flipTriangulation T Zpos Zneg) (Zneg ∪ Zpos) Zneg =
      flipMaxLink T (Zpos ∪ Zneg) Zpos := by
  obtain ⟨z₀, hz₀⟩ := h.isOrientedCircuit.nonempty_right
  ext η; rw [mem_flipMaxLink]
  exact ⟨fun ⟨z, hz, hη⟩ ↦ by
      rw [Finset.union_comm Zneg Zpos, maxLink_flipTriangulation_erase h hz] at hη; exact hη,
    fun hη ↦ ⟨z₀, hz₀, by
      rw [Finset.union_comm Zneg Zpos, maxLink_flipTriangulation_erase h hz₀]; exact hη⟩⟩

/-- **Reverse Flip Support**: if `SupportsFlip A T Zpos Zneg`, then `flipTriangulation T Zpos Zneg`
supports the reverse bistellar flip on `(Zneg, Zpos)`. -/
theorem supportsFlip_flipTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    SupportsFlip A (flipTriangulation T Zpos Zneg) Zneg Zpos := by
  rw [supportsFlip_iff_maxLink (isTriangulation_flipTriangulation h) h.isOrientedCircuit.symm,
    flipMaxLink_flipTriangulation h]
  refine ⟨h.flipMaxLink_nonempty, fun z hz ↦ ?_⟩
  rw [Finset.union_comm Zneg Zpos, maxLink_flipTriangulation_erase h hz]

/-- **Involutivity of Bistellar Flips**: flipping `(Zpos, Zneg)` followed by `(Zneg, Zpos)` recovers
the original triangulation `T`. -/
theorem flipTriangulation_flipTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    flipTriangulation (flipTriangulation T Zpos Zneg) Zneg Zpos = T := by
  rw [flipTriangulation_def, flipMaxLink_flipTriangulation h, Finset.union_comm Zneg Zpos,
    flipTriangulation_def,
    Finset.union_sdiff_cancel_right (disjoint_sdiff_join_circuitTriangulation h),
    Finset.sdiff_union_of_subset (join_circuitTriangulation_subset h)]

/-- Any valid bistellar flip produces a triangulation distinct from `T`. -/
theorem flipTriangulation_ne {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    flipTriangulation T Zpos Zneg ≠ T := by
  obtain ⟨z₂, hz₂⟩ := h.isOrientedCircuit.nonempty_right
  obtain ⟨η, hη⟩ := h.flipMaxLink_nonempty
  have hs_neg : (Zpos ∪ Zneg).erase z₂ ∪ η ∈
      join (circuitTriangulation (Zpos ∪ Zneg) Zneg) (flipMaxLink T (Zpos ∪ Zneg) Zpos) :=
    mem_join.mpr ⟨_, mem_circuitTriangulation.mpr ⟨z₂, hz₂, rfl⟩, η, hη, rfl⟩
  have hs_flip : (Zpos ∪ Zneg).erase z₂ ∪ η ∈ flipTriangulation T Zpos Zneg := by
    rw [flipTriangulation_def]; exact Finset.mem_union_right _ hs_neg
  exact fun heq ↦ Finset.disjoint_right.mp (disjoint_join_circuitTriangulation_neg h) hs_neg
    (heq ▸ hs_flip)

private lemma card_join_circuitTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg side : Finset J} (h : SupportsFlip A T Zpos Zneg) (hside : side ⊆ Zpos ∪ Zneg) :
    (join (circuitTriangulation (Zpos ∪ Zneg) side)
      (flipMaxLink T (Zpos ∪ Zneg) Zpos)).card =
        side.card * (flipMaxLink T (Zpos ∪ Zneg) Zpos).card := by
  let Z : Finset J := Zpos ∪ Zneg
  let L : Finset (Finset J) := flipMaxLink T Z Zpos
  let f : J × Finset J → Finset J := fun p ↦ Z.erase p.1 ∪ p.2
  have himg : join (circuitTriangulation Z side) L = (side ×ˢ L).image f := by
    ext σ; simp only [mem_join, mem_circuitTriangulation, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, η, hη, rfl⟩; exact ⟨(z, η), ⟨hz, hη⟩, rfl⟩
    · rintro ⟨⟨z, η⟩, ⟨hz, hη⟩, rfl⟩; exact ⟨Z.erase z, ⟨z, hz, rfl⟩, η, hη, rfl⟩
  have hinj : Set.InjOn f ((side ×ˢ L : Finset (J × Finset J)) : Set (J × Finset J)) := by
    rintro ⟨z₁, η₁⟩ hp₁ ⟨z₂, η₂⟩ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨hz₁, hη₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hz₂, hη₂⟩
    dsimp [f] at heq
    have hd₁ : Disjoint η₁ Z := disjoint_of_mem_flipMaxLink h hη₁
    have hd₂ : Disjoint η₂ Z := disjoint_of_mem_flipMaxLink h hη₂
    have her_inter : ∀ {z : J} {η : Finset J}, Disjoint η Z → (Z.erase z ∪ η) ∩ Z = Z.erase z :=
      fun hd ↦ Finset.ext fun x ↦ by
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_erase]
        exact ⟨fun ⟨hor, hxZ⟩ ↦ hor.elim id fun hxη ↦ (Finset.disjoint_left.mp hd hxη hxZ).elim,
          fun hx ↦ ⟨Or.inl hx, hx.2⟩⟩
    have her_sdiff : ∀ {z : J} {η : Finset J}, Disjoint η Z → (Z.erase z ∪ η) \ Z = η :=
      fun hd ↦ Finset.ext fun x ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]
        exact ⟨fun ⟨hor, hxZ⟩ ↦ hor.elim (fun h ↦ (hxZ h.2).elim) id,
          fun hxη ↦ ⟨Or.inr hxη, fun hxZ ↦ Finset.disjoint_left.mp hd hxη hxZ⟩⟩
    exact Prod.ext (erase_injOn Z (hside hz₁) (hside hz₂)
      (by dsimp; rw [← her_inter hd₁, heq, her_inter hd₂]))
      (by rw [← her_sdiff hd₁, heq, her_sdiff hd₂])
  rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Bound `|Zpos| * |flipMaxLink T (Zpos ∪ Zneg) Zpos| ≤ |T|` under `SupportsFlip A T Zpos Zneg`. -/
theorem mul_card_flipMaxLink_le_card {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    Zpos.card * (flipMaxLink T (Zpos ∪ Zneg) Zpos).card ≤ T.card := by
  rw [← card_join_circuitTriangulation h Finset.subset_union_left]
  exact Finset.card_le_card (join_circuitTriangulation_subset h)

/-- **Simplex-Count Formula for Bistellar Flips**: performing a bistellar flip removes
`|Zpos| * |L|` simplices and inserts `|Zneg| * |L|` simplices, where
`L = flipMaxLink T (Zpos ∪ Zneg) Zpos`. -/
theorem card_flipTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) :
    (flipTriangulation T Zpos Zneg).card +
      Zpos.card * (flipMaxLink T (Zpos ∪ Zneg) Zpos).card =
        T.card + Zneg.card * (flipMaxLink T (Zpos ∪ Zneg) Zpos).card := by
  let Spos := join (circuitTriangulation (Zpos ∪ Zneg) Zpos) (flipMaxLink T (Zpos ∪ Zneg) Zpos)
  let Sneg := join (circuitTriangulation (Zpos ∪ Zneg) Zneg) (flipMaxLink T (Zpos ∪ Zneg) Zpos)
  have hc_pos : Spos.card = Zpos.card * (flipMaxLink T (Zpos ∪ Zneg) Zpos).card :=
    card_join_circuitTriangulation h Finset.subset_union_left
  have hc_neg : Sneg.card = Zneg.card * (flipMaxLink T (Zpos ∪ Zneg) Zpos).card :=
    card_join_circuitTriangulation h Finset.subset_union_right
  have hc_flip : (flipTriangulation T Zpos Zneg).card = (T \ Spos).card + Sneg.card := by
    rw [flipTriangulation_def]
    exact Finset.card_union_of_disjoint (disjoint_sdiff_join_circuitTriangulation h)
  have hc_sdiff : (T \ Spos).card + Spos.card = T.card :=
    Finset.card_sdiff_add_card_eq_card (join_circuitTriangulation_subset h)
  omega

/-- A balanced bistellar flip (`Zpos.card = Zneg.card`) preserves the number of simplices in `T`. -/
theorem card_flipTriangulation_eq_of_card_eq {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} (h : SupportsFlip A T Zpos Zneg) (hcard : Zpos.card = Zneg.card) :
    (flipTriangulation T Zpos Zneg).card = T.card := by
  have hc := card_flipTriangulation h; rw [hcard] at hc; omega

end FlipSupport

/-! ### 4. Index Permutations, Relabeling Equivariance, and Flip Transport -/

section ConfigPerm
variable {J ι : Type*}

@[simp]
lemma configHull_comp_symm (A : J → (ι → ℝ)) (π : Equiv.Perm J) :
    configHull (A ∘ π.symm) = configHull A := by
  rw [configHull_def, configHull_def, π.symm.surjective.range_comp A]

lemma isFullDim_comp_symm {A : J → (ι → ℝ)} (π : Equiv.Perm J) :
    IsFullDim (A ∘ π.symm) ↔ IsFullDim A := by
  rw [isFullDim_iff, isFullDim_iff, π.symm.surjective.range_comp A]
end ConfigPerm

section PermutationTransport
variable {J ι : Type*} [DecidableEq J]

/-- Image of a simplex `s : Finset J` under an index permutation `π : Equiv.Perm J`. -/
def mapSimplex (π : Equiv.Perm J) (s : Finset J) : Finset J := s.image π

/-- Definitional unfolding of `PaperLib.PointConfiguration.mapSimplex`. -/
theorem mapSimplex_def (π : Equiv.Perm J) (s : Finset J) : mapSimplex π s = s.image π := by rfl

@[simp, grind =]
lemma mem_mapSimplex {π : Equiv.Perm J} {s : Finset J} {j : J} :
    j ∈ mapSimplex π s ↔ π.symm j ∈ s := by
  simp only [mapSimplex, Finset.mem_image]
  exact ⟨fun ⟨k, hk, h⟩ ↦ h ▸ by simpa using hk, fun h ↦ ⟨π.symm j, h, π.apply_symm_apply j⟩⟩

@[simp]
lemma mapSimplex_symm_mapSimplex (π : Equiv.Perm J) (s : Finset J) :
    mapSimplex π.symm (mapSimplex π s) = s := by ext j; simp

@[simp]
lemma mapSimplex_mapSimplex_symm (π : Equiv.Perm J) (s : Finset J) :
    mapSimplex π (mapSimplex π.symm s) = s := by ext j; simp

/-- `mapSimplex π` is injective for every `π : Equiv.Perm J`. -/
theorem mapSimplex_injective (π : Equiv.Perm J) : Function.Injective (mapSimplex π) :=
  Function.LeftInverse.injective (mapSimplex_symm_mapSimplex π)

@[simp]
lemma mapSimplex_inj {π : Equiv.Perm J} {s₁ s₂ : Finset J} :
    mapSimplex π s₁ = mapSimplex π s₂ ↔ s₁ = s₂ := (mapSimplex_injective π).eq_iff

@[simp]
lemma mapSimplex_subset_mapSimplex {π : Equiv.Perm J} {s₁ s₂ : Finset J} :
    mapSimplex π s₁ ⊆ mapSimplex π s₂ ↔ s₁ ⊆ s₂ :=
  ⟨fun h j hj ↦ by simpa using h (mem_mapSimplex.mpr (by simpa using hj) : π j ∈ _),
    fun h j hj ↦ mem_mapSimplex.mpr (h (mem_mapSimplex.mp hj))⟩

@[simp]
lemma disjoint_mapSimplex {π : Equiv.Perm J} {s₁ s₂ : Finset J} :
    Disjoint (mapSimplex π s₁) (mapSimplex π s₂) ↔ Disjoint s₁ s₂ := by
  simp only [Finset.disjoint_left, mem_mapSimplex]
  exact ⟨fun h k hk₁ hk₂ ↦ @h (π k) (by simpa using hk₁) (by simpa using hk₂),
    fun h _ hj₁ hj₂ ↦ h hj₁ hj₂⟩

@[simp]
lemma card_mapSimplex (π : Equiv.Perm J) (s : Finset J) : (mapSimplex π s).card = s.card :=
  Finset.card_image_of_injective s π.injective

@[simp]
lemma mapSimplex_union (π : Equiv.Perm J) (s₁ s₂ : Finset J) :
    mapSimplex π (s₁ ∪ s₂) = mapSimplex π s₁ ∪ mapSimplex π s₂ := by ext j; simp

@[simp]
lemma mapSimplex_inter (π : Equiv.Perm J) (s₁ s₂ : Finset J) :
    mapSimplex π (s₁ ∩ s₂) = mapSimplex π s₁ ∩ mapSimplex π s₂ := by ext j; simp

@[simp]
lemma mapSimplex_sdiff (π : Equiv.Perm J) (s₁ s₂ : Finset J) :
    mapSimplex π (s₁ \ s₂) = mapSimplex π s₁ \ mapSimplex π s₂ := by ext j; simp

@[simp]
lemma mapSimplex_erase (π : Equiv.Perm J) (s : Finset J) (j : J) :
    mapSimplex π (s.erase j) = (mapSimplex π s).erase (π j) := by ext k; simp [π.symm_apply_eq]

/-- Image of a simplex family `T : Finset (Finset J)` under `π : Equiv.Perm J`. -/
def mapFamily (π : Equiv.Perm J) (T : Finset (Finset J)) : Finset (Finset J) :=
  T.image (mapSimplex π)

/-- Definitional unfolding of `PaperLib.PointConfiguration.mapFamily`. -/
theorem mapFamily_def (π : Equiv.Perm J) (T : Finset (Finset J)) :
    mapFamily π T = T.image (mapSimplex π) := by rfl

@[simp, grind =]
lemma mem_mapFamily {π : Equiv.Perm J} {T : Finset (Finset J)} {s : Finset J} :
    s ∈ mapFamily π T ↔ mapSimplex π.symm s ∈ T := by
  simp only [mapFamily, Finset.mem_image]
  exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ by simpa using ht,
    fun h ↦ ⟨mapSimplex π.symm s, h, mapSimplex_mapSimplex_symm π s⟩⟩

@[simp]
lemma mapFamily_symm_mapFamily (π : Equiv.Perm J) (T : Finset (Finset J)) :
    mapFamily π.symm (mapFamily π T) = T := by ext s; simp

@[simp]
lemma mapFamily_mapFamily_symm (π : Equiv.Perm J) (T : Finset (Finset J)) :
    mapFamily π (mapFamily π.symm T) = T := by ext s; simp

/-- `mapFamily π` is injective for every `π : Equiv.Perm J`. -/
theorem mapFamily_injective (π : Equiv.Perm J) : Function.Injective (mapFamily π) :=
  Function.LeftInverse.injective (mapFamily_symm_mapFamily π)

@[simp]
lemma mapFamily_inj {π : Equiv.Perm J} {T₁ T₂ : Finset (Finset J)} :
    mapFamily π T₁ = mapFamily π T₂ ↔ T₁ = T₂ := (mapFamily_injective π).eq_iff

@[simp]
lemma mapFamily_subset_mapFamily {π : Equiv.Perm J} {T₁ T₂ : Finset (Finset J)} :
    mapFamily π T₁ ⊆ mapFamily π T₂ ↔ T₁ ⊆ T₂ :=
  ⟨fun h s hs ↦ by
      have hm : mapSimplex π s ∈ mapFamily π T₁ := mem_mapFamily.mpr (by simpa using hs)
      simpa using h hm,
    fun h s hs ↦ mem_mapFamily.mpr (h (mem_mapFamily.mp hs))⟩

@[simp]
lemma card_mapFamily (π : Equiv.Perm J) (T : Finset (Finset J)) : (mapFamily π T).card = T.card :=
  Finset.card_image_of_injective T (mapSimplex_injective π)

@[simp]
lemma mapFamily_union (π : Equiv.Perm J) (T₁ T₂ : Finset (Finset J)) :
    mapFamily π (T₁ ∪ T₂) = mapFamily π T₁ ∪ mapFamily π T₂ := by ext s; simp

@[simp]
lemma mapFamily_sdiff (π : Equiv.Perm J) (T₁ T₂ : Finset (Finset J)) :
    mapFamily π (T₁ \ T₂) = mapFamily π T₁ \ mapFamily π T₂ := by ext s; simp

@[simp]
lemma faceComplex_mapFamily (π : Equiv.Perm J) (T : Finset (Finset J)) :
    faceComplex (mapFamily π T) = mapFamily π (faceComplex T) := by
  ext σ; simp only [mem_faceComplex, mem_mapFamily]
  exact ⟨fun ⟨s, hs, hsub⟩ ↦ ⟨mapSimplex π.symm s, hs, mapSimplex_subset_mapSimplex.mpr hsub⟩,
    fun ⟨s, hs, hsub⟩ ↦ ⟨mapSimplex π s, by simpa using hs,
      by simpa using (mapSimplex_subset_mapSimplex (π := π)).mpr hsub⟩⟩

@[simp]
lemma link_mapFamily (π : Equiv.Perm J) (T : Finset (Finset J)) (τ : Finset J) :
    simplicialLink (mapFamily π T) (mapSimplex π τ) = mapFamily π (simplicialLink T τ) := by
  ext η; simp only [mem_link, mem_mapFamily, faceComplex_mapFamily]
  refine and_congr ?_ ?_
  · rw [← disjoint_mapSimplex (π := π.symm), mapSimplex_symm_mapSimplex]
  · rw [mapSimplex_union, mapSimplex_symm_mapSimplex]

@[simp]
lemma maxLink_mapFamily (π : Equiv.Perm J) (T : Finset (Finset J)) (τ : Finset J) :
    maxLink (mapFamily π T) (mapSimplex π τ) = mapFamily π (maxLink T τ) := by
  ext η; simp only [mem_maxLink, mem_mapFamily]
  constructor
  · rintro ⟨s, hs, hsub, rfl⟩
    exact ⟨mapSimplex π.symm s, hs,
      by simpa using (mapSimplex_subset_mapSimplex (π := π.symm)).mpr hsub, by simp⟩
  · rintro ⟨s, hs, hsub, hsd⟩
    exact ⟨mapSimplex π s, by simpa using hs, mapSimplex_subset_mapSimplex.mpr hsub,
      by rw [← mapSimplex_sdiff, hsd, mapSimplex_mapSimplex_symm]⟩

@[simp]
lemma join_mapFamily (π : Equiv.Perm J) (S₁ S₂ : Finset (Finset J)) :
    join (mapFamily π S₁) (mapFamily π S₂) = mapFamily π (join S₁ S₂) := by
  ext σ; simp only [mem_join, mem_mapFamily]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨mapSimplex π.symm a, ha, mapSimplex π.symm b, hb, (mapSimplex_union _ _ _).symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨mapSimplex π a, by simpa using ha, mapSimplex π b, by simpa using hb,
      by rw [← mapSimplex_union, hab, mapSimplex_mapSimplex_symm]⟩

@[simp]
lemma circuitTriangulation_mapSimplex (π : Equiv.Perm J) (Z side : Finset J) :
    circuitTriangulation (mapSimplex π Z) (mapSimplex π side) =
      mapFamily π (circuitTriangulation Z side) := by
  ext σ; simp only [mem_circuitTriangulation, mem_mapFamily, mem_mapSimplex]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨π.symm z, hz, by simp⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨π z, by simpa using hz, by rw [← mapSimplex_erase, h, mapSimplex_mapSimplex_symm]⟩

@[simp]
lemma flipMaxLink_mapFamily (π : Equiv.Perm J) (T : Finset (Finset J)) (Z side : Finset J) :
    flipMaxLink (mapFamily π T) (mapSimplex π Z) (mapSimplex π side) =
      mapFamily π (flipMaxLink T Z side) := by
  ext η; simp only [mem_flipMaxLink, mem_mapFamily, mem_mapSimplex]
  constructor
  · rintro ⟨z, hz, hη⟩
    have her : (mapSimplex π Z).erase z = mapSimplex π (Z.erase (π.symm z)) := by simp
    rw [her, maxLink_mapFamily, mem_mapFamily] at hη; exact ⟨π.symm z, hz, hη⟩
  · rintro ⟨z, hz, hη⟩
    refine ⟨π z, by simpa using hz, ?_⟩
    rw [← mapSimplex_erase, maxLink_mapFamily, mem_mapFamily]; exact hη

/-- **Permutation Equivariance of `flipTriangulation`**: permuting indices commutes with
`flipTriangulation`. -/
@[simp]
theorem flipTriangulation_mapFamily (π : Equiv.Perm J) (T : Finset (Finset J))
    (Zpos Zneg : Finset J) :
    flipTriangulation (mapFamily π T) (mapSimplex π Zpos) (mapSimplex π Zneg) =
      mapFamily π (flipTriangulation T Zpos Zneg) := by
  rw [flipTriangulation_def, flipTriangulation_def, ← mapSimplex_union,
    circuitTriangulation_mapSimplex, circuitTriangulation_mapSimplex, flipMaxLink_mapFamily,
    join_mapFamily, join_mapFamily, ← mapFamily_sdiff, ← mapFamily_union]

private lemma link_erase_mapFamily_iff (π : Equiv.Perm J) (T : Finset (Finset J))
    (Zpos Zneg : Finset J) :
    (∀ z₁ ∈ mapSimplex π Zpos, ∀ z₂ ∈ mapSimplex π Zpos,
        simplicialLink (mapFamily π T) ((mapSimplex π Zpos ∪ mapSimplex π Zneg).erase z₁) =
          simplicialLink (mapFamily π T) ((mapSimplex π Zpos ∪ mapSimplex π Zneg).erase z₂)) ↔
      ∀ z₁ ∈ Zpos, ∀ z₂ ∈ Zpos,
        simplicialLink T ((Zpos ∪ Zneg).erase z₁) = simplicialLink T ((Zpos ∪ Zneg).erase z₂) := by
  constructor
  · intro h z₁ hz₁ z₂ hz₂
    have heq := h (π z₁) (mem_mapSimplex.mpr (by simpa using hz₁))
      (π z₂) (mem_mapSimplex.mpr (by simpa using hz₂))
    rw [← mapSimplex_union, ← mapSimplex_erase, ← mapSimplex_erase, link_mapFamily,
      link_mapFamily, mapFamily_inj] at heq; exact heq
  · intro h z₁ hz₁ z₂ hz₂
    rw [mem_mapSimplex] at hz₁ hz₂
    have he₁ : (mapSimplex π Zpos ∪ mapSimplex π Zneg).erase z₁ =
        mapSimplex π ((Zpos ∪ Zneg).erase (π.symm z₁)) := by simp
    have he₂ : (mapSimplex π Zpos ∪ mapSimplex π Zneg).erase z₂ =
        mapSimplex π ((Zpos ∪ Zneg).erase (π.symm z₂)) := by simp
    rw [he₁, he₂, link_mapFamily, link_mapFamily, h _ hz₁ _ hz₂]

/-- **Symmetry Transport of `SupportsFlip`**: if `π` maps `T` to a triangulation of `A` and maps
`(Zpos, Zneg)` to an oriented circuit of `A`, then `SupportsFlip` transports along `π`. -/
theorem supportsFlip_mapFamily [Fintype J] [Fintype ι] {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {Zpos Zneg : Finset J} {π : Equiv.Perm J} (h : SupportsFlip A T Zpos Zneg)
    (hT' : IsTriangulation A (mapFamily π T))
    (hZ' : IsOrientedCircuit A (mapSimplex π Zpos) (mapSimplex π Zneg)) :
    SupportsFlip A (mapFamily π T) (mapSimplex π Zpos) (mapSimplex π Zneg) := by
  rw [supportsFlip_iff]
  refine ⟨hT', hZ', ?_, (link_erase_mapFamily_iff π T Zpos Zneg).mpr h.2.2.2⟩
  rw [← mapSimplex_union, circuitTriangulation_mapSimplex, faceComplex_mapFamily,
    mapFamily_subset_mapFamily]
  exact h.circuitTriangulation_subset_faceComplex

@[simp]
lemma simplexHull_comp_symm (A : J → (ι → ℝ)) (π : Equiv.Perm J) (s : Finset J) :
    simplexHull (A ∘ π.symm) (mapSimplex π s) = simplexHull A s := by
  rw [simplexHull_def, simplexHull_def]; congr 1; ext x
  simp only [Set.mem_image, Finset.mem_coe, mem_mapSimplex, Function.comp_apply]
  exact ⟨fun ⟨j, hj, hx⟩ ↦ ⟨π.symm j, hj, hx⟩, fun ⟨k, hk, hx⟩ ↦ ⟨π k, by simpa using hk, by simpa⟩⟩

@[simp]
lemma normalizedSimplexVolume_comp_symm [Fintype ι] (A : J → (ι → ℝ)) (π : Equiv.Perm J)
    (s : Finset J) :
    normalizedSimplexVolume (A ∘ π.symm) (mapSimplex π s) = normalizedSimplexVolume A s := by
  rw [normalizedSimplexVolume_def, normalizedSimplexVolume_def, simplexHull_comp_symm]

@[simp]
lemma isFullSimplex_comp_symm [Fintype ι] {A : J → (ι → ℝ)} (π : Equiv.Perm J) {s : Finset J} :
    IsFullSimplex (A ∘ π.symm) (mapSimplex π s) ↔ IsFullSimplex A s := by
  rw [isFullSimplex_iff_card_and_normalizedSimplexVolume_pos,
    isFullSimplex_iff_card_and_normalizedSimplexVolume_pos, card_mapSimplex,
    normalizedSimplexVolume_comp_symm]

/-- Coordinate-relabeling equivariance of `IsTriangulation` along `A ∘ π.symm`. -/
@[simp]
theorem isTriangulation_comp_symm [Fintype ι] {A : J → (ι → ℝ)} (π : Equiv.Perm J)
    {T : Finset (Finset J)} :
    IsTriangulation (A ∘ π.symm) (mapFamily π T) ↔ IsTriangulation A T := by
  rw [isTriangulation_iff, isTriangulation_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun h s hs ↦ (isFullSimplex_comp_symm π).mp
        (h (mapSimplex π s) (mem_mapFamily.mpr (by simpa using hs))),
      fun h s hs ↦ by
        have h' := (isFullSimplex_comp_symm π).mpr (h (mapSimplex π.symm s) (mem_mapFamily.mp hs))
        simpa using h'⟩
  · rw [configHull_comp_symm]
    have hunion : (⋃ s ∈ mapFamily π T, simplexHull (A ∘ π.symm) s) = ⋃ s ∈ T, simplexHull A s := by
      ext x; simp only [Set.mem_iUnion, mem_mapFamily]
      refine ⟨fun ⟨s, hs, hx⟩ ↦ ⟨mapSimplex π.symm s, hs, ?_⟩,
        fun ⟨s, hs, hx⟩ ↦ ⟨mapSimplex π s, by simpa using hs, ?_⟩⟩
      · rw [← simplexHull_comp_symm A π (mapSimplex π.symm s), mapSimplex_mapSimplex_symm]; exact hx
      · rw [simplexHull_comp_symm]; exact hx
    rw [hunion]
  · refine ⟨fun h s₁ hs₁ s₂ hs₂ ↦ ?_, fun h s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    · simpa [← mapSimplex_inter] using h (mapSimplex π s₁)
        (mem_mapFamily.mpr (by simpa using hs₁))
        (mapSimplex π s₂) (mem_mapFamily.mpr (by simpa using hs₂))
    · have h' := h (mapSimplex π.symm s₁) (mem_mapFamily.mp hs₁)
        (mapSimplex π.symm s₂) (mem_mapFamily.mp hs₂)
      rw [← simplexHull_comp_symm A π (mapSimplex π.symm s₁),
        ← simplexHull_comp_symm A π (mapSimplex π.symm s₂),
        ← simplexHull_comp_symm A π (mapSimplex π.symm s₁ ∩ mapSimplex π.symm s₂),
        mapSimplex_inter, mapSimplex_mapSimplex_symm, mapSimplex_mapSimplex_symm] at h'
      exact h'

@[simp]
lemma isAffinelyDependentSet_comp_symm {A : J → (ι → ℝ)} (π : Equiv.Perm J) {s : Finset J} :
    IsAffinelyDependentSet (A ∘ π.symm) (mapSimplex π s) ↔ IsAffinelyDependentSet A s := by
  rw [isAffinelyDependentSet_iff, isAffinelyDependentSet_iff]
  let e : s ≃ mapSimplex π s :=
    ⟨fun x ↦ ⟨π x.1, mem_mapSimplex.mpr (by simp [x.2])⟩,
      fun y ↦ ⟨π.symm y.1, mem_mapSimplex.mp y.2⟩,
      fun x ↦ Subtype.ext (π.symm_apply_apply x.1), fun y ↦ Subtype.ext (π.apply_symm_apply y.1)⟩
  have hcomp : (fun y : mapSimplex π s ↦ (A ∘ π.symm) y.1) ∘ e = fun x : s ↦ A x.1 := by
    ext x; simp [e]
  exact not_congr ⟨fun h ↦ hcomp ▸ h.comp_embedding e.toEmbedding,
    fun h ↦ (affineIndependent_equiv e).mp (hcomp.symm ▸ h)⟩

@[simp]
lemma isCircuit_comp_symm {A : J → (ι → ℝ)} (π : Equiv.Perm J) {Z : Finset J} :
    IsCircuit (A ∘ π.symm) (mapSimplex π Z) ↔ IsCircuit A Z := by
  rw [isCircuit_iff, isCircuit_iff, isAffinelyDependentSet_comp_symm]
  refine and_congr_right fun _ ↦ ⟨fun h Y hY hYZ ↦ ?_, fun h Y hY hYZ ↦ ?_⟩
  · exact (mapSimplex_subset_mapSimplex (π := π)).mp
      (h ((isAffinelyDependentSet_comp_symm π).mpr hY) (mapSimplex_subset_mapSimplex.mpr hYZ))
  · have hY' : IsAffinelyDependentSet A (mapSimplex π.symm Y) := by
      rw [← isAffinelyDependentSet_comp_symm π, mapSimplex_mapSimplex_symm]; exact hY
    have hsub := h hY' (by simpa using (mapSimplex_subset_mapSimplex (π := π.symm)).mpr hYZ)
    simpa using (mapSimplex_subset_mapSimplex (π := π)).mpr hsub

/-- Coordinate-relabeling equivariance of `IsOrientedCircuit` along `A ∘ π.symm`. -/
@[simp]
theorem isOrientedCircuit_comp_symm [Fintype J] {A : J → (ι → ℝ)} (π : Equiv.Perm J)
    {Zpos Zneg : Finset J} :
    IsOrientedCircuit (A ∘ π.symm) (mapSimplex π Zpos) (mapSimplex π Zneg) ↔
      IsOrientedCircuit A Zpos Zneg := by
  have himp : ∀ (B : J → (ι → ℝ)) (σ : Equiv.Perm J) (P N : Finset J), IsOrientedCircuit B P N →
      IsOrientedCircuit (B ∘ σ.symm) (mapSimplex σ P) (mapSimplex σ N) := by
    rintro B σ P N ⟨hdisj, hcirc, w, hw, hpos, hneg⟩
    refine ⟨disjoint_mapSimplex.mpr hdisj,
      mapSimplex_union σ P N ▸ (isCircuit_comp_symm σ).mpr hcirc, w ∘ σ.symm, ?_, ?_, ?_⟩
    · refine ⟨fun h0 ↦ hw.ne_zero (funext fun k ↦ by simpa using congrFun h0 (σ k)),
        by simpa [Function.comp_apply] using (σ.symm.sum_comp w).trans hw.sum_eq_zero,
        by simpa [Function.comp_apply] using
          (σ.symm.sum_comp fun j ↦ w j • B j).trans hw.sum_smul_eq_zero⟩
    · intro j; simp [hpos]
    · intro j; simp [hneg]
  refine ⟨fun h ↦ ?_, himp A π Zpos Zneg⟩
  have h' := himp (A ∘ π.symm) π.symm (mapSimplex π Zpos) (mapSimplex π Zneg) h
  have hA : (A ∘ π.symm) ∘ π = A := by ext j; simp
  simpa [hA] using h'

/-- Coordinate-relabeling equivariance of `SupportsFlip` along `A ∘ π.symm`. -/
@[simp]
theorem supportsFlip_comp_symm [Fintype J] [Fintype ι] {A : J → (ι → ℝ)} (π : Equiv.Perm J)
    {T : Finset (Finset J)} {Zpos Zneg : Finset J} :
    SupportsFlip (A ∘ π.symm) (mapFamily π T) (mapSimplex π Zpos) (mapSimplex π Zneg) ↔
      SupportsFlip A T Zpos Zneg := by
  rw [supportsFlip_iff, supportsFlip_iff, isTriangulation_comp_symm, isOrientedCircuit_comp_symm]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_
    (link_erase_mapFamily_iff π T Zpos Zneg)
  rw [← mapSimplex_union, circuitTriangulation_mapSimplex, faceComplex_mapFamily,
    mapFamily_subset_mapFamily]

end PermutationTransport

/-! ### 5. The Bistellar Flip Graph, Corank-1 Realization, and Unit Square Witness -/

section FlipGraph

variable {J ι : Type*} [DecidableEq J] [Fintype J] [Fintype ι]

/-- Two triangulations `T₁` and `T₂` of `A` are **flip-adjacent** if `T₁` supports a bistellar flip
across some oriented circuit `(Zpos, Zneg)` of `A` with `flipTriangulation T₁ Zpos Zneg = T₂`. -/
@[expose] def AreFlipAdjacent (A : J → (ι → ℝ)) (T₁ T₂ : Finset (Finset J)) : Prop :=
  ∃ Zpos Zneg : Finset J, SupportsFlip A T₁ Zpos Zneg ∧ flipTriangulation T₁ Zpos Zneg = T₂

/-- Definitional unfolding of `PaperLib.PointConfiguration.AreFlipAdjacent`. -/
theorem areFlipAdjacent_def (A : J → (ι → ℝ)) (T₁ T₂ : Finset (Finset J)) :
    AreFlipAdjacent A T₁ T₂ = (∃ Zpos Zneg : Finset J,
      SupportsFlip A T₁ Zpos Zneg ∧ flipTriangulation T₁ Zpos Zneg = T₂) := rfl

lemma areFlipAdjacent_iff {A : J → (ι → ℝ)} {T₁ T₂ : Finset (Finset J)} :
    AreFlipAdjacent A T₁ T₂ ↔ ∃ Zpos Zneg : Finset J,
      SupportsFlip A T₁ Zpos Zneg ∧ flipTriangulation T₁ Zpos Zneg = T₂ := Iff.rfl

/-- Flip-adjacent triangulations are distinct. -/
theorem AreFlipAdjacent.ne {A : J → (ι → ℝ)} {T₁ T₂ : Finset (Finset J)}
    (h : AreFlipAdjacent A T₁ T₂) : T₁ ≠ T₂ := by
  rcases h with ⟨_, _, hsup, rfl⟩; exact (flipTriangulation_ne hsup).symm

/-- Symmetry of `AreFlipAdjacent`. -/
theorem AreFlipAdjacent.symm {A : J → (ι → ℝ)} {T₁ T₂ : Finset (Finset J)}
    (h : AreFlipAdjacent A T₁ T₂) : AreFlipAdjacent A T₂ T₁ := by
  rcases h with ⟨Zpos, Zneg, hsup, rfl⟩
  exact ⟨Zneg, Zpos, supportsFlip_flipTriangulation hsup, flipTriangulation_flipTriangulation hsup⟩

/-- Symmetry equivalence of `AreFlipAdjacent`. -/
theorem areFlipAdjacent_comm {A : J → (ι → ℝ)} {T₁ T₂ : Finset (Finset J)} :
    AreFlipAdjacent A T₁ T₂ ↔ AreFlipAdjacent A T₂ T₁ :=
  ⟨AreFlipAdjacent.symm, AreFlipAdjacent.symm⟩

/-- **Bistellar flip graph** on the subtype of all geometric triangulations of `A`. -/
@[expose] def flipGraph (A : J → (ι → ℝ)) :
    SimpleGraph {T : Finset (Finset J) // IsTriangulation A T} where
  Adj T₁ T₂ := AreFlipAdjacent A T₁.1 T₂.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp, grind =]
lemma flipGraph_adj {A : J → (ι → ℝ)}
    {T₁ T₂ : {T : Finset (Finset J) // IsTriangulation A T}} :
    (flipGraph A).Adj T₁ T₂ ↔ AreFlipAdjacent A T₁.1 T₂.1 := Iff.rfl

omit [Fintype ι] in
private lemma maxLink_corankOneTriangulation_erase {Zpos Zneg : Finset J} {z : J} (hz : z ∈ Zpos) :
    maxLink (corankOneTriangulation Zpos) ((Zpos ∪ Zneg).erase z) =
      {Finset.univ \ (Zpos ∪ Zneg)} := by
  let Z : Finset J := Zpos ∪ Zneg
  have hzZ : z ∈ Z := Finset.mem_union_left Zneg hz
  have hsdiff : Finset.univ.erase z \ Z.erase z = Finset.univ \ Z := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    by_cases hxz : x = z <;> simp [hxz, hzZ]
  ext η; simp only [mem_maxLink, mem_corankOneTriangulation, Finset.mem_singleton]
  refine ⟨?_, fun hη ↦ hη ▸ ⟨Finset.univ.erase z, ⟨z, hz, rfl⟩, fun x hx ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, hsdiff⟩⟩
  rintro ⟨_, ⟨z', hz', rfl⟩, hsub, rfl⟩
  have hz'_eq : z' = z := by
    by_contra hne; exact (Finset.notMem_erase z' Finset.univ)
      (hsub (Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left Zneg hz'⟩))
  rw [hz'_eq, hsdiff]

omit [Fintype ι] in
private lemma flipMaxLink_corankOneTriangulation {Zpos Zneg : Finset J} (hne : Zpos.Nonempty) :
    flipMaxLink (corankOneTriangulation Zpos) (Zpos ∪ Zneg) Zpos =
      {Finset.univ \ (Zpos ∪ Zneg)} := by
  obtain ⟨z₀, hz₀⟩ := hne; ext η; simp only [mem_flipMaxLink, Finset.mem_singleton]
  exact ⟨fun ⟨_, hz, hη⟩ ↦ Finset.mem_singleton.mp (maxLink_corankOneTriangulation_erase hz ▸ hη),
    fun hη ↦ ⟨z₀, hz₀, (maxLink_corankOneTriangulation_erase hz₀).symm ▸
      Finset.mem_singleton.mpr hη⟩⟩

/-- For any corank-1 configuration `A` and oriented circuit `(Zpos, Zneg)`,
`corankOneTriangulation Zpos` supports a bistellar flip across `(Zpos, Zneg)`. -/
theorem supportsFlip_corankOneTriangulation {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hA : IsCorankOne A) (hZ : IsOrientedCircuit A Zpos Zneg) :
    SupportsFlip A (corankOneTriangulation Zpos) Zpos Zneg := by
  rw [supportsFlip_iff_maxLink (isTriangulation_corankOneTriangulation_left hA hZ) hZ,
    flipMaxLink_corankOneTriangulation hZ.nonempty_left]
  exact ⟨Finset.singleton_nonempty _, fun _ hz ↦ maxLink_corankOneTriangulation_erase hz⟩

omit [Fintype ι] in
/-- Flipping `corankOneTriangulation Zpos` across `(Zpos, Zneg)` yields
`corankOneTriangulation Zneg`. -/
theorem flipTriangulation_corankOneTriangulation {Zpos Zneg : Finset J} (hne : Zpos.Nonempty) :
    flipTriangulation (corankOneTriangulation Zpos) Zpos Zneg = corankOneTriangulation Zneg := by
  let Z : Finset J := Zpos ∪ Zneg
  have hjoin : ∀ side ⊆ Z,
      join (circuitTriangulation Z side) {Finset.univ \ Z} = corankOneTriangulation side := by
    intro side hside; ext σ
    simp only [mem_join, mem_circuitTriangulation, Finset.mem_singleton, mem_corankOneTriangulation]
    have hunion : ∀ z ∈ side, Z.erase z ∪ (Finset.univ \ Z) = Finset.univ.erase z := by
      intro z hz; have hzZ : z ∈ Z := hside hz; ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
        and_true]
      by_cases hxz : x = z; · subst hxz; simp [hzZ]
      · by_cases hxZ : x ∈ Z <;> simp [hxz, hxZ]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, _, rfl, hs⟩ ↦ ⟨z, hz, (hunion z hz).symm.trans hs⟩,
      fun ⟨z, hz, hs⟩ ↦ ⟨Z.erase z, ⟨z, hz, rfl⟩, Finset.univ \ Z, rfl, (hunion z hz).trans hs⟩⟩
  rw [flipTriangulation_def, flipMaxLink_corankOneTriangulation hne,
    hjoin Zpos Finset.subset_union_left, hjoin Zneg Finset.subset_union_right, sdiff_self,
    Finset.bot_eq_empty, Finset.empty_union]

/-- The two triangulations of any corank-1 configuration with oriented circuit `(Zpos, Zneg)` are
adjacent in `flipGraph A`. -/
theorem flipGraph_adj_corankOneTriangulation {A : J → (ι → ℝ)} {Zpos Zneg : Finset J}
    (hA : IsCorankOne A) (hZ : IsOrientedCircuit A Zpos Zneg) :
    (flipGraph A).Adj
      ⟨corankOneTriangulation Zpos, isTriangulation_corankOneTriangulation_left hA hZ⟩
      ⟨corankOneTriangulation Zneg, isTriangulation_corankOneTriangulation_right hA hZ⟩ :=
  ⟨Zpos, Zneg, supportsFlip_corankOneTriangulation hA hZ,
    flipTriangulation_corankOneTriangulation hZ.nonempty_left⟩

end FlipGraph

section UnitSquareFlip

/-- `unitSquareTriangDiag` supports the bistellar flip across the anti-diagonal vs. diagonal
oriented circuit of `unitSquareConfig`. -/
theorem supportsFlip_unitSquareTriangDiag :
    SupportsFlip unitSquareConfig unitSquareTriangDiag
      {(true, false), (false, true)} {(false, false), (true, true)} := by
  have heq : corankOneTriangulation ({(true, false), (false, true)} : Finset (Bool × Bool)) =
      unitSquareTriangDiag := by decide
  exact heq ▸ supportsFlip_corankOneTriangulation isCorankOne_unitSquareConfig
    isOrientedCircuit_unitSquareConfig.symm

/-- Flipping `unitSquareTriangDiag` yields `unitSquareTriangAntiDiag`. -/
theorem flipTriangulation_unitSquareTriangDiag :
    flipTriangulation unitSquareTriangDiag
      {(true, false), (false, true)} {(false, false), (true, true)} =
        unitSquareTriangAntiDiag := by
  have h1 : corankOneTriangulation ({(true, false), (false, true)} : Finset (Bool × Bool)) =
      unitSquareTriangDiag := by decide
  have h2 : corankOneTriangulation ({(false, false), (true, true)} : Finset (Bool × Bool)) =
      unitSquareTriangAntiDiag := by decide
  rw [← h1, ← h2]
  exact flipTriangulation_corankOneTriangulation
    isOrientedCircuit_unitSquareConfig.symm.nonempty_left

/-- The diagonal and anti-diagonal triangulations of `unitSquareConfig` are adjacent in
`flipGraph unitSquareConfig`. -/
theorem flipGraph_adj_unitSquareTriangDiag_unitSquareTriangAntiDiag :
    (flipGraph unitSquareConfig).Adj
      ⟨unitSquareTriangDiag, isUnimodularTriangulation_unitSquareTriangDiag.isTriangulation⟩
      ⟨unitSquareTriangAntiDiag,
        isUnimodularTriangulation_unitSquareTriangAntiDiag.isTriangulation⟩ :=
  ⟨{(true, false), (false, true)}, {(false, false), (true, true)},
    supportsFlip_unitSquareTriangDiag, flipTriangulation_unitSquareTriangDiag⟩

end UnitSquareFlip

end PaperLib.PointConfiguration
