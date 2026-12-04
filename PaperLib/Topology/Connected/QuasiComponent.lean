module

public import Mathlib.Topology.Connected.PathConnected

/-!
# Quasicomponents of Topological Spaces

This module develops the theory of *quasicomponents* in general topological spaces:
`TopologicalSpace.quasiComponent x` is defined canonically as the intersection
`⋂₀ {s : Set X | IsClopen s ∧ x ∈ s}` of all clopen subsets containing `x`.

We establish the fundamental API for quasicomponents (membership, reflexivity, nonemptiness,
closedness, clopen containment, symmetry, partition / equivalence-class identities, disjointness,
inclusions `pathComponent x ⊆ connectedComponent x ⊆ quasiComponent x`, equality with `Set.univ`
on preconnected spaces, coincidence with `connectedComponent x` when `connectedComponent x` is
clopen or an intersection of clopen sets, in locally connected spaces, and in compact Hausdorff
spaces, pushforward along continuous maps and homeomorphisms, product formula, and the
characterization of `TotallySeparatedSpace` as singleton quasicomponents).

We also provide concrete witnesses under standard Lean axioms:
- on `ℝ`, `quasiComponent x = connectedComponent x = Set.univ`;
- on the planar subspace `quasiComponentWitnessSet ⊆ ℝ × ℝ` given by
  `({0} × {0, 1}) ∪ ({1 / (n + 1) | n ∈ ℕ} × [0, 1])`, the points `(0, 0)` and `(0, 1)` lie in
  the same quasicomponent (`quasiComponentWitnessOne ∈ quasiComponent quasiComponentWitnessZero`),
  whereas `connectedComponent quasiComponentWitnessZero = {quasiComponentWitnessZero}`, separating
  connected components from quasicomponents.

## Main declarations

- `TopologicalSpace.quasiComponent`, `TopologicalSpace.quasiComponent_def`,
  `TopologicalSpace.mem_quasiComponent_iff`, `TopologicalSpace.mem_quasiComponent_self`,
  `TopologicalSpace.quasiComponent_nonempty`, `TopologicalSpace.isClosed_quasiComponent`,
  `IsClopen.quasiComponent_subset`: definition and basic properties of quasicomponents.
- `TopologicalSpace.mem_quasiComponent_symm`, `TopologicalSpace.quasiComponent_comm`,
  `TopologicalSpace.quasiComponent_subset_of_mem`, `TopologicalSpace.quasiComponent_eq_of_mem`,
  `TopologicalSpace.quasiComponent_eq_iff_mem`, `TopologicalSpace.quasiComponent_disjoint`:
  equivalence-relation and partition structure of quasicomponents.
- `TopologicalSpace.connectedComponent_subset_quasiComponent`,
  `TopologicalSpace.pathComponent_subset_quasiComponent`,
  `TopologicalSpace.quasiComponent_eq_univ_of_preconnectedSpace`,
  `IsClopen.connectedComponent_eq_quasiComponent`,
  `TopologicalSpace.quasiComponent_eq_connectedComponent_of_eq_iInter_isClopen`,
  `TopologicalSpace.quasiComponent_eq_connectedComponent_of_locallyConnectedSpace`,
  `TopologicalSpace.quasiComponent_eq_connectedComponent_of_compact_t2`: comparison with path
  components and connected components.
- `Continuous.mapsTo_quasiComponent`, `Continuous.image_quasiComponent_subset`,
  `Homeomorph.image_quasiComponent`, `Homeomorph.preimage_quasiComponent`,
  `TopologicalSpace.quasiComponent_prod`,
  `TopologicalSpace.totallySeparatedSpace_iff_quasiComponent_eq_singleton`,
  `TopologicalSpace.quasiComponent_eq_singleton`: functoriality, product compatibility, and total
  separation.
- `TopologicalSpace.quasiComponent_eq_univ_real`,
  `TopologicalSpace.quasiComponent_eq_connectedComponent_real`,
  `TopologicalSpace.quasiComponentWitnessSet`, `TopologicalSpace.quasiComponentWitnessZero`,
  `TopologicalSpace.quasiComponentWitnessOne`,
  `TopologicalSpace.quasiComponentWitnessOne_mem_quasiComponent_witnessZero`,
  `TopologicalSpace.isClopen_fst_eq_one_div_succ_witness`,
  `TopologicalSpace.connectedComponent_witnessZero_eq_singleton`,
  `TopologicalSpace.quasiComponentWitnessOne_notMem_connectedComponent_witnessZero`,
  `TopologicalSpace.connectedComponent_witnessZero_ne_quasiComponent_witnessZero`,
  `TopologicalSpace.exists_nontrivial_quasiComponent_ne_connectedComponent`: real-line and planar
  separating witnesses.
-/

public section

namespace TopologicalSpace

section QuasiComponent

/-- The *quasicomponent* of a point `x` in a topological space `X` is the intersection of all
clopen subsets of `X` containing `x`. -/
@[expose] def quasiComponent {X : Type*} [TopologicalSpace X] (x : X) : Set X :=
  ⋂₀ {s : Set X | IsClopen s ∧ x ∈ s}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Definitional unfolding of `TopologicalSpace.quasiComponent`. -/
lemma quasiComponent_def (x : X) :
    quasiComponent x = ⋂₀ {s : Set X | IsClopen s ∧ x ∈ s} := rfl

/-- A point `y` lies in `quasiComponent x` if and only if every clopen subset containing `x` also
contains `y`. -/
lemma mem_quasiComponent_iff {x y : X} :
    y ∈ quasiComponent x ↔ ∀ s : Set X, IsClopen s → x ∈ s → y ∈ s := by
  simp only [quasiComponent, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]

/-- Every point belongs to its own quasicomponent. -/
@[simp]
lemma mem_quasiComponent_self {x : X} : x ∈ quasiComponent x :=
  mem_quasiComponent_iff.mpr fun _ _ hx ↦ hx

/-- The quasicomponent of any point is nonempty. -/
lemma quasiComponent_nonempty {x : X} : (quasiComponent x).Nonempty :=
  ⟨x, mem_quasiComponent_self⟩

/-- The quasicomponent of any point is a closed set. -/
theorem isClosed_quasiComponent {x : X} : IsClosed (quasiComponent x) :=
  isClosed_sInter fun _ hs ↦ hs.1.isClosed

/-- Any clopen set containing `x` contains `quasiComponent x`. -/
lemma _root_.IsClopen.quasiComponent_subset {s : Set X} {x : X}
    (hs : IsClopen s) (hx : x ∈ s) : quasiComponent x ⊆ s :=
  fun _ hy ↦ mem_quasiComponent_iff.mp hy s hs hx

/-- Membership in quasicomponents is symmetric: if `y ∈ quasiComponent x`, then
`x ∈ quasiComponent y`. -/
lemma mem_quasiComponent_symm {x y : X} (h : y ∈ quasiComponent x) :
    x ∈ quasiComponent y := by
  refine mem_quasiComponent_iff.mpr fun s hs hy ↦ ?_
  by_contra hx
  exact (mem_quasiComponent_iff.mp h sᶜ hs.compl hx) hy

/-- Symmetry of membership in quasicomponents. -/
lemma quasiComponent_comm {x y : X} : x ∈ quasiComponent y ↔ y ∈ quasiComponent x :=
  ⟨mem_quasiComponent_symm, mem_quasiComponent_symm⟩

/-- If `y ∈ quasiComponent x`, then `quasiComponent y ⊆ quasiComponent x`. -/
lemma quasiComponent_subset_of_mem {x y : X} (h : y ∈ quasiComponent x) :
    quasiComponent y ⊆ quasiComponent x :=
  Set.subset_sInter fun _ ⟨hs, hx⟩ ↦ hs.quasiComponent_subset (mem_quasiComponent_iff.mp h _ hs hx)

/-- Two points with one in the quasicomponent of the other have the same quasicomponent. -/
theorem quasiComponent_eq_of_mem {x y : X} (h : y ∈ quasiComponent x) :
    quasiComponent x = quasiComponent y :=
  (quasiComponent_subset_of_mem (mem_quasiComponent_symm h)).antisymm
    (quasiComponent_subset_of_mem h)

/-- Two points have the same quasicomponent if and only if one lies in the quasicomponent of the
other. -/
theorem quasiComponent_eq_iff_mem {x y : X} :
    quasiComponent x = quasiComponent y ↔ x ∈ quasiComponent y :=
  ⟨fun h ↦ h ▸ mem_quasiComponent_self, fun h ↦ (quasiComponent_eq_of_mem h).symm⟩

/-- Distinct quasicomponents are disjoint. -/
theorem quasiComponent_disjoint {x y : X} (h : quasiComponent x ≠ quasiComponent y) :
    Disjoint (quasiComponent x) (quasiComponent y) :=
  Set.disjoint_left.2 fun _ h1 h2 ↦
    h ((quasiComponent_eq_of_mem h1).trans (quasiComponent_eq_of_mem h2).symm)

/-- The connected component of `x` is contained in the quasicomponent of `x`. -/
theorem connectedComponent_subset_quasiComponent {x : X} :
    connectedComponent x ⊆ quasiComponent x := fun _ hy ↦
  mem_quasiComponent_iff.mpr fun s hs hx ↦
    Set.mem_iInter.mp (connectedComponent_subset_iInter_isClopen hy) ⟨s, hs, hx⟩

/-- The path component of `x` is contained in the quasicomponent of `x`. -/
theorem pathComponent_subset_quasiComponent {x : X} :
    pathComponent x ⊆ quasiComponent x :=
  (pathComponent_subset_component x).trans connectedComponent_subset_quasiComponent

/-- In a preconnected space, the quasicomponent of every point is `Set.univ`. -/
@[simp]
theorem quasiComponent_eq_univ_of_preconnectedSpace [PreconnectedSpace X] (x : X) :
    quasiComponent x = Set.univ :=
  Set.eq_univ_of_subset connectedComponent_subset_quasiComponent
    (PreconnectedSpace.connectedComponent_eq_univ x)

/-- If the connected component of `x` is clopen, then `quasiComponent x = connectedComponent x`. -/
theorem _root_.IsClopen.connectedComponent_eq_quasiComponent {x : X}
    (hx : IsClopen (connectedComponent x)) :
    quasiComponent x = connectedComponent x :=
  (hx.quasiComponent_subset mem_connectedComponent).antisymm
    connectedComponent_subset_quasiComponent

/-- If `connectedComponent x` equals an intersection `⋂ i, U i` of clopen sets containing `x`,
then `quasiComponent x = connectedComponent x`. -/
theorem quasiComponent_eq_connectedComponent_of_eq_iInter_isClopen {ι : Type*}
    {U : ι → Set X} {x : X} (hU : ∀ i, IsClopen (U i)) (hx : ∀ i, x ∈ U i)
    (hinter : connectedComponent x = ⋂ i, U i) :
    quasiComponent x = connectedComponent x := by
  refine Set.Subset.antisymm ?_ connectedComponent_subset_quasiComponent
  rw [hinter]
  exact Set.subset_iInter fun i ↦ (hU i).quasiComponent_subset (hx i)

/-- In a locally connected space, the quasicomponent of every point equals its connected
component. -/
theorem quasiComponent_eq_connectedComponent_of_locallyConnectedSpace
    [LocallyConnectedSpace X] (x : X) :
    quasiComponent x = connectedComponent x :=
  isClopen_connectedComponent.connectedComponent_eq_quasiComponent

/-- In a compact Hausdorff space, the quasicomponent of every point equals its connected
component. -/
theorem quasiComponent_eq_connectedComponent_of_compact_t2 [CompactSpace X] [T2Space X] (x : X) :
    quasiComponent x = connectedComponent x := by
  rw [connectedComponent_eq_iInter_isClopen x, quasiComponent, Set.sInter_eq_iInter]
  rfl

/-- A continuous map sends the quasicomponent of `x` into the quasicomponent of `f x`. -/
theorem _root_.Continuous.mapsTo_quasiComponent {f : X → Y} (hf : Continuous f) (x : X) :
    Set.MapsTo f (quasiComponent x) (quasiComponent (f x)) :=
  fun _ hy ↦ mem_quasiComponent_iff.mpr fun s hs hfx ↦
    mem_quasiComponent_iff.mp hy (f ⁻¹' s) (hs.preimage hf) hfx

/-- A continuous map sends the image of `quasiComponent x` into `quasiComponent (f x)`. -/
theorem _root_.Continuous.image_quasiComponent_subset {f : X → Y} (hf : Continuous f) (x : X) :
    f '' quasiComponent x ⊆ quasiComponent (f x) :=
  (hf.mapsTo_quasiComponent x).image_subset

/-- A homeomorphism maps quasicomponents onto quasicomponents. -/
@[simp]
theorem _root_.Homeomorph.image_quasiComponent (e : X ≃ₜ Y) (x : X) :
    e '' quasiComponent x = quasiComponent (e x) := by
  apply (e.continuous.image_quasiComponent_subset x).antisymm
  simpa [Set.image_image] using
    Set.image_mono (f := e) (e.symm.continuous.image_quasiComponent_subset (e x))

/-- The preimage of a quasicomponent under a homeomorphism is the quasicomponent of the inverse
image point. -/
@[simp]
theorem _root_.Homeomorph.preimage_quasiComponent (e : X ≃ₜ Y) (y : Y) :
    e ⁻¹' quasiComponent y = quasiComponent (e.symm y) := by
  rw [← e.symm.image_quasiComponent, e.image_symm]

/-- The quasicomponent of `(x, y)` in a product space is the product of the quasicomponents of
`x` and `y`. -/
theorem quasiComponent_prod (x : X) (y : Y) :
    quasiComponent (x, y) = quasiComponent x ×ˢ quasiComponent y := by
  refine Set.Subset.antisymm
    (fun _ hp ↦ ⟨continuous_fst.mapsTo_quasiComponent (x, y) hp,
      continuous_snd.mapsTo_quasiComponent (x, y) hp⟩)
    fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ mem_quasiComponent_iff.mpr fun W hW hxy ↦ ?_
  have hxb : (x, b) ∈ W :=
    mem_quasiComponent_iff.mp hb (Prod.mk x ⁻¹' W)
      (hW.preimage (continuous_const.prodMk continuous_id)) hxy
  exact mem_quasiComponent_iff.mp ha ((fun x' ↦ (x', b)) ⁻¹' W)
    (hW.preimage (continuous_id.prodMk continuous_const)) hxb

/-- A topological space is totally separated if and only if the quasicomponent of every point is
a singleton. -/
theorem totallySeparatedSpace_iff_quasiComponent_eq_singleton :
    TotallySeparatedSpace X ↔ ∀ x : X, quasiComponent x = {x} := by
  rw [totallySeparatedSpace_iff_exists_isClopen]
  constructor
  · intro h x
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_quasiComponent_self, fun y hy ↦ ?_⟩
    by_contra hyx
    obtain ⟨U, hU, hxU, hyU⟩ := h (Ne.symm hyx)
    exact hyU (mem_quasiComponent_iff.mp hy U hU hxU)
  · intro h x y hxy
    have hy_notMem : y ∉ quasiComponent x := by
      rw [h x]
      exact fun hy ↦ hxy (Set.mem_singleton_iff.mp hy).symm
    rw [mem_quasiComponent_iff] at hy_notMem
    push Not at hy_notMem
    obtain ⟨U, hU, hxU, hyU⟩ := hy_notMem
    exact ⟨U, hU, hxU, hyU⟩

/-- In a totally separated space, the quasicomponent of every point is `{x}`. -/
@[simp]
theorem quasiComponent_eq_singleton [TotallySeparatedSpace X] (x : X) :
    quasiComponent x = {x} :=
  totallySeparatedSpace_iff_quasiComponent_eq_singleton.mp ‹_› x

end QuasiComponent

section Witnesses

/-- On `ℝ`, the quasicomponent of every point is `Set.univ`. -/
theorem quasiComponent_eq_univ_real (x : ℝ) : quasiComponent x = Set.univ :=
  quasiComponent_eq_univ_of_preconnectedSpace x

/-- On `ℝ`, the quasicomponent and connected component of every point coincide and equal
`Set.univ`. -/
theorem quasiComponent_eq_connectedComponent_real (x : ℝ) :
    quasiComponent x = connectedComponent x ∧ connectedComponent x = Set.univ :=
  ⟨quasiComponent_eq_univ_real x |>.trans (PreconnectedSpace.connectedComponent_eq_univ x).symm,
    PreconnectedSpace.connectedComponent_eq_univ x⟩

/-- The planar subspace `({0} × {0, 1}) ∪ ({1 / (n + 1) | n ∈ ℕ} × [0, 1]) ⊆ ℝ × ℝ` separating
connected components from quasicomponents. -/
@[expose] noncomputable def quasiComponentWitnessSet : Set (ℝ × ℝ) :=
  ({(0 : ℝ)} ×ˢ ({0, 1} : Set ℝ)) ∪
    (Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ×ˢ Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `TopologicalSpace.quasiComponentWitnessSet`. -/
lemma quasiComponentWitnessSet_def :
    quasiComponentWitnessSet =
      ({(0 : ℝ)} ×ˢ ({0, 1} : Set ℝ)) ∪
        (Set.range (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ×ˢ Set.Icc (0 : ℝ) 1) := rfl

/-- Membership characterization for `TopologicalSpace.quasiComponentWitnessSet`. -/
lemma mem_quasiComponentWitnessSet_iff {p : ℝ × ℝ} :
    p ∈ quasiComponentWitnessSet ↔
      (p.1 = 0 ∧ (p.2 = 0 ∨ p.2 = 1)) ∨
        ((∃ n : ℕ, 1 / ((n : ℝ) + 1) = p.1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [quasiComponentWitnessSet, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_insert_iff, Set.mem_range, Set.mem_Icc]

/-- The point `(0, 0)` in `TopologicalSpace.quasiComponentWitnessSet`. -/
@[expose] noncomputable def quasiComponentWitnessZero : quasiComponentWitnessSet :=
  ⟨(0, 0), Or.inl ⟨rfl, Or.inl rfl⟩⟩

/-- The point `(0, 1)` in `TopologicalSpace.quasiComponentWitnessSet`. -/
@[expose] noncomputable def quasiComponentWitnessOne : quasiComponentWitnessSet :=
  ⟨(0, 1), Or.inl ⟨rfl, Or.inr rfl⟩⟩

/-- The points `quasiComponentWitnessZero` and `quasiComponentWitnessOne` are distinct. -/
lemma quasiComponentWitnessZero_ne_quasiComponentWitnessOne :
    quasiComponentWitnessZero ≠ quasiComponentWitnessOne := by
  intro h
  have h2 : (0 : ℝ) = 1 := congrArg (fun p : quasiComponentWitnessSet ↦ p.1.2) h
  norm_num at h2

/-- In the subspace `quasiComponentWitnessSet`, `quasiComponentWitnessOne` belongs to the
quasicomponent of `quasiComponentWitnessZero`. -/
theorem quasiComponentWitnessOne_mem_quasiComponent_witnessZero :
    quasiComponentWitnessOne ∈ quasiComponent quasiComponentWitnessZero := by
  refine mem_quasiComponent_iff.mpr fun U hU h0U ↦ ?_
  rw [← hU.isClosed.closure_eq, mem_closure_iff]
  intro W hW h1W
  obtain ⟨V₀, hV₀, hV₀_eq⟩ := isOpen_induced_iff.mp hU.isOpen
  obtain ⟨W₀, hW₀, hW₀_eq⟩ := isOpen_induced_iff.mp hW
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ V₀ := by
    change quasiComponentWitnessZero ∈ Subtype.val ⁻¹' V₀
    rwa [hV₀_eq]
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ W₀ := by
    change quasiComponentWitnessOne ∈ Subtype.val ⁻¹' W₀
    rwa [hW₀_eq]
  obtain ⟨A, B, hA, hB, h0A, h0B, hAB⟩ := isOpen_prod_iff.mp hV₀ 0 0 h00
  obtain ⟨C, D, hC, hD, h0C, h1D, hCD⟩ := isOpen_prod_iff.mp hW₀ 0 1 h01
  obtain ⟨l₁, u₁, ⟨hl₁, hu₁⟩, hI₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hA.mem_nhds h0A)
  obtain ⟨l₂, u₂, ⟨hl₂, hu₂⟩, hI₂⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hC.mem_nhds h0C)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hu₁ hu₂)
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hr_A : 1 / ((n : ℝ) + 1) ∈ A :=
    hI₁ ⟨hl₁.trans hpos, lt_of_lt_of_le hn (min_le_left _ _)⟩
  have hr_C : 1 / ((n : ℝ) + 1) ∈ C :=
    hI₂ ⟨hl₂.trans hpos, lt_of_lt_of_le hn (min_le_right _ _)⟩
  let γ : unitInterval → quasiComponentWitnessSet := fun t ↦
    ⟨(1 / ((n : ℝ) + 1), (t : ℝ)),
      mem_quasiComponentWitnessSet_iff.mpr (Or.inr ⟨⟨n, rfl⟩, t.2.1, t.2.2⟩)⟩
  have hγ : Continuous γ :=
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hγ0U : γ 0 ∈ U := by
    rw [← hV₀_eq]
    exact hAB ⟨hr_A, h0B⟩
  have hrange_sub : Set.range γ ⊆ U :=
    (isConnected_range hγ).isPreconnected.subset_isClopen hU ⟨γ 0, ⟨0, rfl⟩, hγ0U⟩
  refine ⟨γ 1, ?_, hrange_sub ⟨1, rfl⟩⟩
  rw [← hW₀_eq]
  exact hCD ⟨hr_C, h1D⟩

/-- For every `n : ℕ`, the vertical segment `{p ∈ quasiComponentWitnessSet | p.1.1 = 1 / (n + 1)}`
is clopen in `quasiComponentWitnessSet`. -/
theorem isClopen_fst_eq_one_div_succ_witness (n : ℕ) :
    IsClopen {p : quasiComponentWitnessSet | p.1.1 = 1 / ((n : ℝ) + 1)} := by
  refine ⟨?_, ?_⟩
  · change IsClosed ((Prod.fst ∘ Subtype.val) ⁻¹' {1 / ((n : ℝ) + 1)})
    exact isClosed_singleton.preimage (continuous_fst.comp continuous_subtype_val)
  · cases n with
    | zero =>
      have hpre :
          {p : quasiComponentWitnessSet | p.1.1 = 1 / ((0 : ℕ) + 1 : ℝ)} =
            (Prod.fst ∘ Subtype.val) ⁻¹' Set.Ioi (1 / (2 : ℝ)) := by
        ext p
        simp only [Nat.cast_zero, zero_add, div_one, Set.mem_ofPred_eq, Set.mem_preimage,
          Function.comp_apply, Set.mem_Ioi]
        constructor
        · intro hp
          rw [hp]
          norm_num
        · intro hlt
          rcases mem_quasiComponentWitnessSet_iff.mp p.2 with ⟨hp1, _⟩ | ⟨⟨m, hm⟩, _⟩
          · exfalso
            linarith
          · cases m with
            | zero => simpa using hm.symm
            | succ k =>
              exfalso
              have hle : 1 / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / (2 : ℝ) := by
                refine one_div_le_one_div_of_le (by norm_num) ?_
                exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
              linarith
      rw [hpre]
      exact isOpen_Ioi.preimage (continuous_fst.comp continuous_subtype_val)
    | succ k =>
      have hpre :
          {p : quasiComponentWitnessSet | p.1.1 = 1 / (((k + 1 : ℕ) : ℝ) + 1)} =
            (Prod.fst ∘ Subtype.val) ⁻¹'
              Set.Ioo (1 / ((k : ℝ) + 3)) (1 / ((k : ℝ) + 1)) := by
        ext p
        simp only [Nat.cast_add, Nat.cast_one, Set.mem_ofPred_eq, Set.mem_preimage,
          Function.comp_apply, Set.mem_Ioo]
        constructor
        · intro hp
          rw [hp]
          refine ⟨one_div_lt_one_div_of_lt (by positivity) (by linarith),
            one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
        · intro ⟨hlo, hhi⟩
          rcases mem_quasiComponentWitnessSet_iff.mp p.2 with ⟨hp1, _⟩ | ⟨⟨m, hm⟩, _⟩
          · exfalso
            have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
            linarith
          · rw [← hm] at hlo hhi ⊢
            have hm_eq : m = k + 1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
                  refine one_div_le_one_div_of_le (by positivity) ?_
                  exact_mod_cast (by omega : m + 1 ≤ k + 1)
                linarith
              · have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 3) := by
                  refine one_div_le_one_div_of_le (by positivity) ?_
                  exact_mod_cast (by omega : k + 3 ≤ m + 1)
                linarith
            subst hm_eq
            simp
      rw [hpre]
      exact isOpen_Ioo.preimage (continuous_fst.comp continuous_subtype_val)

/-- In `quasiComponentWitnessSet`, the connected component of `quasiComponentWitnessZero` is the
singleton `{quasiComponentWitnessZero}`. -/
theorem connectedComponent_witnessZero_eq_singleton :
    connectedComponent quasiComponentWitnessZero = {quasiComponentWitnessZero} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent, fun q hq ↦ ?_⟩
  have hmem_pair : ∀ r ∈ connectedComponent quasiComponentWitnessZero,
      r = quasiComponentWitnessZero ∨ r = quasiComponentWitnessOne := by
    intro r hr
    have hnot_mem : ∀ n : ℕ, r.1.1 ≠ 1 / ((n : ℝ) + 1) := by
      intro n
      have hcl : IsClopen {p : quasiComponentWitnessSet | p.1.1 = 1 / ((n : ℝ) + 1)}ᶜ :=
        (isClopen_fst_eq_one_div_succ_witness n).compl
      have h0_mem : quasiComponentWitnessZero ∈
          {p : quasiComponentWitnessSet | p.1.1 = 1 / ((n : ℝ) + 1)}ᶜ := by
        change (0 : ℝ) ≠ 1 / ((n : ℝ) + 1)
        exact ne_of_lt (by positivity)
      exact hcl.connectedComponent_subset h0_mem hr
    rcases mem_quasiComponentWitnessSet_iff.mp r.2 with ⟨hr1, hr2 | hr2⟩ | ⟨⟨n, hn⟩, _⟩
    · exact Or.inl (Subtype.ext (Prod.ext hr1 hr2))
    · exact Or.inr (Subtype.ext (Prod.ext hr1 hr2))
    · exact absurd hn.symm (hnot_mem n)
  let U₀ : Set quasiComponentWitnessSet :=
    (Prod.snd ∘ Subtype.val) ⁻¹' Set.Iio (1 / (2 : ℝ))
  let U₁ : Set quasiComponentWitnessSet :=
    (Prod.snd ∘ Subtype.val) ⁻¹' Set.Ioi (1 / (2 : ℝ))
  have hU₀ : IsOpen U₀ := isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)
  have hU₁ : IsOpen U₁ := isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)
  have hdisj : Disjoint U₀ U₁ := Set.disjoint_left.mpr fun _ ha hb ↦ by
    change _ < 1 / (2 : ℝ) at ha
    change 1 / (2 : ℝ) < _ at hb
    linarith
  have hcov : connectedComponent quasiComponentWitnessZero ⊆ U₀ ∪ U₁ := by
    intro r hr
    rcases hmem_pair r hr with rfl | rfl
    · left
      change (0 : ℝ) < 1 / 2
      norm_num
    · right
      change 1 / (2 : ℝ) < (1 : ℝ)
      norm_num
  have hqU₀ : q ∈ U₀ :=
    isPreconnected_connectedComponent.subset_left_of_subset_union hU₀ hU₁ hdisj hcov
      ⟨quasiComponentWitnessZero, mem_connectedComponent, by
        change (0 : ℝ) < 1 / 2
        norm_num⟩ hq
  rcases hmem_pair q hq with rfl | rfl
  · rfl
  · exfalso
    change (1 : ℝ) < 1 / 2 at hqU₀
    norm_num at hqU₀

/-- In `quasiComponentWitnessSet`, `quasiComponentWitnessOne` does not belong to the connected
component of `quasiComponentWitnessZero`. -/
theorem quasiComponentWitnessOne_notMem_connectedComponent_witnessZero :
    quasiComponentWitnessOne ∉ connectedComponent quasiComponentWitnessZero := by
  rw [connectedComponent_witnessZero_eq_singleton, Set.mem_singleton_iff]
  exact quasiComponentWitnessZero_ne_quasiComponentWitnessOne.symm

/-- In `quasiComponentWitnessSet`, the connected component and the quasicomponent of
`quasiComponentWitnessZero` are distinct. -/
theorem connectedComponent_witnessZero_ne_quasiComponent_witnessZero :
    connectedComponent quasiComponentWitnessZero ≠ quasiComponent quasiComponentWitnessZero := by
  intro heq
  apply quasiComponentWitnessOne_notMem_connectedComponent_witnessZero
  rw [heq]
  exact quasiComponentWitnessOne_mem_quasiComponent_witnessZero

/-- Separating witness: there exists a nontrivial topological space `X` and a point `x : X` whose
connected component strictly differs from its quasicomponent. -/
theorem exists_nontrivial_quasiComponent_ne_connectedComponent :
    ∃ (X : Type) (_ : TopologicalSpace X) (x : X),
      Nontrivial X ∧ connectedComponent x ≠ quasiComponent x :=
  ⟨quasiComponentWitnessSet, inferInstance, quasiComponentWitnessZero,
    ⟨quasiComponentWitnessZero, quasiComponentWitnessOne,
      quasiComponentWitnessZero_ne_quasiComponentWitnessOne⟩,
    connectedComponent_witnessZero_ne_quasiComponent_witnessZero⟩

end Witnesses

end TopologicalSpace
