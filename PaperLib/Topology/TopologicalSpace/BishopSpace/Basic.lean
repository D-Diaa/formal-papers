module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Bishop Neighborhood Spaces, Bishop Topologies, Morphisms, and Products

This module develops the foundational theory of Bishop neighborhood spaces and Bishop function
spaces (Bishop topologies), following Bishop (1967) and Bridges and Petrakis.

A `BishopNeighborhoodSpace X I` equips `X` with an `I`-indexed family of basic neighborhoods
satisfying covering (`NS₁`) and downward filtering (`NS₂`), inducing open sets, a positive closure
operator, closed sets, neighborhood-continuous maps, and an underlying `TopologicalSpace X`.

A `BishopTopology X` is a family `F : Set (X → ℝ)` containing all constant functions (`BS₁`) and
closed under pointwise addition (`BS₂`), post-composition with `BishopTopology.bicRealSet` (`BS₃`),
and uniform approximation (`BS₄`). Every `BishopTopology X` is an `ℝ`-subalgebra and sublattice of
`X → ℝ`. Bishop topologies on `X` form a complete lattice with bottom `BishopTopology.const X` and
top `BishopTopology.top X`, admit inductive subbase generation `BishopTopology.generate`, and
support `coinduced`, `induced`, `subspace`, and `prod` structures with open sections and slices.

## Main declarations

- `PaperLib.BishopNeighborhoodSpace`, `PaperLib.BishopNeighborhoodSpace.IsOpen`,
  `PaperLib.BishopNeighborhoodSpace.closure`, `PaperLib.BishopNeighborhoodSpace.IsClosed`,
  `PaperLib.BishopNeighborhoodSpace.IsContinuous`,
  `PaperLib.BishopNeighborhoodSpace.toTopologicalSpace`
- `PaperLib.BishopTopology.UniformApproxWithin`, `PaperLib.BishopTopology.UniformApproxBy`,
  `PaperLib.BishopTopology.bicRealSet`, `PaperLib.BishopTopology.mem_bicRealSet_iff_continuous`
- `PaperLib.BishopTopology`, `PaperLib.BishopSpace`, `PaperLib.BishopTopology.IsMor`,
  `PaperLib.BishopTopology.IsOpenMor`, `PaperLib.BishopHom`, `PaperLib.BishopEquiv`
- `PaperLib.BishopTopology.bicReal`, `PaperLib.BishopTopology.toSubalgebra`,
  `PaperLib.BishopTopology.bounded`, `PaperLib.BishopTopology.const`,
  `PaperLib.BishopTopology.top`, `PaperLib.BishopTopology.instCompleteLattice`
- `PaperLib.BishopTopology.IndGenerate`, `PaperLib.BishopTopology.generate`,
  `PaperLib.BishopTopology.giGenerate`, `PaperLib.BishopTopology.coinduced`,
  `PaperLib.BishopTopology.induced`, `PaperLib.BishopTopology.subspace`,
  `PaperLib.BishopTopology.prod`
-/

public section

open Function Set

universe u v w u' v' w'

namespace PaperLib

/-! ### Bishop neighborhood spaces -/

/-- A *Bishop neighborhood space* on `X` indexed by `I` consists of a family `nbhd : I → Set X` of
basic neighborhoods satisfying covering (`NS₁`) and downward filtering (`NS₂`). -/
@[ext]
structure BishopNeighborhoodSpace (X : Type u) (I : Type v) where
  /-- The indexed family of basic neighborhoods on `X`. -/
  nbhd : I → Set X
  /-- Covering (`NS₁`): every point of `X` lies in at least one basic neighborhood. -/
  covering : ∀ x : X, ∃ i : I, x ∈ nbhd i
  /-- Filtering (`NS₂`): the intersection of any two basic neighborhoods containing `x` contains a
  basic neighborhood of `x`. -/
  filtering : ∀ ⦃x : X⦄ ⦃i j : I⦄,
    x ∈ nbhd i → x ∈ nbhd j → ∃ k : I, x ∈ nbhd k ∧ nbhd k ⊆ nbhd i ∩ nbhd j

namespace BishopNeighborhoodSpace

section Defs
variable {X : Type u} {I : Type v} {Y : Type w} {J : Type u'}

/-- A subset `O ⊆ X` is open in `N` if every point of `O` has a basic neighborhood inside `O`. -/
@[expose]
def IsOpen (N : BishopNeighborhoodSpace X I) (O : Set X) : Prop :=
  ∀ x ∈ O, ∃ i : I, x ∈ N.nbhd i ∧ N.nbhd i ⊆ O

theorem isOpen_def (N : BishopNeighborhoodSpace X I) (O : Set X) :
    N.IsOpen O = (∀ x ∈ O, ∃ i : I, x ∈ N.nbhd i ∧ N.nbhd i ⊆ O) := rfl

theorem isOpen_iff {N : BishopNeighborhoodSpace X I} {O : Set X} :
    N.IsOpen O ↔ ∀ x ∈ O, ∃ i : I, x ∈ N.nbhd i ∧ N.nbhd i ⊆ O := Iff.rfl

/-- Positive closure of `C ⊆ X` in `N`: points whose every basic neighborhood meets `C`. -/
@[expose]
def closure (N : BishopNeighborhoodSpace X I) (C : Set X) : Set X :=
  {x : X | ∀ i : I, x ∈ N.nbhd i → (N.nbhd i ∩ C).Nonempty}

theorem closure_def (N : BishopNeighborhoodSpace X I) (C : Set X) :
    N.closure C = {x : X | ∀ i : I, x ∈ N.nbhd i → (N.nbhd i ∩ C).Nonempty} := rfl

@[grind =] theorem mem_closure_iff {N : BishopNeighborhoodSpace X I} {C : Set X} {x : X} :
    x ∈ N.closure C ↔ ∀ i : I, x ∈ N.nbhd i → (N.nbhd i ∩ C).Nonempty := Iff.rfl

/-- A subset `C ⊆ X` is closed in `N` if `N.closure C ⊆ C`. -/
@[expose]
def IsClosed (N : BishopNeighborhoodSpace X I) (C : Set X) : Prop := N.closure C ⊆ C

theorem isClosed_def (N : BishopNeighborhoodSpace X I) (C : Set X) :
    N.IsClosed C = (N.closure C ⊆ C) := rfl

theorem isClosed_iff {N : BishopNeighborhoodSpace X I} {C : Set X} :
    N.IsClosed C ↔ N.closure C ⊆ C := Iff.rfl

/-- A map `h : X → Y` is *neighborhood-continuous* if preimages of basic neighborhoods are open. -/
@[expose]
def IsContinuous (N : BishopNeighborhoodSpace X I) (M : BishopNeighborhoodSpace Y J)
    (h : X → Y) : Prop := ∀ j : J, N.IsOpen (h ⁻¹' M.nbhd j)

theorem isContinuous_def (N : BishopNeighborhoodSpace X I) (M : BishopNeighborhoodSpace Y J)
    (h : X → Y) : N.IsContinuous M h = (∀ j : J, N.IsOpen (h ⁻¹' M.nbhd j)) := rfl

theorem isContinuous_iff {N : BishopNeighborhoodSpace X I} {M : BishopNeighborhoodSpace Y J}
    {h : X → Y} : N.IsContinuous M h ↔ ∀ j : J, N.IsOpen (h ⁻¹' M.nbhd j) := Iff.rfl
end Defs

section Properties
variable {X : Type u} {I : Type v} {Y : Type w} {J : Type u'} {Z : Type v'} {L : Type w'}
variable {N : BishopNeighborhoodSpace X I} {M : BishopNeighborhoodSpace Y J}
  {K : BishopNeighborhoodSpace Z L}

@[simp] theorem isOpen_nbhd (N : BishopNeighborhoodSpace X I) (i : I) : N.IsOpen (N.nbhd i) :=
  fun _ hx ↦ ⟨i, hx, Subset.rfl⟩

@[simp] theorem isOpen_empty (N : BishopNeighborhoodSpace X I) : N.IsOpen ∅ :=
  fun _ hx ↦ False.elim hx

@[simp] theorem isOpen_univ (N : BishopNeighborhoodSpace X I) : N.IsOpen Set.univ :=
  fun x _ ↦ let ⟨i, hi⟩ := N.covering x; ⟨i, hi, subset_univ _⟩

/-- Arbitrary unions of subsets open in `N` are open in `N`. -/
theorem IsOpen.sUnion {𝒮 : Set (Set X)} (h : ∀ O ∈ 𝒮, N.IsOpen O) : N.IsOpen (⋃₀ 𝒮) := by
  rintro x ⟨O, hO, hxO⟩; obtain ⟨i, hxi, hiO⟩ := h O hO x hxO
  exact ⟨i, hxi, hiO.trans (subset_sUnion_of_mem hO)⟩

/-- Indexed unions of subsets open in `N` are open in `N`. -/
theorem IsOpen.iUnion {α : Sort*} {O : α → Set X} (h : ∀ a, N.IsOpen (O a)) :
    N.IsOpen (⋃ a, O a) := by
  intro x hx; obtain ⟨a, hxa⟩ := mem_iUnion.mp hx; obtain ⟨i, hxi, hi⟩ := h a x hxa
  exact ⟨i, hxi, hi.trans (subset_iUnion O a)⟩

/-- Binary unions of subsets open in `N` are open in `N`. -/
theorem IsOpen.union {O₁ O₂ : Set X} (h₁ : N.IsOpen O₁) (h₂ : N.IsOpen O₂) :
    N.IsOpen (O₁ ∪ O₂) := by
  rintro x (hx₁ | hx₂)
  · obtain ⟨i, hxi, hi⟩ := h₁ x hx₁; exact ⟨i, hxi, hi.trans subset_union_left⟩
  · obtain ⟨i, hxi, hi⟩ := h₂ x hx₂; exact ⟨i, hxi, hi.trans subset_union_right⟩

/-- Binary intersections of subsets open in `N` are open in `N`. -/
theorem IsOpen.inter {O₁ O₂ : Set X} (h₁ : N.IsOpen O₁) (h₂ : N.IsOpen O₂) :
    N.IsOpen (O₁ ∩ O₂) := by
  rintro x ⟨hx₁, hx₂⟩; obtain ⟨i, hxi, hi⟩ := h₁ x hx₁; obtain ⟨j, hxj, hj⟩ := h₂ x hx₂
  obtain ⟨k, hxk, hk⟩ := N.filtering hxi hxj
  exact ⟨k, hxk, hk.trans (inter_subset_inter hi hj)⟩

/-- Every subset `C ⊆ X` is contained in its closure `N.closure C`. -/
theorem subset_closure (N : BishopNeighborhoodSpace X I) (C : Set X) : C ⊆ N.closure C :=
  fun x hx _ hxi ↦ ⟨x, hxi, hx⟩

/-- Closure in `N` is monotone with respect to inclusion. -/
theorem closure_mono {A B : Set X} (h : A ⊆ B) : N.closure A ⊆ N.closure B :=
  fun _ hx i hxi ↦ (hx i hxi).mono (inter_subset_inter_right _ h)

/-- Closure in `N` is idempotent: `N.closure (N.closure C) = N.closure C`. -/
@[simp] theorem closure_closure (N : BishopNeighborhoodSpace X I) (C : Set X) :
    N.closure (N.closure C) = N.closure C :=
  Subset.antisymm (fun _ hx i hxi ↦ let ⟨_, hyi, hyC⟩ := hx i hxi; hyC i hyi) (N.subset_closure _)

/-- Constructive inclusion `N.closure A ∪ N.closure B ⊆ N.closure (A ∪ B)`. -/
theorem closure_union_subset (N : BishopNeighborhoodSpace X I) (A B : Set X) :
    N.closure A ∪ N.closure B ⊆ N.closure (A ∪ B) :=
  union_subset (closure_mono subset_union_left) (closure_mono subset_union_right)

/-- Classical preservation of binary unions by `N.closure`. -/
@[simp] theorem closure_union (N : BishopNeighborhoodSpace X I) (A B : Set X) :
    N.closure (A ∪ B) = N.closure A ∪ N.closure B := by
  refine Subset.antisymm (fun x hx ↦ ?_) (N.closure_union_subset A B)
  by_contra hnot; rw [mem_union, not_or, mem_closure_iff, mem_closure_iff] at hnot; push Not at hnot
  obtain ⟨⟨i, hxi, hiA⟩, ⟨j, hxj, hjB⟩⟩ := hnot
  obtain ⟨k, hxk, hk⟩ := N.filtering hxi hxj; obtain ⟨y, hyk, hyA | hyB⟩ := hx k hxk
  · exact not_nonempty_iff_eq_empty.mpr hiA ⟨y, (hk hyk).1, hyA⟩
  · exact not_nonempty_iff_eq_empty.mpr hjB ⟨y, (hk hyk).2, hyB⟩

/-- A subset `C ⊆ X` is closed in `N` if and only if `N.closure C = C`. -/
theorem isClosed_iff_closure_eq {C : Set X} : N.IsClosed C ↔ N.closure C = C :=
  ⟨fun h ↦ Subset.antisymm h (N.subset_closure C), fun h ↦ h.subset⟩

@[simp] theorem isClosed_closure (N : BishopNeighborhoodSpace X I) (C : Set X) :
    N.IsClosed (N.closure C) := (N.closure_closure C).subset

@[simp] theorem closure_empty (N : BishopNeighborhoodSpace X I) : N.closure ∅ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let ⟨i, hxi⟩ := N.covering x; let ⟨_, _, hmem⟩ := hx i hxi; hmem

@[simp] theorem closure_univ (N : BishopNeighborhoodSpace X I) : N.closure Set.univ = Set.univ :=
  eq_univ_of_subset (N.subset_closure Set.univ) rfl

@[simp] theorem isClosed_empty (N : BishopNeighborhoodSpace X I) : N.IsClosed ∅ :=
  N.closure_empty.subset

@[simp] theorem isClosed_univ (N : BishopNeighborhoodSpace X I) : N.IsClosed Set.univ :=
  subset_univ _

/-- Binary intersections of subsets closed in `N` are closed in `N`. -/
theorem IsClosed.inter {C₁ C₂ : Set X} (h₁ : N.IsClosed C₁) (h₂ : N.IsClosed C₂) :
    N.IsClosed (C₁ ∩ C₂) :=
  subset_inter ((closure_mono inter_subset_left).trans h₁)
    ((closure_mono inter_subset_right).trans h₂)

/-- Arbitrary intersections of subsets closed in `N` are closed in `N`. -/
theorem isClosed_sInter {𝒞 : Set (Set X)} (h : ∀ C ∈ 𝒞, N.IsClosed C) : N.IsClosed (⋂₀ 𝒞) :=
  subset_sInter fun C hC ↦ (closure_mono (sInter_subset_of_mem hC)).trans (h C hC)

/-- Indexed intersections of subsets closed in `N` are closed in `N`. -/
theorem isClosed_iInter {α : Sort*} {C : α → Set X} (h : ∀ a, N.IsClosed (C a)) :
    N.IsClosed (⋂ a, C a) := subset_iInter fun a ↦ (closure_mono (iInter_subset C a)).trans (h a)

/-- The point-set `TopologicalSpace X` induced by `N` (kept as a non-instance definition). -/
@[expose, instance_reducible]
def toTopologicalSpace (N : BishopNeighborhoodSpace X I) : TopologicalSpace X :=
  ⟨N.IsOpen, N.isOpen_univ, fun _ _ ↦ IsOpen.inter, fun _ ↦ IsOpen.sUnion⟩

@[simp] theorem toTopologicalSpace_isOpen_iff {O : Set X} :
    @_root_.IsOpen X N.toTopologicalSpace O ↔ N.IsOpen O := Iff.rfl

/-- `Set.range N.nbhd` is a topological basis for `N.toTopologicalSpace`. -/
theorem isTopologicalBasis_range_nbhd (N : BishopNeighborhoodSpace X I) :
    @TopologicalSpace.IsTopologicalBasis X N.toTopologicalSpace (Set.range N.nbhd) := by
  let _ : TopologicalSpace X := N.toTopologicalSpace
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (by rintro _ ⟨i, rfl⟩; exact N.isOpen_nbhd i) fun x U hxU hU ↦ ?_
  obtain ⟨i, hxi, hiU⟩ := hU x hxU; exact ⟨N.nbhd i, ⟨i, rfl⟩, hxi, hiU⟩

/-- Topological closure in `N.toTopologicalSpace` agrees with `N.closure`. -/
theorem closure_eq_topologicalClosure (N : BishopNeighborhoodSpace X I) (C : Set X) :
    @_root_.closure X N.toTopologicalSpace C = N.closure C := by
  let _ : TopologicalSpace X := N.toTopologicalSpace
  ext x; rw [_root_.mem_closure_iff, mem_closure_iff]
  refine ⟨fun hx i hxi ↦ hx (N.nbhd i) (N.isOpen_nbhd i) hxi, fun hx O hO hxO ↦ ?_⟩
  obtain ⟨i, hxi, hiO⟩ := hO x hxO; exact (hx i hxi).mono (inter_subset_inter_left C hiO)

/-- Closedness in `N.toTopologicalSpace` coincides with `N.IsClosed`. -/
theorem isClosed_iff_topologicalIsClosed {C : Set X} :
    @_root_.IsClosed X N.toTopologicalSpace C ↔ N.IsClosed C := by
  let _ : TopologicalSpace X := N.toTopologicalSpace
  rw [← closure_subset_iff_isClosed, N.closure_eq_topologicalClosure C, isClosed_iff]

/-- `h : X → Y` is neighborhood-continuous iff preimages of open sets in `M` are open in `N`. -/
theorem isContinuous_iff_forall_isOpen_preimage {h : X → Y} :
    N.IsContinuous M h ↔ ∀ V : Set Y, M.IsOpen V → N.IsOpen (h ⁻¹' V) := by
  refine ⟨fun hh V hV x hxV ↦ ?_, fun hh j ↦ hh (M.nbhd j) (M.isOpen_nbhd j)⟩
  obtain ⟨j, hxj, hjV⟩ := hV (h x) hxV; obtain ⟨i, hxi, hij⟩ := hh j x hxj
  exact ⟨i, hxi, hij.trans (preimage_mono hjV)⟩

theorem IsContinuous.isOpen_preimage {h : X → Y} (hh : N.IsContinuous M h) {V : Set Y}
    (hV : M.IsOpen V) : N.IsOpen (h ⁻¹' V) := isContinuous_iff_forall_isOpen_preimage.mp hh V hV

theorem IsContinuous.id (N : BishopNeighborhoodSpace X I) : N.IsContinuous N _root_.id :=
  fun j ↦ N.isOpen_nbhd j

theorem IsContinuous.comp {g : Y → Z} {f : X → Y} (hg : M.IsContinuous K g)
    (hf : N.IsContinuous M f) : N.IsContinuous K (g ∘ f) := fun l ↦ hf.isOpen_preimage (hg l)

/-- A neighborhood-continuous map `h` satisfies `h '' N.closure A ⊆ M.closure (h '' A)`. -/
theorem IsContinuous.image_closure_subset {h : X → Y} (hh : N.IsContinuous M h) (A : Set X) :
    h '' N.closure A ⊆ M.closure (h '' A) := by
  rintro _ ⟨x, hxA, rfl⟩ j hxj; obtain ⟨i, hxi, hij⟩ := hh j x hxj
  obtain ⟨a, hai, haA⟩ := hxA i hxi; exact ⟨h a, hij hai, ⟨a, haA, rfl⟩⟩

/-- Neighborhood-continuous maps pull back closed sets to closed sets. -/
theorem IsContinuous.isClosed_preimage {h : X → Y} (hh : N.IsContinuous M h) {D : Set Y}
    (hD : M.IsClosed D) : N.IsClosed (h ⁻¹' D) := by
  rw [isClosed_iff, ← image_subset_iff]
  exact (hh.image_closure_subset (h ⁻¹' D)).trans
    ((closure_mono (image_preimage_subset h D)).trans hD)
end Properties

end BishopNeighborhoodSpace

/-! ### Uniform approximation and `Bic(ℝ)` -/

namespace BishopTopology

section UniformApprox
variable {X : Type u}

/-- Uniform approximation within tolerance `ε` on `X`: `∀ x : X, |g x - f x| ≤ ε`. -/
@[expose]
def UniformApproxWithin (g f : X → ℝ) (ε : ℝ) : Prop := ∀ x : X, |g x - f x| ≤ ε

theorem uniformApproxWithin_def (g f : X → ℝ) (ε : ℝ) :
    UniformApproxWithin g f ε = (∀ x : X, |g x - f x| ≤ ε) := rfl

theorem uniformApproxWithin_iff {g f : X → ℝ} {ε : ℝ} :
    UniformApproxWithin g f ε ↔ ∀ x : X, |g x - f x| ≤ ε := Iff.rfl

theorem UniformApproxWithin.mono {g f : X → ℝ} {ε₁ ε₂ : ℝ}
    (h : UniformApproxWithin g f ε₁) (hε : ε₁ ≤ ε₂) : UniformApproxWithin g f ε₂ :=
  fun x ↦ (h x).trans hε

/-- Uniform approximability of `f : X → ℝ` by `Φ : Set (X → ℝ)`. -/
@[expose]
def UniformApproxBy (Φ : Set (X → ℝ)) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ Φ, UniformApproxWithin g f ε

theorem uniformApproxBy_def (Φ : Set (X → ℝ)) (f : X → ℝ) :
    UniformApproxBy Φ f = (∀ ε : ℝ, 0 < ε → ∃ g ∈ Φ, UniformApproxWithin g f ε) := rfl

theorem uniformApproxBy_iff {Φ : Set (X → ℝ)} {f : X → ℝ} :
    UniformApproxBy Φ f ↔ ∀ ε : ℝ, 0 < ε → ∃ g ∈ Φ, UniformApproxWithin g f ε := Iff.rfl

theorem uniformApproxBy_of_mem {Φ : Set (X → ℝ)} {f : X → ℝ} (hf : f ∈ Φ) :
    UniformApproxBy Φ f := fun _ hε ↦ ⟨f, hf, fun _ ↦ by simp [hε.le]⟩

theorem UniformApproxBy.mono {Φ Ψ : Set (X → ℝ)} {f : X → ℝ}
    (hΦΨ : Φ ⊆ Ψ) (hf : UniformApproxBy Φ f) : UniformApproxBy Ψ f :=
  fun ε hε ↦ let ⟨g, hgΦ, hg⟩ := hf ε hε; ⟨g, hΦΨ hgΦ, hg⟩

/-- Dyadic characterization of uniform approximation via tolerances `(1 / 2) ^ (n + 1)`. -/
theorem uniformApproxBy_iff_dyadic {Φ : Set (X → ℝ)} {f : X → ℝ} :
    UniformApproxBy Φ f ↔
      ∀ n : ℕ, ∃ g ∈ Φ, UniformApproxWithin g f ((1 / 2 : ℝ) ^ (n + 1)) := by
  refine ⟨fun h n ↦ h ((1 / 2 : ℝ) ^ (n + 1)) (by positivity), fun h ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨g, hgΦ, hg⟩ := h n
  have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  exact ⟨g, hgΦ, hg.mono (hle.trans hn.le)⟩
end UniformApprox

section BicRealSet
variable {φ ψ : ℝ → ℝ}

/-- Functions `φ : ℝ → ℝ` uniformly continuous on every compact interval `[a, b] ⊆ ℝ`. -/
@[expose]
def bicRealSet : Set (ℝ → ℝ) := {φ : ℝ → ℝ | ∀ a b : ℝ, UniformContinuousOn φ (Set.Icc a b)}

theorem bicRealSet_def :
    bicRealSet = {φ : ℝ → ℝ | ∀ a b : ℝ, UniformContinuousOn φ (Set.Icc a b)} := rfl

/-- `φ : ℝ → ℝ` belongs to `bicRealSet` if and only if `φ` is continuous on `ℝ`. -/
theorem mem_bicRealSet_iff_continuous : φ ∈ bicRealSet ↔ Continuous φ := by
  refine ⟨fun hφ ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_,
    fun hφ a b ↦ isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn⟩
  exact (hφ (x - 1) (x + 1)).continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

@[simp] theorem id_mem_bicRealSet : (_root_.id : ℝ → ℝ) ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr continuous_id

@[simp] theorem abs_mem_bicRealSet : (abs : ℝ → ℝ) ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr continuous_abs

@[simp] theorem const_mem_bicRealSet (c : ℝ) : Function.const ℝ c ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr continuous_const

/-- `bicRealSet` is closed under pointwise addition. -/
theorem add_mem_bicRealSet (hφ : φ ∈ bicRealSet) (hψ : ψ ∈ bicRealSet) : φ + ψ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr
    ((mem_bicRealSet_iff_continuous.mp hφ).add (mem_bicRealSet_iff_continuous.mp hψ))

/-- `bicRealSet` is closed under pointwise negation. -/
theorem neg_mem_bicRealSet (hφ : φ ∈ bicRealSet) : -φ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr (mem_bicRealSet_iff_continuous.mp hφ).neg

/-- `bicRealSet` is closed under pointwise subtraction. -/
theorem sub_mem_bicRealSet (hφ : φ ∈ bicRealSet) (hψ : ψ ∈ bicRealSet) : φ - ψ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr
    ((mem_bicRealSet_iff_continuous.mp hφ).sub (mem_bicRealSet_iff_continuous.mp hψ))

/-- `bicRealSet` is closed under real scalar multiplication. -/
theorem smul_mem_bicRealSet (c : ℝ) (hφ : φ ∈ bicRealSet) : c • φ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr (continuous_const.smul (mem_bicRealSet_iff_continuous.mp hφ))

/-- `bicRealSet` is closed under pointwise multiplication. -/
theorem mul_mem_bicRealSet (hφ : φ ∈ bicRealSet) (hψ : ψ ∈ bicRealSet) : φ * ψ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr
    ((mem_bicRealSet_iff_continuous.mp hφ).mul (mem_bicRealSet_iff_continuous.mp hψ))

/-- `bicRealSet` is closed under binary pointwise suprema. -/
theorem sup_mem_bicRealSet (hφ : φ ∈ bicRealSet) (hψ : ψ ∈ bicRealSet) : φ ⊔ ψ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr
    ((mem_bicRealSet_iff_continuous.mp hφ).max (mem_bicRealSet_iff_continuous.mp hψ))

/-- `bicRealSet` is closed under binary pointwise infima. -/
theorem inf_mem_bicRealSet (hφ : φ ∈ bicRealSet) (hψ : ψ ∈ bicRealSet) : φ ⊓ ψ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr
    ((mem_bicRealSet_iff_continuous.mp hφ).min (mem_bicRealSet_iff_continuous.mp hψ))

/-- `bicRealSet` is closed under function composition. -/
theorem comp_mem_bicRealSet (hφ : φ ∈ bicRealSet) (hψ : ψ ∈ bicRealSet) : φ ∘ ψ ∈ bicRealSet :=
  mem_bicRealSet_iff_continuous.mpr
    ((mem_bicRealSet_iff_continuous.mp hφ).comp (mem_bicRealSet_iff_continuous.mp hψ))

/-- `bicRealSet` is closed under uniform approximation on `ℝ`. -/
theorem uniformApproxBy_mem_bicRealSet (hφ : UniformApproxBy bicRealSet φ) : φ ∈ bicRealSet := by
  rw [mem_bicRealSet_iff_continuous, Metric.continuous_iff]; intro x ε hε
  obtain ⟨g, hg_mem, hg_approx⟩ := hφ (ε / 4) (by linarith)
  obtain ⟨δ, hδ, hgδ⟩ :=
    Metric.continuous_iff.mp (mem_bicRealSet_iff_continuous.mp hg_mem) x (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hgyx : |g y - g x| < ε / 3 := by simpa only [Real.dist_eq] using hgδ y hy
  rw [Real.dist_eq]; have hgx := hg_approx x; have hgy := hg_approx y
  calc
    |φ y - φ x| = |(g y - g x) - (g y - φ y) + (g x - φ x)| := by ring_nf
    _ ≤ |g y - g x| + |g y - φ y| + |g x - φ x| := by
      linarith [abs_sub (g y - g x) (g y - φ y),
        abs_add_le ((g y - g x) - (g y - φ y)) (g x - φ x)]
    _ < ε := by linarith
end BicRealSet

end BishopTopology

/-! ### Bishop topologies, Bishop spaces, and morphisms -/

/-- A *Bishop topology* on `X` is a set of functions `X → ℝ` containing all constant functions
(`BS₁`) and closed under pointwise addition (`BS₂`), post-composition with `bicRealSet` (`BS₃`),
and uniform approximation (`BS₄`). -/
structure BishopTopology (X : Type u) where
  /-- The underlying carrier set of Bishop-continuous functions `X → ℝ`. -/
  carrier : Set (X → ℝ)
  /-- (`BS₁`) Every constant function belongs to `carrier`. -/
  const_mem' : ∀ c : ℝ, Function.const X c ∈ carrier
  /-- (`BS₂`) Pointwise sums of members of `carrier` belong to `carrier`. -/
  add_mem' : ∀ ⦃f g : X → ℝ⦄, f ∈ carrier → g ∈ carrier → f + g ∈ carrier
  /-- (`BS₃`) Post-composition of a member of `carrier` with `φ ∈ bicRealSet` belongs to
  `carrier`. -/
  bic_comp_mem' :
    ∀ ⦃φ : ℝ → ℝ⦄, φ ∈ BishopTopology.bicRealSet → ∀ ⦃f : X → ℝ⦄, f ∈ carrier → φ ∘ f ∈ carrier
  /-- (`BS₄`) Any function uniformly approximable by `carrier` belongs to `carrier`. -/
  uniformApprox_mem' : ∀ ⦃f : X → ℝ⦄, BishopTopology.UniformApproxBy carrier f → f ∈ carrier

/-- A *Bishop space* is a bundled pair `(X, F)` consisting of a nonempty type `X` and a Bishop
topology `F` on `X`. -/
structure BishopSpace : Type (u + 1) where
  /-- The underlying carrier type of the Bishop space. -/
  carrier : Type u
  /-- Every Bishop space has a nonempty carrier. -/
  [nonempty : Nonempty carrier]
  /-- The Bishop topology on `carrier`. -/
  topology : BishopTopology carrier

namespace BishopSpace
/-- Coercion of a bundled `BishopSpace` to its underlying carrier type. -/
instance instCoeSort : CoeSort BishopSpace.{u} (Type u) := ⟨BishopSpace.carrier⟩
attribute [instance] BishopSpace.nonempty
end BishopSpace

namespace BishopTopology

section Basic
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {F : BishopTopology X} {G : BishopTopology Y} {H : BishopTopology Z}

/-- `BishopTopology X` is a `SetLike` over `X → ℝ`. -/
instance instSetLike : SetLike (BishopTopology X) (X → ℝ) where
  coe := BishopTopology.carrier
  coe_injective F₁ F₂ h := by cases F₁; cases F₂; congr

@[ext] theorem ext {F₁ F₂ : BishopTopology X} (h : ∀ f : X → ℝ, f ∈ F₁ ↔ f ∈ F₂) : F₁ = F₂ :=
  SetLike.ext h

@[simp] theorem mem_carrier {f : X → ℝ} : f ∈ F.carrier ↔ f ∈ F := Iff.rfl

@[simp, grind =] theorem mem_mk {c : Set (X → ℝ)} {h₁ h₂ h₃ h₄} {f : X → ℝ} :
    f ∈ (⟨c, h₁, h₂, h₃, h₄⟩ : BishopTopology X) ↔ f ∈ c := Iff.rfl

@[simp] theorem const_mem (F : BishopTopology X) (c : ℝ) : Function.const X c ∈ F := F.const_mem' c

@[simp] theorem zero_mem (F : BishopTopology X) : (0 : X → ℝ) ∈ F := F.const_mem 0

@[simp] theorem one_mem (F : BishopTopology X) : (1 : X → ℝ) ∈ F := F.const_mem 1

theorem add_mem {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) : f + g ∈ F := F.add_mem' hf hg

theorem bic_comp_mem {φ : ℝ → ℝ} (hφ : φ ∈ bicRealSet) {f : X → ℝ} (hf : f ∈ F) : φ ∘ f ∈ F :=
  F.bic_comp_mem' hφ hf

theorem continuous_comp_mem {φ : ℝ → ℝ} (hφ : Continuous φ) {f : X → ℝ} (hf : f ∈ F) :
    φ ∘ f ∈ F := F.bic_comp_mem (mem_bicRealSet_iff_continuous.mpr hφ) hf

theorem uniformApprox_mem {f : X → ℝ} (hf : UniformApproxBy (F : Set (X → ℝ)) f) : f ∈ F :=
  F.uniformApprox_mem' hf

/-- `h : X → Y` is a *Bishop morphism* from `F` to `G` if `g ∘ h ∈ F` for every `g ∈ G`. -/
@[expose]
def IsMor (F : BishopTopology X) (G : BishopTopology Y) (h : X → Y) : Prop := ∀ g ∈ G, g ∘ h ∈ F

theorem isMor_def (F : BishopTopology X) (G : BishopTopology Y) (h : X → Y) :
    F.IsMor G h = (∀ g ∈ G, g ∘ h ∈ F) := rfl

theorem isMor_iff {h : X → Y} : F.IsMor G h ↔ ∀ g ∈ G, g ∘ h ∈ F := Iff.rfl

/-- `h : X → Y` is an *open Bishop morphism* if `h ∈ Mor(F, G)` and every `f ∈ F` factors as
`g ∘ h` with `g ∈ G`. -/
@[expose]
def IsOpenMor (F : BishopTopology X) (G : BishopTopology Y) (h : X → Y) : Prop :=
  F.IsMor G h ∧ ∀ f ∈ F, ∃ g ∈ G, f = g ∘ h

theorem isOpenMor_def (F : BishopTopology X) (G : BishopTopology Y) (h : X → Y) :
    F.IsOpenMor G h = (F.IsMor G h ∧ ∀ f ∈ F, ∃ g ∈ G, f = g ∘ h) := rfl

theorem isOpenMor_iff {h : X → Y} :
    F.IsOpenMor G h ↔ F.IsMor G h ∧ ∀ f ∈ F, ∃ g ∈ G, f = g ∘ h := Iff.rfl

/-- Every open Bishop morphism is a Bishop morphism. -/
theorem IsOpenMor.isMor {h : X → Y} (hh : F.IsOpenMor G h) : F.IsMor G h := hh.1

/-- The identity map on `X` is a Bishop morphism from `F` to `F`. -/
theorem IsMor.id (F : BishopTopology X) : F.IsMor F _root_.id := fun _ hg ↦ hg

/-- Composition of Bishop morphisms is a Bishop morphism. -/
theorem IsMor.comp {h₂ : Y → Z} {h₁ : X → Y} (hh₂ : G.IsMor H h₂) (hh₁ : F.IsMor G h₁) :
    F.IsMor H (h₂ ∘ h₁) := fun g hg ↦ hh₁ (g ∘ h₂) (hh₂ g hg)

/-- Every constant map `X → Y` is a Bishop morphism from `F` to `G`. -/
theorem isMor_const (F : BishopTopology X) (G : BishopTopology Y) (y₀ : Y) :
    F.IsMor G (Function.const X y₀) := fun g _ ↦ F.const_mem (g y₀)

/-- For `e : X ≃ Y` in `Mor(F, G)`, `e.symm ∈ Mor(G, F)` iff `e` is an open Bishop morphism. -/
theorem isMor_invFun_iff_isOpenMor (e : X ≃ Y) (he : F.IsMor G e) :
    G.IsMor F e.symm ↔ F.IsOpenMor G e := by
  refine ⟨fun hsym ↦ ⟨he, fun f hf ↦ ⟨f ∘ e.symm, hsym f hf, ?_⟩⟩, fun ⟨_, hopen⟩ f hf ↦ ?_⟩
  · ext x; simp
  · obtain ⟨g, hgG, rfl⟩ := hopen f hf
    have hge : (g ∘ e) ∘ e.symm = g := by ext y; simp
    rwa [hge]
end Basic

end BishopTopology

/-! ### Bundled Bishop morphisms and Bishop isomorphisms -/

/-- Bundled Bishop morphism `(X, F) → (Y, G)` between types equipped with Bishop topologies. -/
structure BishopHom {X : Type u} {Y : Type v} (F : BishopTopology X) (G : BishopTopology Y) where
  /-- The underlying function `X → Y`. -/
  toFun : X → Y
  /-- The underlying function is a Bishop morphism from `F` to `G`. -/
  isMor' : F.IsMor G toFun

namespace BishopHom
variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type u'}
variable {F : BishopTopology X} {G : BishopTopology Y} {H : BishopTopology Z}
  {K : BishopTopology W}

/-- `FunLike` instance for bundled Bishop morphisms `BishopHom F G`. -/
instance instFunLike : FunLike (BishopHom F G) X Y where
  coe := BishopHom.toFun
  coe_injective φ ψ h := by cases φ; cases ψ; congr

@[ext] theorem ext {φ ψ : BishopHom F G} (h : ∀ x : X, φ x = ψ x) : φ = ψ := DFunLike.ext φ ψ h

@[simp] theorem coe_mk (f : X → Y) (hf : F.IsMor G f) : ⇑(⟨f, hf⟩ : BishopHom F G) = f := rfl

theorem isMor (φ : BishopHom F G) : F.IsMor G φ := φ.isMor'

/-- The identity `BishopHom` on `(X, F)`. -/
@[expose]
protected def id (F : BishopTopology X) : BishopHom F F := ⟨_root_.id, BishopTopology.IsMor.id F⟩

theorem id_def (F : BishopTopology X) :
    BishopHom.id F = ⟨_root_.id, BishopTopology.IsMor.id F⟩ := rfl

@[simp, grind =] theorem id_apply (F : BishopTopology X) (x : X) : BishopHom.id F x = x := rfl

/-- Composition of bundled Bishop morphisms. -/
@[expose]
def comp (ψ : BishopHom G H) (φ : BishopHom F G) : BishopHom F H := ⟨ψ ∘ φ, ψ.isMor.comp φ.isMor⟩

theorem comp_def (ψ : BishopHom G H) (φ : BishopHom F G) :
    ψ.comp φ = ⟨ψ ∘ φ, ψ.isMor.comp φ.isMor⟩ := rfl

@[simp, grind =] theorem comp_apply (ψ : BishopHom G H) (φ : BishopHom F G) (x : X) :
    ψ.comp φ x = ψ (φ x) := rfl

@[simp] theorem comp_assoc (ξ : BishopHom H K) (ψ : BishopHom G H) (φ : BishopHom F G) :
    (ξ.comp ψ).comp φ = ξ.comp (ψ.comp φ) := rfl

@[simp] theorem comp_id (φ : BishopHom F G) : φ.comp (BishopHom.id F) = φ := ext fun _ ↦ rfl

@[simp] theorem id_comp (φ : BishopHom F G) : (BishopHom.id G).comp φ = φ := ext fun _ ↦ rfl

/-- Constant bundled `BishopHom` taking every point of `X` to `y₀ : Y`. -/
@[expose]
def const (F : BishopTopology X) (G : BishopTopology Y) (y₀ : Y) : BishopHom F G :=
  ⟨Function.const X y₀, BishopTopology.isMor_const F G y₀⟩

theorem const_def (F : BishopTopology X) (G : BishopTopology Y) (y₀ : Y) :
    const F G y₀ = ⟨Function.const X y₀, BishopTopology.isMor_const F G y₀⟩ := rfl

@[simp, grind =] theorem const_apply (F : BishopTopology X) (G : BishopTopology Y) (y₀ : Y)
    (x : X) : const F G y₀ x = y₀ := rfl
end BishopHom

/-- Bundled *Bishop isomorphism* `(X, F) ≃ (Y, G)`: an equivalence `X ≃ Y` that is a Bishop
morphism in both directions. -/
structure BishopEquiv {X : Type u} {Y : Type v} (F : BishopTopology X) (G : BishopTopology Y)
    extends X ≃ Y where
  /-- The forward function is a Bishop morphism from `F` to `G`. -/
  isMor_toFun : F.IsMor G toFun
  /-- The inverse function is a Bishop morphism from `G` to `F`. -/
  isMor_invFun : G.IsMor F invFun

namespace BishopEquiv
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {F : BishopTopology X} {G : BishopTopology Y} {H : BishopTopology Z}

/-- `EquivLike` instance for `BishopEquiv F G`. -/
instance instEquivLike : EquivLike (BishopEquiv F G) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.ext (congrFun h₁)

@[ext] theorem ext {e₁ e₂ : BishopEquiv F G} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem toEquiv_apply (e : BishopEquiv F G) (x : X) : e.toEquiv x = e x := rfl

theorem isMor (e : BishopEquiv F G) : F.IsMor G e := e.isMor_toFun

/-- Forgetful coercion of a `BishopEquiv` to a `BishopHom`. -/
@[expose]
def toBishopHom (e : BishopEquiv F G) : BishopHom F G := ⟨e, e.isMor⟩

@[simp] theorem toBishopHom_apply (e : BishopEquiv F G) (x : X) : e.toBishopHom x = e x := rfl

/-- Identity `BishopEquiv` on `(X, F)`. -/
@[expose]
def refl (F : BishopTopology X) : BishopEquiv F F :=
  ⟨Equiv.refl X, BishopTopology.IsMor.id F, BishopTopology.IsMor.id F⟩

theorem refl_def (F : BishopTopology X) :
    refl F = ⟨Equiv.refl X, BishopTopology.IsMor.id F, BishopTopology.IsMor.id F⟩ := rfl

@[simp, grind =] theorem refl_apply (F : BishopTopology X) (x : X) : refl F x = x := rfl

/-- Inverse `BishopEquiv` of `e : BishopEquiv F G`. -/
@[expose]
def symm (e : BishopEquiv F G) : BishopEquiv G F := ⟨e.toEquiv.symm, e.isMor_invFun, e.isMor_toFun⟩

theorem symm_def (e : BishopEquiv F G) :
    e.symm = ⟨e.toEquiv.symm, e.isMor_invFun, e.isMor_toFun⟩ := rfl

@[simp] theorem toEquiv_symm_apply (e : BishopEquiv F G) (y : Y) : e.toEquiv.symm y = e.symm y :=
  rfl

@[simp] theorem symm_symm (e : BishopEquiv F G) : e.symm.symm = e := rfl

@[simp] theorem refl_symm_apply (F : BishopTopology X) (x : X) : (refl F).symm x = x := rfl

@[simp] theorem apply_symm_apply (e : BishopEquiv F G) (y : Y) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] theorem symm_apply_apply (e : BishopEquiv F G) (x : X) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

/-- Composition of `e₁ : BishopEquiv F G` followed by `e₂ : BishopEquiv G H`. -/
@[expose]
def trans (e₁ : BishopEquiv F G) (e₂ : BishopEquiv G H) : BishopEquiv F H :=
  ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isMor_toFun.comp e₁.isMor_toFun,
    e₁.isMor_invFun.comp e₂.isMor_invFun⟩

theorem trans_def (e₁ : BishopEquiv F G) (e₂ : BishopEquiv G H) :
    e₁.trans e₂ = ⟨e₁.toEquiv.trans e₂.toEquiv, e₂.isMor_toFun.comp e₁.isMor_toFun,
      e₁.isMor_invFun.comp e₂.isMor_invFun⟩ := rfl

@[simp, grind =] theorem trans_apply (e₁ : BishopEquiv F G) (e₂ : BishopEquiv G H) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp, grind =] theorem trans_symm_apply (e₁ : BishopEquiv F G) (e₂ : BishopEquiv G H) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

theorem isOpenMor (e : BishopEquiv F G) : F.IsOpenMor G e :=
  (BishopTopology.isMor_invFun_iff_isOpenMor e.toEquiv e.isMor).mp e.isMor_invFun

/-- Construct a `BishopEquiv F G` from a bijective open Bishop morphism `h : X → Y`. -/
@[expose]
noncomputable def ofBijectiveIsOpenMor {h : X → Y} (hb : Bijective h) (ho : F.IsOpenMor G h) :
    BishopEquiv F G :=
  ⟨Equiv.ofBijective h hb, ho.isMor,
    (BishopTopology.isMor_invFun_iff_isOpenMor (Equiv.ofBijective h hb) ho.isMor).mpr ho⟩

@[simp] theorem ofBijectiveIsOpenMor_apply {h : X → Y} (hb : Bijective h) (ho : F.IsOpenMor G h)
    (x : X) : ofBijectiveIsOpenMor hb ho x = h x := rfl

@[simp] theorem ofBijectiveIsOpenMor_symm_apply {h : X → Y} (hb : Bijective h)
    (ho : F.IsOpenMor G h) (y : Y) :
    (ofBijectiveIsOpenMor hb ho).symm y = (Equiv.ofBijective h hb).symm y := rfl
end BishopEquiv

/-! ### Standard real Bishop topology, algebra-lattice closure, and complete lattice -/

namespace BishopTopology

section AlgebraLatticeBounded
variable {X : Type u} {F : BishopTopology X}

/-- The Euclidean Bishop topology `Bic(ℝ)` on `ℝ`. -/
@[expose]
def bicReal : BishopTopology ℝ :=
  ⟨bicRealSet, const_mem_bicRealSet, fun {_ _} ↦ add_mem_bicRealSet,
    fun {_} hφ {_} hf ↦ comp_mem_bicRealSet hφ hf, fun {_} ↦ uniformApproxBy_mem_bicRealSet⟩

theorem mem_bicReal_iff_mem_bicRealSet {φ : ℝ → ℝ} : φ ∈ bicReal ↔ φ ∈ bicRealSet := Iff.rfl

@[simp, grind =] theorem mem_bicReal_iff_continuous {φ : ℝ → ℝ} : φ ∈ bicReal ↔ Continuous φ :=
  mem_bicRealSet_iff_continuous

/-- Representability of Bishop-continuous functions: `f ∈ Mor(F, bicReal) ↔ f ∈ F`. -/
@[simp, grind =] theorem isMor_bicReal_iff {f : X → ℝ} : F.IsMor bicReal f ↔ f ∈ F :=
  ⟨fun h ↦ h _root_.id id_mem_bicRealSet,
   fun hf _ hg ↦ F.bic_comp_mem (mem_bicReal_iff_mem_bicRealSet.mp hg) hf⟩

/-- Every Bishop topology is closed under pointwise negation. -/
theorem neg_mem {f : X → ℝ} (hf : f ∈ F) : -f ∈ F := F.continuous_comp_mem continuous_neg hf

/-- Every Bishop topology is closed under pointwise subtraction. -/
theorem sub_mem {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) : f - g ∈ F :=
  sub_eq_add_neg f g ▸ F.add_mem hf (F.neg_mem hg)

/-- Every Bishop topology is closed under real scalar multiplication. -/
theorem smul_mem (c : ℝ) {f : X → ℝ} (hf : f ∈ F) : c • f ∈ F :=
  F.continuous_comp_mem (continuous_const.smul continuous_id) hf

/-- Every Bishop topology is closed under pointwise absolute value. -/
theorem abs_mem {f : X → ℝ} (hf : f ∈ F) : |f| ∈ F := F.bic_comp_mem abs_mem_bicRealSet hf

/-- Every Bishop topology is closed under pointwise squaring. -/
theorem sq_mem {f : X → ℝ} (hf : f ∈ F) : f ^ 2 ∈ F := F.continuous_comp_mem (continuous_pow 2) hf

/-- Every Bishop topology is closed under natural-number powers. -/
theorem pow_mem {f : X → ℝ} (hf : f ∈ F) (n : ℕ) : f ^ n ∈ F :=
  F.continuous_comp_mem (continuous_pow n) hf

/-- Every Bishop topology is closed under pointwise multiplication. -/
theorem mul_mem {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) : f * g ∈ F := by
  have hpol : f * g = (1 / 2 : ℝ) • ((f + g) ^ 2 - f ^ 2 - g ^ 2) := by
    ext x
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [hpol]; exact F.smul_mem (1 / 2)
    (F.sub_mem (F.sub_mem (F.sq_mem (F.add_mem hf hg)) (F.sq_mem hf)) (F.sq_mem hg))

/-- Every Bishop topology is closed under pointwise binary suprema `f ⊔ g`. -/
theorem sup_mem {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) : f ⊔ g ∈ F := by
  have hsup : f ⊔ g = (1 / 2 : ℝ) • (f + g + |f - g|) := by
    ext x
    simp only [Pi.sup_apply, Pi.smul_apply, Pi.add_apply, Pi.abs_apply, Pi.sub_apply, smul_eq_mul]
    rcases le_total (f x) (g x) with hle | hge
    · rw [sup_eq_right.mpr hle, abs_of_nonpos (by linarith)]; ring
    · rw [sup_eq_left.mpr hge, abs_of_nonneg (by linarith)]; ring
  rw [hsup]; exact F.smul_mem (1 / 2) (F.add_mem (F.add_mem hf hg) (F.abs_mem (F.sub_mem hf hg)))

/-- Every Bishop topology is closed under pointwise binary infima `f ⊓ g`. -/
theorem inf_mem {f g : X → ℝ} (hf : f ∈ F) (hg : g ∈ F) : f ⊓ g ∈ F := by
  have hinf : f ⊓ g = -(-f ⊔ -g) := by
    ext x; simp only [Pi.inf_apply, Pi.neg_apply, Pi.sup_apply]; rw [neg_sup, neg_neg, neg_neg]
  rw [hinf]; exact F.neg_mem (F.sup_mem (F.neg_mem hf) (F.neg_mem hg))

/-- A Bishop topology `F` on `X` viewed as an `ℝ`-subalgebra of `X → ℝ`. -/
@[expose]
def toSubalgebra (F : BishopTopology X) : Subalgebra ℝ (X → ℝ) :=
  ⟨⟨⟨⟨F, F.mul_mem⟩, F.one_mem⟩, F.add_mem, F.zero_mem⟩, F.const_mem⟩

@[simp] theorem coe_toSubalgebra (F : BishopTopology X) :
    (F.toSubalgebra : Set (X → ℝ)) = F := rfl

@[simp] theorem mem_toSubalgebra {f : X → ℝ} : f ∈ F.toSubalgebra ↔ f ∈ F := Iff.rfl

/-- A real-valued function `f : X → ℝ` is bounded if `∃ M ≥ 0, ∀ x : X, |f x| ≤ M`. -/
@[expose]
def IsBoundedRealFun {X : Type u} (f : X → ℝ) : Prop := ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M

theorem isBoundedRealFun_def {X : Type u} (f : X → ℝ) :
    IsBoundedRealFun f = (∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M) := rfl

theorem isBoundedRealFun_iff {X : Type u} {f : X → ℝ} :
    IsBoundedRealFun f ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |f x| ≤ M := Iff.rfl

theorem isBoundedRealFun_const (c : ℝ) : IsBoundedRealFun (Function.const X c) :=
  ⟨|c|, abs_nonneg c, fun _ ↦ le_rfl⟩

theorem IsBoundedRealFun.add {f g : X → ℝ} (hf : IsBoundedRealFun f) (hg : IsBoundedRealFun g) :
    IsBoundedRealFun (f + g) := by
  obtain ⟨M₁, hM₁, hfM⟩ := hf; obtain ⟨M₂, hM₂, hgM⟩ := hg
  exact ⟨M₁ + M₂, add_nonneg hM₁ hM₂,
    fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hfM x) (hgM x))⟩

theorem IsBoundedRealFun.bic_comp {φ : ℝ → ℝ} (hφ : φ ∈ bicRealSet) {f : X → ℝ}
    (hf : IsBoundedRealFun f) : IsBoundedRealFun (φ ∘ f) := by
  obtain ⟨M, hM, hfM⟩ := hf
  have hcont : Continuous fun t : ℝ ↦ |φ t| :=
    continuous_abs.comp (mem_bicRealSet_iff_continuous.mp hφ)
  have hne : (Set.Icc (-M) M).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  exact ⟨|φ t₀|, abs_nonneg _, fun x ↦ ht₀ (abs_le.mp (hfM x))⟩

/-- The bounded Bishop topology `F* = F ∩ ℬ(X)` associated to `F : BishopTopology X`. -/
@[expose]
def bounded (F : BishopTopology X) : BishopTopology X where
  carrier := {f ∈ (F : Set (X → ℝ)) | IsBoundedRealFun f}
  const_mem' c := ⟨F.const_mem c, isBoundedRealFun_const c⟩
  add_mem' {_ _} hf hg := ⟨F.add_mem hf.1 hg.1, hf.2.add hg.2⟩
  bic_comp_mem' {_} hφ {_} hf := ⟨F.bic_comp_mem hφ hf.1, hf.2.bic_comp hφ⟩
  uniformApprox_mem' {f} hf := by
    refine ⟨F.uniformApprox_mem (hf.mono (sep_subset _ _)), ?_⟩
    obtain ⟨g, ⟨_, M, hM, hgM⟩, hgf⟩ := hf 1 zero_lt_one
    refine ⟨M + 1, by linarith, fun x ↦ ?_⟩
    have hsub : |f x| ≤ |g x| + |g x - f x| := by
      simpa only [sub_sub_cancel] using abs_sub (g x) (g x - f x)
    exact hsub.trans (add_le_add (hgM x) (hgf x))

theorem bounded_def (F : BishopTopology X) :
    (F.bounded : Set (X → ℝ)) = {f ∈ (F : Set (X → ℝ)) | IsBoundedRealFun f} := rfl

@[simp, grind =] theorem mem_bounded_iff {f : X → ℝ} :
    f ∈ F.bounded ↔ f ∈ F ∧ IsBoundedRealFun f := Iff.rfl

/-- The trivial (constant) Bishop topology `Const(X)` consisting of constant functions `X → ℝ`. -/
@[expose]
def const (X : Type u) : BishopTopology X where
  carrier := {f : X → ℝ | ∃ c : ℝ, f = Function.const X c}
  const_mem' c := ⟨c, rfl⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, rfl⟩
  bic_comp_mem' := by rintro φ _ _ ⟨a, rfl⟩; exact ⟨φ a, rfl⟩
  uniformApprox_mem' {f} hf := by
    by_cases hX : Nonempty X
    · obtain ⟨x₀⟩ := hX; refine ⟨f x₀, funext fun x ↦ ?_⟩
      suffices hzero : |f x - f x₀| ≤ 0 from sub_eq_zero.mp (abs_nonpos_iff.mp hzero)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨c, rfl⟩, hc⟩ := hf (ε / 2) (half_pos hε)
      have hx := hc x; have hx₀ := hc x₀; simp only [Function.const_apply] at hx hx₀
      have htri : |f x - f x₀| ≤ |c - f x₀| + |c - f x| := by
        simpa only [sub_sub_sub_cancel_left] using abs_sub (c - f x₀) (c - f x)
      linarith
    · rw [not_nonempty_iff] at hX; exact ⟨0, funext fun x ↦ hX.elim x⟩

@[grind =] theorem mem_const_iff {f : X → ℝ} :
    f ∈ const X ↔ ∃ c : ℝ, f = Function.const X c := Iff.rfl

/-- The finest (discrete) Bishop topology `ℝ^X` containing all functions `X → ℝ`. -/
@[expose]
def top (X : Type u) : BishopTopology X :=
  ⟨Set.univ, fun _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _,
    fun _ _ ↦ mem_univ _⟩

@[simp] theorem mem_top (f : X → ℝ) : f ∈ top X := mem_univ f

/-- Binary intersection of two Bishop topologies on `X`. -/
@[expose, instance_reducible] def infTopology (F₁ F₂ : BishopTopology X) : BishopTopology X :=
  ⟨(F₁ : Set (X → ℝ)) ∩ F₂, fun c ↦ ⟨F₁.const_mem c, F₂.const_mem c⟩,
    fun {_ _} hf hg ↦ ⟨F₁.add_mem hf.1 hg.1, F₂.add_mem hf.2 hg.2⟩,
    fun {_} hφ {_} hf ↦ ⟨F₁.bic_comp_mem hφ hf.1, F₂.bic_comp_mem hφ hf.2⟩,
    fun {_} hf ↦ ⟨F₁.uniformApprox_mem (hf.mono inter_subset_left),
      F₂.uniformApprox_mem (hf.mono inter_subset_right)⟩⟩

/-- Arbitrary intersection of a set of Bishop topologies on `X`. -/
@[expose, instance_reducible] def sInfTopology (𝒮 : Set (BishopTopology X)) : BishopTopology X :=
  ⟨⋂ P ∈ 𝒮, (P : Set (X → ℝ)), fun c ↦ mem_iInter₂.mpr fun P _ ↦ P.const_mem c,
    fun {_ _} hf hg ↦ mem_iInter₂.mpr fun P hP ↦
      P.add_mem (mem_iInter₂.mp hf P hP) (mem_iInter₂.mp hg P hP),
    fun {_} hφ {_} hf ↦ mem_iInter₂.mpr fun P hP ↦ P.bic_comp_mem hφ (mem_iInter₂.mp hf P hP),
    fun {_} hf ↦ mem_iInter₂.mpr fun P hP ↦
      P.uniformApprox_mem (hf.mono (biInter_subset_of_mem hP))⟩

/-- Complete lattice structure on `BishopTopology X` ordered by inclusion, with bottom
`BishopTopology.const X` and top `BishopTopology.top X`. -/
instance instCompleteLattice : CompleteLattice (BishopTopology X) where
  __ := PartialOrder.ofSetLike (BishopTopology X)
  top := top X; le_top _ _ _ := mem_univ _
  bot := const X; bot_le P := by rintro _ ⟨c, rfl⟩; exact P.const_mem c
  inf := infTopology
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  sInf := sInfTopology
  isGLB_sInf _ := ⟨fun P hP _ hf ↦ mem_iInter₂.mp hf P hP,
    fun _ hP _ hf ↦ mem_iInter₂.mpr fun Q hQ ↦ hP hQ hf⟩
  sup F₁ F₂ := sInfTopology {P : BishopTopology X | F₁ ≤ P ∧ F₂ ≤ P}
  le_sup_left _ _ _ hf := mem_iInter₂.mpr fun _ hP ↦ hP.1 hf
  le_sup_right _ _ _ hf := mem_iInter₂.mpr fun _ hP ↦ hP.2 hf
  sup_le _ _ P h₁ h₂ _ hf := mem_iInter₂.mp hf P ⟨h₁, h₂⟩
  sSup 𝒮 := sInfTopology {P : BishopTopology X | ∀ Q ∈ 𝒮, Q ≤ P}
  isLUB_sSup _ := ⟨fun Q hQ _ hf ↦ mem_iInter₂.mpr fun _ hP ↦ hP Q hQ hf,
    fun P hP _ hf ↦ mem_iInter₂.mp hf P hP⟩

/-- `BishopTopology X` is inhabited by `⊥ = const X`. -/
instance instInhabited : Inhabited (BishopTopology X) := ⟨⊥⟩

/-- The bottom Bishop topology on `X` is the constant topology `const X`. -/
theorem bot_eq_const : (⊥ : BishopTopology X) = const X := rfl

/-- The top Bishop topology on `X` is the discrete topology `top X`. -/
theorem top_eq_top : (⊤ : BishopTopology X) = top X := rfl

/-- Every bounded Bishop topology `F.bounded` contains the constant topology `const X`. -/
theorem const_le_bounded (F : BishopTopology X) : const X ≤ F.bounded := bot_le

/-- The bounded subfamily `F.bounded` is coarser than `F`. -/
theorem bounded_le (F : BishopTopology X) : F.bounded ≤ F := fun _ hf ↦ hf.1

@[simp] theorem coe_sInf (𝒮 : Set (BishopTopology X)) :
    ((sInf 𝒮 : BishopTopology X) : Set (X → ℝ)) = ⋂ P ∈ 𝒮, (P : Set (X → ℝ)) := rfl

@[simp, grind =] theorem mem_sInf {𝒮 : Set (BishopTopology X)} {f : X → ℝ} :
    f ∈ sInf 𝒮 ↔ ∀ P ∈ 𝒮, f ∈ P := mem_iInter₂

@[simp, grind =] theorem mem_inf {F₁ F₂ : BishopTopology X} {f : X → ℝ} :
    f ∈ F₁ ⊓ F₂ ↔ f ∈ F₁ ∧ f ∈ F₂ := Iff.rfl
end AlgebraLatticeBounded

/-! ### Inductive generation, initial/subspace topologies, and products -/

section GenerationAndProduct
variable {X : Type u} {Y : Type v} {Z : Type w} {A : Type u'} {Z₁ : Type v'} {Z₂ : Type w'}
variable {F : BishopTopology X} {G : BishopTopology Y} {H : BishopTopology Z}

/-- Inductive generation of the least Bishop topology on `X` containing `F₀ : Set (X → ℝ)`. -/
inductive IndGenerate {X : Type u} (F₀ : Set (X → ℝ)) : (X → ℝ) → Prop
  /-- Every generator in `F₀` belongs to `IndGenerate F₀`. -/
  | of_mem {f : X → ℝ} : f ∈ F₀ → IndGenerate F₀ f
  /-- (`BS₁`) Every constant function `X → ℝ` belongs to `IndGenerate F₀`. -/
  | const (c : ℝ) : IndGenerate F₀ (Function.const X c)
  /-- (`BS₂`) Pointwise sums belong to `IndGenerate F₀`. -/
  | add {f g : X → ℝ} : IndGenerate F₀ f → IndGenerate F₀ g → IndGenerate F₀ (f + g)
  /-- (`BS₃`) Post-composition with `φ ∈ bicRealSet` preserves `IndGenerate F₀`. -/
  | bic_comp {φ : ℝ → ℝ} :
      φ ∈ bicRealSet → ∀ {f : X → ℝ}, IndGenerate F₀ f → IndGenerate F₀ (φ ∘ f)
  /-- (`BS₄`) Countable dyadic uniform limits of sequences in `IndGenerate F₀` belong to
  `IndGenerate F₀`. -/
  | dyadic_approx {g : ℕ → X → ℝ} {f : X → ℝ} :
      (∀ n : ℕ, IndGenerate F₀ (g n)) →
      (∀ n : ℕ, UniformApproxWithin (g n) f ((1 / 2 : ℝ) ^ (n + 1))) →
      IndGenerate F₀ f

/-- The least Bishop topology `⋁ F₀` on `X` generated by a subbase `F₀ : Set (X → ℝ)`. -/
@[expose]
def generate {X : Type u} (F₀ : Set (X → ℝ)) : BishopTopology X :=
  ⟨{f : X → ℝ | IndGenerate F₀ f}, IndGenerate.const, fun {_ _} ↦ IndGenerate.add,
    fun {_} hφ {_} hf ↦ IndGenerate.bic_comp hφ hf, fun {_} hf ↦ by
      choose g hg₁ hg₂ using uniformApproxBy_iff_dyadic.mp hf
      exact IndGenerate.dyadic_approx hg₁ hg₂⟩

theorem mem_generate_iff_indGenerate {F₀ : Set (X → ℝ)} {f : X → ℝ} :
    f ∈ generate F₀ ↔ IndGenerate F₀ f := Iff.rfl

theorem subset_generate (F₀ : Set (X → ℝ)) : F₀ ⊆ (generate F₀ : Set (X → ℝ)) :=
  fun _ hf ↦ IndGenerate.of_mem hf

/-- Universal property of `generate F₀`: `generate F₀ ≤ P` if and only if `F₀ ⊆ P`. -/
@[simp, grind =] theorem generate_le_iff {F₀ : Set (X → ℝ)} {P : BishopTopology X} :
    generate F₀ ≤ P ↔ F₀ ⊆ (P : Set (X → ℝ)) := by
  refine ⟨fun h ↦ (subset_generate F₀).trans h, fun h _ hf ↦ ?_⟩
  induction hf with
  | of_mem h₀ => exact h h₀
  | const c => exact P.const_mem c
  | add _ _ ih₁ ih₂ => exact P.add_mem ih₁ ih₂
  | bic_comp hφ _ ih => exact P.bic_comp_mem hφ ih
  | dyadic_approx _ happrox ih =>
    exact P.uniformApprox_mem (uniformApproxBy_iff_dyadic.mpr fun n ↦ ⟨_, ih n, happrox n⟩)

/-- `generate F₀` coincides with the intersection `sInf` of all Bishop topologies containing
`F₀`. -/
theorem generate_eq_sInf (F₀ : Set (X → ℝ)) :
    generate F₀ = sInf {P : BishopTopology X | F₀ ⊆ (P : Set (X → ℝ))} :=
  le_antisymm (le_sInf fun _ hP ↦ generate_le_iff.mpr hP) (sInf_le (subset_generate F₀))

theorem generate_mono {F₀ G₀ : Set (X → ℝ)} (h : F₀ ⊆ G₀) : generate F₀ ≤ generate G₀ :=
  generate_le_iff.mpr (h.trans (subset_generate G₀))

/-- Galois insertion between `Set (X → ℝ)` and `BishopTopology X` given by `generate` and coercion
to `Set (X → ℝ)`. -/
@[expose]
def giGenerate (X : Type u) :
    GaloisInsertion (generate : Set (X → ℝ) → BishopTopology X)
      ((↑) : BishopTopology X → Set (X → ℝ)) :=
  ⟨fun F₀ _ ↦ generate F₀, fun _ _ ↦ generate_le_iff, fun _ ↦ subset_generate _, fun _ _ ↦ rfl⟩

@[simp] theorem generate_coe (F : BishopTopology X) : generate (F : Set (X → ℝ)) = F :=
  (giGenerate X).l_u_eq F

@[simp] theorem generate_empty : generate (∅ : Set (X → ℝ)) = const X := (giGenerate X).gc.l_bot

/-- Final (coinduced) Bishop topology along `h : X → Y`, consisting of `g : Y → ℝ` with
`g ∘ h ∈ F`. -/
@[expose]
def coinduced (h : X → Y) (F : BishopTopology X) : BishopTopology Y :=
  ⟨{g : Y → ℝ | g ∘ h ∈ F}, fun c ↦ F.const_mem c, fun {_ _} hg₁ hg₂ ↦ F.add_mem hg₁ hg₂,
    fun {_} hφ {_} hg ↦ F.bic_comp_mem hφ hg, fun {_} hg ↦ F.uniformApprox_mem fun ε hε ↦
      let ⟨g', hg'F, hg'⟩ := hg ε hε; ⟨g' ∘ h, hg'F, fun x ↦ hg' (h x)⟩⟩

theorem coinduced_def (h : X → Y) (F : BishopTopology X) :
    (coinduced h F : Set (Y → ℝ)) = {g : Y → ℝ | g ∘ h ∈ F} := rfl

@[simp, grind =] theorem mem_coinduced_iff {h : X → Y} {g : Y → ℝ} :
    g ∈ coinduced h F ↔ g ∘ h ∈ F := Iff.rfl

/-- Initial (induced) Bishop topology `ι*(F) = ⋁ {f ∘ ι | f ∈ F}` pulled back along `ι : A → X`. -/
@[expose]
def induced (ι : A → X) (F : BishopTopology X) : BishopTopology A :=
  generate ((· ∘ ι) '' (F : Set (X → ℝ)))

theorem induced_def (ι : A → X) (F : BishopTopology X) :
    F.induced ι = generate ((· ∘ ι) '' (F : Set (X → ℝ))) := rfl

/-- Relative (subspace) Bishop topology `F|_S` on a subset `S : Set X`. -/
@[expose]
def subspace (F : BishopTopology X) (S : Set X) : BishopTopology S := F.induced ((↑) : S → X)

theorem subspace_def (F : BishopTopology X) (S : Set X) : F.subspace S = F.induced ((↑) : S → X) :=
  rfl

/-- Binary product Bishop topology `F × G` on `X × Y`. -/
@[expose]
def prod (F : BishopTopology X) (G : BishopTopology Y) : BishopTopology (X × Y) :=
  generate (((· ∘ Prod.fst) '' (F : Set (X → ℝ))) ∪ ((· ∘ Prod.snd) '' (G : Set (Y → ℝ))))

theorem prod_def (F : BishopTopology X) (G : BishopTopology Y) :
    F.prod G =
      generate (((· ∘ Prod.fst) '' (F : Set (X → ℝ))) ∪ ((· ∘ Prod.snd) '' (G : Set (Y → ℝ)))) :=
  rfl

/-- Subbase lifting of Bishop morphisms into `generate G₀`. -/
theorem isMor_generate_iff {G₀ : Set (Y → ℝ)} {h : X → Y} :
    F.IsMor (generate G₀) h ↔ ∀ g₀ ∈ G₀, g₀ ∘ h ∈ F := by
  change generate G₀ ≤ coinduced h F ↔ G₀ ⊆ (coinduced h F : Set (Y → ℝ)); exact generate_le_iff

/-- The Euclidean Bishop topology `bicReal` on `ℝ` is generated by `{id}`. -/
theorem bicReal_eq_generate_id : bicReal = generate {(_root_.id : ℝ → ℝ)} :=
  le_antisymm
    (fun _ hφ ↦ (generate {(_root_.id : ℝ → ℝ)}).bic_comp_mem
      (mem_bicReal_iff_mem_bicRealSet.mp hφ) (subset_generate _ (mem_singleton _)))
    (generate_le_iff.mpr (singleton_subset_iff.mpr id_mem_bicRealSet))

/-- Subbase formula for products of generated Bishop topologies. -/
theorem generate_prod_generate (F₀ : Set (X → ℝ)) (G₀ : Set (Y → ℝ)) :
    (generate F₀).prod (generate G₀) =
      generate (((· ∘ Prod.fst) '' F₀) ∪ ((· ∘ Prod.snd) '' G₀)) := by
  set S : Set (X × Y → ℝ) := ((· ∘ Prod.fst) '' F₀) ∪ ((· ∘ Prod.snd) '' G₀)
  refine le_antisymm ?_ (generate_mono (union_subset_union (image_mono (subset_generate F₀))
    (image_mono (subset_generate G₀))))
  rw [prod, generate_le_iff, union_subset_iff]
  have hfst : (generate S).IsMor (generate F₀) Prod.fst :=
    isMor_generate_iff.mpr fun f₀ hf₀ ↦ subset_generate S (Or.inl ⟨f₀, hf₀, rfl⟩)
  have hsnd : (generate S).IsMor (generate G₀) Prod.snd :=
    isMor_generate_iff.mpr fun g₀ hg₀ ↦ subset_generate S (Or.inr ⟨g₀, hg₀, rfl⟩)
  exact ⟨by rintro _ ⟨f, hf, rfl⟩; exact hfst f hf, by rintro _ ⟨g, hg, rfl⟩; exact hsnd g hg⟩

/-- `bicReal.prod bicReal` on `ℝ × ℝ` is generated by `{Prod.fst, Prod.snd}`. -/
theorem bicReal_prod_bicReal :
    bicReal.prod bicReal = generate {(Prod.fst : ℝ × ℝ → ℝ), Prod.snd} := by
  rw [bicReal_eq_generate_id, generate_prod_generate, image_singleton, image_singleton,
    singleton_union]; rfl

/-- The product of constant Bishop topologies on `X` and `Y` is `const (X × Y)`. -/
theorem const_prod_const (X : Type u) (Y : Type v) : (const X).prod (const Y) = const (X × Y) := by
  rw [← generate_empty, ← generate_empty, generate_prod_generate, image_empty, image_empty,
    union_empty, generate_empty]

/-- Pulling back `f ∈ F` along `Prod.fst` yields a member of `F.prod G`. -/
theorem comp_fst_mem_prod {f : X → ℝ} (hf : f ∈ F) : f ∘ Prod.fst ∈ F.prod G :=
  subset_generate _ (Or.inl ⟨f, hf, rfl⟩)

/-- Pulling back `g ∈ G` along `Prod.snd` yields a member of `F.prod G`. -/
theorem comp_snd_mem_prod {g : Y → ℝ} (hg : g ∈ G) : g ∘ Prod.snd ∈ F.prod G :=
  subset_generate _ (Or.inr ⟨g, hg, rfl⟩)

/-- The first coordinate projection `Prod.fst` is a Bishop morphism `F.prod G → F`. -/
theorem isMor_fst (F : BishopTopology X) (G : BishopTopology Y) :
    (F.prod G).IsMor F Prod.fst := fun _ hf ↦ comp_fst_mem_prod hf

/-- The second coordinate projection `Prod.snd` is a Bishop morphism `F.prod G → G`. -/
theorem isMor_snd (F : BishopTopology X) (G : BishopTopology Y) :
    (F.prod G).IsMor G Prod.snd := fun _ hg ↦ comp_snd_mem_prod hg

/-- Universal property of `F.prod G`: `z ↦ (h₁ z, h₂ z)` is a morphism into `F.prod G` iff `h₁`
and `h₂` are morphisms into `F` and `G`. -/
@[simp] theorem isMor_prodMk_iff {h₁ : Z → X} {h₂ : Z → Y} :
    H.IsMor (F.prod G) (fun z ↦ (h₁ z, h₂ z)) ↔ H.IsMor F h₁ ∧ H.IsMor G h₂ := by
  refine ⟨fun h ↦ ⟨(isMor_fst F G).comp h, (isMor_snd F G).comp h⟩, fun ⟨hh₁, hh₂⟩ ↦ ?_⟩
  rw [prod, isMor_generate_iff]; rintro _ (⟨f, hf, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact hh₁ f hf
  · exact hh₂ g hg

/-- For every `x₀ : X`, `y ↦ (x₀, y)` is an open Bishop morphism from `G` to `F.prod G`. -/
theorem isOpenMor_sectRight (x₀ : X) : G.IsOpenMor (F.prod G) (fun y ↦ (x₀, y)) :=
  ⟨isMor_prodMk_iff.mpr ⟨isMor_const G F x₀, IsMor.id G⟩,
   fun g hg ↦ ⟨g ∘ Prod.snd, comp_snd_mem_prod hg, rfl⟩⟩

/-- For every `y₀ : Y`, `x ↦ (x, y₀)` is an open Bishop morphism from `F` to `F.prod G`. -/
theorem isOpenMor_sectLeft (y₀ : Y) : F.IsOpenMor (F.prod G) (fun x ↦ (x, y₀)) :=
  ⟨isMor_prodMk_iff.mpr ⟨IsMor.id F, isMor_const F G y₀⟩,
   fun f hf ↦ ⟨f ∘ Prod.fst, comp_fst_mem_prod hf, rfl⟩⟩

/-- Every `φ ∈ F.prod G` has right slices `y ↦ φ (x₀, y)` in `G`. -/
theorem sliceRight_mem {φ : X × Y → ℝ} (hφ : φ ∈ F.prod G) (x₀ : X) : (fun y ↦ φ (x₀, y)) ∈ G :=
  (isOpenMor_sectRight (F := F) (G := G) x₀).isMor φ hφ

/-- Every `φ ∈ F.prod G` has left slices `x ↦ φ (x, y₀)` in `F`. -/
theorem sliceLeft_mem {φ : X × Y → ℝ} (hφ : φ ∈ F.prod G) (y₀ : Y) : (fun x ↦ φ (x, y₀)) ∈ F :=
  (isOpenMor_sectLeft (F := F) (G := G) y₀).isMor φ hφ

/-- Every Bishop morphism `Φ : X × Y → Z` out of `F.prod G` has right slices in `Mor(G, H)`. -/
theorem IsMor.sliceRight {Φ : X × Y → Z} (hΦ : (F.prod G).IsMor H Φ) (x₀ : X) :
    G.IsMor H (fun y ↦ Φ (x₀, y)) := hΦ.comp (isOpenMor_sectRight (F := F) (G := G) x₀).isMor

/-- Every Bishop morphism `Φ : X × Y → Z` out of `F.prod G` has left slices in `Mor(F, H)`. -/
theorem IsMor.sliceLeft {Φ : X × Y → Z} (hΦ : (F.prod G).IsMor H Φ) (y₀ : Y) :
    F.IsMor H (fun x ↦ Φ (x, y₀)) := hΦ.comp (isOpenMor_sectLeft (F := F) (G := G) y₀).isMor

theorem IsMor.prodMap {H₁ : BishopTopology Z₁} {H₂ : BishopTopology Z₂} {e₁ : X → Z₁} {e₂ : Y → Z₂}
    (he₁ : F.IsMor H₁ e₁) (he₂ : G.IsMor H₂ e₂) :
    (F.prod G).IsMor (H₁.prod H₂) (Prod.map e₁ e₂) :=
  isMor_prodMk_iff.mpr ⟨he₁.comp (isMor_fst F G), he₂.comp (isMor_snd F G)⟩

/-- On nonempty spaces `X` and `Y`, `Prod.map e₁ e₂` is a Bishop morphism iff `e₁` and `e₂` are
Bishop morphisms. -/
theorem isMor_prodMap_iff [Nonempty X] [Nonempty Y] {H₁ : BishopTopology Z₁}
    {H₂ : BishopTopology Z₂} {e₁ : X → Z₁} {e₂ : Y → Z₂} :
    (F.prod G).IsMor (H₁.prod H₂) (Prod.map e₁ e₂) ↔ F.IsMor H₁ e₁ ∧ G.IsMor H₂ e₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨he₁, he₂⟩ ↦ he₁.prodMap he₂⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨(isMor_fst H₁ H₂).comp (h.sliceLeft y₀), (isMor_snd H₁ H₂).comp (h.sliceRight x₀)⟩

theorem isMor_induced (ι : A → X) (F : BishopTopology X) : (F.induced ι).IsMor F ι :=
  fun f hf ↦ subset_generate _ ⟨f, hf, rfl⟩

/-- Universal property of `F.induced ι`: `k ∈ Mor(H, F.induced ι) ↔ ι ∘ k ∈ Mor(H, F)`. -/
theorem isMor_induced_iff {ι : A → X} {k : Z → A} :
    H.IsMor (F.induced ι) k ↔ H.IsMor F (ι ∘ k) := by
  rw [induced, isMor_generate_iff]
  exact ⟨fun h g hg ↦ h (g ∘ ι) ⟨g, hg, rfl⟩, by rintro h _ ⟨g, hg, rfl⟩; exact h g hg⟩

theorem isMor_subspace_val (F : BishopTopology X) (S : Set X) :
    (F.subspace S).IsMor F ((↑) : S → X) := isMor_induced ((↑) : S → X) F

theorem restrict_mem_subspace {S : Set X} {f : X → ℝ} (hf : f ∈ F) :
    S.domRestrict f ∈ F.subspace S := subset_generate _ ⟨f, hf, rfl⟩

theorem isMor_subspace_iff {S : Set X} {k : Z → S} :
    H.IsMor (F.subspace S) k ↔ H.IsMor F (((↑) : S → X) ∘ k) := isMor_induced_iff
end GenerationAndProduct

end BishopTopology

end PaperLib
