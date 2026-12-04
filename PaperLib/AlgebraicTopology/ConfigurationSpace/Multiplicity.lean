module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.FatDiagonal

/-!
# Multiplicity-Bounded Configuration Spaces and Centroid Safe Distance

Given a set `X`, an indexing type `I`, and `r : ℕ`, the *`r`-multiplicity diagonal*
`multiplicityDiagonal r X I = {f : I → X | ∃ y, r ≤ (f ⁻¹' {y}).encard}` cuts out `I`-tuples having
an `r`-fold collision in `X`. Its complement parametrizes the *non-`r`-equal configuration space*
`NonREqualConfigurationSpace r X I`, equipped with the subspace topology from `I → X`, interpolating
along an ascending filtration of embeddings from `OrderedConfigurationSpace X I` at `r = 2` to
`I → X` once `Nat.card I < r`. Over a real normed or inner product space `E`, `r`-fold collision
avoidance is quantified by the `ℝ≥0∞`-valued *centroid safe distance* `tupleSafeDistance r f` around
each `r`-point sub-centroid `tupleSubCentroid r f ι`.

## Main declarations

- `PaperLib.Topology.multiplicityDiagonal`, `PaperLib.Topology.NonREqualConfigurationSpace`,
  `PaperLib.Topology.forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal`,
  `PaperLib.Topology.forall_encard_preimage_lt_iff_not_exists_emb`,
  `PaperLib.Topology.forall_encard_preimage_lt_iff_not_exists_orderEmb`: `r`-multiplicity
  diagonals, non-`r`-equal configuration spaces, and injection and order-embedding collision
  criteria.
- `PaperLib.Topology.multiplicityDiagonal_two`,
  `PaperLib.Topology.NonREqualConfigurationSpace.twoHomeomorphOrderedConfig`,
  `PaperLib.Topology.NonREqualConfigurationSpace.homeomorphPiOfCardLt`,
  `PaperLib.Topology.NonREqualConfigurationSpace.inclusionOfLe`,
  `PaperLib.Topology.NonREqualConfigurationSpace.reindexHomeomorph`,
  `PaperLib.Topology.NonREqualConfigurationSpace.mapOfEmbedding`,
  `PaperLib.Topology.isClosed_multiplicityDiagonal`,
  `PaperLib.Topology.NonREqualConfigurationSpace.isOpenEmbedding_coe`: boundary cases, filtration,
  functoriality, and Hausdorff openness.
- `PaperLib.Topology.tupleSubCentroid`, `PaperLib.Topology.sum_norm_sub_centroid_sq_add`,
  `PaperLib.Topology.sum_norm_sub_centroid_sq_le`, `PaperLib.Topology.tupleSafeDistance`,
  `PaperLib.Topology.tupleSafeDistance_eq_iInf_orderEmb`,
  `PaperLib.Topology.not_exists_forall_ofReal_norm_sub_le_of_lt_tupleSafeDistance`,
  `PaperLib.Topology.continuous_tupleSafeDistance`,
  `PaperLib.Topology.tupleSafeDistance_eq_top_iff`, `PaperLib.Topology.tupleSafeDistance_pos_iff`,
  `PaperLib.Topology.tupleSafeDistance_two_eq`: sub-tuple centroids, Huygens–Steiner identity,
  safe-distance continuity, overlap bound, positivity, and `r = 2` bridge.
-/

public section

open Topology

namespace PaperLib.Topology

open ContinuousMap ENNReal RealInnerProductSpace

universe u v w

/-! ### Multiplicity diagonal and injection / order-embedding collision criteria -/

section MultiplicityDiagonal
variable {X : Type u} {I : Type v} {J : Type w}

/-- The *`r`-multiplicity diagonal* `Δ_I^{(r)}(X) = {f : I → X | ∃ y, r ≤ (f ⁻¹' {y}).encard}` of
`I`-tuples having at least one point in `X` of preimage multiplicity at least `r`. -/
def multiplicityDiagonal (r : ℕ) (X : Type u) (I : Type v) : Set (I → X) :=
  {f : I → X | ∃ y : X, (r : ℕ∞) ≤ (f ⁻¹' {y}).encard}

/-- Explicit equational unfolding of `PaperLib.Topology.multiplicityDiagonal`. -/
lemma multiplicityDiagonal_def (r : ℕ) (X : Type u) (I : Type v) :
    multiplicityDiagonal r X I = {f : I → X | ∃ y : X, (r : ℕ∞) ≤ (f ⁻¹' {y}).encard} := by rfl

@[simp, grind =] lemma mem_multiplicityDiagonal {r : ℕ} {f : I → X} :
    f ∈ multiplicityDiagonal r X I ↔ ∃ y : X, (r : ℕ∞) ≤ (f ⁻¹' {y}).encard := by rfl

/-- Complement duality: `(multiplicityDiagonal r X I)ᶜ` is the locus of tuples whose point-fibers
all have extended cardinality strictly less than `r`. -/
theorem compl_multiplicityDiagonal (r : ℕ) (X : Type u) (I : Type v) :
    (multiplicityDiagonal r X I)ᶜ = {f : I → X | ∀ y : X, (f ⁻¹' {y}).encard < r} := by
  ext f; simp [mem_multiplicityDiagonal]

@[grind =] lemma mem_compl_multiplicityDiagonal_iff {r : ℕ} {f : I → X} :
    f ∈ (multiplicityDiagonal r X I)ᶜ ↔ ∀ y : X, (f ⁻¹' {y}).encard < r := by
  rw [compl_multiplicityDiagonal]; rfl

/-- Every point-fiber of `f : I → X` has extended cardinality `< r` if and only if
`f ∉ multiplicityDiagonal r X I`. -/
theorem forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal {r : ℕ} {f : I → X} :
    (∀ y : X, (f ⁻¹' {y}).encard < r) ↔ f ∉ multiplicityDiagonal r X I := by
  simp [mem_multiplicityDiagonal]

/-- Membership in `multiplicityDiagonal r X I` is equivalent to the existence of a target value
`y : X` and an injection `ι : Fin r ↪ I` on which `f` is constantly `y`. -/
theorem mem_multiplicityDiagonal_iff_exists_val_emb {r : ℕ} {f : I → X} :
    f ∈ multiplicityDiagonal r X I ↔ ∃ (y : X) (ι : Fin r ↪ I), ∀ j : Fin r, f (ι j) = y := by
  rw [mem_multiplicityDiagonal]
  refine exists_congr fun y ↦ ?_
  rw [Set.le_encard_iff_exists_fin_injective]
  exact ⟨fun ⟨g, hg, hinj⟩ ↦ ⟨⟨g, hinj⟩, fun j ↦ hg j⟩,
    fun ⟨ι, hι⟩ ↦ ⟨ι, fun j ↦ hι j, ι.injective⟩⟩

/-- Every point-fiber of `f : I → X` has extended cardinality `< r` if and only if there do not
exist `y : X` and `ι : Fin r ↪ I` with `f (ι j) = y` for all `j : Fin r`. -/
theorem forall_encard_preimage_lt_iff_not_exists_val_emb {r : ℕ} {f : I → X} :
    (∀ y : X, (f ⁻¹' {y}).encard < r) ↔ ¬ ∃ (y : X) (ι : Fin r ↪ I), ∀ j : Fin r, f (ι j) = y := by
  rw [forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal,
    mem_multiplicityDiagonal_iff_exists_val_emb]

/-- For `0 < r`, `f ∈ multiplicityDiagonal r X I` holds if and only if there exists an injection
`ι : Fin r ↪ I` on which `f` is constant (`∀ a b, f (ι a) = f (ι b)`). -/
theorem mem_multiplicityDiagonal_iff_exists_emb {r : ℕ} (hr : 0 < r) {f : I → X} :
    f ∈ multiplicityDiagonal r X I ↔ ∃ ι : Fin r ↪ I, ∀ a b : Fin r, f (ι a) = f (ι b) := by
  rw [mem_multiplicityDiagonal_iff_exists_val_emb]
  refine ⟨fun ⟨_, ι, hι⟩ ↦ ⟨ι, fun a b ↦ (hι a).trans (hι b).symm⟩, ?_⟩
  rintro ⟨ι, hι⟩; exact ⟨f (ι ⟨0, hr⟩), ι, fun j ↦ hι j ⟨0, hr⟩⟩

/-- For `0 < r`, every point-fiber of `f` has extended cardinality `< r` if and only if there is no
injection `ι : Fin r ↪ I` on which `f` takes equal values at all indices. -/
theorem forall_encard_preimage_lt_iff_not_exists_emb {r : ℕ} (hr : 0 < r) {f : I → X} :
    (∀ y : X, (f ⁻¹' {y}).encard < r) ↔ ¬ ∃ ι : Fin r ↪ I, ∀ a b : Fin r, f (ι a) = f (ι b) := by
  rw [forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal,
    mem_multiplicityDiagonal_iff_exists_emb hr]

private lemma exists_orderEmb_perm_eq [LinearOrder I] {r : ℕ} (ι : Fin r ↪ I) :
    ∃ (ι₀ : Fin r ↪o I) (σ : Fin r ≃ Fin r), ∀ j : Fin r, ι₀ j = ι (σ j) := by
  let s : Finset I := Finset.univ.map ι
  have hs : s.card = r := by simp [s]
  let e₁ : Fin r ≃ s := Equiv.ofBijective
    (fun j ↦ ⟨ι j, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
    ⟨fun a b hab ↦ ι.injective (Subtype.ext_iff.mp hab), fun ⟨x, hx⟩ ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx; exact ⟨j, rfl⟩⟩
  let e₂ : Fin r ≃ s := (s.orderIsoOfFin hs).toEquiv
  exact ⟨s.orderEmbOfFin hs, e₂.trans e₁.symm,
    fun j ↦ (congrArg Subtype.val (e₁.apply_symm_apply (e₂ j))).symm⟩

/-- On a linearly ordered index set `I` with `0 < r`, `f ∈ multiplicityDiagonal r X I` holds if and
only if there exists an order embedding `ι : Fin r ↪o I` on which `f` is constant. -/
theorem mem_multiplicityDiagonal_iff_exists_orderEmb [LinearOrder I] {r : ℕ} (hr : 0 < r)
    {f : I → X} :
    f ∈ multiplicityDiagonal r X I ↔ ∃ ι : Fin r ↪o I, ∀ a b : Fin r, f (ι a) = f (ι b) := by
  rw [mem_multiplicityDiagonal_iff_exists_emb hr]
  refine ⟨fun ⟨ι, hι⟩ ↦ ?_, fun ⟨ι, hι⟩ ↦ ⟨ι.toEmbedding, hι⟩⟩
  obtain ⟨ι₀, σ, hσ⟩ := exists_orderEmb_perm_eq ι
  exact ⟨ι₀, fun a b ↦ by rw [hσ a, hσ b]; exact hι (σ a) (σ b)⟩

/-- On a linearly ordered index set `I` with `0 < r`, every point-fiber of `f` has extended
cardinality `< r` if and only if no order embedding `ι : Fin r ↪o I` collapses to a single value
under `f`. -/
theorem forall_encard_preimage_lt_iff_not_exists_orderEmb [LinearOrder I] {r : ℕ} (hr : 0 < r)
    {f : I → X} :
    (∀ y : X, (f ⁻¹' {y}).encard < r) ↔ ¬ ∃ ι : Fin r ↪o I, ∀ a b : Fin r, f (ι a) = f (ι b) := by
  rw [forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal,
    mem_multiplicityDiagonal_iff_exists_orderEmb hr]

/-- The multiplicity filtration is antitone on diagonals: for `r₁ ≤ r₂`,
`multiplicityDiagonal r₂ X I ⊆ multiplicityDiagonal r₁ X I`. -/
theorem multiplicityDiagonal_anti {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    multiplicityDiagonal r₂ X I ⊆ multiplicityDiagonal r₁ X I :=
  fun _ ⟨y, hy⟩ ↦ ⟨y, (Nat.cast_le.mpr h).trans hy⟩

/-- At `r = 0` over a nonempty target `X`, `multiplicityDiagonal 0 X I = Set.univ`. -/
@[simp] theorem multiplicityDiagonal_zero_of_nonempty [Nonempty X] :
    multiplicityDiagonal 0 X I = Set.univ := by
  obtain ⟨y₀⟩ := ‹Nonempty X›; ext f; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨y₀, by simp⟩⟩

/-- At `r = 0` over an empty target `X`, `multiplicityDiagonal 0 X I = ∅`. -/
@[simp] theorem multiplicityDiagonal_zero_of_isEmpty [IsEmpty X] :
    multiplicityDiagonal 0 X I = ∅ := by ext f; simp

/-- At `r = 1` over a nonempty index set `I`, `multiplicityDiagonal 1 X I = Set.univ`. -/
@[simp] theorem multiplicityDiagonal_one_of_nonempty [Nonempty I] :
    multiplicityDiagonal 1 X I = Set.univ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›; ext f
  simp only [mem_multiplicityDiagonal, Set.mem_univ, iff_true]
  exact ⟨f i₀, Set.one_le_encard_iff_nonempty.mpr ⟨i₀, rfl⟩⟩

/-- Over an empty index set `I` and `0 < r`, `multiplicityDiagonal r X I = ∅`. -/
@[simp] theorem multiplicityDiagonal_eq_empty_of_isEmpty [IsEmpty I] {r : ℕ} (hr : 0 < r) :
    multiplicityDiagonal r X I = ∅ := by
  ext f
  simp only [mem_multiplicityDiagonal, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
  intro y; rw [Set.eq_empty_of_isEmpty (f ⁻¹' {y}), Set.encard_empty]; exact Nat.cast_pos.mpr hr

/-- At `r = 2`, `multiplicityDiagonal 2 X I` coincides with `fatDiagonal X I`. -/
theorem multiplicityDiagonal_two (X : Type u) (I : Type v) :
    multiplicityDiagonal 2 X I = fatDiagonal X I := by
  ext f; rw [mem_multiplicityDiagonal_iff_exists_emb (by decide : 0 < 2), mem_fatDiagonal]
  refine ⟨fun ⟨ι, hι⟩ ↦ ⟨ι 0, ι 1, ι.injective.ne (by decide), hι 0 1⟩, ?_⟩
  rintro ⟨i, j, hij, heq⟩
  refine ⟨⟨![i, j], fun a b hab ↦ ?_⟩, fun a b ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;>
      first | rfl | exact False.elim (hij (by simpa using hab)) |
        exact False.elim (hij (by simpa using hab.symm))
  · fin_cases a <;> fin_cases b <;> first | rfl | exact heq | exact heq.symm

/-- When `I` is finite and `Nat.card I < r`, no point can have `r` preimages, so
`multiplicityDiagonal r X I = ∅`. -/
theorem multiplicityDiagonal_eq_empty_of_card_lt [Finite I] {r : ℕ} (h : Nat.card I < r) :
    multiplicityDiagonal r X I = ∅ := by
  ext f
  simp only [mem_multiplicityDiagonal, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
  intro y
  calc (f ⁻¹' {y}).encard
      ≤ (Set.univ : Set I).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = (Nat.card I : ℕ∞) := by simp [ENat.card_eq_coe_natCard]
    _ < (r : ℕ∞) := Nat.cast_lt.mpr h

/-- Reindexing `I → X` along `e : I ≃ J` pulls `multiplicityDiagonal r X I` back to
`multiplicityDiagonal r X J`. -/
@[simp] theorem preimage_reindex_multiplicityDiagonal (r : ℕ) (e : I ≃ J) :
    (fun f : J → X ↦ f ∘ e) ⁻¹' multiplicityDiagonal r X I = multiplicityDiagonal r X J := by
  ext f; simp only [Set.mem_preimage, mem_multiplicityDiagonal]
  refine exists_congr fun y ↦ ?_
  have hpre : ((f ∘ e) ⁻¹' {y}).encard = (f ⁻¹' {y}).encard := by
    rw [Set.preimage_comp, Set.encard_preimage_of_bijective e.bijective]
  rw [hpre]

end MultiplicityDiagonal

/-! ### Coordinate-free non-`r`-equal configuration spaces -/

/-- The *non-`r`-equal configuration space* (or *`r`-configuration space*) of `I`-indexed tuples in
`X` whose fibers all have extended cardinality strictly less than `r`. -/
structure NonREqualConfigurationSpace (r : ℕ) (X : Type u) (I : Type v) : Type (max u v) where
  /-- The underlying `I`-indexed tuple of points in `X`. -/
  toFun : I → X
  /-- Every point of `X` has strictly fewer than `r` preimages in `I`. -/
  encard_preimage_lt' : ∀ y : X, (toFun ⁻¹' {y}).encard < r

namespace NonREqualConfigurationSpace

section SetTheoretic
variable {r : ℕ} {X : Type u} {I : Type v}

/-- Function-like coercion evaluating a non-`r`-equal configuration at an index `i : I`. -/
instance instFunLike : FunLike (NonREqualConfigurationSpace r X I) I X :=
  ⟨toFun, fun p q h ↦ by cases p; cases q; congr⟩

/-- Extensionality for non-`r`-equal configurations: two configurations coincide if they agree at
every index. -/
@[ext] theorem ext {p q : NonREqualConfigurationSpace r X I} (h : ∀ i, p i = q i) : p = q :=
  DFunLike.ext p q h

@[simp, grind =] lemma mk_apply (f : I → X) (hf : ∀ y : X, (f ⁻¹' {y}).encard < r) (i : I) :
    (⟨f, hf⟩ : NonREqualConfigurationSpace r X I) i = f i := by rfl

/-- Every point of `X` has strictly fewer than `r` preimages under `p : NonREqualConfigurationSpace
r X I`. -/
theorem encard_preimage_lt (p : NonREqualConfigurationSpace r X I) (y : X) :
    ((p : I → X) ⁻¹' {y}).encard < r := p.encard_preimage_lt' y

/-- Coercing `p : NonREqualConfigurationSpace r X I` to `I → X` avoids
`multiplicityDiagonal r X I`. -/
theorem coe_notMem_multiplicityDiagonal (p : NonREqualConfigurationSpace r X I) :
    (p : I → X) ∉ multiplicityDiagonal r X I :=
  forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal.mp p.encard_preimage_lt

/-- At `r = 0` over any nonempty target `X`, `NonREqualConfigurationSpace 0 X I` is empty. -/
instance instIsEmptyZero [Nonempty X] : IsEmpty (NonREqualConfigurationSpace 0 X I) :=
  ⟨fun p ↦ by obtain ⟨y⟩ := ‹Nonempty X›; exact _root_.not_lt_zero (p.encard_preimage_lt y)⟩

/-- At `r = 0` over any nonempty index set `I`, `NonREqualConfigurationSpace 0 X I` is empty. -/
instance instIsEmptyZeroOfNonemptyIndex [Nonempty I] :
    IsEmpty (NonREqualConfigurationSpace 0 X I) :=
  ⟨fun p ↦ by obtain ⟨i⟩ := ‹Nonempty I›; exact _root_.not_lt_zero (p.encard_preimage_lt (p i))⟩

/-- Exact emptiness criterion at `r = 0`: `NonREqualConfigurationSpace 0 X I` is empty if and only
if `X` is nonempty or `I` is nonempty. -/
theorem isEmpty_zero_iff :
    IsEmpty (NonREqualConfigurationSpace 0 X I) ↔ Nonempty X ∨ Nonempty I := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hnot; obtain ⟨hX, hI⟩ := hnot
    exact h.false ⟨isEmptyElim, fun y ↦ isEmptyElim y⟩
  · rcases h with hX | hI <;> infer_instance

/-- At `r = 1` over a nonempty index set `I`, `NonREqualConfigurationSpace 1 X I` is empty. -/
instance instIsEmptyOne [Nonempty I] : IsEmpty (NonREqualConfigurationSpace 1 X I) :=
  ⟨fun p ↦ by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact not_lt_of_ge (Set.one_le_encard_iff_nonempty.mpr ⟨i, rfl⟩) (p.encard_preimage_lt (p i))⟩

/-- Over an empty index set `I` and `0 < r`, `NonREqualConfigurationSpace r X I` has a unique
element. -/
@[instance_reducible]
def uniqueOfIsEmpty [IsEmpty I] (hr : 0 < r) : Unique (NonREqualConfigurationSpace r X I) where
  default := ⟨isEmptyElim, fun y ↦ by
    rw [Set.eq_empty_of_isEmpty (isEmptyElim ⁻¹' {y}), Set.encard_empty]
    exact Nat.cast_pos.mpr hr⟩
  uniq _ := ext fun i ↦ isEmptyElim i

/-- Typeclass wrapper yielding `Unique (NonREqualConfigurationSpace r X I)` whenever `[IsEmpty I]`
and `[NeZero r]`. -/
instance instUniqueOfIsEmpty [IsEmpty I] [NeZero r] : Unique (NonREqualConfigurationSpace r X I) :=
  uniqueOfIsEmpty (NeZero.pos r)

end SetTheoretic

end NonREqualConfigurationSpace

/-- The range of `NonREqualConfigurationSpace r X I → (I → X)` equals the complement of
`multiplicityDiagonal r X I`. -/
theorem range_coe_nonREqualConfigurationSpace (r : ℕ) (X : Type u) (I : Type v) :
    Set.range (fun p : NonREqualConfigurationSpace r X I ↦ (p : I → X)) =
      (multiplicityDiagonal r X I)ᶜ := by
  ext f; rw [Set.mem_range, mem_compl_multiplicityDiagonal_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.encard_preimage_lt, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

namespace NonREqualConfigurationSpace

/-! ### Subspace topology, boundary homeomorphisms, filtration, and Hausdorff openness -/

section Topological
variable {r r₁ r₂ : ℕ} {X : Type u} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  {I : Type v} {J : Type w}

/-- Subspace topology on `NonREqualConfigurationSpace r X I` induced from `I → X`. -/
instance instTopologicalSpace : TopologicalSpace (NonREqualConfigurationSpace r X I) :=
  TopologicalSpace.induced toFun inferInstance

/-- Coercion `NonREqualConfigurationSpace r X I → (I → X)` is a topological inducing map. -/
theorem isInducing_coe : IsInducing (fun p : NonREqualConfigurationSpace r X I ↦ (p : I → X)) :=
  ⟨rfl⟩

/-- Coercion `NonREqualConfigurationSpace r X I → (I → X)` is a topological embedding. -/
theorem isEmbedding_coe : IsEmbedding (fun p : NonREqualConfigurationSpace r X I ↦ (p : I → X)) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- `NonREqualConfigurationSpace r X I` inherits the Hausdorff property from `X`. -/
instance instT2Space [T2Space X] : T2Space (NonREqualConfigurationSpace r X I) :=
  isEmbedding_coe.t2Space

/-- Continuity of the canonical inclusion `NonREqualConfigurationSpace r X I → (I → X)`. -/
@[continuity, fun_prop] theorem continuous_coe :
    Continuous (fun p : NonREqualConfigurationSpace r X I ↦ (p : I → X)) :=
  isInducing_coe.continuous

/-- Continuity of coordinate evaluation at `i : I`. -/
@[continuity, fun_prop] theorem continuous_eval (i : I) :
    Continuous (fun p : NonREqualConfigurationSpace r X I ↦ p i) :=
  (continuous_apply i).comp continuous_coe

/-- Continuity into `NonREqualConfigurationSpace r X I` is coordinatewise continuity. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z]
    {g : Z → NonREqualConfigurationSpace r X I} :
    Continuous g ↔ ∀ i, Continuous (fun z ↦ g z i) := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

/-- Over an empty index set `I` with `0 < r`, `NonREqualConfigurationSpace r X I` is canonically
homeomorphic to `Unit`. -/
def uniqueHomeomorph [IsEmpty I] (hr : 0 < r) : NonREqualConfigurationSpace r X I ≃ₜ Unit :=
  ⟨⟨fun _ ↦ (), fun _ ↦ (uniqueOfIsEmpty hr).default,
    fun p ↦ ((uniqueOfIsEmpty hr).uniq p).symm, fun _ ↦ rfl⟩,
    continuous_const, continuous_iff.mpr fun i ↦ isEmptyElim i⟩

@[simp, grind =] lemma uniqueHomeomorph_apply [IsEmpty I] (hr : 0 < r)
    (p : NonREqualConfigurationSpace r X I) : uniqueHomeomorph hr p = () := by rfl

@[simp, grind =] lemma uniqueHomeomorph_symm_apply [IsEmpty I] (hr : 0 < r) (u : Unit) :
    (uniqueHomeomorph (X := X) (I := I) hr).symm u = (uniqueOfIsEmpty hr).default := by rfl

/-- At `r = 2`, `NonREqualConfigurationSpace 2 X I` is canonically homeomorphic to
`OrderedConfigurationSpace X I`. -/
def twoHomeomorphOrderedConfig :
    NonREqualConfigurationSpace 2 X I ≃ₜ OrderedConfigurationSpace X I :=
  ⟨⟨fun p ↦ ⟨p, notMem_fatDiagonal_iff.mp
      (multiplicityDiagonal_two X I ▸ p.coe_notMem_multiplicityDiagonal)⟩,
    fun q ↦ ⟨q, forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal.mpr
      (multiplicityDiagonal_two X I ▸ coe_notMem_fatDiagonal q)⟩,
    fun _ ↦ ext fun _ ↦ rfl, fun _ ↦ OrderedConfigurationSpace.ext fun _ ↦ rfl⟩,
    OrderedConfigurationSpace.continuous_iff.mpr continuous_eval,
    continuous_iff.mpr OrderedConfigurationSpace.continuous_eval⟩

@[simp, grind =] lemma twoHomeomorphOrderedConfig_apply (p : NonREqualConfigurationSpace 2 X I)
    (i : I) : twoHomeomorphOrderedConfig p i = p i := by rfl

@[simp, grind =] lemma twoHomeomorphOrderedConfig_symm_apply (q : OrderedConfigurationSpace X I)
    (i : I) : twoHomeomorphOrderedConfig.symm q i = q i := by rfl

/-- When `I` is finite and `Nat.card I < r`, the canonical inclusion identifies
`NonREqualConfigurationSpace r X I` homeomorphically with the full product `I → X`. -/
def homeomorphPiOfCardLt [Finite I] (h : Nat.card I < r) :
    NonREqualConfigurationSpace r X I ≃ₜ (I → X) :=
  ⟨⟨fun p ↦ p, fun f ↦ ⟨f, forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal.mpr (by
      rw [multiplicityDiagonal_eq_empty_of_card_lt h]; exact Set.notMem_empty f)⟩,
    fun _ ↦ ext fun _ ↦ rfl, fun _ ↦ rfl⟩,
    continuous_coe, continuous_iff.mpr continuous_apply⟩

@[simp, grind =] lemma homeomorphPiOfCardLt_apply [Finite I] (h : Nat.card I < r)
    (p : NonREqualConfigurationSpace r X I) (i : I) : homeomorphPiOfCardLt h p i = p i := by rfl

@[simp, grind =] lemma homeomorphPiOfCardLt_symm_apply [Finite I] (h : Nat.card I < r)
    (f : I → X) (i : I) : (homeomorphPiOfCardLt h).symm f i = f i := by rfl

/-- Multiplicity filtration map `NonREqualConfigurationSpace r₁ X I →
NonREqualConfigurationSpace r₂ X I` for `r₁ ≤ r₂`. -/
def inclusionOfLe (h : r₁ ≤ r₂) :
    C(NonREqualConfigurationSpace r₁ X I, NonREqualConfigurationSpace r₂ X I) :=
  ⟨fun p ↦ ⟨p, fun y ↦ (p.encard_preimage_lt y).trans_le (Nat.cast_le.mpr h)⟩,
    continuous_iff.mpr continuous_eval⟩

@[simp, grind =] lemma inclusionOfLe_apply (h : r₁ ≤ r₂)
    (p : NonREqualConfigurationSpace r₁ X I) (i : I) : inclusionOfLe h p i = p i := by rfl

@[simp] lemma inclusionOfLe_refl :
    inclusionOfLe (X := X) (I := I) (le_refl r) = ContinuousMap.id _ := by ext p i; rfl

lemma inclusionOfLe_trans {r₃ : ℕ} (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) :
    (inclusionOfLe (X := X) (I := I) h₂₃).comp (inclusionOfLe h₁₂) =
      inclusionOfLe (h₁₂.trans h₂₃) := by ext p i; rfl

/-- For `r₁ ≤ r₂`, the filtration inclusion `inclusionOfLe h` is a topological embedding. -/
theorem isEmbedding_inclusionOfLe (h : r₁ ≤ r₂) :
    IsEmbedding (inclusionOfLe (X := X) (I := I) h) :=
  .of_comp (inclusionOfLe h).continuous continuous_coe isEmbedding_coe

/-- Covariant reindexing homeomorphism along `e : I ≃ J`, acting by `p ↦ p ∘ e.symm`. -/
def reindexHomeomorph (e : I ≃ J) :
    NonREqualConfigurationSpace r X I ≃ₜ NonREqualConfigurationSpace r X J :=
  ⟨⟨fun p ↦ ⟨p ∘ e.symm, forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal.mpr fun hmem ↦
      p.coe_notMem_multiplicityDiagonal (by
        rw [← preimage_reindex_multiplicityDiagonal r e.symm]; exact hmem)⟩,
    fun q ↦ ⟨q ∘ e, forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal.mpr fun hmem ↦
      q.coe_notMem_multiplicityDiagonal (by
        rw [← preimage_reindex_multiplicityDiagonal r e]; exact hmem)⟩,
    fun p ↦ ext fun i ↦ by simp, fun q ↦ ext fun j ↦ by simp⟩,
    continuous_iff.mpr fun j ↦ continuous_eval (e.symm j),
    continuous_iff.mpr fun i ↦ continuous_eval (e i)⟩

@[simp, grind =] lemma reindexHomeomorph_apply (e : I ≃ J) (p : NonREqualConfigurationSpace r X I)
    (j : J) : reindexHomeomorph e p j = p (e.symm j) := by rfl

@[simp, grind =] lemma reindexHomeomorph_symm (e : I ≃ J) :
    (reindexHomeomorph (r := r) (X := X) e).symm = reindexHomeomorph e.symm := by rfl

/-- Pushforward of non-`r`-equal configurations (`0 < r`) along an embedding `g : X → Y`. -/
def mapOfEmbedding (hr : 0 < r) {g : X → Y} (hg : IsEmbedding g) :
    C(NonREqualConfigurationSpace r X I, NonREqualConfigurationSpace r Y I) :=
  ⟨fun p ↦ ⟨g ∘ p, fun y ↦ by
    classical
    by_cases hy : y ∈ Set.range g
    · obtain ⟨x, rfl⟩ := hy
      have hpre : ((g ∘ p) ⁻¹' {g x}) = (p : I → X) ⁻¹' {x} := by ext i; simp [hg.injective.eq_iff]
      rw [hpre]; exact p.encard_preimage_lt x
    · have hpre : ((g ∘ p) ⁻¹' {y}) = ∅ := by
        ext i; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]; rintro rfl; exact hy ⟨p i, rfl⟩
      rw [hpre, Set.encard_empty]; exact Nat.cast_pos.mpr hr⟩,
    continuous_iff.mpr fun i ↦ hg.continuous.comp (continuous_eval i)⟩

@[simp, grind =] lemma mapOfEmbedding_apply (hr : 0 < r) {g : X → Y} (hg : IsEmbedding g)
    (p : NonREqualConfigurationSpace r X I) (i : I) : mapOfEmbedding hr hg p i = g (p i) := by rfl

/-- Pushforward of non-`r`-equal configurations along a topological embedding `g : X → Y` (`0 < r`)
is itself a topological embedding. -/
theorem isEmbedding_mapOfEmbedding (hr : 0 < r) {g : X → Y} (hg : IsEmbedding g) :
    IsEmbedding (mapOfEmbedding (I := I) hr hg) := by
  have hind : IsInducing (fun f : I → X ↦ g ∘ f) := ⟨by
    simp_rw [Pi.topologicalSpace, induced_iInf, induced_compose]
    exact iInf_congr fun i ↦ by rw [hg.eq_induced, induced_compose]; rfl⟩
  have hpi : IsEmbedding (fun f : I → X ↦ g ∘ f) :=
    ⟨hind, fun _ _ h ↦ funext fun i ↦ hg.injective (congrFun h i)⟩
  exact .of_comp (mapOfEmbedding hr hg).continuous continuous_coe (hpi.comp isEmbedding_coe)

/-- Homeomorphism of non-`r`-equal configuration spaces induced by `h : X ≃ₜ Y`. -/
def congrHomeomorph (h : X ≃ₜ Y) :
    NonREqualConfigurationSpace r X I ≃ₜ NonREqualConfigurationSpace r Y I :=
  ⟨⟨fun p ↦ ⟨h ∘ p, fun y ↦ by
      have hpre : ((h ∘ p) ⁻¹' {y}) = (p : I → X) ⁻¹' {h.symm y} := by
        ext i; simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff]
        exact ⟨fun hi ↦ by rw [← hi, h.symm_apply_apply], fun hi ↦ by rw [hi, h.apply_symm_apply]⟩
      rw [hpre]; exact p.encard_preimage_lt (h.symm y)⟩,
    fun q ↦ ⟨h.symm ∘ q, fun x ↦ by
      have hpre : ((h.symm ∘ q) ⁻¹' {x}) = (q : I → Y) ⁻¹' {h x} := by ext i; simp [h.symm_apply_eq]
      rw [hpre]; exact q.encard_preimage_lt (h x)⟩,
    fun p ↦ ext fun i ↦ by simp, fun q ↦ ext fun i ↦ by simp⟩,
    continuous_iff.mpr fun i ↦ h.continuous.comp (continuous_eval i),
    continuous_iff.mpr fun i ↦ h.symm.continuous.comp (continuous_eval i)⟩

@[simp, grind =] lemma congrHomeomorph_apply (h : X ≃ₜ Y) (p : NonREqualConfigurationSpace r X I)
    (i : I) : congrHomeomorph h p i = h (p i) := by rfl

@[simp, grind =] lemma congrHomeomorph_symm (h : X ≃ₜ Y) :
    (congrHomeomorph (r := r) (I := I) h).symm = congrHomeomorph h.symm := by rfl

end Topological

end NonREqualConfigurationSpace

/-- Over a Hausdorff space `X` and finite `I`, `multiplicityDiagonal r X I` is closed in
`I → X`. -/
theorem isClosed_multiplicityDiagonal {X : Type u} [TopologicalSpace X] {I : Type v}
    [T2Space X] [Finite I] (r : ℕ) :
    IsClosed (multiplicityDiagonal r X I) := by
  rcases eq_zero_or_pos r with rfl | hr
  · rcases isEmpty_or_nonempty X with hX | hX
    · rw [multiplicityDiagonal_zero_of_isEmpty]; exact isClosed_empty
    · rw [multiplicityDiagonal_zero_of_nonempty]; exact isClosed_univ
  · have heq : multiplicityDiagonal r X I =
        ⋃ ι : Fin r ↪ I, ⋂ (a : Fin r) (b : Fin r), pairDiagonal X I (ι a) (ι b) := by
      ext f; rw [mem_multiplicityDiagonal_iff_exists_emb hr]; simp [mem_pairDiagonal]
    have hfin : Finite (Fin r ↪ I) := Finite.of_injective (⇑·) DFunLike.coe_injective
    rw [heq]
    exact isClosed_iUnion_of_finite fun ι ↦ isClosed_iInter fun a ↦
      isClosed_iInter fun b ↦ isClosed_pairDiagonal (ι a) (ι b)

/-- Over a Hausdorff space `X` and finite `I`, `(multiplicityDiagonal r X I)ᶜ` is open. -/
theorem isOpen_compl_multiplicityDiagonal {X : Type u} [TopologicalSpace X] {I : Type v}
    [T2Space X] [Finite I] (r : ℕ) :
    IsOpen (multiplicityDiagonal r X I)ᶜ := (isClosed_multiplicityDiagonal r).isOpen_compl

namespace NonREqualConfigurationSpace

/-- Over a Hausdorff space `X` and finite `I`, `NonREqualConfigurationSpace r X I → (I → X)` is
an open embedding. -/
theorem isOpenEmbedding_coe {r : ℕ} {X : Type u} [TopologicalSpace X] {I : Type v}
    [T2Space X] [Finite I] :
    IsOpenEmbedding (fun p : NonREqualConfigurationSpace r X I ↦ (p : I → X)) :=
  ⟨isEmbedding_coe,
    range_coe_nonREqualConfigurationSpace r X I ▸ isOpen_compl_multiplicityDiagonal r⟩

end NonREqualConfigurationSpace

/-! ### Centroid variance, Huygens–Steiner identity, and safe distance -/

section SubCentroid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {I : Type*} {J : Type*}

/-- The *sub-tuple centroid* `(r : ℝ)⁻¹ • ∑ j : Fin r, f (ι j)` of `f : I → E` along an injection
`ι : Fin r ↪ I`. -/
noncomputable def tupleSubCentroid (r : ℕ) (f : I → E) (ι : Fin r ↪ I) : E :=
  (r : ℝ)⁻¹ • ∑ j : Fin r, f (ι j)

/-- Explicit equational unfolding of `PaperLib.Topology.tupleSubCentroid`. -/
lemma tupleSubCentroid_def (r : ℕ) (f : I → E) (ι : Fin r ↪ I) :
    tupleSubCentroid r f ι = (r : ℝ)⁻¹ • ∑ j : Fin r, f (ι j) := by rfl

@[simp] lemma tupleSubCentroid_zero (f : I → E) (ι : Fin 0 ↪ I) :
    tupleSubCentroid 0 f ι = 0 := by simp [tupleSubCentroid]

@[simp] lemma tupleSubCentroid_comp_equiv (r : ℕ) (e : I ≃ J) (f : J → E) (ι : Fin r ↪ I) :
    tupleSubCentroid r (f ∘ e) ι = tupleSubCentroid r f (ι.trans e.toEmbedding) := by rfl

end SubCentroid

section HuygensSteiner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Huygens–Steiner centroid identity**: for `0 < r`, `g : Fin r → E` with centroid
`c = (r : ℝ)⁻¹ • ∑ j : Fin r, g j`, and `z : E`,
`(∑ j, ‖g j - c‖ ^ 2) + r * ‖c - z‖ ^ 2 = ∑ j, ‖g j - z‖ ^ 2`. -/
theorem sum_norm_sub_centroid_sq_add {r : ℕ} (hr : 0 < r) (g : Fin r → E) (z : E) :
    (∑ j : Fin r, ‖g j - (r : ℝ)⁻¹ • ∑ k : Fin r, g k‖ ^ 2) +
      (r : ℝ) * ‖((r : ℝ)⁻¹ • ∑ k : Fin r, g k) - z‖ ^ 2 = ∑ j : Fin r, ‖g j - z‖ ^ 2 := by
  set c : E := (r : ℝ)⁻¹ • ∑ k : Fin r, g k
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hsum_sub : ∑ j : Fin r, (g j - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hr_ne, one_smul, sub_self]
  have hexp : ∀ j : Fin r,
      ‖g j - z‖ ^ 2 = ‖g j - c‖ ^ 2 + 2 * ⟪g j - c, c - z⟫ + ‖c - z‖ ^ 2 := fun j ↦ by
    rw [show g j - z = (g j - c) + (c - z) from (sub_add_sub_cancel (g j) c z).symm,
      norm_add_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hsum_sub,
    inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Centroid variance minimization**: `(r : ℝ)⁻¹ • ∑ j : Fin r, g j` minimizes
`∑ j : Fin r, ‖g j - z‖ ^ 2` over all `z : E`. -/
theorem sum_norm_sub_centroid_sq_le {r : ℕ} (hr : 0 < r) (g : Fin r → E) (z : E) :
    (∑ j : Fin r, ‖g j - (r : ℝ)⁻¹ • ∑ k : Fin r, g k‖ ^ 2) ≤ ∑ j : Fin r, ‖g j - z‖ ^ 2 := by
  rw [← sum_norm_sub_centroid_sq_add hr g z]; exact le_add_of_nonneg_right (by positivity)

end HuygensSteiner

section SafeDistanceNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Type*} {J : Type*}

/-- The *centroid safe distance* `sd_r(f) ∈ ℝ≥0∞` of an `I`-tuple `f : I → E`, defined as the
infimum over all embeddings `ι : Fin r ↪ I` of the normalized root-mean-square deviation from
`tupleSubCentroid r f ι` (taking `⊤` when `Fin r ↪ I` is empty). -/
noncomputable def tupleSafeDistance (r : ℕ) (f : I → E) : ℝ≥0∞ :=
  ⨅ ι : Fin r ↪ I, ENNReal.ofReal
    ((Real.sqrt r)⁻¹ * Real.sqrt (∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2))

/-- Explicit equational unfolding of `PaperLib.Topology.tupleSafeDistance`. -/
lemma tupleSafeDistance_def (r : ℕ) (f : I → E) :
    tupleSafeDistance r f = ⨅ ι : Fin r ↪ I, ENNReal.ofReal
      ((Real.sqrt r)⁻¹ * Real.sqrt (∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2)) := by rfl

private noncomputable def safeDistanceTerm (r : ℕ) (f : I → E) (ι : Fin r ↪ I) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt r)⁻¹ * Real.sqrt (∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2))

private lemma tupleSafeDistance_eq_iInf_term (r : ℕ) (f : I → E) :
    tupleSafeDistance r f = ⨅ ι : Fin r ↪ I, safeDistanceTerm r f ι := rfl

/-- Reindexing invariance of `tupleSafeDistance` along any bijection `e : I ≃ J`. -/
@[simp] theorem tupleSafeDistance_reindex (r : ℕ) (e : I ≃ J) (f : J → E) :
    tupleSafeDistance r (f ∘ e) = tupleSafeDistance r f := by
  let embEquiv : (Fin r ↪ I) ≃ (Fin r ↪ J) := Equiv.embeddingCongr (Equiv.refl (Fin r)) e
  rw [tupleSafeDistance_eq_iInf_term, tupleSafeDistance_eq_iInf_term]
  refine embEquiv.iInf_congr fun ι ↦ ?_
  have hsub : embEquiv ι = ι.trans e.toEmbedding := by ext j; rfl
  simp [safeDistanceTerm, hsub, tupleSubCentroid]

/-- Reindexing invariance of `tupleSafeDistance` under
`NonREqualConfigurationSpace.reindexHomeomorph`. -/
@[simp] theorem NonREqualConfigurationSpace.tupleSafeDistance_reindexHomeomorph {r : ℕ} (e : I ≃ J)
    (p : NonREqualConfigurationSpace r E I) :
    tupleSafeDistance r (p.reindexHomeomorph e) = tupleSafeDistance r p := by
  change tupleSafeDistance r ((p : I → E) ∘ e.symm) = tupleSafeDistance r p
  exact tupleSafeDistance_reindex r e.symm p

/-- On a linearly ordered index set `I`, `tupleSafeDistance r f` equals the infimum restricted to
order embeddings `ι : Fin r ↪o I`. -/
theorem tupleSafeDistance_eq_iInf_orderEmb [LinearOrder I] (r : ℕ) (f : I → E) :
    tupleSafeDistance r f =
      ⨅ ι : Fin r ↪o I,
        ENNReal.ofReal ((Real.sqrt r)⁻¹ *
          Real.sqrt (∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι.toEmbedding‖ ^ 2)) := by
  apply le_antisymm
  · exact le_iInf fun ι ↦ iInf_le (safeDistanceTerm r f) ι.toEmbedding
  · refine le_iInf fun ι ↦ ?_
    obtain ⟨ι₀, σ, hσ⟩ := exists_orderEmb_perm_eq ι
    have hcent : tupleSubCentroid r f ι₀.toEmbedding = tupleSubCentroid r f ι := by
      change (r : ℝ)⁻¹ • ∑ j : Fin r, f (ι₀ j) = (r : ℝ)⁻¹ • ∑ j : Fin r, f (ι j)
      simp_rw [hσ]; rw [Equiv.sum_comp σ (fun j ↦ f (ι j))]
    have hsum : (∑ j : Fin r, ‖f (ι₀ j) - tupleSubCentroid r f ι₀.toEmbedding‖ ^ 2) =
        ∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2 := by
      simp_rw [hcent, hσ]; exact Equiv.sum_comp σ (fun j ↦ ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2)
    refine (iInf_le (fun ι' : Fin r ↪o I ↦ safeDistanceTerm r f ι'.toEmbedding) ι₀).trans_eq ?_
    simp [safeDistanceTerm, hsum]

/-- `tupleSafeDistance r f = ⊤` holds if and only if no injection `Fin r ↪ I` exists. -/
theorem tupleSafeDistance_eq_top_iff {r : ℕ} {f : I → E} :
    tupleSafeDistance r f = ⊤ ↔ IsEmpty (Fin r ↪ I) := by
  refine ⟨fun htop ↦ ?_, fun _ ↦ iInf_of_empty _⟩
  by_contra hne; obtain ⟨ι⟩ := not_isEmpty_iff.mp hne
  exact ((iInf_le (safeDistanceTerm r f) ι).trans_lt ENNReal.ofReal_lt_top).ne htop

/-- On a finite index set `I`, `tupleSafeDistance r f = ⊤` holds if and only if
`Nat.card I < r`. -/
theorem tupleSafeDistance_eq_top_iff_card_lt [Finite I] {r : ℕ} {f : I → E} :
    tupleSafeDistance r f = ⊤ ↔ Nat.card I < r := by
  let _ : Fintype I := Fintype.ofFinite I
  rw [tupleSafeDistance_eq_top_iff, Nat.card_eq_fintype_card]
  refine ⟨fun hemp ↦ ?_, fun hlt ↦ ⟨fun ι ↦ not_le_of_gt hlt (by
    simpa using Fintype.card_le_of_embedding ι)⟩⟩
  by_contra! hle
  exact hemp.false
    ((Fin.castLEOrderEmb hle).toEmbedding.trans (Fintype.equivFin I).symm.toEmbedding)

/-- On `Fin k`, `tupleSafeDistance r f = ⊤` holds if and only if `k < r`. -/
@[simp] theorem tupleSafeDistance_fin_eq_top_iff {r k : ℕ} {f : Fin k → E} :
    tupleSafeDistance r f = ⊤ ↔ k < r := by
  simpa using tupleSafeDistance_eq_top_iff_card_lt (I := Fin k) (r := r) (f := f)

private lemma continuous_sum_fin {α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {r : ℕ} {g : Fin r → α → M}
    (hg : ∀ j, Continuous (g j)) : Continuous (fun a ↦ ∑ j : Fin r, g j a) := by
  suffices ∀ s : Finset (Fin r), Continuous (fun a ↦ ∑ j ∈ s, g j a) from this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons j s hj ih => simp_rw [Finset.sum_cons]; exact (hg j).add ih

private lemma continuous_safeDistanceTerm (r : ℕ) (ι : Fin r ↪ I) :
    Continuous (fun f : I → E ↦ safeDistanceTerm r f ι) := by
  have hcent : Continuous (fun f : I → E ↦ tupleSubCentroid r f ι) :=
    continuous_const.smul (continuous_sum_fin fun j ↦ continuous_apply (ι j))
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul
    (continuous_sum_fin fun j ↦ (((continuous_apply (ι j)).sub hcent).norm).pow 2).sqrt)

/-- Over a finite index set `I`, `tupleSafeDistance r : (I → E) → ℝ≥0∞` is continuous. -/
@[continuity, fun_prop] theorem continuous_tupleSafeDistance [Finite I] (r : ℕ) :
    Continuous (tupleSafeDistance r : (I → E) → ℝ≥0∞) := by
  classical
  have hfin : Finite (Fin r ↪ I) := Finite.of_injective (⇑·) DFunLike.coe_injective
  let _ : Fintype (Fin r ↪ I) := Fintype.ofFinite (Fin r ↪ I)
  rcases isEmpty_or_nonempty (Fin r ↪ I) with hemp | hne
  · rw [show (tupleSafeDistance r : (I → E) → ℝ≥0∞) = fun _ ↦ ⊤ from
      funext fun f ↦ tupleSafeDistance_eq_top_iff.mpr hemp]
    exact continuous_const
  · have hs : (Finset.univ : Finset (Fin r ↪ I)).Nonempty := Finset.univ_nonempty
    have heq : (tupleSafeDistance r : (I → E) → ℝ≥0∞) =
        fun f ↦ (Finset.univ : Finset (Fin r ↪ I)).inf' hs (fun ι ↦ safeDistanceTerm r f ι) :=
      funext fun f ↦ le_antisymm
        (Finset.le_inf' _ _ fun ι _ ↦ iInf_le (safeDistanceTerm r f) ι)
        (le_iInf fun ι ↦ Finset.inf'_le _ (Finset.mem_univ ι))
    rw [heq]
    suffices ∀ (s : Finset (Fin r ↪ I)) (hs' : s.Nonempty),
        Continuous (fun f : I → E ↦ s.inf' hs' (fun ι ↦ safeDistanceTerm r f ι)) from
      this Finset.univ hs
    intro s; induction s using Finset.cons_induction with
    | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
    | cons a s ha ih =>
      intro _; rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using continuous_safeDistanceTerm r a
      · have hcons : (fun f : I → E ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha)
            (fun ι ↦ safeDistanceTerm r f ι)) =
            fun f ↦ safeDistanceTerm r f a ⊓ s.inf' hs' (fun ι ↦ safeDistanceTerm r f ι) := by
          ext f; exact Finset.inf'_cons hs' _
        rw [hcons]; exact (continuous_safeDistanceTerm r a).inf (ih hs')

private lemma safeDistanceTerm_eq_zero_iff {r : ℕ} (hr : 0 < r) {f : I → E} {ι : Fin r ↪ I} :
    safeDistanceTerm r f ι = 0 ↔ ∀ a b : Fin r, f (ι a) = f (ι b) := by
  have hrinv_pos : 0 < (Real.sqrt r)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
  set S : ℝ := ∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hmul : (Real.sqrt r)⁻¹ * Real.sqrt S ≤ 0 ↔ Real.sqrt S = 0 :=
    ⟨fun hle ↦ (mul_eq_zero.mp (le_antisymm hle (by positivity))).resolve_left hrinv_pos.ne',
      fun h0 ↦ by simp [h0]⟩
  rw [safeDistanceTerm, ENNReal.ofReal_eq_zero, hmul, Real.sqrt_eq_zero hS,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h a b ↦ ?_, fun h j _ ↦ ?_⟩
  · exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h a (Finset.mem_univ a))))).trans
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h b (Finset.mem_univ b))))).symm
  · have hconst : ∀ k : Fin r, f (ι k) = f (ι ⟨0, hr⟩) := fun k ↦ h k ⟨0, hr⟩
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hcent : tupleSubCentroid r f ι = f (ι ⟨0, hr⟩) := by
      simp_rw [tupleSubCentroid, hconst, Finset.sum_const, Finset.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hr_ne, one_smul]
    rw [hcent, h j ⟨0, hr⟩, sub_self, norm_zero, sq, mul_zero]

/-- Over finite `I` and `0 < r`, `tupleSafeDistance r f = 0 ↔ f ∈ multiplicityDiagonal r E I`. -/
theorem tupleSafeDistance_eq_zero_iff [Finite I] {r : ℕ} (hr : 0 < r) {f : I → E} :
    tupleSafeDistance r f = 0 ↔ f ∈ multiplicityDiagonal r E I := by
  have hfin : Finite (Fin r ↪ I) := Finite.of_injective (⇑·) DFunLike.coe_injective
  rw [mem_multiplicityDiagonal_iff_exists_emb hr]
  rcases isEmpty_or_nonempty (Fin r ↪ I) with hemp | hne
  · simp [tupleSafeDistance_eq_top_iff.mpr hemp]
  · refine ⟨fun h0 ↦ ?_, fun ⟨ι, hι⟩ ↦ nonpos_iff_eq_zero.mp
      ((iInf_le (safeDistanceTerm r f) ι).trans_eq ((safeDistanceTerm_eq_zero_iff hr).mpr hι))⟩
    obtain ⟨ι, hι⟩ := exists_eq_ciInf_of_finite (f := safeDistanceTerm r f)
    exact ⟨ι, (safeDistanceTerm_eq_zero_iff hr).mp (hι.trans h0)⟩

/-- Over finite `I` and `0 < r`, `0 < tupleSafeDistance r f ↔ ∀ y, (f ⁻¹' {y}).encard < r`. -/
theorem tupleSafeDistance_pos_iff [Finite I] {r : ℕ} (hr : 0 < r) {f : I → E} :
    0 < tupleSafeDistance r f ↔ ∀ y : E, (f ⁻¹' {y}).encard < r := by
  rw [pos_iff_ne_zero, ne_eq, tupleSafeDistance_eq_zero_iff hr,
    forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal]

/-- Every `c : NonREqualConfigurationSpace r E I` over finite `I` (`0 < r`) has
`0 < tupleSafeDistance r c`. -/
theorem NonREqualConfigurationSpace.tupleSafeDistance_pos [Finite I] {r : ℕ} (hr : 0 < r)
    (c : NonREqualConfigurationSpace r E I) : 0 < tupleSafeDistance r c :=
  (tupleSafeDistance_pos_iff hr).mpr c.encard_preimage_lt

private lemma sub_half_smul_add (x y : E) :
    x - (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (x - y) := by
  nth_rw 1 [← one_smul ℝ x]
  rw [smul_add, ← sub_sub, ← sub_smul, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ← smul_sub]

private lemma safeDistanceTerm_two (f : I → E) (ι : Fin 2 ↪ I) :
    safeDistanceTerm 2 f ι = ENNReal.ofReal (dist (f (ι 0)) (f (ι 1)) / 2) := by
  rw [safeDistanceTerm]; congr 1
  have hcent : tupleSubCentroid 2 f ι = (2 : ℝ)⁻¹ • (f (ι 0) + f (ι 1)) := by
    rw [tupleSubCentroid, Fin.sum_univ_two]; norm_num
  have hd0 : ‖f (ι 0) - tupleSubCentroid 2 f ι‖ = dist (f (ι 0)) (f (ι 1)) / 2 := by
    rw [hcent, sub_half_smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      ← dist_eq_norm, inv_mul_eq_div]
  have hd1 : ‖f (ι 1) - tupleSubCentroid 2 f ι‖ = dist (f (ι 0)) (f (ι 1)) / 2 := by
    rw [hcent, add_comm (f (ι 0)) (f (ι 1)), sub_half_smul_add, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num), ← dist_eq_norm, dist_comm, inv_mul_eq_div]
  set d : ℝ := dist (f (ι 0)) (f (ι 1))
  rw [Fin.sum_univ_two, hd0, hd1, show (d / 2) ^ 2 + (d / 2) ^ 2 = d ^ 2 / 2 by ring,
    Nat.cast_ofNat, Real.sqrt_div (sq_nonneg d) 2, Real.sqrt_sq dist_nonneg, inv_mul_eq_div,
    div_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- At `r = 2` on a finite nontrivial index set `I`, `tupleSafeDistance 2 f` equals half the
minimum pairwise separation `ENNReal.ofReal (tupleClearance f / 2)`. -/
theorem tupleSafeDistance_two_eq [Finite I] [Nontrivial I] (f : I → E) :
    tupleSafeDistance 2 f = ENNReal.ofReal (tupleClearance f / 2) := by
  rw [tupleSafeDistance_eq_iInf_term]; simp_rw [safeDistanceTerm_two]
  apply le_antisymm
  · obtain ⟨i, j, hij, hdist⟩ := exists_ne_dist_eq_tupleClearance f
    let ι : Fin 2 ↪ I := ⟨![i, j], fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact False.elim (hij (by simpa using hab)) |
          exact False.elim (hij (by simpa using hab.symm))⟩
    refine (iInf_le (fun ι' : Fin 2 ↪ I ↦ ENNReal.ofReal (dist (f (ι' 0)) (f (ι' 1)) / 2))
      ι).trans_eq ?_
    change ENNReal.ofReal (dist (f i) (f j) / 2) = ENNReal.ofReal (tupleClearance f / 2)
    rw [hdist]
  · refine le_iInf fun ι ↦ ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right
      (tupleClearance_le_dist_of_ne f (ι.injective.ne (by decide))) (by norm_num)

end SafeDistanceNormed

section SafeDistanceInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : Type*}

/-- Quantitative inner-product safe-distance bound: if `0 < r` and `r` indexed points `f (ι j)` all
lie within closed radius `R : ℝ≥0∞` of a common center `z : E`, then
`tupleSafeDistance r f ≤ R`. -/
theorem tupleSafeDistance_le_of_forall_ofReal_norm_sub_le {r : ℕ} (hr : 0 < r) {f : I → E}
    (ι : Fin r ↪ I) (z : E) {R : ℝ≥0∞}
    (hR : ∀ j : Fin r, ENNReal.ofReal ‖f (ι j) - z‖ ≤ R) :
    tupleSafeDistance r f ≤ R := by
  rcases eq_or_ne R ⊤ with rfl | htop
  · exact le_top
  · set r₀ : ℝ := R.toReal
    have hr₀_nonneg : 0 ≤ r₀ := ENNReal.toReal_nonneg
    have hnorm : ∀ j : Fin r, ‖f (ι j) - z‖ ^ 2 ≤ r₀ ^ 2 := fun j ↦
      pow_le_pow_left₀ (norm_nonneg _) ((ENNReal.ofReal_le_ofReal_iff hr₀_nonneg).mp
        (by simpa [r₀, ENNReal.ofReal_toReal htop] using hR j)) 2
    have hvar : ∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2 ≤ (r : ℝ) * r₀ ^ 2 := by
      calc ∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2
          ≤ ∑ j : Fin r, ‖f (ι j) - z‖ ^ 2 := sum_norm_sub_centroid_sq_le hr (f ∘ ι) z
        _ ≤ ∑ _ : Fin r, r₀ ^ 2 := Finset.sum_le_sum fun j _ ↦ hnorm j
        _ = (r : ℝ) * r₀ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsqrt_r : 0 < Real.sqrt r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
    have hbound : (Real.sqrt r)⁻¹ *
        Real.sqrt (∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2) ≤ r₀ := by
      calc (Real.sqrt r)⁻¹ * Real.sqrt (∑ j : Fin r, ‖f (ι j) - tupleSubCentroid r f ι‖ ^ 2)
          ≤ (Real.sqrt r)⁻¹ * Real.sqrt ((r : ℝ) * r₀ ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvar) (inv_nonneg.mpr hsqrt_r.le)
        _ = (Real.sqrt r)⁻¹ * (Real.sqrt r * r₀) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg r), Real.sqrt_sq hr₀_nonneg]
        _ = r₀ := inv_mul_cancel_left₀ hsqrt_r.ne' r₀
    refine (iInf_le (safeDistanceTerm r f) ι).trans ?_
    rw [safeDistanceTerm, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal hbound

/-- **Radius overlap bound**: in a real inner product space `E`, if `0 < r` and
`R < tupleSafeDistance r f`, then there do not exist `z : E` and `ι : Fin r ↪ I` such that
`ENNReal.ofReal ‖f (ι j) - z‖ ≤ R` for every `j : Fin r`. -/
theorem not_exists_forall_ofReal_norm_sub_le_of_lt_tupleSafeDistance {r : ℕ} (hr : 0 < r)
    {f : I → E} {R : ℝ≥0∞} (hR : R < tupleSafeDistance r f) :
    ¬ ∃ (z : E) (ι : Fin r ↪ I), ∀ j : Fin r, ENNReal.ofReal ‖f (ι j) - z‖ ≤ R := by
  rintro ⟨z, ι, h⟩
  exact not_le_of_gt hR (tupleSafeDistance_le_of_forall_ofReal_norm_sub_le hr ι z h)

end SafeDistanceInnerProduct

/-! ### Domain-authentic benchmark witnesses in `Fin 3 → ℝ` -/

section Benchmarks

/-- Explicit safe-distance computation on `Fin 3 → ℝ`: `![0, 0, 1]` has `3`-tuple safe distance
`ENNReal.ofReal (Real.sqrt 2 / 3)`. -/
theorem tupleSafeDistance_three_witness_fin_three :
    tupleSafeDistance 3 (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) = ENNReal.ofReal (Real.sqrt 2 / 3) := by
  set w : Fin 3 → ℝ := ![(0 : ℝ), 0, 1]
  have hterm : ∀ ι : Fin 3 ↪ Fin 3, safeDistanceTerm 3 w ι = ENNReal.ofReal (Real.sqrt 2 / 3) :=
    fun ι ↦ by
      let e : Fin 3 ≃ Fin 3 := Equiv.ofBijective ι
        ⟨ι.injective, Finite.surjective_of_injective ι.injective⟩
      have hcent : tupleSubCentroid 3 w ι = 1 / 3 := by
        rw [tupleSubCentroid, show (∑ j : Fin 3, w (ι j)) = ∑ j : Fin 3, w j from
          Equiv.sum_comp e w, Fin.sum_univ_three]
        norm_num [w]
      have hsum : (∑ j : Fin 3, ‖w (ι j) - tupleSubCentroid 3 w ι‖ ^ 2) = 2 / 3 := by
        rw [hcent, show (∑ j : Fin 3, ‖w (ι j) - (1 / 3 : ℝ)‖ ^ 2) =
          ∑ j : Fin 3, ‖w j - (1 / 3 : ℝ)‖ ^ 2 from
            Equiv.sum_comp e (fun j ↦ ‖w j - (1 / 3 : ℝ)‖ ^ 2), Fin.sum_univ_three]
        norm_num [w]
      rw [safeDistanceTerm, hsum, Nat.cast_ofNat]; congr 1
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3, inv_mul_eq_div, div_div,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hne : Nonempty (Fin 3 ↪ Fin 3) := ⟨Function.Embedding.refl _⟩
  rw [tupleSafeDistance_eq_iInf_term]; simp_rw [hterm]; exact ciInf_const

/-- Strict positivity of `tupleSafeDistance 3 ![(0 : ℝ), 0, 1]`. -/
theorem tupleSafeDistance_three_pos_witness_fin_three :
    0 < tupleSafeDistance 3 (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) := by
  rw [tupleSafeDistance_three_witness_fin_three, ENNReal.ofReal_pos]; positivity

/-- The tuple `![0, 0, 1] : Fin 3 → ℝ` avoids the `3`-multiplicity diagonal. -/
theorem notMem_multiplicityDiagonal_three_witness_fin_three :
    (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) ∉ multiplicityDiagonal 3 ℝ (Fin 3) :=
  forall_encard_preimage_lt_iff_notMem_multiplicityDiagonal.mp
    ((tupleSafeDistance_pos_iff (by decide : 0 < 3)).mp
      tupleSafeDistance_three_pos_witness_fin_three)

/-- Concrete non-`3`-equal configuration witness in `NonREqualConfigurationSpace 3 ℝ (Fin 3)` with
underlying tuple `![0, 0, 1]` (having a `2`-fold collision at `0`, hence not injective). -/
noncomputable def witnessNonThreeEqualFinThree : NonREqualConfigurationSpace 3 ℝ (Fin 3) :=
  ⟨![(0 : ℝ), 0, 1], (tupleSafeDistance_pos_iff (by decide : 0 < 3)).mp
    tupleSafeDistance_three_pos_witness_fin_three⟩

@[simp, grind =] lemma witnessNonThreeEqualFinThree_apply (i : Fin 3) :
    witnessNonThreeEqualFinThree i = (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) i := by rfl

/-- `![0, 0, 1] : Fin 3 → ℝ` belongs to `fatDiagonal ℝ (Fin 3)` due to its `0 = 0` collision. -/
theorem mem_fatDiagonal_witness_non_three_equal_fin_three :
    (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) ∈ fatDiagonal ℝ (Fin 3) :=
  mem_fatDiagonal.mpr ⟨0, 1, by decide, rfl⟩

/-- `![0, 0, 1] : Fin 3 → ℝ` does not lift to `OrderedConfigurationSpace ℝ (Fin 3)`. -/
theorem not_exists_orderedConfig_eq_witness_fin_three :
    ¬ ∃ p : OrderedConfigurationSpace ℝ (Fin 3), (p : Fin 3 → ℝ) = ![(0 : ℝ), 0, 1] := by
  rintro ⟨p, hp⟩
  exact coe_notMem_fatDiagonal p (hp ▸ mem_fatDiagonal_witness_non_three_equal_fin_three)

/-- At `r = 2`, the `0 = 0` collision in `![0, 0, 1]` gives `tupleSafeDistance 2 ![0, 0, 1] = 0`. -/
theorem tupleSafeDistance_two_witness_fin_three :
    tupleSafeDistance 2 (![(0 : ℝ), 0, 1] : Fin 3 → ℝ) = 0 :=
  (tupleSafeDistance_eq_zero_iff (by decide : 0 < 2)).mpr
    (multiplicityDiagonal_two ℝ (Fin 3) ▸ mem_fatDiagonal_witness_non_three_equal_fin_three)

/-- The triple collision `![0, 0, 0] : Fin 3 → ℝ` lies in `multiplicityDiagonal 3 ℝ (Fin 3)`. -/
theorem mem_multiplicityDiagonal_three_zero_fin_three :
    (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) ∈ multiplicityDiagonal 3 ℝ (Fin 3) :=
  (mem_multiplicityDiagonal_iff_exists_emb (by decide : 0 < 3)).mpr
    ⟨Function.Embedding.refl _, fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl⟩

/-- The triple-collision tuple `![0, 0, 0] : Fin 3 → ℝ` has `3`-tuple safe distance `0`. -/
theorem tupleSafeDistance_three_zero_fin_three :
    tupleSafeDistance 3 (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) = 0 :=
  (tupleSafeDistance_eq_zero_iff (by decide : 0 < 3)).mpr
    mem_multiplicityDiagonal_three_zero_fin_three

end Benchmarks
end PaperLib.Topology
