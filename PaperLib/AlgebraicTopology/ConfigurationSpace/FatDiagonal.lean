module

public import PaperLib.AlgebraicTopology.Operad.Configuration
public import Mathlib.Topology.Perfect

import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.GroupTheory.Perm.Basic

/-!
# Pairwise Diagonals, the Fat Diagonal, and Metric Collision Clearance

Given a type `X` and an indexing type `I`, collisions between distinct coordinates in the Cartesian
power `I → X` are cut out by the pairwise equality hyperplanes `pairDiagonal X I i j = {f | f i =
f j}` and their off-diagonal union `fatDiagonal X I = ⋃ (i) (j) (_ : i ≠ j), pairDiagonal X I i j`.
Its complement `(fatDiagonal X I)ᶜ` is the set of injective `I`-tuples, matching the range of the
canonical inclusion `OrderedConfigurationSpace X I → (I → X)`.

This module develops the set-theoretic, topological, density, and metric clearance theory of
pairwise diagonals and the fat diagonal at full generality:
- complement duality, functorial preimages under index equivalences and injective target maps, and
  subsingleton vanishing;
- closedness of `pairDiagonal` and (for finite `I`) `fatDiagonal` over Hausdorff spaces, sharp
  iff converses characterizing `T2Space X` (including `List.TFAE` with `IsOpenEmbedding` of the
  configuration inclusion when an injection `I → X` exists, plus specializations to `Fin 2` and
  infinite targets), and the indiscrete two-point pigeonhole witness (`Bool` with topology `⊤` and
  `I = Fin 3`) demonstrating necessity of `Nonempty (OrderedConfigurationSpace X I)`;
- empty interior of off-diagonal `pairDiagonal` and `fatDiagonal` and density (and open density over
  `T2Space`) of `(fatDiagonal X I)ᶜ` on `T1Space`s without isolated points (`[PerfectSpace X]`),
  specialized to nontrivial real normed modules and positive-dimensional `EuclideanSpace ℝ (Fin d)`;
- the `2`-Lipschitz minimum pairwise separation functional `tupleClearance` (and its configuration
  restriction `OrderedConfigurationSpace.clearance`) on finite products of pseudometric spaces,
  closed sublevel/superlevel loci, strict positivity away from `fatDiagonal` on metric spaces for
  nontrivial `I`, countable closed exhaustion of `(fatDiagonal X I)ᶜ`, and explicit non-vacuity
  witnesses in `Fin 3 → ℝ`.

## Main declarations

- `PaperLib.Topology.pairDiagonal`, `PaperLib.Topology.fatDiagonal`,
  `PaperLib.Topology.compl_fatDiagonal`,
  `PaperLib.Topology.range_coe_orderedConfigurationSpace`: pairwise coordinate-equality loci,
  the fat diagonal, and complement duality with `OrderedConfigurationSpace X I`.
- `PaperLib.Topology.isClosed_pairDiagonal`, `PaperLib.Topology.isClosed_fatDiagonal`,
  `PaperLib.Topology.isOpen_compl_fatDiagonal`, `PaperLib.Topology.isClosed_pairDiagonal_iff`,
  `PaperLib.Topology.isClosed_fatDiagonal_iff_isOpenEmbedding_coe`,
  `PaperLib.Topology.t2Space_iff_isClosed_fatDiagonal`,
  `PaperLib.Topology.t2Space_isClosed_fatDiagonal_tfae`,
  `PaperLib.Topology.isClosed_fatDiagonal_fin_two_iff`,
  `PaperLib.Topology.fatDiagonal_indiscrete_bool_fin_three`: Hausdorff diagonal closedness,
  sharp iff converses, and the indiscrete pigeonhole witness.
- `PaperLib.Topology.t1_perfectSpace_iff_forall_isOpen_nonempty_infinite`,
  `PaperLib.Topology.dense_compl_fatDiagonal`,
  `PaperLib.Topology.denseRange_coe_orderedConfigurationSpace`,
  `PaperLib.Topology.interior_fatDiagonal_eq_empty`,
  `PaperLib.Topology.interior_pairDiagonal_eq_empty`,
  `PaperLib.Topology.isOpen_and_dense_compl_fatDiagonal`,
  `PaperLib.Topology.dense_compl_fatDiagonal_euclideanSpace`: open density of collision-free
  tuples on `T1Space`s without isolated points and real normed spaces.
- `PaperLib.Topology.tupleClearance`, `PaperLib.Topology.OrderedConfigurationSpace.clearance`,
  `PaperLib.Topology.lipschitzWith_tupleClearance`,
  `PaperLib.Topology.uniformContinuous_tupleClearance`,
  `PaperLib.Topology.continuous_tupleClearance`, `PaperLib.Topology.tupleClearance_eq_zero_iff`,
  `PaperLib.Topology.tupleClearance_pos_iff`,
  `PaperLib.Topology.compl_fatDiagonal_eq_iUnion_closed_clearance`: metric collision clearance,
  `2`-Lipschitz continuity, zero-locus characterization, and countable closed exhaustion.
-/

public section

open Topology

namespace PaperLib.Topology

universe u v w

/-! ### Pairwise diagonals and the fat diagonal -/

section SetTheoretic

variable {X : Type u} {Y : Type*} {I : Type v} {I' : Type w}

/-- The *pairwise diagonal* `Δ_{i, j}(X) = {f : I → X | f i = f j}` of tuples whose `i`-th and
`j`-th coordinates coincide. -/
def pairDiagonal (X : Type u) (I : Type v) (i j : I) : Set (I → X) :=
  {f : I → X | f i = f j}

/-- Explicit equational unfolding of `PaperLib.Topology.pairDiagonal`. -/
lemma pairDiagonal_def (X : Type u) (I : Type v) (i j : I) :
    pairDiagonal X I i j = {f : I → X | f i = f j} := by
  rfl

@[simp, grind =]
lemma mem_pairDiagonal {i j : I} {f : I → X} :
    f ∈ pairDiagonal X I i j ↔ f i = f j := by
  rfl

/-- Along a single index `i`, the pairwise diagonal `pairDiagonal X I i i` is the whole product
`Set.univ`. -/
@[simp, grind =]
theorem pairDiagonal_self (X : Type u) (I : Type v) (i : I) :
    pairDiagonal X I i i = Set.univ := by
  ext f
  simp

/-- Symmetry of the pairwise diagonal in the two coordinate indices `i` and `j`. -/
theorem pairDiagonal_comm (X : Type u) (I : Type v) (i j : I) :
    pairDiagonal X I i j = pairDiagonal X I j i := by
  ext f
  simp [eq_comm]

/-- Preimage characterization of `pairDiagonal X I i j` along the two-coordinate evaluation map
`f ↦ (f i, f j)` into `X × X`. -/
theorem pairDiagonal_eq_preimage_diagonal (X : Type u) (I : Type v) (i j : I) :
    pairDiagonal X I i j = (fun f : I → X ↦ (f i, f j)) ⁻¹' Set.diagonal X := by
  rfl

/-- The *fat diagonal* (or *thick diagonal*) `Δ_I(X) = ⋃_{i ≠ j} Δ_{i, j}(X)` of `I`-tuples in `X`
having at least one collision between distinct indices. -/
def fatDiagonal (X : Type u) (I : Type v) : Set (I → X) :=
  ⋃ (i : I) (j : I) (_ : i ≠ j), pairDiagonal X I i j

/-- Explicit equational unfolding of `PaperLib.Topology.fatDiagonal`. -/
lemma fatDiagonal_def (X : Type u) (I : Type v) :
    fatDiagonal X I = ⋃ (i : I) (j : I) (_ : i ≠ j), pairDiagonal X I i j := by
  rfl

@[simp, grind =]
lemma mem_fatDiagonal {f : I → X} :
    f ∈ fatDiagonal X I ↔ ∃ i j : I, i ≠ j ∧ f i = f j := by
  simp [fatDiagonal]

/-- Every off-diagonal pairwise equality hyperplane `pairDiagonal X I i j` (`i ≠ j`) is contained
in `fatDiagonal X I`. -/
theorem pairDiagonal_subset_fatDiagonal {i j : I} (hij : i ≠ j) :
    pairDiagonal X I i j ⊆ fatDiagonal X I := fun _ hf ↦
  mem_fatDiagonal.mpr ⟨i, j, hij, hf⟩

/-- Complement duality: the complement of `fatDiagonal X I` in `I → X` is the set of injective
maps `I → X`. -/
theorem compl_fatDiagonal (X : Type u) (I : Type v) :
    (fatDiagonal X I)ᶜ = {f : I → X | Function.Injective f} := by
  ext f
  simp only [Set.mem_compl_iff, mem_fatDiagonal, Set.mem_ofPred_eq, not_exists, not_and]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ h i j hne hij,
    fun hf i j hne hij ↦ hne (hf hij)⟩

@[grind =]
lemma mem_compl_fatDiagonal_iff {f : I → X} :
    f ∈ (fatDiagonal X I)ᶜ ↔ Function.Injective f := by
  rw [compl_fatDiagonal]
  rfl

lemma notMem_fatDiagonal_iff {f : I → X} :
    f ∉ fatDiagonal X I ↔ Function.Injective f :=
  mem_compl_fatDiagonal_iff

/-- Every ordered configuration `p : OrderedConfigurationSpace X I` lies outside `fatDiagonal X I`
under coercion to `I → X`. -/
theorem coe_notMem_fatDiagonal (p : OrderedConfigurationSpace X I) :
    (p : I → X) ∉ fatDiagonal X I :=
  notMem_fatDiagonal_iff.mpr p.injective

/-- The range of the canonical inclusion `OrderedConfigurationSpace X I → (I → X)` equals the
complement `(fatDiagonal X I)ᶜ` of the fat diagonal. -/
theorem range_coe_orderedConfigurationSpace (X : Type u) (I : Type v) :
    Set.range (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) = (fatDiagonal X I)ᶜ := by
  ext f
  rw [Set.mem_range, mem_compl_fatDiagonal_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ p.injective, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩

/-- When the index type `I` has at most one element, `fatDiagonal X I` is empty. -/
@[simp]
theorem fatDiagonal_eq_empty_of_subsingleton [Subsingleton I] :
    fatDiagonal X I = ∅ := by
  ext f
  simp only [mem_fatDiagonal, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro i j hij
  exact False.elim (hij (Subsingleton.elim i j))

/-- Reindexing `I → X` along a bijection `e : I' ≃ I` pulls `fatDiagonal X I'` back to
`fatDiagonal X I`. -/
@[simp]
theorem preimage_reindex_fatDiagonal (e : I' ≃ I) :
    (fun f : I → X ↦ f ∘ e) ⁻¹' fatDiagonal X I' = fatDiagonal X I := by
  ext f
  simp only [Set.mem_preimage, mem_fatDiagonal, Function.comp_apply]
  refine ⟨fun ⟨i', j', hij', heq⟩ ↦ ⟨e i', e j', e.injective.ne hij', heq⟩,
    fun ⟨i, j, hij, heq⟩ ↦ ⟨e.symm i, e.symm j, e.symm.injective.ne hij, by simpa using heq⟩⟩

/-- Postcomposing `I → X` with an injective map `g : X → Y` pulls `fatDiagonal Y I` back to
`fatDiagonal X I`. -/
theorem preimage_comp_fatDiagonal_of_injective {g : X → Y} (hg : Function.Injective g) :
    (fun f : I → X ↦ g ∘ f) ⁻¹' fatDiagonal Y I = fatDiagonal X I := by
  ext f
  simp [mem_fatDiagonal, hg.eq_iff]

/-- Pigeonhole collision principle: when `X` is finite and `Nat.card X < Nat.card I`, every tuple
`I → X` has a collision, so `fatDiagonal X I = Set.univ`. -/
theorem fatDiagonal_eq_univ_of_card_lt [Finite X] (hcard : Nat.card X < Nat.card I) :
    fatDiagonal X I = Set.univ := by
  ext f
  simp only [Set.mem_univ, iff_true]
  by_contra hnot
  exact not_le_of_gt hcard (Nat.card_le_card_of_injective f (notMem_fatDiagonal_iff.mp hnot))

end SetTheoretic

/-! ### Hausdorff closedness characterizations and pigeonhole sharpness -/

section Hausdorff

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- Over a Hausdorff space `X`, every pairwise diagonal `pairDiagonal X I i j` is closed in
`I → X`. -/
theorem isClosed_pairDiagonal [T2Space X] (i j : I) :
    IsClosed (pairDiagonal X I i j) := by
  rw [pairDiagonal_eq_preimage_diagonal]
  exact isClosed_diagonal.preimage ((continuous_apply i).prodMk (continuous_apply j))

/-- Over a Hausdorff space `X` and a finite index type `I`, the fat diagonal `fatDiagonal X I` is
closed in `I → X`. -/
theorem isClosed_fatDiagonal [T2Space X] [Finite I] :
    IsClosed (fatDiagonal X I) := by
  rw [fatDiagonal_def]
  exact isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ isClosed_pairDiagonal i j

/-- Over a Hausdorff space `X` and a finite index type `I`, the collision-free locus
`(fatDiagonal X I)ᶜ` is open in `I → X`. -/
theorem isOpen_compl_fatDiagonal [T2Space X] [Finite I] :
    IsOpen (fatDiagonal X I)ᶜ :=
  isClosed_fatDiagonal.isOpen_compl

/-- Sharp Hausdorff criterion for pairwise diagonals: for any distinct indices `i ≠ j` in `I`,
`pairDiagonal X I i j` is closed in `I → X` if and only if `X` is Hausdorff (`T2Space X`). -/
theorem isClosed_pairDiagonal_iff {i j : I} (hij : i ≠ j) :
    IsClosed (pairDiagonal X I i j) ↔ T2Space X := by
  classical
  refine ⟨fun hclosed ↦ ?_, fun _ ↦ isClosed_pairDiagonal i j⟩
  rw [t2_iff_isClosed_diagonal]
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · rw [Set.eq_empty_of_isEmpty (Set.diagonal X)]
    exact isClosed_empty
  · let ψ : X × X → I → X := fun p k ↦ if k = i then p.1 else if k = j then p.2 else x₀
    have hcont : Continuous ψ := continuous_pi fun k ↦ by
      by_cases hki : k = i
      · subst hki; simpa [ψ] using continuous_fst
      · by_cases hkj : k = j
        · subst hkj; simpa [ψ, hki] using continuous_snd
        · simpa [ψ, hki, hkj] using continuous_const
    have hpre : ψ ⁻¹' pairDiagonal X I i j = Set.diagonal X := by
      ext ⟨x, y⟩
      simp [ψ, hij.symm]
    rw [← hpre]
    exact hclosed.preimage hcont

/-- Unconditionally on any topological space `X` and index type `I`, closedness of
`fatDiagonal X I` in `I → X` is equivalent to the canonical inclusion
`OrderedConfigurationSpace X I → (I → X)` being an open embedding. -/
theorem isClosed_fatDiagonal_iff_isOpenEmbedding_coe :
    IsClosed (fatDiagonal X I) ↔
      IsOpenEmbedding (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) := by
  rw [← isOpen_compl_iff, ← range_coe_orderedConfigurationSpace]
  exact ⟨fun hopen ↦ ⟨OrderedConfigurationSpace.isEmbedding_coe, hopen⟩,
    fun h ↦ h.isOpen_range⟩

/-- Sharp Hausdorff criterion for the fat diagonal: when `I` is finite and nontrivial and there
exists an injective configuration `I → X` (`Nonempty (OrderedConfigurationSpace X I)`), `X` is
Hausdorff if and only if `fatDiagonal X I` is closed in `I → X`. -/
theorem t2Space_iff_isClosed_fatDiagonal [Finite I] [Nontrivial I]
    (h : Nonempty (OrderedConfigurationSpace X I)) :
    T2Space X ↔ IsClosed (fatDiagonal X I) := by
  classical
  refine ⟨fun _ ↦ isClosed_fatDiagonal, fun hclosed ↦ ?_⟩
  obtain ⟨p₀⟩ := h
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  rw [t2_iff_isClosed_diagonal, ← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨x, y⟩ hxy
  have hne : x ≠ y := hxy
  obtain ⟨σ, -, hσi, hσj⟩ :=
    TauCeti.exists_pair_perm_fixed (s := ∅) (p₀.apply_ne hij) hne
      (by simp) (by simp) (by simp) (by simp)
  let q : I → X := σ ∘ p₀
  have hq_inj : Function.Injective q := σ.injective.comp p₀.injective
  let θ : X × X → I → X := fun uv k ↦ if k = i then uv.1 else if k = j then uv.2 else q k
  have hθ_cont : Continuous θ := continuous_pi fun k ↦ by
    by_cases hki : k = i
    · subst hki; simpa [θ] using continuous_fst
    · by_cases hkj : k = j
      · subst hkj; simpa [θ, hki] using continuous_snd
      · simpa [θ, hki, hkj] using continuous_const
  refine ⟨θ ⁻¹' (fatDiagonal X I)ᶜ, ?_, hclosed.isOpen_compl.preimage hθ_cont, ?_⟩
  · intro ⟨u, v⟩ huv (hdiag : u = v)
    apply huv
    rw [mem_fatDiagonal]
    exact ⟨i, j, hij, by simp [θ, hij.symm, hdiag]⟩
  · change θ (x, y) ∈ (fatDiagonal X I)ᶜ
    have hθxy : θ (x, y) = q := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [θ, q, hσi]
      · by_cases hkj : k = j
        · subst hkj; simp [θ, hki, q, hσj]
        · simp [θ, hki, hkj]
    rw [hθxy, mem_compl_fatDiagonal_iff]
    exact hq_inj

/-- Threefold equivalence (`List.TFAE`) for finite nontrivial `I` when
`OrderedConfigurationSpace X I` is nonempty: `T2Space X`, closedness of `fatDiagonal X I`, and
`IsOpenEmbedding` of the canonical inclusion `OrderedConfigurationSpace X I → (I → X)` are
equivalent. -/
theorem t2Space_isClosed_fatDiagonal_tfae [Finite I] [Nontrivial I]
    (h : Nonempty (OrderedConfigurationSpace X I)) :
    [T2Space X, IsClosed (fatDiagonal X I),
      IsOpenEmbedding (fun p : OrderedConfigurationSpace X I ↦ (p : I → X))].TFAE := by
  tfae_have 1 ↔ 2 := t2Space_iff_isClosed_fatDiagonal h
  tfae_have 2 ↔ 3 := isClosed_fatDiagonal_iff_isOpenEmbedding_coe
  tfae_finish

/-- Unconditional two-point fat diagonal characterization: for any topological space `X`,
`fatDiagonal X (Fin 2)` is closed in `Fin 2 → X` if and only if `X` is Hausdorff. -/
theorem isClosed_fatDiagonal_fin_two_iff :
    IsClosed (fatDiagonal X (Fin 2)) ↔ T2Space X := by
  refine ⟨fun hclosed ↦ ?_, fun _ ↦ isClosed_fatDiagonal⟩
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · infer_instance
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hconf : Nonempty (OrderedConfigurationSpace X (Fin 2)) :=
      ⟨⟨![x, y], fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exact False.elim (hxy (by simpa using hij))
        · exact False.elim (hxy (by simpa using hij.symm))
        · rfl⟩⟩
    exact (t2Space_iff_isClosed_fatDiagonal hconf).mpr hclosed

/-- Over an infinite topological space `X` and any finite nontrivial index type `I`, `X` is
Hausdorff if and only if `fatDiagonal X I` is closed in `I → X`. -/
theorem t2Space_iff_isClosed_fatDiagonal_of_infinite [Infinite X] [Finite I] [Nontrivial I] :
    T2Space X ↔ IsClosed (fatDiagonal X I) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨f, hf⟩ := Infinite.exists_subset_card_eq X (Fintype.card I)
  have hcard : Fintype.card f = Fintype.card I := by simpa using hf
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  have he : Function.Injective (fun i : I ↦ ((e.symm (Fintype.equivFin I i) : f) : X)) :=
    Subtype.val_injective.comp (e.symm.injective.comp (Fintype.equivFin I).injective)
  exact t2Space_iff_isClosed_fatDiagonal ⟨⟨_, he⟩⟩

end Hausdorff

section PigeonholeWitness

/-- The two-point type `Bool` equipped with the indiscrete topology `⊤` is not Hausdorff. -/
theorem not_t2Space_indiscrete_bool : @T2Space Bool ⊤ → False := by
  let _ : TopologicalSpace Bool := ⊤
  intro _
  exact not_subsingleton Bool (subsingleton_iff_indiscreteTopology.mpr inferInstance)

/-- On the two-point space `Bool`, every `3`-tuple has a collision, so
`fatDiagonal Bool (Fin 3) = Set.univ`. -/
theorem fatDiagonal_indiscrete_bool_fin_three :
    fatDiagonal Bool (Fin 3) = Set.univ :=
  fatDiagonal_eq_univ_of_card_lt (by simp)

/-- Pigeonhole sharpness witness: on `Bool` equipped with the indiscrete topology `⊤`, `Bool` is
not Hausdorff, yet `fatDiagonal Bool (Fin 3)` is closed in `@Pi.topologicalSpace (Fin 3)
(fun _ ↦ Bool) (fun _ ↦ ⊤)`. -/
theorem isClosed_fatDiagonal_indiscrete_bool_fin_three :
    (¬ @T2Space Bool ⊤) ∧
      @IsClosed (Fin 3 → Bool) (@Pi.topologicalSpace (Fin 3) (fun _ ↦ Bool) (fun _ ↦ ⊤))
        (fatDiagonal Bool (Fin 3)) := by
  refine ⟨not_t2Space_indiscrete_bool, ?_⟩
  let _ : TopologicalSpace Bool := ⊤
  rw [fatDiagonal_indiscrete_bool_fin_three]
  exact isClosed_univ

end PigeonholeWitness

/-! ### Open density of collision-free configurations on perfect `T₁` spaces -/

section Density

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- In a `T₁` topological space `X`, `PerfectSpace X` (having no isolated points) holds if and only
if every nonempty open subset of `X` is infinite. -/
theorem t1_perfectSpace_iff_forall_isOpen_nonempty_infinite [T1Space X] :
    PerfectSpace X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → U.Infinite := by
  constructor
  · intro _ U hUo ⟨x, hx⟩
    exact Set.Infinite.of_accPt (hUo.preperfect x hx)
  · intro h
    refine ⟨preperfect_iff_nhds.mpr fun x _ U hU ↦ ?_⟩
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨y, hyV, hyx⟩ := ((h V hVo ⟨x, hxV⟩).sdiff (Set.finite_singleton x)).nonempty
    exact ⟨y, ⟨hVU hyV, trivial⟩, hyx⟩

/-- On a `T₁` space `X` without isolated points (`[PerfectSpace X]`) and any finite index type `I`,
the collision-free locus `(fatDiagonal X I)ᶜ` is dense in `I → X`. -/
theorem dense_compl_fatDiagonal [T1Space X] [PerfectSpace X] [Finite I] :
    Dense (fatDiagonal X I)ᶜ := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  rw [compl_fatDiagonal, dense_iff_inter_open]
  intro W hWo ⟨f₀, hf₀⟩
  obtain ⟨u, hu, huW⟩ := isOpen_pi_iff'.mp hWo f₀ hf₀
  suffices ∀ s : Finset I, ∃ g : I → X, (∀ i ∈ s, g i ∈ u i) ∧ Set.InjOn g s by
    obtain ⟨g, hgu, hginj⟩ := this Finset.univ
    exact ⟨g, huW fun i _ ↦ hgu i (Finset.mem_univ i),
      fun i j hij ↦ hginj (Finset.mem_univ i) (Finset.mem_univ j) hij⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f₀, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, hgu, hginj⟩ := ih
    have hu_inf : (u a).Infinite := Set.Infinite.of_accPt ((hu a).1.preperfect (f₀ a) (hu a).2)
    obtain ⟨x, hxu, hxs⟩ := (hu_inf.sdiff (s.finite_toSet.image g)).nonempty
    refine ⟨Function.update g a x, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simpa using hxu
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha)]
        exact hgu i his
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | his <;>
        rcases Finset.mem_insert.mp hj with rfl | hjs
      · rfl
      · exfalso
        rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hjs ha)] at hij
        exact hxs ⟨j, hjs, hij.symm⟩
      · exfalso
        rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha), Function.update_self] at hij
        exact hxs ⟨i, his, hij⟩
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem his ha),
            Function.update_of_ne (ne_of_mem_of_not_mem hjs ha)] at hij
        exact hginj his hjs hij

/-- On a `T₁` space `X` without isolated points and finite `I`, the canonical inclusion
`OrderedConfigurationSpace X I → (I → X)` has dense range. -/
theorem denseRange_coe_orderedConfigurationSpace [T1Space X] [PerfectSpace X] [Finite I] :
    DenseRange (fun p : OrderedConfigurationSpace X I ↦ (p : I → X)) := by
  rw [DenseRange, range_coe_orderedConfigurationSpace]
  exact dense_compl_fatDiagonal

/-- On a `T₁` space `X` without isolated points and finite `I`, the fat diagonal `fatDiagonal X I`
has empty interior in `I → X`. -/
theorem interior_fatDiagonal_eq_empty [T1Space X] [PerfectSpace X] [Finite I] :
    interior (fatDiagonal X I) = ∅ := by
  rw [interior_eq_empty_iff_dense_compl]
  exact dense_compl_fatDiagonal

/-- On a `T₁` space `X` without isolated points and finite `I`, every off-diagonal pairwise
equality locus `pairDiagonal X I i j` (`i ≠ j`) has empty interior in `I → X`. -/
theorem interior_pairDiagonal_eq_empty [T1Space X] [PerfectSpace X] [Finite I]
    {i j : I} (hij : i ≠ j) :
    interior (pairDiagonal X I i j) = ∅ :=
  Set.eq_empty_of_subset (interior_mono (pairDiagonal_subset_fatDiagonal hij))
    interior_fatDiagonal_eq_empty

/-- Over a Hausdorff space `X` without isolated points and finite `I`, the collision-free locus
`(fatDiagonal X I)ᶜ` is an open dense subset of `I → X`. -/
theorem isOpen_and_dense_compl_fatDiagonal [T2Space X] [PerfectSpace X] [Finite I] :
    IsOpen (fatDiagonal X I)ᶜ ∧ Dense (fatDiagonal X I)ᶜ :=
  ⟨isOpen_compl_fatDiagonal, dense_compl_fatDiagonal⟩

end Density

section NormedDensity

/-- On any nontrivial normed vector space `E` over `ℝ` and any finite index type `I`, the
collision-free locus `(fatDiagonal E I)ᶜ` is open and dense in `I → E`. -/
theorem dense_compl_fatDiagonal_of_normedSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {I : Type*} [Finite I] :
    IsOpen (fatDiagonal E I)ᶜ ∧ Dense (fatDiagonal E I)ᶜ := by
  have hperf : PerfectSpace E := perfectSpace_of_module ℝ E
  exact isOpen_and_dense_compl_fatDiagonal

/-- On positive-dimensional Euclidean space `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) and any finite
index type `I`, `(fatDiagonal (EuclideanSpace ℝ (Fin d)) I)ᶜ` is open and dense. -/
theorem dense_compl_fatDiagonal_euclideanSpace {d : ℕ} (hd : 1 ≤ d) {I : Type*} [Finite I] :
    IsOpen (fatDiagonal (EuclideanSpace ℝ (Fin d)) I)ᶜ ∧
      Dense (fatDiagonal (EuclideanSpace ℝ (Fin d)) I)ᶜ := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact dense_compl_fatDiagonal_of_normedSpace

end NormedDensity

/-! ### Metric collision clearance, `2`-Lipschitz continuity, and closed exhaustion -/

section Clearance

/-- For a pseudometric space `X` and finite index type `I`, `tupleClearance f` is the minimum
pairwise separation `min_{i ≠ j} dist (f i) (f j)` across distinct indices in `I`, or `0` when `I`
has at most one element (`Subsingleton I`). -/
noncomputable def tupleClearance {X : Type u} {I : Type v} [PseudoMetricSpace X] [Finite I]
    (f : I → X) : ℝ := by
  classical
  let _ : Fintype {q : I × I // q.1 ≠ q.2} := Fintype.ofFinite {q : I × I // q.1 ≠ q.2}
  exact if h : (Finset.univ : Finset {q : I × I // q.1 ≠ q.2}).Nonempty then
    (Finset.univ : Finset {q : I × I // q.1 ≠ q.2}).inf' h fun p ↦ dist (f p.1.1) (f p.1.2)
  else 0

/-- Restriction of `PaperLib.Topology.tupleClearance` along the canonical inclusion
`OrderedConfigurationSpace X I → (I → X)`. -/
noncomputable def OrderedConfigurationSpace.clearance {X : Type u} {I : Type v}
    [PseudoMetricSpace X] [Finite I] (p : OrderedConfigurationSpace X I) : ℝ :=
  tupleClearance (p : I → X)

section PseudoMetric

variable {X : Type u} {I : Type v} {I' : Type w} [PseudoMetricSpace X]

/-- Explicit characterization of `PaperLib.Topology.tupleClearance` as the infimum of pairwise
off-diagonal distances (defaulting to `0` when `I` has at most one element). -/
lemma tupleClearance_def [Finite I] (f : I → X) :
    tupleClearance f =
      sInf (Set.range fun p : {q : I × I // q.1 ≠ q.2} ↦ dist (f p.1.1) (f p.1.2)) := by
  classical
  unfold tupleClearance
  dsimp only
  split_ifs with h
  · let _ : Fintype {q : I × I // q.1 ≠ q.2} := Fintype.ofFinite {q : I × I // q.1 ≠ q.2}
    rw [Finset.inf'_eq_csInf_image, Finset.coe_univ, Set.image_univ]
  · let _ : Fintype {q : I × I // q.1 ≠ q.2} := Fintype.ofFinite {q : I × I // q.1 ≠ q.2}
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    rw [Set.range_eq_empty, Real.sInf_empty]

/-- Explicit equational unfolding of `PaperLib.Topology.OrderedConfigurationSpace.clearance`. -/
lemma OrderedConfigurationSpace.clearance_def [Finite I] (p : OrderedConfigurationSpace X I) :
    OrderedConfigurationSpace.clearance p = tupleClearance (p : I → X) := by
  rfl

/-- When `I` has at most one element, `tupleClearance f = 0`. -/
@[simp]
theorem tupleClearance_of_subsingleton [Finite I] [Subsingleton I] (f : I → X) :
    tupleClearance f = 0 := by
  have hemp : IsEmpty {q : I × I // q.1 ≠ q.2} :=
    ⟨fun ⟨⟨i, j⟩, hij⟩ ↦ hij (Subsingleton.elim i j)⟩
  rw [tupleClearance_def, Set.range_eq_empty, Real.sInf_empty]

/-- For any distinct indices `i ≠ j` in a finite index set `I`, `tupleClearance f` is bounded above
by `dist (f i) (f j)`. -/
theorem tupleClearance_le_dist_of_ne [Finite I] (f : I → X) {i j : I} (hij : i ≠ j) :
    tupleClearance f ≤ dist (f i) (f j) := by
  rw [tupleClearance_def]
  exact csInf_le (Set.finite_range _).bddBelow ⟨⟨(i, j), hij⟩, rfl⟩

/-- Universal lower-bound characterization of `tupleClearance` over a finite nontrivial index set
`I`: `c ≤ tupleClearance f` holds if and only if `c ≤ dist (f i) (f j)` for all `i ≠ j`. -/
theorem le_tupleClearance_iff [Finite I] [Nontrivial I] {f : I → X} {c : ℝ} :
    c ≤ tupleClearance f ↔ ∀ i j : I, i ≠ j → c ≤ dist (f i) (f j) := by
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne I
  have hne : (Set.range fun p : {q : I × I // q.1 ≠ q.2} ↦ dist (f p.1.1) (f p.1.2)).Nonempty :=
    ⟨dist (f i₀) (f j₀), ⟨(i₀, j₀), hij₀⟩, rfl⟩
  rw [tupleClearance_def, le_csInf_iff (Set.finite_range _).bddBelow hne]
  refine ⟨fun h i j hij ↦ h (dist (f i) (f j)) ⟨⟨(i, j), hij⟩, rfl⟩, ?_⟩
  rintro h _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
  exact h i j hij

/-- Nonnegativity of `tupleClearance f` for every tuple `f : I → X`. -/
theorem tupleClearance_nonneg [Finite I] (f : I → X) : 0 ≤ tupleClearance f := by
  rcases subsingleton_or_nontrivial I with hsub | hnt
  · rw [tupleClearance_of_subsingleton]
  · exact le_tupleClearance_iff.mpr fun _ _ _ ↦ dist_nonneg

/-- On a finite nontrivial index set `I`, `tupleClearance f` is attained at some pair of distinct
indices `i ≠ j`. -/
theorem exists_ne_dist_eq_tupleClearance [Finite I] [Nontrivial I] (f : I → X) :
    ∃ i j : I, i ≠ j ∧ dist (f i) (f j) = tupleClearance f := by
  obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne I
  let S : Set ℝ := Set.range fun p : {q : I × I // q.1 ≠ q.2} ↦ dist (f p.1.1) (f p.1.2)
  have hne : S.Nonempty := ⟨dist (f i₀) (f j₀), ⟨(i₀, j₀), hij₀⟩, rfl⟩
  obtain ⟨⟨⟨i, j⟩, hij⟩, heq⟩ := Set.Nonempty.csInf_mem hne (Set.toFinite S)
  exact ⟨i, j, hij, heq.trans (tupleClearance_def f).symm⟩

/-- Reindexing invariance of `tupleClearance` along any bijection `e : I' ≃ I`. -/
@[simp]
theorem tupleClearance_comp_equiv [Finite I] [Finite I'] (e : I' ≃ I) (f : I → X) :
    tupleClearance (f ∘ e) = tupleClearance f := by
  rcases subsingleton_or_nontrivial I with hsub | hnt
  · have hsub' : Subsingleton I' := e.injective.subsingleton
    simp [tupleClearance_of_subsingleton]
  · have hnt' : Nontrivial I' := e.symm.injective.nontrivial
    apply le_antisymm
    · rw [le_tupleClearance_iff]
      intro i j hij
      simpa using tupleClearance_le_dist_of_ne (f ∘ e) (e.symm.injective.ne hij)
    · rw [le_tupleClearance_iff]
      intro i' j' hij'
      exact tupleClearance_le_dist_of_ne f (e.injective.ne hij')

/-- Reindexing invariance of `OrderedConfigurationSpace.clearance` along `e : I' ≃ I`. -/
@[simp]
theorem OrderedConfigurationSpace.clearance_reindex [Finite I] [Finite I'] (e : I' ≃ I)
    (p : OrderedConfigurationSpace X I) :
    OrderedConfigurationSpace.clearance (p.reindex e) =
      OrderedConfigurationSpace.clearance p := by
  rw [OrderedConfigurationSpace.clearance_def, OrderedConfigurationSpace.clearance_def,
    show ((p.reindex e : OrderedConfigurationSpace X I') : I' → X) = (p : I → X) ∘ e from
      funext fun i' ↦ p.reindex_apply e i']
  exact tupleClearance_comp_equiv e p

/-- Quantitative `2`-Lipschitz bound for `tupleClearance` with respect to the supremum pseudometric
on `I → X`. -/
theorem dist_tupleClearance_le [Fintype I] (f g : I → X) :
    dist (tupleClearance f) (tupleClearance g) ≤ 2 * dist f g := by
  have hbound : ∀ a b : I → X, tupleClearance a - tupleClearance b ≤ 2 * dist a b := fun a b ↦ by
    rcases subsingleton_or_nontrivial I with hsub | hnt
    · simp [tupleClearance_of_subsingleton, dist_nonneg]
    · have hle : tupleClearance a - 2 * dist a b ≤ tupleClearance b := by
        rw [le_tupleClearance_iff]
        intro i j hij
        have h1 : tupleClearance a ≤ dist (a i) (a j) := tupleClearance_le_dist_of_ne a hij
        have h2 : dist (a i) (a j) ≤ dist (a i) (b i) + dist (b i) (b j) + dist (b j) (a j) :=
          dist_triangle4 (a i) (b i) (b j) (a j)
        have h3 : dist (a i) (b i) ≤ dist a b := dist_le_pi_dist a b i
        have h4 : dist (b j) (a j) ≤ dist a b := by
          rw [dist_comm]
          exact dist_le_pi_dist a b j
        linarith
      linarith
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, hbound f g⟩
  have hgf := hbound g f
  rw [dist_comm] at hgf
  linarith

/-- On a finite product `I → X` equipped with the supremum pseudometric, `tupleClearance` is
`2`-Lipschitz. -/
theorem lipschitzWith_tupleClearance [Fintype I] :
    LipschitzWith 2 (tupleClearance (X := X) (I := I)) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by simpa using dist_tupleClearance_le f g

/-- On a finite product `I → X` equipped with the product uniformity, `tupleClearance` is
uniformly continuous. -/
theorem uniformContinuous_tupleClearance [Finite I] :
    UniformContinuous (tupleClearance (X := X) (I := I)) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact lipschitzWith_tupleClearance.uniformContinuous

/-- Continuity of `tupleClearance : (I → X) → ℝ` on the product topology for any pseudometric
space `X` and finite index type `I`. -/
@[continuity, fun_prop]
theorem continuous_tupleClearance [Finite I] :
    Continuous (tupleClearance (X := X) (I := I)) := by
  let _ : Fintype I := Fintype.ofFinite I
  exact lipschitzWith_tupleClearance.continuous

/-- Continuity of `OrderedConfigurationSpace.clearance : OrderedConfigurationSpace X I → ℝ` for any
pseudometric space `X` and finite index type `I`. -/
@[continuity, fun_prop]
theorem OrderedConfigurationSpace.continuous_clearance [Finite I] :
    Continuous (OrderedConfigurationSpace.clearance (X := X) (I := I)) :=
  continuous_tupleClearance.comp OrderedConfigurationSpace.continuous_coe

/-- For every threshold `ε : ℝ`, the sublevel locus `{f : I → X | tupleClearance f ≤ ε}` is closed
in `I → X`. -/
theorem isClosed_setOf_tupleClearance_le [Finite I] (ε : ℝ) :
    IsClosed {f : I → X | tupleClearance f ≤ ε} :=
  isClosed_le continuous_tupleClearance continuous_const

/-- For every threshold `ε : ℝ`, the thickened clearance locus `{f : I → X | ε ≤ tupleClearance f}`
is closed in `I → X`. -/
theorem isClosed_setOf_le_tupleClearance [Finite I] (ε : ℝ) :
    IsClosed {f : I → X | ε ≤ tupleClearance f} :=
  isClosed_le continuous_const continuous_tupleClearance

/-- For every threshold `ε : ℝ`, the strict clearance locus `{f : I → X | ε < tupleClearance f}` is
open in `I → X`. -/
theorem isOpen_setOf_lt_tupleClearance [Finite I] (ε : ℝ) :
    IsOpen {f : I → X | ε < tupleClearance f} :=
  isOpen_lt continuous_const continuous_tupleClearance

end PseudoMetric

section Metric

variable {X : Type u} {I : Type v} [MetricSpace X] [Finite I]

/-- Over a metric space `X` and a finite nontrivial index type `I`, `tupleClearance f = 0` holds if
and only if `f ∈ fatDiagonal X I`. -/
theorem tupleClearance_eq_zero_iff [Nontrivial I] {f : I → X} :
    tupleClearance f = 0 ↔ f ∈ fatDiagonal X I := by
  rw [mem_fatDiagonal]
  refine ⟨fun h0 ↦ ?_, fun ⟨i, j, hij, heq⟩ ↦ ?_⟩
  · obtain ⟨i, j, hij, hdist⟩ := exists_ne_dist_eq_tupleClearance f
    exact ⟨i, j, hij, dist_eq_zero.mp (hdist.trans h0)⟩
  · apply le_antisymm
    · simpa [heq] using tupleClearance_le_dist_of_ne f hij
    · exact tupleClearance_nonneg f

/-- Over a metric space `X` and a finite nontrivial index type `I`, `0 < tupleClearance f` holds if
and only if `f ∉ fatDiagonal X I`. -/
theorem tupleClearance_pos_iff [Nontrivial I] {f : I → X} :
    0 < tupleClearance f ↔ f ∉ fatDiagonal X I := by
  rw [← tupleClearance_eq_zero_iff]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (tupleClearance_nonneg f) (Ne.symm hne)⟩

/-- Every ordered configuration `p : OrderedConfigurationSpace X I` over a metric space `X` and
finite nontrivial `I` has strictly positive collision clearance
`0 < OrderedConfigurationSpace.clearance p`. -/
theorem OrderedConfigurationSpace.clearance_pos [Nontrivial I]
    (p : OrderedConfigurationSpace X I) :
    0 < OrderedConfigurationSpace.clearance p := by
  rw [OrderedConfigurationSpace.clearance_def]
  exact tupleClearance_pos_iff.mpr (coe_notMem_fatDiagonal p)

/-- Countable closed exhaustion of `(fatDiagonal X I)ᶜ`: over a metric space `X` and finite
nontrivial `I`, the collision-free locus equals the countable union of closed `1 / (m + 1)`
clearance superlevel sets. -/
theorem compl_fatDiagonal_eq_iUnion_closed_clearance [Nontrivial I] :
    (fatDiagonal X I)ᶜ = ⋃ m : ℕ, {f : I → X | (1 : ℝ) / ((m : ℝ) + 1) ≤ tupleClearance f} := by
  ext f
  simp only [Set.mem_compl_iff, ← tupleClearance_pos_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hpos ↦ ?_, fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (by positivity) hm⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
  exact ⟨m, hm.le⟩

end Metric

end Clearance

/-! ### Domain-authentic `[Nontrivial]` witnesses in `Fin 3 → ℝ` -/

section Witnesses

/-- Clearance witness: the collision-free `3`-tuple `![0, 2, 5] : Fin 3 → ℝ` has exact minimum
pairwise separation `tupleClearance ![0, 2, 5] = 2`. -/
theorem tupleClearance_witness_fin_three :
    tupleClearance (![(0 : ℝ), 2, 5] : Fin 3 → ℝ) = 2 := by
  apply le_antisymm
  · have hle := tupleClearance_le_dist_of_ne (![(0 : ℝ), 2, 5] : Fin 3 → ℝ) (i := 0) (j := 1)
      (by decide)
    norm_num [Real.dist_eq] at hle
    exact hle
  · rw [le_tupleClearance_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.dist_eq] <;> norm_num

/-- Non-collision witness: the `3`-tuple `![0, 2, 5] : Fin 3 → ℝ` does not belong to
`fatDiagonal ℝ (Fin 3)`. -/
theorem notMem_fatDiagonal_witness_fin_three :
    (![(0 : ℝ), 2, 5] : Fin 3 → ℝ) ∉ fatDiagonal ℝ (Fin 3) := by
  rw [← tupleClearance_pos_iff, tupleClearance_witness_fin_three]
  norm_num

/-- Collision witness: the `3`-tuple `![0, 2, 2] : Fin 3 → ℝ` belongs to `fatDiagonal ℝ (Fin 3)`. -/
theorem mem_fatDiagonal_collision_fin_three :
    (![(0 : ℝ), 2, 2] : Fin 3 → ℝ) ∈ fatDiagonal ℝ (Fin 3) :=
  mem_fatDiagonal.mpr ⟨1, 2, by decide, rfl⟩

/-- Zero-clearance witness: the colliding `3`-tuple `![0, 2, 2] : Fin 3 → ℝ` has minimum pairwise
separation `tupleClearance ![0, 2, 2] = 0`. -/
theorem tupleClearance_collision_fin_three :
    tupleClearance (![(0 : ℝ), 2, 2] : Fin 3 → ℝ) = 0 :=
  tupleClearance_eq_zero_iff.mpr mem_fatDiagonal_collision_fin_three

end Witnesses

end PaperLib.Topology
