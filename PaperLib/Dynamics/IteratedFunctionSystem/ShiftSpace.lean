module

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite

/-!
# Non-Overlapping and Locally Finite Iterated Function Systems and the Metric Shift Space

This module develops non-overlapping and locally finite indexed families of self-maps (possibly over
infinite alphabets) together with the unilateral metric shift space `Dynamics.MetricShiftSpace ι`
endowed with the Miculescu–Mihail weighted series metric:
1. **Non-overlapping and locally finite iterated function systems**: disjoint-image separation
   `Dynamics.IsNonOverlappingIFS` with range and `Set.univ` characterizations, and neighborhood
   local finiteness `Dynamics.IsLocallyFiniteIFS` with subset monotonicity and automatic finiteness
   over `[Finite ι]`.
2. **Unilateral metric shift space and symbolic operations**: `Dynamics.MetricShiftSpace ι` wrapping
   infinite sequences `ℕ → ι` with `FunLike`, `equivFun`, constant words `const`,
   cardinality/inhabitation instances (`Nonempty`, `IsEmpty`, `Subsingleton`, `Nontrivial`,
   `Infinite`, `Inhabited`), left shift `shift`, right-shift branch maps `prepend`, finite-word
   right shifts `prependWord`, prefix truncation `prefixWord`, and cylinder sets `cylinder` bridged
   to `Dynamics.seqShift`, `Dynamics.seqPrepend`, `Dynamics.seqAppendWord`, `Dynamics.seqRestrict`,
   and `Dynamics.wordMap`.
3. **Miculescu–Mihail shift metric, topology, completeness, compactness, and right-shift IFS**:
   the `MetricSpace (MetricShiftSpace ι)` instance with $d_\Lambda(\alpha, \beta) =
   \sum_{n=0}^{\infty} (1 - \delta_{\alpha_n, \beta_n}) / 3^{n+1} \le 1/2$, `BoundedSpace`, sharp
   prefix upper/lower bounds, $1/3$-similarity of `prepend`, coordinatewise convergence and product
   homeomorphism `homeomorphPiDiscrete`, `CompleteSpace`, `TotallyDisconnectedSpace`, equivalence of
   `CompactSpace` / `SeqCompactSpace` with `Finite ι`, and proof that `MetricShiftSpace.prepend` is
   both non-overlapping and locally finite on `MetricShiftSpace ι`.

## Main declarations

- `Dynamics.IsNonOverlappingIFS`, `Dynamics.isNonOverlappingIFS_iff_disjoint_range`,
  `Dynamics.isNonOverlappingIFS_iff_disjoint_image_univ`,
  `Dynamics.IsNonOverlappingIFS.eq_of_mem_image`, `Dynamics.IsLocallyFiniteIFS`,
  `Dynamics.isLocallyFiniteIFS_iff_image_univ`, `Dynamics.finite_inter_image_of_finite_inter_range`,
  `Dynamics.IsLocallyFiniteIFS.exists_nhds_finite_inter_image`,
  `Dynamics.IsLocallyFiniteIFS.of_finite`: non-overlapping and locally finite indexed families of
  self-maps.
- `Dynamics.MetricShiftSpace`, `Dynamics.MetricShiftSpace.equivFun`,
  `Dynamics.MetricShiftSpace.const`, `Dynamics.MetricShiftSpace.shift`,
  `Dynamics.MetricShiftSpace.prepend`, `Dynamics.MetricShiftSpace.prependWord`,
  `Dynamics.MetricShiftSpace.prefixWord`, `Dynamics.MetricShiftSpace.cylinder`,
  `Dynamics.MetricShiftSpace.iUnion_range_prepend`,
  `Dynamics.MetricShiftSpace.iUnion_cylinder_wordsOfLength`,
  `Dynamics.MetricShiftSpace.cylinder_eq_biUnion_wordsOfLength`: unilateral shift space and
  cylinder decompositions.
- `Dynamics.MetricShiftSpace.instMetricSpace`, `Dynamics.MetricShiftSpace.dist_eq_tsum`,
  `Dynamics.MetricShiftSpace.dist_le_one_div_two`, `Dynamics.MetricShiftSpace.instBoundedSpace`,
  `Dynamics.MetricShiftSpace.dist_le_of_forall_eq_lt`,
  `Dynamics.MetricShiftSpace.dist_lt_one_div_pow_three_of_forall_eq_lt`,
  `Dynamics.MetricShiftSpace.one_div_pow_three_succ_le_dist_of_ne`,
  `Dynamics.MetricShiftSpace.eq_of_dist_lt_one_div_pow_three`: Miculescu–Mihail metric and prefix
  bounds.
- `Dynamics.MetricShiftSpace.dist_prepend`,
  `Dynamics.MetricShiftSpace.isContractingSimilarity_prepend`,
  `Dynamics.MetricShiftSpace.lipschitzWith_prepend`, `Dynamics.MetricShiftSpace.dist_prependWord`,
  `Dynamics.MetricShiftSpace.tendsto_iff_forall_eventually_eq`,
  `Dynamics.MetricShiftSpace.homeomorphPiDiscrete`, `Dynamics.MetricShiftSpace.instCompleteSpace`,
  `Dynamics.MetricShiftSpace.instTotallyDisconnectedSpace`,
  `Dynamics.MetricShiftSpace.compactSpace_iff_finite`,
  `Dynamics.MetricShiftSpace.seqCompactSpace_iff_finite`, `Dynamics.isNonOverlappingIFS_prepend`,
  `Dynamics.isLocallyFiniteIFS_prepend`: right-shift similarities, product topology, completeness,
  total disconnectedness, compactness, and canonical non-overlapping locally finite structure.

## Source correspondence

- `sec:iifs-shift-space`: module overview.
- `def:non-overlapping-locally-finite-ifs`: `Dynamics.IsNonOverlappingIFS`,
  `Dynamics.IsLocallyFiniteIFS`.
- `lem:non-overlapping-locally-finite-characterizations`:
  `Dynamics.isNonOverlappingIFS_iff_disjoint_range`,
  `Dynamics.isNonOverlappingIFS_iff_disjoint_image_univ`,
  `Dynamics.IsNonOverlappingIFS.eq_of_mem_image`, `Dynamics.isLocallyFiniteIFS_iff_image_univ`,
  `Dynamics.finite_inter_image_of_finite_inter_range`,
  `Dynamics.IsLocallyFiniteIFS.exists_nhds_finite_inter_image`,
  `Dynamics.IsLocallyFiniteIFS.of_finite`.
- `def:metric-shift-space`: `Dynamics.MetricShiftSpace`, `Dynamics.MetricShiftSpace.equivFun`,
  `Dynamics.MetricShiftSpace.const`, `Dynamics.MetricShiftSpace.shift`,
  `Dynamics.MetricShiftSpace.prepend`, `Dynamics.MetricShiftSpace.prependWord`,
  `Dynamics.MetricShiftSpace.prefixWord`, `Dynamics.MetricShiftSpace.cylinder`,
  `Dynamics.MetricShiftSpace.instMetricSpace`, `Dynamics.MetricShiftSpace.dist_eq_tsum`.
- `thm:shift-space-metric-topology`: `Dynamics.MetricShiftSpace.dist_le_one_div_two`,
  `Dynamics.MetricShiftSpace.instBoundedSpace`, `Dynamics.MetricShiftSpace.dist_le_of_forall_eq_lt`,
  `Dynamics.MetricShiftSpace.dist_lt_one_div_pow_three_of_forall_eq_lt`,
  `Dynamics.MetricShiftSpace.one_div_pow_three_succ_le_dist_of_ne`,
  `Dynamics.MetricShiftSpace.eq_of_dist_lt_one_div_pow_three`,
  `Dynamics.MetricShiftSpace.tendsto_iff_forall_eventually_eq`,
  `Dynamics.MetricShiftSpace.homeomorphPiDiscrete`, `Dynamics.MetricShiftSpace.instCompleteSpace`,
  `Dynamics.MetricShiftSpace.instTotallyDisconnectedSpace`,
  `Dynamics.MetricShiftSpace.compactSpace_iff_finite`,
  `Dynamics.MetricShiftSpace.seqCompactSpace_iff_finite`.
- `prop:shift-space-right-shifts`: `Dynamics.MetricShiftSpace.dist_prepend`,
  `Dynamics.MetricShiftSpace.isContractingSimilarity_prepend`,
  `Dynamics.MetricShiftSpace.lipschitzWith_prepend`, `Dynamics.MetricShiftSpace.dist_prependWord`,
  `Dynamics.MetricShiftSpace.iUnion_range_prepend`,
  `Dynamics.MetricShiftSpace.iUnion_cylinder_wordsOfLength`,
  `Dynamics.MetricShiftSpace.cylinder_eq_biUnion_wordsOfLength`,
  `Dynamics.isNonOverlappingIFS_prepend`, `Dynamics.isLocallyFiniteIFS_prepend`.
- `ex:non-locally-finite-interval-ifs`:
  `Dynamics.exists_isNonOverlappingIFS_not_isLocallyFiniteIFS`,
  `Dynamics.exists_isLocallyFiniteIFS_not_isNonOverlappingIFS`.
-/

@[expose] public section

namespace Dynamics

section NonOverlappingAndLocallyFinite

open Set Filter
open scoped Topology

variable {ι X : Type*}

/-- An indexed family of self-maps $w : \iota \to X \to X$ is non-overlapping if distinct branch
images of every subset $B \subseteq X$ are disjoint: $w_i(B) \cap w_j(B) = \emptyset$ whenever
$i \ne j$. -/
def IsNonOverlappingIFS (w : ι → X → X) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ B : Set X, Disjoint (w i '' B) (w j '' B)

lemma isNonOverlappingIFS_def (w : ι → X → X) :
    IsNonOverlappingIFS w = ∀ ⦃i j : ι⦄, i ≠ j → ∀ B : Set X, Disjoint (w i '' B) (w j '' B) := rfl

@[simp, grind =] lemma isNonOverlappingIFS_iff {w : ι → X → X} :
    IsNonOverlappingIFS w ↔ ∀ ⦃i j : ι⦄, i ≠ j → ∀ B : Set X, Disjoint (w i '' B) (w j '' B) :=
  Iff.rfl

/-- An indexed family $w : \iota \to X \to X$ is non-overlapping if and only if the full branch
ranges $\mathrm{range}(w_i)$ and $\mathrm{range}(w_j)$ are disjoint whenever $i \ne j$. -/
theorem isNonOverlappingIFS_iff_disjoint_range {w : ι → X → X} :
    IsNonOverlappingIFS w ↔ ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (Set.range (w i)) (Set.range (w j)) :=
  ⟨fun hw _ _ hij ↦ by simpa only [image_univ] using hw hij univ,
   fun hw _ _ hij B ↦ (hw hij).mono (image_subset_range _ B) (image_subset_range _ B)⟩

/-- An indexed family $w : \iota \to X \to X$ is non-overlapping if and only if
$w_i(X) \cap w_j(X) = \emptyset$ for all $i \ne j$. -/
theorem isNonOverlappingIFS_iff_disjoint_image_univ {w : ι → X → X} :
    IsNonOverlappingIFS w ↔ ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (w i '' univ) (w j '' univ) := by
  simp only [image_univ, isNonOverlappingIFS_iff_disjoint_range]

/-- Under a non-overlapping family $w$, any point belonging to both $w_i(A)$ and $w_j(B)$ forces
$i = j$. -/
theorem IsNonOverlappingIFS.eq_of_mem_image {w : ι → X → X} (hw : IsNonOverlappingIFS w)
    {i j : ι} {A B : Set X} {y : X} (hi : y ∈ w i '' A) (hj : y ∈ w j '' B) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (isNonOverlappingIFS_iff_disjoint_range.mp hw hij)
    (image_subset_range (w i) A hi) (image_subset_range (w j) B hj)

/-- Under a non-overlapping family $w$, $w_i(x_1) = w_j(x_2)$ forces $i = j$. -/
theorem IsNonOverlappingIFS.eq_of_apply_eq {w : ι → X → X} (hw : IsNonOverlappingIFS w)
    {i j : ι} {x₁ x₂ : X} (h : w i x₁ = w j x₂) : i = j :=
  hw.eq_of_mem_image (A := univ) (B := univ) ⟨x₁, mem_univ x₁, rfl⟩ ⟨x₂, mem_univ x₂, h.symm⟩

/-- An indexed family of self-maps $w : \iota \to X \to X$ on a topological space $X$ is locally
finite if every point $y \in X$ has a neighborhood $V \in \mathcal{N}(y)$ meeting
$\mathrm{range}(w_i)$ for only finitely many indices $i \in \iota$. -/
def IsLocallyFiniteIFS [TopologicalSpace X] (w : ι → X → X) : Prop :=
  ∀ y : X, ∃ V ∈ 𝓝 y, {i : ι | (V ∩ Set.range (w i)).Nonempty}.Finite

lemma isLocallyFiniteIFS_def [TopologicalSpace X] (w : ι → X → X) :
    IsLocallyFiniteIFS w = ∀ y : X, ∃ V ∈ 𝓝 y, {i : ι | (V ∩ Set.range (w i)).Nonempty}.Finite :=
  rfl

@[simp, grind =] lemma isLocallyFiniteIFS_iff [TopologicalSpace X] {w : ι → X → X} :
    IsLocallyFiniteIFS w ↔ ∀ y : X, ∃ V ∈ 𝓝 y, {i : ι | (V ∩ Set.range (w i)).Nonempty}.Finite :=
  Iff.rfl

/-- Characterization of `Dynamics.IsLocallyFiniteIFS` via full-space images $w_i(X)$. -/
theorem isLocallyFiniteIFS_iff_image_univ [TopologicalSpace X] {w : ι → X → X} :
    IsLocallyFiniteIFS w ↔ ∀ y : X, ∃ V ∈ 𝓝 y, {i : ι | (V ∩ w i '' univ).Nonempty}.Finite := by
  simp only [image_univ, isLocallyFiniteIFS_iff]

/-- If a set $V \subseteq X$ meets $\mathrm{range}(w_i)$ for only finitely many $i \in \iota$, then
for every subset $A \subseteq X$ it also meets $w_i(A)$ for only finitely many $i \in \iota$. -/
theorem finite_inter_image_of_finite_inter_range {w : ι → X → X} {V : Set X}
    (hV : {i : ι | (V ∩ Set.range (w i)).Nonempty}.Finite) (A : Set X) :
    {i : ι | (V ∩ w i '' A).Nonempty}.Finite :=
  hV.subset fun i hi ↦ hi.mono (inter_subset_inter_right V (image_subset_range (w i) A))

/-- For a locally finite family $w$ on $X$ and any point $y \in X$, there exists a neighborhood
$V \in \mathcal{N}(y)$ that meets $w_i(A)$ for only finitely many $i \in \iota$, uniformly for all
subsets $A \subseteq X$. -/
theorem IsLocallyFiniteIFS.exists_nhds_finite_inter_image [TopologicalSpace X] {w : ι → X → X}
    (hw : IsLocallyFiniteIFS w) (y : X) :
    ∃ V ∈ 𝓝 y, ∀ A : Set X, {i : ι | (V ∩ w i '' A).Nonempty}.Finite := by
  rcases hw y with ⟨V, hV, hfin⟩
  exact ⟨V, hV, finite_inter_image_of_finite_inter_range hfin⟩

/-- Every indexed family of self-maps over a finite index type `[Finite ι]` is locally finite. -/
theorem IsLocallyFiniteIFS.of_finite [TopologicalSpace X] [Finite ι] (w : ι → X → X) :
    IsLocallyFiniteIFS w :=
  fun _ ↦ ⟨univ, univ_mem, Set.toFinite _⟩

end NonOverlappingAndLocallyFinite

/-- The unilateral shift space $\Lambda(\iota) = \iota^{\mathbb{N}}$ of infinite symbolic sequences
over an alphabet $\iota$, equipped with the Miculescu–Mihail weighted series metric. -/
structure MetricShiftSpace (ι : Type*) where
  /-- Underlying infinite sequence $\mathbb{N} \to \iota$. -/
  toSeq : ℕ → ι

namespace MetricShiftSpace

section SymbolicStructure

open Set

variable {ι : Type*}

/-- Function-like coercion from `Dynamics.MetricShiftSpace ι` to `ℕ → ι`. -/
instance instFunLike : FunLike (MetricShiftSpace ι) ℕ ι where
  coe := toSeq
  coe_injective | ⟨_⟩, ⟨_⟩, rfl => rfl

@[ext] lemma ext {α β : MetricShiftSpace ι} (h : ∀ n : ℕ, α n = β n) : α = β := DFunLike.ext α β h

@[simp, grind =] lemma coe_mk (f : ℕ → ι) : ⇑(mk f) = f := rfl

@[simp, grind =] lemma mk_apply (f : ℕ → ι) (n : ℕ) : (mk f) n = f n := rfl

@[simp, grind =] lemma toSeq_eq_coe (ω : MetricShiftSpace ι) : ω.toSeq = ⇑ω := rfl

@[simp] lemma eta (ω : MetricShiftSpace ι) : mk ⇑ω = ω := rfl

/-- Canonical equivalence between `Dynamics.MetricShiftSpace ι` and `ℕ → ι`. -/
@[simps] def equivFun (ι : Type*) : MetricShiftSpace ι ≃ (ℕ → ι) where
  toFun ω := ⇑ω
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The constant infinite word $(a, a, \dots) \in \Lambda(\iota)$. -/
def const (a : ι) : MetricShiftSpace ι := ⟨fun _ ↦ a⟩

lemma const_def (a : ι) : const a = ⟨fun _ ↦ a⟩ := rfl

@[simp, grind =] lemma coe_const (a : ι) : ⇑(const a) = fun _ ↦ a := rfl

@[simp, grind =] lemma const_apply (a : ι) (n : ℕ) : const a n = a := rfl

lemma const_injective : Function.Injective (const (ι := ι)) :=
  fun _ _ h ↦ congr_arg (fun ω : MetricShiftSpace ι ↦ ω 0) h

@[simp, grind =] lemma const_inj {a b : ι} : const a = const b ↔ a = b := const_injective.eq_iff

/-- `Inhabited` instance on `MetricShiftSpace ι` induced by `[Inhabited ι]`. -/
instance instInhabited [Inhabited ι] : Inhabited (MetricShiftSpace ι) := ⟨const default⟩

/-- `Nonempty` instance on `MetricShiftSpace ι` induced by `[Nonempty ι]`. -/
instance instNonempty [Nonempty ι] : Nonempty (MetricShiftSpace ι) :=
  Nonempty.map const ‹Nonempty ι›

/-- `IsEmpty` instance on `MetricShiftSpace ι` induced by `[IsEmpty ι]`. -/
instance instIsEmpty [IsEmpty ι] : IsEmpty (MetricShiftSpace ι) := ⟨fun ω ↦ isEmptyElim (ω 0)⟩

/-- `Subsingleton` instance on `MetricShiftSpace ι` induced by `[Subsingleton ι]`. -/
instance instSubsingleton [Subsingleton ι] : Subsingleton (MetricShiftSpace ι) :=
  (equivFun ι).injective.subsingleton

/-- `Nontrivial` instance on `MetricShiftSpace ι` induced by `[Nontrivial ι]`. -/
instance instNontrivial [Nontrivial ι] : Nontrivial (MetricShiftSpace ι) :=
  const_injective.nontrivial

/-- `Infinite` instance on `MetricShiftSpace ι` whenever `[Nontrivial ι]`. -/
instance instInfinite [Nontrivial ι] : Infinite (MetricShiftSpace ι) := by
  classical
  rcases exists_pair_ne ι with ⟨a, b, hab⟩
  refine Infinite.of_injective
    (fun k : ℕ ↦ (⟨fun n ↦ if n = k then a else b⟩ : MetricShiftSpace ι)) ?_
  intro j k hjk; by_contra hne
  have hval := congr_arg (fun ω : MetricShiftSpace ι ↦ ω j) hjk
  simp only [mk_apply, ↓reduceIte, ite_eq_right hne] at hval
  exact hab hval

@[simp] lemma nonempty_iff : Nonempty (MetricShiftSpace ι) ↔ Nonempty ι :=
  ⟨fun ⟨ω⟩ ↦ ⟨ω 0⟩, fun _ ↦ inferInstance⟩

@[simp] lemma isEmpty_iff : IsEmpty (MetricShiftSpace ι) ↔ IsEmpty ι :=
  ⟨fun h ↦ ⟨fun a ↦ h.false (const a)⟩, fun _ ↦ inferInstance⟩

@[simp] lemma subsingleton_iff : Subsingleton (MetricShiftSpace ι) ↔ Subsingleton ι :=
  ⟨fun _ ↦ const_injective.subsingleton, fun _ ↦ inferInstance⟩

@[simp] lemma nontrivial_iff : Nontrivial (MetricShiftSpace ι) ↔ Nontrivial ι := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_subsingleton_iff_nontrivial]

@[simp] lemma infinite_iff : Infinite (MetricShiftSpace ι) ↔ Nontrivial ι :=
  ⟨fun _ ↦ by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact not_finite (MetricShiftSpace ι),
   fun _ ↦ inferInstance⟩

/-- Unilateral left shift $\sigma(\omega)_n = \omega_{n + 1}$ on `MetricShiftSpace ι`. -/
def shift (ω : MetricShiftSpace ι) : MetricShiftSpace ι := ⟨seqShift ω⟩

lemma shift_def (ω : MetricShiftSpace ι) : shift ω = ⟨seqShift ω⟩ := rfl

@[simp, grind =] lemma coe_shift (ω : MetricShiftSpace ι) : ⇑(shift ω) = seqShift ω := rfl

@[simp, grind =] lemma shift_apply (ω : MetricShiftSpace ι) (n : ℕ) : shift ω n = ω (n + 1) := rfl

@[simp, grind =] lemma shift_iterate_apply (k : ℕ) (ω : MetricShiftSpace ι) (n : ℕ) :
    shift^[k] ω n = ω (n + k) := by
  induction k generalizing ω with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, shift_apply]; congr 1

@[simp] lemma coe_shift_iterate (k : ℕ) (ω : MetricShiftSpace ι) :
    ⇑(shift^[k] ω) = seqShift^[k] ⇑ω := by
  ext n; simp

@[simp, grind =] lemma shift_const (a : ι) : shift (const a) = const a := rfl

/-- Right-shift branch map $F_i(\omega) = i\omega$ prepending $i \in \iota$ to
$\omega \in \Lambda(\iota)$. -/
def prepend (i : ι) (ω : MetricShiftSpace ι) : MetricShiftSpace ι := ⟨seqPrepend i ω⟩

lemma prepend_def (i : ι) (ω : MetricShiftSpace ι) : prepend i ω = ⟨seqPrepend i ω⟩ := rfl

@[simp, grind =] lemma coe_prepend (i : ι) (ω : MetricShiftSpace ι) :
    ⇑(prepend i ω) = seqPrepend i ω := rfl

@[simp, grind =] lemma prepend_zero (i : ι) (ω : MetricShiftSpace ι) : prepend i ω 0 = i := rfl

@[simp, grind =] lemma prepend_succ (i : ι) (ω : MetricShiftSpace ι) (n : ℕ) :
    prepend i ω (n + 1) = ω n := rfl

@[simp, grind =] lemma shift_prepend (i : ι) (ω : MetricShiftSpace ι) :
    shift (prepend i ω) = ω := by
  ext n; rfl

@[simp, grind =] lemma prepend_zero_shift (ω : MetricShiftSpace ι) :
    prepend (ω 0) (shift ω) = ω := by
  ext n; cases n <;> rfl

lemma prepend_injective (i : ι) : Function.Injective (prepend i) :=
  Function.LeftInverse.injective (shift_prepend i)

lemma range_prepend (i : ι) : Set.range (prepend i) = {ω : MetricShiftSpace ι | ω 0 = i} := by
  ext ω; simp only [mem_range, mem_ofPred_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ⟨shift ω, by rw [← h, prepend_zero_shift]⟩⟩

/-- Finite-word right-shift map $F_u(\omega) = u\omega$ on `MetricShiftSpace ι`. -/
def prependWord (u : Word ι) (ω : MetricShiftSpace ι) : MetricShiftSpace ι := ⟨seqAppendWord u ω⟩

lemma prependWord_def (u : Word ι) (ω : MetricShiftSpace ι) :
    prependWord u ω = ⟨seqAppendWord u ω⟩ := rfl

@[simp, grind =] lemma coe_prependWord (u : Word ι) (ω : MetricShiftSpace ι) :
    ⇑(prependWord u ω) = seqAppendWord u ω := rfl

@[simp, grind =] lemma prependWord_nil (ω : MetricShiftSpace ι) : prependWord [] ω = ω := rfl

@[simp, grind =] lemma prependWord_cons (i : ι) (u : Word ι) (ω : MetricShiftSpace ι) :
    prependWord (i :: u) ω = prepend i (prependWord u ω) := rfl

@[simp, grind =] lemma prependWord_singleton (i : ι) (ω : MetricShiftSpace ι) :
    prependWord [i] ω = prepend i ω := rfl

@[simp, grind =] lemma prependWord_append (u v : Word ι) (ω : MetricShiftSpace ι) :
    prependWord (u ++ v) ω = prependWord u (prependWord v ω) := by ext n; simp

/-- Agreement between `MetricShiftSpace.prependWord` and
`Dynamics.wordMap MetricShiftSpace.prepend`. -/
theorem prependWord_eq_wordMap (u : Word ι) : prependWord u = wordMap prepend u := by
  induction u with | nil => rfl | cons i u ih => funext ω; simp [ih]

@[simp, grind =] lemma shift_iterate_prependWord (u : Word ι) (ω : MetricShiftSpace ι) :
    shift^[u.length] (prependWord u ω) = ω := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.length_cons, Function.iterate_succ_apply, prependWord_cons, shift_prepend, ih]

/-- Length-$m$ prefix word $[\omega]_m \in \iota^m$ of $\omega \in \Lambda(\iota)$. -/
def prefixWord (ω : MetricShiftSpace ι) (m : ℕ) : Word ι := seqRestrict ω m

lemma prefixWord_def (ω : MetricShiftSpace ι) (m : ℕ) : prefixWord ω m = seqRestrict ω m := rfl

@[simp, grind =] lemma prefixWord_zero (ω : MetricShiftSpace ι) : prefixWord ω 0 = [] := rfl

@[simp, grind =] lemma prefixWord_succ (ω : MetricShiftSpace ι) (m : ℕ) :
    prefixWord ω (m + 1) = ω 0 :: prefixWord (shift ω) m := rfl

@[simp, grind =] lemma length_prefixWord (ω : MetricShiftSpace ι) (m : ℕ) :
    (prefixWord ω m).length = m := length_seqRestrict ω m

lemma prefixWord_mem_wordsOfLength (ω : MetricShiftSpace ι) (m : ℕ) :
    prefixWord ω m ∈ wordsOfLength ι m := length_seqRestrict ω m

@[grind =] lemma prefixWord_prepend_succ (i : ι) (ω : MetricShiftSpace ι) (m : ℕ) :
    prefixWord (prepend i ω) (m + 1) = i :: prefixWord ω m := rfl

@[simp, grind =] lemma prefixWord_prependWord (u : Word ι) (ω : MetricShiftSpace ι) :
    prefixWord (prependWord u ω) u.length = u := seqRestrict_seqAppendWord u ω

lemma prependWord_prefixWord_shift (ω : MetricShiftSpace ι) (m : ℕ) :
    prependWord (prefixWord ω m) (shift^[m] ω) = ω := by
  ext n; rw [coe_prependWord, prefixWord_def, coe_shift_iterate]
  exact congr_fun (seqAppendWord_seqRestrict_seqShift ⇑ω m) n

lemma prefixWord_eq_iff {α β : MetricShiftSpace ι} {m : ℕ} :
    prefixWord α m = prefixWord β m ↔ ∀ k < m, α k = β k := by
  induction m generalizing α β with
  | zero => simp
  | succ m ih =>
    rw [prefixWord_succ, prefixWord_succ, List.cons.injEq, ih]
    refine ⟨fun ⟨h0, hm⟩ k hk ↦ ?_,
      fun h ↦ ⟨h 0 (Nat.zero_lt_succ m), fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)⟩⟩
    cases k with | zero => exact h0 | succ k => exact hm k (Nat.lt_of_succ_lt_succ hk)

/-- Cylinder set $\Lambda_u = F_u(\Lambda(\iota))$ associated with a finite word $u \in \iota^*$. -/
def cylinder (u : Word ι) : Set (MetricShiftSpace ι) := Set.range (prependWord u)

lemma cylinder_def (u : Word ι) : cylinder u = Set.range (prependWord u) := rfl

@[simp, grind =] lemma cylinder_nil : cylinder ([] : Word ι) = univ := by ext ω; simp [cylinder]

@[simp, grind =] lemma cylinder_singleton (i : ι) : cylinder [i] = Set.range (prepend i) := rfl

@[simp, grind =] lemma cylinder_cons (i : ι) (u : Word ι) :
    cylinder (i :: u) = prepend i '' cylinder u := by ext ω; simp [cylinder]

lemma cylinder_eq_ifsCell (u : Word ι) : cylinder u = ifsCell prepend univ u := by
  rw [ifsCell_def, ← prependWord_eq_wordMap, image_univ, cylinder_def]

@[simp, grind =] lemma mem_cylinder_iff {u : Word ι} {ω : MetricShiftSpace ι} :
    ω ∈ cylinder u ↔ prefixWord ω u.length = u := by
  refine ⟨fun ⟨η, h⟩ ↦ h ▸ prefixWord_prependWord u η, fun h ↦ ⟨shift^[u.length] ω, ?_⟩⟩
  conv_lhs => rw [← h]
  rw [length_prefixWord, prependWord_prefixWord_shift]

/-- Self-similarity decomposition $\bigcup_{i \in \iota} F_i(\Lambda(\iota)) = \Lambda(\iota)$. -/
theorem iUnion_range_prepend (ι : Type*) :
    (⋃ i : ι, Set.range (prepend i)) = (univ : Set (MetricShiftSpace ι)) := by
  ext ω; simp only [mem_iUnion, mem_range, mem_univ, iff_true]
  exact ⟨ω 0, shift ω, prepend_zero_shift ω⟩

/-- Level-$m$ cylinder cover $\bigcup_{u \in \iota^m} \Lambda_u = \Lambda(\iota)$. -/
theorem iUnion_cylinder_wordsOfLength (ι : Type*) (m : ℕ) :
    (⋃ u ∈ wordsOfLength ι m, cylinder u) = (univ : Set (MetricShiftSpace ι)) := by
  ext ω; simp only [mem_iUnion, mem_wordsOfLength_iff, mem_cylinder_iff, mem_univ, iff_true]
  exact ⟨prefixWord ω m, length_prefixWord ω m, by rw [length_prefixWord]⟩

/-- Cylinder refinement identity $\Lambda_w = \bigcup_{u \in \iota^m} \Lambda_{wu}$ for every finite
word $w \in \iota^*$ and $m \in \mathbb{N}$. -/
theorem cylinder_eq_biUnion_wordsOfLength (w : Word ι) (m : ℕ) :
    cylinder w = ⋃ u ∈ wordsOfLength ι m, cylinder (w ++ u) := by
  ext ω; simp only [cylinder_def, mem_range, mem_iUnion, mem_wordsOfLength_iff]
  refine ⟨fun ⟨η, h⟩ ↦ h ▸ ⟨prefixWord η m, length_prefixWord η m, shift^[m] η,
    by rw [prependWord_append, prependWord_prefixWord_shift]⟩,
    fun ⟨u, _, ξ, h⟩ ↦ h ▸ ⟨prependWord u ξ, (prependWord_append w u ξ).symm⟩⟩

end SymbolicStructure

section ShiftMetric

open Set Filter Metric
open scoped NNReal Topology

variable {ι : Type*}

private noncomputable def distTerm (α β : MetricShiftSpace ι) (n : ℕ) : ℝ :=
  (@ite ℝ (α n = β n) (Classical.propDecidable _) 0 1) / (3 : ℝ) ^ (n + 1)

private lemma distTerm_eq_zero_of_eq {α β : MetricShiftSpace ι} {n : ℕ} (h : α n = β n) :
    distTerm α β n = 0 := by rw [distTerm, ite_eq_left h, zero_div]

private lemma distTerm_eq_of_ne {α β : MetricShiftSpace ι} {n : ℕ} (h : α n ≠ β n) :
    distTerm α β n = 1 / (3 : ℝ) ^ (n + 1) := by rw [distTerm, ite_eq_right h]

private lemma distTerm_nonneg (α β : MetricShiftSpace ι) (n : ℕ) : 0 ≤ distTerm α β n := by
  by_cases h : α n = β n
  · rw [distTerm_eq_zero_of_eq h]
  · rw [distTerm_eq_of_ne h]; positivity

private lemma distTerm_le (α β : MetricShiftSpace ι) (n : ℕ) :
    distTerm α β n ≤ 1 / (3 : ℝ) ^ (n + 1) := by
  by_cases h : α n = β n
  · rw [distTerm_eq_zero_of_eq h]; positivity
  · rw [distTerm_eq_of_ne h]

private lemma third_pow_eq (n : ℕ) : ((1 / 3 : ℝ) ^ n) * (1 / 3 : ℝ) = 1 / (3 : ℝ) ^ (n + 1) := by
  rw [one_div, one_div, inv_pow, ← mul_inv, ← pow_succ]

private lemma summable_one_div_pow_three_succ :
    Summable (fun n : ℕ ↦ 1 / (3 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 3 : ℝ) ^ n) * (1 / 3 : ℝ)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  simpa only [third_pow_eq] using hgeom

private lemma tsum_one_div_pow_three_succ :
    (∑' n : ℕ, 1 / (3 : ℝ) ^ (n + 1)) = 1 / 2 := by
  have heq : (fun n : ℕ ↦ 1 / (3 : ℝ) ^ (n + 1)) = fun n ↦ ((1 / 3 : ℝ) ^ n) * (1 / 3 : ℝ) := by
    ext n; exact (third_pow_eq n).symm
  rw [heq, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma summable_distTerm (α β : MetricShiftSpace ι) : Summable (distTerm α β) :=
  Summable.of_nonneg_of_le (distTerm_nonneg α β) (distTerm_le α β) summable_one_div_pow_three_succ

private lemma distTerm_self (α : MetricShiftSpace ι) (n : ℕ) : distTerm α α n = 0 :=
  distTerm_eq_zero_of_eq rfl

private lemma distTerm_comm (α β : MetricShiftSpace ι) (n : ℕ) :
    distTerm α β n = distTerm β α n := by
  by_cases h : α n = β n
  · rw [distTerm_eq_zero_of_eq h, distTerm_eq_zero_of_eq h.symm]
  · rw [distTerm_eq_of_ne h, distTerm_eq_of_ne (Ne.symm h)]

private lemma distTerm_triangle (α β γ : MetricShiftSpace ι) (n : ℕ) :
    distTerm α γ n ≤ distTerm α β n + distTerm β γ n := by
  by_cases h1 : α n = γ n
  · rw [distTerm_eq_zero_of_eq h1]; exact add_nonneg (distTerm_nonneg _ _ _) (distTerm_nonneg _ _ _)
  · rw [distTerm_eq_of_ne h1]
    by_cases h2 : α n = β n
    · rw [distTerm_eq_zero_of_eq h2, distTerm_eq_of_ne (fun h3 ↦ h1 (h2.trans h3)), zero_add]
    · rw [distTerm_eq_of_ne h2]; exact le_add_of_nonneg_right (distTerm_nonneg β γ n)

/-- Miculescu–Mihail metric structure on `Dynamics.MetricShiftSpace ι`, defined by
$d_\Lambda(\alpha, \beta) = \sum_{n=0}^{\infty} (1 - \delta_{\alpha_n, \beta_n}) / 3^{n+1}$. -/
noncomputable instance instMetricSpace : MetricSpace (MetricShiftSpace ι) where
  dist α β := ∑' n : ℕ, (@ite ℝ (α n = β n) (Classical.propDecidable _) 0 1) / (3 : ℝ) ^ (n + 1)
  dist_self α := by change (∑' n : ℕ, distTerm α α n) = 0; simp [distTerm_self]
  dist_comm α β := by
    change (∑' n : ℕ, distTerm α β n) = ∑' n : ℕ, distTerm β α n; simp_rw [distTerm_comm]
  dist_triangle α β γ := by
    change (∑' n : ℕ, distTerm α γ n) ≤ (∑' n : ℕ, distTerm α β n) + ∑' n : ℕ, distTerm β γ n
    rw [← (summable_distTerm α β).tsum_add (summable_distTerm β γ)]
    exact (summable_distTerm α γ).tsum_le_tsum (distTerm_triangle α β γ)
      ((summable_distTerm α β).add (summable_distTerm β γ))
  eq_of_dist_eq_zero {α β} h := by
    ext n; by_contra hne
    have hle : 1 / (3 : ℝ) ^ (n + 1) ≤ ∑' k : ℕ, distTerm α β k := by
      rw [← distTerm_eq_of_ne hne]
      exact (summable_distTerm α β).le_tsum n fun k _ ↦ distTerm_nonneg α β k
    exact (by positivity : (0 : ℝ) < 1 / (3 : ℝ) ^ (n + 1)).not_ge (hle.trans_eq h)

/-- Explicit series formula for the Miculescu–Mihail distance on `MetricShiftSpace ι`. -/
theorem dist_eq_tsum (α β : MetricShiftSpace ι) :
    dist α β =
      ∑' n : ℕ, (@ite ℝ (α n = β n) (Classical.propDecidable _) 0 1) / (3 : ℝ) ^ (n + 1) := rfl

/-- Summability of the coordinatewise series defining `dist α β` on `MetricShiftSpace ι`. -/
theorem summable_dist_series (α β : MetricShiftSpace ι) :
    Summable (fun n : ℕ ↦
      (@ite ℝ (α n = β n) (Classical.propDecidable _) 0 1) / (3 : ℝ) ^ (n + 1)) :=
  summable_distTerm α β

/-- Uniform upper bound $d_\Lambda(\alpha, \beta) \le 1/2$ on `MetricShiftSpace ι`. -/
theorem dist_le_one_div_two (α β : MetricShiftSpace ι) : dist α β ≤ 1 / 2 := by
  rw [← tsum_one_div_pow_three_succ]
  exact (summable_distTerm α β).tsum_le_tsum (distTerm_le α β) summable_one_div_pow_three_succ

/-- For distinct constant words `const a` and `const b` ($a \ne b$), $d_\Lambda = 1/2$. -/
theorem dist_const_of_ne {a b : ι} (hab : a ≠ b) : dist (const a) (const b) = 1 / 2 := by
  change (∑' n : ℕ, distTerm (const a) (const b) n) = 1 / 2
  have heq : distTerm (const a) (const b) = fun n : ℕ ↦ 1 / (3 : ℝ) ^ (n + 1) :=
    funext fun _ ↦ distTerm_eq_of_ne (by simpa using hab)
  rw [heq, tsum_one_div_pow_three_succ]

/-- `MetricShiftSpace ι` is a bounded metric space of diameter at most $1/2$. -/
instance instBoundedSpace : BoundedSpace (MetricShiftSpace ι) where
  bounded_univ := Metric.isBounded_iff.mpr ⟨1 / 2, fun α _ β _ ↦ dist_le_one_div_two α β⟩

/-- Prefix upper bound: if $\alpha_k = \beta_k$ for all $k < m$, then
$d_\Lambda(\alpha, \beta) \le \frac{1}{2 \cdot 3^m}$. -/
theorem dist_le_of_forall_eq_lt {α β : MetricShiftSpace ι} {m : ℕ} (h : ∀ k < m, α k = β k) :
    dist α β ≤ 1 / (2 * (3 : ℝ) ^ m) := by
  change (∑' n : ℕ, distTerm α β n) ≤ 1 / (2 * (3 : ℝ) ^ m)
  rw [← (summable_distTerm α β).sum_add_tsum_nat_add m]
  have hsum0 : (∑ k ∈ Finset.range m, distTerm α β k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ distTerm_eq_zero_of_eq (h k (Finset.mem_range.mp hk))
  rw [hsum0, zero_add]
  have htail : (∑' j : ℕ, distTerm α β (j + m)) ≤
      ∑' j : ℕ, (1 / (3 : ℝ) ^ m) * (1 / (3 : ℝ) ^ (j + 1)) := by
    refine ((summable_distTerm α β).comp_injective (add_left_injective m)).tsum_le_tsum
      (fun j ↦ ?_) (summable_one_div_pow_three_succ.mul_left _)
    calc distTerm α β (j + m)
        ≤ 1 / (3 : ℝ) ^ (j + m + 1) := distTerm_le α β (j + m)
      _ = (1 / (3 : ℝ) ^ m) * (1 / (3 : ℝ) ^ (j + 1)) := by
        rw [one_div_mul_one_div, ← pow_add]; ring_nf
  refine htail.trans_eq ?_
  rw [tsum_mul_left, tsum_one_div_pow_three_succ]; ring

/-- Strict prefix upper bound: if $\alpha_k = \beta_k$ for all $k < m$, then
$d_\Lambda(\alpha, \beta) < \frac{1}{3^m}$. -/
theorem dist_lt_one_div_pow_three_of_forall_eq_lt {α β : MetricShiftSpace ι} {m : ℕ}
    (h : ∀ k < m, α k = β k) : dist α β < 1 / (3 : ℝ) ^ m := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  refine (dist_le_of_forall_eq_lt h).trans_lt ?_
  rw [div_lt_div_iff₀ (by positivity) hpos]; linarith

/-- Single-coordinate lower bound: if $\alpha_m \ne \beta_m$, then
$\frac{1}{3^{m + 1}} \le d_\Lambda(\alpha, \beta)$. -/
theorem one_div_pow_three_succ_le_dist_of_ne {α β : MetricShiftSpace ι} {m : ℕ} (h : α m ≠ β m) :
    1 / (3 : ℝ) ^ (m + 1) ≤ dist α β := by
  change 1 / (3 : ℝ) ^ (m + 1) ≤ ∑' n : ℕ, distTerm α β n
  rw [← distTerm_eq_of_ne h]
  exact (summable_distTerm α β).le_tsum m fun k _ ↦ distTerm_nonneg α β k

/-- Converse prefix bound: if $d_\Lambda(\alpha, \beta) < \frac{1}{3^m}$, then $\alpha_k = \beta_k$
for all $k < m$. -/
theorem eq_of_dist_lt_one_div_pow_three {α β : MetricShiftSpace ι} {m : ℕ}
    (h : dist α β < 1 / (3 : ℝ) ^ m) {k : ℕ} (hk : k < m) : α k = β k := by
  by_contra hne
  have hle1 : 1 / (3 : ℝ) ^ m ≤ 1 / (3 : ℝ) ^ (k + 1) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_of_lt hk))
  exact h.not_ge (hle1.trans (one_div_pow_three_succ_le_dist_of_ne hne))

/-- Each right-shift branch map `prepend i` scales distances by exact factor $1/3$. -/
@[simp, grind =]
theorem dist_prepend (i : ι) (α β : MetricShiftSpace ι) :
    dist (prepend i α) (prepend i β) = (1 / 3 : ℝ) * dist α β := by
  change (∑' n : ℕ, distTerm (prepend i α) (prepend i β) n) =
    (1 / 3 : ℝ) * ∑' n : ℕ, distTerm α β n
  rw [(summable_distTerm (prepend i α) (prepend i β)).tsum_eq_zero_add,
    distTerm_eq_zero_of_eq (by simp : prepend i α 0 = prepend i β 0), zero_add, ← tsum_mul_left]
  congr 1; ext n
  by_cases h : α n = β n
  · rw [distTerm_eq_zero_of_eq (by simpa using h), distTerm_eq_zero_of_eq h, mul_zero]
  · rw [distTerm_eq_of_ne (by simpa using h), distTerm_eq_of_ne h, pow_succ]; ring

/-- Each right-shift branch map `prepend i` is a contracting similarity of ratio $1/3$. -/
theorem isContractingSimilarity_prepend (i : ι) :
    IsContractingSimilarity (1 / 3 : ℝ) (prepend i) :=
  ⟨by norm_num, by norm_num, dist_prepend i⟩

/-- Each right-shift branch map `prepend i` is $(1/3)$-Lipschitz. -/
theorem lipschitzWith_prepend (i : ι) : LipschitzWith (1 / 3 : ℝ≥0) (prepend i) :=
  LipschitzWith.of_dist_le_mul fun α β ↦ by rw [dist_prepend]; push_cast; exact le_rfl

/-- Finite-word right-shift similarity identity
$d_\Lambda(F_u(\alpha), F_u(\beta)) = (1 / 3^{|u|})\, d_\Lambda(\alpha, \beta)$. -/
@[simp, grind =]
theorem dist_prependWord (u : Word ι) (α β : MetricShiftSpace ι) :
    dist (prependWord u α) (prependWord u β) = (1 / (3 : ℝ) ^ u.length) * dist α β := by
  induction u with
  | nil => simp
  | cons i u ih =>
    rw [prependWord_cons, prependWord_cons, dist_prepend, ih, List.length_cons, pow_succ']; ring

/-- Left shift is $3$-Lipschitz on `MetricShiftSpace ι`. -/
theorem lipschitzWith_shift : LipschitzWith 3 (shift (ι := ι)) := by
  refine LipschitzWith.of_dist_le_mul fun α β ↦ ?_
  change (∑' n : ℕ, distTerm (shift α) (shift β) n) ≤ (3 : ℝ≥0) * ∑' n : ℕ, distTerm α β n
  rw [(summable_distTerm α β).tsum_eq_zero_add, NNReal.coe_ofNat, mul_add, ← tsum_mul_left]
  have h0 : 0 ≤ (3 : ℝ) * distTerm α β 0 := mul_nonneg (by positivity) (distTerm_nonneg α β 0)
  have htail : (∑' n : ℕ, distTerm (shift α) (shift β) n) =
      ∑' n : ℕ, (3 : ℝ) * distTerm α β (n + 1) := by
    congr 1; ext n
    by_cases h : α (n + 1) = β (n + 1)
    · rw [distTerm_eq_zero_of_eq (by simpa using h), distTerm_eq_zero_of_eq h, mul_zero]
    · rw [distTerm_eq_of_ne (by simpa using h), distTerm_eq_of_ne h, pow_succ]; ring
  linarith

/-- Filter convergence in `MetricShiftSpace ι` coincides with coordinatewise eventual equality. -/
theorem tendsto_iff_forall_eventually_eq {γ : Type*} {u : γ → MetricShiftSpace ι} {l : Filter γ}
    {α : MetricShiftSpace ι} :
    Tendsto u l (𝓝 α) ↔ ∀ n : ℕ, ∀ᶠ k in l, u k n = α n := by
  rw [Metric.tendsto_nhds]
  refine ⟨fun h n ↦ (h _ (by positivity : (0 : ℝ) < 1 / (3 : ℝ) ^ (n + 1))).mono
    fun k hk ↦ eq_of_dist_lt_one_div_pow_three hk (Nat.lt_succ_self n), fun h ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 3 : ℝ) ^ m < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  have hall : ∀ᶠ k in l, ∀ n < m, u k n = α n := by
    simp_rw [← Finset.mem_range]; exact (eventually_all_finset (Finset.range m)).mpr fun n _ ↦ h n
  refine hall.mono fun k hk ↦ (dist_lt_one_div_pow_three_of_forall_eq_lt hk).trans ?_
  simpa [one_div, inv_pow] using hm

/-- Every coordinate evaluation `ω ↦ ω n` is continuous into `ι` equipped with any discrete
topology. -/
theorem continuous_eval [TopologicalSpace ι] [DiscreteTopology ι] (n : ℕ) :
    Continuous (fun ω : MetricShiftSpace ι ↦ ω n) := by
  rw [continuous_iff_continuousAt]; intro α
  rw [ContinuousAt, nhds_discrete ι, tendsto_pure]
  exact (tendsto_iff_forall_eventually_eq.mp tendsto_id) n

/-- When the alphabet `ι` carries the discrete topology, `MetricShiftSpace ι` is homeomorphic to the
product space `ℕ → ι`. -/
def homeomorphPiDiscrete [TopologicalSpace ι] [DiscreteTopology ι] :
    MetricShiftSpace ι ≃ₜ (ℕ → ι) where
  toEquiv := equivFun ι
  continuous_toFun := continuous_pi continuous_eval
  continuous_invFun := by
    rw [continuous_iff_continuousAt]; intro f
    rw [ContinuousAt, tendsto_iff_forall_eventually_eq]; intro n
    have hcont : ContinuousAt (fun g : ℕ → ι ↦ g n) f := (_root_.continuous_apply n).continuousAt
    rwa [ContinuousAt, nhds_discrete ι, tendsto_pure] at hcont

@[simp, grind =] lemma homeomorphPiDiscrete_apply [TopologicalSpace ι] [DiscreteTopology ι]
    (ω : MetricShiftSpace ι) : homeomorphPiDiscrete ω = ⇑ω := rfl

@[simp, grind =] lemma homeomorphPiDiscrete_symm_apply [TopologicalSpace ι] [DiscreteTopology ι]
    (f : ℕ → ι) : homeomorphPiDiscrete.symm f = ⟨f⟩ := rfl

/-- Completeness of the Miculescu–Mihail shift space `MetricShiftSpace ι` for any alphabet `ι`. -/
instance instCompleteSpace : CompleteSpace (MetricShiftSpace ι) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hstab : ∀ n : ℕ, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, u p n = u q n := fun n ↦ by
    rcases hu (1 / (3 : ℝ) ^ (n + 1)) (by positivity) with ⟨N, hN⟩
    exact ⟨N, fun p hp q hq ↦ eq_of_dist_lt_one_div_pow_three (hN p hp q hq) (Nat.lt_succ_self n)⟩
  choose N hN using hstab
  exact ⟨⟨fun n ↦ u (N n) n⟩, tendsto_iff_forall_eventually_eq.mpr fun n ↦
    eventually_atTop.mpr ⟨N n, fun k hk ↦ hN n k hk (N n) le_rfl⟩⟩

/-- `MetricShiftSpace ι` is totally disconnected for every alphabet `ι`. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (MetricShiftSpace ι) := by
  refine ⟨fun s _ hs α hα β hβ ↦ (ext fun n ↦ ?_).symm⟩
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have hclopen : IsClopen {ω : MetricShiftSpace ι | ω n = α n} :=
    (isClopen_discrete ({α n} : Set ι)).preimage (continuous_eval (ι := ι) n)
  by_contra hne
  rcases hs {ω | ω n = α n} {ω | ω n = α n}ᶜ hclopen.isOpen hclopen.compl.isOpen
    (fun ω _ ↦ em (ω n = α n)) ⟨α, hα, rfl⟩ ⟨β, hβ, hne⟩ with ⟨_, _, h1, h2⟩
  exact h2 h1

/-- Sequential compactness of `MetricShiftSpace ι` holds if and only if the alphabet `ι` is
finite. -/
theorem seqCompactSpace_iff_finite : SeqCompactSpace (MetricShiftSpace ι) ↔ Finite ι := by
  constructor
  · intro hseq; by_contra hinf
    have : Infinite ι := not_finite_iff_infinite.mp hinf
    let e : ℕ ↪ ι := Infinite.natEmbedding ι
    rcases hseq.tendsto_subseq (fun k : ℕ ↦ const (e k)) with ⟨α, φ, hφ, htend⟩
    rcases eventually_atTop.mp (tendsto_iff_forall_eventually_eq.mp htend 0) with ⟨R, hR⟩
    have h0 := hR R le_rfl
    have h1 := hR (R + 1) (Nat.le_succ R)
    simp only [Function.comp_apply, const_apply] at h0 h1
    exact (Nat.ne_of_lt (hφ (Nat.lt_succ_self R))) (e.injective (h0.trans h1.symm))
  · intro hfin
    let _ : TopologicalSpace ι := ⊥
    have _ : DiscreteTopology ι := ⟨rfl⟩
    have _ : CompactSpace (MetricShiftSpace ι) :=
      (@homeomorphPiDiscrete ι ⊥ ⟨rfl⟩).symm.compactSpace
    exact inferInstance

/-- Compactness of `MetricShiftSpace ι` holds if and only if the alphabet `ι` is finite. -/
theorem compactSpace_iff_finite : CompactSpace (MetricShiftSpace ι) ↔ Finite ι := by
  rw [compactSpace_iff_seqCompactSpace, seqCompactSpace_iff_finite]

/-- `MetricShiftSpace ι` is compact whenever `[Finite ι]`. -/
instance instCompactSpace [Finite ι] : CompactSpace (MetricShiftSpace ι) :=
  compactSpace_iff_finite.mpr ‹Finite ι›

end ShiftMetric

end MetricShiftSpace

section MetricShiftSpaceIFS

open Set Metric
open scoped Topology

/-- The right-shift branch family `MetricShiftSpace.prepend` on `MetricShiftSpace ι` is
non-overlapping. -/
theorem isNonOverlappingIFS_prepend (ι : Type*) :
    IsNonOverlappingIFS (MetricShiftSpace.prepend (ι := ι)) := by
  rw [isNonOverlappingIFS_iff_disjoint_range]; intro i j hij; rw [Set.disjoint_left]
  rintro _ ⟨α, rfl⟩ ⟨β, hβ⟩
  exact hij (by simpa using congr_arg (fun ω : MetricShiftSpace ι ↦ ω 0) hβ.symm)

/-- The right-shift branch family `MetricShiftSpace.prepend` on `MetricShiftSpace ι` is locally
finite for any alphabet `ι` (including uncountable alphabets). -/
theorem isLocallyFiniteIFS_prepend (ι : Type*) :
    IsLocallyFiniteIFS (MetricShiftSpace.prepend (ι := ι)) := fun ω ↦
  ⟨ball ω (1 / 3), ball_mem_nhds ω (by norm_num), (finite_singleton (ω 0)).subset fun _ ⟨_, hb, _,
    rfl⟩ ↦ mem_singleton_iff.mpr (MetricShiftSpace.eq_of_dist_lt_one_div_pow_three
      (by rwa [mem_ball, show (1 / 3 : ℝ) = 1 / (3 : ℝ) ^ 1 by norm_num] at hb) Nat.zero_lt_one)⟩

private lemma intervalBranch_disjoint_lt {m k : ℕ} (hlt : m < k) (x₁ x₂ : Icc (0 : ℝ) 1) :
    ((x₂ : ℝ) + 1) / (2 : ℝ) ^ (2 * k + 2) ≠ ((x₁ : ℝ) + 1) / (2 : ℝ) ^ (2 * m + 2) := by
  have hupper : ((x₂ : ℝ) + 1) / (2 : ℝ) ^ (2 * k + 2) ≤ 2 / (2 : ℝ) ^ (2 * k + 2) :=
    div_le_div_of_nonneg_right (by linarith [x₂.2.2]) (by positivity)
  have hlower : 1 / (2 : ℝ) ^ (2 * m + 2) ≤ ((x₁ : ℝ) + 1) / (2 : ℝ) ^ (2 * m + 2) :=
    div_le_div_of_nonneg_right (by linarith [x₁.2.1]) (by positivity)
  have hstrict : 2 / (2 : ℝ) ^ (2 * k + 2) < 1 / (2 : ℝ) ^ (2 * m + 2) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow4 : (2 : ℝ) ^ (2 * m + 2) * 4 ≤ (2 : ℝ) ^ (2 * k + 2) := by
      calc (2 : ℝ) ^ (2 * m + 2) * 4 = (2 : ℝ) ^ (2 * m + 4) := by ring
        _ ≤ (2 : ℝ) ^ (2 * k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (2 * m + 2) by positivity]
  exact ne_of_lt (hupper.trans_lt (hstrict.trans_le hlower))

/-- Separation witness: on $[0, 1]$, there exists a countable non-overlapping IFS that is not
locally finite ($f_m(x) = (x + 1) / 2^{2m + 2}$ accumulating at $0$). -/
theorem exists_isNonOverlappingIFS_not_isLocallyFiniteIFS :
    ∃ f : ℕ → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      IsNonOverlappingIFS f ∧ ¬ IsLocallyFiniteIFS f := by
  let f : ℕ → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun m x ↦
    ⟨((x : ℝ) + 1) / (2 : ℝ) ^ (2 * m + 2), by
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m + 2) :=
        (by norm_num : (4 : ℝ) = 2 ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
      exact ⟨div_nonneg (by linarith [x.2.1]) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [x.2.2])⟩⟩
  refine ⟨f, isNonOverlappingIFS_iff_disjoint_range.mpr fun m k hmk ↦ Set.disjoint_left.mpr ?_, ?_⟩
  · rintro _ ⟨x₁, rfl⟩ ⟨x₂, heq⟩
    have hval := congr_arg Subtype.val heq
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · exact intervalBranch_disjoint_lt hlt x₁ x₂ hval
    · exact intervalBranch_disjoint_lt hgt x₂ x₁ hval.symm
  · intro hlf
    let z0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
    rcases hlf z0 with ⟨V, hV, hfin⟩
    rcases Metric.mem_nhds_iff.mp hV with ⟨ε, hε, hball⟩
    have htend : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (2 * m + 2))
        Filter.atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (2 * m + 2)) =
          fun m ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ m := by
        ext m; rw [pow_add, pow_mul, one_div, one_div, inv_pow]; ring
      rw [heq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (1 / 4 : ℝ)
    rcases Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp htend) ε hε) with ⟨M, hM⟩
    refine (Set.Ici_infinite M) (hfin.subset fun m hm ↦ ⟨f m z0, hball ?_, mem_range_self z0⟩)
    rw [Metric.mem_ball, Subtype.dist_eq]; simpa [f, z0] using hM m hm

/-- Separation witness: a two-branch constant IFS on $[0, 1]$ is locally finite (over `Fin 2`)
but not non-overlapping. -/
theorem exists_isLocallyFiniteIFS_not_isNonOverlappingIFS :
    ∃ g : Fin 2 → Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      IsLocallyFiniteIFS g ∧ ¬ IsNonOverlappingIFS g :=
  let z0 : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  ⟨fun _ _ ↦ z0, IsLocallyFiniteIFS.of_finite _,
    fun hno ↦ Fin.zero_ne_one (hno.eq_of_apply_eq (x₁ := z0) (x₂ := z0) rfl)⟩

end MetricShiftSpaceIFS

end Dynamics
