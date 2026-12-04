module

public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered
public import PaperLib.Topology.Hyperspace.FiniteSubset
public import PaperLib.Topology.Hyperspace.Ganea

/-!
# Open Top Stratum, Configuration Homeomorphism, and Cardinality-Stratum Boundaries

This module studies the open top cardinality stratum $\mathrm{Exp}_n^{\circ}(X)$
(`TopologicalSpace.FiniteSubsets.openStratum X n`) of $n$-element subsets inside the $n$-th
finite subset hyperspace `TopologicalSpace.FiniteSubsets X n`, its homeomorphism with the
unordered configuration space `PaperLib.Topology.UnorderedConfigurationSpace X (Fin n)` over
Hausdorff spaces, the density and topological frontier of all cardinality strata over $T_1$ and
Hausdorff spaces with no isolated points, and sharpness witnesses on $\mathbb{R}$,
$\mathrm{Unit} \oplus \mathbb{R}$, and $(\mathrm{Bool}, \top)$.

## Main declarations

- `TopologicalSpace.FiniteSubsets.openStratum`, `TopologicalSpace.FiniteSubsets.openStratum_def`,
  `TopologicalSpace.FiniteSubsets.mem_openStratum_iff`,
  `TopologicalSpace.FiniteSubsets.openStratum_zero`,
  `TopologicalSpace.FiniteSubsets.openStratum_one`,
  `TopologicalSpace.FiniteSubsets.openStratum_eq_compl_range_castLe`,
  `TopologicalSpace.FiniteSubsets.mem_openStratum_ofFn_iff`,
  `TopologicalSpace.FiniteSubsets.preimage_ofFn_openStratum`,
  `TopologicalSpace.FiniteSubsets.openStratum_eq_image_ofFn_orderedConfig`,
  `TopologicalSpace.FiniteSubsets.isOpen_openStratum`:
  the top cardinality stratum $\mathrm{Exp}_n^{\circ}(X) = \{A \in \mathrm{Exp}_n(X) \mid
  |A| = n\}$, its identification with the complement of $\mathrm{Exp}_{n-1}(X)$ and with the image
  of injective $n$-tuples under `FiniteSubsets.ofFn`, and its openness over Hausdorff spaces.
- `TopologicalSpace.FiniteSubsets.lowerStratum`,
  `TopologicalSpace.FiniteSubsets.lowerStratum_def`,
  `TopologicalSpace.FiniteSubsets.mem_lowerStratum_iff`,
  `TopologicalSpace.FiniteSubsets.lowerStratum_self`,
  `TopologicalSpace.FiniteSubsets.lowerStratum_eq_sdiff_range_castLe`,
  `TopologicalSpace.FiniteSubsets.lowerStratum_eq_image_castLe`,
  `TopologicalSpace.FiniteSubsets.preimage_castLe_lowerStratum`:
  intermediate exact-cardinality strata $\mathrm{Exp}_i^{\circ}(X) \subseteq \mathrm{Exp}_n(X)$
  and their set-theoretic filtrations and pullbacks along `FiniteSubsets.castLe`.
- `TopologicalSpace.FiniteSubsets.openStratumHomeomorphUnorderedConfig`,
  `TopologicalSpace.FiniteSubsets.openStratumHomeomorphUnorderedConfig_def`,
  `TopologicalSpace.FiniteSubsets.openStratumHomeomorphUnorderedConfig_mk`,
  `TopologicalSpace.FiniteSubsets.coe_openStratumHomeomorphUnorderedConfig_mk`,
  `TopologicalSpace.FiniteSubsets.coe_openStratumHomeomorphUnorderedConfig_apply`,
  `TopologicalSpace.FiniteSubsets.openStratumHomeomorphUnorderedConfig_symm_apply_ofFn`:
  canonical homeomorphism $C_n(X) \simeq_t \mathrm{Exp}_n^{\circ}(X)$ over Hausdorff spaces for
  $1 \le n$.
- `TopologicalSpace.FiniteSubsets.isInfinite_of_isOpen_nonempty`,
  `TopologicalSpace.FiniteSubsets.exists_fin_injective_mem_of_isOpen_nonempty`,
  `TopologicalSpace.FiniteSubsets.dense_openStratum`,
  `TopologicalSpace.FiniteSubsets.closure_openStratum`,
  `TopologicalSpace.FiniteSubsets.frontier_openStratum`,
  `TopologicalSpace.FiniteSubsets.frontier_openStratum_eq_compl`,
  `TopologicalSpace.FiniteSubsets.dense_subtype_lowerStratum`,
  `TopologicalSpace.FiniteSubsets.closure_lowerStratum`,
  `TopologicalSpace.FiniteSubsets.frontier_subtype_lowerStratum`,
  `TopologicalSpace.FiniteSubsets.interior_lowerStratum_eq_empty`,
  `TopologicalSpace.FiniteSubsets.frontier_lowerStratum_of_lt`:
  infinitude of nonempty open sets in $T_1$ spaces without isolated points, density of
  `openStratum X n`, exact frontier formula $\partial \mathrm{Exp}_n^{\circ}(X) =
  \iota_{n-1, n}(\mathrm{Exp}_{n-1}(X))$ over Hausdorff spaces without isolated points, and
  subspace density/frontier and ambient closure/frontier for intermediate strata.
- `TopologicalSpace.FiniteSubsets.not_isOpen_singleton_real`,
  `TopologicalSpace.FiniteSubsets.real_two_openStratum_witness`,
  `TopologicalSpace.FiniteSubsets.not_discreteTopology_unit_sum_real`,
  `TopologicalSpace.FiniteSubsets.singleton_inl_notMem_closure_openStratum_unit_sum_real`,
  `TopologicalSpace.FiniteSubsets.not_isOpen_openStratum_bool_top`:
  positive non-vacuity witness on $\mathbb{R}$ ($n = 2$), negative sharpness counterexample on
  $\mathrm{Unit} \oplus \mathbb{R}$ separating no-isolated-points from non-discreteness, and
  $T_2$-necessity witness on $(\mathrm{Bool}, \top)$.
-/

public section

open Set Topology PaperLib.Topology TopologicalSpace

namespace TopologicalSpace

namespace FiniteSubsets

/-! ### Part 1: Set-Theoretic Cardinality Strata `openStratum` and `lowerStratum` -/

section StrataSetTheory

variable (X : Type*) (n : ℕ)

/-- The open top cardinality stratum $\mathrm{Exp}_n^{\circ}(X)$ inside `FiniteSubsets X n`,
consisting of all finite subsets $A \subseteq X$ of exact cardinality $|A| = n$. -/
def openStratum : Set (FiniteSubsets X n) :=
  {A : FiniteSubsets X n | (A : Set X).ncard = n}

/-- Definitional unfolding of `FiniteSubsets.openStratum`. -/
lemma openStratum_def :
    openStratum X n = {A : FiniteSubsets X n | (A : Set X).ncard = n} := by
  unfold openStratum
  rfl

variable {X} {n}

/-- Membership characterization for `FiniteSubsets.openStratum`. -/
@[simp, grind =]
lemma mem_openStratum_iff {A : FiniteSubsets X n} :
    A ∈ openStratum X n ↔ (A : Set X).ncard = n := by
  unfold openStratum
  rfl

variable (X) in
/-- In degree $0$, `FiniteSubsets.openStratum X 0` is empty. -/
@[simp]
theorem openStratum_zero : openStratum X 0 = ∅ :=
  Set.eq_empty_of_isEmpty _

variable (X) in
/-- In degree $1$, `FiniteSubsets.openStratum X 1` is the whole space `FiniteSubsets X 1`. -/
@[simp]
theorem openStratum_one : openStratum X 1 = Set.univ := by
  ext A
  simp only [mem_openStratum_iff, Set.mem_univ, iff_true]
  exact le_antisymm A.ncard_le A.one_le_ncard

/-- For $1 \le n$, `openStratum X n` is the complement of the image of `castLe` from
`FiniteSubsets X (n - 1)`. -/
theorem openStratum_eq_compl_range_castLe (hn : 1 ≤ n) :
    openStratum X n = (Set.range (castLe (X := X) (Nat.sub_le n 1)))ᶜ := by
  ext A
  simp only [mem_openStratum_iff, Set.mem_compl_iff, Set.mem_range]
  constructor
  · rintro hcard ⟨B, rfl⟩
    have hle : (B : Set X).ncard ≤ n - 1 := B.ncard_le
    rw [coe_castLe] at hcard
    have hlt : n - 1 < n := Nat.sub_lt hn Nat.zero_lt_one
    omega
  · intro hnot
    by_contra hne
    have hlt : (A : Set X).ncard < n := lt_of_le_of_ne A.ncard_le hne
    have hle : (A : Set X).ncard ≤ n - 1 := Nat.le_pred_of_lt hlt
    exact hnot ⟨⟨A, A.finite, A.nonempty, hle⟩, coe_injective rfl⟩

/-- An ordered $n$-tuple maps into `openStratum X n` under `FiniteSubsets.ofFn hn` if and only
if it is injective. -/
@[grind =]
theorem mem_openStratum_ofFn_iff (hn : 1 ≤ n) {x : Fin n → X} :
    ofFn hn x ∈ openStratum X n ↔ Function.Injective x := by
  rw [mem_openStratum_iff, coe_ofFn]
  constructor
  · intro hcard
    have hnat : Nat.card (Set.range x) = Nat.card (Fin n) := by
      rw [Nat.card_coe_set_eq, hcard, Nat.card_fin]
    have hbij : Function.Bijective (Set.rangeFactorization x) :=
      Set.rangeFactorization_surjective.bijective_of_nat_card_le hnat.symm.le
    exact Subtype.val_injective.comp hbij.injective
  · intro hx
    rw [Set.ncard_range_of_injective hx, Nat.card_fin]

/-- For $1 \le n$, the preimage of `openStratum X n` under `FiniteSubsets.ofFn hn` is the set
of injective $n$-tuples `Fin n → X`. -/
@[simp]
theorem preimage_ofFn_openStratum (hn : 1 ≤ n) :
    (ofFn (X := X) hn) ⁻¹' openStratum X n = {x : Fin n → X | Function.Injective x} := by
  ext x
  exact mem_openStratum_ofFn_iff hn

/-- For $1 \le n$, `openStratum X n` is the image under `FiniteSubsets.ofFn hn` of the set of
injective $n$-tuples `Fin n → X`. -/
theorem openStratum_eq_image_ofFn_orderedConfig (hn : 1 ≤ n) :
    openStratum X n = ofFn (X := X) hn '' {x : Fin n → X | Function.Injective x} := by
  rw [← preimage_ofFn_openStratum hn, (ofFn_surjective hn).image_preimage]

variable (X) in
/-- The intermediate exact-cardinality stratum of subsets of cardinality $i$ inside
`FiniteSubsets X n`. -/
def lowerStratum (i n : ℕ) : Set (FiniteSubsets X n) :=
  {A : FiniteSubsets X n | (A : Set X).ncard = i}

variable (X) in
/-- Definitional unfolding of `FiniteSubsets.lowerStratum`. -/
lemma lowerStratum_def (i n : ℕ) :
    lowerStratum X i n = {A : FiniteSubsets X n | (A : Set X).ncard = i} := by
  unfold lowerStratum
  rfl

/-- Membership characterization for `FiniteSubsets.lowerStratum`. -/
@[simp, grind =]
lemma mem_lowerStratum_iff {i n : ℕ} {A : FiniteSubsets X n} :
    A ∈ lowerStratum X i n ↔ (A : Set X).ncard = i := by
  unfold lowerStratum
  rfl

variable (X) in
/-- When $i = n$, `FiniteSubsets.lowerStratum X n n` coincides with `openStratum X n`. -/
@[simp]
theorem lowerStratum_self (n : ℕ) : lowerStratum X n n = openStratum X n := by
  unfold lowerStratum openStratum
  rfl

/-- For $1 \le i \le n$, `lowerStratum X i n` equals the set difference of the ranges of
`castLe` at degrees $i$ and $i - 1$. -/
theorem lowerStratum_eq_sdiff_range_castLe {i n : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ n) :
    lowerStratum X i n =
      Set.range (castLe (X := X) hi) \
        Set.range (castLe (X := X) ((Nat.sub_le i 1).trans hi)) := by
  ext A
  simp only [mem_lowerStratum_iff, Set.mem_sdiff, Set.mem_range]
  constructor
  · intro hcard
    refine ⟨⟨⟨A, A.finite, A.nonempty, hcard.le.trans (le_refl i)⟩, coe_injective rfl⟩, ?_⟩
    rintro ⟨B, rfl⟩
    have hle : (B : Set X).ncard ≤ i - 1 := B.ncard_le
    rw [coe_castLe] at hcard
    have hlt : i - 1 < i := Nat.sub_lt hi1 Nat.zero_lt_one
    omega
  · rintro ⟨⟨B, rfl⟩, hnot⟩
    by_contra hne
    have hlt : (castLe hi B : Set X).ncard < i := by
      rw [coe_castLe]
      exact lt_of_le_of_ne B.ncard_le (by rwa [coe_castLe] at hne)
    have hle : (B : Set X).ncard ≤ i - 1 := by
      rw [coe_castLe] at hlt
      exact Nat.le_pred_of_lt hlt
    exact hnot ⟨⟨B, B.finite, B.nonempty, hle⟩, coe_injective rfl⟩

/-- For $i \le n$, `lowerStratum X i n` equals the image of `openStratum X i` under
`castLe hi`. -/
theorem lowerStratum_eq_image_castLe {i n : ℕ} (hi : i ≤ n) :
    lowerStratum X i n = castLe (X := X) hi '' openStratum X i := by
  ext A
  simp only [mem_lowerStratum_iff, Set.mem_image, mem_openStratum_iff]
  constructor
  · intro hcard
    exact ⟨⟨A, A.finite, A.nonempty, hcard.le⟩, hcard, coe_injective rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact hB

/-- Pulling back `lowerStratum X i n` along `castLe hi` ($i \le n$) recovers `openStratum X i`. -/
@[simp]
theorem preimage_castLe_lowerStratum {i n : ℕ} (hi : i ≤ n) :
    castLe (X := X) hi ⁻¹' lowerStratum X i n = openStratum X i := by
  ext B
  simp

/-- Over a Hausdorff space $X$, `FiniteSubsets.openStratum X n` is open in `FiniteSubsets X n`
for every $n \in \mathbb{N}$. -/
theorem isOpen_openStratum [TopologicalSpace X] [T2Space X] (n : ℕ) :
    IsOpen (openStratum X n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [openStratum_zero]
    exact isOpen_empty
  · rw [openStratum_eq_compl_range_castLe hn]
    exact (isClosedEmbedding_castLe (Nat.sub_le n 1)).isClosed_range.isOpen_compl

end StrataSetTheory

/-! ### Part 2: Homeomorphism with `UnorderedConfigurationSpace X (Fin n)` -/

section ConfigurationSetTheory

variable {X : Type*} {n : ℕ}

private def toOpenStratum (hn : 1 ≤ n) :
    UnorderedConfigurationSpace X (Fin n) → openStratum X n :=
  UnorderedConfigurationSpace.lift
    (fun p ↦ ⟨ofFn hn p, (mem_openStratum_ofFn_iff hn).mpr p.injective⟩)
    (fun σ p ↦ Subtype.ext <| coe_injective <| by
      ext x
      simp only [coe_ofFn, Set.mem_range, OrderedConfigurationSpace.perm_smul_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩)

private lemma toOpenStratum_mk (hn : 1 ≤ n) (p : OrderedConfigurationSpace X (Fin n)) :
    toOpenStratum hn (UnorderedConfigurationSpace.mk p) =
      ⟨ofFn hn p, (mem_openStratum_ofFn_iff hn).mpr p.injective⟩ := by
  unfold toOpenStratum
  exact UnorderedConfigurationSpace.lift_mk _ _ p

private lemma toOpenStratum_bijective (hn : 1 ≤ n) :
    Function.Bijective (toOpenStratum (X := X) hn) := by
  refine ⟨fun c c' h ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
  · induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
    induction c' using UnorderedConfigurationSpace.inductionOn with | h q => ?_
    rw [toOpenStratum_mk, toOpenStratum_mk, Subtype.mk.injEq, ofFn_eq_ofFn_iff] at h
    exact UnorderedConfigurationSpace.mk_eq_mk_iff_range_eq.mpr h
  · rw [openStratum_eq_image_ofFn_orderedConfig hn] at hA
    obtain ⟨f, hf, rfl⟩ := hA
    exact ⟨UnorderedConfigurationSpace.mk ⟨f, hf⟩, Subtype.ext (by rw [toOpenStratum_mk]; rfl)⟩

end ConfigurationSetTheory

section ConfigurationHomeomorphism

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

private lemma continuous_toOpenStratum (hn : 1 ≤ n) :
    Continuous (toOpenStratum (X := X) hn) := by
  rw [UnorderedConfigurationSpace.continuous_iff_comp_mk, continuous_induced_rng]
  have heq : Subtype.val ∘ toOpenStratum (X := X) hn ∘ UnorderedConfigurationSpace.mk =
      ofFn hn ∘ (fun p : OrderedConfigurationSpace X (Fin n) ↦ (p : Fin n → X)) :=
    funext fun p ↦ congrArg Subtype.val (toOpenStratum_mk hn p)
  rw [heq]
  exact (continuous_ofFn hn).comp OrderedConfigurationSpace.continuous_coe

private lemma isOpenMap_toOpenStratum [T2Space X] (hn : 1 ≤ n) :
    IsOpenMap (toOpenStratum (X := X) hn) := by
  intro W hW
  let U : Set (OrderedConfigurationSpace X (Fin n)) := UnorderedConfigurationSpace.mk ⁻¹' W
  have hU_open : IsOpen U := hW.preimage UnorderedConfigurationSpace.continuous_mk
  let V : Set (Fin n → X) := ((↑) : OrderedConfigurationSpace X (Fin n) → (Fin n → X)) '' U
  have hV_open : IsOpen V :=
    (OrderedConfigurationSpace.isOpenEmbedding_coe (X := X) (I := Fin n)).isOpenMap U hU_open
  have hV_sat : CoordSetQuotient.mk ⁻¹' (CoordSetQuotient.mk '' V) = V := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro y ⟨x, ⟨p, hpU, rfl⟩, hyx⟩
    rw [CoordSetQuotient.mk_eq_mk_iff] at hyx
    have hy_inj : Function.Injective y := by
      rw [← mem_openStratum_ofFn_iff hn, mem_openStratum_iff, coe_ofFn, ← hyx,
        Set.ncard_range_of_injective p.injective, Nat.card_fin]
    let q : OrderedConfigurationSpace X (Fin n) := ⟨y, hy_inj⟩
    have hmq : UnorderedConfigurationSpace.mk q = UnorderedConfigurationSpace.mk p :=
      UnorderedConfigurationSpace.mk_eq_mk_iff_range_eq.mpr hyx.symm
    exact ⟨q, show q ∈ U from by change UnorderedConfigurationSpace.mk q ∈ W; rw [hmq]; exact hpU,
      rfl⟩
  have hQ_open : IsOpen (CoordSetQuotient.mk '' V) := by
    rw [← CoordSetQuotient.isQuotientMap_mk.isCoinducing.isOpen_preimage, hV_sat]
    exact hV_open
  have hF_open : IsOpen (ofFn hn '' V) := by
    have heq : ofFn (X := X) hn '' V =
        CoordSetQuotient.ganeaHomeomorph hn '' (CoordSetQuotient.mk '' V) := by
      ext B
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hxV, rfl⟩
        exact ⟨CoordSetQuotient.mk x, ⟨x, hxV, rfl⟩, CoordSetQuotient.ganeaHomeomorph_mk hn x⟩
      · rintro ⟨q, ⟨x, hxV, rfl⟩, hqB⟩
        exact ⟨x, hxV, by rw [← hqB, CoordSetQuotient.ganeaHomeomorph_mk]⟩
    rw [heq]
    exact (CoordSetQuotient.ganeaHomeomorph hn).isOpenMap _ hQ_open
  have hpre_eq : Subtype.val ⁻¹' (ofFn (X := X) hn '' V) = toOpenStratum hn '' W := by
    ext ⟨A, hA⟩
    simp only [Set.mem_preimage, Set.mem_image, V, U]
    constructor
    · rintro ⟨x, ⟨p, hpW, rfl⟩, hxA⟩
      refine ⟨UnorderedConfigurationSpace.mk p, hpW, Subtype.ext ?_⟩
      rw [toOpenStratum_mk]
      exact hxA
    · rintro ⟨c, hcW, hcA⟩
      induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
      rw [toOpenStratum_mk] at hcA
      exact ⟨(p : Fin n → X), ⟨p, hcW, rfl⟩, congrArg Subtype.val hcA⟩
  rw [← hpre_eq]
  exact hF_open.preimage continuous_subtype_val

/-- Over a Hausdorff space $X$ and for $1 \le n$, the canonical map sending an unordered
configuration `UnorderedConfigurationSpace.mk p` to its underlying finite set `ofFn hn p` is a
homeomorphism `UnorderedConfigurationSpace X (Fin n) ≃ₜ openStratum X n`. -/
noncomputable def openStratumHomeomorphUnorderedConfig [T2Space X] (hn : 1 ≤ n) :
    UnorderedConfigurationSpace X (Fin n) ≃ₜ openStratum X n :=
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective (toOpenStratum hn) (toOpenStratum_bijective hn))
    (continuous_toOpenStratum hn)
    (isOpenMap_toOpenStratum hn)

/-- Definitional unfolding of the forward map of
`FiniteSubsets.openStratumHomeomorphUnorderedConfig`. -/
lemma openStratumHomeomorphUnorderedConfig_def [T2Space X] (hn : 1 ≤ n) :
    (openStratumHomeomorphUnorderedConfig (X := X) hn :
        UnorderedConfigurationSpace X (Fin n) → openStratum X n) =
      UnorderedConfigurationSpace.lift
        (fun p ↦ ⟨ofFn hn p, (mem_openStratum_ofFn_iff hn).mpr p.injective⟩)
        (fun σ p ↦ Subtype.ext <| coe_injective <| by
          ext x
          simp only [coe_ofFn, Set.mem_range, OrderedConfigurationSpace.perm_smul_apply]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ⁻¹ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa using hi⟩⟩) := by
  unfold openStratumHomeomorphUnorderedConfig toOpenStratum
  rfl

/-- Evaluating `openStratumHomeomorphUnorderedConfig hn` on `UnorderedConfigurationSpace.mk p`
yields `⟨ofFn hn p, ...⟩`. -/
@[simp, grind =]
theorem openStratumHomeomorphUnorderedConfig_mk [T2Space X] (hn : 1 ≤ n)
    (p : OrderedConfigurationSpace X (Fin n)) :
    openStratumHomeomorphUnorderedConfig hn (UnorderedConfigurationSpace.mk p) =
      ⟨ofFn hn p, (mem_openStratum_ofFn_iff hn).mpr p.injective⟩ := by
  unfold openStratumHomeomorphUnorderedConfig
  exact toOpenStratum_mk hn p

/-- Coercing `openStratumHomeomorphUnorderedConfig hn (UnorderedConfigurationSpace.mk p)` to
`FiniteSubsets X n` yields `ofFn hn p`. -/
@[grind =]
theorem coe_openStratumHomeomorphUnorderedConfig_mk [T2Space X] (hn : 1 ≤ n)
    (p : OrderedConfigurationSpace X (Fin n)) :
    ((openStratumHomeomorphUnorderedConfig hn (UnorderedConfigurationSpace.mk p) :
        openStratum X n) : FiniteSubsets X n) = ofFn hn p :=
  congrArg Subtype.val (openStratumHomeomorphUnorderedConfig_mk hn p)

/-- Coercing `openStratumHomeomorphUnorderedConfig hn c` to `Set X` yields `c.support`. -/
@[simp, grind =]
theorem coe_openStratumHomeomorphUnorderedConfig_apply [T2Space X] (hn : 1 ≤ n)
    (c : UnorderedConfigurationSpace X (Fin n)) :
    (((openStratumHomeomorphUnorderedConfig hn c : openStratum X n) : FiniteSubsets X n) :
        Set X) = c.support := by
  induction c using UnorderedConfigurationSpace.inductionOn with | h p => ?_
  rw [coe_openStratumHomeomorphUnorderedConfig_mk, coe_ofFn, UnorderedConfigurationSpace.support_mk]

/-- The inverse of `openStratumHomeomorphUnorderedConfig hn` sends an injective `ofFn hn x` back
to `UnorderedConfigurationSpace.mk ⟨x, hx⟩`. -/
@[simp, grind =]
theorem openStratumHomeomorphUnorderedConfig_symm_apply_ofFn [T2Space X] (hn : 1 ≤ n)
    {x : Fin n → X} (hx : Function.Injective x) :
    (openStratumHomeomorphUnorderedConfig hn).symm
        ⟨ofFn hn x, (mem_openStratum_ofFn_iff hn).mpr hx⟩ =
      UnorderedConfigurationSpace.mk ⟨x, hx⟩ :=
  (openStratumHomeomorphUnorderedConfig hn).injective <| by
    simp only [Homeomorph.apply_symm_apply, openStratumHomeomorphUnorderedConfig_mk]
    exact Subtype.ext (congrArg (ofFn hn) (funext fun i ↦
      (OrderedConfigurationSpace.mk_apply x hx i).symm))

end ConfigurationHomeomorphism

/-! ### Part 3: Density and Topological Frontier of Cardinality Strata -/

section DensityAndFrontier

variable {X : Type*} [TopologicalSpace X]

/-- In a $T_1$ topological space with no isolated points, every nonempty open subset is
infinite. -/
theorem isInfinite_of_isOpen_nonempty [T1Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : U.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := hne
  exact hno x (isOpen_singleton_of_finite_mem_nhds x (hU.mem_nhds hx) hfin)

/-- In a $T_1$ topological space with no isolated points, every nonempty open subset contains
$n$ pairwise distinct points for every $n \in \mathbb{N}$. -/
theorem exists_fin_injective_mem_of_isOpen_nonempty [T1Space X]
    (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (n : ℕ) : ∃ x : Fin n → X, Function.Injective x ∧ ∀ i, x i ∈ U := by
  have hinf : U.Infinite := isInfinite_of_isOpen_nonempty hno hU hne
  let e : ℕ ↪ U := hinf.natEmbedding
  refine ⟨fun i ↦ (e i.1 : X), fun i j hij ↦ Fin.ext (e.injective (Subtype.ext hij)),
    fun i ↦ (e i.1).2⟩

/-- Over a $T_1$ space $X$ with no isolated points, `FiniteSubsets.openStratum X n` is dense
in `FiniteSubsets X n` for every $n \in \mathbb{N}$. -/
theorem dense_openStratum [T1Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) (n : ℕ) :
    Dense (openStratum X n) := by
  rw [dense_iff_inter_open]
  intro W hW ⟨A, hAW⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isEmptyElim A
  · obtain ⟨B, hB_mem, hAB, hBW⟩ :=
      (isTopologicalBasis_vietorisBasis (X := X) hn).isOpen_iff.mp hW A hAW
    rcases hB_mem with ⟨k, hk1, -, U, hU_open, rfl⟩
    rw [mem_vietorisBasic_iff] at hAB
    let i₀ : Fin k := ⟨0, hk1⟩
    let U₀ : Set X := U i₀ \ (A : Set X)
    have hU₀_open : IsOpen U₀ := (hU_open i₀).sdiff A.finite.isClosed
    have hU₀_ne : U₀.Nonempty := by
      have hU_inf : (U i₀).Infinite :=
        isInfinite_of_isOpen_nonempty hno (hU_open i₀)
          (Set.Nonempty.mono Set.inter_subset_right (hAB.2 i₀))
      exact (hU_inf.sdiff A.finite).nonempty
    let m : ℕ := n - (A : Set X).ncard
    obtain ⟨y, hy_inj, hy_mem⟩ :=
      exists_fin_injective_mem_of_isOpen_nonempty hno hU₀_open hU₀_ne m
    let C_set : Set X := (A : Set X) ∪ Set.range y
    have hdisj : Disjoint (A : Set X) (Set.range y) := by
      rw [Set.disjoint_left]
      rintro z hzA ⟨i, rfl⟩
      exact (hy_mem i).2 hzA
    have hC_fin : C_set.Finite := A.finite.union (Set.finite_range y)
    have hC_ne : C_set.Nonempty := A.nonempty.mono Set.subset_union_left
    have hC_card : C_set.ncard = n := by
      rw [Set.ncard_union_eq hdisj A.finite (Set.finite_range y),
        Set.ncard_range_of_injective hy_inj, Nat.card_fin]
      have hle := A.ncard_le
      omega
    let C : FiniteSubsets X n := ⟨C_set, hC_fin, hC_ne, hC_card.le⟩
    refine ⟨C, hBW ?_, hC_card⟩
    rw [mem_vietorisBasic_iff]
    refine ⟨?_, fun j ↦ (hAB.2 j).mono (Set.inter_subset_inter_left _ Set.subset_union_left)⟩
    rintro z (hzA | ⟨i, rfl⟩)
    · exact hAB.1 hzA
    · exact Set.mem_iUnion.mpr ⟨i₀, (hy_mem i).1⟩

/-- Over a $T_1$ space $X$ with no isolated points, the closure of `FiniteSubsets.openStratum X n`
is `Set.univ`. -/
@[simp]
theorem closure_openStratum [T1Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X)) (n : ℕ) :
    closure (openStratum X n) = Set.univ :=
  (dense_openStratum hno n).closure_eq

/-- Over a Hausdorff space $X$ with no isolated points, for every $1 \le n$, the topological
frontier of `openStratum X n` equals the range of `FiniteSubsets.castLe` from degree $n - 1$. -/
theorem frontier_openStratum [T2Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {n : ℕ} (hn : 1 ≤ n) :
    frontier (openStratum X n) = Set.range (castLe (X := X) (Nat.sub_le n 1)) := by
  rw [(isOpen_openStratum n).frontier_eq, closure_openStratum hno n,
    ← Set.compl_eq_univ_sdiff, openStratum_eq_compl_range_castLe hn, compl_compl]

/-- Over a Hausdorff space $X$ with no isolated points, for every $n \in \mathbb{N}$, the
topological frontier of `openStratum X n` equals `(openStratum X n)ᶜ`. -/
theorem frontier_openStratum_eq_compl [T2Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    (n : ℕ) :
    frontier (openStratum X n) = (openStratum X n)ᶜ := by
  rw [(isOpen_openStratum n).frontier_eq, closure_openStratum hno n, ← Set.compl_eq_univ_sdiff]

private lemma image_toHomeomorph_castLe_openStratum {i n : ℕ} (hi : i ≤ n) :
    ((isEmbedding_castLe (X := X) hi).toHomeomorph '' openStratum X i :
        Set (Set.range (castLe (X := X) hi))) =
      ((↑) : ↥(Set.range (castLe (X := X) hi)) → FiniteSubsets X n) ⁻¹'
        lowerStratum X i n := by
  let e : FiniteSubsets X i ≃ₜ ↥(Set.range (castLe (X := X) hi)) :=
    (isEmbedding_castLe (X := X) hi).toHomeomorph
  ext ⟨A, B, rfl⟩
  simp only [Set.mem_image, mem_openStratum_iff, Set.mem_preimage, mem_lowerStratum_iff,
    coe_castLe]
  constructor
  · rintro ⟨C, hC, hCE⟩
    have hval : (e C : FiniteSubsets X n) = castLe hi B := congrArg Subtype.val hCE
    have hcoe : (e C : FiniteSubsets X n) = castLe hi C := rfl
    rw [hcoe] at hval
    have hBC : B = C := castLe_injective hi hval.symm
    rw [hBC]
    exact hC
  · intro hcard
    exact ⟨B, hcard, Subtype.ext rfl⟩

/-- Over a $T_1$ space $X$ with no isolated points, for $i \le n$, `lowerStratum X i n` is dense
inside the subspace `Set.range (castLe (X := X) hi)`. -/
theorem dense_subtype_lowerStratum [T1Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {i n : ℕ} (hi : i ≤ n) :
    Dense (((↑) : ↥(Set.range (castLe (X := X) hi)) → FiniteSubsets X n) ⁻¹'
      lowerStratum X i n) := by
  let e : FiniteSubsets X i ≃ₜ ↥(Set.range (castLe (X := X) hi)) :=
    (isEmbedding_castLe (X := X) hi).toHomeomorph
  rw [← image_toHomeomorph_castLe_openStratum hi]
  exact e.surjective.denseRange.dense_image e.continuous (dense_openStratum hno i)

/-- Over a Hausdorff space $X$ with no isolated points, for $i \le n$, the ambient closure of
`lowerStratum X i n` in `FiniteSubsets X n` equals `Set.range (castLe hi)`. -/
theorem closure_lowerStratum [T2Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {i n : ℕ} (hi : i ≤ n) :
    closure (lowerStratum X i n) = Set.range (castLe (X := X) hi) := by
  have hce := isClosedEmbedding_castLe (X := X) hi
  rw [lowerStratum_eq_image_castLe hi, hce.closure_image_eq, closure_openStratum hno i,
    Set.image_univ]

/-- Over a Hausdorff space $X$ with no isolated points, for $1 \le i \le n$, the topological
frontier of `lowerStratum X i n` inside the subspace `Set.range (castLe hi)` equals the
preimage of `Set.range (castLe ((Nat.sub_le i 1).trans hi))`. -/
theorem frontier_subtype_lowerStratum [T2Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {i n : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ n) :
    frontier (((↑) : ↥(Set.range (castLe (X := X) hi)) → FiniteSubsets X n) ⁻¹'
        lowerStratum X i n) =
      ((↑) : ↥(Set.range (castLe (X := X) hi)) → FiniteSubsets X n) ⁻¹'
        Set.range (castLe (X := X) ((Nat.sub_le i 1).trans hi)) := by
  let e : FiniteSubsets X i ≃ₜ ↥(Set.range (castLe (X := X) hi)) :=
    (isEmbedding_castLe (X := X) hi).toHomeomorph
  have hpre2 : e '' Set.range (castLe (X := X) (Nat.sub_le i 1)) =
      ((↑) : ↥(Set.range (castLe (X := X) hi)) → FiniteSubsets X n) ⁻¹'
        Set.range (castLe (X := X) ((Nat.sub_le i 1).trans hi)) := by
    ext ⟨A, B, rfl⟩
    simp only [Set.mem_image, Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨C, ⟨D, rfl⟩, hCE⟩
      have hval : (e (castLe (Nat.sub_le i 1) D) : FiniteSubsets X n) = castLe hi B :=
        congrArg Subtype.val hCE
      have hcoe : (e (castLe (Nat.sub_le i 1) D) : FiniteSubsets X n) =
          castLe hi (castLe (Nat.sub_le i 1) D) := rfl
      rw [hcoe, castLe_trans] at hval
      exact ⟨D, hval⟩
    · rintro ⟨D, hD⟩
      refine ⟨castLe (Nat.sub_le i 1) D, ⟨D, rfl⟩, Subtype.ext ?_⟩
      change castLe hi (castLe (Nat.sub_le i 1) D) = castLe hi B
      rw [castLe_trans, hD]
  rw [← image_toHomeomorph_castLe_openStratum hi, ← e.image_frontier,
    frontier_openStratum hno hi1, hpre2]

/-- Over a $T_1$ space $X$ with no isolated points, for $i < n$, `lowerStratum X i n` has empty
interior in `FiniteSubsets X n`. -/
theorem interior_lowerStratum_eq_empty [T1Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {i n : ℕ} (hin : i < n) :
    interior (lowerStratum X i n) = ∅ := by
  have hsub : lowerStratum X i n ⊆ (openStratum X n)ᶜ := by
    intro A hA hmem
    rw [mem_lowerStratum_iff] at hA
    rw [mem_openStratum_iff] at hmem
    omega
  have hint_compl : interior (openStratum X n)ᶜ = (∅ : Set (FiniteSubsets X n)) := by
    rw [interior_compl, closure_openStratum hno n, compl_univ]
  exact Set.subset_empty_iff.mp ((interior_mono hsub).trans_eq hint_compl)

/-- Over a Hausdorff space $X$ with no isolated points, for $i < n$, the ambient frontier of
`lowerStratum X i n` in `FiniteSubsets X n` equals `Set.range (castLe hin.le)`. -/
theorem frontier_lowerStratum_of_lt [T2Space X] (hno : ∀ x : X, ¬ IsOpen ({x} : Set X))
    {i n : ℕ} (hin : i < n) :
    frontier (lowerStratum X i n) = Set.range (castLe (X := X) hin.le) := by
  rw [frontier, closure_lowerStratum hno hin.le, interior_lowerStratum_eq_empty hno hin,
    Set.sdiff_empty]

end DensityAndFrontier

/-! ### Part 4: Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Every singleton in $\mathbb{R}$ is non-open. -/
theorem not_isOpen_singleton_real (x : ℝ) : ¬ IsOpen ({x} : Set ℝ) := by
  intro hx
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hx.mem_nhds rfl)
  have hmid : (x + b) / 2 ∈ ({x} : Set ℝ) :=
    hsub ⟨by linarith [hab.1, hab.2], by linarith [hab.2]⟩
  simp only [Set.mem_singleton_iff] at hmid
  linarith [hab.2]

/-- Positive non-vacuity witness on $\mathbb{R}$ ($n = 2$): `frontier (openStratum ℝ 2)` equals
`Set.range (castLe (by decide : 1 ≤ 2))`, `UnorderedConfigurationSpace ℝ (Fin 2)` is
homeomorphic to `openStratum ℝ 2`, `{0, 1} ∈ openStratum ℝ 2`, and
`{0} ∈ frontier (openStratum ℝ 2)`. -/
theorem real_two_openStratum_witness :
    frontier (openStratum ℝ 2) = Set.range (castLe (X := ℝ) (by decide : 1 ≤ 2)) ∧
      Nonempty (UnorderedConfigurationSpace ℝ (Fin 2) ≃ₜ openStratum ℝ 2) ∧
      (⟨{0, 1}, (Set.finite_singleton 1).insert 0, ⟨0, Or.inl rfl⟩,
        (Set.ncard_pair zero_ne_one).le⟩ : FiniteSubsets ℝ 2) ∈ openStratum ℝ 2 ∧
      singleton (by decide : 1 ≤ 2) (0 : ℝ) ∈ frontier (openStratum ℝ 2) := by
  have hfront :
      frontier (openStratum ℝ 2) = Set.range (castLe (X := ℝ) (by decide : 1 ≤ 2)) :=
    frontier_openStratum not_isOpen_singleton_real (by decide : 1 ≤ 2)
  refine ⟨hfront, ⟨openStratumHomeomorphUnorderedConfig (X := ℝ) (by decide : 1 ≤ 2)⟩,
    ?_, ?_⟩
  · rw [mem_openStratum_iff]
    change ({(0 : ℝ), 1} : Set ℝ).ncard = 2
    exact Set.ncard_pair zero_ne_one
  · rw [hfront]
    exact ⟨singleton le_rfl (0 : ℝ), rfl⟩

/-- Negative sharpness witness: `Unit ⊕ ℝ` is not discrete. -/
theorem not_discreteTopology_unit_sum_real : ¬ DiscreteTopology (Unit ⊕ ℝ) := by
  intro hdisc
  have hopen : IsOpen ({(Sum.inr (0 : ℝ) : Unit ⊕ ℝ)}) := isOpen_discrete _
  have hpre : (Sum.inr : ℝ → Unit ⊕ ℝ) ⁻¹' {Sum.inr (0 : ℝ)} = {(0 : ℝ)} := by
    ext x
    simp
  have hzero : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    rw [← hpre]
    exact hopen.preimage continuous_inr
  exact not_isOpen_singleton_real 0 hzero

/-- Negative sharpness witness on `Unit ⊕ ℝ`: the singleton `{Sum.inl ()}` does not belong to
`closure (openStratum (Unit ⊕ ℝ) 2)`, showing that mere non-discreteness is strictly
insufficient for density or the frontier identity without the no-isolated-points hypothesis. -/
theorem singleton_inl_notMem_closure_openStratum_unit_sum_real :
    singleton (by decide : 1 ≤ 2) (Sum.inl () : Unit ⊕ ℝ) ∉
      closure (openStratum (Unit ⊕ ℝ) 2) := by
  let x₀ : Unit ⊕ ℝ := Sum.inl ()
  have hx₀_open : IsOpen ({x₀} : Set (Unit ⊕ ℝ)) := by
    rw [isOpen_sum_iff]
    have hinl : (Sum.inl : Unit → Unit ⊕ ℝ) ⁻¹' {x₀} = Set.univ := by
      ext u
      simp [x₀]
    have hinr : (Sum.inr : ℝ → Unit ⊕ ℝ) ⁻¹' {x₀} = ∅ := by
      ext r
      simp [x₀]
    rw [hinl, hinr]
    exact ⟨isOpen_univ, isOpen_empty⟩
  let V : Set (FiniteSubsets (Unit ⊕ ℝ) 2) := vietorisBasic (n := 2) ![{x₀}]
  have hV_open : IsOpen V := isOpen_vietorisBasic (Fin.forall_fin_one.mpr hx₀_open)
  have hx₀_mem : singleton (by decide : 1 ≤ 2) x₀ ∈ V := by
    rw [mem_vietorisBasic_iff]
    refine ⟨?_, Fin.forall_fin_one.mpr ⟨x₀, rfl, rfl⟩⟩
    intro z hz
    rw [coe_singleton, Set.mem_singleton_iff] at hz
    subst hz
    exact Set.mem_iUnion.mpr ⟨0, rfl⟩
  intro hcl
  obtain ⟨B, hBV, hB_open⟩ := mem_closure_iff.mp hcl V hV_open hx₀_mem
  rw [mem_vietorisBasic_iff] at hBV
  have hB_sub : (B : Set (Unit ⊕ ℝ)) ⊆ {x₀} := fun z hz ↦ by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hBV.1 hz)
    rcases Fin.eq_zero j with rfl
    exact hj
  have hB_le : (B : Set (Unit ⊕ ℝ)).ncard ≤ 1 :=
    (Set.ncard_le_ncard hB_sub (Set.finite_singleton x₀)).trans (Set.ncard_singleton x₀).le
  rw [mem_openStratum_iff] at hB_open
  omega

/-- Negative $T_2$-necessity witness on the nontrivial indiscrete space `(Bool, ⊤)`:
`openStratum Bool 2` is not open in `FiniteSubsets Bool 2`. -/
theorem not_isOpen_openStratum_bool_top :
    ¬ @IsOpen (@FiniteSubsets Bool 2) (@FiniteSubsets.instTopologicalSpace Bool ⊤ 2)
      (openStratum Bool 2) := by
  let _ : TopologicalSpace Bool := ⊤
  change ¬ IsOpen (openStratum Bool 2)
  intro hopen
  let A : FiniteSubsets Bool 2 :=
    ⟨Set.univ, Set.finite_univ, ⟨true, trivial⟩, by simp⟩
  have hA_mem : A ∈ openStratum Bool 2 := by
    rw [mem_openStratum_iff]
    change (Set.univ : Set Bool).ncard = 2
    simp
  obtain ⟨B, hB_mem, hAB, hB_sub⟩ :=
    (isTopologicalBasis_vietorisBasis (X := Bool) (by decide : 1 ≤ 2)).isOpen_iff.mp hopen A hA_mem
  rcases hB_mem with ⟨k, hk1, -, U, hU_open, rfl⟩
  rw [mem_vietorisBasic_iff] at hAB
  have hU_univ : ∀ j, U j = Set.univ := fun j ↦ by
    have htop : IsOpen[⊤] (U j) := hU_open j
    rw [TopologicalSpace.isOpen_top_iff] at htop
    rcases htop with h_empty | h_univ
    · exfalso
      have hne := hAB.2 j
      rw [h_empty, Set.inter_empty] at hne
      exact hne.ne_empty rfl
    · exact h_univ
  have hsing_mem : singleton (by decide : 1 ≤ 2) true ∈ vietorisBasic (n := 2) U := by
    rw [mem_vietorisBasic_iff]
    refine ⟨fun z _ ↦ Set.mem_iUnion.mpr ⟨⟨0, hk1⟩, by rw [hU_univ]; trivial⟩,
      fun j ↦ ⟨true, rfl, by rw [hU_univ]; trivial⟩⟩
  have hsing_open : singleton (by decide : 1 ≤ 2) true ∈ openStratum Bool 2 := hB_sub hsing_mem
  rw [mem_openStratum_iff, coe_singleton, Set.ncard_singleton] at hsing_open
  omega

end Witnesses

end FiniteSubsets

end TopologicalSpace
