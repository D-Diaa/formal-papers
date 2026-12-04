module

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Optimization.Combinatorial.Submodular
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith

/-!
# Multimatroids, Colored Sets, and Real Multimatroids

This module develops foundational combinatorics for Bouchet's multimatroids and real-valued
$\mathbb{R}$-multimatroids on a ground type `E` partitioned by a color map `π : E → ι`:

* **Colored and maximally colored subsets (`IsColored`, `IsMaxColored`, `ColoredFinset`)**:
  finite subsets `S : Finset E` on which `π` is injective (`Set.InjOn π (S : Set E)`),
  maximally colored subsets (`Set.BijOn π (T : Set E) Set.univ`), extension of any colored subset
  to a maximal colored subset when `π` is surjective on `[Finite E]`, and the poset structure
  `ColoredFinset π` equipped with `PartialOrder`, `OrderBot`, `SemilatticeInf`, `DecidableEq`,
  `Fintype`, and subtype restriction `ColoredFinset.ofSubtype`.
* **Real and integral multimatroids (`IsRealMultimatroid`, `IsMultimatroid`)**:
  normalized monotone submodular rank functions on `ColoredFinset π` (`R1`–`R3`), Bouchet's
  integral multimatroids (`BR1`–`BR4`), real-casting `IsMultimatroid.isRealMultimatroid`,
  restriction to `IsPolymatroidFn` on subsets of any colored set
  (`IsRealMultimatroid.isPolymatroidFn_restrict`), and restriction to a Mathlib `Matroid`
  (`IsMultimatroid.matroidOn`).
* **Local-to-global submodularity and concave-cardinality constructors**:
  `isRealMultimatroid_of_local_submodular` via Schrijver's grid telescoping argument,
  `isRealMultimatroid_of_concave_card` (and bounded-cardinality variant
  `isRealMultimatroid_of_concave_card_of_card_le`), and the cubical cardinality example
  `cubicalCardRank`.
* **Nontrivial witnesses on `Bool × Fin 2 → Fin 2`**:
  Boolean multimatroids (`booleanRank`), the crossing rank-2 multimatroid (`crossingRank`), the
  `(5, 4, 6)` cubical `ℝ`-multimatroid (`cubicalFiveFourSix`) that is not a Bouchet
  multimatroid, and non-monotone / non-submodular counterexamples.

## Main definitions

* `PaperLib.Multimatroid.IsColored`, `PaperLib.Multimatroid.IsMaxColored`,
  `PaperLib.Multimatroid.ColoredFinset`, `PaperLib.Multimatroid.ColoredFinset.singleton`,
  `PaperLib.Multimatroid.ColoredFinset.ofSubtype`: colored and maximally colored finite subsets
  and their poset.
* `PaperLib.Multimatroid.restrictRank`, `PaperLib.Multimatroid.IsRealMultimatroid`,
  `PaperLib.Multimatroid.IsMultimatroid`, `PaperLib.Multimatroid.IsMultimatroid.matroidOn`:
  Bouchet multimatroids, `ℝ`-multimatroids, and restricted matroids.
* `PaperLib.Multimatroid.cubicalCardRank`, `PaperLib.Multimatroid.booleanRank`,
  `PaperLib.Multimatroid.crossingRank`, `PaperLib.Multimatroid.cubicalFiveFourSix`,
  `PaperLib.Multimatroid.nonMonoRank`, `PaperLib.Multimatroid.cardSqRank`: concrete multimatroid
  and counterexample rank functions.

## Main results

* `PaperLib.Multimatroid.isColored_iff_card_filter_le_one`,
  `PaperLib.Multimatroid.IsColored.card_le`,
  `PaperLib.Multimatroid.isMaxColored_iff_isColored_and_card_eq`,
  `PaperLib.Multimatroid.isMaxColored_iff_maximal`,
  `PaperLib.Multimatroid.IsColored.exists_isMaxColored`,
  `PaperLib.Multimatroid.ColoredFinset.exists_le_isMaxColored`: characterizations and maximal
  extensions of colored subsets.
* `PaperLib.Multimatroid.IsMultimatroid.isRealMultimatroid`,
  `PaperLib.Multimatroid.IsRealMultimatroid.isPolymatroidFn_restrict`,
  `PaperLib.Multimatroid.IsMultimatroid.matroidOn_rk`,
  `PaperLib.Multimatroid.IsMultimatroid.matroidOn_indep_iff`: restrictions to polymatroids and
  matroids.
* `PaperLib.Multimatroid.isRealMultimatroid_of_local_submodular`,
  `PaperLib.Multimatroid.isRealMultimatroid_of_concave_card`,
  `PaperLib.Multimatroid.isRealMultimatroid_cubicalCardRank`: local-to-global submodularity and
  concave-cardinality constructors.

## References

* A. Bouchet, *Multimatroids I. Coverings by Independent Sets*, SIAM J. Discrete Math. **10**
  (1997), no. 4, 626–646, doi:10.1137/s0895480193242591.
* A. Bouchet, *Multimatroids II. Orthogonality, minors and connectivity*, Electron. J. Combin.
  **5** (1998), no. 1, doi:10.37236/1346.
* A. Bouchet, *Multimatroids III. Tightness and Fundamental Graphs*, European J. Combin. **22**
  (2001), 657–677, doi:10.1006/eujc.2000.0486.
* A. Bouchet and W. H. Cunningham, *Delta-Matroids, Jump Systems, and Bisubmodular Polyhedra*,
  SIAM J. Discrete Math. **8** (1995), no. 1, 17–32, doi:10.1137/s0895480191222926.
* J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
* S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Elsevier, 2005,
  doi:10.1016/s0167-5060(05)x8001-3.
-/

public section

namespace PaperLib.Multimatroid

/-! ### Colored and maximally colored finite subsets -/

section Colored

variable {E ι : Type*}

/-- A finite subset `S : Finset E` is *`π`-colored* (a partial transversal of the fibers of
`π : E → ι`) if `π` is injective on `S`. -/
@[expose]
def IsColored (π : E → ι) (S : Finset E) : Prop := Set.InjOn π (S : Set E)

/-- Definitional equality for `IsColored`. -/
theorem isColored_def (π : E → ι) (S : Finset E) : IsColored π S = Set.InjOn π (S : Set E) := rfl

/-- Characterization of `IsColored` via `Set.InjOn`. -/
theorem isColored_iff {π : E → ι} {S : Finset E} : IsColored π S ↔ Set.InjOn π (S : Set E) :=
  Iff.rfl

/-- Elementwise characterization of `IsColored`. -/
theorem isColored_iff_forall {π : E → ι} {S : Finset E} :
    IsColored π S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → π x = π y → x = y := Iff.rfl

/-- The empty set is colored for any map `π`. -/
@[simp] theorem isColored_empty (π : E → ι) : IsColored π ∅ := by
  simp [isColored_def]

/-- Every singleton `{e}` is colored for any map `π`. -/
@[simp] theorem isColored_singleton (π : E → ι) (e : E) : IsColored π {e} := by
  simp [isColored_def]

/-- Coloredness is downward closed under subset inclusion. -/
theorem IsColored.subset {π : E → ι} {S T : Finset E} (hT : IsColored π T) (hST : S ⊆ T) :
    IsColored π S :=
  hT.mono (Finset.coe_subset.mpr hST)

/-- Every finite subset is colored when `π` is injective. -/
theorem isColored_of_injective {π : E → ι} (hπ : Function.Injective π) (S : Finset E) :
    IsColored π S :=
  hπ.injOn

/-- Insertion preserves coloredness iff `S` is colored and no element of `S` shares a color with `e`
unless it equals `e`. -/
theorem isColored_insert_iff [DecidableEq E] {π : E → ι} {S : Finset E} {e : E} :
    IsColored π (insert e S) ↔ IsColored π S ∧ ∀ x ∈ S, π x = π e → x = e := by
  refine ⟨fun h ↦ ⟨h.subset (Finset.subset_insert e S), fun x hx hpx ↦
    h (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self e S) hpx⟩, fun ⟨hS, hx⟩ ↦ ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | haS <;>
    rcases Finset.mem_insert.mp hb with rfl | hbS
  · rfl
  · exact (hx b hbS hab.symm).symm
  · exact hx a haS hab
  · exact hS haS hbS hab

/-- Given `hS : IsColored π S`, inserting `e` stays colored iff any `x ∈ S` with `π x = π e`
equals `e`. -/
theorem IsColored.insert_iff [DecidableEq E] {π : E → ι} {S : Finset E} (hS : IsColored π S)
    {e : E} : IsColored π (insert e S) ↔ ∀ x ∈ S, π x = π e → x = e := by
  rw [isColored_insert_iff, and_iff_right hS]

/-- Given `hS : IsColored π S` and `e ∉ S`, inserting `e` stays colored iff `e` has a color
distinct from every element of `S`. -/
theorem IsColored.insert_iff_of_notMem [DecidableEq E] {π : E → ι} {S : Finset E}
    (hS : IsColored π S) {e : E} (he : e ∉ S) :
    IsColored π (insert e S) ↔ ∀ x ∈ S, π x ≠ π e := by
  rw [hS.insert_iff]
  exact ⟨fun h x hx hpx ↦ he (h x hx hpx ▸ hx), fun h x hx hpx ↦ absurd hpx (h x hx)⟩

/-- A finite subset `S` is colored iff each fiber `S ∩ π⁻¹({i})` contains at most one element. -/
theorem isColored_iff_card_filter_le_one [DecidableEq ι] (π : E → ι) (S : Finset E) :
    IsColored π S ↔ ∀ i : ι, (S.filter (fun e ↦ π e = i)).card ≤ 1 := by
  refine ⟨fun hS i ↦ Finset.card_le_one.mpr fun x hx y hy ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
  · obtain ⟨hxS, hxπ⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hyπ⟩ := Finset.mem_filter.mp hy
    exact hS hxS hyS (hxπ.trans hyπ.symm)
  · exact Finset.card_le_one.mp (h (π x)) x (Finset.mem_filter.mpr ⟨hx, rfl⟩) y
      (Finset.mem_filter.mpr ⟨hy, hxy.symm⟩)

/-- Every colored finite subset has cardinality at most `Fintype.card ι`. -/
theorem IsColored.card_le [Fintype ι] {π : E → ι} {S : Finset E} (hS : IsColored π S) :
    S.card ≤ Fintype.card ι := by
  classical
  simpa only [Finset.card_univ] using
    Finset.card_le_card_of_injOn π (fun _ _ ↦ Finset.mem_univ _) hS

end Colored

section MaxColored

variable {E ι : Type*}

/-- A finite subset `T : Finset E` is *maximally `π`-colored* (a full transversal of the fibers of
`π : E → ι`) if `π` maps `T` bijectively onto `Set.univ : Set ι`. -/
@[expose]
def IsMaxColored (π : E → ι) (T : Finset E) : Prop := Set.BijOn π (T : Set E) Set.univ

/-- Definitional equality for `IsMaxColored`. -/
theorem isMaxColored_def (π : E → ι) (T : Finset E) :
    IsMaxColored π T = Set.BijOn π (T : Set E) Set.univ := rfl

/-- Characterization of `IsMaxColored` via `Set.BijOn`. -/
theorem isMaxColored_iff {π : E → ι} {T : Finset E} :
    IsMaxColored π T ↔ Set.BijOn π (T : Set E) Set.univ := Iff.rfl

/-- Every maximally colored finite subset is colored. -/
theorem IsMaxColored.isColored {π : E → ι} {T : Finset E} (hT : IsMaxColored π T) :
    IsColored π T :=
  hT.injOn

/-- If a maximally colored finite subset exists, then `π` is surjective. -/
theorem IsMaxColored.surjective {π : E → ι} {T : Finset E} (hT : IsMaxColored π T) :
    Function.Surjective π := fun i ↦
  let ⟨e, _, he⟩ := hT.surjOn (Set.mem_univ i)
  ⟨e, he⟩

/-- In a maximally colored finite subset `T`, each color `i : ι` has a unique representative
`e ∈ T`. -/
theorem IsMaxColored.exists_unique_mem {π : E → ι} {T : Finset E} (hT : IsMaxColored π T)
    (i : ι) : ∃! e, e ∈ T ∧ π e = i := by
  obtain ⟨e, heT, he⟩ := hT.surjOn (Set.mem_univ i)
  exact ⟨e, ⟨heT, he⟩, fun y ⟨hyT, hy⟩ ↦ hT.injOn hyT heT (hy.trans he.symm)⟩

/-- Every maximally colored finite subset has cardinality `Fintype.card ι`. -/
theorem IsMaxColored.card_eq [Fintype ι] {π : E → ι} {T : Finset E} (hT : IsMaxColored π T) :
    T.card = Fintype.card ι := by
  classical
  have himg : T.image π = Finset.univ := Finset.coe_injective (by
    simpa only [Finset.coe_image, Finset.coe_univ] using hT.image_eq)
  rw [← Finset.card_image_of_injOn hT.injOn, himg, Finset.card_univ]

/-- On a finite color set `ι`, `T` is maximally colored iff `T` is colored and has cardinality
`Fintype.card ι`. -/
theorem isMaxColored_iff_isColored_and_card_eq [Fintype ι] {π : E → ι} {T : Finset E} :
    IsMaxColored π T ↔ IsColored π T ∧ T.card = Fintype.card ι := by
  classical
  refine ⟨fun hT ↦ ⟨hT.isColored, hT.card_eq⟩, fun ⟨hcol, hcard⟩ ↦ ?_⟩
  have himg : T.image π = Finset.univ := Finset.eq_univ_of_card (T.image π) (by
    rw [Finset.card_image_of_injOn hcol, hcard])
  refine ⟨Set.mapsTo_univ _ _, hcol, fun i _ ↦ ?_⟩
  have hi : i ∈ T.image π := himg ▸ Finset.mem_univ i
  obtain ⟨e, heT, he⟩ := Finset.mem_image.mp hi
  exact ⟨e, heT, he⟩

/-- When `π` is surjective, `T` is maximally colored iff `T` is inclusion-maximal among colored
finite subsets. -/
theorem isMaxColored_iff_maximal {π : E → ι} (hπ : Function.Surjective π) {T : Finset E} :
    IsMaxColored π T ↔ Maximal (IsColored π) T := by
  classical
  refine ⟨fun hT ↦ ⟨hT.isColored, fun U hU hTU x hxU ↦ ?_⟩, fun ⟨hcol, hmax⟩ ↦ ?_⟩
  · obtain ⟨y, hyT, hy⟩ := hT.surjOn (Set.mem_univ (π x))
    exact hU hxU (hTU hyT) hy.symm ▸ hyT
  · refine ⟨Set.mapsTo_univ _ _, hcol, fun i _ ↦ ?_⟩
    by_contra hnot
    obtain ⟨e, he⟩ := hπ i
    have hins : IsColored π (insert e T) := (hcol.insert_iff).mpr fun x hxT hpx ↦
      False.elim (hnot ⟨x, hxT, hpx.trans he⟩)
    exact hnot ⟨e, hmax hins (Finset.subset_insert e T) (Finset.mem_insert_self e T), he⟩

/-- On a finite ground type `E` with surjective coloring `π`, every colored finite subset extends
to a maximally colored finite subset. -/
theorem IsColored.exists_isMaxColored [Finite E] {π : E → ι} (hπ : Function.Surjective π)
    {S : Finset E} (hS : IsColored π S) :
    ∃ T : Finset E, S ⊆ T ∧ IsMaxColored π T := by
  obtain ⟨T', hST', hbij⟩ := hS.bijOn_image.exists_extend (Set.subset_univ _) (by rw [hπ.range_eq])
  have hfin : T'.Finite := Set.toFinite T'
  refine ⟨hfin.toFinset, fun e he ↦ hfin.mem_toFinset.mpr (hST' he), ?_⟩
  simpa only [isMaxColored_iff, hfin.coe_toFinset] using hbij

end MaxColored

/-! ### The poset of colored finite subsets -/

/-- The poset of `π`-colored finite subsets of `E`, ordered by inclusion. -/
@[ext]
structure ColoredFinset {E ι : Type*} (π : E → ι) where
  /-- The underlying `π`-colored finite subset of `E`. -/
  val : Finset E
  /-- Proof that `val` is `π`-colored. -/
  isColored : IsColored π val

namespace ColoredFinset

section Basic

variable {E ι : Type*} {π : E → ι}

/-- Unwrapping `ColoredFinset.mk` recovers the underlying `Finset E`. -/
theorem coe_mk (S : Finset E) (hS : IsColored π S) :
    (ColoredFinset.mk S hS).1 = S := rfl

instance instPartialOrder : PartialOrder (ColoredFinset π) :=
  PartialOrder.lift ColoredFinset.val fun _ _ h ↦ ColoredFinset.ext h

instance instOrderBot : OrderBot (ColoredFinset π) where
  bot := ⟨∅, isColored_empty π⟩
  bot_le S := Finset.empty_subset S.1

instance instInhabited : Inhabited (ColoredFinset π) := ⟨⊥⟩

instance instSemilatticeInf [DecidableEq E] : SemilatticeInf (ColoredFinset π) where
  inf S T := ⟨S.1 ∩ T.1, S.2.subset Finset.inter_subset_left⟩
  inf_le_left _ _ := Finset.inter_subset_left
  inf_le_right _ _ := Finset.inter_subset_right
  le_inf _ _ _ h1 h2 := Finset.subset_inter h1 h2

instance instDecidableEq [DecidableEq E] : DecidableEq (ColoredFinset π) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) ColoredFinset.ext_iff.symm

noncomputable instance instFintype [Fintype E] : Fintype (ColoredFinset π) := by
  classical
  exact Fintype.ofEquiv {S : Finset E // IsColored π S}
    ⟨fun S ↦ ⟨S.1, S.2⟩, fun S ↦ ⟨S.1, S.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Order comparison on `ColoredFinset π` is subset inclusion of underlying `Finset E`s. -/
@[simp, grind =] theorem le_iff {S T : ColoredFinset π} : S ≤ T ↔ S.1 ⊆ T.1 := Iff.rfl

/-- Strict order comparison on `ColoredFinset π` is strict subset inclusion. -/
theorem lt_iff {S T : ColoredFinset π} : S < T ↔ S.1 ⊂ T.1 := Iff.rfl

/-- The underlying finite set of `⊥ : ColoredFinset π` is `∅`. -/
@[simp, grind =] theorem coe_bot : (⊥ : ColoredFinset π).1 = ∅ := rfl

/-- The underlying finite set of `S ⊓ T` is `S.1 ∩ T.1`. -/
@[simp, grind =] theorem coe_inf [DecidableEq E] (S T : ColoredFinset π) :
    (S ⊓ T).1 = S.1 ∩ T.1 := rfl

/-- The singleton colored set `{e}` in `ColoredFinset π`. -/
@[expose] def singleton (π : E → ι) (e : E) : ColoredFinset π := ⟨{e}, isColored_singleton π e⟩

/-- The underlying finite set of `ColoredFinset.singleton π e` is `{e}`. -/
@[simp, grind =] theorem coe_singleton (π : E → ι) (e : E) : (singleton π e).1 = {e} := rfl

/-- Every `S : ColoredFinset π` extends to a maximally colored `T ≥ S` when `E` is finite and `π`
is surjective. -/
theorem exists_le_isMaxColored [Finite E] (hπ : Function.Surjective π) (S : ColoredFinset π) :
    ∃ T : ColoredFinset π, S ≤ T ∧ IsMaxColored π T.1 := by
  obtain ⟨T, hST, hT⟩ := S.isColored.exists_isMaxColored hπ
  exact ⟨⟨T, hT.isColored⟩, hST, hT⟩

end Basic

section SubtypeRestriction

variable {E ι : Type*} {π : E → ι}

/-- Lift a finite subset `A : Finset ↥T.1` of a colored set `T` back into `ColoredFinset π`. -/
@[expose]
def ofSubtype (T : ColoredFinset π) (A : Finset ↥T.1) : ColoredFinset π :=
  ⟨A.map (.subtype _), T.isColored.subset fun _ he ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
    exact x.2⟩

/-- The underlying finite set of `ofSubtype T A` is `A.map (.subtype _)`. -/
@[simp, grind =] theorem coe_ofSubtype (T : ColoredFinset π) (A : Finset ↥T.1) :
    (ofSubtype T A).1 = A.map (.subtype _) := rfl

/-- Lifting `∅` gives `⊥`. -/
@[simp, grind =] theorem ofSubtype_empty (T : ColoredFinset π) : ofSubtype T ∅ = ⊥ := by
  ext; simp

/-- Lifting `Finset.univ : Finset ↥T.1` recovers `T`. -/
theorem ofSubtype_univ (T : ColoredFinset π) : ofSubtype T Finset.univ = T := by
  ext e; simp

/-- Lifting `T.1.attach` recovers `T`. -/
@[simp, grind =] theorem ofSubtype_attach (T : ColoredFinset π) : ofSubtype T T.1.attach = T := by
  ext e; simp

/-- Every lifted subset `ofSubtype T A` is bounded above by `T`. -/
theorem ofSubtype_le (T : ColoredFinset π) (A : Finset ↥T.1) : ofSubtype T A ≤ T := by
  intro e he
  obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
  exact x.2

/-- Lifting subsets of `T` is monotone. -/
theorem ofSubtype_mono (T : ColoredFinset π) : Monotone (ofSubtype T) := fun _ _ hAB e he ↦ by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp he
  exact Finset.mem_map.mpr ⟨x, hAB hx, rfl⟩

/-- The cardinality of `(ofSubtype T A).1` equals `A.card`. -/
theorem card_ofSubtype (T : ColoredFinset π) (A : Finset ↥T.1) :
    (ofSubtype T A).1.card = A.card := Finset.card_map _

/-- Lifting commutes with unions on underlying finite sets. -/
theorem coe_ofSubtype_union [DecidableEq E] (T : ColoredFinset π) (A B : Finset ↥T.1) :
    (ofSubtype T (A ∪ B)).1 = (ofSubtype T A).1 ∪ (ofSubtype T B).1 := by
  ext e
  simp only [coe_ofSubtype, Finset.mem_map, Function.Embedding.coe_subtype, Finset.mem_union,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h, hAB⟩ ↦ hAB.elim (fun hA ↦ Or.inl ⟨h, hA⟩) fun hB ↦ Or.inr ⟨h, hB⟩,
    fun h ↦ h.elim (fun ⟨he, hA⟩ ↦ ⟨he, Or.inl hA⟩) fun ⟨he, hB⟩ ↦ ⟨he, Or.inr hB⟩⟩

/-- Unions of subsets of `T` remain colored. -/
theorem isColored_ofSubtype_union [DecidableEq E] (T : ColoredFinset π) (A B : Finset ↥T.1) :
    IsColored π ((ofSubtype T A).1 ∪ (ofSubtype T B).1) :=
  coe_ofSubtype_union T A B ▸ (ofSubtype T (A ∪ B)).isColored

/-- Lifting commutes with intersections / meets. -/
theorem ofSubtype_inf [DecidableEq E] (T : ColoredFinset π) (A B : Finset ↥T.1) :
    ofSubtype T (A ∩ B) = ofSubtype T A ⊓ ofSubtype T B := by
  ext e
  simp only [coe_ofSubtype, coe_inf, Finset.mem_map, Function.Embedding.coe_subtype,
    Finset.mem_inter, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨he, hA, hB⟩ ↦ ⟨⟨he, hA⟩, ⟨he, hB⟩⟩, fun ⟨⟨he, hA⟩, ⟨_, hB⟩⟩ ↦ ⟨he, hA, hB⟩⟩

end SubtypeRestriction

end ColoredFinset

/-! ### Real multimatroids, Bouchet multimatroids, and restrictions -/

section RankRestrictions

variable {E ι K : Type*}

/-- Restrict a function `rk : ColoredFinset π → K` to subsets `A : Finset ↥T.1` of `T`. -/
@[expose]
def restrictRank {π : E → ι} (rk : ColoredFinset π → K) (T : ColoredFinset π) (A : Finset ↥T.1) :
    K :=
  rk (ColoredFinset.ofSubtype T A)

/-- Definitional formula for `restrictRank`. -/
theorem restrictRank_def {π : E → ι} (rk : ColoredFinset π → K) (T : ColoredFinset π)
    (A : Finset ↥T.1) : restrictRank rk T A = rk (ColoredFinset.ofSubtype T A) := rfl

/-- Evaluation formula for `restrictRank`. -/
@[simp, grind =] theorem restrictRank_apply {π : E → ι} (rk : ColoredFinset π → K)
    (T : ColoredFinset π) (A : Finset ↥T.1) :
    restrictRank rk T A = rk (ColoredFinset.ofSubtype T A) := rfl

end RankRestrictions

section RealMultimatroid

variable {E ι : Type*} [DecidableEq E]

/-- A function `rk : ColoredFinset π → ℝ` is an *`ℝ`-multimatroid* rank function on `(E, π)` if
it vanishes at `⊥`, is monotone on `ColoredFinset π`, and satisfies submodularity whenever the
union is colored. -/
structure IsRealMultimatroid (π : E → ι) (rk : ColoredFinset π → ℝ) : Prop where
  /-- Normalization: the empty colored set has rank `0`. -/
  map_bot : rk ⊥ = 0
  /-- Monotonicity with respect to inclusion of colored sets. -/
  mono : Monotone rk
  /-- Submodularity across any pair of colored sets whose union is colored. -/
  submod : ∀ (S T : ColoredFinset π) (hST : IsColored π (S.1 ∪ T.1)),
    rk ⟨S.1 ∪ T.1, hST⟩ + rk (S ⊓ T) ≤ rk S + rk T

/-- Definitional equivalence for `IsRealMultimatroid`. -/
theorem isRealMultimatroid_iff {π : E → ι} {rk : ColoredFinset π → ℝ} :
    IsRealMultimatroid π rk ↔
      rk ⊥ = 0 ∧ Monotone rk ∧
        ∀ (S T : ColoredFinset π) (hST : IsColored π (S.1 ∪ T.1)),
          rk ⟨S.1 ∪ T.1, hST⟩ + rk (S ⊓ T) ≤ rk S + rk T :=
  ⟨fun h ↦ ⟨h.map_bot, h.mono, h.submod⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, h2⟩⟩

namespace IsRealMultimatroid

/-- Every `ℝ`-multimatroid rank function takes nonnegative values everywhere. -/
theorem nonneg {π : E → ι} {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk)
    (S : ColoredFinset π) : 0 ≤ rk S :=
  hrk.map_bot ▸ hrk.mono bot_le

/-- Pointwise sums of `ℝ`-multimatroids are `ℝ`-multimatroids. -/
theorem add {π : E → ι} {rk₁ rk₂ : ColoredFinset π → ℝ} (hrk₁ : IsRealMultimatroid π rk₁)
    (hrk₂ : IsRealMultimatroid π rk₂) :
    IsRealMultimatroid π (fun S ↦ rk₁ S + rk₂ S) where
  map_bot := by simp [hrk₁.map_bot, hrk₂.map_bot]
  mono _ _ hST := add_le_add (hrk₁.mono hST) (hrk₂.mono hST)
  submod S T hST := by
    have h1 := hrk₁.submod S T hST
    have h2 := hrk₂.submod S T hST
    linarith

/-- Nonnegative scalar multiples of `ℝ`-multimatroids are `ℝ`-multimatroids. -/
theorem smul {π : E → ι} {rk : ColoredFinset π → ℝ} (hrk : IsRealMultimatroid π rk) {c : ℝ}
    (hc : 0 ≤ c) : IsRealMultimatroid π (fun S ↦ c * rk S) where
  map_bot := by simp [hrk.map_bot]
  mono _ _ hST := mul_le_mul_of_nonneg_left (hrk.mono hST) hc
  submod S T hST := by
    have h := mul_le_mul_of_nonneg_left (hrk.submod S T hST) hc
    linarith

/-- Restricting an `ℝ`-multimatroid `rk` to subsets of any colored set `T` yields a real-valued
polymatroid rank function `IsPolymatroidFn (restrictRank rk T)` on `↥T.1`. -/
theorem isPolymatroidFn_restrict {π : E → ι} {rk : ColoredFinset π → ℝ}
    (hrk : IsRealMultimatroid π rk) (T : ColoredFinset π) :
    IsPolymatroidFn (restrictRank rk T) := by
  rw [isPolymatroidFn_iff]
  refine ⟨by simp [hrk.map_bot], hrk.mono.comp (ColoredFinset.ofSubtype_mono T), ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro A B
  have hsub := hrk.submod (ColoredFinset.ofSubtype T A) (ColoredFinset.ofSubtype T B)
    (ColoredFinset.isColored_ofSubtype_union T A B)
  have hunion : (⟨(ColoredFinset.ofSubtype T A).1 ∪ (ColoredFinset.ofSubtype T B).1,
      ColoredFinset.isColored_ofSubtype_union T A B⟩ : ColoredFinset π) =
      ColoredFinset.ofSubtype T (A ∪ B) := by
    ext e
    rw [ColoredFinset.coe_ofSubtype_union]
  rw [hunion, ← ColoredFinset.ofSubtype_inf] at hsub
  simpa only [restrictRank_apply] using hsub

end IsRealMultimatroid

/-- A function `rk : ColoredFinset π → ℕ` is a Bouchet *multimatroid* rank function on `(E, π)`
if it satisfies axioms (BR1)–(BR4): normalization at `⊥`, single-element monotonicity and unit
increment, colored-union submodularity, and the skew-pair augmentation axiom. -/
structure IsMultimatroid (π : E → ι) (rk : ColoredFinset π → ℕ) : Prop where
  /-- (BR1) The empty colored set has rank `0`. -/
  map_bot : rk ⊥ = 0
  /-- (BR2a) Single-element insertion does not decrease rank. -/
  mono_insert : ∀ (S : ColoredFinset π) (x : E) (hx : IsColored π (insert x S.1)),
    rk S ≤ rk ⟨insert x S.1, hx⟩
  /-- (BR2b) Single-element insertion increases rank by at most `1`. -/
  insert_le : ∀ (S : ColoredFinset π) (x : E) (hx : IsColored π (insert x S.1)),
    rk ⟨insert x S.1, hx⟩ ≤ rk S + 1
  /-- (BR3) Submodularity across any pair of colored sets whose union is colored. -/
  submod : ∀ (S T : ColoredFinset π) (hST : IsColored π (S.1 ∪ T.1)),
    rk ⟨S.1 ∪ T.1, hST⟩ + rk (S ⊓ T) ≤ rk S + rk T
  /-- (BR4) For any skew pair `{x, y}` (`x ≠ y`, `π x = π y`) disjoint from `π(S)`, at least one
  of `x` or `y` increases the rank of `S` by `1`. -/
  pair_insert : ∀ (S : ColoredFinset π) (x y : E), x ≠ y → π x = π y →
    ∀ (hx : IsColored π (insert x S.1)) (hy : IsColored π (insert y S.1)),
      rk ⟨insert x S.1, hx⟩ = rk S + 1 ∨ rk ⟨insert y S.1, hy⟩ = rk S + 1

namespace IsMultimatroid

/-- A Bouchet multimatroid rank function is monotone on `ColoredFinset π`. -/
theorem mono {π : E → ι} {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk) : Monotone rk := by
  intro S T hST
  have haux : ∀ D : Finset E, ∀ hSD : IsColored π (S.1 ∪ D),
      rk S ≤ rk ⟨S.1 ∪ D, hSD⟩ := fun D ↦ by
    induction D using Finset.induction_on with
    | empty =>
      intro hSD
      have heq : (⟨S.1 ∪ ∅, hSD⟩ : ColoredFinset π) = S := by ext; simp
      rw [heq]
    | @insert x D' _ ih =>
      intro hSD
      have hSD' : IsColored π (S.1 ∪ D') :=
        hSD.subset (Finset.union_subset_union_right (Finset.subset_insert x D'))
      have hx_col : IsColored π (insert x (⟨S.1 ∪ D', hSD'⟩ : ColoredFinset π).1) := by
        simpa only [Finset.union_insert] using hSD
      have hstep := hM.mono_insert ⟨S.1 ∪ D', hSD'⟩ x hx_col
      have heq : (⟨insert x (⟨S.1 ∪ D', hSD'⟩ : ColoredFinset π).1, hx_col⟩ : ColoredFinset π) =
          ⟨S.1 ∪ insert x D', hSD⟩ := by
        ext; simp [Finset.union_insert]
      exact (ih hSD').trans (heq ▸ hstep)
  have hTcol : IsColored π (S.1 ∪ (T.1 \ S.1)) := by
    rw [Finset.union_sdiff_of_subset (ColoredFinset.le_iff.mp hST)]
    exact T.isColored
  have hTeq : (⟨S.1 ∪ (T.1 \ S.1), hTcol⟩ : ColoredFinset π) = T := by
    ext; simp [Finset.union_sdiff_of_subset (ColoredFinset.le_iff.mp hST)]
  exact (haux (T.1 \ S.1) hTcol).trans_eq (congrArg rk hTeq)

/-- Every colored set `S` has multimatroid rank at most `S.1.card`. -/
theorem card_le {π : E → ι} {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk)
    (S : ColoredFinset π) : rk S ≤ S.1.card := by
  have haux : ∀ U : Finset E, ∀ hU : IsColored π U, rk ⟨U, hU⟩ ≤ U.card := fun U ↦ by
    induction U using Finset.induction_on with
    | empty =>
      intro hU
      have heq : (⟨∅, hU⟩ : ColoredFinset π) = ⊥ := by ext; simp
      rw [heq, hM.map_bot, Finset.card_empty]
    | @insert x U' hxU ih =>
      intro hU
      have hU' : IsColored π U' := hU.subset (Finset.subset_insert x U')
      have hstep := hM.insert_le ⟨U', hU'⟩ x hU
      rw [Finset.card_insert_of_notMem hxU]
      exact hstep.trans (Nat.add_le_add_right (ih hU') 1)
  exact haux S.1 S.isColored

/-- Casting a Bouchet multimatroid rank function `rk : ColoredFinset π → ℕ` to `ℝ` yields an
`ℝ`-multimatroid. -/
theorem isRealMultimatroid {π : E → ι} {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk) :
    IsRealMultimatroid π (fun S ↦ (rk S : ℝ)) where
  map_bot := by simp [hM.map_bot]
  mono _ _ hST := Nat.cast_le.mpr (hM.mono hST)
  submod S T hST := by exact_mod_cast hM.submod S T hST

/-- Restricting a Bouchet multimatroid `rk` to subsets of `T : ColoredFinset π` yields a valid
matroid rank function `Matroid.IsMatroidRankOn Set.univ` on `↥T.1`. -/
theorem isMatroidRankOn_restrict {π : E → ι} {rk : ColoredFinset π → ℕ}
    (hM : IsMultimatroid π rk) (T : ColoredFinset π) :
    Matroid.IsMatroidRankOn (Set.univ : Set ↥T.1)
      (fun X : Set ↥T.1 ↦ by classical exact rk (ColoredFinset.ofSubtype T X.toFinset)) := by
  classical
  rw [Matroid.isMatroidRankOn_def]
  refine ⟨by simp [hM.map_bot], fun X _ e _ ↦ ?_, fun X _ Y _ ↦ ?_⟩
  · have hcoe : (ColoredFinset.ofSubtype T (insert e X.toFinset)).1 =
        insert e.1 (ColoredFinset.ofSubtype T X.toFinset).1 := by
      ext u; simp
    have hcol : IsColored π (insert e.1 (ColoredFinset.ofSubtype T X.toFinset).1) :=
      hcoe ▸ (ColoredFinset.ofSubtype T (insert e X.toFinset)).isColored
    have heq_ins : ∀ (inst : Fintype ↥(insert e X)),
        @Set.toFinset _ (insert e X) inst = insert e X.toFinset := fun _ ↦ by ext u; simp
    have heq_sub : ColoredFinset.ofSubtype T (insert e X.toFinset) =
        ⟨insert e.1 (ColoredFinset.ofSubtype T X.toFinset).1, hcol⟩ := by
      ext u; simp
    rw [heq_ins, heq_sub]
    exact ⟨hM.mono_insert _ e.1 hcol, hM.insert_le _ e.1 hcol⟩
  · have hsub := hM.submod (ColoredFinset.ofSubtype T X.toFinset)
      (ColoredFinset.ofSubtype T Y.toFinset)
      (ColoredFinset.isColored_ofSubtype_union T X.toFinset Y.toFinset)
    have hunion_eq : (⟨(ColoredFinset.ofSubtype T X.toFinset).1 ∪
        (ColoredFinset.ofSubtype T Y.toFinset).1,
        ColoredFinset.isColored_ofSubtype_union T X.toFinset Y.toFinset⟩ : ColoredFinset π) =
        ColoredFinset.ofSubtype T (X.toFinset ∪ Y.toFinset) := by
      ext u
      rw [ColoredFinset.coe_ofSubtype_union]
    rw [hunion_eq, ← ColoredFinset.ofSubtype_inf] at hsub
    have heq_inter : ∀ (inst : Fintype ↥(X ∩ Y)),
        @Set.toFinset _ (X ∩ Y) inst = X.toFinset ∩ Y.toFinset := fun _ ↦ by ext u; simp
    have heq_union : ∀ (inst : Fintype ↥(X ∪ Y)),
        @Set.toFinset _ (X ∪ Y) inst = X.toFinset ∪ Y.toFinset := fun _ ↦ by ext u; simp
    rw [heq_inter, heq_union, add_comm]
    exact hsub

/-- The restricted matroid on `↥T.1` induced by a Bouchet multimatroid `rk` at a colored set
`T : ColoredFinset π`. -/
noncomputable def matroidOn {π : E → ι} {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk)
    (T : ColoredFinset π) : Matroid ↥T.1 :=
  Matroid.ofSubmodularRank Set.finite_univ _ (hM.isMatroidRankOn_restrict T)

/-- The ground set of `hM.matroidOn T` is `Set.univ : Set ↥T.1`. -/
@[simp, grind =] theorem matroidOn_ground {π : E → ι} {rk : ColoredFinset π → ℕ}
    (hM : IsMultimatroid π rk) (T : ColoredFinset π) :
    (hM.matroidOn T).E = Set.univ :=
  Matroid.ofSubmodularRank_ground _ _ _

/-- The natural-number rank of `A : Finset ↥T.1` in `hM.matroidOn T` equals
`rk (ColoredFinset.ofSubtype T A)`. -/
@[simp] theorem matroidOn_rk {π : E → ι} {rk : ColoredFinset π → ℕ} (hM : IsMultimatroid π rk)
    (T : ColoredFinset π) (A : Finset ↥T.1) :
    (hM.matroidOn T).rk (A : Set ↥T.1) = rk (ColoredFinset.ofSubtype T A) := by
  classical
  rw [matroidOn, Matroid.ofSubmodularRank_rk_eq (Set.subset_univ _)]
  have hto : ∀ (inst : Fintype (A : Set ↥T.1)), @Set.toFinset _ (A : Set ↥T.1) inst = A :=
    fun _ ↦ by ext x; simp
  rw [hto]

/-- The finite-subset rank of `A : Finset ↥T.1` in `hM.matroidOn T` equals `restrictRank rk T A`. -/
@[simp] theorem matroidOn_finsetRk {π : E → ι} {rk : ColoredFinset π → ℕ}
    (hM : IsMultimatroid π rk) (T : ColoredFinset π) (A : Finset ↥T.1) :
    (hM.matroidOn T).finsetRk A = restrictRank rk T A := by
  rw [Matroid.finsetRk_def, ← Matroid.rk_def, hM.matroidOn_rk T A, restrictRank_apply]

/-- A subset `A : Finset ↥T.1` is independent in `hM.matroidOn T` iff
`rk (ColoredFinset.ofSubtype T A) = A.card`. -/
@[simp] theorem matroidOn_indep_iff {π : E → ι} {rk : ColoredFinset π → ℕ}
    (hM : IsMultimatroid π rk) (T : ColoredFinset π) (A : Finset ↥T.1) :
    (hM.matroidOn T).Indep (A : Set ↥T.1) ↔ rk (ColoredFinset.ofSubtype T A) = A.card := by
  classical
  rw [matroidOn, Matroid.ofSubmodularRank_indep_iff, and_iff_right (Set.subset_univ _),
    Set.ncard_coe_finset]
  have hto : ∀ (inst : Fintype (A : Set ↥T.1)), @Set.toFinset _ (A : Set ↥T.1) inst = A :=
    fun _ ↦ by ext x; simp
  rw [hto]

/-- The total rank of `hM.matroidOn T` equals `rk T`. -/
@[simp] theorem matroidOn_rank {π : E → ι} {rk : ColoredFinset π → ℕ}
    (hM : IsMultimatroid π rk) (T : ColoredFinset π) : (hM.matroidOn T).rank = rk T := by
  conv_rhs => rw [← ColoredFinset.ofSubtype_univ T]
  rw [← hM.matroidOn_rk T Finset.univ, Finset.coe_univ, ← hM.matroidOn_ground T,
    Matroid.rk_ground]

end IsMultimatroid

end RealMultimatroid

/-! ### Local-to-global submodularity and concave-cardinality constructors -/

section Constructors

variable {E ι : Type*} [DecidableEq E]

private lemma submod_singleton_union_of_local {π : E → ι} {rk : ColoredFinset π → ℝ}
    (hlocal : ∀ (I : ColoredFinset π) (x y : E), x ∉ I.1 → y ∉ I.1 → x ≠ y →
      ∀ (hx : IsColored π (insert x I.1)) (hy : IsColored π (insert y I.1))
        (hxy : IsColored π (insert x (insert y I.1))),
        rk ⟨insert x (insert y I.1), hxy⟩ + rk I ≤ rk ⟨insert x I.1, hx⟩ + rk ⟨insert y I.1, hy⟩)
    {x : E} (B : Finset E) :
    ∀ (I : ColoredFinset π), x ∉ I.1 → x ∉ B → Disjoint I.1 B →
      ∀ (hxI : IsColored π (insert x I.1)) (hIB : IsColored π (I.1 ∪ B))
        (hxIB : IsColored π (insert x (I.1 ∪ B))),
        rk ⟨insert x (I.1 ∪ B), hxIB⟩ + rk I ≤ rk ⟨insert x I.1, hxI⟩ + rk ⟨I.1 ∪ B, hIB⟩ := by
  induction B using Finset.induction_on with
  | empty =>
    intro I _ _ _ hxI' hI0 hxI0
    have h1 : (⟨insert x (I.1 ∪ ∅), hxI0⟩ : ColoredFinset π) = ⟨insert x I.1, hxI'⟩ := by
      ext; simp
    have h2 : (⟨I.1 ∪ ∅, hI0⟩ : ColoredFinset π) = I := by ext; simp
    rw [h1, h2]
  | @insert y B' hyB ih =>
    intro I hxI hxins hdisj hxI' hIyB hxIyB
    rw [Finset.disjoint_insert_right] at hdisj
    rw [Finset.mem_insert, not_or] at hxins
    have hyI : y ∉ I.1 := hdisj.1
    have hy_col : IsColored π (insert y I.1) :=
      hIyB.subset fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with hzy | hzI
        · rw [hzy]; exact Finset.mem_union_right _ (Finset.mem_insert_self y B')
        · exact Finset.mem_union_left _ hzI
    have hxy_col : IsColored π (insert x (insert y I.1)) :=
      hxIyB.subset (Finset.insert_subset_insert x fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with hzy | hzI
        · rw [hzy]; exact Finset.mem_union_right _ (Finset.mem_insert_self y B')
        · exact Finset.mem_union_left _ hzI)
    have hloc := hlocal I x y hxI hyI hxins.1 hxI' hy_col hxy_col
    let I' : ColoredFinset π := ⟨insert y I.1, hy_col⟩
    have hxI'' : x ∉ I'.1 := by simp [I', hxins.1, hxI]
    have hdisj' : Disjoint I'.1 B' := Finset.disjoint_insert_left.mpr ⟨hyB, hdisj.2⟩
    have hI'B : IsColored π (I'.1 ∪ B') := by
      simpa only [I', Finset.insert_union, Finset.union_insert] using hIyB
    have hxI'B : IsColored π (insert x (I'.1 ∪ B')) := by
      simpa only [I', Finset.insert_union, Finset.union_insert] using hxIyB
    have hIH := ih I' hxI'' hxins.2 hdisj' hxy_col hI'B hxI'B
    have heq1 : (⟨insert x (I'.1 ∪ B'), hxI'B⟩ : ColoredFinset π) =
        ⟨insert x (I.1 ∪ insert y B'), hxIyB⟩ := by
      ext z; simp [I']
    have heq2 : (⟨I'.1 ∪ B', hI'B⟩ : ColoredFinset π) = ⟨I.1 ∪ insert y B', hIyB⟩ := by
      ext z; simp [I']
    rw [heq1, heq2] at hIH
    linarith

private lemma submod_disjoint_union_of_local {π : E → ι} {rk : ColoredFinset π → ℝ}
    (hlocal : ∀ (I : ColoredFinset π) (x y : E), x ∉ I.1 → y ∉ I.1 → x ≠ y →
      ∀ (hx : IsColored π (insert x I.1)) (hy : IsColored π (insert y I.1))
        (hxy : IsColored π (insert x (insert y I.1))),
        rk ⟨insert x (insert y I.1), hxy⟩ + rk I ≤ rk ⟨insert x I.1, hx⟩ + rk ⟨insert y I.1, hy⟩)
    (A B : Finset E) :
    ∀ (I : ColoredFinset π), Disjoint I.1 A → Disjoint I.1 B → Disjoint A B →
      ∀ (hIA : IsColored π (I.1 ∪ A)) (hIB : IsColored π (I.1 ∪ B))
        (hIAB : IsColored π (I.1 ∪ A ∪ B)),
        rk ⟨I.1 ∪ A ∪ B, hIAB⟩ + rk I ≤ rk ⟨I.1 ∪ A, hIA⟩ + rk ⟨I.1 ∪ B, hIB⟩ := by
  induction A using Finset.induction_on with
  | empty =>
    intro I _ _ _ hI0 hIB hI0B
    have h1 : (⟨I.1 ∪ ∅ ∪ B, hI0B⟩ : ColoredFinset π) = ⟨I.1 ∪ B, hIB⟩ := by ext; simp
    have h2 : (⟨I.1 ∪ ∅, hI0⟩ : ColoredFinset π) = I := by ext; simp
    rw [h1, h2]
    exact (add_comm _ _).le
  | @insert x A' hxA ih =>
    intro I hIA_disj hIB_disj hAB_disj hIxA hIB hIxAB
    rw [Finset.disjoint_insert_right] at hIA_disj
    rw [Finset.disjoint_insert_left] at hAB_disj
    have hIA' : IsColored π (I.1 ∪ A') :=
      hIxA.subset (Finset.union_subset_union_right (Finset.subset_insert x A'))
    have hIA'B : IsColored π (I.1 ∪ A' ∪ B) :=
      hIxAB.subset (Finset.union_subset_union_left
        (Finset.union_subset_union_right (Finset.subset_insert x A')))
    have hIH := ih I hIA_disj.2 hIB_disj hAB_disj.2 hIA' hIB hIA'B
    let J : ColoredFinset π := ⟨I.1 ∪ A', hIA'⟩
    have hxJ : x ∉ J.1 := by simp [J, hIA_disj.1, hxA]
    have hJB_disj : Disjoint J.1 B := Finset.disjoint_union_left.mpr ⟨hIB_disj, hAB_disj.2⟩
    have hxJ_col : IsColored π (insert x J.1) := by
      simpa only [J, Finset.union_insert] using hIxA
    have hxJB_col : IsColored π (insert x (J.1 ∪ B)) := by
      simpa only [J, Finset.union_insert, Finset.insert_union] using hIxAB
    have hstep := submod_singleton_union_of_local hlocal B J hxJ hAB_disj.1 hJB_disj
      hxJ_col hIA'B hxJB_col
    have heq1 : (⟨insert x (J.1 ∪ B), hxJB_col⟩ : ColoredFinset π) =
        ⟨I.1 ∪ insert x A' ∪ B, hIxAB⟩ := by
      ext z; simp [J]
    have heq2 : (⟨insert x J.1, hxJ_col⟩ : ColoredFinset π) = ⟨I.1 ∪ insert x A', hIxA⟩ := by
      ext z; simp [J]
    rw [heq1, heq2] at hstep
    linarith

/-- **Local-to-Global Submodularity (`Schrijver` Grid Telescoping)**: a normalized monotone rank
function `rk : ColoredFinset π → ℝ` satisfying two-element step submodularity
`rk (I ∪ {x, y}) + rk I ≤ rk (I ∪ {x}) + rk (I ∪ {y})` (for `x, y ∉ I`, `x ≠ y`) is an
`ℝ`-multimatroid. -/
theorem isRealMultimatroid_of_local_submodular {π : E → ι} {rk : ColoredFinset π → ℝ}
    (h0 : rk ⊥ = 0) (hmono : Monotone rk)
    (hlocal : ∀ (I : ColoredFinset π) (x y : E), x ∉ I.1 → y ∉ I.1 → x ≠ y →
      ∀ (hx : IsColored π (insert x I.1)) (hy : IsColored π (insert y I.1))
        (hxy : IsColored π (insert x (insert y I.1))),
        rk ⟨insert x (insert y I.1), hxy⟩ + rk I ≤ rk ⟨insert x I.1, hx⟩ + rk ⟨insert y I.1, hy⟩) :
    IsRealMultimatroid π rk where
  map_bot := h0
  mono := hmono
  submod S T hST := by
    let I := S ⊓ T
    let A := S.1 \ T.1
    let B := T.1 \ S.1
    have hIA_disj : Disjoint I.1 A := Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext z; simp [I, A])
    have hIB_disj : Disjoint I.1 B := Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext z; simp [I, B])
    have hAB_disj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext z; simp [A, B])
    have hIA_eq : I.1 ∪ A = S.1 := by ext z; simp [I, A]
    have hIB_eq : I.1 ∪ B = T.1 := by ext z; simp [I, B]; tauto
    have hIAB_eq : I.1 ∪ A ∪ B = S.1 ∪ T.1 := by rw [hIA_eq]; ext z; simp [B]
    have hIA : IsColored π (I.1 ∪ A) := hIA_eq ▸ S.isColored
    have hIB : IsColored π (I.1 ∪ B) := hIB_eq ▸ T.isColored
    have hIAB : IsColored π (I.1 ∪ A ∪ B) := hIAB_eq ▸ hST
    have hres := submod_disjoint_union_of_local hlocal A B I hIA_disj hIB_disj hAB_disj hIA hIB hIAB
    have h1 : (⟨I.1 ∪ A ∪ B, hIAB⟩ : ColoredFinset π) = ⟨S.1 ∪ T.1, hST⟩ := by
      ext z; simp [hIAB_eq]
    have h2 : (⟨I.1 ∪ A, hIA⟩ : ColoredFinset π) = S := by ext z; simp [hIA_eq]
    have h3 : (⟨I.1 ∪ B, hIB⟩ : ColoredFinset π) = T := by ext z; simp [hIB_eq]
    rwa [h1, h2, h3] at hres

/-- **Concave-Cardinality Constructor (Bounded Variant)**: if `f : ℕ → ℝ` vanishes at `0`, is
monotone below `n`, and is discrete-concave up to `n`, and every colored set has cardinality at
most `n`, then `S ↦ f S.1.card` is an `ℝ`-multimatroid. -/
theorem isRealMultimatroid_of_concave_card_of_card_le {π : E → ι} (n : ℕ)
    (hcard : ∀ S : ColoredFinset π, S.1.card ≤ n) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hmono : ∀ k < n, f k ≤ f (k + 1))
    (hconc : ∀ k, k + 1 < n → f (k + 2) + f k ≤ 2 * f (k + 1)) :
    IsRealMultimatroid π (fun S : ColoredFinset π ↦ f S.1.card) := by
  have hf_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ n → f a ≤ f b := by
    intro a b hab hbn
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (Nat.le_of_succ_le hbn)).trans (hmono k hbn)
  refine isRealMultimatroid_of_local_submodular (by simpa using hf0)
    (fun S T hST ↦ hf_mono (Finset.card_le_card hST) (hcard T))
    fun I x y hxI hyI hxy hx hy hxy_col ↦ ?_
  have hcard_x : (insert x I.1).card = I.1.card + 1 := Finset.card_insert_of_notMem hxI
  have hcard_y : (insert y I.1).card = I.1.card + 1 := Finset.card_insert_of_notMem hyI
  have hxny : x ∉ insert y I.1 := fun h ↦ by
    rcases Finset.mem_insert.mp h with rfl | hxI'
    · exact hxy rfl
    · exact hxI hxI'
  have hcard_xy : (insert x (insert y I.1)).card = I.1.card + 2 := by
    rw [Finset.card_insert_of_notMem hxny, hcard_y, Nat.add_assoc]
  have hlt : I.1.card + 1 < n := by
    have hle := hcard ⟨insert x (insert y I.1), hxy_col⟩
    dsimp only at hle
    omega
  have hc := hconc I.1.card hlt
  dsimp only
  rw [hcard_xy, hcard_x, hcard_y]
  linarith

/-- **Concave-Cardinality Constructor**: on `[Fintype ι]`, any `f : ℕ → ℝ` with `f 0 = 0` that is
monotone and discrete-concave up to `Fintype.card ι` yields an `ℝ`-multimatroid
`S ↦ f S.1.card`. -/
theorem isRealMultimatroid_of_concave_card [Fintype ι] (π : E → ι) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hmono : ∀ k < Fintype.card ι, f k ≤ f (k + 1))
    (hconc : ∀ k, k + 1 < Fintype.card ι → f (k + 2) + f k ≤ 2 * f (k + 1)) :
    IsRealMultimatroid π (fun S : ColoredFinset π ↦ f S.1.card) :=
  isRealMultimatroid_of_concave_card_of_card_le (Fintype.card ι) (fun S ↦ S.isColored.card_le)
    f hf0 hmono hconc

end Constructors

section CubicalCard

variable {E ι : Type*}

/-- The strictly concave cardinality rank function
`S ↦ |S| (2n + 1 - |S|) / 2 = C(n+1, 2) - C(n+1-|S|, 2)` where `n = Fintype.card ι`. -/
@[expose]
noncomputable def cubicalCardRank [Fintype ι] (π : E → ι) (S : ColoredFinset π) : ℝ :=
  (S.1.card : ℝ) * (2 * (Fintype.card ι : ℝ) + 1 - (S.1.card : ℝ)) / 2

/-- Pointwise evaluation of `cubicalCardRank`. -/
@[simp, grind =] theorem cubicalCardRank_apply [Fintype ι] (π : E → ι) (S : ColoredFinset π) :
    cubicalCardRank π S =
      (S.1.card : ℝ) * (2 * (Fintype.card ι : ℝ) + 1 - (S.1.card : ℝ)) / 2 := rfl

/-- `cubicalCardRank π` is an `ℝ`-multimatroid for every coloring `π : E → ι` with `[Fintype ι]`. -/
theorem isRealMultimatroid_cubicalCardRank [DecidableEq E] [Fintype ι] (π : E → ι) :
    IsRealMultimatroid π (cubicalCardRank π) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * (2 * (Fintype.card ι : ℝ) + 1 - (k : ℝ)) / 2
  have hconc : IsRealMultimatroid π (fun S : ColoredFinset π ↦ f S.1.card) := by
    refine isRealMultimatroid_of_concave_card π f (by simp [f]) (fun k hk ↦ ?_) (fun k _ ↦ ?_)
    · have hkR : (k : ℝ) + 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hk
      dsimp only [f]
      push_cast
      linarith
    · dsimp only [f]
      push_cast
      linarith
  exact hconc

end CubicalCard

/-! ### `[Nontrivial]` positive and negative witnesses -/

section BooleanRank

variable {E ι : Type*}

/-- The Boolean multimatroid rank function `S ↦ S.1.card`. -/
@[expose]
def booleanRank (π : E → ι) (S : ColoredFinset π) : ℕ := S.1.card

/-- Pointwise evaluation of `booleanRank`. -/
@[simp, grind =] theorem booleanRank_apply (π : E → ι) (S : ColoredFinset π) :
    booleanRank π S = S.1.card := rfl

/-- `booleanRank π` is a Bouchet multimatroid for every coloring `π : E → ι`. -/
theorem isMultimatroid_booleanRank [DecidableEq E] (π : E → ι) :
    IsMultimatroid π (booleanRank π) where
  map_bot := by simp
  mono_insert S x _ := Finset.card_le_card (Finset.subset_insert x S.1)
  insert_le S x _ := Finset.card_insert_le x S.1
  submod S T _ := by
    simp only [booleanRank_apply, ColoredFinset.coe_inf]
    exact (Finset.card_union_add_card_inter S.1 T.1).le
  pair_insert S x y hxy hπ _ hy := by
    have hxS : x ∉ S.1 := fun hxS ↦ by
      have hxeq : x = y := hy (Finset.mem_insert_of_mem hxS) (Finset.mem_insert_self y S.1) hπ
      exact hxy hxeq
    exact Or.inl (by simp [booleanRank_apply, Finset.card_insert_of_notMem hxS])

end BooleanRank

section Witnesses

/-- The crossing rank-2 multimatroid on `Bool × Fin 2 → Fin 2` (`{(true, 0), (true, 1)}` and
`{(false, 0), (false, 1)}` have rank `2`, while `{(true, 0), (false, 1)}` and
`{(false, 0), (true, 1)}` have rank `1`). -/
@[expose]
def crossingRank (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) : ℕ :=
  (S.1.image (fun p : Bool × Fin 2 ↦ if p.2 = 0 then p.1 else !p.1)).card

/-- Pointwise evaluation of `crossingRank`. -/
@[simp, grind =] theorem crossingRank_apply
    (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
    crossingRank S =
      (S.1.image (fun p : Bool × Fin 2 ↦ if p.2 = 0 then p.1 else !p.1)).card := rfl

/-- `crossingRank` evaluates to `2` when the two Booleans match and `1` when they differ. -/
theorem crossingRank_pair (b₀ b₁ : Bool)
    (h : IsColored (Prod.snd : Bool × Fin 2 → Fin 2) {(b₀, 0), (b₁, 1)}) :
    crossingRank ⟨{(b₀, 0), (b₁, 1)}, h⟩ = if b₀ = b₁ then 2 else 1 := by
  let φ : Bool × Fin 2 → Bool := fun p ↦ if p.2 = 0 then p.1 else !p.1
  have hne : φ (b₀, 0) ≠ φ (b₁, 1) ↔ b₀ = b₁ := by
    cases b₀ <;> cases b₁ <;> decide
  rw [crossingRank_apply, Finset.image_insert, Finset.image_singleton]
  by_cases hb : b₀ = b₁
  · have hc : φ (b₀, 0) ≠ φ (b₁, 1) := hne.mpr hb
    rw [Finset.card_pair hc]
    simp [hb]
  · have hc : φ (b₀, 0) = φ (b₁, 1) := by
      cases b₀ <;> cases b₁ <;> simp_all [φ]
    have hcard : ({φ (b₀, 0), φ (b₁, 1)} : Finset Bool).card = 1 := by
      rw [hc]; simp
    simpa [φ, hb] using hcard

/-- `crossingRank` is a Bouchet multimatroid on `Bool × Fin 2 → Fin 2`. -/
theorem isMultimatroid_crossingRank :
    IsMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) crossingRank where
  map_bot := by simp
  mono_insert S x _ := Finset.card_le_card (Finset.image_subset_image (Finset.subset_insert x S.1))
  insert_le S x _ := by
    rw [crossingRank_apply, Finset.image_insert]
    exact Finset.card_insert_le _ _
  submod S T _ := by
    let φ : Bool × Fin 2 → Bool := fun p ↦ if p.2 = 0 then p.1 else !p.1
    simp only [crossingRank_apply, ColoredFinset.coe_inf, Finset.image_union]
    calc
      (S.1.image φ ∪ T.1.image φ).card + ((S.1 ∩ T.1).image φ).card
        ≤ (S.1.image φ ∪ T.1.image φ).card + (S.1.image φ ∩ T.1.image φ).card :=
          Nat.add_le_add_left (Finset.card_le_card (Finset.image_inter_subset _ _ _)) _
      _ = (S.1.image φ).card + (T.1.image φ).card :=
          Finset.card_union_add_card_inter _ _
  pair_insert S x y hxy hπ hx hy := by
    let φ : Bool × Fin 2 → Bool := fun p ↦ if p.2 = 0 then p.1 else !p.1
    have hxs : x ∉ S.1 := fun hxS ↦ hxy (hy (Finset.mem_insert_of_mem hxS)
      (Finset.mem_insert_self y S.1) hπ)
    have hS0 : ∀ z ∈ S.1, z.2 ≠ x.2 := fun z hz hzx ↦
      hxs (hx (Finset.mem_insert_of_mem hz) (Finset.mem_insert_self x S.1) hzx ▸ hz)
    have hScard : S.1.card ≤ 1 := by
      have hcard_le : S.1.card ≤ 2 := by simpa using S.isColored.card_le
      rcases Nat.lt_or_eq_of_le hcard_le with h1 | h2
      · omega
      · exfalso
        have hmax : IsMaxColored (Prod.snd : Bool × Fin 2 → Fin 2) S.1 :=
          isMaxColored_iff_isColored_and_card_eq.mpr ⟨S.isColored, by simpa using h2⟩
        obtain ⟨z, hzS, hzx⟩ := hmax.surjOn (Set.mem_univ x.2)
        exact hS0 z hzS hzx
    have hne_cross : φ x ≠ φ y := by
      rcases x with ⟨bx, ix⟩
      rcases y with ⟨by_, iy⟩
      fin_cases ix <;> fin_cases iy <;> cases bx <;> cases by_ <;> simp_all [φ]
    have hx_not_or_hy_not : φ x ∉ S.1.image φ ∨ φ y ∉ S.1.image φ := by
      by_contra hboth
      rw [not_or, not_not, not_not] at hboth
      rcases Finset.card_le_one_iff_subset_singleton.mp hScard with ⟨z, hzS⟩
      have hximg : φ x ∈ ({φ z} : Finset Bool) := by
        simpa using Finset.image_subset_image hzS hboth.1
      have hyimg : φ y ∈ ({φ z} : Finset Bool) := by
        simpa using Finset.image_subset_image hzS hboth.2
      rw [Finset.mem_singleton] at hximg hyimg
      exact hne_cross (hximg.trans hyimg.symm)
    rcases hx_not_or_hy_not with hnx | hny
    · left
      rw [crossingRank_apply, crossingRank_apply, Finset.image_insert]
      exact Finset.card_insert_of_notMem hnx
    · right
      rw [crossingRank_apply, crossingRank_apply, Finset.image_insert]
      exact Finset.card_insert_of_notMem hny

/-- `crossingRank` cast to `ℝ` is an `ℝ`-multimatroid on `Bool × Fin 2 → Fin 2`. -/
theorem isRealMultimatroid_crossingRank :
    IsRealMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) (fun S ↦ (crossingRank S : ℝ)) :=
  isMultimatroid_crossingRank.isRealMultimatroid

/-- The `(5, 4, 6)` cubical `ℝ`-multimatroid on `Bool × Fin 2 → Fin 2`: singletons of color `0`
have rank `5`, singletons of color `1` have rank `4`, and size-`2` colored sets have rank `6`. -/
@[expose]
def cubicalFiveFourSix (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) : ℝ :=
  (∑ i ∈ S.1.image Prod.snd, if i = 0 then (5 : ℝ) else 4) - if S.1.card = 2 then 3 else 0

/-- Pointwise evaluation of `cubicalFiveFourSix`. -/
@[simp, grind =] theorem cubicalFiveFourSix_apply
    (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
    cubicalFiveFourSix S =
      (∑ i ∈ S.1.image Prod.snd, if i = 0 then (5 : ℝ) else 4) -
        if S.1.card = 2 then 3 else 0 := rfl

private lemma cubicalFiveFourSix_eq_singleton_zero
    (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) (b : Bool) (h : S.1 = {(b, 0)}) :
    cubicalFiveFourSix S = 5 := by
  simp [cubicalFiveFourSix_apply, h]

private lemma cubicalFiveFourSix_eq_singleton_one
    (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) (b : Bool) (h : S.1 = {(b, 1)}) :
    cubicalFiveFourSix S = 4 := by
  simp [cubicalFiveFourSix_apply, h]

private lemma cubicalFiveFourSix_eq_pair
    (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) (h : S.1.card = 2) :
    cubicalFiveFourSix S = 6 := by
  have himg : S.1.image Prod.snd = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn S.isColored, h]; decide)
  simp only [cubicalFiveFourSix_apply, himg, h, ↓reduceIte]
  norm_num [Fin.sum_univ_two]

private lemma colored_fin2_cases (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
    S.1 = ∅ ∨ (∃ b, S.1 = {(b, 0)}) ∨ (∃ b, S.1 = {(b, 1)}) ∨ S.1.card = 2 := by
  have hcard : S.1.card ≤ 2 := by simpa using S.isColored.card_le
  rcases Nat.lt_or_eq_of_le hcard with hlt | h2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0))
    · obtain ⟨⟨b, i⟩, hi⟩ := Finset.card_eq_one.mp h1
      fin_cases i
      · exact Or.inr (Or.inl ⟨b, hi⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨b, hi⟩))
  · exact Or.inr (Or.inr (Or.inr h2))

/-- `cubicalFiveFourSix` is an `ℝ`-multimatroid on `Bool × Fin 2 → Fin 2`. -/
theorem isRealMultimatroid_cubicalFiveFourSix :
    IsRealMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) cubicalFiveFourSix := by
  refine isRealMultimatroid_of_local_submodular (by simp) (fun S T hST ↦ ?_)
    fun I x y hxI hyI hxy hx hy hxy_col ↦ ?_
  · rcases colored_fin2_cases S with hS0 | ⟨b, hS1⟩ | ⟨b, hS1⟩ | hS2 <;>
      rcases colored_fin2_cases T with hT0 | ⟨c, hT1⟩ | ⟨c, hT1⟩ | hT2
    · have hS : cubicalFiveFourSix S = 0 := by simp [cubicalFiveFourSix_apply, hS0]
      have hT : cubicalFiveFourSix T = 0 := by simp [cubicalFiveFourSix_apply, hT0]
      linarith
    · have hS : cubicalFiveFourSix S = 0 := by simp [cubicalFiveFourSix_apply, hS0]
      rw [hS, cubicalFiveFourSix_eq_singleton_zero T c hT1]; norm_num
    · have hS : cubicalFiveFourSix S = 0 := by simp [cubicalFiveFourSix_apply, hS0]
      rw [hS, cubicalFiveFourSix_eq_singleton_one T c hT1]; norm_num
    · have hS : cubicalFiveFourSix S = 0 := by simp [cubicalFiveFourSix_apply, hS0]
      rw [hS, cubicalFiveFourSix_eq_pair T hT2]; norm_num
    · simp_all
    · rw [cubicalFiveFourSix_eq_singleton_zero S b hS1,
        cubicalFiveFourSix_eq_singleton_zero T c hT1]
    · exfalso
      have hm : (b, (0 : Fin 2)) ∈ T.1 := hST (hS1 ▸ Finset.mem_singleton_self _)
      rw [hT1] at hm
      simp at hm
    · rw [cubicalFiveFourSix_eq_singleton_zero S b hS1, cubicalFiveFourSix_eq_pair T hT2]; norm_num
    · simp_all
    · exfalso
      have hm : (b, (1 : Fin 2)) ∈ T.1 := hST (hS1 ▸ Finset.mem_singleton_self _)
      rw [hT1] at hm
      simp at hm
    · rw [cubicalFiveFourSix_eq_singleton_one S b hS1,
        cubicalFiveFourSix_eq_singleton_one T c hT1]
    · rw [cubicalFiveFourSix_eq_singleton_one S b hS1, cubicalFiveFourSix_eq_pair T hT2]; norm_num
    · simp_all
    · have hc : S.1.card ≤ T.1.card := Finset.card_le_card hST; simp_all
    · have hc : S.1.card ≤ T.1.card := Finset.card_le_card hST; simp_all
    · rw [cubicalFiveFourSix_eq_pair S hS2, cubicalFiveFourSix_eq_pair T hT2]
  · have hxny : x ∉ insert y I.1 := fun h ↦ by
      rcases Finset.mem_insert.mp h with rfl | hxI'
      · exact hxy rfl
      · exact hxI hxI'
    have hcard_xy : (insert x (insert y I.1)).card = I.1.card + 2 := by
      rw [Finset.card_insert_of_notMem hxny, Finset.card_insert_of_notMem hyI, Nat.add_assoc]
    have hle2 : (⟨insert x (insert y I.1), hxy_col⟩ : ColoredFinset Prod.snd).1.card ≤ 2 := by
      simpa using hxy_col.card_le
    have hI0 : I.1 = ∅ := Finset.card_eq_zero.mp (by dsimp only at hle2; omega)
    have hI_val : cubicalFiveFourSix I = 0 := by simp [cubicalFiveFourSix_apply, hI0]
    have hx_col : IsColored (Prod.snd : Bool × Fin 2 → Fin 2) {x, y} := by
      simpa [hI0] using hxy_col
    have hxy_snd : x.2 ≠ y.2 := fun h ↦
      hxy (hx_col (Finset.mem_insert_self x _)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)) h)
    have hcard2 : (insert x (insert y I.1)).card = 2 := by
      rw [hI0]; exact Finset.card_pair hxy
    rw [hI_val, cubicalFiveFourSix_eq_pair ⟨insert x (insert y I.1), hxy_col⟩ hcard2]
    rcases x with ⟨bx, ix⟩; rcases y with ⟨by_, iy⟩
    fin_cases ix <;> fin_cases iy
    · exact absurd rfl hxy_snd
    · simp [cubicalFiveFourSix_apply, hI0]; norm_num
    · simp [cubicalFiveFourSix_apply, hI0]; norm_num
    · exact absurd rfl hxy_snd

/-- `cubicalFiveFourSix` does not arise from any Bouchet multimatroid `m : ColoredFinset _ → ℕ`,
demonstrating that `IsRealMultimatroid` strictly extends `IsMultimatroid`. -/
theorem not_exists_isMultimatroid_cubicalFiveFourSix :
    ¬ ∃ m : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2) → ℕ,
      IsMultimatroid Prod.snd m ∧ (fun S ↦ (m S : ℝ)) = cubicalFiveFourSix := by
  rintro ⟨m, hm, heq⟩
  have hle : m (ColoredFinset.singleton Prod.snd (true, 0)) ≤ 1 := by
    simpa using hm.card_le (ColoredFinset.singleton Prod.snd (true, 0))
  have h5 : (m (ColoredFinset.singleton Prod.snd (true, 0)) : ℝ) = 5 := by
    have hfun := congrFun heq (ColoredFinset.singleton Prod.snd (true, 0))
    simpa [cubicalFiveFourSix_apply] using hfun
  have h1 : (m (ColoredFinset.singleton Prod.snd (true, 0)) : ℝ) ≤ 1 := by exact_mod_cast hle
  linarith

/-- Non-monotone rank witness on `Bool × Fin 2 → Fin 2` (`S ↦ if S.1.card = 1 then 1 else 0`). -/
@[expose]
def nonMonoRank (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) : ℝ :=
  if S.1.card = 1 then 1 else 0

/-- Pointwise evaluation of `nonMonoRank`. -/
@[simp, grind =] theorem nonMonoRank_apply
    (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
    nonMonoRank S = if S.1.card = 1 then 1 else 0 := rfl

/-- `nonMonoRank` vanishes at `⊥` but violates monotonicity and hence fails `IsRealMultimatroid`. -/
theorem not_isRealMultimatroid_nonMonoRank :
    nonMonoRank ⊥ = 0 ∧ ¬ Monotone nonMonoRank ∧
      ¬ IsRealMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) nonMonoRank := by
  have hbot : nonMonoRank ⊥ = 0 := by simp
  have hnotmono : ¬ Monotone nonMonoRank := fun hm ↦ by
    have hcol : IsColored (Prod.snd : Bool × Fin 2 → Fin 2) {(true, 0), (true, 1)} := by
      simp only [isColored_iff_forall, Finset.mem_insert, Finset.mem_singleton]
      rintro a (rfl | rfl) b (rfl | rfl) hab <;> simp_all
    have hle : ColoredFinset.singleton (Prod.snd : Bool × Fin 2 → Fin 2) (true, 0) ≤
        ⟨{(true, 0), (true, 1)}, hcol⟩ := by
      intro x hx; simp_all
    have hval := hm hle
    have h1 : nonMonoRank (ColoredFinset.singleton Prod.snd (true, 0)) = 1 := by simp
    have h2 : nonMonoRank ⟨{(true, 0), (true, 1)}, hcol⟩ = 0 := by
      have hc : ({(true, 0), (true, 1)} : Finset (Bool × Fin 2)).card = 2 := by decide
      simp [nonMonoRank_apply, hc]
    linarith
  exact ⟨hbot, hnotmono, fun h ↦ hnotmono h.mono⟩

/-- Quadratic cardinality rank witness `S ↦ (S.1.card : ℝ)^2` on `Bool × Fin 2 → Fin 2`. -/
@[expose]
def cardSqRank (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) : ℝ :=
  (S.1.card : ℝ) ^ 2

/-- Pointwise evaluation of `cardSqRank`. -/
@[simp, grind =] theorem cardSqRank_apply
    (S : ColoredFinset (Prod.snd : Bool × Fin 2 → Fin 2)) :
    cardSqRank S = (S.1.card : ℝ) ^ 2 := rfl

/-- `cardSqRank` vanishes at `⊥` and is monotone, yet violates submodularity and hence fails
`IsRealMultimatroid`. -/
theorem not_isRealMultimatroid_cardSqRank :
    cardSqRank ⊥ = 0 ∧ Monotone cardSqRank ∧
      ¬ IsRealMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) cardSqRank := by
  have hbot : cardSqRank ⊥ = 0 := by simp
  have hmono : Monotone cardSqRank := fun _ _ hST ↦
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Finset.card_le_card hST)) 2
  have hnotsub : ¬ IsRealMultimatroid (Prod.snd : Bool × Fin 2 → Fin 2) cardSqRank := fun h ↦ by
    let S₁ := ColoredFinset.singleton (Prod.snd : Bool × Fin 2 → Fin 2) (true, 0)
    let S₂ := ColoredFinset.singleton (Prod.snd : Bool × Fin 2 → Fin 2) (true, 1)
    have hU : IsColored (Prod.snd : Bool × Fin 2 → Fin 2) (S₁.1 ∪ S₂.1) := by
      simp only [isColored_iff_forall, S₁, S₂, ColoredFinset.coe_singleton, Finset.mem_union,
        Finset.mem_singleton]
      rintro a (rfl | rfl) b (rfl | rfl) hab <;> simp_all
    have hsub := h.submod S₁ S₂ hU
    have hcardU : (S₁.1 ∪ S₂.1).card = 2 := by decide
    have hinf : S₁ ⊓ S₂ = ⊥ := ColoredFinset.ext (by decide)
    rw [cardSqRank_apply, hcardU, hinf, cardSqRank_apply, ColoredFinset.coe_bot] at hsub
    norm_num [S₁, S₂] at hsub
  exact ⟨hbot, hmono, hnotsub⟩

end Witnesses

end PaperLib.Multimatroid

end

