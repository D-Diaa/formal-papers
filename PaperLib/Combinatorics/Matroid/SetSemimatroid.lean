module

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Semimatroids, Flat Posets, Pointed Matroids, and Tutte Invariants

Finite semimatroids (Wachs–Walker 1986, Kawahara 2004, Ardila 2007), their rank, independence,
closure, flat posets, minors, associated and pointed matroid lifts, and Tutte and characteristic
polynomials, formalized under standard Lean axioms.

## Main declarations
- `Matroid.SetSemimatroid`, `Matroid.SetSemimatroid.emptyOn`, `Matroid.SetSemimatroid.ofMatroid`
- `Matroid.SetSemimatroid.rank`, `Matroid.SetSemimatroid.IsIndep`,
  `Matroid.SetSemimatroid.IsBasis`, `Matroid.SetSemimatroid.IsCircuit`,
  `Matroid.SetSemimatroid.IsLoop`, `Matroid.SetSemimatroid.IsBridge`
- `Matroid.SetSemimatroid.closure`, `Matroid.SetSemimatroid.Flat`,
  `Matroid.SetSemimatroid.delete`, `Matroid.SetSemimatroid.restrict`,
  `Matroid.SetSemimatroid.contract`, `Matroid.SetSemimatroid.toMatroid`,
  `Matroid.SetSemimatroid.pointedMatroid`, `Matroid.SetSemimatroid.tuttePoly`,
  `Matroid.SetSemimatroid.charPoly`, `Matroid.SetSemimatroid.parallelPair`
-/

public section
open Set
namespace Matroid
/-! ### 1. SetSemimatroid Carrier and Basic Constructors -/
/-- A finite *semimatroid* on `α`: a finite ground set `E`, downward-closed central subsets
`IsCentral` containing `∅`, and rank `rk` (`0` off `IsCentral`) satisfying cardinality,
monotonicity, submodularity, union-centrality, and augmentation axioms. -/
structure SetSemimatroid (α : Type*) where
  /-- Ground set of the semimatroid. -/
  E : Set α
  /-- Collection of central subsets of `E`. -/
  centralSets : Set (Set α)
  /-- Subset rank function, equal to `0` outside `centralSets`. -/
  rk : Set α → ℕ
  /-- Finiteness of `E`. -/
  ground_finite : E.Finite
  /-- Centrality of `∅`. -/
  empty_central : ∅ ∈ centralSets
  /-- Central subsets lie inside `E`. -/
  central_subset_ground : ∀ ⦃X : Set α⦄, X ∈ centralSets → X ⊆ E
  /-- Downward closure of `centralSets`. -/
  central_subset : ∀ ⦃X Y : Set α⦄, Y ∈ centralSets → X ⊆ Y → X ∈ centralSets
  /-- Totalization of `rk` by `0` outside `centralSets`. -/
  rk_eq_zero_of_not_central : ∀ ⦃X : Set α⦄, X ∉ centralSets → rk X = 0
  /-- Cardinality upper bound on central subsets. -/
  rk_le_ncard : ∀ ⦃X : Set α⦄, X ∈ centralSets → rk X ≤ X.ncard
  /-- Monotonicity of `rk` on central subsets. -/
  rk_mono : ∀ ⦃X Y : Set α⦄, X ∈ centralSets → Y ∈ centralSets → X ⊆ Y → rk X ≤ rk Y
  /-- Submodularity of `rk` when `X`, `Y`, and `X ∪ Y` are central. -/
  rk_submod : ∀ ⦃X Y : Set α⦄, X ∈ centralSets → Y ∈ centralSets → X ∪ Y ∈ centralSets →
    rk (X ∩ Y) + rk (X ∪ Y) ≤ rk X + rk Y
  /-- Union-centrality when `rk X = rk (X ∩ Y)` on central `X` and `Y`. -/
  central_union_of_rk_eq_inter : ∀ ⦃X Y : Set α⦄, X ∈ centralSets → Y ∈ centralSets →
    rk X = rk (X ∩ Y) → X ∪ Y ∈ centralSets
  /-- Central single-element augmentation from `Y \ X` when `rk X < rk Y` on central sets. -/
  exists_central_insert_of_rk_lt : ∀ ⦃X Y : Set α⦄, X ∈ centralSets → Y ∈ centralSets →
    rk X < rk Y → ∃ e ∈ Y \ X, insert e X ∈ centralSets
namespace SetSemimatroid
variable {α : Type*} {S S₁ S₂ : SetSemimatroid α} {D X Y Z F I J B C : Set α} {e x : α}
/-- Centrality predicate on `Set α`: `X` is central in `S` iff `X ∈ S.centralSets`. -/
abbrev IsCentral (S : SetSemimatroid α) (X : Set α) : Prop := X ∈ S.centralSets

/-- Extensionality for semimatroids via ground set, central subsets, and rank on central sets. -/
@[ext] theorem ext (hE : S₁.E = S₂.E) (hC : ∀ X, S₁.IsCentral X ↔ S₂.IsCentral X)
    (hrk : ∀ X, S₁.IsCentral X → S₁.rk X = S₂.rk X) : S₁ = S₂ := by
  cases S₁; cases S₂; congr; · ext X; exact hC X
  ext X; rename_i _ C₁ _ _ _ _ _ h0₁ _ _ _ _ _ _ _ _ _ _ _ _ h0₂ _ _ _ _ _
  classical exact if hX : X ∈ C₁ then hrk X hX else (h0₁ hX).trans (h0₂ (mt (hC X).mpr hX)).symm

private noncomputable def mk' (E : Set α) (C : Set α → Prop) (f : Set α → ℕ) (hEf : E.Finite)
    (h0 : C ∅) (hE : ∀ ⦃X⦄, C X → X ⊆ E) (hsub : ∀ ⦃X Y⦄, C Y → X ⊆ Y → C X)
    (hle : ∀ ⦃X⦄, C X → f X ≤ X.ncard) (hmono : ∀ ⦃X Y⦄, C X → C Y → X ⊆ Y → f X ≤ f Y)
    (hsm : ∀ ⦃X Y⦄, C X → C Y → C (X ∪ Y) → f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (huni : ∀ ⦃X Y⦄, C X → C Y → f X = f (X ∩ Y) → C (X ∪ Y))
    (haug : ∀ ⦃X Y⦄, C X → C Y → f X < f Y → ∃ e ∈ Y \ X, C (insert e X)) :
    SetSemimatroid α := by classical exact
  { E := E, centralSets := {X | C X}, rk := fun X ↦ if C X then f X else 0, ground_finite := hEf
    empty_central := h0, central_subset_ground := hE, central_subset := hsub
    rk_eq_zero_of_not_central := fun _ h ↦ by simp [show ¬ C _ from h]
    rk_le_ncard := fun X hX ↦ by simp [show C X from hX, hle hX]
    rk_mono := fun X Y hX hY hXY ↦ by simp [show C X from hX, show C Y from hY, hmono hX hY hXY]
    rk_submod := fun X Y hX hY hXY ↦ by
      simp [hsub hX (inter_subset_left (t := Y)), show C (X ∪ Y) from hXY, show C X from hX,
        show C Y from hY, hsm hX hY hXY]
    central_union_of_rk_eq_inter := fun X Y hX hY hrk ↦ by
      simp only [show C X from hX, hsub hX (inter_subset_left (t := Y)), ↓reduceIte] at hrk
      exact huni hX hY hrk
    exists_central_insert_of_rk_lt := fun X Y hX hY hlt ↦ by
      simp only [show C X from hX, show C Y from hY, ↓reduceIte] at hlt; exact haug hX hY hlt }

private lemma mk'_rk {E : Set α} {C : Set α → Prop} {f : Set α → ℕ} {hEf h0 hE hsub hle hmono hsm
    huni haug} (hX : C X) : (mk' E C f hEf h0 hE hsub hle hmono hsm huni haug).rk X = f X := by
  classical exact ite_eq_left_iff.mpr (absurd hX)

@[simp] lemma rk_empty (S : SetSemimatroid α) : S.rk ∅ = 0 :=
  Nat.eq_zero_of_le_zero ((S.rk_le_ncard S.empty_central).trans (by simp))

lemma central_finite (hX : S.IsCentral X) : X.Finite :=
  S.ground_finite.subset (S.central_subset_ground hX)

lemma central_setOf_finite (S : SetSemimatroid α) : {X : Set α | S.IsCentral X}.Finite :=
  S.ground_finite.finite_subsets.subset fun _ hX ↦ S.central_subset_ground hX

lemma rk_insert_le (hXe : S.IsCentral (insert e X)) : S.rk (insert e X) ≤ S.rk X + 1 := by
  by_cases he : e ∈ X; · rw [insert_eq_of_mem he]; omega
  have heC := S.central_subset hXe (singleton_subset_iff.mpr (mem_insert e X))
  have hsub := S.rk_submod (S.central_subset hXe (subset_insert e X)) heC
    (by simpa [union_singleton] using hXe)
  have := (S.rk_le_ncard heC).trans (by simp : ({e} : Set α).ncard ≤ 1)
  rw [inter_singleton_eq_empty.mpr he, S.rk_empty, union_singleton] at hsub; omega

private lemma rk_le_add_ncard_sdiff (hY : S.IsCentral Y) (hXY : X ⊆ Y) :
    S.rk Y ≤ S.rk X + (Y \ X).ncard := by
  suffices ∀ D ⊆ Y \ X, S.rk (X ∪ D) ≤ S.rk X + D.ncard by
    simpa [union_sdiff_cancel hXY] using this (Y \ X) Subset.rfl
  intro D hD
  induction D, ((S.central_finite hY).sdiff.subset hD) using Set.Finite.induction_on with
  | empty => simp
  | @insert a s has hs ih =>
    have := S.rk_insert_le (S.central_subset hY
      (by rw [← union_insert]; exact union_subset hXY (hD.trans sdiff_subset)))
    have := ih ((subset_insert a s).trans hD)
    rw [union_insert, ncard_insert_of_notMem has hs]; omega

/-- Strong rank augmentation across strict rank gaps on central subsets. -/
theorem exists_central_insert_rk_eq_add_one {X Y : Set α} (hX : S.IsCentral X) (hY : S.IsCentral Y)
    (hlt : S.rk X < S.rk Y) :
    ∃ e ∈ Y \ X, S.IsCentral (insert e X) ∧ S.rk (insert e X) = S.rk X + 1 := by
  obtain ⟨a, haY, haC⟩ := S.exists_central_insert_of_rk_lt hX hY hlt
  have := S.rk_mono hX haC (subset_insert a X); have := S.rk_insert_le haC
  by_cases heq : S.rk (insert a X) = S.rk X + 1; · exact ⟨a, haY, haC, heq⟩
  have hrkA : S.rk (insert a X) = S.rk X := by omega
  obtain ⟨e, he, heC, herk⟩ :=
    exists_central_insert_rk_eq_add_one (X := insert a X) haC hY (hrkA ▸ hlt)
  have hea : e ≠ a := fun h ↦ he.2 (h ▸ mem_insert a X)
  have heCX := S.central_subset heC (insert_subset_insert (subset_insert a X))
  have hun : insert a X ∪ insert e X = insert e (insert a X) := by ext; simp
  have hin : insert a X ∩ insert e X = X := by ext; simp; grind
  have hsub := S.rk_submod haC heCX (hun ▸ heC); rw [hin, hun, herk, hrkA] at hsub
  have := S.rk_insert_le heCX
  exact ⟨e, ⟨he.1, fun h ↦ he.2 (mem_insert_of_mem a h)⟩, heCX, by omega⟩
termination_by (Y \ X).ncard
decreasing_by exact ncard_lt_ncard ⟨sdiff_subset_sdiff_right (subset_insert a X),
  fun h ↦ (h haY).2 (mem_insert a X)⟩ (S.central_finite hY).sdiff

/-- The empty semimatroid on `α`, with `E = ∅` and only `∅` central. -/
def emptyOn (α : Type*) : SetSemimatroid α where
  E := ∅; centralSets := {∅}; rk _ := 0; ground_finite := finite_empty; empty_central := rfl
  central_subset_ground _ h := h.subset; rk_eq_zero_of_not_central _ _ := rfl
  central_subset _ _ hY hXY := subset_empty_iff.mp (hXY.trans hY.subset)
  rk_le_ncard _ _ := Nat.zero_le _; rk_mono _ _ _ _ _ := le_rfl; rk_submod _ _ _ _ _ := le_rfl
  central_union_of_rk_eq_inter _ _ hX hY _ := by simp [mem_singleton_iff.mp hX,
    mem_singleton_iff.mp hY]
  exists_central_insert_of_rk_lt _ _ _ _ hlt := absurd hlt (lt_irrefl 0)

@[simp] lemma emptyOn_ground (α : Type*) : (emptyOn α).E = ∅ := by rfl

@[simp] lemma emptyOn_isCentral_iff : (emptyOn α).IsCentral X ↔ X = ∅ := by rfl

@[simp] lemma emptyOn_rk (X : Set α) : (emptyOn α).rk X = 0 := by rfl

/-- SetSemimatroid associated to a finite matroid `M`, with all subsets of `M.E` central. -/
noncomputable def ofMatroid (M : Matroid α) [M.Finite] : SetSemimatroid α :=
  mk' M.E (· ⊆ M.E) M.rk M.ground_finite (empty_subset _) (fun _ h ↦ h)
    (fun _ _ hY hXY ↦ hXY.trans hY) (fun _ hX ↦ M.rk_le_ncard (M.ground_finite.subset hX))
    (fun _ _ _ _ hXY ↦ M.rk_mono hXY) (fun _ _ _ _ _ ↦ M.rk_submod _ _)
    (fun _ _ hX hY _ ↦ union_subset hX hY) fun _ _ hX hY hlt ↦
      let ⟨e, heY, heX⟩ := not_subset.mp fun hYX ↦ absurd (M.rk_mono hYX) hlt.not_ge
      ⟨e, ⟨heY, heX⟩, insert_subset (hY heY) hX⟩

@[simp] lemma ofMatroid_ground (M : Matroid α) [M.Finite] : (ofMatroid M).E = M.E := by
  classical rfl

@[simp] lemma ofMatroid_isCentral_iff {M : Matroid α} [M.Finite] :
    (ofMatroid M).IsCentral X ↔ X ⊆ M.E := by classical rfl

@[simp] theorem ofMatroid_rk_of_subset {M : Matroid α} [M.Finite] (hX : X ⊆ M.E) :
    (ofMatroid M).rk X = M.rk X := mk'_rk hX

/-! ### 2. Rank, Independence, Associated Matroid, Bases, Circuits, Loops, and Bridges -/

/-- Ambient rank of `S`, defined as the supremum of `S.rk` over central sets. -/
noncomputable def rank (S : SetSemimatroid α) : ℕ := sSup (S.rk '' {X | S.IsCentral X})

lemma rank_def (S : SetSemimatroid α) : S.rank = sSup (S.rk '' {X | S.IsCentral X}) := by rfl

lemma rk_le_rank (hX : S.IsCentral X) : S.rk X ≤ S.rank :=
  le_csSup (S.central_setOf_finite.image S.rk).bddAbove ⟨X, hX, rfl⟩

/-- Some central subset of `S` achieves the ambient rank `S.rank`. -/
theorem exists_central_rk_eq_rank (S : SetSemimatroid α) : ∃ X, S.IsCentral X ∧ S.rk X = S.rank :=
  Nat.sSup_mem (s := S.rk '' {X | S.IsCentral X}) ⟨0, ∅, S.empty_central, S.rk_empty⟩
    (S.central_setOf_finite.image S.rk).bddAbove

/-- Every central subset `X` extends to a central superset `Z` of rank `S.rank`. -/
theorem exists_central_superset_rk_eq_rank {X : Set α} (hX : S.IsCentral X) :
    ∃ Z, S.IsCentral Z ∧ X ⊆ Z ∧ S.rk Z = S.rank := by
  by_cases h : S.rk X = S.rank; · exact ⟨X, hX, Subset.rfl, h⟩
  obtain ⟨Y, hY, _⟩ := S.exists_central_rk_eq_rank; have := S.rk_le_rank hX
  obtain ⟨a, _, haC, hark⟩ := S.exists_central_insert_rk_eq_add_one hX hY (by omega)
  obtain ⟨Z, hZ, hAZ, hZrk⟩ := exists_central_superset_rk_eq_rank (X := insert a X) haC
  exact ⟨Z, hZ, (subset_insert a X).trans hAZ, hZrk⟩
termination_by S.rank - S.rk X
decreasing_by omega

/-- Every maximal central set of `S` has rank `S.rank`. -/
theorem isCentral_maximal_rk_eq_rank (hX : Maximal S.IsCentral X) : S.rk X = S.rank :=
  let ⟨_, hZ, hXZ, hZrk⟩ := S.exists_central_superset_rk_eq_rank hX.prop
  (Subset.antisymm hXZ (hX.2 hZ hXZ)) ▸ hZrk

/-- A subset `X` is *independent* in `S` if `X` is central and `S.rk X = X.ncard`. -/
def IsIndep (S : SetSemimatroid α) (X : Set α) : Prop := S.IsCentral X ∧ S.rk X = X.ncard

lemma isIndep_def : S.IsIndep X ↔ S.IsCentral X ∧ S.rk X = X.ncard := by rfl

@[simp, grind =] lemma isIndep_iff : S.IsIndep X ↔ S.IsCentral X ∧ S.rk X = X.ncard := by rfl

lemma empty_isIndep (S : SetSemimatroid α) : S.IsIndep ∅ := ⟨S.empty_central, by simp⟩

/-- A subset `X` is *dependent* in `S` if `X` is central and `S.rk X < X.ncard`. -/
def IsDep (S : SetSemimatroid α) (X : Set α) : Prop := S.IsCentral X ∧ S.rk X < X.ncard

lemma isDep_def : S.IsDep X ↔ S.IsCentral X ∧ S.rk X < X.ncard := by rfl

@[simp, grind =] lemma isDep_iff : S.IsDep X ↔ S.IsCentral X ∧ S.rk X < X.ncard := by rfl

/-- A *basis* of `S` is a maximal independent subset of `S`. -/
def IsBasis (S : SetSemimatroid α) (B : Set α) : Prop := Maximal S.IsIndep B

lemma isBasis_def : S.IsBasis B ↔ Maximal S.IsIndep B := by rfl

/-- A *circuit* of `S` is a minimal dependent subset of `S`. -/
def IsCircuit (S : SetSemimatroid α) (C : Set α) : Prop := Minimal S.IsDep C

lemma isCircuit_def : S.IsCircuit C ↔ Minimal S.IsDep C := by rfl

/-- An element `e` is a *loop* of `S` if `{e}` is a circuit of `S`. -/
def IsLoop (S : SetSemimatroid α) (e : α) : Prop := S.IsCircuit {e}

lemma isLoop_def : S.IsLoop e ↔ S.IsCircuit {e} := by rfl

@[simp, grind =] theorem isLoop_iff : S.IsLoop e ↔ S.IsCentral {e} ∧ S.rk {e} = 0 := by
  rw [isLoop_def, isCircuit_def, minimal_iff_forall_ssubset]
  refine ⟨fun ⟨hD, _⟩ ↦ ?_, fun ⟨hC, hrk⟩ ↦ ⟨isDep_iff.mpr ⟨hC, by simp [hrk]⟩, fun D hDs hD ↦ ?_⟩⟩
  · obtain ⟨hC, hlt⟩ := isDep_iff.mp hD; rw [ncard_singleton] at hlt; exact ⟨hC, by omega⟩
  · rw [ssubset_singleton_iff] at hDs; subst hDs; exact absurd (isDep_iff.mp hD).2 (by simp)

/-- An element `e` is a *bridge* of `S` if `{e}` is central and lies in every basis of `S`. -/
def IsBridge (S : SetSemimatroid α) (e : α) : Prop := S.IsCentral {e} ∧ ∀ ⦃B⦄, S.IsBasis B → e ∈ B

lemma isBridge_def : S.IsBridge e ↔ S.IsCentral {e} ∧ ∀ ⦃B⦄, S.IsBasis B → e ∈ B := by rfl

@[simp] lemma isBridge_iff : S.IsBridge e ↔ S.IsCentral {e} ∧ ∀ ⦃B⦄, S.IsBasis B → e ∈ B := by rfl

/-- A semimatroid is *loopless* if it has no loops. -/
def Loopless (S : SetSemimatroid α) : Prop := ∀ e, ¬ S.IsLoop e

lemma loopless_def : S.Loopless ↔ ∀ e, ¬ S.IsLoop e := by rfl

@[simp] lemma loopless_iff : S.Loopless ↔ ∀ e, ¬ S.IsLoop e := by rfl

/-- A semimatroid is *bridge-free* if it has no bridges. -/
def BridgeFree (S : SetSemimatroid α) : Prop := ∀ e, ¬ S.IsBridge e

lemma bridgeFree_def : S.BridgeFree ↔ ∀ e, ¬ S.IsBridge e := by rfl

@[simp] lemma bridgeFree_iff : S.BridgeFree ↔ ∀ e, ¬ S.IsBridge e := by rfl

/-- Subsets of independent sets in a semimatroid are independent. -/
theorem IsIndep.subset (hJ : S.IsIndep J) (hIJ : I ⊆ J) : S.IsIndep I := by
  obtain ⟨hJC, _⟩ := isIndep_iff.mp hJ; have hIC := S.central_subset hJC hIJ
  have := S.rk_le_ncard hIC; have := S.rk_le_add_ncard_sdiff hJC hIJ
  have := ncard_sdiff_add_ncard_of_subset hIJ (S.central_finite hJC)
  exact isIndep_iff.mpr ⟨hIC, by omega⟩

private lemma IsIndep.aug (hI : S.IsIndep I) (hJ : S.IsIndep J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J \ I, S.IsIndep (insert e I) := by
  obtain ⟨hIC, hIrk⟩ := isIndep_iff.mp hI; obtain ⟨hJC, _⟩ := isIndep_iff.mp hJ
  obtain ⟨e, he, heC, herk⟩ := S.exists_central_insert_rk_eq_add_one hIC hJC (by omega)
  exact ⟨e, he, isIndep_iff.mpr
    ⟨heC, by rw [herk, hIrk, ncard_insert_of_notMem he.2 (S.central_finite hIC)]⟩⟩

/-- Associated finite matroid `S.toMatroid` on `S.E` with independent sets `S.IsIndep`. -/
noncomputable def toMatroid (S : SetSemimatroid α) : Matroid α :=
  (IndepMatroid.ofFinite S.ground_finite S.IsIndep S.empty_isIndep (fun _ _ hJ hIJ ↦ hJ.subset hIJ)
    (fun _ _ hI hJ hlt ↦ let ⟨e, he, hind⟩ := hI.aug hJ hlt; ⟨e, he.1, he.2, hind⟩)
    (fun _ hI ↦ S.central_subset_ground (isIndep_iff.mp hI).1)).matroid

@[simp, grind =] theorem toMatroid_ground (S : SetSemimatroid α) : S.toMatroid.E = S.E := by rfl

/-- Finiteness of the associated matroid `S.toMatroid`. -/
instance instFiniteToMatroid (S : SetSemimatroid α) : S.toMatroid.Finite := ⟨S.ground_finite⟩

@[simp, grind =] theorem toMatroid_indep_iff : S.toMatroid.Indep I ↔ S.IsIndep I := by rfl

private lemma toMatroid_isBase_iff : S.toMatroid.IsBase B ↔ S.IsBasis B := by
  rw [isBase_iff_maximal_indep, isBasis_def]; rfl

/-- Every central set `X` contains an independent subset `I ⊆ X` of cardinality `S.rk X`. -/
theorem exists_isBasis_subset_of_central (hX : S.IsCentral X) :
    ∃ I ⊆ X, S.IsIndep I ∧ I.ncard = S.rk X := by
  obtain ⟨I, hI⟩ := S.toMatroid.exists_isBasis X (S.central_subset_ground hX)
  have hInd := toMatroid_indep_iff.mp hI.indep; obtain ⟨hIC, hIrk⟩ := isIndep_iff.mp hInd
  refine ⟨I, hI.subset, hInd, le_antisymm (hIrk ▸ S.rk_mono hIC hX hI.subset) ?_⟩; by_contra! hlt
  obtain ⟨e, he, heC, herk⟩ := S.exists_central_insert_rk_eq_add_one hIC hX (hIrk.symm ▸ hlt)
  exact he.2 (hI.mem_of_insert_indep he.1 (toMatroid_indep_iff.mpr (isIndep_iff.mpr
    ⟨heC, by rw [herk, hIrk, ncard_insert_of_notMem he.2 (S.central_finite hIC)]⟩)))

/-- Subset rank of `S.toMatroid` as supremum of `S.rk` over central subsets of `X`. -/
theorem toMatroid_rk_eq (S : SetSemimatroid α) (X : Set α) :
    S.toMatroid.rk X = sSup (S.rk '' {Y | Y ⊆ X ∧ S.IsCentral Y}) := by
  obtain ⟨I, hI⟩ := S.toMatroid.exists_isBasis (X ∩ S.E)
  obtain ⟨hIC, hIrk⟩ := isIndep_iff.mp (toMatroid_indep_iff.mp hI.indep)
  have hrkI : S.toMatroid.rk X = S.rk I := by
    rw [← rk_inter_ground, toMatroid_ground, hI.rk_eq_ncard, ← hIrk]
  have hG : IsGreatest (S.rk '' {Y | Y ⊆ X ∧ S.IsCentral Y}) (S.toMatroid.rk X) :=
    ⟨⟨I, ⟨hI.subset.trans inter_subset_left, hIC⟩, hrkI.symm⟩,
      fun _ ⟨Y, ⟨hYX, hYC⟩, hYeq⟩ ↦ by
        obtain ⟨J, hJY, hJind, hJcard⟩ := S.exists_isBasis_subset_of_central hYC
        rw [← hYeq, ← hJcard, ← (toMatroid_indep_iff.mpr hJind).rk_eq_ncard]
        exact S.toMatroid.rk_mono (hJY.trans hYX)⟩
  exact hG.csSup_eq.symm

/-- On central subsets `X`, `S.toMatroid.rk X` agrees with `S.rk X`. -/
theorem toMatroid_rk_of_central (hX : S.IsCentral X) : S.toMatroid.rk X = S.rk X := by
  rw [toMatroid_rk_eq]; exact IsGreatest.csSup_eq
    ⟨⟨X, ⟨Subset.rfl, hX⟩, rfl⟩, fun _ ⟨_, ⟨hYX, hYC⟩, hYeq⟩ ↦ hYeq ▸ S.rk_mono hYC hX hYX⟩

@[simp] theorem toMatroid_rank (S : SetSemimatroid α) : S.toMatroid.rank = S.rank := by
  rw [← rk_ground, toMatroid_ground, toMatroid_rk_eq, rank_def]; congr 1; ext k
  simp only [mem_image, mem_ofPred]; exact exists_congr fun _ ↦ and_congr_left fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨S.central_subset_ground h, h⟩⟩

/-- Every basis of `S` has cardinality `S.rank`. -/
theorem IsBasis.ncard_eq_rank (hB : S.IsBasis B) : B.ncard = S.rank :=
  (toMatroid_isBase_iff.mpr hB).ncard_eq_rank.trans S.toMatroid_rank

/-- Every independent subset extends to a basis of `S`. -/
theorem IsIndep.exists_isBasis_superset (hI : S.IsIndep I) : ∃ B, S.IsBasis B ∧ I ⊆ B :=
  let ⟨B, hB, hIB⟩ := (toMatroid_indep_iff.mpr hI).exists_isBase_superset
  ⟨B, toMatroid_isBase_iff.mp hB, hIB⟩

/-- Every semimatroid admits at least one basis. -/
theorem exists_isBasis (S : SetSemimatroid α) : ∃ B, S.IsBasis B :=
  let ⟨B, hB⟩ := S.toMatroid.exists_isBase; ⟨B, toMatroid_isBase_iff.mp hB⟩

private lemma isDep_iff_not_isIndep (hX : S.IsCentral X) : S.IsDep X ↔ ¬ S.IsIndep X := by
  rw [isDep_iff, isIndep_iff, and_iff_right hX, and_iff_right hX]
  exact lt_iff_le_and_ne.trans (and_iff_right (S.rk_le_ncard hX))

/-- Circuits of `S` are precisely the central circuits of `S.toMatroid`. -/
theorem isCircuit_iff_toMatroid_isCircuit_and_central :
    S.IsCircuit C ↔ S.toMatroid.IsCircuit C ∧ S.IsCentral C := by
  refine ⟨fun hC ↦ ?_, fun ⟨hCM, hCC⟩ ↦ ?_⟩
  · have hCm := isCircuit_def.mp hC; have hCC := (isDep_iff.mp hCm.1).1
    rw [and_iff_left hCC, isCircuit_iff_minimal_not_indep (S.central_subset_ground hCC)]
    exact ⟨mt toMatroid_indep_iff.mp ((isDep_iff_not_isIndep hCC).mp hCm.1), fun D hD hDC ↦
      hCm.2 ((isDep_iff_not_isIndep (S.central_subset hCC hDC)).mpr
        (mt toMatroid_indep_iff.mpr hD)) hDC⟩
  · rw [isCircuit_iff_minimal_not_indep (S.central_subset_ground hCC)] at hCM
    exact isCircuit_def.mpr ⟨(isDep_iff_not_isIndep hCC).mpr (mt toMatroid_indep_iff.mpr hCM.1),
      fun D hD hDC ↦ hCM.2
        (mt toMatroid_indep_iff.mp ((isDep_iff_not_isIndep (isDep_iff.mp hD).1).mp hD)) hDC⟩

/-- Every circuit of `S` is a circuit of `S.toMatroid`. -/
theorem IsCircuit.toMatroid_isCircuit (hC : S.IsCircuit C) : S.toMatroid.IsCircuit C :=
  (isCircuit_iff_toMatroid_isCircuit_and_central.mp hC).1

/-- A central set fails to be independent iff it contains a circuit. -/
theorem not_isIndep_iff_exists_isCircuit_subset (hX : S.IsCentral X) :
    ¬ S.IsIndep X ↔ ∃ C ⊆ X, S.IsCircuit C := by
  rw [← toMatroid_indep_iff, not_indep_iff (S.central_subset_ground hX)]
  refine ⟨fun hD ↦ ?_, fun ⟨C, hCX, hC⟩ ↦ hC.toMatroid_isCircuit.dep.superset hCX
    (S.central_subset_ground hX)⟩; obtain ⟨C, hCX, hCM⟩ := hD.exists_isCircuit_subset
  exact ⟨C, hCX, isCircuit_iff_toMatroid_isCircuit_and_central.mpr ⟨hCM, S.central_subset hX hCX⟩⟩

/-- `S.toMatroid` is loopless iff `S` is loopless and every ground singleton is central. -/
theorem toMatroid_loopless_iff :
    S.toMatroid.Loopless ↔ S.Loopless ∧ ∀ e ∈ S.E, S.IsCentral {e} := by
  rw [loopless_iff_forall_isNonloop, loopless_iff]; refine ⟨fun h ↦ ⟨fun e he ↦ ?_, fun e heE ↦
    (isIndep_iff.mp (toMatroid_indep_iff.mp (h e heE).indep)).1⟩, fun ⟨hl, hc⟩ e heE ↦ ?_⟩
  · obtain ⟨heC, herk⟩ := isLoop_iff.mp he; obtain ⟨_, hind⟩ := isIndep_iff.mp
      (toMatroid_indep_iff.mp (h e (S.central_subset_ground heC rfl)).indep)
    rw [herk, ncard_singleton] at hind; omega
  · rw [← indep_singleton, toMatroid_indep_iff, isIndep_iff, ncard_singleton]
    have heC := hc e heE; have hle := S.rk_le_ncard heC; rw [ncard_singleton] at hle
    exact ⟨heC, by have : S.rk {e} ≠ 0 := fun h0 ↦ hl e (isLoop_iff.mpr ⟨heC, h0⟩); omega⟩

/-! ### 3. Closure Operator and Flat Poset -/

/-- Closure `S.closure X` of `X` (`∅` when `X` is non-central). -/
noncomputable def closure (S : SetSemimatroid α) (X : Set α) : Set α := by
  classical exact if S.IsCentral X then
    {y ∈ S.E | S.IsCentral (insert y X) ∧ S.rk (insert y X) = S.rk X} else ∅

@[simp] theorem mem_closure_iff (hX : S.IsCentral X) :
    x ∈ S.closure X ↔ S.IsCentral (insert x X) ∧ S.rk (insert x X) = S.rk X := by
  classical dsimp [closure]; simp only [hX, ↓reduceIte, mem_ofPred]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨S.central_subset_ground h.1 (mem_insert x X), h⟩⟩

/-- Every central subset `X` lies in `S.closure X`. -/
theorem subset_closure (hX : S.IsCentral X) : X ⊆ S.closure X := fun x hx ↦ by
  rw [mem_closure_iff hX, insert_eq_of_mem hx]; exact ⟨hX, rfl⟩

private lemma closure_central_and_rk (hX : S.IsCentral X) :
    S.IsCentral (S.closure X) ∧ S.rk (S.closure X) = S.rk X := by
  have hclE : S.closure X ⊆ S.E := fun y hy ↦
    S.central_subset_ground ((S.mem_closure_iff hX).mp hy).1 (mem_insert y X)
  suffices ∀ T ⊆ S.closure X \ X, S.IsCentral (X ∪ T) ∧ S.rk (X ∪ T) = S.rk X by
    simpa [union_sdiff_cancel (S.subset_closure hX)] using this (S.closure X \ X) Subset.rfl
  intro T hT; induction T, ((S.ground_finite.subset hclE).sdiff.subset hT) using
      Set.Finite.induction_on with
  | empty => simp [hX]
  | @insert a s _ _ ih =>
    obtain ⟨hsC, hsrk⟩ := ih ((subset_insert a s).trans hT)
    obtain ⟨haC, hark⟩ := (S.mem_closure_iff hX).mp (hT (mem_insert a s)).1
    have hinterC := S.central_subset haC (inter_subset_left (t := X ∪ s))
    have hinter_rk : S.rk (insert a X ∩ (X ∪ s)) = S.rk X :=
      le_antisymm ((S.rk_mono hinterC haC inter_subset_left).trans hark.le)
        (S.rk_mono hX hinterC (subset_inter (subset_insert a X) subset_union_left))
    have hun : insert a X ∪ (X ∪ s) = X ∪ insert a s := by ext; simp; tauto
    have hunC := hun ▸ S.central_union_of_rk_eq_inter haC hsC (hark.trans hinter_rk.symm)
    have hsub := S.rk_submod haC hsC (hun.symm ▸ hunC); rw [hun, hinter_rk, hark, hsrk] at hsub
    have := S.rk_mono hX hunC subset_union_left; exact ⟨hunC, by omega⟩

/-- The closure of a central set is central. -/
theorem closure_central (hX : S.IsCentral X) : S.IsCentral (S.closure X) :=
  (S.closure_central_and_rk hX).1

@[simp] theorem rk_closure (hX : S.IsCentral X) : S.rk (S.closure X) = S.rk X :=
  (S.closure_central_and_rk hX).2

/-- Maximality of `S.closure X` among central supersets of `X` of rank `S.rk X`. -/
theorem subset_closure_of_rk_eq (hZ : S.IsCentral Z) (hXZ : X ⊆ Z) (hrk : S.rk Z = S.rk X) :
    Z ⊆ S.closure X := fun z hz ↦ by
  have hzC := S.central_subset hZ (insert_subset hz hXZ); have hX := S.central_subset hZ hXZ
  exact (S.mem_closure_iff hX).mpr ⟨hzC, le_antisymm
    ((S.rk_mono hzC hZ (insert_subset hz hXZ)).trans hrk.le)
    (S.rk_mono hX hzC (subset_insert z X))⟩

@[simp] theorem closure_idem (hX : S.IsCentral X) : S.closure (S.closure X) = S.closure X := by
  have hcl := S.closure_central hX; exact Subset.antisymm
    (subset_closure_of_rk_eq (S.closure_central hcl) ((S.subset_closure hX).trans
      (S.subset_closure hcl)) ((S.rk_closure hcl).trans (S.rk_closure hX))) (S.subset_closure hcl)

/-- Monotonicity of closure across central subsets `X ⊆ Y`. -/
theorem closure_mono (hX : S.IsCentral X) (hY : S.IsCentral Y) (hXY : X ⊆ Y) :
    S.closure X ⊆ S.closure Y := by
  have hclX := S.closure_central hX
  have hinterC := S.central_subset hclX (inter_subset_left (t := Y))
  have hinter_rk : S.rk (S.closure X ∩ Y) = S.rk X :=
    le_antisymm ((S.rk_mono hinterC hclX inter_subset_left).trans (S.rk_closure hX).le)
      (S.rk_mono hX hinterC (subset_inter (S.subset_closure hX) hXY))
  have hunionC := S.central_union_of_rk_eq_inter hclX hY ((S.rk_closure hX).trans hinter_rk.symm)
  have hsub := S.rk_submod hclX hY hunionC; rw [hinter_rk, S.rk_closure hX] at hsub
  exact subset_union_left.trans (subset_closure_of_rk_eq (X := Y) hunionC subset_union_right
    (le_antisymm (by omega) (S.rk_mono hY hunionC subset_union_right)))

/-- A subset `F` is a *flat* of `S` if `F` is central and `S.closure F = F`. -/
def IsFlat (S : SetSemimatroid α) (F : Set α) : Prop := S.IsCentral F ∧ S.closure F = F

lemma isFlat_def : S.IsFlat F ↔ S.IsCentral F ∧ S.closure F = F := by rfl

@[simp, grind =] lemma isFlat_iff : S.IsFlat F ↔ S.IsCentral F ∧ S.closure F = F := by rfl

/-- For every central subset `X`, `S.closure X` is a flat of `S`. -/
theorem isFlat_closure (hX : S.IsCentral X) : S.IsFlat (S.closure X) :=
  isFlat_iff.mpr ⟨S.closure_central hX, S.closure_idem hX⟩

/-- `∅` is a flat of `S` iff `S` is loopless. -/
theorem isFlat_empty_iff_loopless : S.IsFlat ∅ ↔ S.Loopless := by
  rw [isFlat_iff, and_iff_right S.empty_central, eq_empty_iff_forall_notMem, loopless_iff]
  exact forall_congr' fun e ↦ not_congr
    (by rw [S.mem_closure_iff S.empty_central, insert_empty_eq, S.rk_empty, isLoop_iff])

/-- Bundled flat of a semimatroid `S`: a central subset fixed by `S.closure`. -/
structure Flat (S : SetSemimatroid α) where
  /-- Underlying central closed subset of `S.E`. -/
  carrier : Set α
  /-- Proof that `carrier` is a flat of `S`. -/
  isFlat : S.IsFlat carrier
namespace Flat
/-- `SetLike` instance viewing `S.Flat` as subsets of `α`. -/
instance instSetLike : SetLike S.Flat α :=
  { coe := Flat.carrier, coe_injective := fun F₁ F₂ h ↦ by cases F₁; cases F₂; congr }

@[ext] theorem ext {F₁ F₂ : S.Flat} (h : ∀ e, e ∈ F₁ ↔ e ∈ F₂) : F₁ = F₂ := SetLike.ext h

@[simp, norm_cast] lemma coe_mk (F : Set α) (hF : S.IsFlat F) : ↑(⟨F, hF⟩ : S.Flat) = F := rfl

lemma coe_isFlat (F : S.Flat) : S.IsFlat (F : Set α) := F.isFlat

lemma coe_central (F : S.Flat) : S.IsCentral (F : Set α) := (isFlat_iff.mp F.isFlat).1

@[simp] lemma closure_coe (F : S.Flat) : S.closure (F : Set α) = F := (isFlat_iff.mp F.isFlat).2

/-- Partial order on `S.Flat` induced by set inclusion. -/
instance instPartialOrder : PartialOrder S.Flat := .ofSetLike S.Flat

lemma le_iff_subset {F₁ F₂ : S.Flat} : F₁ ≤ F₂ ↔ (F₁ : Set α) ⊆ F₂ := Iff.rfl

/-- Bottom flat `⊥ = S.closure ∅` of `S.Flat`. -/
noncomputable instance instOrderBot : OrderBot S.Flat where
  bot := ⟨S.closure ∅, S.isFlat_closure S.empty_central⟩; bot_le F := le_iff_subset.mpr
    (F.closure_coe ▸ S.closure_mono S.empty_central F.coe_central (empty_subset _))

@[simp, norm_cast] lemma coe_bot (S : SetSemimatroid α) : ↑(⊥ : S.Flat) = S.closure ∅ := by rfl

/-- When `S` is loopless, `(⊥ : S.Flat)` coerces to `∅`. -/
theorem coe_bot_eq_empty_of_loopless (h : S.Loopless) : ((⊥ : S.Flat) : Set α) = ∅ :=
  (isFlat_iff.mp (S.isFlat_empty_iff_loopless.mpr h)).2

/-- Finiteness of `S.Flat`. -/
instance instFinite : Finite S.Flat :=
  let _ : Finite {X : Set α | S.IsCentral X} := S.central_setOf_finite.to_subtype
  Finite.of_injective (fun F : S.Flat ↦ (⟨(F : Set α), F.coe_central⟩ :
    {X : Set α | S.IsCentral X})) fun _ _ h ↦ SetLike.coe_injective (congrArg Subtype.val h)

/-- Local finiteness of `S.Flat`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder S.Flat :=
  LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

/-- Bundled flat generated by a central subset `X`. -/
noncomputable def ofClosure (S : SetSemimatroid α) (X : Set α) (hX : S.IsCentral X) : S.Flat :=
  ⟨S.closure X, S.isFlat_closure hX⟩

@[simp, norm_cast] lemma coe_ofClosure (hX : S.IsCentral X) : ↑(ofClosure S X hX) = S.closure X :=
  by rfl

/-- Galois insertion characterization of `Flat.ofClosure`. -/
theorem subset_coe_iff_ofClosure_le (hX : S.IsCentral X) (F : S.Flat) :
    X ⊆ F ↔ ofClosure S X hX ≤ F := by rw [le_iff_subset, coe_ofClosure]; exact
  ⟨fun h ↦ F.closure_coe ▸ S.closure_mono hX F.coe_central h, (S.subset_closure hX).trans⟩

@[simp] lemma ofClosure_le_iff (hX : S.IsCentral X) {F : S.Flat} :
    ofClosure S X hX ≤ F ↔ X ⊆ F := (subset_coe_iff_ofClosure_le hX F).symm

/-- Equality of `S.closure X` with a flat `F` iff `Flat.ofClosure S X hX = F`. -/
theorem closure_eq_coe_iff_ofClosure_eq (hX : S.IsCentral X) (F : S.Flat) :
    S.closure X = (F : Set α) ↔ ofClosure S X hX = F := by
  rw [← coe_ofClosure hX, SetLike.coe_set_eq]
end Flat
/-! ### 4. Deletion, Restriction, and Contraction Minors -/
private noncomputable def restrictToSubset (S : SetSemimatroid α) (U : Set α) (hU : U ⊆ S.E) :
    SetSemimatroid α :=
  mk' U (fun Y ↦ Y ⊆ U ∧ S.IsCentral Y) S.rk (S.ground_finite.subset hU)
    ⟨empty_subset U, S.empty_central⟩ (fun _ h ↦ h.1)
    (fun _ _ hY hZY ↦ ⟨hZY.trans hY.1, S.central_subset hY.2 hZY⟩) (fun _ hY ↦ S.rk_le_ncard hY.2)
    (fun _ _ h₁ h₂ h12 ↦ S.rk_mono h₁.2 h₂.2 h12)
    (fun _ _ h₁ h₂ h12 ↦ S.rk_submod h₁.2 h₂.2 h12.2)
    (fun _ _ h₁ h₂ hrk ↦ ⟨union_subset h₁.1 h₂.1, S.central_union_of_rk_eq_inter h₁.2 h₂.2 hrk⟩)
    fun _ _ h₁ h₂ hlt ↦ let ⟨a, ha, haC⟩ := S.exists_central_insert_of_rk_lt h₁.2 h₂.2 hlt
      ⟨a, ha, insert_subset (h₂.1 ha.1) h₁.1, haC⟩

/-- Deletion minor `S.delete D` on ground set `S.E \ D`. -/
noncomputable def delete (S : SetSemimatroid α) (D : Set α) : SetSemimatroid α :=
  S.restrictToSubset (S.E \ D) sdiff_subset

@[simp] lemma delete_ground (S : SetSemimatroid α) (D : Set α) : (S.delete D).E = S.E \ D := by
  classical rfl

@[simp] lemma delete_isCentral_iff : (S.delete D).IsCentral X ↔ X ⊆ S.E \ D ∧ S.IsCentral X := by
  classical rfl

/-- Rank of a central subset in `S.delete D` agrees with `S.rk`. -/
theorem delete_rk_of_central (hX : (S.delete D).IsCentral X) : (S.delete D).rk X = S.rk X := by
  dsimp [delete, restrictToSubset]; exact mk'_rk hX

private lemma delete_toMatroid (S : SetSemimatroid α) (D : Set α) :
    (S.delete D).toMatroid = S.toMatroid ＼ D := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  rw [toMatroid_indep_iff, delete_indep_iff, toMatroid_indep_iff, isIndep_iff, isIndep_iff,
    delete_isCentral_iff]; rw [toMatroid_ground, delete_ground] at hIE
  exact ⟨fun ⟨⟨_, hIC⟩, hrk⟩ ↦ ⟨⟨hIC, (delete_rk_of_central ⟨hIE, hIC⟩).symm.trans hrk⟩,
    disjoint_sdiff_left.mono_left hIE⟩, fun ⟨⟨hIC, hrk⟩, _⟩ ↦
    ⟨⟨hIE, hIC⟩, (delete_rk_of_central ⟨hIE, hIC⟩).trans hrk⟩⟩

private lemma toMatroid_isColoop_iff : S.toMatroid.IsColoop e ↔ S.IsBridge e := by
  rw [isColoop_iff_forall_mem_isBase, isBridge_iff]
  refine ⟨fun h ↦ ⟨?_, fun B hB ↦ h (toMatroid_isBase_iff.mpr hB)⟩,
    fun h B hB ↦ h.2 (toMatroid_isBase_iff.mp hB)⟩; obtain ⟨B, hB⟩ := S.toMatroid.exists_isBase
  exact S.central_subset (isIndep_iff.mp (toMatroid_indep_iff.mp hB.indep)).1
    (singleton_subset_iff.mpr (h hB))

/-- Inserting a loop into any central subset `Y` preserves centrality. -/
theorem IsLoop.central_insert (he : S.IsLoop e) (hY : S.IsCentral Y) :
    S.IsCentral (insert e Y) := by
  obtain ⟨heC, herk⟩ := isLoop_iff.mp he
  have hInt := S.central_subset heC (inter_subset_left (t := Y))
  have hInt_rk := Nat.eq_zero_of_le_zero ((S.rk_mono hInt heC inter_subset_left).trans herk.le)
  simpa [singleton_union] using S.central_union_of_rk_eq_inter heC hY (herk.trans hInt_rk.symm)

/-- Inserting a loop into any central subset `Y` preserves rank. -/
theorem IsLoop.rk_insert (he : S.IsLoop e) (hY : S.IsCentral Y) : S.rk (insert e Y) = S.rk Y := by
  obtain ⟨heC, herk⟩ := isLoop_iff.mp he; have hinsC := he.central_insert hY
  have hsub := S.rk_submod heC hY (by simpa [singleton_union] using hinsC)
  have := S.rk_mono hY hinsC (subset_insert e Y); rw [singleton_union, herk] at hsub; omega

/-- If `e` is a bridge of `S`, then `1 ≤ S.rank`. -/
theorem IsBridge.one_le_rank (he : S.IsBridge e) : 1 ≤ S.rank := by
  have := (toMatroid_isColoop_iff.mpr he).deleteElem_rank_add_one_eq
  rw [toMatroid_rank] at this; omega

private lemma IsBridge.central_insert_and_rk (he : S.IsBridge e) (hY : (S.delete {e}).IsCentral Y) :
    S.IsCentral (insert e Y) ∧ S.rk (insert e Y) = S.rk Y + 1 := by
  rw [delete_isCentral_iff] at hY; have heY : e ∉ Y := fun h ↦ (hY.1 h).2 rfl
  obtain ⟨I, hIY, hI, hIcard⟩ := S.exists_isBasis_subset_of_central hY.2
  obtain ⟨B, hB, hIB⟩ := (toMatroid_indep_iff.mpr hI).exists_isBase_superset
  obtain ⟨hIC, hIrk⟩ := isIndep_iff.mp hI
  obtain ⟨heIC, heIrk⟩ := isIndep_iff.mp (toMatroid_indep_iff.mp (hB.indep.subset
    (insert_subset ((isBridge_iff.mp he).2 (toMatroid_isBase_iff.mp hB)) hIB)))
  have hinter : Y ∩ insert e I = I := by ext; simp; grind
  have hinsC : S.IsCentral (insert e Y) :=
    (show Y ∪ insert e I = insert e Y by rw [union_insert, union_eq_self_of_subset_right hIY]) ▸
      S.central_union_of_rk_eq_inter hY.2 heIC (by rw [hinter, hIrk, hIcard])
  have hge := S.rk_mono heIC hinsC (insert_subset_insert hIY)
  rw [heIrk, ncard_insert_of_notMem (fun h ↦ heY (hIY h)) (S.central_finite hIC), hIcard] at hge
  have := S.rk_insert_le hinsC; exact ⟨hinsC, by omega⟩

/-- Inserting a bridge `e` into a central set of `S.delete {e}` yields a central set of `S`. -/
theorem IsBridge.central_insert (he : S.IsBridge e) (hY : (S.delete {e}).IsCentral Y) :
    S.IsCentral (insert e Y) := (he.central_insert_and_rk hY).1

/-- Inserting a bridge `e` into a central set `Y` of `S.delete {e}` increases `S.rk Y` by `1`. -/
theorem IsBridge.rk_insert (he : S.IsBridge e) (hY : (S.delete {e}).IsCentral Y) :
    S.rk (insert e Y) = S.rk Y + 1 := (he.central_insert_and_rk hY).2

/-- Deleting a bridge decreases ambient rank by `1`. -/
theorem IsBridge.delete_singleton_rank (he : S.IsBridge e) : (S.delete {e}).rank = S.rank - 1 := by
  have h := (toMatroid_isColoop_iff.mpr he).deleteElem_rank_add_one_eq
  rw [← delete_toMatroid, toMatroid_rank, toMatroid_rank] at h; omega

/-- Deleting a non-bridge preserves ambient rank. -/
theorem delete_singleton_rank_of_not_isBridge (he : ¬ S.IsBridge e) :
    (S.delete {e}).rank = S.rank := by rw [← toMatroid_rank, delete_toMatroid,
      deleteElem_rank_eq_of_not_isColoop (mt toMatroid_isColoop_iff.mp he), toMatroid_rank]

/-- Restriction minor `S.restrict X hX` on a central subset `X`. -/
noncomputable def restrict (S : SetSemimatroid α) (X : Set α) (hX : S.IsCentral X) :
    SetSemimatroid α := S.restrictToSubset X (S.central_subset_ground hX)

@[simp] lemma restrict_ground (hX : S.IsCentral X) : (S.restrict X hX).E = X := by classical rfl

@[simp] lemma restrict_isCentral_iff (hX : S.IsCentral X) :
    (S.restrict X hX).IsCentral Y ↔ Y ⊆ X ∧ S.IsCentral Y := by classical rfl

/-- Rank of a central subset in `S.restrict X hX` agrees with `S.rk`. -/
theorem restrict_rk_of_central (hX : S.IsCentral X) (hY : (S.restrict X hX).IsCentral Y) :
    (S.restrict X hX).rk Y = S.rk Y := by dsimp [restrict, restrictToSubset]; exact mk'_rk hY

/-- Restricting `S` to a central set `X` equals deleting `S.E \ X`. -/
theorem restrict_eq_delete_sdiff (hX : S.IsCentral X) : S.restrict X hX = S.delete (S.E \ X) := by
  have hs : S.E \ (S.E \ X) = X := by
    rw [sdiff_sdiff_right_self, inter_eq_self_of_subset_right (S.central_subset_ground hX)]
  refine SetSemimatroid.ext (by rw [restrict_ground, delete_ground, hs]) (fun Y ↦ ?_) fun Y hY ↦ ?_
  · rw [restrict_isCentral_iff, delete_isCentral_iff, hs]
  · rw [restrict_rk_of_central hX hY,
      delete_rk_of_central (by rwa [delete_isCentral_iff, hs, ← restrict_isCentral_iff hX])]

@[simp] theorem restrict_rank (hX : S.IsCentral X) : (S.restrict X hX).rank = S.rk X := by
  obtain ⟨Y, hY, hYrk⟩ := (S.restrict X hX).exists_central_rk_eq_rank
  have hY' := (restrict_isCentral_iff hX).mp hY
  have hXc : (S.restrict X hX).IsCentral X := (restrict_isCentral_iff hX).mpr ⟨Subset.rfl, hX⟩
  exact le_antisymm (by rw [← hYrk, restrict_rk_of_central hX hY]; exact S.rk_mono hY'.2 hX hY'.1)
    (by rw [← restrict_rk_of_central hX hXc]; exact (S.restrict X hX).rk_le_rank hXc)

/-- Contraction minor `S.contract X hX` by a central subset `X`. -/
noncomputable def contract (S : SetSemimatroid α) (X : Set α) (hX : S.IsCentral X)
    : SetSemimatroid α :=
  mk' (S.E \ X) (fun Y ↦ Y ⊆ S.E \ X ∧ S.IsCentral (Y ∪ X)) (fun Y ↦ S.rk (Y ∪ X) - S.rk X)
    S.ground_finite.sdiff ⟨empty_subset _, by simpa using hX⟩ (fun _ h ↦ h.1)
    (fun _ _ hY hZY ↦ ⟨hZY.trans hY.1, S.central_subset hY.2 (union_subset_union_left X hZY)⟩)
    (fun Y hY ↦ by
      have hb := S.rk_le_add_ncard_sdiff hY.2 subset_union_right
      rw [union_sdiff_cancel_right (disjoint_sdiff_left.mono_left hY.1).inter_eq.subset] at hb
      omega)
    (fun _ _ h₁ h₂ h12 ↦
      Nat.sub_le_sub_right (S.rk_mono h₁.2 h₂.2 (union_subset_union_left X h12)) _)
    (fun Y₁ Y₂ h₁ h₂ h12 ↦ by
      have hI := inter_union_distrib_right Y₁ Y₂ X; have hU := union_union_distrib_right Y₁ Y₂ X
      have hIC : S.IsCentral ((Y₁ ∩ Y₂) ∪ X) := hI ▸ S.central_subset h₁.2 inter_subset_left
      have hsub := S.rk_submod h₁.2 h₂.2 (hU ▸ h12.2); rw [← hI, ← hU] at hsub
      have := S.rk_mono hX hIC subset_union_right; have := S.rk_mono hX h₁.2 subset_union_right
      have := S.rk_mono hX h₂.2 subset_union_right; have := S.rk_mono hX h12.2 subset_union_right
      omega) (fun Y₁ Y₂ h₁ h₂ hrk ↦ by
      have hI := inter_union_distrib_right Y₁ Y₂ X
      have hIC : S.IsCentral ((Y₁ ∩ Y₂) ∪ X) := hI ▸ S.central_subset h₁.2 inter_subset_left
      have := S.rk_mono hX hIC subset_union_right; have := S.rk_mono hX h₁.2 subset_union_right
      exact ⟨union_subset h₁.1 h₂.1, (union_union_distrib_right Y₁ Y₂ X).symm ▸
        S.central_union_of_rk_eq_inter h₁.2 h₂.2 (by rw [← hI]; omega)⟩) fun Y₁ Y₂ h₁ h₂ hlt ↦ by
      obtain ⟨a, ha, haC⟩ := S.exists_central_insert_of_rk_lt h₁.2 h₂.2 (by omega)
      have ha2 : a ∈ Y₂ := ha.1.elim id fun h ↦ (ha.2 (Or.inr h)).elim
      exact ⟨a, ⟨ha2, fun h ↦ ha.2 (Or.inl h)⟩, insert_subset (h₂.1 ha2) h₁.1,
        by rwa [insert_union]⟩

@[simp] lemma contract_ground (hX : S.IsCentral X) : (S.contract X hX).E = S.E \ X := by
  classical rfl

@[simp] lemma contract_isCentral_iff (hX : S.IsCentral X) :
    (S.contract X hX).IsCentral Y ↔ Y ⊆ S.E \ X ∧ S.IsCentral (Y ∪ X) := by classical rfl

/-- Rank of a central subset in `S.contract X hX` is `S.rk (Y ∪ X) - S.rk X`. -/
theorem contract_rk_of_central (hX : S.IsCentral X) (hY : (S.contract X hX).IsCentral Y) :
    (S.contract X hX).rk Y = S.rk (Y ∪ X) - S.rk X := mk'_rk hY

/-- Ambient rank of the contraction minor `S.contract X hX`. -/
@[simp] theorem contract_rank (hX : S.IsCentral X) : (S.contract X hX).rank = S.rank - S.rk X := by
  obtain ⟨Y, hY, hYrk⟩ := (S.contract X hX).exists_central_rk_eq_rank
  have := S.rk_le_rank ((contract_isCentral_iff hX).mp hY).2
  have hle : (S.contract X hX).rank ≤ S.rank - S.rk X := by
    rw [← hYrk, contract_rk_of_central hX hY]; omega
  obtain ⟨Z, hZ, hXZ, hZrk⟩ := S.exists_central_superset_rk_eq_rank hX
  have hZX : (S.contract X hX).IsCentral (Z \ X) := (contract_isCentral_iff hX).mpr
    ⟨sdiff_subset_sdiff_left (S.central_subset_ground hZ), by rwa [sdiff_union_of_subset hXZ]⟩
  have h := (S.contract X hX).rk_le_rank hZX
  rw [contract_rk_of_central hX hZX, sdiff_union_of_subset hXZ, hZrk] at h; omega

/-! ### 5. Pointed Matroid Lift -/

private noncomputable def pointedDelta (S : SetSemimatroid α) (T : Set (Option α)) : ℕ := by
  classical exact if none ∉ T ∧ S.IsCentral (Option.some ⁻¹' T) then 0 else 1

private noncomputable def pointedRk (S : SetSemimatroid α) (T : Set (Option α)) : ℕ :=
  S.toMatroid.rk (Option.some ⁻¹' T) + S.pointedDelta T

private lemma pointedDelta_eq_zero_iff {T : Set (Option α)} :
    S.pointedDelta T = 0 ↔ none ∉ T ∧ S.IsCentral (Option.some ⁻¹' T) := by
  classical simp [pointedDelta]

private lemma pointedDelta_le_one (S : SetSemimatroid α) (T : Set (Option α)) :
    S.pointedDelta T ≤ 1 := by classical dsimp [pointedDelta]; split_ifs <;> omega

private lemma pointedDelta_mono (S : SetSemimatroid α) {A B : Set (Option α)} (hAB : A ⊆ B) :
    S.pointedDelta A ≤ S.pointedDelta B := by
  by_cases hB : S.pointedDelta B = 0
  · obtain ⟨hnB, hcB⟩ := pointedDelta_eq_zero_iff.mp hB
    rw [hB, pointedDelta_eq_zero_iff.mpr ⟨fun h ↦ hnB (hAB h), S.central_subset hcB
      (preimage_mono hAB)⟩]
  · have := S.pointedDelta_le_one A; have := S.pointedDelta_le_one B; omega

private lemma pointedRk_eq_iff {A B : Set (Option α)} (hAB : A ⊆ B) :
    S.pointedRk B = S.pointedRk A ↔ S.toMatroid.rk (Option.some ⁻¹' B) =
      S.toMatroid.rk (Option.some ⁻¹' A) ∧ S.pointedDelta B = S.pointedDelta A := by
  have := S.toMatroid.rk_mono (preimage_mono (f := Option.some) hAB)
  have := S.pointedDelta_mono hAB; dsimp [pointedRk]; omega

private lemma isMatroidRankOn_of_local_submod {β : Type*} {E : Set β} (hE : E.Finite)
    {g : Set β → ℕ} (h0 : g ∅ = 0)
    (hins : ∀ U ⊆ E, ∀ u ∈ E, g U ≤ g (insert u U) ∧ g (insert u U) ≤ g U + 1)
    (hloc : ∀ U ⊆ E, ∀ a ∈ E, ∀ b ∈ E,
      g (insert a U) = g U → g (insert b U) = g U → g (insert a (insert b U)) = g U) :
    IsMatroidRankOn E g := by
  have h2 (U) (hU : U ⊆ E) (a) (ha : a ∈ E) (b) (hb : b ∈ E) :
      g (insert a (insert b U)) + g U ≤ g (insert a U) + g (insert b U) := by
    obtain ⟨_, _⟩ := hins U hU a ha; obtain ⟨_, _⟩ := hins U hU b hb
    have := (hins _ (insert_subset hb hU) a ha).2
    have := insert_comm a b U ▸ (hins _ (insert_subset ha hU) b hb).2
    by_cases hga : g (insert a U) = g U <;> by_cases hgb : g (insert b U) = g U
    · rw [hloc U hU a ha b hb hga hgb, hga, hgb]
    all_goals omega
  have hdim (A) (hAE : A ⊆ E) (B) (hBE : B ⊆ E) (hAB : A ⊆ B) (u) (hu : u ∈ E) :
      g (insert u B) + g A ≤ g B + g (insert u A) := by
    suffices ∀ D ⊆ B \ A, g (insert u (A ∪ D)) + g A ≤ g (A ∪ D) + g (insert u A) by
      simpa [union_sdiff_cancel hAB] using this (B \ A) Subset.rfl
    intro D hD; induction D, ((hE.subset hBE).sdiff.subset hD) using Set.Finite.induction_on with
    | empty => simp; omega
    | @insert b s _ _ ih =>
      have hs := (subset_insert b s).trans hD; have := ih hs
      have := h2 (A ∪ s) (union_subset hAE (hs.trans (sdiff_subset.trans hBE))) u hu b
        (hBE (hD (mem_insert b s)).1); rw [union_insert]; omega
  refine ⟨h0, hins, fun X hXE Y hYE ↦ ?_⟩
  suffices ∀ D ⊆ Y \ X, g (X ∩ Y) + g (X ∪ D) ≤ g X + g ((X ∩ Y) ∪ D) by
    have h := this (Y \ X) Subset.rfl
    rwa [union_sdiff_self, show (X ∩ Y) ∪ (Y \ X) = Y by rw [inter_comm, inter_union_sdiff]] at h
  intro D hD; induction D, ((hE.subset hYE).sdiff.subset hD) using Set.Finite.induction_on with
  | empty => simp; omega
  | @insert u s _ _ ih =>
    have hs := (subset_insert u s).trans hD; have hsE := hs.trans (sdiff_subset.trans hYE)
    have := ih hs; have := hdim ((X ∩ Y) ∪ s) (union_subset (inter_subset_left.trans hXE) hsE)
      (X ∪ s) (union_subset hXE hsE) (union_subset_union_left s inter_subset_left) u
      (hYE (hD (mem_insert u s)).1); rw [union_insert, union_insert]; omega

private lemma isMatroidRankOn_pointedRk (S : SetSemimatroid α) :
    IsMatroidRankOn (insert none (Option.some '' S.E)) S.pointedRk := by
  refine isMatroidRankOn_of_local_submod ((S.ground_finite.image Option.some).insert none)
    (by rw [pointedRk, pointedDelta_eq_zero_iff.mpr ⟨notMem_empty _, S.empty_central⟩]; simp) ?_ ?_
  · intro U _ u huE
    refine ⟨Nat.add_le_add (S.toMatroid.rk_mono (preimage_mono (subset_insert u U)))
      (S.pointedDelta_mono (subset_insert u U)), ?_⟩; rcases huE with rfl | ⟨e, _, rfl⟩
    · have hd1 := S.pointedDelta_le_one (insert none U); simp only [pointedRk,
        show Option.some ⁻¹' insert none U = Option.some ⁻¹' U by ext; simp]; omega
    · have hpre : Option.some ⁻¹' insert (some e) U = insert e (Option.some ⁻¹' U) := by
        ext x; simp [eq_comm]
      have := Matroid.rk_insert_le (S.toMatroid.isRkFinite_set (Option.some ⁻¹' U)) e
      have := S.pointedDelta_le_one (insert (some e) U); have := S.pointedDelta_le_one U
      by_cases hU0 : S.pointedDelta U = 0
      · by_cases hUe0 : S.pointedDelta (insert (some e) U) = 0
        · simp only [pointedRk, hpre, hU0, hUe0]; omega
        · obtain ⟨hnU, hUC⟩ := pointedDelta_eq_zero_iff.mp hU0
          have hnotC : ¬ S.IsCentral (insert e (Option.some ⁻¹' U)) := fun hC ↦ hUe0
            (pointedDelta_eq_zero_iff.mpr ⟨by simp [hnU], hpre ▸ hC⟩)
          have hrk_eq : S.toMatroid.rk (insert e (Option.some ⁻¹' U)) =
              S.toMatroid.rk (Option.some ⁻¹' U) := by
            refine le_antisymm ?_ (S.toMatroid.rk_mono (subset_insert e _))
            rw [toMatroid_rk_eq, toMatroid_rk_of_central hUC]
            refine csSup_le ⟨0, ∅, ⟨empty_subset _, S.empty_central⟩, S.rk_empty⟩ ?_
            rintro _ ⟨Y, ⟨hYsub, hYC⟩, rfl⟩; by_contra! hlt
            obtain ⟨a, ha, haC⟩ := S.exists_central_insert_of_rk_lt hUC hYC hlt
            exact hnotC (((hYsub ha.1).elim id fun haU ↦ (ha.2 haU).elim) ▸ haC)
          simp only [pointedRk, hpre, hrk_eq]; omega
      · simp only [pointedRk, hpre, show S.pointedDelta U = 1 by omega]; omega
  · intro U _ a _ b _ ha hb; obtain ⟨hrmA, hdA⟩ := (S.pointedRk_eq_iff (subset_insert a U)).mp ha
    obtain ⟨hrmB, hdB⟩ := (S.pointedRk_eq_iff (subset_insert b U)).mp hb
    have hAB : insert a (insert b U) = insert a U ∪ insert b U := by ext; simp; tauto
    have := S.toMatroid.rk_submod (Option.some ⁻¹' insert a U) (Option.some ⁻¹' insert b U)
    have := S.toMatroid.rk_mono (subset_inter (preimage_mono (f := Option.some)
      (subset_insert a U)) (preimage_mono (subset_insert b U)))
    have := S.toMatroid.rk_mono ((preimage_mono (f := Option.some) (subset_insert a U)).trans
      (subset_union_left (t := Option.some ⁻¹' insert b U)))
    refine (S.pointedRk_eq_iff ((subset_insert b U).trans (subset_insert a _))).mpr
      ⟨by rw [hAB, preimage_union]; omega, ?_⟩; by_cases hdU : S.pointedDelta U = 0
    · obtain ⟨hnA, hAC⟩ := pointedDelta_eq_zero_iff.mp (hdA.trans hdU)
      obtain ⟨hnB, hBC⟩ := pointedDelta_eq_zero_iff.mp (hdB.trans hdU)
      have hIntC := S.central_subset hAC (inter_subset_left (t := Option.some ⁻¹' insert b U))
      have hrkI : S.rk (Option.some ⁻¹' insert a U) =
          S.rk (Option.some ⁻¹' insert a U ∩ Option.some ⁻¹' insert b U) := by
        rw [← toMatroid_rk_of_central hAC, ← toMatroid_rk_of_central hIntC]
        have := S.toMatroid.rk_mono (inter_subset_left (s := Option.some ⁻¹' insert a U)
          (t := Option.some ⁻¹' insert b U)); omega
      exact hdU.symm ▸ pointedDelta_eq_zero_iff.mpr ⟨by rw [hAB]; exact fun h ↦ h.elim hnA hnB,
        by rw [hAB, preimage_union]; exact S.central_union_of_rk_eq_inter hAC hBC hrkI⟩
    · have := S.pointedDelta_le_one U; have := S.pointedDelta_le_one (insert a (insert b U))
      have := S.pointedDelta_mono ((subset_insert b U).trans (subset_insert a (insert b U))); omega

/-- Pointed matroid lift `S.pointedMatroid` on `insert none (Option.some '' S.E)`. -/
noncomputable def pointedMatroid (S : SetSemimatroid α) : Matroid (Option α) :=
  ofSubmodularRank ((S.ground_finite.image Option.some).insert none) S.pointedRk
    S.isMatroidRankOn_pointedRk

@[simp, grind =] theorem pointedMatroid_ground (S : SetSemimatroid α) :
    S.pointedMatroid.E = insert none (Option.some '' S.E) := by rfl

/-- Finiteness of the pointed matroid `S.pointedMatroid`. -/
instance instFinitePointedMatroid (S : SetSemimatroid α) : S.pointedMatroid.Finite :=
  ⟨(S.ground_finite.image Option.some).insert none⟩

/-- The basepoint `none` is not a loop of `S.pointedMatroid`. -/
theorem pointedMatroid_not_isLoop_none (S : SetSemimatroid α) : ¬ S.pointedMatroid.IsLoop none := by
  rw [← singleton_not_indep (by simp [pointedMatroid_ground]), not_not, pointedMatroid,
    ofSubmodularRank_indep_iff]; exact ⟨singleton_subset_iff.mpr (mem_insert none _), by classical
    simp [pointedRk, pointedDelta, show Option.some ⁻¹' ({none} : Set (Option α)) = ∅ by ext; simp]⟩

/-- Rank of `insert none (Option.some '' X)` in `S.pointedMatroid` for `X ⊆ S.E`. -/
theorem pointedMatroid_rk_insert_none (hXE : X ⊆ S.E) :
    S.pointedMatroid.rk (insert none (Option.some '' X)) = S.toMatroid.rk X + 1 := by
  rw [pointedMatroid, ofSubmodularRank_rk_eq (insert_subset_insert (image_mono hXE))]
  classical simp [pointedRk, pointedDelta,
    show Option.some ⁻¹' insert none (Option.some '' X) = X by ext; simp]

/-- Rank of `Option.some '' X` in `S.pointedMatroid` for central `X`. -/
theorem pointedMatroid_rk_some_of_central (hX : S.IsCentral X) :
    S.pointedMatroid.rk (Option.some '' X) = S.rk X := by
  rw [pointedMatroid, ofSubmodularRank_rk_eq
    ((image_mono (S.central_subset_ground hX)).trans (subset_insert none _))]
  classical simp [pointedRk, pointedDelta, preimage_image_eq X (Option.some_injective α), hX,
    toMatroid_rk_of_central hX]

/-- Rank of `Option.some '' X` in `S.pointedMatroid` for non-central `X ⊆ S.E`. -/
theorem pointedMatroid_rk_some_of_not_central (hXE : X ⊆ S.E) (hX : ¬ S.IsCentral X) :
    S.pointedMatroid.rk (Option.some '' X) = S.toMatroid.rk X + 1 := by
  rw [pointedMatroid, ofSubmodularRank_rk_eq ((image_mono hXE).trans (subset_insert none _))]
  classical simp [pointedRk, pointedDelta, preimage_image_eq X (Option.some_injective α), hX]

/-- Centrality characterization via avoidance of `none` in `S.pointedMatroid.closure`. -/
theorem isCentral_iff_not_mem_pointedMatroid_closure :
    S.IsCentral X ↔ X ⊆ S.E ∧ none ∉ S.pointedMatroid.closure (Option.some '' X) := by
  have hcl := mem_closure_iff_rk_insert_eq (S.pointedMatroid.isRkFinite_set (Option.some '' X))
    (by simp [pointedMatroid_ground] : none ∈ S.pointedMatroid.E)
  refine ⟨fun hX ↦ ⟨S.central_subset_ground hX, ?_⟩, fun ⟨hXE, hnot⟩ ↦ ?_⟩
  · rw [hcl, pointedMatroid_rk_insert_none (S.central_subset_ground hX),
      pointedMatroid_rk_some_of_central hX, toMatroid_rk_of_central hX]; omega
  · by_contra hnc; apply hnot
    rw [hcl, pointedMatroid_rk_insert_none hXE, pointedMatroid_rk_some_of_not_central hXE hnc]

@[simp] theorem pointedMatroid_rank (S : SetSemimatroid α) : S.pointedMatroid.rank =
  S.rank + 1 := by
  rw [← rk_ground, pointedMatroid_ground, pointedMatroid_rk_insert_none Subset.rfl,
    ← S.toMatroid_ground, rk_ground, toMatroid_rank]

/-- `S.pointedMatroid` is loopless iff `S` is loopless. -/
theorem pointedMatroid_loopless_iff : S.pointedMatroid.Loopless ↔ S.Loopless := by
  rw [loopless_iff_forall_not_isLoop, loopless_iff]; refine ⟨fun h e he ↦ ?_, fun h u huE huL ↦ ?_⟩
  · obtain ⟨heC, herk⟩ := isLoop_iff.mp he; have heE : some e ∈ S.pointedMatroid.E :=
      mem_insert_of_mem none ⟨e, S.central_subset_ground heC rfl, rfl⟩
    refine h (some e) heE ((singleton_not_indep heE).mp fun hind ↦ ?_); have h1 := hind.rk_eq_ncard
    rw [show ({some e} : Set (Option α)) = Option.some '' {e} by simp,
      pointedMatroid_rk_some_of_central heC, herk, ncard_image_of_injective _
      (Option.some_injective α), ncard_singleton] at h1; omega
  · rw [pointedMatroid_ground] at huE; rcases huE with rfl | ⟨e, heE, rfl⟩
    · exact S.pointedMatroid_not_isLoop_none huL
    · have hrk0 : S.pointedMatroid.rk (Option.some '' {e}) = 0 := by
        rw [image_singleton, rk_def, huL.eRk_eq]; rfl
      by_cases heC : S.IsCentral {e}
      · rw [pointedMatroid_rk_some_of_central heC] at hrk0; exact h e (isLoop_iff.mpr ⟨heC, hrk0⟩)
      · rw [pointedMatroid_rk_some_of_not_central (singleton_subset_iff.mpr heE) heC] at hrk0; omega

/-! ### 6. Tutte and Characteristic Polynomials and Non-Matroid Witness -/

/-- Tutte polynomial `T_S(x, y) ∈ ℤ[x, y]` of a semimatroid `S`, summed over central subsets. -/
noncomputable def tuttePoly (S : SetSemimatroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ᶠ X : {X : Set α // S.IsCentral X},
    (MvPolynomial.X 0 - 1) ^ (S.rank - S.rk X.1) * (MvPolynomial.X 1 - 1) ^ (X.1.ncard - S.rk X.1)

lemma tuttePoly_def (S : SetSemimatroid α) : S.tuttePoly = ∑ᶠ X : {X : Set α // S.IsCentral X},
    (MvPolynomial.X 0 - 1) ^ (S.rank - S.rk X.1) *
      (MvPolynomial.X 1 - 1) ^ (X.1.ncard - S.rk X.1) := by rfl

/-- Characteristic polynomial `χ_S(q) ∈ ℤ[q]` of a semimatroid `S`, summed over central subsets. -/
noncomputable def charPoly (S : SetSemimatroid α) : Polynomial ℤ :=
  ∑ᶠ X : {X : Set α // S.IsCentral X}, (-1) ^ X.1.ncard * Polynomial.X ^ (S.rank - S.rk X.1)

lemma charPoly_def (S : SetSemimatroid α) : S.charPoly = ∑ᶠ X : {X : Set α // S.IsCentral X},
    (-1 : Polynomial ℤ) ^ X.1.ncard * Polynomial.X ^ (S.rank - S.rk X.1) := by rfl

/-- Non-matroid semimatroid on `Bool` representing two parallel lines (`Set.univ` non-central). -/
noncomputable def parallelPair : SetSemimatroid Bool :=
  mk' Set.univ (· ≠ Set.univ) Set.ncard finite_univ empty_ne_univ (fun _ _ ↦ subset_univ _)
    (fun _ _ hY hXY h ↦ hY (univ_subset_iff.mp (h ▸ hXY))) (fun _ _ ↦ le_rfl)
    (fun _ Y _ _ hXY ↦ ncard_le_ncard hXY (toFinite Y))
    (fun X Y _ _ _ ↦ (ncard_inter_add_ncard_union X Y (toFinite X) (toFinite Y)).le)
    (fun X _ _ _ hrk ↦ by rwa [union_eq_self_of_subset_left
      (inter_eq_left.mp (eq_of_subset_of_ncard_le inter_subset_left hrk.le (toFinite X)))])
    fun X Y _ hY hlt ↦ by
      have := ncard_lt_ncard (ssubset_univ_iff.mpr hY) finite_univ
      have : (Set.univ : Set Bool).ncard = 2 := by simp
      obtain rfl : X = ∅ := (ncard_eq_zero (toFinite X)).mp (by omega)
      obtain ⟨e, rfl⟩ : ∃ e, Y = {e} := ncard_eq_one.mp (by omega)
      exact ⟨e, by simp, by simpa using hY⟩

@[simp] lemma parallelPair_ground : parallelPair.E = Set.univ := by classical rfl

@[simp] lemma parallelPair_isCentral_iff {X : Set Bool} :
    parallelPair.IsCentral X ↔ X ≠ Set.univ := by classical rfl

/-- The full ground set `Set.univ` is not central in `parallelPair`. -/
theorem parallelPair_not_isCentral_univ : ¬ parallelPair.IsCentral Set.univ := by simp

/-- `parallelPair` does not arise as `ofMatroid M` for any finite matroid `M : Matroid Bool`. -/
theorem parallelPair_ne_ofMatroid (M : Matroid Bool) [M.Finite] : parallelPair ≠ ofMatroid M := by
  intro h; have hE : M.E = Set.univ := by have := congrArg SetSemimatroid.E h; simpa using this.symm
  exact parallelPair_not_isCentral_univ (by rw [h, ofMatroid_isCentral_iff, hE])
end SetSemimatroid
end Matroid
