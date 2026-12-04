module

public import PaperLib.Combinatorics.IPSet.NormDivergent
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.CountablyGenerated
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Almost-`IP*`, Almost-`IP_0*`, Syndeticity, `IP`-Limits, and Hierarchy Separation Witnesses

This module builds on `PaperLib.Combinatorics.IPSet.NormDivergent` to develop almost-`IP*`
families modulo zero upper Banach density sets on `Fin d → ℤ`, `IP`-limits along the tail filter
of finite nonempty subsets of `ℕ`, and concrete separation witnesses across the `IP*` hierarchy:

1. **Almost-`IP*` and almost-`IP_0*` (`Set.IsAlmostIPStar`, `Set.IsAlmostIP0Star`)**: subsets
   `E : Set (Fin d → ℤ)` becoming norm-divergent `IP*` (resp. `IP_0*`) after adjoining a set `F`
   with `Dynamics.upperBanachDensityZN F = 0`, subadditivity of `Dynamics.upperBanachDensityZN`,
   binary and finite intersection closures, and the proper filters `Set.almostIPStarFilter` and
   `Set.almostIP0StarFilter` (`0 < d`).
2. **Syndeticity and positive upper Banach density**: unconditional proofs that every
   `Set.IsAddSyndeticSet` in `Fin d → ℤ` has positive `Dynamics.upperBanachDensityZN`, that
   `Set.IsAddSyndeticSet` persists after deleting a set of upper Banach density `0`, and that
   every `Set.IsNormDivIPStar`, `Set.IsIP0Star`, `Set.IsAlmostIPStar`, and `Set.IsAlmostIP0Star`
   subset of `Fin d → ℤ` (`0 < d`) is additively syndetic (`Set.IsAddSyndeticSet`) and has
   strictly positive upper Banach density.
3. **`IP`-limits (`Combinatorics.ipTailFilter`, `Combinatorics.HasIPLim`, `Combinatorics.ipLim`)**:
   the nontrivial, countably generated tail filter over nonempty `Finset ℕ`, metric `ε`--`k_ε` and
   `Finset.min'` characterizations, Hausdorff uniqueness (`Combinatorics.HasIPLim.unique`), and
   preservation by continuous maps (`Combinatorics.HasIPLim.comp_continuous`).
4. **Concrete separation witnesses on `Fin d → ℤ` (`0 < d`)**: `Set.evenFirstCoordSet` and
   `Set.oddFirstCoordSet` (separating `IsAddSyndeticSet` from `IsAlmostIPStar`), punctured
   `{0}ᶜ` (separating `IsIP0Star` from `IsIPStar`), `Set.twoPowTwoValComplZn` (separating
   `IsNormDivIPStar` from `IsIP0Star`), and `(Set.lacunaryPowFourIPSet d hd)ᶜ` (separating
   `IsAlmostIP0Star` / `IsAlmostIPStar` from `IsNormDivIPStar`).

## Main declarations

- `Set.IsAlmostIPStar`, `Set.IsAlmostIP0Star`, `Set.IsAlmostIPStar.inter`,
  `Set.IsAlmostIP0Star.inter`, `Set.almostIPStarFilter`, `Set.almostIP0StarFilter`.
- `Set.isAddSyndeticSet_iff_exists_finset_add_singleton_eq_univ`,
  `Set.IsAddSyndeticSet.upperBanachDensityZN_pos`,
  `Set.IsAddSyndeticSet.of_union_upperBanachDensityZN_eq_zero`,
  `Set.IsNormDivIPStar.isAddSyndeticSet`, `Set.IsIP0Star.isAddSyndeticSet`,
  `Set.IsAlmostIPStar.isAddSyndeticSet`, `Set.IsAlmostIP0Star.isAddSyndeticSet`,
  `Set.IsAlmostIPStar.upperBanachDensityZN_pos`, `Set.IsAlmostIP0Star.upperBanachDensityZN_pos`.
- `Combinatorics.ipTailFilter`, `Combinatorics.ipTailFilter_neBot`,
  `Combinatorics.ipTailFilter_isCountablyGenerated`, `Combinatorics.HasIPLim`,
  `Combinatorics.ipLim`, `Combinatorics.hasIPLim_iff_dist`, `Combinatorics.hasIPLim_iff_min'`,
  `Combinatorics.HasIPLim.unique`, `Combinatorics.HasIPLim.comp_continuous`.
- `Set.evenFirstCoordSet`, `Set.oddFirstCoordSet`, `Set.twoPowTwoValComplZn`,
  `Set.lacunaryPowFourIPSet`, `Set.exists_isIP0Star_not_isIPStar`,
  `Set.isNormDivIPStar_and_not_isIP0Star_twoPowTwoValComplZn`,
  `Set.isAlmostIP0Star_and_not_isNormDivIPStar_compl_lacunaryPowFourIPSet`.
-/

@[expose] public section

open Filter Topology
open scoped Finset Pointwise

section AlmostHelpers

private noncomputable def almostPrefixSeq {α : Type*} (step : (n : ℕ) → (Fin n → α) → α) :
    (n : ℕ) → Fin n → α
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (α := fun _ ↦ α) (almostPrefixSeq step n) (step n (almostPrefixSeq step n))

private noncomputable def almostSeqOfStep {α : Type*}
    (step : (n : ℕ) → (Fin n → α) → α) (n : ℕ) : α :=
  step n (almostPrefixSeq step n)

private lemma almostPrefixSeq_apply {α : Type*} (step : (n : ℕ) → (Fin n → α) → α)
    (n : ℕ) (i : Fin n) : almostPrefixSeq step n i = almostSeqOfStep step i.1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine i.lastCases ?_ fun j ↦ ?_
    · change Fin.snoc (α := fun _ ↦ α) (almostPrefixSeq step n)
        (step n (almostPrefixSeq step n)) (Fin.last n) = _
      rw [Fin.snoc_last]; rfl
    · change Fin.snoc (α := fun _ ↦ α) (almostPrefixSeq step n)
        (step n (almostPrefixSeq step n)) j.castSucc = _
      rw [Fin.snoc_castSucc]; exact ih j

end AlmostHelpers

/-! ### 1. Almost-`IP*`, Almost-`IP_0*`, syndeticity, and upper Banach density -/

namespace Set

section AlmostIP

private lemma cubeDensity_union_le {d : ℕ} (E F : Set (Fin d → ℤ)) (n : ℕ) (a : Fin d → ℤ) :
    Dynamics.cubeDensity (E ∪ F) n a ≤
      Dynamics.cubeDensity E n a + Dynamics.cubeDensity F n a := by
  classical
  rw [Dynamics.cubeDensity_def, Dynamics.cubeDensity_def, Dynamics.cubeDensity_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Dynamics.cubeWindow d n).filter (fun x ↦ x + a ∈ E ∪ F) ⊆
      (Dynamics.cubeWindow d n).filter (fun x ↦ x + a ∈ E) ∪
        (Dynamics.cubeWindow d n).filter (fun x ↦ x + a ∈ F) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx.2 with hxE | hxF
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, hxE⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx.1, hxF⟩)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma upperBanachDensityZN_union_le {d : ℕ} (E F : Set (Fin d → ℤ)) :
    Dynamics.upperBanachDensityZN (E ∪ F) ≤
      Dynamics.upperBanachDensityZN E + Dynamics.upperBanachDensityZN F := by
  refine (Dynamics.upperBanachDensityZN_le_iff (E ∪ F)).mpr fun a ↦ ?_
  have hbound : Dynamics.seqUpperDensity (E ∪ F) a ≤
      Dynamics.seqUpperDensity E a + Dynamics.seqUpperDensity F a := by
    rw [Dynamics.seqUpperDensity_def, Dynamics.seqUpperDensity_def,
      Dynamics.seqUpperDensity_def]
    have hadd_bd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun n ↦ Dynamics.cubeDensity E n (a n) + Dynamics.cubeDensity F n (a n)) :=
      Filter.isBoundedUnder_of ⟨2, fun n ↦ by
        linarith [Dynamics.cubeDensity_le_one E n (a n), Dynamics.cubeDensity_le_one F n (a n)]⟩
    have hle1 : Filter.limsup (fun n ↦ Dynamics.cubeDensity (E ∪ F) n (a n)) Filter.atTop ≤
        Filter.limsup (fun n ↦ Dynamics.cubeDensity E n (a n) +
          Dynamics.cubeDensity F n (a n)) Filter.atTop :=
      Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ cubeDensity_union_le E F n (a n))
        (Dynamics.isCoboundedUnder_cubeDensity _ _) hadd_bd
    have hgeE : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun n ↦ Dynamics.cubeDensity E n (a n)) :=
      Filter.isBoundedUnder_of ⟨0, fun n ↦ Dynamics.cubeDensity_nonneg E n (a n)⟩
    have hle2 := _root_.limsup_add_le hgeE (Dynamics.isBoundedUnder_cubeDensity E a)
      (Dynamics.isCoboundedUnder_cubeDensity F a) (Dynamics.isBoundedUnder_cubeDensity F a)
    exact hle1.trans hle2
  exact hbound.trans (add_le_add (Dynamics.seqUpperDensity_le_upperBanachDensityZN E a)
    (Dynamics.seqUpperDensity_le_upperBanachDensityZN F a))

private lemma upperBanachDensityZN_union_eq_zero {d : ℕ} {E F : Set (Fin d → ℤ)}
    (hE : Dynamics.upperBanachDensityZN E = 0) (hF : Dynamics.upperBanachDensityZN F = 0) :
    Dynamics.upperBanachDensityZN (E ∪ F) = 0 := by
  have hle := upperBanachDensityZN_union_le E F
  have hge := Dynamics.upperBanachDensityZN_nonneg (E ∪ F)
  linarith

/-- A subset `E : Set (Fin d → ℤ)` is *almost `IP*`* (`A-IP*`) if there exists a zero-Banach-density
set `F : Set (Fin d → ℤ)` (`d*(F) = 0`) such that `E ∪ F` is norm-divergent `IP*`. -/
def IsAlmostIPStar {d : ℕ} (E : Set (Fin d → ℤ)) : Prop :=
  ∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ (E ∪ F).IsNormDivIPStar

/-- Definitional equality for `Set.IsAlmostIPStar`. -/
theorem isAlmostIPStar_def {d : ℕ} (E : Set (Fin d → ℤ)) :
    E.IsAlmostIPStar =
      (∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ (E ∪ F).IsNormDivIPStar) :=
  rfl

/-- Unfolding equivalence for `Set.IsAlmostIPStar`. -/
@[simp, grind =]
theorem isAlmostIPStar_iff {d : ℕ} {E : Set (Fin d → ℤ)} :
    E.IsAlmostIPStar ↔
      ∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ (E ∪ F).IsNormDivIPStar :=
  Iff.rfl

/-- Supersets of `A-IP*`-sets are `A-IP*`-sets. -/
theorem IsAlmostIPStar.mono {d : ℕ} {E₁ E₂ : Set (Fin d → ℤ)} (hE : E₁ ⊆ E₂)
    (h : E₁.IsAlmostIPStar) : E₂.IsAlmostIPStar := by
  obtain ⟨F, hF0, hFip⟩ := h
  exact ⟨F, hF0, hFip.mono (Set.union_subset_union_left F hE)⟩

/-- Every norm-divergent `IP*`-set on `Fin d → ℤ` is `A-IP*`. -/
theorem IsNormDivIPStar.isAlmostIPStar {d : ℕ} {E : Set (Fin d → ℤ)}
    (hE : E.IsNormDivIPStar) : E.IsAlmostIPStar :=
  ⟨∅, Dynamics.upperBanachDensityZN_empty, by simpa using hE⟩

/-- `Set.univ` is `A-IP*` on `Fin d → ℤ`. -/
theorem isAlmostIPStar_univ (d : ℕ) : (Set.univ : Set (Fin d → ℤ)).IsAlmostIPStar :=
  (isNormDivIPStar_univ d).isAlmostIPStar

/-- Binary intersection closure of `A-IP*`-sets on `Fin d → ℤ`. -/
theorem IsAlmostIPStar.inter {d : ℕ} {E₁ E₂ : Set (Fin d → ℤ)} (h₁ : E₁.IsAlmostIPStar)
    (h₂ : E₂.IsAlmostIPStar) : (E₁ ∩ E₂).IsAlmostIPStar := by
  obtain ⟨F₁, hF₁, hIP₁⟩ := h₁
  obtain ⟨F₂, hF₂, hIP₂⟩ := h₂
  refine ⟨F₁ ∪ F₂, upperBanachDensityZN_union_eq_zero hF₁ hF₂,
    (hIP₁.inter hIP₂).mono fun x hx ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hx
  rcases hx₁ with h | h
  · rcases hx₂ with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl h)

/-- Finite intersection closure of `A-IP*`-sets on `Fin d → ℤ`. -/
theorem IsAlmostIPStar.biInter_finset {ι : Type*} {d : ℕ} {s : Finset ι}
    {f : ι → Set (Fin d → ℤ)} (hf : ∀ i ∈ s, (f i).IsAlmostIPStar) :
    (⋂ i ∈ s, f i).IsAlmostIPStar := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlmostIPStar_univ d
  | @insert a s _ ih =>
    have hset : (⋂ i ∈ insert a s, f i) = f a ∩ (⋂ i ∈ s, f i) := by ext x; simp
    rw [hset]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- A subset `E : Set (Fin d → ℤ)` is *almost `IP_0*`* (`A-IP_0*`) if there exists a
zero-Banach-density set `F : Set (Fin d → ℤ)` (`d*(F) = 0`) such that `E ∪ F` is `IP_0*`. -/
def IsAlmostIP0Star {d : ℕ} (E : Set (Fin d → ℤ)) : Prop :=
  ∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ (E ∪ F).IsIP0Star

/-- Definitional equality for `Set.IsAlmostIP0Star`. -/
theorem isAlmostIP0Star_def {d : ℕ} (E : Set (Fin d → ℤ)) :
    E.IsAlmostIP0Star =
      (∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ (E ∪ F).IsIP0Star) :=
  rfl

/-- Unfolding equivalence for `Set.IsAlmostIP0Star`. -/
@[simp, grind =]
theorem isAlmostIP0Star_iff {d : ℕ} {E : Set (Fin d → ℤ)} :
    E.IsAlmostIP0Star ↔
      ∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ (E ∪ F).IsIP0Star :=
  Iff.rfl

/-- Supersets of `A-IP_0*`-sets are `A-IP_0*`-sets. -/
theorem IsAlmostIP0Star.mono {d : ℕ} {E₁ E₂ : Set (Fin d → ℤ)} (hE : E₁ ⊆ E₂)
    (h : E₁.IsAlmostIP0Star) : E₂.IsAlmostIP0Star := by
  obtain ⟨F, hF0, hFip⟩ := h
  exact ⟨F, hF0, hFip.mono (Set.union_subset_union_left F hE)⟩

/-- Every `IP_0*`-set on `Fin d → ℤ` is `A-IP_0*`. -/
theorem IsIP0Star.isAlmostIP0Star {d : ℕ} {E : Set (Fin d → ℤ)} (hE : E.IsIP0Star) :
    E.IsAlmostIP0Star :=
  ⟨∅, Dynamics.upperBanachDensityZN_empty, by simpa using hE⟩

/-- Every `A-IP_0*`-set on `Fin d → ℤ` is `A-IP*`. -/
theorem IsAlmostIP0Star.isAlmostIPStar {d : ℕ} {E : Set (Fin d → ℤ)}
    (hE : E.IsAlmostIP0Star) : E.IsAlmostIPStar := by
  obtain ⟨F, hF0, hFip⟩ := hE
  exact ⟨F, hF0, hFip.isNormDivIPStar⟩

/-- `Set.univ` is `A-IP_0*` on `Fin d → ℤ`. -/
theorem isAlmostIP0Star_univ (d : ℕ) : (Set.univ : Set (Fin d → ℤ)).IsAlmostIP0Star :=
  (isIP0Star_univ).isAlmostIP0Star

/-- Binary intersection closure of `A-IP_0*`-sets on `Fin d → ℤ`. -/
theorem IsAlmostIP0Star.inter {d : ℕ} {E₁ E₂ : Set (Fin d → ℤ)} (h₁ : E₁.IsAlmostIP0Star)
    (h₂ : E₂.IsAlmostIP0Star) : (E₁ ∩ E₂).IsAlmostIP0Star := by
  obtain ⟨F₁, hF₁, hIP₁⟩ := h₁
  obtain ⟨F₂, hF₂, hIP₂⟩ := h₂
  refine ⟨F₁ ∪ F₂, upperBanachDensityZN_union_eq_zero hF₁ hF₂,
    (hIP₁.inter hIP₂).mono fun x hx ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hx
  rcases hx₁ with h | h
  · rcases hx₂ with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl h)

/-- Finite intersection closure of `A-IP_0*`-sets on `Fin d → ℤ`. -/
theorem IsAlmostIP0Star.biInter_finset {ι : Type*} {d : ℕ} {s : Finset ι}
    {f : ι → Set (Fin d → ℤ)} (hf : ∀ i ∈ s, (f i).IsAlmostIP0Star) :
    (⋂ i ∈ s, f i).IsAlmostIP0Star := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlmostIP0Star_univ d
  | @insert a s _ ih =>
    have hset : (⋂ i ∈ insert a s, f i) = f a ∩ (⋂ i ∈ s, f i) := by ext x; simp
    rw [hset]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Syndeticity characterization in `AddCommGroup` via finite union of translates `E + {a}`. -/
theorem isAddSyndeticSet_iff_exists_finset_add_singleton_eq_univ {G : Type*} [AddCommGroup G]
    {E : Set G} :
    E.IsAddSyndeticSet ↔ ∃ F : Finset G, (⋃ a ∈ F, E + {a}) = Set.univ := by
  classical
  rw [Set.isAddSyndeticSet_iff_iUnion_eq_univ]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.image (-·), ?_⟩
    rw [Set.eq_univ_iff_forall] at hF ⊢
    intro s
    obtain ⟨t, ht, hts⟩ := Set.mem_iUnion₂.mp (hF s)
    refine Set.mem_iUnion₂.mpr ⟨-t, Finset.mem_image_of_mem _ ht,
      Set.mem_add.mpr ⟨t + s, hts, -t, rfl, by abel⟩⟩
  · rintro ⟨F, hF⟩
    refine ⟨F.image (-·), ?_⟩
    rw [Set.eq_univ_iff_forall] at hF ⊢
    intro s
    obtain ⟨a, ha, e, he, b, hb, hes⟩ := Set.mem_iUnion₂.mp (hF s)
    rw [Set.mem_singleton_iff] at hb
    rw [hb] at hes
    refine Set.mem_iUnion₂.mpr ⟨-a, Finset.mem_image_of_mem _ ha, ?_⟩
    change -a + s ∈ E
    have hts : -a + s = e := by
      rw [← hes]
      change -a + (e + a) = e
      abel
    rwa [hts]

/-- Every additively syndetic subset of `Fin d → ℤ` has strictly positive upper Banach density. -/
theorem IsAddSyndeticSet.upperBanachDensityZN_pos {d : ℕ} {E : Set (Fin d → ℤ)}
    (hE : E.IsAddSyndeticSet) : 0 < Dynamics.upperBanachDensityZN E := by
  classical
  obtain ⟨F, hF⟩ := hE
  have hF_ne : F.Nonempty := by
    obtain ⟨t, ht, _⟩ := hF 0
    exact ⟨t, ht⟩
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF_ne.card_pos
  have hex_max : ∀ n : ℕ, ∃ t ∈ F,
      (1 : ℝ) / (F.card : ℝ) ≤ Dynamics.cubeDensity E n t := by
    intro n
    have hcov : Dynamics.cubeWindow d n ⊆
        F.biUnion (fun t ↦ (Dynamics.cubeWindow d n).filter (fun x ↦ x + t ∈ E)) := by
      intro x hx
      obtain ⟨t, ht, htx⟩ := hF x
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_filter.mpr ⟨hx, by rwa [add_comm]⟩⟩
    have hcard_le : (Dynamics.cubeWindow d n).card ≤
        ∑ t ∈ F, ((Dynamics.cubeWindow d n).filter (fun x ↦ x + t ∈ E)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hwin_pos : (0 : ℝ) < ((Dynamics.cubeWindow d n).card : ℝ) := by
      rw [Dynamics.card_cubeWindow]; positivity
    have hsum_ge : (1 : ℝ) ≤ ∑ t ∈ F, Dynamics.cubeDensity E n t := by
      calc (1 : ℝ) = ((Dynamics.cubeWindow d n).card : ℝ) / ((Dynamics.cubeWindow d n).card : ℝ) :=
            (div_self hwin_pos.ne').symm
        _ ≤ (∑ t ∈ F, (((Dynamics.cubeWindow d n).filter (fun x ↦ x + t ∈ E)).card : ℝ)) /
              ((Dynamics.cubeWindow d n).card : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hwin_pos.le
        _ = ∑ t ∈ F, Dynamics.cubeDensity E n t := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun t _ ↦ by
              rw [Dynamics.cubeDensity_def, Dynamics.card_cubeWindow]
    by_contra! hlt
    have hsum_lt : ∑ t ∈ F, Dynamics.cubeDensity E n t < ∑ _t ∈ F, (1 : ℝ) / (F.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hF_ne fun t ht ↦ hlt t ht
    have hsum_eq : ∑ _t ∈ F, (1 : ℝ) / (F.card : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hF_pos.ne']
    linarith
  let a : ℕ → Fin d → ℤ := fun n ↦ (hex_max n).choose
  have ha_ge : ∀ n : ℕ, (1 : ℝ) / (F.card : ℝ) ≤ Dynamics.cubeDensity E n (a n) :=
    fun n ↦ (hex_max n).choose_spec.2
  have hconst_le : (1 : ℝ) / (F.card : ℝ) ≤ Dynamics.seqUpperDensity E a := by
    rw [Dynamics.seqUpperDensity_def]
    exact Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall ha_ge)
      (Dynamics.isBoundedUnder_cubeDensity E a)
  exact lt_of_lt_of_le (by positivity)
    (hconst_le.trans (Dynamics.seqUpperDensity_le_upperBanachDensityZN E a))

/-- If `E ∪ F` is additively syndetic and `d*(F) = 0`, then `E` is itself additively syndetic. -/
theorem IsAddSyndeticSet.of_union_upperBanachDensityZN_eq_zero {d : ℕ} {E F : Set (Fin d → ℤ)}
    (hEF : (E ∪ F).IsAddSyndeticSet) (hF0 : Dynamics.upperBanachDensityZN F = 0) :
    E.IsAddSyndeticSet := by
  classical
  by_contra hnot
  rw [Set.isAddSyndeticSet_iff_not_isAddThickSet_compl, not_not, Set.isAddThickSet_iff] at hnot
  obtain ⟨G, hG⟩ := hEF
  have hG_ne : G.Nonempty := by
    obtain ⟨t, ht, _⟩ := hG 0
    exact ⟨t, ht⟩
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_ne.card_pos
  have hex_dens : ∀ n : ℕ, ∃ b : Fin d → ℤ,
      (1 : ℝ) / (G.card : ℝ) ≤ Dynamics.cubeDensity F n b := by
    intro n
    let K : Finset (Fin d → ℤ) :=
      G.biUnion fun t ↦ (Dynamics.cubeWindow d n).image (fun u ↦ t + u)
    obtain ⟨s, hs⟩ := hnot K
    have hcov : Dynamics.cubeWindow d n ⊆
        G.biUnion (fun t ↦ (Dynamics.cubeWindow d n).filter (fun u ↦ u + (s + t) ∈ F)) := by
      intro u hu
      obtain ⟨t, htG, htu⟩ := hG (u + s)
      refine Finset.mem_biUnion.mpr ⟨t, htG, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
      have hnotE : t + (u + s) ∉ E := by
        have hws := hs (t + u) (Finset.mem_biUnion.mpr ⟨t, htG, Finset.mem_image_of_mem _ hu⟩)
        rwa [Set.mem_compl_iff, add_assoc] at hws
      have hu_mem : u + (s + t) = t + (u + s) := by abel
      rw [hu_mem]
      exact htu.resolve_left hnotE
    have hcard_le : (Dynamics.cubeWindow d n).card ≤
        ∑ t ∈ G, ((Dynamics.cubeWindow d n).filter (fun u ↦ u + (s + t) ∈ F)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hwin_pos : (0 : ℝ) < ((Dynamics.cubeWindow d n).card : ℝ) := by
      rw [Dynamics.card_cubeWindow]; positivity
    have hsum_ge : (1 : ℝ) ≤ ∑ t ∈ G, Dynamics.cubeDensity F n (s + t) := by
      calc (1 : ℝ) = ((Dynamics.cubeWindow d n).card : ℝ) / ((Dynamics.cubeWindow d n).card : ℝ) :=
            (div_self hwin_pos.ne').symm
        _ ≤ (∑ t ∈ G, (((Dynamics.cubeWindow d n).filter (fun u ↦ u + (s + t) ∈ F)).card : ℝ)) /
              ((Dynamics.cubeWindow d n).card : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hwin_pos.le
        _ = ∑ t ∈ G, Dynamics.cubeDensity F n (s + t) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun t _ ↦ by
              rw [Dynamics.cubeDensity_def, Dynamics.card_cubeWindow]
    by_contra! hlt
    have hsum_lt : ∑ t ∈ G, Dynamics.cubeDensity F n (s + t) <
        ∑ _t ∈ G, (1 : ℝ) / (G.card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hG_ne fun t ht ↦ hlt (s + t)
    have hsum_eq : ∑ _t ∈ G, (1 : ℝ) / (G.card : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hG_pos.ne']
    linarith
  let b : ℕ → Fin d → ℤ := fun n ↦ (hex_dens n).choose
  have hb_ge : ∀ n : ℕ, (1 : ℝ) / (G.card : ℝ) ≤ Dynamics.cubeDensity F n (b n) :=
    fun n ↦ (hex_dens n).choose_spec
  have hconst_le : (1 : ℝ) / (G.card : ℝ) ≤ Dynamics.seqUpperDensity F b := by
    rw [Dynamics.seqUpperDensity_def]
    exact Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall hb_ge)
      (Dynamics.isBoundedUnder_cubeDensity F b)
  have hpos : (0 : ℝ) < Dynamics.upperBanachDensityZN F :=
    lt_of_lt_of_le (by positivity)
      (hconst_le.trans (Dynamics.seqUpperDensity_le_upperBanachDensityZN F b))
  linarith

/-- Whenever `0 < d`, every norm-divergent `IP*`-set on `Fin d → ℤ` is additively syndetic. -/
theorem IsNormDivIPStar.isAddSyndeticSet {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsNormDivIPStar) : E.IsAddSyndeticSet := by
  classical
  by_contra hnot
  rw [Set.isAddSyndeticSet_iff_not_isAddThickSet_compl, not_not, Set.isAddThickSet_iff] at hnot
  let stepVec : (n : ℕ) → (Fin n → Fin d → ℤ) → Fin d → ℤ := fun n f ↦
    let Sfin := insert 0 (Hindman.finite_setOf_fsFin f).toFinset
    let v : Fin d → ℤ := fun _ ↦ (2 * n + 3 : ℤ)
    let s := Classical.choose (hnot (Sfin ∪ Sfin.image (· + v)))
    if ((n + 1 : ℕ) : ℝ) < ‖s‖ then s else v + s
  let z : Stream' (Fin d → ℤ) := almostSeqOfStep stepVec
  have hstep_norm : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) < ‖z.get n‖ := fun n ↦ by
    let f := almostPrefixSeq stepVec n
    let Sfin := insert 0 (Hindman.finite_setOf_fsFin f).toFinset
    let v : Fin d → ℤ := fun _ ↦ (2 * n + 3 : ℤ)
    let s := Classical.choose (hnot (Sfin ∪ Sfin.image (· + v)))
    have hnorm_v : (2 * (n : ℝ) + 3) ≤ ‖v‖ := by
      have hle : ‖v ⟨0, hd⟩‖ ≤ ‖v‖ := norm_le_pi_norm v ⟨0, hd⟩
      have hv0 : v ⟨0, hd⟩ = ((2 * n + 3 : ℕ) : ℤ) := by dsimp [v]
      have hnv : ‖v ⟨0, hd⟩‖ = ((2 * n + 3 : ℕ) : ℝ) := by rw [hv0, Int.norm_natCast]
      have hcast : ((2 * n + 3 : ℕ) : ℝ) = 2 * (n : ℝ) + 3 := by push_cast; ring
      linarith
    have htri : ‖v‖ - ‖s‖ ≤ ‖v + s‖ := by
      have hsub := norm_add_le (v + s) (-s)
      simp only [add_neg_cancel_right, norm_neg] at hsub
      linarith
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    change ((n + 1 : ℕ) : ℝ) < ‖if ((n + 1 : ℕ) : ℝ) < ‖s‖ then s else v + s‖
    split_ifs with hs
    · exact hs
    · linarith
  have hprefix_fs : ∀ n : ℕ, ∀ m : Fin d → ℤ,
      Hindman.FSFin (almostPrefixSeq stepVec n) m → m ∈ Eᶜ := by
    intro n
    induction n with
    | zero => intro m hm; exact False.elim (Hindman.not_fsFin_zero _ _ hm)
    | succ n ih =>
      intro m hm
      change Hindman.FSFin (Fin.snoc (α := fun _ ↦ Fin d → ℤ)
        (almostPrefixSeq stepVec n) (stepVec n (almostPrefixSeq stepVec n))) m at hm
      rw [Hindman.fsFin_snoc_iff] at hm
      let f := almostPrefixSeq stepVec n
      let Sfin := insert 0 (Hindman.finite_setOf_fsFin f).toFinset
      let v : Fin d → ℤ := fun _ ↦ (2 * n + 3 : ℤ)
      let K := Sfin ∪ Sfin.image (· + v)
      let s := Classical.choose (hnot K)
      have hsK : ∀ t ∈ K, t + s ∈ Eᶜ := Classical.choose_spec (hnot K)
      have hadd_mem : ∀ t ∈ Sfin, t + stepVec n f ∈ Eᶜ := fun t ht ↦ by
        change t + (if ((n + 1 : ℕ) : ℝ) < ‖s‖ then s else v + s) ∈ Eᶜ
        split_ifs
        · exact hsK t (Finset.mem_union_left _ ht)
        · have hmem := hsK (t + v) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
          rwa [add_assoc] at hmem
      rcases hm with rfl | hm_old | ⟨t, ht, rfl⟩
      · simpa using hadd_mem 0 (Finset.mem_insert_self _ _)
      · exact ih m hm_old
      · exact hadd_mem t
          (Finset.mem_insert_of_mem ((Hindman.finite_setOf_fsFin f).mem_toFinset.mpr ht))
  have hz_tend : Filter.Tendsto (fun k ↦ ‖z.get k‖) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun R ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt R
      refine ⟨K, fun k hk ↦ ?_⟩
      have hk_real : R < ((k + 1 : ℕ) : ℝ) := by
        have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        push_cast; linarith
      exact (lt_trans hk_real (hstep_norm k)).le
  have hz_ip : Eᶜ.IsNormDivIPSet := ⟨z, hz_tend, fun m hm ↦ by
    obtain ⟨r, hr⟩ := Hindman.fs_iff_exists_fsFin.mp hm
    have hfun : (fun i : Fin r ↦ z.get i.1) = almostPrefixSeq stepVec r :=
      funext fun i ↦ (almostPrefixSeq_apply stepVec r i).symm
    rw [hfun] at hr
    exact hprefix_fs r m hr⟩
  obtain ⟨x, hxE, hxEc⟩ := hE hz_ip
  exact hxEc hxE

/-- Whenever `0 < d`, every `IP_0*`-set on `Fin d → ℤ` is additively syndetic. -/
theorem IsIP0Star.isAddSyndeticSet {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsIP0Star) : E.IsAddSyndeticSet :=
  hE.isNormDivIPStar.isAddSyndeticSet hd

/-- Whenever `0 < d`, every `A-IP*`-set on `Fin d → ℤ` is additively syndetic. -/
theorem IsAlmostIPStar.isAddSyndeticSet {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsAlmostIPStar) : E.IsAddSyndeticSet := by
  obtain ⟨F, hF0, hFip⟩ := hE
  exact (hFip.isAddSyndeticSet hd).of_union_upperBanachDensityZN_eq_zero hF0

/-- Whenever `0 < d`, every `A-IP_0*`-set on `Fin d → ℤ` is additively syndetic. -/
theorem IsAlmostIP0Star.isAddSyndeticSet {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsAlmostIP0Star) : E.IsAddSyndeticSet :=
  hE.isAlmostIPStar.isAddSyndeticSet hd

/-- Whenever `0 < d`, every norm-divergent `IP*`-set on `Fin d → ℤ` has positive upper Banach
density. -/
theorem IsNormDivIPStar.upperBanachDensityZN_pos {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsNormDivIPStar) : 0 < Dynamics.upperBanachDensityZN E :=
  (hE.isAddSyndeticSet hd).upperBanachDensityZN_pos

/-- Whenever `0 < d`, every `IP_0*`-set on `Fin d → ℤ` has positive upper Banach density. -/
theorem IsIP0Star.upperBanachDensityZN_pos {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsIP0Star) : 0 < Dynamics.upperBanachDensityZN E :=
  (hE.isAddSyndeticSet hd).upperBanachDensityZN_pos

/-- Whenever `0 < d`, every `A-IP*`-set on `Fin d → ℤ` has positive upper Banach density. -/
theorem IsAlmostIPStar.upperBanachDensityZN_pos {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsAlmostIPStar) : 0 < Dynamics.upperBanachDensityZN E :=
  (hE.isAddSyndeticSet hd).upperBanachDensityZN_pos

/-- Whenever `0 < d`, every `A-IP_0*`-set on `Fin d → ℤ` has positive upper Banach density. -/
theorem IsAlmostIP0Star.upperBanachDensityZN_pos {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : E.IsAlmostIP0Star) : 0 < Dynamics.upperBanachDensityZN E :=
  (hE.isAddSyndeticSet hd).upperBanachDensityZN_pos

/-- The proper filter of `A-IP*`-sets on `Fin d → ℤ`. -/
def almostIPStarFilter (d : ℕ) : Filter (Fin d → ℤ) where
  sets := {E : Set (Fin d → ℤ) | E.IsAlmostIPStar}
  univ_sets := isAlmostIPStar_univ d
  sets_of_superset hE hEE' := hE.mono hEE'
  inter_sets h₁ h₂ := h₁.inter h₂

/-- Membership characterization for `Set.almostIPStarFilter`. -/
@[simp, grind =]
theorem mem_almostIPStarFilter_iff {d : ℕ} {E : Set (Fin d → ℤ)} :
    E ∈ almostIPStarFilter d ↔ E.IsAlmostIPStar :=
  Iff.rfl

/-- Whenever `0 < d`, `Set.almostIPStarFilter d` is non-trivial (`NeBot`). -/
theorem almostIPStarFilter_neBot {d : ℕ} (hd : 0 < d) : (almostIPStarFilter d).NeBot :=
  ⟨fun hbot ↦ by
    have hpos := (Filter.empty_mem_iff_bot.mpr hbot :
      (∅ : Set (Fin d → ℤ)).IsAlmostIPStar).upperBanachDensityZN_pos hd
    rw [Dynamics.upperBanachDensityZN_empty] at hpos
    exact lt_irrefl 0 hpos⟩

/-- The proper filter of `A-IP_0*`-sets on `Fin d → ℤ`. -/
def almostIP0StarFilter (d : ℕ) : Filter (Fin d → ℤ) where
  sets := {E : Set (Fin d → ℤ) | E.IsAlmostIP0Star}
  univ_sets := isAlmostIP0Star_univ d
  sets_of_superset hE hEE' := hE.mono hEE'
  inter_sets h₁ h₂ := h₁.inter h₂

/-- Membership characterization for `Set.almostIP0StarFilter`. -/
@[simp, grind =]
theorem mem_almostIP0StarFilter_iff {d : ℕ} {E : Set (Fin d → ℤ)} :
    E ∈ almostIP0StarFilter d ↔ E.IsAlmostIP0Star :=
  Iff.rfl

/-- Whenever `0 < d`, `Set.almostIP0StarFilter d` is non-trivial (`NeBot`). -/
theorem almostIP0StarFilter_neBot {d : ℕ} (hd : 0 < d) : (almostIP0StarFilter d).NeBot :=
  ⟨fun hbot ↦ by
    have hpos := (Filter.empty_mem_iff_bot.mpr hbot :
      (∅ : Set (Fin d → ℤ)).IsAlmostIP0Star).upperBanachDensityZN_pos hd
    rw [Dynamics.upperBanachDensityZN_empty] at hpos
    exact lt_irrefl 0 hpos⟩

end AlmostIP

end Set

/-! ### 2. `IP`-limits on topological and metric spaces -/

namespace Combinatorics

section IPLim

/-- The `IP`-tail filter on `Finset ℕ`, generated by `{α : Finset ℕ | α.Nonempty ∧ ∀ i ∈ α, k < i}`
for `k : ℕ`. -/
def ipTailFilter : Filter (Finset ℕ) :=
  ⨅ k : ℕ, Filter.principal {α : Finset ℕ | α.Nonempty ∧ ∀ i ∈ α, k < i}

/-- Definitional equality for `Combinatorics.ipTailFilter`. -/
theorem ipTailFilter_def :
    ipTailFilter = ⨅ k : ℕ, Filter.principal {α : Finset ℕ | α.Nonempty ∧ ∀ i ∈ α, k < i} :=
  rfl

private lemma ipTailFilter_directed :
    Directed (· ≥ ·) fun k : ℕ ↦
      Filter.principal {α : Finset ℕ | α.Nonempty ∧ ∀ i ∈ α, k < i} := by
  intro k₁ k₂
  refine ⟨max k₁ k₂, ?_, ?_⟩
  · exact Filter.principal_mono.mpr fun α hα ↦
      ⟨hα.1, fun i hi ↦ lt_of_le_of_lt (le_max_left k₁ k₂) (hα.2 i hi)⟩
  · exact Filter.principal_mono.mpr fun α hα ↦
      ⟨hα.1, fun i hi ↦ lt_of_le_of_lt (le_max_right k₁ k₂) (hα.2 i hi)⟩

/-- `Combinatorics.ipTailFilter` is non-trivial (`NeBot`). -/
theorem ipTailFilter_neBot : ipTailFilter.NeBot :=
  Filter.iInf_neBot_of_directed' ipTailFilter_directed fun k ↦
    Filter.principal_neBot_iff.mpr ⟨{k + 1}, Finset.singleton_nonempty _,
      fun i hi ↦ by rw [Finset.mem_singleton] at hi; omega⟩

/-- `Combinatorics.ipTailFilter` is countably generated. -/
theorem ipTailFilter_isCountablyGenerated : ipTailFilter.IsCountablyGenerated := by
  have hbasis : ipTailFilter.HasAntitoneBasis
      fun k : ℕ ↦ {α : Finset ℕ | α.Nonempty ∧ ∀ i ∈ α, k < i} :=
    ⟨⟨fun s ↦ by
      rw [ipTailFilter_def, Filter.mem_iInf_of_directed ipTailFilter_directed]
      simp [Filter.mem_principal]⟩, fun k₁ k₂ hle α hα ↦
      ⟨hα.1, fun i hi ↦ lt_of_le_of_lt hle (hα.2 i hi)⟩⟩
  exact hbasis.isCountablyGenerated

/-- Membership characterization for `Combinatorics.ipTailFilter`. -/
theorem mem_ipTailFilter_iff {S : Set (Finset ℕ)} :
    S ∈ ipTailFilter ↔ ∃ k : ℕ, ∀ α : Finset ℕ, α.Nonempty → (∀ i ∈ α, k < i) → α ∈ S := by
  rw [ipTailFilter_def, Filter.mem_iInf_of_directed ipTailFilter_directed]
  simp [Filter.mem_principal, Set.subset_def]

/-- Eventual truth characterization along `Combinatorics.ipTailFilter`. -/
theorem eventually_ipTailFilter_iff {P : Finset ℕ → Prop} :
    (∀ᶠ α in ipTailFilter, P α) ↔
      ∃ k : ℕ, ∀ α : Finset ℕ, α.Nonempty → (∀ i ∈ α, k < i) → P α :=
  mem_ipTailFilter_iff

/-- Eventual truth characterization along `Combinatorics.ipTailFilter` in terms of `Finset.min'`. -/
theorem eventually_ipTailFilter_iff_min' {P : Finset ℕ → Prop} :
    (∀ᶠ α in ipTailFilter, P α) ↔
      ∃ k : ℕ, ∀ (α : Finset ℕ) (hα : α.Nonempty), k < α.min' hα → P α := by
  rw [eventually_ipTailFilter_iff]
  exact exists_congr fun k ↦ ⟨fun h α hα hmin ↦ h α hα fun i hi ↦
    lt_of_lt_of_le hmin (α.min'_le i hi), fun h α hα hall ↦ h α hα (hall _ (α.min'_mem hα))⟩

/-- `HasIPLim x y` holds when the `Finset ℕ`-indexed family `x` converges to `y` along
`Combinatorics.ipTailFilter` (`IP-lim_{α ∈ ℱ} x_α = y`). -/
def HasIPLim {X : Type*} [TopologicalSpace X] (x : Finset ℕ → X) (y : X) : Prop :=
  Filter.Tendsto x ipTailFilter (𝓝 y)

/-- Definitional equality for `Combinatorics.HasIPLim`. -/
theorem hasIPLim_def {X : Type*} [TopologicalSpace X] (x : Finset ℕ → X) (y : X) :
    HasIPLim x y = Filter.Tendsto x ipTailFilter (𝓝 y) :=
  rfl

/-- Unfolding equivalence for `Combinatorics.HasIPLim`. -/
@[simp, grind =]
theorem hasIPLim_iff {X : Type*} [TopologicalSpace X] {x : Finset ℕ → X} {y : X} :
    HasIPLim x y ↔ Filter.Tendsto x ipTailFilter (𝓝 y) :=
  Iff.rfl

/-- Metric $\epsilon$--$k_\epsilon$ characterization of `Combinatorics.HasIPLim`. -/
theorem hasIPLim_iff_dist {X : Type*} [PseudoMetricSpace X] {x : Finset ℕ → X} {y : X} :
    HasIPLim x y ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ α : Finset ℕ, α.Nonempty → (∀ i ∈ α, k < i) →
        dist (x α) y < ε := by
  rw [hasIPLim_iff, Metric.tendsto_nhds]
  simp only [eventually_ipTailFilter_iff]

/-- Metric `Finset.min'` characterization of `Combinatorics.HasIPLim`. -/
theorem hasIPLim_iff_min' {X : Type*} [PseudoMetricSpace X] {x : Finset ℕ → X} {y : X} :
    HasIPLim x y ↔
      ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ (α : Finset ℕ) (hα : α.Nonempty), k < α.min' hα →
        dist (x α) y < ε := by
  rw [hasIPLim_iff, Metric.tendsto_nhds]
  simp only [eventually_ipTailFilter_iff_min']

/-- Uniqueness of `IP`-limits in any Hausdorff (`T2Space`) topological space. -/
theorem HasIPLim.unique {X : Type*} [TopologicalSpace X] [T2Space X] {x : Finset ℕ → X}
    {y₁ y₂ : X} (h₁ : HasIPLim x y₁) (h₂ : HasIPLim x y₂) : y₁ = y₂ := by
  have : ipTailFilter.NeBot := ipTailFilter_neBot
  exact tendsto_nhds_unique h₁ h₂

/-- `HasIPLim` depends only on nonempty `Finset ℕ` indices. -/
theorem HasIPLim.congr_nonempty {X : Type*} [TopologicalSpace X] {x₁ x₂ : Finset ℕ → X} {y : X}
    (h : ∀ α : Finset ℕ, α.Nonempty → x₁ α = x₂ α) (hx : HasIPLim x₁ y) : HasIPLim x₂ y :=
  hx.congr' (eventually_ipTailFilter_iff.mpr ⟨0, fun α hα _ ↦ h α hα⟩)

/-- Continuous maps preserve `HasIPLim`. -/
theorem HasIPLim.comp_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {x : Finset ℕ → X} {y : X} (hx : HasIPLim x y) :
    HasIPLim (fun α ↦ f (x α)) (f y) :=
  hf.continuousAt.tendsto.comp hx

/-- Extracting a tail cutoff inside any open neighborhood when `HasIPLim` holds. -/
theorem HasIPLim.exists_cutoff_of_mem_nhds {X : Type*} [TopologicalSpace X] {x : Finset ℕ → X}
    {y : X} (hx : HasIPLim x y) {U : Set X} (hU : U ∈ 𝓝 y) :
    ∃ k : ℕ, ∀ α : Finset ℕ, α.Nonempty → (∀ i ∈ α, k < i) → x α ∈ U :=
  eventually_ipTailFilter_iff.mp (hx hU)

/-- Canonical chosen `IP`-limit `Filter.limUnder ipTailFilter x` in a nonempty topological space. -/
noncomputable def ipLim {X : Type*} [TopologicalSpace X] [Nonempty X] (x : Finset ℕ → X) : X :=
  Filter.limUnder ipTailFilter x

/-- Definitional equality for `Combinatorics.ipLim`. -/
theorem ipLim_def {X : Type*} [TopologicalSpace X] [Nonempty X] (x : Finset ℕ → X) :
    ipLim x = Filter.limUnder ipTailFilter x :=
  rfl

/-- In a `T2Space`, if `HasIPLim x y`, then `ipLim x = y`. -/
theorem HasIPLim.ipLim_eq {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    {x : Finset ℕ → X} {y : X} (hx : HasIPLim x y) : ipLim x = y := by
  have : ipTailFilter.NeBot := ipTailFilter_neBot
  exact hx.limUnder_eq

end IPLim

end Combinatorics

/-! ### 3. Concrete separation witnesses on `Fin d → ℤ` (`0 < d`) -/

namespace Set

section SeparationWitnesses

/-- The subset of `Fin d → ℤ` whose first coordinate is even (`0 < d`). -/
def evenFirstCoordSet (d : ℕ) (hd : 0 < d) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ | Even (x ⟨0, hd⟩)}

/-- The subset of `Fin d → ℤ` whose first coordinate is odd (`0 < d`). -/
def oddFirstCoordSet (d : ℕ) (hd : 0 < d) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ | Odd (x ⟨0, hd⟩)}

/-- `Set.evenFirstCoordSet d hd` is `Set.IsIPrStar 2`. -/
theorem isIPrStar_two_evenFirstCoordSet {d : ℕ} (hd : 0 < d) :
    (evenFirstCoordSet d hd).IsIPrStar 2 := by
  rintro B ⟨x, hsub⟩
  by_cases h0 : Even (x 0 ⟨0, hd⟩)
  · exact ⟨x 0, h0, hsub _ (Hindman.FSFin.head x)⟩
  · by_cases h1 : Even (x 1 ⟨0, hd⟩)
    · exact ⟨x 1, h1, hsub _ (Hindman.FSFin.of_tail x (Hindman.FSFin.head (Fin.tail x)))⟩
    · rw [Int.not_even_iff_odd] at h0 h1
      exact ⟨x 0 + x 1, by simpa [evenFirstCoordSet] using h0.add_odd h1,
        hsub _ (Hindman.FSFin.cons x (Hindman.FSFin.head (Fin.tail x)))⟩

/-- `Set.evenFirstCoordSet d hd` is `Set.IsIP0Star`. -/
theorem isIP0Star_evenFirstCoordSet {d : ℕ} (hd : 0 < d) :
    (evenFirstCoordSet d hd).IsIP0Star :=
  (isIPrStar_two_evenFirstCoordSet hd).isDistinctIPrStar.isIP0Star

/-- `Set.evenFirstCoordSet d hd` is not `Set.univ`. -/
theorem evenFirstCoordSet_ne_univ {d : ℕ} (hd : 0 < d) :
    evenFirstCoordSet d hd ≠ Set.univ := by
  intro h
  have h1 : (fun _ : Fin d ↦ (1 : ℤ)) ∈ evenFirstCoordSet d hd := h ▸ Set.mem_univ _
  change Even (1 : ℤ) at h1
  exact absurd h1 (by decide)

/-- `Set.oddFirstCoordSet d hd` is additively syndetic yet fails `Set.IsAlmostIPStar`. -/
theorem isAddSyndeticSet_and_not_isAlmostIPStar_oddFirstCoordSet {d : ℕ} (hd : 0 < d) :
    (oddFirstCoordSet d hd).IsAddSyndeticSet ∧ ¬ (oddFirstCoordSet d hd).IsAlmostIPStar := by
  refine ⟨⟨{0, fun _ ↦ (1 : ℤ)}, fun s ↦ ?_⟩, fun halmost ↦ ?_⟩
  · by_cases hs : Odd (s ⟨0, hd⟩)
    · exact ⟨0, Finset.mem_insert_self _ _, by simpa [oddFirstCoordSet] using hs⟩
    · rw [Int.not_odd_iff_even] at hs
      exact ⟨fun _ ↦ 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        by simpa [oddFirstCoordSet] using hs.one_add⟩
  · have heven : (evenFirstCoordSet d hd).IsAlmostIPStar :=
      (isIP0Star_evenFirstCoordSet hd).isNormDivIPStar.isAlmostIPStar
    have hinter := heven.inter halmost
    have hdisj : evenFirstCoordSet d hd ∩ oddFirstCoordSet d hd = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, evenFirstCoordSet, oddFirstCoordSet, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hx
      exact Int.not_odd_iff_even.mpr hx
    rw [hdisj] at hinter
    have hpos := hinter.upperBanachDensityZN_pos hd
    rw [Dynamics.upperBanachDensityZN_empty] at hpos
    exact lt_irrefl 0 hpos

/-- Separating `Set.IsIP0Star` (and `IsNormDivIPStar`) from `Set.IsIPStar` on `Fin d → ℤ`
(`0 < d`): `({(0 : Fin d → ℤ)})ᶜ` is `IsIP0Star` and `IsNormDivIPStar`, yet not `IsIPStar`. -/
theorem exists_isIP0Star_not_isIPStar {d : ℕ} (_hd : 0 < d) :
    ∃ A : Set (Fin d → ℤ), A.IsIP0Star ∧ A.IsNormDivIPStar ∧ ¬ A.IsIPStar := by
  have h2 : ({(0 : Fin d → ℤ)}ᶜ : Set (Fin d → ℤ)).IsDistinctIPrStar 2 := by
    rintro B ⟨x, hxinj, hsub⟩
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h ↦ absurd (hxinj (h.trans hx0.symm)) (by decide)
      exact ⟨x 1, hx1, hsub _ (Hindman.FSFin.of_tail x (Hindman.FSFin.head (Fin.tail x)))⟩
    · exact ⟨x 0, hx0, hsub _ (Hindman.FSFin.head x)⟩
  refine ⟨({(0 : Fin d → ℤ)})ᶜ, ⟨2, h2⟩, h2.isNormDivIPStar, fun hip ↦ ?_⟩
  exact (isIPStar_pi_int_iff_isNormDivIPStar.mp hip).2 rfl

/-- Lift of Furstenberg's $2$-adic set `Set.twoPowTwoValCompl` to `Fin d → ℤ` (`0 < d`):
`{x | x ⟨0, hd⟩ = 0 ∨ 2 ^ (2 * (x ⟨0, hd⟩).natAbs.factorization 2) ≤ (x ⟨0, hd⟩).natAbs}`. -/
def twoPowTwoValComplZn (d : ℕ) (hd : 0 < d) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ |
    x ⟨0, hd⟩ = 0 ∨ 2 ^ (2 * (x ⟨0, hd⟩).natAbs.factorization 2) ≤ (x ⟨0, hd⟩).natAbs}

private lemma exists_strictMono_mem_of_infinite {P : ℕ → Prop} (hinf : {k : ℕ | P k}.Infinite) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ n : ℕ, P (idx n) := by
  let step : (n : ℕ) → (Fin n → ℕ) → ℕ := fun _ f ↦
    Classical.choose (hinf.exists_gt (Finset.univ.sup f))
  let idx := almostSeqOfStep step
  have hstep : ∀ n, P (idx n) ∧ Finset.univ.sup (almostPrefixSeq step n) < idx n := fun n ↦
    Classical.choose_spec (hinf.exists_gt (Finset.univ.sup (almostPrefixSeq step n)))
  refine ⟨idx, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ (hstep n).1⟩
  have hsup : idx n ≤ Finset.univ.sup (almostPrefixSeq step (n + 1)) := by
    have hi := Finset.le_sup (f := almostPrefixSeq step (n + 1)) (Finset.mem_univ (Fin.last n))
    simpa [almostPrefixSeq_apply] using hi
  exact lt_of_le_of_lt hsup (hstep (n + 1)).2

private lemma isIPSet_pnat_abs_of_infinite_sign {d : ℕ} (hd : 0 < d) {x : Stream' (Fin d → ℤ)}
    (hinf : {k : ℕ | 0 < x.get k ⟨0, hd⟩}.Infinite ∨ {k : ℕ | x.get k ⟨0, hd⟩ < 0}.Infinite) :
    ∃ s : Fin d → ℤ, Hindman.FS x s ∧ s ∈ twoPowTwoValComplZn d hd := by
  rcases hinf with hpos | hneg
  · obtain ⟨idx, hidx_strict, hidx_mem⟩ := exists_strictMono_mem_of_infinite hpos
    let y : Stream' ℕ+ := fun n ↦ ⟨(x.get (idx n) ⟨0, hd⟩).toNat, by have := hidx_mem n; omega⟩
    obtain ⟨m, hmW, hmFS⟩ := isIPStar_twoPowTwoValCompl ⟨y, fun _ hs ↦ Set.mem_ofPred_eq.mpr hs⟩
    rw [Set.mem_ofPred_eq, Hindman.fs_pnat_iff_exists_finsetSum] at hmFS
    obtain ⟨H, hH_ne, hsum⟩ := hmFS
    let emb : ℕ ↪ ℕ := ⟨idx, hidx_strict.injective⟩
    let s : Fin d → ℤ := ∑ t ∈ H.map emb, x.get t
    have hsFS : Hindman.FS x s :=
      Hindman.fs_iff_exists_finsetSum.mpr ⟨H.map emb, hH_ne.map, rfl⟩
    have hs0 : s ⟨0, hd⟩ = (m : ℤ) := by
      dsimp only [s]
      rw [Finset.sum_apply, Finset.sum_map]
      have hcongr : ∑ n ∈ H, x.get (emb n) ⟨0, hd⟩ = ∑ n ∈ H, ((y.get n : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun n _ ↦ by
          have := hidx_mem n
          change x.get (idx n) ⟨0, hd⟩ = ((x.get (idx n) ⟨0, hd⟩).toNat : ℤ); omega
      rw [hcongr]
      exact_mod_cast hsum
    exact ⟨s, hsFS, Or.inr
      (by rw [hs0, Int.natAbs_natCast]; exact mem_twoPowTwoValCompl_iff.mp hmW)⟩
  · obtain ⟨idx, hidx_strict, hidx_mem⟩ := exists_strictMono_mem_of_infinite hneg
    let y : Stream' ℕ+ := fun n ↦ ⟨(-x.get (idx n) ⟨0, hd⟩).toNat, by have := hidx_mem n; omega⟩
    obtain ⟨m, hmW, hmFS⟩ := isIPStar_twoPowTwoValCompl ⟨y, fun _ hs ↦ Set.mem_ofPred_eq.mpr hs⟩
    rw [Set.mem_ofPred_eq, Hindman.fs_pnat_iff_exists_finsetSum] at hmFS
    obtain ⟨H, hH_ne, hsum⟩ := hmFS
    let emb : ℕ ↪ ℕ := ⟨idx, hidx_strict.injective⟩
    let s : Fin d → ℤ := ∑ t ∈ H.map emb, x.get t
    have hsFS : Hindman.FS x s :=
      Hindman.fs_iff_exists_finsetSum.mpr ⟨H.map emb, hH_ne.map, rfl⟩
    have hs0 : -s ⟨0, hd⟩ = (m : ℤ) := by
      dsimp only [s]
      rw [Finset.sum_apply, Finset.sum_map, ← Finset.sum_neg_distrib]
      have hcongr : ∑ n ∈ H, -x.get (emb n) ⟨0, hd⟩ = ∑ n ∈ H, ((y.get n : ℕ) : ℤ) :=
        Finset.sum_congr rfl fun n _ ↦ by
          have := hidx_mem n
          change -x.get (idx n) ⟨0, hd⟩ = ((-x.get (idx n) ⟨0, hd⟩).toNat : ℤ); omega
      rw [hcongr]
      exact_mod_cast hsum
    have habs : (s ⟨0, hd⟩).natAbs = (m : ℕ) := by rw [← Int.natAbs_neg, hs0, Int.natAbs_natCast]
    exact ⟨s, hsFS, Or.inr (by rw [habs]; exact mem_twoPowTwoValCompl_iff.mp hmW)⟩

/-- Strict separation of `Set.IsNormDivIPStar` from `Set.IsIP0Star` on `Fin d → ℤ` (`0 < d`). -/
theorem isNormDivIPStar_and_not_isIP0Star_twoPowTwoValComplZn {d : ℕ} (hd : 0 < d) :
    (twoPowTwoValComplZn d hd).IsNormDivIPStar ∧ ¬ (twoPowTwoValComplZn d hd).IsIP0Star := by
  refine ⟨IsIPStar.isNormDivIPStar fun B ⟨x, hx⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hinf : {k : ℕ | 0 < x.get k ⟨0, hd⟩}.Infinite ∨
        {k : ℕ | x.get k ⟨0, hd⟩ < 0}.Infinite
    · obtain ⟨s, hsFS, hsW⟩ := isIPSet_pnat_abs_of_infinite_sign hd hinf
      exact ⟨s, hsW, hx s hsFS⟩
    · rw [not_or, Set.not_infinite, Set.not_infinite] at hinf
      let K : ℕ := (hinf.1.toFinset ∪ hinf.2.toFinset).sup id + 1
      have hK0 : x.get K ⟨0, hd⟩ = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : K ≤ (hinf.1.toFinset ∪ hinf.2.toFinset).sup id :=
            Finset.le_sup (s := hinf.1.toFinset ∪ hinf.2.toFinset) (f := id)
              (Finset.mem_union_right _ (hinf.2.mem_toFinset.mpr hlt))
          exact absurd hle (by
            change ¬ (hinf.1.toFinset ∪ hinf.2.toFinset).sup id + 1 ≤ _; omega)
        · have hle : K ≤ (hinf.1.toFinset ∪ hinf.2.toFinset).sup id :=
            Finset.le_sup (s := hinf.1.toFinset ∪ hinf.2.toFinset) (f := id)
              (Finset.mem_union_left _ (hinf.1.mem_toFinset.mpr hgt))
          exact absurd hle (by
            change ¬ (hinf.1.toFinset ∪ hinf.2.toFinset).sup id + 1 ≤ _; omega)
      exact ⟨x.get K, Or.inl hK0, hx _ (Hindman.FS.singleton x K)⟩
  · obtain ⟨r, hr⟩ := h
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact not_isDistinctIPrStar_zero _ hr
    · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      let y : Fin (r' + 1) → Fin d → ℤ := fun i j ↦
        if j = ⟨0, hd⟩ then (2 ^ ((r' + 1) + 1 + i.1) : ℤ) else 0
      have hy_inj : Function.Injective y := fun i₁ i₂ heq ↦ Fin.ext (by
        have h0 := congrFun heq ⟨0, hd⟩
        simp only [y, ↓reduceIte] at h0
        have hnat : 2 ^ ((r' + 1) + 1 + i₁.1) = 2 ^ ((r' + 1) + 1 + i₂.1) := by exact_mod_cast h0
        have hinj := Nat.pow_right_injective (by decide : 1 < 2) hnat
        omega)
      obtain ⟨s, hsW, hsFS⟩ := hr ⟨y, hy_inj, fun _ hs ↦ Set.mem_ofPred_eq.mpr hs⟩
      rw [Set.mem_ofPred_eq, Hindman.fsFin_iff_exists_finsetSum] at hsFS
      obtain ⟨H, hH_ne, rfl⟩ := hsFS
      have hpos_sum : 0 < (∑ i ∈ H, y i) ⟨0, hd⟩ := by
        rw [Finset.sum_apply]
        obtain ⟨i₀, hi₀⟩ := hH_ne
        rw [← Finset.add_sum_erase _ _ hi₀]
        have h0 : 0 < y i₀ ⟨0, hd⟩ := by simp only [y, ↓reduceIte]; positivity
        have hrest : 0 ≤ ∑ i ∈ H.erase i₀, y i ⟨0, hd⟩ :=
          Finset.sum_nonneg fun i _ ↦ by simp only [y, ↓reduceIte]; positivity
        linarith
      let p : ℕ+ := ⟨((∑ i ∈ H, y i) ⟨0, hd⟩).toNat, by omega⟩
      have hp_sum : (p : ℕ) = ∑ i ∈ H, 2 ^ ((r' + 1) + 1 + i.1) := by
        have heq_int : ((∑ i ∈ H, 2 ^ ((r' + 1) + 1 + i.1) : ℕ) : ℤ) =
            (∑ i ∈ H, y i) ⟨0, hd⟩ := by
          rw [Finset.sum_apply]; push_cast
          exact Finset.sum_congr rfl fun i _ ↦ by simp [y]
        have hp_val : ((p : ℕ) : ℤ) = (∑ i ∈ H, y i) ⟨0, hd⟩ := by
          change (((((∑ i ∈ H, y i) ⟨0, hd⟩).toNat : ℕ) : ℤ)) = (∑ i ∈ H, y i) ⟨0, hd⟩
          omega
        exact_mod_cast (heq_int.trans hp_val.symm).symm
      have hp_mem : p ∈ twoPowTwoValCompl := by
        rcases hsW with h0 | hle
        · linarith
        · have habs : (∑ i ∈ H, y i ⟨0, hd⟩).natAbs = (p : ℕ) := by
            have hp_val : ((p : ℕ) : ℤ) = (∑ i ∈ H, y i) ⟨0, hd⟩ := by
              change (((((∑ i ∈ H, y i) ⟨0, hd⟩).toNat : ℕ) : ℤ)) = (∑ i ∈ H, y i) ⟨0, hd⟩
              omega
            rw [← Finset.sum_apply, ← hp_val, Int.natAbs_natCast]
          simpa [mem_twoPowTwoValCompl_iff, habs] using hle
      have hdvd : 2 ^ (r' + 2) ∣ (p : ℕ) := by
        rw [hp_sum]
        exact Finset.dvd_sum fun i _ ↦ Nat.pow_dvd_pow 2 (by omega)
      have hval_ge : r' + 2 ≤ (p : ℕ).factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two p.2.ne').mp hdvd
      have hp_lt : (p : ℕ) < 2 ^ (2 * (r' + 2)) := by
        have hsum_range : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 : ℕ) ^ j < 2 ^ m := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have hp_le : (p : ℕ) ≤ ∑ i : Fin (r' + 1), 2 ^ ((r' + 1) + 1 + i.1) := by
          rw [hp_sum]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        have huniv_eq : ∑ i : Fin (r' + 1), 2 ^ ((r' + 1) + 1 + i.1) =
            2 ^ ((r' + 1) + 1) * ∑ j ∈ Finset.range (r' + 1), 2 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) ?_
          intro i _; rw [← pow_add]
        have hmul_lt : 2 ^ ((r' + 1) + 1) * ∑ j ∈ Finset.range (r' + 1), 2 ^ j <
            2 ^ ((r' + 1) + 1) * 2 ^ (r' + 1) :=
          Nat.mul_lt_mul_of_pos_left (hsum_range (r' + 1)) (by positivity)
        have hpow_le : 2 ^ ((r' + 1) + 1) * 2 ^ (r' + 1) ≤ 2 ^ (2 * (r' + 2)) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        exact lt_of_le_of_lt hp_le (lt_of_eq_of_lt huniv_eq (lt_of_lt_of_le hmul_lt hpow_le))
      have hpow_le : 2 ^ (2 * (r' + 2)) ≤ 2 ^ (2 * (p : ℕ).factorization 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hp_mem' := mem_twoPowTwoValCompl_iff.mp hp_mem
      omega

/-- Lacunary $4^k$-based norm-divergent `IP`-set on the first coordinate of `Fin d → ℤ` (`0 < d`),
having upper Banach density zero. -/
def lacunaryPowFourIPSet (d : ℕ) (hd : 0 < d) : Set (Fin d → ℤ) :=
  {s : Fin d → ℤ | Hindman.FS (fun k i ↦ if i = ⟨0, hd⟩ then (4 ^ k : ℤ) else 0) s}

private lemma three_mul_sum_pow_four_add_one (m : ℕ) :
    3 * (∑ k ∈ Finset.range m, (4 : ℕ) ^ k) + 1 = 4 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, pow_succ]; omega

private lemma sum_pow_four_sdiff_ge {m : ℕ} {H₁ H₂ : Finset ℕ}
    (hne : H₁.filter (fun k ↦ m ≤ k) ≠ H₂.filter (fun k ↦ m ≤ k)) :
    (4 ^ m : ℤ) - ∑ k ∈ Finset.range m, (4 ^ k : ℤ) ≤
      |(∑ k ∈ H₁, (4 ^ k : ℤ)) - (∑ k ∈ H₂, (4 ^ k : ℤ))| := by
  let D : Finset ℕ := symmDiff (H₁.filter fun k ↦ m ≤ k) (H₂.filter fun k ↦ m ≤ k)
  have hD_ne : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hE ↦
    hne (Finset.symmDiff_eq_empty.mp hE)
  let k₀ : ℕ := D.max' hD_ne
  have hk₀_mem : k₀ ∈ D := D.max'_mem hD_ne
  have hk₀_ge : m ≤ k₀ := by
    rcases Finset.mem_symmDiff.mp hk₀_mem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact (Finset.mem_filter.mp h).2
  have htop : ∀ k, k₀ < k → (k ∈ H₁ ↔ k ∈ H₂) := fun k hk ↦ by
    by_contra hdiff
    have hkD : k ∈ D := by
      have hmk : m ≤ k := le_trans hk₀_ge hk.le
      rw [Finset.mem_symmDiff]
      by_cases h1 : k ∈ H₁
      · left; exact ⟨Finset.mem_filter.mpr ⟨h1, hmk⟩,
          fun h2 ↦ hdiff (iff_of_true h1 (Finset.mem_filter.mp h2).1)⟩
      · right; refine ⟨Finset.mem_filter.mpr ⟨?_, hmk⟩, fun h1' ↦ h1 (Finset.mem_filter.mp h1').1⟩
        by_contra h2
        exact hdiff ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
    exact absurd (D.le_max' k hkD) (not_le_of_gt hk)
  have hstep : ∀ A B : Finset ℕ, k₀ ∈ A → k₀ ∉ B → (∀ k, k₀ < k → (k ∈ A ↔ k ∈ B)) →
      (4 ^ k₀ : ℤ) - ∑ k ∈ Finset.range k₀, (4 ^ k : ℤ) ≤
        |(∑ k ∈ A, (4 ^ k : ℤ)) - (∑ k ∈ B, (4 ^ k : ℤ))| := by
    intro A B hkA hkB htop'
    have hsplit : (∑ k ∈ A, (4 ^ k : ℤ)) - (∑ k ∈ B, (4 ^ k : ℤ)) =
        (∑ k ∈ A \ B, (4 ^ k : ℤ)) - (∑ k ∈ B \ A, (4 ^ k : ℤ)) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)),
        ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := B)),
        Finset.sdiff_inter_self_right, Finset.sdiff_inter_self_left]
      ring
    have hkA_sdiff : k₀ ∈ A \ B := Finset.mem_sdiff.mpr ⟨hkA, hkB⟩
    have hge_A : (4 ^ k₀ : ℤ) ≤ ∑ k ∈ A \ B, (4 ^ k : ℤ) :=
      Finset.single_le_sum (fun _ _ ↦ by positivity) hkA_sdiff
    have hle_B : ∑ k ∈ B \ A, (4 ^ k : ℤ) ≤ ∑ k ∈ Finset.range k₀, (4 ^ k : ℤ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ by positivity)
      obtain ⟨hkB', hkA'⟩ := Finset.mem_sdiff.mp hk
      refine Finset.mem_range.mpr ?_
      by_contra! hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hkA' hkA
      · exact hkA' ((htop' k hgt).mpr hkB')
    have h3 : (3 : ℤ) * (∑ k ∈ Finset.range k₀, (4 ^ k : ℤ)) + 1 = (4 ^ k₀ : ℤ) := by
      exact_mod_cast three_mul_sum_pow_four_add_one k₀
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range k₀, (4 ^ k : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hpos : 0 ≤ (∑ k ∈ A, (4 ^ k : ℤ)) - (∑ k ∈ B, (4 ^ k : ℤ)) := by
      rw [hsplit]
      linarith
    rw [abs_of_nonneg hpos, hsplit]
    linarith
  have hlower : (4 ^ m : ℤ) - ∑ k ∈ Finset.range m, (4 ^ k : ℤ) ≤
      (4 ^ k₀ : ℤ) - ∑ k ∈ Finset.range k₀, (4 ^ k : ℤ) := by
    have h3m : (3 : ℤ) * (∑ k ∈ Finset.range m, (4 ^ k : ℤ)) + 1 = (4 ^ m : ℤ) := by
      exact_mod_cast three_mul_sum_pow_four_add_one m
    have h3k : (3 : ℤ) * (∑ k ∈ Finset.range k₀, (4 ^ k : ℤ)) + 1 = (4 ^ k₀ : ℤ) := by
      exact_mod_cast three_mul_sum_pow_four_add_one k₀
    have hpow : (4 ^ m : ℤ) ≤ 4 ^ k₀ := by exact_mod_cast Nat.pow_le_pow_right (by omega) hk₀_ge
    linarith
  rcases Finset.mem_symmDiff.mp hk₀_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hlower.trans (hstep H₁ H₂ (Finset.mem_filter.mp h1).1
      (fun hk ↦ h2 (Finset.mem_filter.mpr ⟨hk, hk₀_ge⟩)) htop)
  · rw [abs_sub_comm]
    exact hlower.trans (hstep H₂ H₁ (Finset.mem_filter.mp h1).1
      (fun hk ↦ h2 (Finset.mem_filter.mpr ⟨hk, hk₀_ge⟩)) (fun k hk ↦ (htop k hk).symm))

/-- Separating `Set.IsAlmostIP0Star` / `Set.IsAlmostIPStar` from `Set.IsNormDivIPStar` /
`Set.IsIP0Star` on `Fin d → ℤ` (`0 < d`). -/
theorem isAlmostIP0Star_and_not_isNormDivIPStar_compl_lacunaryPowFourIPSet {d : ℕ}
    (hd : 0 < d) :
    ((lacunaryPowFourIPSet d hd)ᶜ).IsAlmostIP0Star ∧
      ¬ ((lacunaryPowFourIPSet d hd)ᶜ).IsNormDivIPStar := by
  classical
  let F := lacunaryPowFourIPSet d hd
  let v : Stream' (Fin d → ℤ) := fun k i ↦ if i = ⟨0, hd⟩ then (4 ^ k : ℤ) else 0
  have hF_ip : F.IsNormDivIPSet := by
    refine ⟨v, Filter.tendsto_atTop_atTop.mpr fun R ↦ ?_, fun _ hs ↦ hs⟩
    obtain ⟨K, hK⟩ := exists_nat_gt R
    refine ⟨K, fun k hk ↦ ?_⟩
    have hle : ‖v.get k ⟨0, hd⟩‖ ≤ ‖v.get k‖ := norm_le_pi_norm (v.get k) ⟨0, hd⟩
    have hv0 : v.get k ⟨0, hd⟩ = ((4 ^ k : ℕ) : ℤ) := by
      change (if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then (4 ^ k : ℤ) else 0) = _
      simp
    have hvk : ‖v.get k ⟨0, hd⟩‖ = ((4 ^ k : ℕ) : ℝ) := by rw [hv0, Int.norm_natCast]
    have hpow : (k : ℕ) ≤ 4 ^ k := Nat.le_of_lt (Nat.lt_pow_self (by omega))
    have hk_real : R < ((4 ^ k : ℕ) : ℝ) := by
      have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have : (k : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hpow
      linarith
    linarith
  have hF_dens : Dynamics.upperBanachDensityZN F = 0 := by
    refine le_antisymm ?_ (Dynamics.upperBanachDensityZN_nonneg F)
    refine (Dynamics.upperBanachDensityZN_le_iff F).mpr fun a ↦ ?_
    rw [Dynamics.seqUpperDensity_def]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine Filter.limsup_le_of_le (Dynamics.isCoboundedUnder_cubeDensity F a) ?_
    rw [Filter.eventually_atTop]
    obtain ⟨N₀, _⟩ := exists_nat_gt (8 / ε ^ 2)
    refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
    let L : ℕ := 2 * n + 1
    let m : ℕ := Nat.clog 4 (2 * L)
    have hm_ge : 2 * L ≤ 4 ^ m := Nat.le_pow_clog (by omega) (2 * L)
    have hm_pos : 0 < m := Nat.clog_pos (by omega) (by dsimp only [L]; omega)
    have hm_lt : 4 ^ (m - 1) < 2 * L :=
      Nat.pow_pred_clog_lt_self 4 (x := 2 * L) (show 1 < 2 * (2 * n + 1) by omega)
    have hm_upper : 4 ^ m < 8 * L := by
      calc 4 ^ m = 4 * 4 ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_add, pow_one, mul_comm]
        _ < 4 * (2 * L) := Nat.mul_lt_mul_of_pos_left hm_lt (by omega)
        _ = 8 * L := by ring
    let U : Finset (Fin d → ℤ) := (Dynamics.cubeWindow d n).filter fun z ↦ z + a n ∈ F
    have hU_card : U.card ≤ 2 ^ m := by
      by_cases hU : U.Nonempty
      · obtain ⟨z₀, hz₀⟩ := hU
        obtain ⟨H₀, _, hH₀⟩ := Hindman.fs_iff_exists_finsetSum.mp (Finset.mem_filter.mp hz₀).2
        let T₀ : Finset ℕ := H₀.filter fun k ↦ m ≤ k
        let extract : (Fin d → ℤ) → Finset ℕ := fun z ↦
          if hz : z ∈ U then
            (Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
              (Finset.mem_filter.mp hz).2)).filter (· < m)
          else ∅
        have hextract_spec : ∀ z (hz : z ∈ U),
            (Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
              (Finset.mem_filter.mp hz).2)).filter (fun k ↦ m ≤ k) = T₀ := fun z hz ↦ by
          let H := Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
            (Finset.mem_filter.mp hz).2)
          have hH_sum : ∑ k ∈ H, v.get k = z + a n :=
            (Classical.choose_spec (Hindman.fs_iff_exists_finsetSum.mp
              (Finset.mem_filter.mp hz).2)).2
          by_contra hdiff
          have hgap := sum_pow_four_sdiff_ge hdiff
          have hz_val : (z + a n) ⟨0, hd⟩ = ∑ k ∈ H, (4 ^ k : ℤ) := by
            rw [← hH_sum, Finset.sum_apply]
            exact Finset.sum_congr rfl fun k _ ↦ by
              change (if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then (4 ^ k : ℤ) else 0) = _; simp
          have hz₀_val : (z₀ + a n) ⟨0, hd⟩ = ∑ k ∈ H₀, (4 ^ k : ℤ) := by
            rw [← hH₀, Finset.sum_apply]
            exact Finset.sum_congr rfl fun k _ ↦ by
              change (if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then (4 ^ k : ℤ) else 0) = _; simp
          have hz_win := (Dynamics.mem_cubeWindow_iff.mp (Finset.mem_filter.mp hz).1) ⟨0, hd⟩
          have hz₀_win := (Dynamics.mem_cubeWindow_iff.mp (Finset.mem_filter.mp hz₀).1) ⟨0, hd⟩
          have hwin_diff : |(z + a n) ⟨0, hd⟩ - (z₀ + a n) ⟨0, hd⟩| ≤ 2 * (n : ℤ) := by
            have heq : (z + a n) ⟨0, hd⟩ - (z₀ + a n) ⟨0, hd⟩ = z ⟨0, hd⟩ - z₀ ⟨0, hd⟩ := by
              simp [Pi.add_apply]
            have hz1 : |z ⟨0, hd⟩| ≤ (n : ℤ) := abs_le.mpr hz_win
            have hz2 : |z₀ ⟨0, hd⟩| ≤ (n : ℤ) := abs_le.mpr hz₀_win
            rw [heq]
            exact (abs_sub _ _).trans (by linarith)
          rw [hz_val, hz₀_val] at hwin_diff
          have hgap' : (4 ^ m : ℤ) - ∑ k ∈ Finset.range m, (4 ^ k : ℤ) ≤
              |(∑ k ∈ H, (4 ^ k : ℤ)) - (∑ k ∈ H₀, (4 ^ k : ℤ))| := hgap
          have h3m : (3 : ℤ) * (∑ k ∈ Finset.range m, (4 ^ k : ℤ)) + 1 = (4 ^ m : ℤ) := by
            exact_mod_cast three_mul_sum_pow_four_add_one m
          have hm_z : (2 * (2 * (n : ℤ) + 1) : ℤ) ≤ (4 ^ m : ℤ) := by exact_mod_cast hm_ge
          have hsum_nn : (0 : ℤ) ≤ ∑ k ∈ Finset.range m, (4 ^ k : ℤ) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          linarith
        have hextract_inj : Set.InjOn extract U := fun z₁ hz₁ z₂ hz₂ heq ↦ by
          have hz₁' : z₁ ∈ U := hz₁
          have hz₂' : z₂ ∈ U := hz₂
          let H₁ := Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
            (Finset.mem_filter.mp hz₁').2)
          let H₂ := Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
            (Finset.mem_filter.mp hz₂').2)
          have hH₁_sum : ∑ k ∈ H₁, v.get k = z₁ + a n :=
            (Classical.choose_spec (Hindman.fs_iff_exists_finsetSum.mp
              (Finset.mem_filter.mp hz₁').2)).2
          have hH₂_sum : ∑ k ∈ H₂, v.get k = z₂ + a n :=
            (Classical.choose_spec (Hindman.fs_iff_exists_finsetSum.mp
              (Finset.mem_filter.mp hz₂').2)).2
          have hsplit : ∀ H : Finset ℕ, H = H.filter (· < m) ∪ H.filter (fun k ↦ m ≤ k) := by
            intro H; ext k
            simp only [Finset.mem_union, Finset.mem_filter]
            rcases Nat.lt_or_ge k m with hkm | hkm <;> simp [hkm, not_le_of_gt, not_lt_of_ge]
          have hlt_eq : H₁.filter (· < m) = H₂.filter (· < m) := by
            dsimp only [extract] at heq
            split_ifs at heq
            exact heq
          have hH_eq : H₁ = H₂ := by
            rw [hsplit H₁, hsplit H₂, hlt_eq, hextract_spec z₁ hz₁', hextract_spec z₂ hz₂']
          exact add_right_cancel (by rw [← hH₁_sum, ← hH₂_sum, hH_eq])
        calc U.card
            = (U.image extract).card := (Finset.card_image_of_injOn hextract_inj).symm
          _ ≤ (Finset.range m).powerset.card := Finset.card_le_card fun S hS ↦ by
              rw [Finset.mem_image] at hS
              obtain ⟨z, hz, rfl⟩ := hS
              rw [Finset.mem_powerset]
              intro k hk
              dsimp only [extract] at hk
              split_ifs at hk
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
          _ = 2 ^ m := by simp
      · rw [Finset.not_nonempty_iff_eq_empty] at hU
        rw [hU, Finset.card_empty]; exact Nat.zero_le _
    have hwin_ge : (L : ℝ) ≤ ((Dynamics.cubeWindow d n).card : ℝ) := by
      rw [Dynamics.card_cubeWindow]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by dsimp only [L]; exact_mod_cast (by omega : 1 ≤ 2 * n + 1)
      have hL_eq : (L : ℝ) = 2 * (n : ℝ) + 1 := by dsimp only [L]; push_cast; ring
      simpa [hL_eq] using pow_le_pow_right₀ hL1 hd
    have hsq_lt : (Dynamics.cubeDensity F n (a n)) ^ 2 < ε ^ 2 := by
      rw [Dynamics.cubeDensity_def]
      have hL_pos : (0 : ℝ) < (L : ℝ) := by dsimp only [L]; positivity
      have hwin_pos : (0 : ℝ) < ((Dynamics.cubeWindow d n).card : ℝ) := by
        rw [Dynamics.card_cubeWindow]; positivity
      have hcd_le : (((Dynamics.cubeWindow d n).filter (fun x ↦ x + a n ∈ F)).card : ℝ) /
          ((Dynamics.cubeWindow d n).card : ℝ) ≤ (2 ^ m : ℝ) / (L : ℝ) :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hU_card) hwin_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hL_pos hwin_ge)
      have hpow_le := pow_le_pow_left₀ (by positivity) hcd_le 2
      have hm_real : ((2 ^ m : ℝ) / (L : ℝ)) ^ 2 < 8 / (L : ℝ) := by
        have h4m : ((2 : ℝ) ^ m) ^ 2 = (4 ^ m : ℝ) := by
          rw [← pow_mul, show m * 2 = 2 * m by ring, pow_mul]; norm_num
        rw [div_pow, h4m, div_lt_div_iff₀ (by positivity) hL_pos]
        have hm_upper_real : (4 ^ m : ℝ) < 8 * (L : ℝ) := by exact_mod_cast hm_upper
        nlinarith
      have h8_lt : 8 / (L : ℝ) < ε ^ 2 := by
        have hL_gt : 8 / ε ^ 2 < (L : ℝ) := by
          have hN_le : (N₀ + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hnL : (n : ℝ) ≤ (L : ℝ) := by dsimp only [L]; push_cast; linarith
          linarith
        rw [div_lt_iff₀ hL_pos]
        linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hL_gt]
      exact lt_of_le_of_lt hpow_le (lt_trans hm_real h8_lt)
    by_contra! hge
    have := pow_le_pow_left₀ hε.le hge.le 2
    linarith
  refine ⟨⟨F, hF_dens, by simpa [F] using isIP0Star_univ⟩, fun hstar ↦ ?_⟩
  obtain ⟨x, hxFc, hxF⟩ := hstar hF_ip
  exact hxFc hxF

end SeparationWitnesses

end Set
