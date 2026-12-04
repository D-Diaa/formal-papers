module

public import PaperLib.Combinatorics.IPSet.AlmostIP
public import PaperLib.Combinatorics.Ramsey.VIP.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Almost-`VIP_0*` Sets, Dual Filter, and Separation Witnesses

This module develops almost-$\mathrm{VIP}_0^*$ sets ($\mathrm{A}\text{-}\mathrm{VIP}_0^*$) on
integer lattices `Fin d → ℤ` modulo sets of upper Banach density zero
(`Dynamics.upperBanachDensityZN`), extending `PaperLib.Combinatorics.Ramsey.VIP.Basic` and
`PaperLib.Combinatorics.IPSet.AlmostIP`:

1. **Almost-$\mathrm{VIP}_0^*$ sets and dual filter (`PaperLib.Set.IsAlmostVIP0Star`,
   `PaperLib.Set.almostVIP0StarFilter`)**:
   - Subsets `E : Set (Fin d → ℤ)` for which there exists `F : Set (Fin d → ℤ)` with
     `Dynamics.upperBanachDensityZN F = 0` such that `PaperLib.Set.IsVIP0Star (E ∪ F)`.
   - Upward closure (`PaperLib.Set.IsAlmostVIP0Star.mono`), inclusion from
     `PaperLib.Set.IsVIP0Star` (`PaperLib.Set.IsVIP0Star.isAlmostVIP0Star`), stability under adding
     or deleting sets of upper Banach density `0`
     (`PaperLib.Set.IsAlmostVIP0Star.of_union_upperBanachDensityZN_eq_zero`,
     `PaperLib.Set.IsAlmostVIP0Star.diff_of_upperBanachDensityZN_eq_zero`), negation invariance
     (`PaperLib.Set.IsAlmostVIP0Star.neg`), and unconditional implications to
     `_root_.Set.IsAlmostIP0Star`, `_root_.Set.IsAlmostIPStar`, `_root_.Set.IsAddSyndeticSet`
     (`0 < d`), and positive upper Banach density
     (`PaperLib.Set.IsAlmostVIP0Star.upperBanachDensityZN_pos` for `0 < d`).
   - Binary and finite intersection closure (`PaperLib.Set.IsAlmostVIP0Star.inter`,
     `PaperLib.Set.IsAlmostVIP0Star.biInter_finset`) via subadditivity of
     `Dynamics.upperBanachDensityZN` and Graham--Rothschild intersection closure of
     `PaperLib.Set.IsVIP0Star`.
   - The proper filter `PaperLib.Set.almostVIP0StarFilter d`
     (`PaperLib.Set.almostVIP0StarFilter_neBot` for all `d : ℕ`) and filter comparisons with
     `PaperLib.Set.vip0StarFilter`, `_root_.Set.almostIP0StarFilter`, and
     `_root_.Set.almostIPStarFilter`.
2. **Concrete witnesses and strict separations**:
   - Congruence subgroups `m • ℤ^d` (`0 < m`) punctured by any zero-Banach-density set are
     `PaperLib.Set.IsAlmostVIP0Star`; in particular `{0}ᶜ` and `(m • ℤ^d) \ {0}`
     (`2 ≤ m`, `0 < d`) are `PaperLib.Set.IsAlmostVIP0Star` yet fail `PaperLib.Set.IsVIP0Star`
     (and `_root_.Set.IsIPStar`).
   - The positive parabola complement `PaperLib.Set.parabolaCompl` on `Fin 2 → ℤ` satisfies
     `Dynamics.upperBanachDensityZN PaperLib.Set.parabolaComplᶜ = 0` and therefore contains `0` and
     is `PaperLib.Set.IsAlmostVIP0Star` (as well as `PaperLib.Set.IsVIPkrStar 1 2`,
     `_root_.Set.IsIPrStar 2`, `_root_.Set.IsIPStar`, and `_root_.Set.IsNormDivIPStar`), yet fails
     `PaperLib.Set.IsVIP0Star`, giving strict filter separation
     `PaperLib.Set.almostVIP0StarFilter d < PaperLib.Set.vip0StarFilter (Fin d → ℤ)` for all
     `0 < d`.
   - `_root_.Set.evenFirstCoordSet d hd` (`0 < d`) is `PaperLib.Set.IsVIP0Star` (hence
     `PaperLib.Set.IsAlmostVIP0Star`), whereas its translate `_root_.Set.oddFirstCoordSet d hd` is
     `_root_.Set.IsAddSyndeticSet` yet fails `PaperLib.Set.IsAlmostVIP0Star`, establishing both
     strict separation from syndeticity and failure of translation invariance.
   - The lacunary finite-sums set `_root_.Set.lacunaryPowFourIPSet d hd` (`0 < d`) satisfies
     `Dynamics.upperBanachDensityZN (_root_.Set.lacunaryPowFourIPSet d hd) = 0`, so its complement
     is `PaperLib.Set.IsAlmostVIP0Star` (and contains `0`) while failing
     `_root_.Set.IsNormDivIPStar`, `_root_.Set.IsIP0Star`, `_root_.Set.IsIPStar`, and
     `PaperLib.Set.IsVIP0Star`.

## Main declarations

- `PaperLib.Set.IsAlmostVIP0Star`, `PaperLib.Set.isAlmostVIP0Star_def`,
  `PaperLib.Set.isAlmostVIP0Star_iff`, `PaperLib.Set.IsAlmostVIP0Star.mono`,
  `PaperLib.Set.IsVIP0Star.isAlmostVIP0Star`, `PaperLib.Set.isAlmostVIP0Star_univ`,
  `PaperLib.Set.IsAlmostVIP0Star.of_union_upperBanachDensityZN_eq_zero`,
  `PaperLib.Set.IsAlmostVIP0Star.diff_of_upperBanachDensityZN_eq_zero`,
  `PaperLib.Set.IsVIP0Star.diff_of_upperBanachDensityZN_eq_zero`,
  `PaperLib.Set.IsAlmostVIP0Star.neg`, `PaperLib.Set.IsAlmostVIP0Star.isAlmostIP0Star`,
  `PaperLib.Set.IsAlmostVIP0Star.isAlmostIPStar`, `PaperLib.Set.IsAlmostVIP0Star.isAddSyndeticSet`,
  `PaperLib.Set.IsAlmostVIP0Star.upperBanachDensityZN_pos`,
  `PaperLib.Set.not_isAlmostVIP0Star_empty`, `PaperLib.Set.IsAlmostVIP0Star.inter`,
  `PaperLib.Set.IsAlmostVIP0Star.biInter_finset`.
- `PaperLib.Set.almostVIP0StarFilter`, `PaperLib.Set.mem_almostVIP0StarFilter_iff`,
  `PaperLib.Set.almostVIP0StarFilter_neBot`,
  `PaperLib.Set.almostVIP0StarFilter_le_vip0StarFilter`,
  `PaperLib.Set.almostIP0StarFilter_le_almostVIP0StarFilter`,
  `PaperLib.Set.almostIPStarFilter_le_almostVIP0StarFilter`,
  `PaperLib.Set.almostVIP0StarFilter_lt_vip0StarFilter`.
- `PaperLib.Set.upperBanachDensityZN_compl_parabolaCompl`,
  `PaperLib.Set.isAlmostVIP0Star_parabolaCompl`, `PaperLib.Set.isVIP0Star_evenFirstCoordSet`,
  `PaperLib.Set.isAddSyndeticSet_and_not_isAlmostVIP0Star_oddFirstCoordSet`,
  `PaperLib.Set.exists_isAlmostVIP0Star_not_vadd`,
  `PaperLib.Set.upperBanachDensityZN_lacunaryPowFourIPSet`,
  `PaperLib.Set.isAlmostVIP0Star_compl_lacunaryPowFourIPSet`,
  `PaperLib.Set.exists_isAlmostVIP0Star_not_isNormDivIPStar`.
-/

public section

open scoped Finset Pointwise

namespace PaperLib.Set

open _root_.Set

/-! ### 1. Almost-`VIP_0*` Sets and Dual Filter -/

section AlmostVIP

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

private lemma zero_notMem_of_upperBanachDensityZN_eq_zero_dim_zero {F : Set (Fin 0 → ℤ)}
    (hF0 : Dynamics.upperBanachDensityZN F = 0) : (0 : Fin 0 → ℤ) ∉ F := by
  intro h0
  have hcd : ∀ n : ℕ, Dynamics.cubeDensity F n 0 = 1 := fun n ↦ by
    classical
    rw [Dynamics.cubeDensity_def, Dynamics.card_cubeWindow, pow_zero]
    have hsub : Dynamics.cubeWindow 0 n ⊆
        (Dynamics.cubeWindow 0 n).filter (fun x ↦ x + 0 ∈ F) := fun x hx ↦ by
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hx0 : x + 0 = 0 := Subsingleton.elim _ _
      rwa [hx0]
    have hcard_le : (Dynamics.cubeWindow 0 n).card ≤
        ((Dynamics.cubeWindow 0 n).filter (fun x ↦ x + 0 ∈ F)).card :=
      Finset.card_le_card hsub
    have hcard_ge : ((Dynamics.cubeWindow 0 n).filter (fun x ↦ x + 0 ∈ F)).card ≤ 1 := by
      simpa [Dynamics.card_cubeWindow] using Finset.card_filter_le (Dynamics.cubeWindow 0 n)
        (fun x ↦ x + 0 ∈ F)
    have hcard0 : (Dynamics.cubeWindow 0 n).card = 1 := by simp [Dynamics.card_cubeWindow]
    have hfilt : ((Dynamics.cubeWindow 0 n).filter (fun x ↦ x + 0 ∈ F)).card = 1 := by omega
    rw [hfilt]; norm_num
  have hseq : Dynamics.seqUpperDensity F 0 = 1 := by
    rw [Dynamics.seqUpperDensity_def]
    have hfun : (fun n : ℕ ↦ Dynamics.cubeDensity F n ((0 : ℕ → Fin 0 → ℤ) n)) = fun _ ↦ 1 :=
      funext hcd
    rw [hfun, Filter.limsup_const]
  have hle := Dynamics.seqUpperDensity_le_upperBanachDensityZN F 0
  linarith

/-- Reflection invariance of `PaperLib.Set.IsVIP0Star` in any additive commutative group `H`. -/
theorem IsVIP0Star.neg {H : Type*} [AddCommGroup H] {E : Set H} (hE : IsVIP0Star E) :
    IsVIP0Star (-E) := by
  intro k
  obtain ⟨r, hr, hkr⟩ := hE k
  refine ⟨r, hr, fun D ⟨φ, hpoly, h0, hsub⟩ ↦ ?_⟩
  have hneg_D : IsVIPkrSet k r (-D) := by
    refine ⟨-φ, hpoly.neg, by simp [h0], ?_⟩
    rintro x ⟨α, hα, rfl⟩
    exact _root_.Set.mem_neg.mpr (by simpa using hsub ⟨α, hα, rfl⟩)
  obtain ⟨x, hxE, hxD⟩ := hkr hneg_D
  exact ⟨-x, by simpa using hxE, _root_.Set.mem_neg.mp hxD⟩

/-- A subset `E : Set (Fin d → ℤ)` is *almost `VIP_0*`* (`A-VIP_0*`) if there exists a set
`F : Set (Fin d → ℤ)` of upper Banach density `0` (`Dynamics.upperBanachDensityZN F = 0`) such
that `PaperLib.Set.IsVIP0Star (E ∪ F)`. -/
@[expose] def IsAlmostVIP0Star {d : ℕ} (E : Set (Fin d → ℤ)) : Prop :=
  ∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ IsVIP0Star (E ∪ F)

/-- Definitional equality for `PaperLib.Set.IsAlmostVIP0Star`. -/
theorem isAlmostVIP0Star_def {d : ℕ} (E : Set (Fin d → ℤ)) :
    IsAlmostVIP0Star E =
      (∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ IsVIP0Star (E ∪ F)) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Set.IsAlmostVIP0Star`. -/
@[grind =]
theorem isAlmostVIP0Star_iff {d : ℕ} {E : Set (Fin d → ℤ)} :
    IsAlmostVIP0Star E ↔
      ∃ F : Set (Fin d → ℤ), Dynamics.upperBanachDensityZN F = 0 ∧ IsVIP0Star (E ∪ F) :=
  Iff.rfl

/-- Supersets of `A-VIP_0*`-sets are `A-VIP_0*`-sets. -/
theorem IsAlmostVIP0Star.mono {d : ℕ} {E₁ E₂ : Set (Fin d → ℤ)} (h : IsAlmostVIP0Star E₁)
    (hE : E₁ ⊆ E₂) : IsAlmostVIP0Star E₂ := by
  obtain ⟨F, hF0, hFvip⟩ := h
  exact ⟨F, hF0, hFvip.mono (_root_.Set.union_subset_union_left F hE)⟩

/-- Every `VIP_0*`-set on `Fin d → ℤ` is `A-VIP_0*`. -/
theorem IsVIP0Star.isAlmostVIP0Star {d : ℕ} {E : Set (Fin d → ℤ)} (hE : IsVIP0Star E) :
    IsAlmostVIP0Star E :=
  ⟨∅, Dynamics.upperBanachDensityZN_empty, by simpa using hE⟩

/-- `_root_.Set.univ` is `A-VIP_0*` on `Fin d → ℤ`. -/
theorem isAlmostVIP0Star_univ (d : ℕ) : IsAlmostVIP0Star (_root_.Set.univ : Set (Fin d → ℤ)) :=
  (isVIP0Star_univ).isAlmostVIP0Star

/-- The complement of any zero-Banach-density subset of `Fin d → ℤ` is `A-VIP_0*`. -/
theorem isAlmostVIP0Star_compl_of_upperBanachDensityZN_eq_zero {d : ℕ} {F : Set (Fin d → ℤ)}
    (hF0 : Dynamics.upperBanachDensityZN F = 0) : IsAlmostVIP0Star Fᶜ :=
  ⟨F, hF0, by simpa [_root_.Set.compl_union_self] using isVIP0Star_univ⟩

/-- Deleting or adjoining a zero-Banach-density set `F` preserves `A-VIP_0*`: if `E ∪ F` is
`A-VIP_0*` and `d*(F) = 0`, then `E` is `A-VIP_0*`. -/
theorem IsAlmostVIP0Star.of_union_upperBanachDensityZN_eq_zero {d : ℕ} {E F : Set (Fin d → ℤ)}
    (hEF : IsAlmostVIP0Star (E ∪ F)) (hF0 : Dynamics.upperBanachDensityZN F = 0) :
    IsAlmostVIP0Star E := by
  obtain ⟨G, hG0, hvip⟩ := hEF
  refine ⟨F ∪ G, upperBanachDensityZN_union_eq_zero hF0 hG0, ?_⟩
  simpa [_root_.Set.union_assoc] using hvip

/-- Equivalence characterization for `PaperLib.Set.IsAlmostVIP0Star` modulo a zero-Banach-density
union. -/
theorem isAlmostVIP0Star_union_iff_of_upperBanachDensityZN_eq_zero {d : ℕ} {E F : Set (Fin d → ℤ)}
    (hF0 : Dynamics.upperBanachDensityZN F = 0) :
    IsAlmostVIP0Star (E ∪ F) ↔ IsAlmostVIP0Star E :=
  ⟨fun hEF ↦ hEF.of_union_upperBanachDensityZN_eq_zero hF0,
    fun hE ↦ hE.mono _root_.Set.subset_union_left⟩

/-- Deleting a zero-Banach-density set `F` from an `A-VIP_0*`-set yields an `A-VIP_0*`-set. -/
theorem IsAlmostVIP0Star.diff_of_upperBanachDensityZN_eq_zero {d : ℕ} {E F : Set (Fin d → ℤ)}
    (hE : IsAlmostVIP0Star E) (hF0 : Dynamics.upperBanachDensityZN F = 0) :
    IsAlmostVIP0Star (E \ F) := by
  refine IsAlmostVIP0Star.of_union_upperBanachDensityZN_eq_zero ?_ hF0
  rw [_root_.Set.sdiff_union_self]
  exact hE.mono _root_.Set.subset_union_left

/-- Equivalence characterization for `PaperLib.Set.IsAlmostVIP0Star` modulo a zero-Banach-density
difference. -/
theorem isAlmostVIP0Star_diff_iff_of_upperBanachDensityZN_eq_zero {d : ℕ} {E F : Set (Fin d → ℤ)}
    (hF0 : Dynamics.upperBanachDensityZN F = 0) :
    IsAlmostVIP0Star (E \ F) ↔ IsAlmostVIP0Star E :=
  ⟨fun h ↦ h.mono _root_.Set.sdiff_subset, fun h ↦ h.diff_of_upperBanachDensityZN_eq_zero hF0⟩

/-- Deleting a zero-Banach-density set `F` from a `VIP_0*`-set yields an `A-VIP_0*`-set. -/
theorem IsVIP0Star.diff_of_upperBanachDensityZN_eq_zero {d : ℕ} {E F : Set (Fin d → ℤ)}
    (hE : IsVIP0Star E) (hF0 : Dynamics.upperBanachDensityZN F = 0) :
    IsAlmostVIP0Star (E \ F) :=
  hE.isAlmostVIP0Star.diff_of_upperBanachDensityZN_eq_zero hF0

/-- Negation invariance of `A-VIP_0*`-sets on `Fin d → ℤ`. -/
theorem IsAlmostVIP0Star.neg {d : ℕ} {E : Set (Fin d → ℤ)} (hE : IsAlmostVIP0Star E) :
    IsAlmostVIP0Star (-E) := by
  obtain ⟨F, hF0, hFvip⟩ := hE
  refine ⟨-F, by simpa [Dynamics.upperBanachDensityZN_neg] using hF0, ?_⟩
  have hunion : -E ∪ -F = -(E ∪ F) := by ext x; simp
  rw [hunion]
  exact hFvip.neg

/-- Every `A-VIP_0*`-set on `Fin d → ℤ` is `A-IP_0*` (`_root_.Set.IsAlmostIP0Star`). -/
theorem IsAlmostVIP0Star.isAlmostIP0Star {d : ℕ} {E : Set (Fin d → ℤ)} (hE : IsAlmostVIP0Star E) :
    E.IsAlmostIP0Star := by
  obtain ⟨F, hF0, hFvip⟩ := hE
  obtain ⟨r, _, hr⟩ := hFvip.exists_isIPrStar
  exact ⟨F, hF0, hr.isDistinctIPrStar.isIP0Star⟩

/-- Every `A-VIP_0*`-set on `Fin d → ℤ` is `A-IP*` (`_root_.Set.IsAlmostIPStar`). -/
theorem IsAlmostVIP0Star.isAlmostIPStar {d : ℕ} {E : Set (Fin d → ℤ)} (hE : IsAlmostVIP0Star E) :
    E.IsAlmostIPStar :=
  hE.isAlmostIP0Star.isAlmostIPStar

/-- Whenever `0 < d`, every `A-VIP_0*`-set on `Fin d → ℤ` is additively syndetic. -/
theorem IsAlmostVIP0Star.isAddSyndeticSet {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : IsAlmostVIP0Star E) : E.IsAddSyndeticSet :=
  hE.isAlmostIP0Star.isAddSyndeticSet hd

/-- Whenever `0 < d`, every `A-VIP_0*`-set on `Fin d → ℤ` has strictly positive upper Banach
density. -/
theorem IsAlmostVIP0Star.upperBanachDensityZN_pos {d : ℕ} (hd : 0 < d) {E : Set (Fin d → ℤ)}
    (hE : IsAlmostVIP0Star E) : 0 < Dynamics.upperBanachDensityZN E :=
  hE.isAlmostIP0Star.upperBanachDensityZN_pos hd

/-- The empty set is never `A-VIP_0*` on `Fin d → ℤ` for any `d : ℕ`. -/
theorem not_isAlmostVIP0Star_empty (d : ℕ) : ¬ IsAlmostVIP0Star (∅ : Set (Fin d → ℤ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rintro ⟨F, hF0, hFvip⟩
    rw [_root_.Set.empty_union] at hFvip
    exact zero_notMem_of_upperBanachDensityZN_eq_zero_dim_zero hF0 hFvip.zero_mem
  · intro h
    have hpos := h.upperBanachDensityZN_pos hd
    rw [Dynamics.upperBanachDensityZN_empty] at hpos
    exact lt_irrefl 0 hpos

/-- Every `A-VIP_0*`-set on `Fin d → ℤ` is nonempty. -/
theorem IsAlmostVIP0Star.nonempty {d : ℕ} {E : Set (Fin d → ℤ)} (hE : IsAlmostVIP0Star E) :
    E.Nonempty := by
  by_contra h
  rw [_root_.Set.not_nonempty_iff_eq_empty] at h
  subst h
  exact not_isAlmostVIP0Star_empty d hE

/-- Binary intersection closure of `A-VIP_0*`-sets on `Fin d → ℤ`. -/
theorem IsAlmostVIP0Star.inter {d : ℕ} {E₁ E₂ : Set (Fin d → ℤ)} (h₁ : IsAlmostVIP0Star E₁)
    (h₂ : IsAlmostVIP0Star E₂) : IsAlmostVIP0Star (E₁ ∩ E₂) := by
  obtain ⟨F₁, hF₁, hVIP₁⟩ := h₁
  obtain ⟨F₂, hF₂, hVIP₂⟩ := h₂
  refine ⟨F₁ ∪ F₂, upperBanachDensityZN_union_eq_zero hF₁ hF₂,
    (hVIP₁.inter hVIP₂).mono fun x hx ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hx
  rcases hx₁ with h | h
  · rcases hx₂ with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl h)

/-- Finite intersection closure of `A-VIP_0*`-sets on `Fin d → ℤ`. -/
theorem IsAlmostVIP0Star.biInter_finset {ι : Type*} {d : ℕ} {s : Finset ι}
    {f : ι → Set (Fin d → ℤ)} (hf : ∀ i ∈ s, IsAlmostVIP0Star (f i)) :
    IsAlmostVIP0Star (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAlmostVIP0Star_univ d
  | @insert a s _ ih =>
    have hset : (⋂ i ∈ insert a s, f i) = f a ∩ (⋂ i ∈ s, f i) := by ext x; simp
    rw [hset]
    exact (hf a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The canonical proper filter of `A-VIP_0*`-sets on `Fin d → ℤ`. -/
@[expose] def almostVIP0StarFilter (d : ℕ) : Filter (Fin d → ℤ) where
  sets := {E : Set (Fin d → ℤ) | IsAlmostVIP0Star E}
  univ_sets := isAlmostVIP0Star_univ d
  sets_of_superset hE hEE' := hE.mono hEE'
  inter_sets h₁ h₂ := h₁.inter h₂

/-- Membership characterization for `PaperLib.Set.almostVIP0StarFilter`. -/
@[simp, grind =]
theorem mem_almostVIP0StarFilter_iff {d : ℕ} {E : Set (Fin d → ℤ)} :
    E ∈ almostVIP0StarFilter d ↔ IsAlmostVIP0Star E :=
  Iff.rfl

/-- `PaperLib.Set.almostVIP0StarFilter d` is non-trivial (`NeBot`) for every `d : ℕ`. -/
theorem almostVIP0StarFilter_neBot (d : ℕ) : (almostVIP0StarFilter d).NeBot :=
  ⟨fun hbot ↦ not_isAlmostVIP0Star_empty d (Filter.empty_mem_iff_bot.mpr hbot)⟩

/-- `PaperLib.Set.almostVIP0StarFilter d ≤ PaperLib.Set.vip0StarFilter (Fin d → ℤ)` (every
`VIP_0*`-set is `A-VIP_0*`). -/
theorem almostVIP0StarFilter_le_vip0StarFilter (d : ℕ) :
    almostVIP0StarFilter d ≤ vip0StarFilter (Fin d → ℤ) :=
  fun _ hE ↦ IsVIP0Star.isAlmostVIP0Star hE

/-- `_root_.Set.almostIP0StarFilter d ≤ PaperLib.Set.almostVIP0StarFilter d` (every
`A-VIP_0*`-set is `A-IP_0*`). -/
theorem almostIP0StarFilter_le_almostVIP0StarFilter (d : ℕ) :
    _root_.Set.almostIP0StarFilter d ≤ almostVIP0StarFilter d :=
  fun _ hE ↦ IsAlmostVIP0Star.isAlmostIP0Star hE

/-- `_root_.Set.almostIPStarFilter d ≤ PaperLib.Set.almostVIP0StarFilter d` (every `A-VIP_0*`-set is
`A-IP*`). -/
theorem almostIPStarFilter_le_almostVIP0StarFilter (d : ℕ) :
    _root_.Set.almostIPStarFilter d ≤ almostVIP0StarFilter d :=
  fun _ hE ↦ IsAlmostVIP0Star.isAlmostIPStar hE

end AlmostVIP

/-! ### 2. Concrete Witnesses and Strict Hierarchy Separations -/

section SeparationWitnesses

/-- Every congruence subgroup `m • ℤ^d` (`0 < m`) is `A-VIP_0*`. -/
theorem isAlmostVIP0Star_smul_univ {m d : ℕ} (hm : 0 < m) :
    IsAlmostVIP0Star (_root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y)) :=
  (isVIP0Star_smul_univ hm).isAlmostVIP0Star

/-- Every congruence subgroup `m • ℤ^d` (`0 < m`) punctured by any zero-Banach-density set `F`
remains `A-VIP_0*`. -/
theorem isAlmostVIP0Star_smul_univ_sdiff_of_upperBanachDensityZN_eq_zero {m d : ℕ} (hm : 0 < m)
    {F : Set (Fin d → ℤ)} (hF0 : Dynamics.upperBanachDensityZN F = 0) :
    IsAlmostVIP0Star (_root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y) \ F) :=
  (isVIP0Star_smul_univ hm).diff_of_upperBanachDensityZN_eq_zero hF0

/-- Whenever `0 < d`, the punctured lattice `({(0 : Fin d → ℤ)})ᶜ` is `A-VIP_0*`. -/
theorem isAlmostVIP0Star_compl_singleton_zero {d : ℕ} (hd : 0 < d) :
    IsAlmostVIP0Star ({(0 : Fin d → ℤ)}ᶜ : Set (Fin d → ℤ)) :=
  isAlmostVIP0Star_compl_of_upperBanachDensityZN_eq_zero
    (Dynamics.upperBanachDensityZN_singleton_zero hd)

/-- Whenever `0 < d`, `({(0 : Fin d → ℤ)})ᶜ` is `A-VIP_0*`, `IP_0*`, and norm-divergent `IP*`,
yet fails `VIP_0*` and unrestricted `IP*`. -/
theorem exists_isAlmostVIP0Star_and_isIP0Star_not_isVIP0Star_not_isIPStar {d : ℕ} (hd : 0 < d) :
    ∃ E : Set (Fin d → ℤ),
      IsAlmostVIP0Star E ∧ E.IsIP0Star ∧ E.IsNormDivIPStar ∧
        ¬ IsVIP0Star E ∧ ¬ E.IsIPStar := by
  have h2 : ({(0 : Fin d → ℤ)}ᶜ : Set (Fin d → ℤ)).IsDistinctIPrStar 2 := by
    rintro B ⟨x, hxinj, hsub⟩
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h ↦ absurd (hxinj (h.trans hx0.symm)) (by decide)
      exact ⟨x 1, hx1, hsub _ (Hindman.FSFin.of_tail x (Hindman.FSFin.head (Fin.tail x)))⟩
    · exact ⟨x 0, hx0, hsub _ (Hindman.FSFin.head x)⟩
  refine ⟨{(0 : Fin d → ℤ)}ᶜ, isAlmostVIP0Star_compl_singleton_zero hd, ⟨2, h2⟩,
    h2.isNormDivIPStar, fun hvip ↦ hvip.zero_mem rfl, fun hip ↦ ?_⟩
  exact (_root_.Set.isIPStar_pi_int_iff_isNormDivIPStar.mp hip).2 rfl

/-- Punctured proper congruence subgroup witness: whenever `2 ≤ m` and `0 < d`,
`(m • ℤ^d) \ {0}` is a proper `A-VIP_0*`-subset of `m • ℤ^d` that fails `VIP_0*`. -/
theorem exists_proper_smul_sdiff_zero_isAlmostVIP0Star_not_isVIP0Star {m d : ℕ} (hm : 2 ≤ m)
    (hd : 0 < d) :
    ∃ E : Set (Fin d → ℤ),
      E ⊆ _root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y) ∧ E ≠ _root_.Set.univ ∧
        IsAlmostVIP0Star E ∧ ¬ IsVIP0Star E := by
  let E : Set (Fin d → ℤ) := _root_.Set.range (fun y : Fin d → ℤ ↦ (m : ℤ) • y) \ {0}
  refine ⟨E, _root_.Set.sdiff_subset, ?_,
    isAlmostVIP0Star_smul_univ_sdiff_of_upperBanachDensityZN_eq_zero (by omega)
      (Dynamics.upperBanachDensityZN_singleton_zero hd),
    fun hvip ↦ hvip.zero_mem.2 rfl⟩
  intro hEq
  have hmem : (fun _ : Fin d ↦ (1 : ℤ)) ∈ E := hEq ▸ _root_.Set.mem_univ _
  obtain ⟨y, hy⟩ := hmem.1
  have hy0 : (m : ℤ) * y ⟨0, hd⟩ = 1 := congrFun hy ⟨0, hd⟩
  have hdvd : (m : ℤ) ∣ 1 := ⟨y ⟨0, hd⟩, hy0.symm⟩
  have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd Int.one_pos hdvd
  omega

/-- The positive integer parabola `{(m, m^2) | m ≥ 1} ⊆ Fin 2 → ℤ` has upper Banach density `0`.
-/
theorem upperBanachDensityZN_compl_parabolaCompl :
    Dynamics.upperBanachDensityZN (parabolaComplᶜ) = 0 := by
  classical
  refine le_antisymm ?_ (Dynamics.upperBanachDensityZN_nonneg _)
  refine (Dynamics.upperBanachDensityZN_le_iff _).mpr fun a ↦ ?_
  rw [Dynamics.seqUpperDensity_def]
  have hbound : ∀ n : ℕ, Dynamics.cubeDensity (parabolaComplᶜ) n (a n) ≤
      (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := fun n ↦ by
    rw [Dynamics.cubeDensity_def, Dynamics.card_cubeWindow]
    let U : Finset (Fin 2 → ℤ) :=
      (Dynamics.cubeWindow 2 n).filter fun x ↦ x + a n ∈ parabolaComplᶜ
    have hinj : _root_.Set.InjOn (fun x : Fin 2 → ℤ ↦ x 0) U := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have hm₁ := (Finset.mem_filter.mp hx₁).2
      have hm₂ := (Finset.mem_filter.mp hx₂).2
      rw [_root_.Set.mem_compl_iff, mem_parabolaCompl_iff, not_not] at hm₁ hm₂
      obtain ⟨m₁, _, h10, h11⟩ := hm₁
      obtain ⟨m₂, _, h20, h21⟩ := hm₂
      have hm_eq : m₁ = m₂ := by
        have hx0 : (x₁ + a n) 0 = (x₂ + a n) 0 := by
          have heq' : x₁ 0 = x₂ 0 := heq
          simp only [Pi.add_apply]; rw [heq']
        linarith
      have h1 : x₁ 1 = x₂ 1 := by
        have hx1 : (x₁ + a n) 1 = (x₂ + a n) 1 := by rw [h11, h21, hm_eq]
        simp only [Pi.add_apply] at hx1
        linarith
      ext i
      fin_cases i
      · exact heq
      · exact h1
    have hcard_le : U.card ≤ 2 * n + 1 := by
      have hsub : (U.image fun x : Fin 2 → ℤ ↦ x 0) ⊆ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        intro t ht
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_Icc.mpr ((Dynamics.mem_cubeWindow_iff.mp (Finset.mem_filter.mp hx).1) 0)
      calc U.card = (U.image fun x : Fin 2 → ℤ ↦ x 0).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := Finset.card_le_card hsub
        _ = 2 * n + 1 := by rw [Int.card_Icc]; omega
    have hpos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
    have hsq : (((2 * n + 1) ^ 2 : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
      push_cast; ring
    change (U.card : ℝ) / (((2 * n + 1) ^ 2 : ℕ) : ℝ) ≤ 1 / ((2 * n + 1 : ℕ) : ℝ)
    rw [hsq, div_le_div_iff₀ (mul_pos hpos hpos) hpos]
    have hcard_real : (U.card : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
    nlinarith
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 1))
    dsimp only [Function.comp_def]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by exact_mod_cast (by omega : n + 1 ≤ 2 * n + 1))
  calc Filter.limsup (fun n ↦ Dynamics.cubeDensity (parabolaComplᶜ) n (a n)) Filter.atTop
      ≤ Filter.limsup (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ)) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hbound)
          (Dynamics.isCoboundedUnder_cubeDensity _ _) hlim.isBoundedUnder_le
    _ = 0 := hlim.limsup_eq

/-- `PaperLib.Set.parabolaCompl` is `A-VIP_0*` on `Fin 2 → ℤ`. -/
theorem isAlmostVIP0Star_parabolaCompl : IsAlmostVIP0Star parabolaCompl := by
  refine ⟨parabolaComplᶜ, upperBanachDensityZN_compl_parabolaCompl, ?_⟩
  simpa [_root_.Set.union_compl_self] using isVIP0Star_univ

/-- Strict separation of `A-VIP_0*` from `VIP_0*` even among sets containing `0` and satisfying
`VIP_{1,2}*`, `IP_2*`, `IP*`, and norm-divergent `IP*`: `PaperLib.Set.parabolaCompl` on
`Fin 2 → ℤ`. -/
theorem exists_isAlmostVIP0Star_and_isIPrStar_not_isVIP0Star :
    ∃ E : Set (Fin 2 → ℤ),
      (0 : Fin 2 → ℤ) ∈ E ∧ IsAlmostVIP0Star E ∧ IsVIPkrStar 1 2 E ∧
        E.IsIPrStar 2 ∧ E.IsDistinctIPrStar 2 ∧ E.IsIPStar ∧ E.IsNormDivIPStar ∧
        ¬ IsVIP0Star E := by
  refine ⟨parabolaCompl, ?_, isAlmostVIP0Star_parabolaCompl,
    isVIPkrStar_one_two_parabolaCompl,
    isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl,
    (isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl).isDistinctIPrStar,
    (isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl).isIPStar,
    (isVIPkrStar_one_two_parabolaCompl.isIPrStar le_rfl).isIPStar.isNormDivIPStar,
    fun h ↦ let ⟨r, _, hr⟩ := h 2; not_isVIPkrStar_two_parabolaCompl r hr⟩
  rw [mem_parabolaCompl_iff]
  rintro ⟨m, hm, h0, _⟩
  simp only [Pi.zero_apply] at h0
  omega

/-- Whenever `0 < d`, `PaperLib.Set.almostVIP0StarFilter d` is strictly finer than
`PaperLib.Set.vip0StarFilter (Fin d → ℤ)` (`almostVIP0StarFilter d < vip0StarFilter (Fin d → ℤ)`).
-/
theorem almostVIP0StarFilter_lt_vip0StarFilter {d : ℕ} (hd : 0 < d) :
    almostVIP0StarFilter d < vip0StarFilter (Fin d → ℤ) := by
  refine lt_of_le_not_ge (almostVIP0StarFilter_le_vip0StarFilter d) fun hle ↦ ?_
  have hmem : ({(0 : Fin d → ℤ)}ᶜ : Set (Fin d → ℤ)) ∈ vip0StarFilter (Fin d → ℤ) :=
    hle (isAlmostVIP0Star_compl_singleton_zero hd)
  rw [mem_vip0StarFilter_iff] at hmem
  exact hmem.zero_mem rfl

/-- Whenever `0 < d`, `_root_.Set.evenFirstCoordSet d hd` is `VIP_0*` (hence `A-VIP_0*`). -/
theorem isVIP0Star_evenFirstCoordSet {d : ℕ} (hd : 0 < d) :
    IsVIP0Star (_root_.Set.evenFirstCoordSet d hd) := by
  refine (isVIP0Star_smul_univ (m := 2) (d := d) (by decide)).mono fun x ⟨y, hy⟩ ↦ ?_
  change Even (x ⟨0, hd⟩)
  have h0 : x ⟨0, hd⟩ = 2 * y ⟨0, hd⟩ := (congrFun hy ⟨0, hd⟩).symm
  exact ⟨y ⟨0, hd⟩, by linarith⟩

/-- Whenever `0 < d`, `_root_.Set.evenFirstCoordSet d hd` is `A-VIP_0*`. -/
theorem isAlmostVIP0Star_evenFirstCoordSet {d : ℕ} (hd : 0 < d) :
    IsAlmostVIP0Star (_root_.Set.evenFirstCoordSet d hd) :=
  (isVIP0Star_evenFirstCoordSet hd).isAlmostVIP0Star

/-- Whenever `0 < d`, `_root_.Set.oddFirstCoordSet d hd` is additively syndetic yet fails
`A-VIP_0*`. -/
theorem isAddSyndeticSet_and_not_isAlmostVIP0Star_oddFirstCoordSet {d : ℕ} (hd : 0 < d) :
    (_root_.Set.oddFirstCoordSet d hd).IsAddSyndeticSet ∧
      ¬ IsAlmostVIP0Star (_root_.Set.oddFirstCoordSet d hd) :=
  let h := _root_.Set.isAddSyndeticSet_and_not_isAlmostIPStar_oddFirstCoordSet hd
  ⟨h.1, fun hvip ↦ h.2 hvip.isAlmostIPStar⟩

/-- `PaperLib.Set.IsAlmostVIP0Star` is not translation-invariant on `Fin d → ℤ` whenever `0 < d`. -/
theorem exists_isAlmostVIP0Star_not_vadd {d : ℕ} (hd : 0 < d) :
    ∃ (E : Set (Fin d → ℤ)) (b : Fin d → ℤ),
      IsAlmostVIP0Star E ∧ ¬ IsAlmostVIP0Star (b +ᵥ E) := by
  let b : Fin d → ℤ := fun i ↦ if i = ⟨0, hd⟩ then 1 else 0
  refine ⟨_root_.Set.evenFirstCoordSet d hd, b, isAlmostVIP0Star_evenFirstCoordSet hd,
    fun hvadd ↦ ?_⟩
  have heq : b +ᵥ _root_.Set.evenFirstCoordSet d hd = _root_.Set.oddFirstCoordSet d hd := by
    ext x
    rw [_root_.Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    change Even ((-b + x) ⟨0, hd⟩) ↔ Odd (x ⟨0, hd⟩)
    have hb0 : b ⟨0, hd⟩ = 1 := by dsimp only [b]; simp
    simp only [Pi.add_apply, Pi.neg_apply, hb0]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by omega⟩
  rw [heq] at hvadd
  exact (isAddSyndeticSet_and_not_isAlmostVIP0Star_oddFirstCoordSet hd).2 hvadd

private lemma mem_lacunaryPowFourIPSet_iff {d : ℕ} {hd : 0 < d} {s : Fin d → ℤ} :
    s ∈ _root_.Set.lacunaryPowFourIPSet d hd ↔
      Hindman.FS (fun k i ↦ if i = ⟨0, hd⟩ then (4 ^ k : ℤ) else 0) s :=
  Iff.rfl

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
      rw [hsplit]; linarith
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

/-- Whenever `0 < d`, `_root_.Set.lacunaryPowFourIPSet d hd` has upper Banach density `0`. -/
theorem upperBanachDensityZN_lacunaryPowFourIPSet {d : ℕ} (hd : 0 < d) :
    Dynamics.upperBanachDensityZN (_root_.Set.lacunaryPowFourIPSet d hd) = 0 := by
  classical
  let F := _root_.Set.lacunaryPowFourIPSet d hd
  let v : Stream' (Fin d → ℤ) := fun k i ↦ if i = ⟨0, hd⟩ then (4 ^ k : ℤ) else 0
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
    Nat.pow_pred_clog_lt_self 4 (x := 2 * L) (by dsimp only [L]; omega)
  have hm_upper : 4 ^ m < 8 * L := by
    calc 4 ^ m = 4 * 4 ^ (m - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_add, pow_one, mul_comm]
      _ < 4 * (2 * L) := Nat.mul_lt_mul_of_pos_left hm_lt (by omega)
      _ = 8 * L := by ring
  let U : Finset (Fin d → ℤ) := (Dynamics.cubeWindow d n).filter fun z ↦ z + a n ∈ F
  have hU_card : U.card ≤ 2 ^ m := by
    by_cases hU : U.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hU
      have hz₀_fs : Hindman.FS v (z₀ + a n) :=
        mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz₀).2
      obtain ⟨H₀, _, hH₀⟩ := Hindman.fs_iff_exists_finsetSum.mp hz₀_fs
      let T₀ : Finset ℕ := H₀.filter fun k ↦ m ≤ k
      let extract : (Fin d → ℤ) → Finset ℕ := fun z ↦
        if hz : z ∈ U then
          (Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
            (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz).2))).filter (· < m)
        else ∅
      have hextract_spec : ∀ z (hz : z ∈ U),
          (Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
            (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz).2))).filter
              (fun k ↦ m ≤ k) = T₀ := fun z hz ↦ by
        let H := Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
          (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz).2))
        have hH_sum : ∑ k ∈ H, v.get k = z + a n :=
          (Classical.choose_spec (Hindman.fs_iff_exists_finsetSum.mp
            (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz).2))).2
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
        have h3m : (3 : ℤ) * (∑ k ∈ Finset.range m, (4 ^ k : ℤ)) + 1 = (4 ^ m : ℤ) := by
          exact_mod_cast three_mul_sum_pow_four_add_one m
        have hm_z : (2 * (2 * (n : ℤ) + 1) : ℤ) ≤ (4 ^ m : ℤ) := by exact_mod_cast hm_ge
        have hsum_nn : (0 : ℤ) ≤ ∑ k ∈ Finset.range m, (4 ^ k : ℤ) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith [hsum_nn]
      have hextract_inj : _root_.Set.InjOn extract U := fun z₁ hz₁ z₂ hz₂ heq ↦ by
        have hz₁' : z₁ ∈ U := hz₁
        have hz₂' : z₂ ∈ U := hz₂
        let H₁ := Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
          (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz₁').2))
        let H₂ := Classical.choose (Hindman.fs_iff_exists_finsetSum.mp
          (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz₂').2))
        have hH₁_sum : ∑ k ∈ H₁, v.get k = z₁ + a n :=
          (Classical.choose_spec (Hindman.fs_iff_exists_finsetSum.mp
            (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz₁').2))).2
        have hH₂_sum : ∑ k ∈ H₂, v.get k = z₂ + a n :=
          (Classical.choose_spec (Hindman.fs_iff_exists_finsetSum.mp
            (mem_lacunaryPowFourIPSet_iff.mp (Finset.mem_filter.mp hz₂').2))).2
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

/-- Whenever `0 < d`, `(_root_.Set.lacunaryPowFourIPSet d hd)ᶜ` is `A-VIP_0*`. -/
theorem isAlmostVIP0Star_compl_lacunaryPowFourIPSet {d : ℕ} (hd : 0 < d) :
    IsAlmostVIP0Star ((_root_.Set.lacunaryPowFourIPSet d hd)ᶜ) :=
  isAlmostVIP0Star_compl_of_upperBanachDensityZN_eq_zero
    (upperBanachDensityZN_lacunaryPowFourIPSet hd)

/-- Strict separation of `A-VIP_0*` from norm-divergent `IP*`, `IP_0*`, unrestricted `IP*`, and
`VIP_0*` on `Fin d → ℤ` (`0 < d`): `(_root_.Set.lacunaryPowFourIPSet d hd)ᶜ` contains `0` and is
`A-VIP_0*`, `A-IP_0*`, and `A-IP*`, yet fails all non-almost `IP*` properties. -/
theorem exists_isAlmostVIP0Star_not_isNormDivIPStar {d : ℕ} (hd : 0 < d) :
    ∃ E : Set (Fin d → ℤ),
      (0 : Fin d → ℤ) ∈ E ∧ IsAlmostVIP0Star E ∧ E.IsAlmostIP0Star ∧ E.IsAlmostIPStar ∧
        ¬ E.IsNormDivIPStar ∧ ¬ E.IsIP0Star ∧ ¬ E.IsIPStar ∧ ¬ IsVIP0Star E := by
  have halmost := isAlmostVIP0Star_compl_lacunaryPowFourIPSet hd
  have hnot_nd :=
    (_root_.Set.isAlmostIP0Star_and_not_isNormDivIPStar_compl_lacunaryPowFourIPSet hd).2
  have h0 : (0 : Fin d → ℤ) ∈ (_root_.Set.lacunaryPowFourIPSet d hd)ᶜ := by
    intro hmem
    obtain ⟨H, hH_ne, hsum⟩ := Hindman.fs_iff_exists_finsetSum.mp
      (mem_lacunaryPowFourIPSet_iff.mp hmem)
    have h0' := congrFun hsum ⟨0, hd⟩
    rw [Finset.sum_apply] at h0'
    change ∑ k ∈ H, (4 ^ k : ℤ) = 0 at h0'
    obtain ⟨k₀, hk₀⟩ := hH_ne
    have hk₀_ge : (1 : ℤ) ≤ (4 ^ k₀ : ℤ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pow_pos (by omega : 0 < 4))
    have hsum_pos : (1 : ℤ) ≤ ∑ k ∈ H, (4 ^ k : ℤ) :=
      hk₀_ge.trans (Finset.single_le_sum (fun _ _ ↦ by positivity) hk₀)
    omega
  refine ⟨(_root_.Set.lacunaryPowFourIPSet d hd)ᶜ, h0, halmost, halmost.isAlmostIP0Star,
    halmost.isAlmostIPStar, hnot_nd, fun hip0 ↦ hnot_nd hip0.isNormDivIPStar,
    fun hip ↦ hnot_nd hip.isNormDivIPStar, fun hvip ↦ hnot_nd hvip.isNormDivIPStar⟩

end SeparationWitnesses

end PaperLib.Set
