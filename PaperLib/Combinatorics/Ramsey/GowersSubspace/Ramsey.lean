module

public import PaperLib.Combinatorics.Ramsey.GowersSubspace.ShiftIdempotent
public import PaperLib.Combinatorics.Ramsey.GowersSubspace.Subspace

import PaperLib.Combinatorics.IPSet.StoneCech

/-!
# Gowers' Ramsey Theorem on `X_k` and the Sum-Product Conjecture

This module proves Gowers' additive subspace Ramsey theorem on `X_k` (`Combinatorics.NonzeroHead k`)
under standard Lean axioms, records the open Gowers sum-and-product subspace conjecture
(`Combinatorics.GowersSumProdConjecture`), proves its `k = 1` base case unconditionally via
Bergelson--Hindman, and establishes sharpness against finite sets and countable colorings:

1. **Gowers' sum-subspace Ramsey theorem**:
   - Large-set theorem (`Combinatorics.exists_mono_gowerSumSubspace_of_large`) producing an
     injective sequence `n : ℕ → NonzeroHead k` whose Gowers sum subspace lies in `C ∈ α`.
   - Finite-coloring (`Combinatorics.gowers_ramsey_theorem`,
     `Combinatorics.gowers_ramsey_theorem_fin`) and finite-partition
     (`Combinatorics.gowers_ramsey_set_theorem`) versions.
2. **Open sum-and-product conjecture and sharpness**:
   - `Combinatorics.GowersSumProdConjectureAt`, `Combinatorics.GowersSumProdConjecture`,
     equivalence with finite-type colorings and finite partitions, unconditional base case
     `Combinatorics.gowersSumProd_base_one`, and sharpness against finite sets and countable
     colorings (`Combinatorics.exists_not_finSeq_gowerSumSubspace_monochromatic`,
     `Combinatorics.exists_natColoring_no_gowerSumSubspace`).

## Main declarations

- `Combinatorics.exists_mono_gowerSumSubspace_of_large`, `Combinatorics.gowers_ramsey_theorem`,
  `Combinatorics.gowers_ramsey_theorem_fin`, `Combinatorics.gowers_ramsey_set_theorem`.
- `Combinatorics.GowersSumProdConjectureAt`, `Combinatorics.gowersSumProdConjectureAt_def`,
  `Combinatorics.GowersSumProdConjecture`, `Combinatorics.gowersSumProdConjecture_def`,
  `Combinatorics.gowersSumProdConjectureAt_iff_fin`,
  `Combinatorics.gowersSumProdConjectureAt_iff_finite`, `Combinatorics.gowersSumProd_base_one`.
- `Combinatorics.exists_not_finSeq_gowerSumSubspace_monochromatic`,
  `Combinatorics.exists_natColoring_no_gowerSumSubspace`.
-/

public section

open Filter Topology
open scoped PaperLib.UltrafilterSemigroup

namespace Combinatorics

section GowersRamsey

private lemma shiftZero_head_of_pos {k i : ℕ} (hi : 0 < i) (hk : 0 < k) (z : Fin k → ℕ) :
    (shiftZero k)^[i] z ⟨0, hk⟩ = 0 := by
  rw [shiftZero_iterate]
  have hnot : ¬ i ≤ 0 := by omega
  simp [hnot]

private lemma head_gt_eventually {k : ℕ} (hk : 0 < k) {α : Ultrafilter (NonzeroHead k)}
    (hα : IsShiftIdempotent α) (M : ℕ) :
    ∀ᶠ z in (α : Filter (NonzeroHead k)), M < z.1 ⟨0, hk⟩ := by
  let headHom : NonzeroHead k →ₙ+ ℕ+ :=
    { toFun := fun z ↦ ⟨z.1 ⟨0, hk⟩, z.head_pos hk⟩
      map_add' := fun _ _ ↦ PNat.coe_inj.mp rfl }
  let p : Ultrafilter ℕ+ := α.map headHom
  have hp_idem : p + p = p := by
    have hα_idem := hα.add_self hk
    refine Ultrafilter.ext fun s ↦ ?_
    change (∀ᶠ x in ↑α, ∀ᶠ y in ↑α, headHom (x + y) ∈ s) ↔ (∀ᶠ z in ↑α, headHom z ∈ s)
    have hev : (∀ᶠ x in ↑α, ∀ᶠ y in ↑α, headHom (x + y) ∈ s) ↔
        headHom ⁻¹' s ∈ α + α := Iff.rfl
    rw [hev, hα_idem]
    rfl
  have hp_rem := Ultrafilter.mem_remainderSet_of_add_self_pnat hp_idem
  let bad : Set ℕ+ := {n : ℕ+ | (n : ℕ) ≤ M}
  have hbad_fin : bad.Finite :=
    (Set.finite_le_nat M).preimage PNat.coe_injective.injOn
  have hnot : bad ∉ p :=
    Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem bad hbad_fin
  have hcompl : badᶜ ∈ p := (Ultrafilter.mem_or_compl_mem p bad).resolve_left hnot
  refine Filter.mem_of_superset (Ultrafilter.mem_map.mp hcompl) fun z hz ↦ ?_
  exact lt_of_not_ge (show ¬ (z.1 ⟨0, hk⟩ ≤ M) from hz)

/-- If `α` is a shift-idempotent ultrafilter on `X_k` and `C ∈ α`, then `C` contains the Gowers
sum subspace of an injective sequence `n : ℕ → NonzeroHead k`. -/
theorem exists_mono_gowerSumSubspace_of_large {k : ℕ} (hk : 0 < k)
    {α : Ultrafilter (NonzeroHead k)} (hα : IsShiftIdempotent α) {C : Set (NonzeroHead k)}
    (hC : C ∈ α) :
    ∃ n : ℕ → NonzeroHead k, Function.Injective n ∧ gowerSumSubspaceFamily n ⊆ C := by
  classical
  let Cfin : Set (Fin k → ℕ) := Subtype.val '' C
  let Good (s : Fin k → ℕ) : Prop :=
    if 0 < s ⟨0, hk⟩ then
      s ∈ Cfin ∧
        ∀ r : Fin k, ∀ᶠ z in (α : Filter (NonzeroHead k)), s + (shiftZero k)^[r.1] z.1 ∈ Cfin
    else
      ∀ᶠ z in (α : Filter (NonzeroHead k)), s + z.1 ∈ Cfin
  have hCfin_mem : ∀ {s : Fin k → ℕ}, (hs : 0 < s ⟨0, hk⟩) →
      (s ∈ Cfin ↔ NonzeroHead.mk hk s hs ∈ C) := by
    intro s hs
    constructor
    · rintro ⟨x, hx, hxs⟩
      have heq : x = NonzeroHead.mk hk s hs :=
        Subtype.ext (hxs.trans (NonzeroHead.coe_mk hk s hs).symm)
      rwa [← heq]
    · intro hx
      exact ⟨NonzeroHead.mk hk s hs, hx, NonzeroHead.coe_mk hk s hs⟩
  have hgood0 : Good 0 := by
    have hnot : ¬ 0 < (0 : Fin k → ℕ) ⟨0, hk⟩ := by simp
    simp only [Good, hnot, ↓reduceIte, zero_add]
    filter_upwards [hC] with z hz
    exact ⟨z, hz, rfl⟩
  have hgood_step : ∀ {s : Fin k → ℕ}, Good s → ∀ i : Fin k,
      ∀ᶠ z in (α : Filter (NonzeroHead k)), Good (s + (shiftZero k)^[i.1] z.1) := by
    intro s hs i
    by_cases hs0 : 0 < s ⟨0, hk⟩
    · simp only [Good, hs0, ↓reduceIte] at hs
      have hpos_ev : ∀ z : NonzeroHead k, 0 < (s + (shiftZero k)^[i.1] z.1) ⟨0, hk⟩ := fun z ↦
        Nat.add_pos_left hs0 _
      have hi_mem : ∀ᶠ z in (α : Filter (NonzeroHead k)), s + (shiftZero k)^[i.1] z.1 ∈ Cfin :=
        hs.2 i
      have hnext : ∀ r : Fin k, ∀ᶠ z in (α : Filter (NonzeroHead k)),
          ∀ᶠ w in (α : Filter (NonzeroHead k)),
            (s + (shiftZero k)^[i.1] z.1) + (shiftZero k)^[r.1] w.1 ∈ Cfin := by
        intro r
        have hev : ∀ᶠ z in (α : Filter (NonzeroHead k)),
            ∀ᶠ w in (α : Filter (NonzeroHead k)),
              s + ((shiftZero k)^[i.1] z.1 + (shiftZero k)^[r.1] w.1) ∈ Cfin := by
          change {u : Fin k → ℕ | s + u ∈ Cfin} ∈
            α.map (fun x ↦ (shiftZero k)^[i.1] x.1) + α.map (fun x ↦ (shiftZero k)^[r.1] x.1)
          rw [map_shiftZero_add_map_shiftZero_of_isShiftIdempotent hα i.2 r.2]
          exact hs.2 ⟨min i.1 r.1, lt_of_le_of_lt (min_le_left _ _) i.2⟩
        filter_upwards [hev] with z hz
        filter_upwards [hz] with w hw
        simpa [add_assoc] using hw
      have hnext_all : ∀ᶠ z in (α : Filter (NonzeroHead k)),
          ∀ r : Fin k, ∀ᶠ w in (α : Filter (NonzeroHead k)),
            (s + (shiftZero k)^[i.1] z.1) + (shiftZero k)^[r.1] w.1 ∈ Cfin :=
        Filter.eventually_all.mpr hnext
      filter_upwards [hi_mem, hnext_all] with z hzc hzr
      simp only [Good, hpos_ev z, ↓reduceIte]
      exact ⟨hzc, hzr⟩
    · simp only [Good, hs0, ↓reduceIte] at hs
      have hs0' : s ⟨0, hk⟩ = 0 := Nat.eq_zero_of_not_pos hs0
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · have hi_fin : i = ⟨0, hk⟩ := Fin.ext hi0
        subst hi_fin
        have hnext : ∀ r : Fin k, ∀ᶠ z in (α : Filter (NonzeroHead k)),
            ∀ᶠ w in (α : Filter (NonzeroHead k)),
              (s + (shiftZero k)^[0] z.1) + (shiftZero k)^[r.1] w.1 ∈ Cfin := by
          intro r
          have hev : ∀ᶠ z in (α : Filter (NonzeroHead k)),
              ∀ᶠ w in (α : Filter (NonzeroHead k)),
                s + (z.1 + (shiftZero k)^[r.1] w.1) ∈ Cfin := by
            change {u : Fin k → ℕ | s + u ∈ Cfin} ∈
              α.map Subtype.val + α.map (fun x ↦ (shiftZero k)^[r.1] x.1)
            rw [(isShiftIdempotent_iff_map_fin.mp hα r.1 r.2).2]
            exact hs
          filter_upwards [hev] with z hz
          filter_upwards [hz] with w hw
          simpa [add_assoc] using hw
        have hnext_all : ∀ᶠ z in (α : Filter (NonzeroHead k)),
            ∀ r : Fin k, ∀ᶠ w in (α : Filter (NonzeroHead k)),
              (s + (shiftZero k)^[0] z.1) + (shiftZero k)^[r.1] w.1 ∈ Cfin :=
          Filter.eventually_all.mpr hnext
        filter_upwards [hs, hnext_all] with z hzc hzr
        have hpos_z : 0 < (s + (shiftZero k)^[0] z.1) ⟨0, hk⟩ := by
          simpa using Nat.add_pos_right _ (z.head_pos hk)
        simp only [Good, hpos_z, ↓reduceIte]
        exact ⟨by simpa using hzc, hzr⟩
      · have hev : ∀ᶠ z in (α : Filter (NonzeroHead k)),
            ∀ᶠ w in (α : Filter (NonzeroHead k)),
              s + ((shiftZero k)^[i.1] z.1 + w.1) ∈ Cfin := by
          change {u : Fin k → ℕ | s + u ∈ Cfin} ∈
            α.map (fun x ↦ (shiftZero k)^[i.1] x.1) + α.map Subtype.val
          rw [(isShiftIdempotent_iff_map_fin.mp hα i.1 i.2).1]
          exact hs
        filter_upwards [hev] with z hzw
        have h0_z : ¬ 0 < (s + (shiftZero k)^[i.1] z.1) ⟨0, hk⟩ := by
          simp [Pi.add_apply, hs0', shiftZero_head_of_pos hipos hk]
        simp only [Good, h0_z, ↓reduceIte]
        filter_upwards [hzw] with w hw
        simpa [add_assoc] using hw
  let Pack : ℕ → Type := fun m ↦
    { seq : Fin m → NonzeroHead k //
      (∀ t : Fin m, (∑ u : Fin m, if u.1 < t.1 then (seq u).1 ⟨0, hk⟩ else 0) <
        (seq t).1 ⟨0, hk⟩) ∧
      ∀ B : Fin k → Finset (Fin m),
        Pairwise (fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) →
        Good (∑ j : Fin k, ∑ t ∈ B j, (shiftZero k)^[j.1] (seq t).1) }
  have pack0 : Pack 0 := ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun B _ ↦ by
    have hsum :
        (∑ j : Fin k, ∑ t ∈ B j, (shiftZero k)^[j.1] (Fin.elim0 t : NonzeroHead k).1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun t _ ↦ Fin.elim0 t
    rw [hsum]
    exact hgood0⟩
  let packStep : ∀ m : ℕ, Pack m → Pack (m + 1) := fun m p_pack ↦
    let seq := p_pack.1
    let hmono := p_pack.2.1
    let hB_good := p_pack.2.2
    let DisjType :=
      {B : Fin k → Finset (Fin m) // Pairwise (fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂))}
    let hdisj_good : ∀ (p : DisjType × Fin k),
        ∀ᶠ z in (α : Filter (NonzeroHead k)),
          Good ((∑ j : Fin k, ∑ t ∈ p.1.1 j, (shiftZero k)^[j.1] (seq t).1) +
            (shiftZero k)^[p.2.1] z.1) := fun p ↦
      hgood_step (hB_good p.1.1 p.1.2) p.2
    let M : ℕ := ∑ t : Fin m, (seq t).1 ⟨0, hk⟩
    let hcand : ∀ᶠ z in (α : Filter (NonzeroHead k)),
        M < z.1 ⟨0, hk⟩ ∧
        ∀ p : DisjType × Fin k,
          Good ((∑ j : Fin k, ∑ t ∈ p.1.1 j, (shiftZero k)^[j.1] (seq t).1) +
            (shiftZero k)^[p.2.1] z.1) :=
      (head_gt_eventually hk hα M).and (Filter.eventually_all.mpr hdisj_good)
    let hex_cand : ∃ z : NonzeroHead k,
        M < z.1 ⟨0, hk⟩ ∧
        ∀ p : DisjType × Fin k,
          Good ((∑ j : Fin k, ∑ t ∈ p.1.1 j, (shiftZero k)^[j.1] (seq t).1) +
            (shiftZero k)^[p.2.1] z.1) :=
      Ultrafilter.nonempty_of_mem hcand
    let z : NonzeroHead k := Classical.choose hex_cand
    let hzM : M < z.1 ⟨0, hk⟩ := (Classical.choose_spec hex_cand).1
    let hz_good : ∀ p : DisjType × Fin k,
        Good ((∑ j : Fin k, ∑ t ∈ p.1.1 j, (shiftZero k)^[j.1] (seq t).1) +
          (shiftZero k)^[p.2.1] z.1) := (Classical.choose_spec hex_cand).2
    let nextSeq : Fin (m + 1) → NonzeroHead k := Fin.snoc seq z
    ⟨nextSeq, by
      intro t
      refine t.lastCases ?_ (fun t' ↦ ?_)
      · simp only [nextSeq, Fin.snoc_last, Fin.val_last]
        have hsum_eq :
            (∑ u : Fin (m + 1), if u.1 < m then (nextSeq u).1 ⟨0, hk⟩ else 0) = M := by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [nextSeq, Fin.snoc_castSucc, u.2]
        rw [hsum_eq]
        exact hzM
      · simp only [nextSeq, Fin.snoc_castSucc, Fin.val_castSucc]
        have hsum_eq : (∑ u : Fin (m + 1), if u.1 < t'.1 then
              (nextSeq u).1 ⟨0, hk⟩ else 0) =
            ∑ u : Fin m, if u.1 < t'.1 then (seq u).1 ⟨0, hk⟩ else 0 := by
          rw [Fin.sum_univ_castSucc]
          have hnot : ¬ m < t'.1 := Nat.not_lt.mpr (Nat.le_of_lt t'.2)
          simp only [Fin.val_castSucc, Fin.val_last, hnot, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [nextSeq, Fin.snoc_castSucc]
        rw [hsum_eq]
        exact hmono t'
    , by
      intro B' hB'_disj
      let B : Fin k → Finset (Fin m) := fun j ↦ (B' j).preimage Fin.castSucc
        (fun _ _ _ _ h ↦ Fin.castSucc_injective m h)
      have hB_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂)) := by
        intro j₁ j₂ hj
        rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        exact (Finset.disjoint_left.mp (hB'_disj hj) (Finset.mem_preimage.mp ht₁))
          (Finset.mem_preimage.mp ht₂)
      have hsplit_j : ∀ j : Fin k,
          ∑ t ∈ B' j, (shiftZero k)^[j.1] (nextSeq t).1 =
            (∑ t ∈ B j, (shiftZero k)^[j.1] (seq t).1) +
              if Fin.last m ∈ B' j then (shiftZero k)^[j.1] z.1 else 0 := by
        intro j
        have hsum_pre : ∑ t ∈ B j, (shiftZero k)^[j.1] (seq t).1 =
            ∑ t ∈ (B' j).erase (Fin.last m), (shiftZero k)^[j.1] (nextSeq t).1 := by
          have himg : (B j).image Fin.castSucc = (B' j).erase (Fin.last m) := by
            ext t
            simp only [B, Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨u, hu, rfl⟩
              exact ⟨Fin.castSucc_ne_last u, Finset.mem_preimage.mp hu⟩
            · rintro ⟨hne, ht⟩
              obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
              exact ⟨u, Finset.mem_preimage.mpr ht, rfl⟩
          rw [← himg, Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective m h)]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [nextSeq, Fin.snoc_castSucc]
        rw [hsum_pre]
        by_cases hlast : Fin.last m ∈ B' j
        · simp only [hlast, ↓reduceIte]
          have hadd := Finset.add_sum_erase (B' j)
            (fun x ↦ (shiftZero k)^[j.1] (nextSeq x).1) hlast
          have hlast_eq : nextSeq (Fin.last m) = z := Fin.snoc_last _ _
          rw [hlast_eq, add_comm] at hadd
          exact hadd.symm
        · simp only [hlast, ↓reduceIte, add_zero, Finset.erase_eq_of_notMem hlast]
      have hsum_split :
          (∑ j : Fin k, ∑ t ∈ B' j, (shiftZero k)^[j.1] (nextSeq t).1) =
            (∑ j : Fin k, ∑ t ∈ B j, (shiftZero k)^[j.1] (seq t).1) +
              ∑ j : Fin k, (if Fin.last m ∈ B' j then (shiftZero k)^[j.1] z.1 else 0) := by
        simp_rw [hsplit_j, Finset.sum_add_distrib]
      rw [hsum_split]
      by_cases hex : ∃ i : Fin k, Fin.last m ∈ B' i
      · obtain ⟨i, hi⟩ := hex
        have huniq : ∀ j : Fin k, j ≠ i → Fin.last m ∉ B' j := fun j hji hj ↦
          (Finset.disjoint_left.mp (hB'_disj hji) hj) hi
        have hsum_i :
            (∑ j : Fin k, if Fin.last m ∈ B' j then (shiftZero k)^[j.1] z.1 else 0) =
              (shiftZero k)^[i.1] z.1 := by
          rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro j _ hji
            simp [huniq j hji]
          · intro hmem
            exact absurd (Finset.mem_univ i) hmem
        rw [hsum_i]
        exact hz_good (⟨B, hB_disj⟩, i)
      · push Not at hex
        have hsum0 :
            (∑ j : Fin k, if Fin.last m ∈ B' j then (shiftZero k)^[j.1] z.1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hex j]
        rw [hsum0, add_zero]
        exact hB_good B hB_disj⟩
  let seqPack : ∀ m : ℕ, Pack m := Nat.rec pack0 packStep
  have hcompat : ∀ m (i : Fin m), (seqPack (m + 1)).1 i.castSucc = (seqPack m).1 i := fun m i ↦ by
    dsimp only [seqPack, packStep]
    exact Fin.snoc_castSucc _ _ i
  have hcompat_le : ∀ {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (i : Fin m₁),
      (seqPack m₂).1 (Fin.castLE hle i) = (seqPack m₁).1 i := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro i; rfl
    | @step m hle ih =>
      intro i
      have hcast : Fin.castLE (Nat.le_succ_of_le hle) i = (Fin.castLE hle i).castSucc := rfl
      rw [hcast, hcompat m, ih i]
  let n : ℕ → NonzeroHead k := fun m ↦ (seqPack (m + 1)).1 (Fin.last m)
  have hn_prefix : ∀ (m : ℕ) (i : Fin m), n i.1 = (seqPack m).1 i := by
    intro m i
    have hle : i.1 + 1 ≤ m := i.2
    have heq := hcompat_le hle (Fin.last i.1)
    have hfin : Fin.castLE hle (Fin.last i.1) = i := Fin.ext rfl
    rw [hfin] at heq
    exact heq.symm
  have hn_strict : StrictMono (fun m ↦ (n m).1 ⟨0, hk⟩) := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    have hlt := (seqPack (m + 2)).2.1 (Fin.last (m + 1))
    have hprev : (n m).1 ⟨0, hk⟩ ≤
        ∑ u : Fin (m + 2), if u.1 < (Fin.last (m + 1)).1 then
          ((seqPack (m + 2)).1 u).1 ⟨0, hk⟩ else 0 := by
      have hm_lt : m < m + 2 := by omega
      have hle_single := Finset.single_le_sum
        (f := fun u : Fin (m + 2) ↦
          if u.1 < (Fin.last (m + 1)).1 then ((seqPack (m + 2)).1 u).1 ⟨0, hk⟩ else 0)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ⟨m, hm_lt⟩)
      have hcond : (⟨m, hm_lt⟩ : Fin (m + 2)).1 < (Fin.last (m + 1)).1 := by simp
      simp only [hcond, ↓reduceIte] at hle_single
      rw [← hn_prefix (m + 2) ⟨m, hm_lt⟩] at hle_single
      exact hle_single
    rw [← hn_prefix (m + 2) (Fin.last (m + 1))] at hlt
    exact lt_of_le_of_lt hprev hlt
  refine ⟨n, fun a b hab ↦ hn_strict.injective (by simp [hab]), ?_⟩
  intro s hs
  rw [mem_gowerSumSubspaceFamily_iff] at hs
  rcases hs with ⟨_, B, hB0, hB_disj, hs⟩
  let M : ℕ := ((Finset.univ.biUnion B).sup id) + 1
  have hlt_M : ∀ j (t : ℕ), t ∈ B j → t < M := fun j t ht ↦ by
    have hmem : t ∈ Finset.univ.biUnion B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ht⟩
    have hle : t ≤ (Finset.univ.biUnion B).sup id := Finset.le_sup (f := id) hmem
    omega
  let B' : Fin k → Finset (Fin M) := fun j ↦ (B j).preimage Fin.val (fun _ _ _ _ h ↦ Fin.ext h)
  have hB'_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (B' j₁) (B' j₂)) := by
    intro j₁ j₂ hj
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    exact (Finset.disjoint_left.mp (hB_disj hj) (Finset.mem_preimage.mp ht₁))
      (Finset.mem_preimage.mp ht₂)
  have hsum_eq :
      (∑ j : Fin k, ∑ t ∈ B' j, (shiftZero k)^[j.1] ((seqPack M).1 t).1) = s.1 := by
    rw [hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have himg : (B' j).image Fin.val = B j := by
      ext t
      simp only [B', Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact Finset.mem_preimage.mp hu
      · intro ht; exact ⟨⟨t, hlt_M j t ht⟩, Finset.mem_preimage.mpr ht, rfl⟩
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hn_prefix M t]
  have hgood_s := (seqPack M).2.2 B' hB'_disj
  rw [hsum_eq] at hgood_s
  have hs0 : 0 < s.1 ⟨0, hk⟩ := s.head_pos hk
  simp only [Good, hs0, ↓reduceIte] at hgood_s
  have hx_eq : NonzeroHead.mk hk s.1 hs0 = s := Subtype.ext (NonzeroHead.coe_mk hk s.1 hs0)
  rw [← hx_eq]
  exact (hCfin_mem hs0).mp hgood_s.1

/-- **Gowers' sum-subspace Ramsey theorem** on `X_k` (`k > 0`): for any finite coloring
`c : NonzeroHead k → κ`, there exist a color `i : κ` and an injective sequence
`n : ℕ → NonzeroHead k` whose Gowers sum subspace is monochromatic of color `i`. -/
theorem gowers_ramsey_theorem {k : ℕ} (hk : 0 < k) {κ : Type*} [Finite κ]
    (c : NonzeroHead k → κ) :
    ∃ (i : κ) (n : ℕ → NonzeroHead k),
      Function.Injective n ∧ gowerSumSubspaceFamily n ⊆ c ⁻¹' {i} := by
  obtain ⟨α, hα, -⟩ := exists_shiftIdempotent_ultrafilter hk
  have hcov : (⋃ i ∈ (Set.univ : Set κ), c ⁻¹' {i}) ∈ α := by
    have huniv : (⋃ i ∈ (Set.univ : Set κ), c ⁻¹' {i}) = Set.univ := by
      ext x; simp
    rw [huniv]
    exact Filter.univ_mem
  obtain ⟨i, _, hi⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hcov
  obtain ⟨n, hninj, hn_sub⟩ := exists_mono_gowerSumSubspace_of_large hk hα hi
  exact ⟨i, n, hninj, hn_sub⟩

/-- `Fin r`-indexed form of Gowers' sum-subspace Ramsey theorem on `X_k` (`k > 0`, `r > 0`). -/
theorem gowers_ramsey_theorem_fin {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (c : NonzeroHead k → Fin r) :
    ∃ (i : Fin r) (n : ℕ → NonzeroHead k),
      Function.Injective n ∧ gowerSumSubspaceFamily n ⊆ c ⁻¹' {i} :=
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  gowers_ramsey_theorem hk c

/-- Finite-cover form of Gowers' sum-subspace Ramsey theorem on `X_k`: if `X_k = ⋃ i : Fin r, C i`
(`r > 0`), some cell `C i` contains the Gowers sum subspace of an injective sequence. -/
theorem gowers_ramsey_set_theorem {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (C : Fin r → Set (NonzeroHead k)) (hcov : (Set.univ : Set (NonzeroHead k)) = ⋃ i, C i) :
    ∃ (i : Fin r) (n : ℕ → NonzeroHead k),
      Function.Injective n ∧ gowerSumSubspaceFamily n ⊆ C i := by
  classical
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hmem : ∀ x : NonzeroHead k, ∃ i : Fin r, x ∈ C i := fun x ↦ by
    have hx : x ∈ ⋃ i, C i := by rw [← hcov]; trivial
    exact Set.mem_iUnion.mp hx
  let c : NonzeroHead k → Fin r := fun x ↦ (hmem x).choose
  obtain ⟨i, n, hninj, hn_sub⟩ := gowers_ramsey_theorem hk c
  refine ⟨i, n, hninj, fun x hx ↦ ?_⟩
  have hcx : c x = i := hn_sub hx
  rw [← hcx]
  exact (hmem x).choose_spec

end GowersRamsey

section SumProdConjectureAndSharpness

/-- The open Gowers sum-and-product subspace conjecture at dimension `k : ℕ`: for every finite
coloring `c : NonzeroHead k → Fin r` (`r > 0`), there exist a single color `i`, an injective
sequence `n : ℕ → NonzeroHead k`, and an injective sequence `m : ℕ → NonOneHead k` such that both
the Gowers sum subspace of `n` and the Gowers product subspace of `m` (embedded in `X_k`) lie in
the color class `c ⁻¹' {i}`. -/
def GowersSumProdConjectureAt (k : ℕ) : Prop :=
  0 < k → ∀ r : ℕ, 0 < r → ∀ c : NonzeroHead k → Fin r,
    ∃ (i : Fin r) (n : ℕ → NonzeroHead k) (m : ℕ → NonOneHead k),
      Function.Injective n ∧ Function.Injective m ∧
      gowerSumSubspaceFamily n ⊆ c ⁻¹' {i} ∧
      nonOneHeadToNonzeroHead k '' gowerProdSubspaceFamily m ⊆ c ⁻¹' {i}

/-- Definitional equation for `Combinatorics.GowersSumProdConjectureAt`. -/
theorem gowersSumProdConjectureAt_def (k : ℕ) :
    GowersSumProdConjectureAt k =
      (0 < k → ∀ r : ℕ, 0 < r → ∀ c : NonzeroHead k → Fin r,
        ∃ (i : Fin r) (n : ℕ → NonzeroHead k) (m : ℕ → NonOneHead k),
          Function.Injective n ∧ Function.Injective m ∧
          gowerSumSubspaceFamily n ⊆ c ⁻¹' {i} ∧
          nonOneHeadToNonzeroHead k '' gowerProdSubspaceFamily m ⊆ c ⁻¹' {i}) := by rfl

/-- The full open Gowers sum-and-product subspace conjecture across all dimensions `k > 0`. -/
def GowersSumProdConjecture : Prop :=
  ∀ k : ℕ, GowersSumProdConjectureAt k

/-- Definitional equation for `Combinatorics.GowersSumProdConjecture`. -/
theorem gowersSumProdConjecture_def :
    GowersSumProdConjecture =
      (∀ k : ℕ, 0 < k → ∀ r : ℕ, 0 < r → ∀ c : NonzeroHead k → Fin r,
        ∃ (i : Fin r) (n : ℕ → NonzeroHead k) (m : ℕ → NonOneHead k),
          Function.Injective n ∧ Function.Injective m ∧
          gowerSumSubspaceFamily n ⊆ c ⁻¹' {i} ∧
          nonOneHeadToNonzeroHead k '' gowerProdSubspaceFamily m ⊆ c ⁻¹' {i}) := by rfl

/-- Partition equivalence for `Combinatorics.GowersSumProdConjectureAt`. -/
theorem gowersSumProdConjectureAt_iff_fin {k : ℕ} :
    GowersSumProdConjectureAt k ↔
      (0 < k → ∀ r : ℕ, 0 < r → ∀ C : Fin r → Set (NonzeroHead k),
        (Set.univ : Set (NonzeroHead k)) = ⋃ i, C i →
        ∃ (i : Fin r) (n : ℕ → NonzeroHead k) (m : ℕ → NonOneHead k),
          Function.Injective n ∧ Function.Injective m ∧
          gowerSumSubspaceFamily n ⊆ C i ∧
          nonOneHeadToNonzeroHead k '' gowerProdSubspaceFamily m ⊆ C i) := by
  classical
  constructor
  · intro h hk r hr C hcov
    have hmem : ∀ x : NonzeroHead k, ∃ i : Fin r, x ∈ C i := fun x ↦ by
      have hx : x ∈ ⋃ i, C i := by rw [← hcov]; trivial
      exact Set.mem_iUnion.mp hx
    let c : NonzeroHead k → Fin r := fun x ↦ (hmem x).choose
    obtain ⟨i, n, m, hninj, hminj, hn, hm⟩ := h hk r hr c
    refine ⟨i, n, m, hninj, hminj, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hcx : c x = i := hn hx
      rw [← hcx]
      exact (hmem x).choose_spec
    · have hcx : c x = i := hm hx
      rw [← hcx]
      exact (hmem x).choose_spec
  · intro h hk r hr c
    have hcov : (Set.univ : Set (NonzeroHead k)) = ⋃ i : Fin r, c ⁻¹' {i} := by
      ext x; simp
    exact h hk r hr (fun i ↦ c ⁻¹' {i}) hcov

/-- Finite-type coloring equivalence for `Combinatorics.GowersSumProdConjectureAt`. -/
theorem gowersSumProdConjectureAt_iff_finite {k : ℕ} :
    GowersSumProdConjectureAt k ↔
      (0 < k → ∀ {κ : Type*} [Finite κ] (c : NonzeroHead k → κ),
        ∃ (i : κ) (n : ℕ → NonzeroHead k) (m : ℕ → NonOneHead k),
          Function.Injective n ∧ Function.Injective m ∧
          gowerSumSubspaceFamily n ⊆ c ⁻¹' {i} ∧
          nonOneHeadToNonzeroHead k '' gowerProdSubspaceFamily m ⊆ c ⁻¹' {i}) := by
  constructor
  · intro h hk κ _ c
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Fin.elim0 (e (c (Nonempty.some (NonzeroHead.nonempty hk))))
    · obtain ⟨i, n, m, hninj, hminj, hn, hm⟩ := h hk r hr (fun x ↦ e (c x))
      refine ⟨e.symm i, n, m, hninj, hminj, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hmem : e (c x) = i := hn hx
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using congrArg e.symm hmem
      · have hmem : e (c x) = i := hm hx
        simpa [Set.mem_preimage, Set.mem_singleton_iff] using congrArg e.symm hmem
  · intro h hk r hr c
    have : NeZero r := ⟨Nat.ne_of_gt hr⟩
    obtain ⟨i, n, m, hninj, hminj, hn, hm⟩ := h hk (fun x ↦ ULift.up (c x))
    refine ⟨i.down, n, m, hninj, hminj, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact congrArg ULift.down (hn hx)
    · exact congrArg ULift.down (hm hx)

/-- Unconditional `k = 1` base case of `GowersSumProdConjectureAt`, proved via
Bergelson--Hindman's combined ultrafilter theorem in `Ultrafilter ℕ+`. -/
theorem gowersSumProd_base_one : GowersSumProdConjectureAt 1 := by
  intro _ r hr c
  have : NeZero r := ⟨Nat.ne_of_gt hr⟩
  obtain ⟨p, hp_cl, hp_mul, hp_rem⟩ :=
    Ultrafilter.exists_mem_closure_addIdempotentSet_and_mul_self_pnat
  let C : Fin r → Set ℕ+ := fun i ↦ NonzeroHead.equivPNatOfOne.symm ⁻¹' (c ⁻¹' {i})
  have hcov : (⋃ i ∈ (Set.univ : Set (Fin r)), C i) ∈ p := by
    have huniv : (⋃ i ∈ (Set.univ : Set (Fin r)), C i) = Set.univ := by ext n; simp [C]
    rw [huniv]
    exact Filter.univ_mem
  obtain ⟨i, _, hi_p⟩ := (Ultrafilter.finite_biUnion_mem_iff Set.finite_univ).mp hcov
  have hcompl1 : (({(1 : ℕ+)})ᶜ : Set ℕ+) ∈ p :=
    (Ultrafilter.mem_or_compl_mem p {(1 : ℕ+)}).resolve_left
      (Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp hp_rem _ (Set.finite_singleton 1))
  have hCi_ne1 : (C i ∩ ({(1 : ℕ+)})ᶜ).IsInjMulIPSet :=
    Set.isInjMulIPSet_iff_exists_remainder_idempotent.mpr
      ⟨p, hp_rem, hp_mul, Filter.inter_mem hi_p hcompl1⟩
  obtain ⟨ym, hym_inj, hym_sub⟩ := hCi_ne1
  have hym_ne1 : ∀ t : ℕ, ym t ≠ 1 := fun t ↦
    (hym_sub (ym t) (Hindman.FP.singleton ym t)).2
  let m : ℕ → NonOneHead 1 := fun t ↦ NonOneHead.mk Nat.one_pos (fun _ ↦ ym t) (hym_ne1 t)
  have hm_inj : Function.Injective m := fun a b hab ↦ hym_inj (by
    have h0 := congrFun (congrArg Subtype.val hab) 0
    simpa [m] using h0)
  have hm_sub : nonOneHeadToNonzeroHead 1 '' gowerProdSubspaceFamily m ⊆ c ⁻¹' {i} := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_gowerProdSubspaceFamily_one_iff_fp] at hq
    have hfp : Hindman.FP ym (q.1 0) := by
      simpa [m] using hq
    have hmemC : q.1 0 ∈ C i := (hym_sub (q.1 0) hfp).1
    have hinv : NonzeroHead.equivPNatOfOne.symm (q.1 0) = nonOneHeadToNonzeroHead 1 q := by
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      rw [NonzeroHead.equivPNatOfOne_symm_apply, nonOneHeadToNonzeroHead_apply]
    simpa [C, hinv] using hmemC
  have hopen : IsOpen {u : Ultrafilter ℕ+ | C i ∈ u} := ultrafilter_isOpen_basic (C i)
  obtain ⟨q, hq_mem, hq_add⟩ := mem_closure_iff.mp hp_cl _ hopen hi_p
  have hq_idem : q + q = q := Ultrafilter.mem_addIdempotentSet_iff.mp hq_add
  have hq_pnat : IsShiftIdempotent (q.map NonzeroHead.equivPNatOfOne.symm) := by
    rw [isShiftIdempotent_iff]
    intro j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    have hadd_eq : q.map NonzeroHead.equivPNatOfOne.symm + q.map NonzeroHead.equivPNatOfOne.symm =
        q.map NonzeroHead.equivPNatOfOne.symm := by
      refine Ultrafilter.ext fun s ↦ ?_
      change (∀ᶠ x in ↑q, ∀ᶠ y in ↑q,
          NonzeroHead.equivPNatOfOne.symm x + NonzeroHead.equivPNatOfOne.symm y ∈ s) ↔
        (∀ᶠ z in ↑q, NonzeroHead.equivPNatOfOne.symm z ∈ s)
      have hmap : ∀ x y : ℕ+, NonzeroHead.equivPNatOfOne.symm x +
          NonzeroHead.equivPNatOfOne.symm y = NonzeroHead.equivPNatOfOne.symm (x + y) :=
        fun x y ↦ (NonzeroHead.equivPNatOfOne.symm.map_add x y).symm
      simp only [hmap]
      change (∀ᶠ z in ↑(q + q), NonzeroHead.equivPNatOfOne.symm z ∈ s) ↔ _
      rw [hq_idem]
    simpa [Nat.sub_zero, shiftZeroStarIter_zero, hetAddLeftUF_self, hetAddRightUF_self] using
      And.intro hadd_eq hadd_eq
  have hC_q : c ⁻¹' {i} ∈ q.map NonzeroHead.equivPNatOfOne.symm := by
    rw [Ultrafilter.mem_map]
    exact hq_mem
  obtain ⟨n, hn_inj, hn_sub⟩ := exists_mono_gowerSumSubspace_of_large Nat.one_pos hq_pnat hC_q
  exact ⟨i, n, m, hn_inj, hm_inj, hn_sub, hm_sub⟩

private lemma mem_gowerSumSubspaceFamily_self {k : ℕ} (hk : 0 < k) (n : ℕ → NonzeroHead k)
    (t : ℕ) : n t ∈ gowerSumSubspaceFamily n := by
  rw [mem_gowerSumSubspaceFamily_iff]
  refine ⟨hk, fun j ↦ if j.1 = 0 then {t} else ∅, by simp, ?_, ?_⟩
  · intro j₁ j₂ hj
    by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
    · exact absurd (Fin.ext (h1.trans h2.symm)) hj
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  · ext a
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp
    · intro j _ hj0
      have hjval : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      simp [hjval]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Sharpness (finite family vs infinite sequence): no finite set `A ⊆ X_k` contains the Gowers
sum subspace of an injective sequence `n : ℕ → NonzeroHead k`. -/
theorem exists_not_finSeq_gowerSumSubspace_monochromatic {k : ℕ} (hk : 0 < k)
    (A : Set (NonzeroHead k)) (hA : A.Finite) :
    ∀ n : ℕ → NonzeroHead k, Function.Injective n → ¬ gowerSumSubspaceFamily n ⊆ A := by
  intro n hninj hsub
  have hrange_sub : Set.range n ⊆ A := by
    rintro _ ⟨m, rfl⟩
    exact hsub (mem_gowerSumSubspaceFamily_self hk n m)
  exact (Set.infinite_range_of_injective hninj).not_finite (hA.subset hrange_sub)

/-- Sharpness against countable colorings: taking `c(x) = x₀` gives a coloring `X_k → ℕ` with no
monochromatic Gowers sum subspace of any injective sequence. -/
theorem exists_natColoring_no_gowerSumSubspace (k : ℕ) (hk : 0 < k) :
    ∃ c : NonzeroHead k → ℕ,
      ∀ (n : ℕ → NonzeroHead k), Function.Injective n →
        ∀ i : ℕ, ¬ gowerSumSubspaceFamily n ⊆ c ⁻¹' {i} := by
  refine ⟨fun x ↦ x.1 ⟨0, hk⟩, fun n hninj i hsub ↦ ?_⟩
  have hsum_mem : (n 0 + n 1) ∈ gowerSumSubspaceFamily n := by
    rw [mem_gowerSumSubspaceFamily_iff]
    refine ⟨hk, fun j ↦ if j.1 = 0 then {0, 1} else ∅, by simp, ?_, ?_⟩
    · intro j₁ j₂ hj
      by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
      · exact absurd (Fin.ext (h1.trans h2.symm)) hj
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · ext a
      rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp [Finset.sum_pair (Nat.zero_ne_add_one 0)]
      · intro j _ hj0
        have hjval : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp [hjval]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have h0 : (n 0).1 ⟨0, hk⟩ = i := hsub (mem_gowerSumSubspaceFamily_self hk n 0)
  have h1 : (n 1).1 ⟨0, hk⟩ = i := hsub (mem_gowerSumSubspaceFamily_self hk n 1)
  have h01 : ((n 0 + n 1).1 ⟨0, hk⟩) = i := hsub hsum_mem
  have hpos := (n 0).head_pos hk
  have hadd : (n 0).1 ⟨0, hk⟩ + (n 1).1 ⟨0, hk⟩ = i := h01
  omega

end SumProdConjectureAndSharpness

end Combinatorics
