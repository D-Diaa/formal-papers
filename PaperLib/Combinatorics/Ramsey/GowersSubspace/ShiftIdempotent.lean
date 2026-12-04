module

public import PaperLib.Combinatorics.Ramsey.GowersSubspace.UltrafilterShift

import PaperLib.Combinatorics.IPSet.StoneCech
import Mathlib.Topology.Algebra.Semigroup

/-!
# Shift-Idempotent Ultrafilters on `X_k`

This module defines shift-idempotent ultrafilters on `X_k` (`Combinatorics.NonzeroHead k`),
characterizes them inside `Ultrafilter (Fin k → ℕ)`, proves that every shift-idempotent
ultrafilter concentrates on `ℕ₊^k`, and establishes their existence for every `k > 0` by induction
using Ellis--Numakura in compact left topological semigroups.

## Main declarations

- `Combinatorics.IsShiftIdempotent`, `Combinatorics.isShiftIdempotent_def`,
  `Combinatorics.isShiftIdempotent_iff`, `Combinatorics.IsShiftIdempotent.add_self`.
- `Combinatorics.isShiftIdempotent_iff_map_fin`,
  `Combinatorics.map_shiftZero_add_map_shiftZero_of_isShiftIdempotent`.
- `Combinatorics.set_range_pnatTupleToNonzeroHead_mem_of_isShiftIdempotent`,
  `Combinatorics.exists_shiftIdempotent_ultrafilter`.
-/

public section

open Filter Topology
open scoped PaperLib.UltrafilterSemigroup

namespace Combinatorics

section ShiftIdempotents

/-- An ultrafilter `α : Ultrafilter (NonzeroHead k)` is *shift-idempotent* if
`(T^*)^j α + α = α + (T^*)^j α = α` for every `0 ≤ j < k`. -/
def IsShiftIdempotent {k : ℕ} (α : Ultrafilter (NonzeroHead k)) : Prop :=
  ∀ j : ℕ, (hj : j < k) →
    hetAddLeftUF (Nat.sub_le k j) (shiftZeroStarIter j hj α) α = α ∧
    hetAddRightUF (Nat.sub_le k j) α (shiftZeroStarIter j hj α) = α

/-- Definitional equation for `Combinatorics.IsShiftIdempotent`. -/
theorem isShiftIdempotent_def {k : ℕ} (α : Ultrafilter (NonzeroHead k)) :
    IsShiftIdempotent α =
      (∀ j : ℕ, (hj : j < k) →
        hetAddLeftUF (Nat.sub_le k j) (shiftZeroStarIter j hj α) α = α ∧
        hetAddRightUF (Nat.sub_le k j) α (shiftZeroStarIter j hj α) = α) := by rfl

/-- Membership-style characterization of `Combinatorics.IsShiftIdempotent`. -/
theorem isShiftIdempotent_iff {k : ℕ} {α : Ultrafilter (NonzeroHead k)} :
    IsShiftIdempotent α ↔
      ∀ j : ℕ, (hj : j < k) →
        hetAddLeftUF (Nat.sub_le k j) (shiftZeroStarIter j hj α) α = α ∧
        hetAddRightUF (Nat.sub_le k j) α (shiftZeroStarIter j hj α) = α := by rfl

/-- Every shift-idempotent ultrafilter on `X_k` (`k > 0`) is additively idempotent. -/
theorem IsShiftIdempotent.add_self {k : ℕ} (hk : 0 < k) {α : Ultrafilter (NonzeroHead k)}
    (hα : IsShiftIdempotent α) : α + α = α := by
  have h0 := (hα 0 hk).1
  simpa only [Nat.sub_zero, shiftZeroStarIter_zero, hetAddLeftUF_self] using h0

private noncomputable def ufFin {k : ℕ} (α : Ultrafilter (NonzeroHead k)) :
    Ultrafilter (Fin k → ℕ) :=
  α.map Subtype.val

private noncomputable def ufShift {k : ℕ} (α : Ultrafilter (NonzeroHead k)) (j : ℕ) :
    Ultrafilter (Fin k → ℕ) :=
  α.map (fun x ↦ (shiftZero k)^[j] x.1)

private lemma ultrafilter_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Ultrafilter.map f) := by
  intro u v h
  refine Ultrafilter.ext fun s ↦ ?_
  have hs := Filter.ext_iff.mp (congrArg Ultrafilter.toFilter h) (f '' s)
  simpa [Ultrafilter.mem_map, hf.preimage_image] using hs

private lemma shiftZero_iterate_add {k r : ℕ} (x y : Fin k → ℕ) :
    (shiftZero k)^[r] (x + y) = (shiftZero k)^[r] x + (shiftZero k)^[r] y := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, shiftZero_add]

private lemma map_padFin_addHom {j k : ℕ} (hjk : j ≤ k) (u v : Ultrafilter (Fin j → ℕ)) :
    (u + v).map (padFin hjk) = u.map (padFin hjk) + v.map (padFin hjk) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in ↑(u + v), padFin hjk x ∈ s) ↔
    (∀ᶠ x in ↑(u.map (padFin hjk) + v.map (padFin hjk)), x ∈ s)
  simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map, map_add]

private lemma map_shiftZero_iterate {k r : ℕ} (u v : Ultrafilter (Fin k → ℕ)) :
    (u + v).map (fun x ↦ (shiftZero k)^[r] x) =
      u.map (fun x ↦ (shiftZero k)^[r] x) + v.map (fun x ↦ (shiftZero k)^[r] x) := by
  refine Ultrafilter.ext fun s ↦ ?_
  change (∀ᶠ x in ↑(u + v), (shiftZero k)^[r] x ∈ s) ↔
    (∀ᶠ x in ↑(u.map (fun x ↦ (shiftZero k)^[r] x) + v.map (fun x ↦ (shiftZero k)^[r] x)),
      x ∈ s)
  simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map,
    shiftZero_iterate_add]

/-- Characterization of `IsShiftIdempotent` inside `Ultrafilter (Fin k → ℕ)`. -/
theorem isShiftIdempotent_iff_map_fin {k : ℕ} {α : Ultrafilter (NonzeroHead k)} :
    IsShiftIdempotent α ↔
      ∀ j : ℕ, j < k →
        α.map (fun x ↦ (shiftZero k)^[j] x.1) + α.map Subtype.val = α.map Subtype.val ∧
        α.map Subtype.val + α.map (fun x ↦ (shiftZero k)^[j] x.1) = α.map Subtype.val := by
  refine forall₂_congr fun j hj ↦ ?_
  have hinj :
      Function.Injective
        (Ultrafilter.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ))) :=
    ultrafilter_map_injective Subtype.coe_injective
  rw [← hinj.eq_iff, ← hinj.eq_iff]
  change (hetAddLeftUF (Nat.sub_le k j) (shiftZeroStarIter j hj α) α).map
        (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) =
      α.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) ∧
    (hetAddRightUF (Nat.sub_le k j) α (shiftZeroStarIter j hj α)).map
        (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) =
      α.map (fun x : NonzeroHead k ↦ (x : Fin k → ℕ)) ↔ _
  rw [map_toFin_hetAddLeftUF, map_toFin_hetAddRightUF, map_padFin_shiftZeroStarIter]

/-- Iterated shifts of a shift-idempotent ultrafilter satisfy
`(T^*)^i α + (T^*)^r α = (T^*)^{\min(i, r)} α` inside `Ultrafilter (Fin k → ℕ)`. -/
theorem map_shiftZero_add_map_shiftZero_of_isShiftIdempotent {k i r : ℕ}
    {α : Ultrafilter (NonzeroHead k)} (hα : IsShiftIdempotent α) (hi : i < k) (hr : r < k) :
    α.map (fun x ↦ (shiftZero k)^[i] x.1) + α.map (fun x ↦ (shiftZero k)^[r] x.1) =
      α.map (fun x ↦ (shiftZero k)^[min i r] x.1) := by
  change ufShift α i + ufShift α r = ufShift α (min i r)
  have hfin := isShiftIdempotent_iff_map_fin.mp hα
  rcases le_total i r with hir | hri
  · rw [Nat.min_eq_left hir]
    have hcomp : ufShift α r = (ufShift α (r - i)).map (fun x ↦ (shiftZero k)^[i] x) := by
      simp only [ufShift, Ultrafilter.map_map]
      congr 1
      ext x a
      change (shiftZero k)^[r] x.1 a = (shiftZero k)^[i] ((shiftZero k)^[r - i] x.1) a
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hir]
    have hcomp_id : ufShift α i = (ufFin α).map (fun x ↦ (shiftZero k)^[i] x) := rfl
    rw [hcomp_id, hcomp, ← map_shiftZero_iterate]
    have hsub : r - i < k := by omega
    dsimp only [ufFin, ufShift]
    rw [(hfin (r - i) hsub).2]
  · rw [Nat.min_eq_right hri]
    have hcomp : ufShift α i = (ufShift α (i - r)).map (fun x ↦ (shiftZero k)^[r] x) := by
      simp only [ufShift, Ultrafilter.map_map]
      congr 1
      ext x a
      change (shiftZero k)^[i] x.1 a = (shiftZero k)^[r] ((shiftZero k)^[i - r] x.1) a
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hri]
    have hcomp_id : ufShift α r = (ufFin α).map (fun x ↦ (shiftZero k)^[r] x) := rfl
    rw [hcomp, hcomp_id, ← map_shiftZero_iterate]
    have hsub : i - r < k := by omega
    dsimp only [ufFin, ufShift]
    rw [(hfin (i - r) hsub).1]

/-- Every shift-idempotent ultrafilter on `X_k` concentrates on `ℕ₊^k` (`Set.range
(pnatTupleToNonzeroHead k hk)`). -/
theorem set_range_pnatTupleToNonzeroHead_mem_of_isShiftIdempotent {k : ℕ} (hk : 0 < k)
    {α : Ultrafilter (NonzeroHead k)} (hα : IsShiftIdempotent α) :
    Set.range (pnatTupleToNonzeroHead k hk) ∈ α := by
  have hfin := isShiftIdempotent_iff_map_fin.mp hα
  have hcoord : ∀ r : Fin k, {x : NonzeroHead k | 0 < x.1 r} ∈ α := by
    intro r
    let S : Set (Fin k → ℕ) := {x : Fin k → ℕ | 0 < x r}
    have hmem : S ∈ ufShift α r.1 + ufFin α := by
      change ∀ᶠ z in (α : Filter (NonzeroHead k)), ∀ᶠ x in (α : Filter (NonzeroHead k)),
        0 < ((shiftZero k)^[r.1] z.1 + x.1) r
      filter_upwards with z
      filter_upwards with x
      have hz0 : 0 < z.1 ⟨0, hk⟩ := z.head_pos hk
      have hsh : ((shiftZero k)^[r.1] z.1) r = z.1 ⟨0, hk⟩ := by
        rw [shiftZero_iterate]
        simp only [le_refl, ↓reduceIte]
        exact congrArg z.1 (Fin.ext (Nat.sub_self r.1))
      change 0 < ((shiftZero k)^[r.1] z.1) r + x.1 r
      rw [hsh]
      exact Nat.add_pos_left hz0 _
    have heq := (hfin r.1 r.2).1
    change ufShift α r.1 + ufFin α = ufFin α at heq
    rw [heq] at hmem
    exact Ultrafilter.mem_map.mp hmem
  have hinter : (⋂ r : Fin k, {x : NonzeroHead k | 0 < x.1 r}) ∈ α :=
    (Filter.iInter_mem).mpr hcoord
  refine Filter.mem_of_superset hinter fun x hx ↦ ?_
  rw [Set.mem_iInter] at hx
  refine ⟨fun r ↦ ⟨x.1 r, hx r⟩, Subtype.ext <| funext fun r ↦ ?_⟩
  exact pnatTupleToNonzeroHead_apply k hk _ r

private def appendOne {k : ℕ} (hk : 0 < k) (x : NonzeroHead k) : NonzeroHead (k + 1) :=
  NonzeroHead.mk (Nat.succ_pos k) (fun i ↦ if h : i.1 < k then x.1 ⟨i.1, h⟩ else 1) (by
    simpa [hk] using x.head_pos hk)

private lemma proj_appendOne {k : ℕ} (hk : 0 < k) (x : NonzeroHead k) :
    projNonzeroHead hk (Nat.le_succ k) (appendOne hk x) = x := by
  ext i
  simp [appendOne, i.2]

private lemma appendOne_mem_range_pnat {k : ℕ} (hk : 0 < k) {x : NonzeroHead k}
    (hx : x ∈ Set.range (pnatTupleToNonzeroHead k hk)) :
    appendOne hk x ∈ Set.range (pnatTupleToNonzeroHead (k + 1) (Nat.succ_pos k)) := by
  rcases hx with ⟨y, rfl⟩
  refine ⟨fun i ↦ if h : i.1 < k then y ⟨i.1, h⟩ else 1, Subtype.ext <| funext fun i ↦ ?_⟩
  rw [pnatTupleToNonzeroHead_apply]
  by_cases hi : i.1 < k <;> simp [appendOne, hi, pnatTupleToNonzeroHead_apply]

private lemma shiftZero_succ_append {k s : ℕ} (hk : 0 < k) (x : NonzeroHead (k + 1)) :
    (shiftZero (k + 1))^[s + 1] x.1 =
      padFin (Nat.le_succ k) ((shiftZero k)^[s] (projNonzeroHead hk (Nat.le_succ k) x).1) := by
  ext i
  have hsub : k + 1 - k = 1 := by omega
  simp only [shiftZero_iterate, padFin_apply, coe_projNonzeroHead, projFin_apply, hsub]
  by_cases hi1 : 1 ≤ i.1
  · by_cases his : s + 1 ≤ i.1
    · have his' : s ≤ i.1 - 1 := by omega
      simp only [hi1, his, his', ↓reduceIte, ↓reduceDIte]
      exact congrArg x.1 (Fin.ext (by dsimp; omega))
    · have his' : ¬ s ≤ i.1 - 1 := by omega
      simp [hi1, his, his']
  · have his : ¬ s + 1 ≤ i.1 := by omega
    simp [hi1, his]

private lemma isShiftIdempotent_step {k : ℕ} (hk : 0 < k)
    {β : Ultrafilter (NonzeroHead k)} (hβ : IsShiftIdempotent β)
    (hβN : Set.range (pnatTupleToNonzeroHead k hk) ∈ β) :
    ∃ α : Ultrafilter (NonzeroHead (k + 1)),
      IsShiftIdempotent α ∧ Set.range (pnatTupleToNonzeroHead (k + 1) (Nat.succ_pos k)) ∈ α := by
  have hk1 : 0 < k + 1 := Nat.succ_pos k
  have hk2 : 2 ≤ k + 1 := Nat.succ_le_succ hk
  let S_pnat : Set (NonzeroHead (k + 1)) := Set.range (pnatTupleToNonzeroHead (k + 1) hk1)
  let u₀ : Ultrafilter (NonzeroHead (k + 1)) := β.map (appendOne hk)
  have hu₀_pnat : S_pnat ∈ u₀ := by
    change appendOne hk ⁻¹' S_pnat ∈ β
    exact Filter.mem_of_superset hβN fun x hx ↦ appendOne_mem_range_pnat hk hx
  have hu₀_shift : shiftZeroStar hk2 u₀ = β := by
    dsimp only [u₀]
    rw [shiftZeroStar_def, Ultrafilter.map_map]
    have hcomp : projNonzeroHead hk (Nat.le_succ k) ∘ appendOne hk = id := by
      ext x i
      simp [proj_appendOne hk x]
    simp [hcomp]
  let L : Set (Ultrafilter (NonzeroHead (k + 1))) :=
    {u | S_pnat ∈ u ∧ shiftZeroStar hk2 u = β ∧ hetAddRightUF (Nat.le_succ k) u β = u}
  have hshift_het_right : ∀ u : Ultrafilter (NonzeroHead (k + 1)),
      shiftZeroStar hk2 u = β → shiftZeroStar hk2 (hetAddRightUF (Nat.le_succ k) u β) = β := by
    intro u hu
    rcases Nat.eq_or_lt_of_le hk with rfl | hk_gt
    · rw [shiftZeroStar_hetAddRightUF_one hk2 u β, hu]
    · have h2k : 2 ≤ k := hk_gt
      rw [shiftZeroStar_hetAddRightUF_two_le h2k (Nat.le_succ k) u β, hu]
      have h1k : 1 < k := h2k
      have hβ1 := (hβ 1 h1k).2
      simpa [shiftZeroStarIter_one] using hβ1
  have hhet_pnat : ∀ {u : Ultrafilter (NonzeroHead (k + 1))},
      S_pnat ∈ u → S_pnat ∈ hetAddRightUF (Nat.le_succ k) u β := by
    intro u hu
    rw [mem_hetAddRightUF_iff]
    filter_upwards [hu] with x hx
    filter_upwards [hβN] with y hy
    rcases hx with ⟨x', rfl⟩
    rcases hy with ⟨y', rfl⟩
    let z' : Fin (k + 1) → ℕ+ := fun i ↦
      ⟨(x' i : ℕ) + (padFin (Nat.le_succ k) (fun j ↦ (y' j : ℕ))) i,
        Nat.add_pos_left (x' i).pos _⟩
    refine ⟨z', Subtype.ext <| funext fun i ↦ ?_⟩
    rw [pnatTupleToNonzeroHead_apply, coe_hetAddRightNonzeroHead, Pi.add_apply,
      pnatTupleToNonzeroHead_apply]
    simp [z', pnatTupleToNonzeroHead_apply]
  have hβ_idem : β + β = β := hβ.add_self hk
  have hβ_fin :
      β.map (Subtype.val : NonzeroHead k → Fin k → ℕ) + β.map Subtype.val =
        β.map Subtype.val := by
    simpa using (isShiftIdempotent_iff_map_fin.mp hβ 0 hk).1
  have hpnat_add : ∀ {u v : Ultrafilter (NonzeroHead (k + 1))},
      S_pnat ∈ u → S_pnat ∈ v → S_pnat ∈ u + v := by
    intro u v hu hv
    change ∀ᶠ x in (u : Filter (NonzeroHead (k + 1))),
      ∀ᶠ y in (v : Filter (NonzeroHead (k + 1))), x + y ∈ S_pnat
    filter_upwards [hu] with x hx
    filter_upwards [hv] with y hy
    rcases hx with ⟨x', rfl⟩
    rcases hy with ⟨y', rfl⟩
    refine ⟨x' + y', Subtype.ext <| funext fun i ↦ ?_⟩
    rw [pnatTupleToNonzeroHead_apply]
    simp [pnatTupleToNonzeroHead_apply]
  have hmap_pad_eq :
      β.map (fun x : NonzeroHead k ↦ padFin (Nat.le_succ k) (x : Fin k → ℕ)) =
        (β.map Subtype.val).map (padFin (Nat.le_succ k)) := by
    rw [Ultrafilter.map_map]
    rfl
  have hne : L.Nonempty := by
    refine ⟨hetAddRightUF (Nat.le_succ k) u₀ β, hhet_pnat hu₀_pnat,
      hshift_het_right u₀ hu₀_shift, ?_⟩
    apply ultrafilter_map_injective (Subtype.coe_injective :
      Function.Injective (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)))
    change (hetAddRightUF (Nat.le_succ k) (hetAddRightUF (Nat.le_succ k) u₀ β) β).map
        (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) =
      (hetAddRightUF (Nat.le_succ k) u₀ β).map
        (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ))
    rw [map_toFin_hetAddRightUF, map_toFin_hetAddRightUF, hmap_pad_eq, add_assoc,
      ← map_padFin_addHom, hβ_fin]
  have hclosed : IsClosed L := by
    have h1 : IsClosed {u : Ultrafilter (NonzeroHead (k + 1)) | S_pnat ∈ u} :=
      ultrafilter_isClosed_basic S_pnat
    have h2 : IsClosed {u : Ultrafilter (NonzeroHead (k + 1)) | shiftZeroStar hk2 u = β} :=
      isClosed_singleton.preimage (continuous_shiftZeroStar hk2)
    have h3 : IsClosed {u : Ultrafilter (NonzeroHead (k + 1)) |
        hetAddRightUF (Nat.le_succ k) u β = u} :=
      isClosed_eq (continuous_hetAddRightUF_left (Nat.le_succ k) β) continuous_id
    exact h1.inter (h2.inter h3)
  have hsub : ∀ u ∈ L, ∀ v ∈ L, u + v ∈ L := by
    intro u ⟨hu_p, hu_s, _⟩ v ⟨hv_p, hv_s, hv_r⟩
    refine ⟨hpnat_add hu_p hv_p, ?_, ?_⟩
    · rw [shiftZeroStar_add hk2, hu_s, hv_s, hβ_idem]
    · apply ultrafilter_map_injective (Subtype.coe_injective :
        Function.Injective (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)))
      change (hetAddRightUF (Nat.le_succ k) (u + v) β).map
          (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) =
        (u + v).map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ))
      rw [map_toFin_hetAddRightUF]
      have hmap_uv :
          (u + v).map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) =
            u.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) +
              v.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) := by
        refine Ultrafilter.ext fun s ↦ ?_
        change (∀ᶠ z in ((u + v).map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) :
              Filter (Fin (k + 1) → ℕ)), z ∈ s) ↔
          (∀ᶠ z in (u.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) +
              v.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) :
              Filter (Fin (k + 1) → ℕ)), z ∈ s)
        simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map,
          AddMemClass.coe_add]
      rw [hmap_uv, add_assoc]
      have hv_r' :
          v.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) +
              β.map (fun x : NonzeroHead k ↦ padFin (Nat.le_succ k) (x : Fin k → ℕ)) =
            v.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) := by
        have hcongr := congrArg
          (Ultrafilter.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ))) hv_r
        rwa [map_toFin_hetAddRightUF] at hcongr
      rw [hv_r']
  obtain ⟨w, ⟨hw_p, hw_s, hw_r⟩, hw_idem⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left L hne hclosed.isCompact hsub
  let α : Ultrafilter (NonzeroHead (k + 1)) := hetAddLeftUF (Nat.le_succ k) β w
  refine ⟨α, ?_, ?_⟩
  · rw [isShiftIdempotent_iff_map_fin]
    have hα_shift : shiftZeroStar hk2 α = β := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hk_gt
      · rw [shiftZeroStar_hetAddLeftUF_one hk2 β w, hw_s]
      · have h2k : 2 ≤ k := hk_gt
        rw [shiftZeroStar_hetAddLeftUF_two_le h2k (Nat.le_succ k) β w, hw_s]
        have hβ1 := (hβ 1 hk_gt).1
        simpa [shiftZeroStarIter_one] using hβ1
    have hα_fin : α.map Subtype.val =
        (β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val := by
      have h1 : α.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) =
          β.map (fun x : NonzeroHead k ↦ padFin (Nat.le_succ k) (x : Fin k → ℕ)) +
            w.map (fun x : NonzeroHead (k + 1) ↦ (x : Fin (k + 1) → ℕ)) :=
        map_toFin_hetAddLeftUF (Nat.le_succ k) β w
      rw [hmap_pad_eq] at h1
      exact h1
    have hw_r_fin : w.map Subtype.val + (β.map Subtype.val).map (padFin (Nat.le_succ k)) =
        w.map Subtype.val := by
      have hcongr := congrArg (Ultrafilter.map Subtype.val) hw_r
      change (hetAddRightUF (Nat.le_succ k) w β).map (fun x : NonzeroHead (k + 1) ↦
          (x : Fin (k + 1) → ℕ)) = w.map Subtype.val at hcongr
      rw [map_toFin_hetAddRightUF, hmap_pad_eq] at hcongr
      exact hcongr
    have hw_idem_fin : w.map Subtype.val + w.map Subtype.val = w.map Subtype.val := by
      have hcongr := congrArg (Ultrafilter.map Subtype.val) hw_idem
      have hmap_ww :
          (w.map (Subtype.val : NonzeroHead (k + 1) → Fin (k + 1) → ℕ) + w.map Subtype.val) =
            (w + w).map Subtype.val := by
        refine Ultrafilter.ext fun s ↦ ?_
        change (∀ᶠ z in (w.map (Subtype.val : NonzeroHead (k + 1) → Fin (k + 1) → ℕ) +
              w.map Subtype.val : Filter (Fin (k + 1) → ℕ)), z ∈ s) ↔
          (∀ᶠ z in ((w + w).map Subtype.val : Filter (Fin (k + 1) → ℕ)), z ∈ s)
        simp only [Ultrafilter.eventually_add, Ultrafilter.coe_map, Filter.eventually_map,
          AddMemClass.coe_add]
      exact hmap_ww.trans hcongr
    intro j hj
    rcases j with _ | s
    · simp only [Function.iterate_zero, id_eq, hα_fin]
      have hα_idem :
          ((β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val) +
              ((β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val) =
            (β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val := by
        calc (β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val +
              ((β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val)
            = (β.map Subtype.val).map (padFin (Nat.le_succ k)) +
                ((w.map Subtype.val + (β.map Subtype.val).map (padFin (Nat.le_succ k))) +
                  w.map Subtype.val) := by ac_rfl
          _ = (β.map Subtype.val).map (padFin (Nat.le_succ k)) +
                (w.map Subtype.val + w.map Subtype.val) := by rw [hw_r_fin]
          _ = (β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val := by
                rw [hw_idem_fin]
      exact ⟨hα_idem, hα_idem⟩
    · have hs : s < k := Nat.lt_of_succ_lt_succ hj
      have hsh_eq : α.map (fun x ↦ (shiftZero (k + 1))^[s + 1] x.1) =
          (β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k)) := by
        calc α.map (fun x ↦ (shiftZero (k + 1))^[s + 1] x.1)
            = α.map (fun x ↦ padFin (Nat.le_succ k)
                ((shiftZero k)^[s] (projNonzeroHead hk (Nat.le_succ k) x).1)) := by
                congr 1; funext x; exact shiftZero_succ_append hk x
          _ = ((shiftZeroStar hk2 α).map (fun y ↦ (shiftZero k)^[s] y.1)).map
                (padFin (Nat.le_succ k)) := by
                rw [shiftZeroStar_def, Ultrafilter.map_map, Ultrafilter.map_map]
                rfl
          _ = (β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k)) :=
                congrArg (Ultrafilter.map (padFin (Nat.le_succ k)))
                  (congrArg (Ultrafilter.map (fun y ↦ (shiftZero k)^[s] y.1)) hα_shift)
      have hβs := isShiftIdempotent_iff_map_fin.mp hβ s hs
      rw [hsh_eq, hα_fin]
      constructor
      · calc (β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k)) +
              ((β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val)
            = ((β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k)) +
                (β.map Subtype.val).map (padFin (Nat.le_succ k))) + w.map Subtype.val := by
                rw [add_assoc]
          _ = (β.map (fun y ↦ (shiftZero k)^[s] y.1) + β.map Subtype.val).map
                (padFin (Nat.le_succ k)) + w.map Subtype.val := by
                rw [← map_padFin_addHom]
          _ = (β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val := by
                rw [hβs.1]
      · calc ((β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val) +
              (β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k))
            = (β.map Subtype.val).map (padFin (Nat.le_succ k)) +
                ((w.map Subtype.val + (β.map Subtype.val).map (padFin (Nat.le_succ k))) +
                  (β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k))) := by
                rw [hw_r_fin, add_assoc]
          _ = (β.map Subtype.val).map (padFin (Nat.le_succ k)) +
                (w.map Subtype.val + ((β.map Subtype.val).map (padFin (Nat.le_succ k)) +
                  (β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k)))) := by
                rw [add_assoc]
          _ = (β.map Subtype.val).map (padFin (Nat.le_succ k)) +
                (w.map Subtype.val + (β.map Subtype.val +
                  β.map (fun y ↦ (shiftZero k)^[s] y.1)).map (padFin (Nat.le_succ k))) := by
                rw [← map_padFin_addHom]
          _ = (β.map Subtype.val).map (padFin (Nat.le_succ k)) +
                (w.map Subtype.val + (β.map Subtype.val).map (padFin (Nat.le_succ k))) := by
                rw [hβs.2]
          _ = (β.map Subtype.val).map (padFin (Nat.le_succ k)) + w.map Subtype.val := by
                rw [hw_r_fin]
  · rw [mem_hetAddLeftUF_iff]
    filter_upwards [hβN] with y _
    filter_upwards [hw_p] with z hz
    rcases hz with ⟨z', rfl⟩
    let w' : Fin (k + 1) → ℕ+ := fun i ↦
      ⟨(padFin (Nat.le_succ k) y.1) i + (z' i : ℕ), Nat.add_pos_right _ (z' i).pos⟩
    refine ⟨w', Subtype.ext <| funext fun i ↦ ?_⟩
    rw [pnatTupleToNonzeroHead_apply, coe_hetAddLeftNonzeroHead, Pi.add_apply,
      pnatTupleToNonzeroHead_apply]
    rfl

/-- Existence of a shift-idempotent ultrafilter on `X_k` concentrating on `ℕ₊^k` for every
`k > 0`. -/
theorem exists_shiftIdempotent_ultrafilter {k : ℕ} (hk : 0 < k) :
    ∃ α : Ultrafilter (NonzeroHead k),
      IsShiftIdempotent α ∧ Set.range (pnatTupleToNonzeroHead k hk) ∈ α := by
  induction k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨p, hp⟩ := Ultrafilter.nonempty_addIdempotentSet ℕ+
      let α : Ultrafilter (NonzeroHead 1) := p.map NonzeroHead.equivPNatOfOne.symm
      refine ⟨α, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj
        subst hj0
        have hα_idem : α + α = α := by
          refine Ultrafilter.ext fun s ↦ ?_
          change (∀ᶠ x in (p : Filter ℕ+), ∀ᶠ y in (p : Filter ℕ+),
              NonzeroHead.equivPNatOfOne.symm x + NonzeroHead.equivPNatOfOne.symm y ∈ s) ↔
            (∀ᶠ z in (p : Filter ℕ+), NonzeroHead.equivPNatOfOne.symm z ∈ s)
          have hadd : ∀ x y : ℕ+, NonzeroHead.equivPNatOfOne.symm x +
              NonzeroHead.equivPNatOfOne.symm y = NonzeroHead.equivPNatOfOne.symm (x + y) :=
            fun x y ↦ (NonzeroHead.equivPNatOfOne.symm.map_add x y).symm
          simp only [hadd]
          change (∀ᶠ z in ↑(p + p), NonzeroHead.equivPNatOfOne.symm z ∈ s) ↔ _
          rw [hp]
        simpa [Nat.sub_zero, shiftZeroStarIter_zero, hetAddLeftUF_self, hetAddRightUF_self] using
          And.intro hα_idem hα_idem
      · refine Filter.mem_of_superset Filter.univ_mem fun x _ ↦ ?_
        refine ⟨fun _ ↦ ⟨x.1 0, x.head_pos Nat.one_pos⟩, Subtype.ext <| funext fun i ↦ ?_⟩
        have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
        subst hi
        exact pnatTupleToNonzeroHead_apply 1 hk _ 0
    · obtain ⟨β, hβ, hβN⟩ := ih hk_pos
      exact isShiftIdempotent_step hk_pos hβ hβN

end ShiftIdempotents

end Combinatorics
