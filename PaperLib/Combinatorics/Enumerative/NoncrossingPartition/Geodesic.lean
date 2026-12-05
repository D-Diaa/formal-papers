module

public import TauCeti.Combinatorics.NoncrossingPartition.FormPerm
public import TauCeti.Combinatorics.NoncrossingPartition.Reverse

import TauCeti.Combinatorics.NoncrossingPartition.Geodesic
import TauCeti.Combinatorics.NoncrossingPartition.Interval
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Dihedral Symmetries, Rank Grading, and Biane's Geodesic Isomorphism

This module develops the dihedral symmetry group and periodic Kreweras orbits on `NC(Fin n)`, the
Jordan–Dedekind rank grading and covering characterization of `NC(s)` on arbitrary finite subsets of
linear orders, the absolute reflection partial order on finite symmetric groups, and Biane's
geodesic order isomorphism identifying `NC(s)` with the reflection interval below the full
increasing cycle of `s`.

## Main declarations

* `PaperLib.NoncrossingPartition.card_parts_rotate`, `card_parts_rotate_symm`,
  `card_parts_reverse`, `rotate_iterate_self`, `reverse_rotate_reverse`,
  `reverse_trans_rotate_trans_reverse`: block-count preservation and dihedral group relations on
  `NC(Fin n)`.
* `PaperLib.NoncrossingPartition.kreweras_reverse`, `reverse_kreweras_reverse`,
  `kreweras_iterate_two_mul`, `kreweras_iterate_two_mul_self`: Kreweras-reversal intertwining and
  `2 * n`-periodicity of `kreweras`.
* `PaperLib.NoncrossingPartition.rank`, `rank_add_card_parts`, `rank_add_rank_kreweras`,
  `card_parts_lt_of_lt`, `rank_strictMono`, `exists_gt_lt_card_parts_add_one`,
  `covBy_iff_card_parts_eq`, `covBy_iff_rank_eq`: lattice rank, Jordan–Dedekind grading, and
  covering characterization in `NC(s)`.
* `PaperLib.Equiv.Perm.ReflectionLE`, `PaperLib.Equiv.Perm.ReflectionOrder`,
  `PaperLib.Equiv.Perm.toReflectionOrder`, `PaperLib.Equiv.Perm.ofReflectionOrder`,
  `PaperLib.Equiv.Perm.reflectionIntervalDualIso`, `PaperLib.Equiv.Perm.ReflectionLE.sameCycle`,
  `PaperLib.Equiv.Perm.ReflectionLE.apply_eq_self_of_apply_eq_self`: absolute reflection partial
  order, geodesic interval self-duality, and cycle monotonicity.
* `PaperLib.NoncrossingPartition.card_parts_add_orbitCount_inv_mul_formPerm`,
  `le_iff_reflectionLE_formPerm`, `bianeOrderIso`, `bianeFinOrderIso`,
  `ofReflectionOrder_bianeFinOrderIso_kreweras`: Biane's geodesic order isomorphism and Kreweras
  intertwining.
-/

public section

open Equiv Equiv.Perm Finset TauCeti TauCeti.NoncrossingPartition

/-! ### Dihedral symmetries, Kreweras-reversal law, and periodic orbits on `NC(Fin n)` -/

namespace PaperLib.NoncrossingPartition

/-- Pushing a family of finite sets forward along an embedding preserves its cardinality; combined
with `parts_rotate`, `parts_rotate_symm`, and `parts_reverse`, this simplifies `#π.1.parts` under
`rotate n`, `(rotate n).symm`, and `reverse n`. -/
@[simp] theorem card_image_map {α β : Type*} [DecidableEq β] (s : Finset (Finset α)) (f : α ↪ β) :
    #(s.image fun B ↦ B.map f) = #s :=
  card_image_of_injective s (map_injective f)

section Dihedral
variable {n : ℕ}
/-- Two positions of `Fin n` lie in a common part of `reverse n π` if and only if their reversed
positions lie in a common part of `π`. -/
@[simp] theorem mem_part_reverse (π : NoncrossingPartition (univ : Finset (Fin n))) {x y : Fin n} :
    y ∈ (reverse n π).1.part x ↔ Fin.rev y ∈ π.1.part (Fin.rev x) := by
  simp only [Finpartition.mem_part_iff_exists, parts_reverse, mem_image,
    exists_exists_and_eq_and, mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply]

/-- Cyclic rotation `rotate n` preserves the number of blocks of a noncrossing partition. -/
@[grind =] theorem card_parts_rotate (π : NoncrossingPartition (univ : Finset (Fin n))) :
    #(rotate n π).1.parts = #π.1.parts := by simp

/-- Inverse cyclic rotation `(rotate n).symm` preserves the number of blocks of `π`. -/
@[grind =] theorem card_parts_rotate_symm (π : NoncrossingPartition (univ : Finset (Fin n))) :
    #((rotate n).symm π).1.parts = #π.1.parts := by simp

/-- Order reversal `reverse n` preserves the number of blocks of a noncrossing partition. -/
@[grind =] theorem card_parts_reverse (π : NoncrossingPartition (univ : Finset (Fin n))) :
    #(reverse n π).1.parts = #π.1.parts := by simp

/-- Iterating cyclic rotation `n` times on `NC(Fin n)` acts as the identity. -/
@[simp] theorem rotate_iterate_self (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ((rotate n)^[n]) π = π := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Subsingleton.elim _ _
  have hpow : finRotate n ^ n = 1 := by
    have hord := orderOf_finRotate hn.ne'
    conv_lhs => rhs; rw [← hord]
    exact pow_orderOf_eq_one _
  have hit : ∀ m (σ : NoncrossingPartition (univ : Finset (Fin n))) (x y : Fin n),
      y ∈ (((rotate n)^[m]) σ).1.part x ↔
        ((finRotate n).symm ^ m) y ∈ σ.1.part (((finRotate n).symm ^ m) x) := by
    intro m; induction m with
    | zero => intro σ x y; simp
    | succ m ih =>
      intro σ x y; rw [Function.iterate_succ_apply', mem_part_rotate, ih]
      simp only [pow_succ, Perm.mul_apply]
  refine Subtype.ext (Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_)
  have hsymm : (finRotate n).symm ^ n = 1 := by
    change (finRotate n)⁻¹ ^ n = 1; rw [inv_pow, hpow, inv_one]
  rw [hit, hsymm]; simp

/-- Iterating inverse cyclic rotation `n` times on `NC(Fin n)` acts as the identity. -/
@[simp] theorem rotate_symm_iterate_self (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (((rotate n).symm)^[n]) π = π := by
  have hit : Function.LeftInverse ⇑(rotate n).symm ⇑(rotate n) := (rotate n).symm_apply_apply
  have hself := congrArg (((rotate n).symm)^[n]) (rotate_iterate_self π)
  rw [hit.iterate n π] at hself; exact hself.symm

private theorem rev_finRotate_rev (x : Fin n) :
    Fin.rev (finRotate n (Fin.rev x)) = (finRotate n).symm x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := x.pos; omega⟩
  apply Fin.ext
  have hval (i : Fin (k + 1)) :
      (finRotate (k + 1) i : ℕ) = if (i : ℕ) = k then 0 else (i : ℕ) + 1 := by
    rw [coe_finRotate]; simp only [Fin.ext_iff, Fin.val_last]
  rw [Fin.val_rev, hval, Fin.val_rev]
  by_cases hx0 : x = 0
  · subst hx0
    have hsymm : (finRotate (k + 1)).symm 0 = Fin.last k :=
      (finRotate (k + 1)).symm_apply_eq.2 finRotate_last.symm
    rw [hsymm, Fin.val_zero, Fin.val_last]; split_ifs <;> omega
  · rw [coe_finRotate_symm_of_ne_zero hx0]
    have hxpos : 0 < (x : ℕ) := Fin.pos_iff_ne_zero.2 hx0
    have _hxlt : (x : ℕ) < k + 1 := x.isLt
    split_ifs <;> omega

/-- Conjugating cyclic rotation by order reversal on `NC(Fin n)` inverts the rotation. -/
@[simp] theorem reverse_rotate_reverse (π : NoncrossingPartition (univ : Finset (Fin n))) :
    reverse n (rotate n (reverse n π)) = (rotate n).symm π := by
  refine Subtype.ext (Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_)
  rw [mem_part_reverse, mem_part_rotate, mem_part_reverse, mem_part_rotate_symm]
  have hrev (z : Fin n) : Fin.rev ((finRotate n).symm (Fin.rev z)) = finRotate n z := by
    have h1 := congrArg Fin.rev (rev_finRotate_rev (finRotate n z))
    rw [Fin.rev_rev, Equiv.symm_apply_apply] at h1
    have h2 := congrArg (finRotate n).symm h1; rw [Equiv.symm_apply_apply] at h2
    have h3 := congrArg Fin.rev h2; rwa [Fin.rev_rev, eq_comm] at h3
  rw [hrev, hrev]

/-- Bundled dihedral relation `(reverse n).trans ((rotate n).trans (reverse n)) = (rotate n).symm`
on `NC(Fin n)`. -/
theorem reverse_trans_rotate_trans_reverse :
    (reverse n).trans ((rotate n).trans (reverse n)) = (rotate n).symm :=
  OrderIso.ext (funext reverse_rotate_reverse)

/-- Conjugating inverse cyclic rotation by order reversal on `NC(Fin n)` gives forward rotation. -/
@[simp] theorem reverse_rotate_symm_reverse (π : NoncrossingPartition (univ : Finset (Fin n))) :
    reverse n ((rotate n).symm (reverse n π)) = rotate n π := by
  simpa using (congrArg (reverse n) (reverse_rotate_reverse (reverse n π))).symm

/-- Order reversal intertwines the Kreweras complement on `NC(Fin n)` up to one inverse cyclic
rotation step: `kreweras (reverse n π) = (rotate n).symm (reverse n (kreweras π))`. -/
theorem kreweras_reverse (π : NoncrossingPartition (univ : Finset (Fin n))) :
    kreweras (reverse n π) = (rotate n).symm (reverse n (kreweras π)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Subsingleton.elim _ _
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hle : ((rotate (k + 1)).symm (reverse (k + 1) (kreweras π))).1 ≤
      (kreweras (reverse (k + 1) π)).1 := by
    rw [coe_kreweras, Finpartition.le_kreweras_iff]
    intro x y hy a b hb
    rw [mem_part_rotate_symm, mem_part_reverse, coe_kreweras] at hy
    rw [mem_part_reverse] at hb
    have hK := (Finpartition.mem_part_kreweras_iff.1 hy).2.2
    have hval (i : Fin (k + 1)) :
        (finRotate (k + 1) i : ℕ) = if (i : ℕ) = k then 0 else (i : ℕ) + 1 := by
      rw [coe_finRotate]; simp only [Fin.ext_iff, Fin.val_last]
    set x' := Fin.rev (finRotate (k + 1) x); set y' := Fin.rev (finRotate (k + 1) y)
    have hsame : a.rev ∈ Set.uIoc x' y' ↔ b.rev ∈ Set.uIoc x' y' :=
      ⟨hK a.rev b.rev hb, hK b.rev a.rev (Finpartition.mem_part_comm.1 hb)⟩
    have hx' : (x' : ℕ) = k + 1 - ((if (x : ℕ) = k then 0 else (x : ℕ) + 1) + 1) := by
      dsimp only [x']; rw [Fin.val_rev, hval]
    have hy' : (y' : ℕ) = k + 1 - ((if (y : ℕ) = k then 0 else (y : ℕ) + 1) + 1) := by
      dsimp only [y']; rw [Fin.val_rev, hval]
    have ha' := Fin.val_rev a; have hb' := Fin.val_rev b
    have hxl := x.isLt; have hyl := y.isLt; have hal := a.isLt; have hbl := b.isLt
    simp only [Set.mem_uIoc, Fin.lt_def, Fin.le_def, ha', hb', hx', hy'] at hsame ⊢
    split_ifs at hsame <;> constructor <;> rintro ⟨_, _, _⟩ <;> omega
  refine (Subtype.ext (Finpartition.eq_of_le_of_card_parts_le hle ?_)).symm
  have hne : (univ : Finset (Fin (k + 1))).Nonempty := univ_nonempty
  have hc1 := card_parts_add_card_parts_kreweras π hne
  have hc2 := card_parts_add_card_parts_kreweras (reverse (k + 1) π) hne
  rw [card_parts_rotate_symm, card_parts_reverse]
  rw [card_parts_reverse] at hc2; omega

/-- Conjugating the Kreweras complement by order reversal on `NC(Fin n)` shifts forward by one
cyclic rotation step: `reverse n (kreweras (reverse n π)) = rotate n (kreweras π)`. -/
theorem reverse_kreweras_reverse (π : NoncrossingPartition (univ : Finset (Fin n))) :
    reverse n (kreweras (reverse n π)) = rotate n (kreweras π) := by
  rw [kreweras_reverse, reverse_rotate_symm_reverse]

/-- For every `m : ℕ`, the `(2 * m)`-th iterate of the Kreweras complement on `NC(Fin n)` equals
`m`-fold inverse cyclic rotation. -/
theorem kreweras_iterate_two_mul (m : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (kreweras^[2 * m]) π = (((rotate n).symm)^[m]) π := by
  have hsq : (kreweras^[2] : NoncrossingPartition (univ : Finset (Fin n)) → _) = (rotate n).symm :=
    funext kreweras_kreweras
  rw [Function.iterate_mul, hsq]

/-- Iterating the Kreweras complement `2 * n` times on `NC(Fin n)` acts as the identity. -/
@[simp] theorem kreweras_iterate_two_mul_self (π : NoncrossingPartition (univ : Finset (Fin n))) :
    (kreweras^[2 * n]) π = π := by
  rw [kreweras_iterate_two_mul, rotate_symm_iterate_self]
end Dihedral

/-! ### Lattice rank and covering characterization in `NC(s)` -/

section RankAndCovering
variable {α : Type*} [LinearOrder α] {s : Finset α}
/-- The lattice rank `#s - #π.1.parts` of a noncrossing partition `π` of `s`. -/
def rank (π : NoncrossingPartition s) : ℕ := #s - #π.1.parts

/-- Definitional formula `rank π = #s - #π.1.parts` for the lattice rank in `NC(s)`. -/
theorem rank_def (π : NoncrossingPartition s) : rank π = #s - #π.1.parts := (rfl)

/-- For every `π : NoncrossingPartition s`, its rank plus its number of blocks equals `#s`. -/
@[simp, grind =]
theorem rank_add_card_parts (π : NoncrossingPartition s) : rank π + #π.1.parts = #s :=
  Nat.sub_add_cancel π.1.card_parts_le_card

/-- The finest partition `⊥` of `s` has rank `0`. -/
@[simp] theorem rank_bot : rank (⊥ : NoncrossingPartition s) = 0 := by simp [rank]

/-- The coarsest partition `⊤` of `s` has rank `#s - 1` (and `0` when `s = ∅`). -/
@[simp] theorem rank_top : rank (⊤ : NoncrossingPartition s) = #s - 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [rank]
  · simp [rank, Finpartition.parts_top hs.ne_empty]

/-- A noncrossing partition of `s` has rank `0` if and only if it is `⊥`. -/
@[simp] theorem rank_eq_zero_iff {π : NoncrossingPartition s} : rank π = 0 ↔ π = ⊥ := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact rank_bot⟩
  have hsum := rank_add_card_parts π
  have hc : #(⊥ : Finpartition s).parts ≤ #π.1.parts := by rw [Finpartition.card_bot]; omega
  exact (Subtype.ext (Finpartition.eq_of_le_of_card_parts_le bot_le hc)).symm

/-- On a nonempty finite set `s`, the ranks of `π` and its Kreweras complement sum to `#s - 1`. -/
theorem rank_add_rank_kreweras (π : NoncrossingPartition s) (hs : s.Nonempty) :
    rank π + rank (kreweras π) = #s - 1 := by
  have h1 := rank_add_card_parts π; have h2 := rank_add_card_parts (kreweras π)
  have hK := card_parts_add_card_parts_kreweras π hs; omega

/-- Strict coarsening in `NC(s)` strictly decreases the number of blocks. -/
theorem card_parts_lt_of_lt {σ π : NoncrossingPartition s} (h : σ < π) : #π.1.parts < #σ.1.parts :=
  lt_of_le_of_ne (Finpartition.card_mono h.le) fun hc ↦
    h.ne (Subtype.ext (Finpartition.eq_of_le_of_card_parts_le h.le hc.ge))

/-- The lattice rank `rank` is strictly monotone on `NC(s)`. -/
theorem rank_strictMono : StrictMono (rank (s := s)) := by
  intro σ π h
  have hlt := card_parts_lt_of_lt h
  have h1 := rank_add_card_parts σ; have h2 := rank_add_card_parts π; omega

private theorem exists_strict_between_of_card_parts_lt {σ π : NoncrossingPartition s} (h : σ ≤ π)
    (hc : #π.1.parts + 1 < #σ.1.parts) :
    ∃ θ : NoncrossingPartition s, σ < θ ∧ θ < π := by
  classical
  let f := π.iicOrderIso ⟨σ, h⟩
  have hsum_parts (g : (B : π.1.parts) → NoncrossingPartition B.1) :
      #(π.iicOrderIso.symm g).1.1.parts = ∑ B : π.1.parts, #(g B).1.parts := by
    have hs := Finpartition.sum_parts_bind π.1 (fun B hB ↦ (g ⟨B, hB⟩).1) fun _ ↦ (1 : ℕ)
    simpa [coe_iicOrderIso_symm_apply, univ_eq_attach] using hs
  have hsum : #σ.1.parts = ∑ B : π.1.parts, #(f B).1.parts := by
    have hf : (π.iicOrderIso.symm f).1 = σ := by simp [f]
    simpa [hf] using hsum_parts f
  have hex : ∃ B₀ : π.1.parts, 2 ≤ #(f B₀).1.parts := by
    by_contra! hle1
    have hsum_le : ∑ B : π.1.parts, #(f B).1.parts ≤ #π.1.parts :=
      (sum_le_sum fun B _ ↦ Nat.lt_succ_iff.1 (hle1 B)).trans_eq (by simp)
    omega
  obtain ⟨B₀, hB₀_card⟩ := hex
  set P₀ := (f B₀).1; have hP₀_nc : P₀.IsNoncrossing := (f B₀).2
  have hB₀_ne : B₀.1.Nonempty := π.1.nonempty_of_mem_parts B₀.2
  have hP₀_ne_top : P₀ ≠ ⊤ := fun htop ↦ by
    rw [htop, Finpartition.parts_top hB₀_ne.ne_empty, card_singleton] at hB₀_card; omega
  obtain ⟨m, hm, hm_min⟩ := B₀.1.exists_min_image id hB₀_ne
  have hsdiff_ne : (B₀.1 \ P₀.part m).Nonempty := by
    rw [sdiff_nonempty]; intro hsub
    have heq : P₀.part m = B₀.1 := Subset.antisymm (P₀.part_subset m) hsub
    have hmem : P₀.part m ∈ P₀.parts := P₀.part_mem.2 hm
    rw [heq] at hmem; exact hP₀_ne_top (Finpartition.eq_top_of_mem_parts hmem)
  obtain ⟨j, hj_mem, hj_min⟩ := (B₀.1 \ P₀.part m).exists_min_image id hsdiff_ne
  obtain ⟨hjB, hjm_not⟩ := mem_sdiff.1 hj_mem
  have hmj : m < j := lt_of_le_of_ne (hm_min j hjB) fun hmj_eq ↦
    hjm_not (hmj_eq ▸ P₀.mem_part_self.2 hm)
  obtain ⟨i, hi_mem, hi_max⟩ := {z ∈ B₀.1 | z < j}.exists_max_image id ⟨m, mem_filter.2 ⟨hm, hmj⟩⟩
  obtain ⟨hiB, hij⟩ := mem_filter.1 hi_mem
  have hi_in_m : i ∈ P₀.part m := by
    by_contra hi_not; exact hij.not_ge (hj_min i (mem_sdiff.2 ⟨hiB, hi_not⟩))
  have hji_not : j ∉ P₀.part i := fun hji ↦
    hjm_not (P₀.part_eq_of_mem (P₀.part_mem.2 hm) hi_in_m ▸ hji)
  have hadj : ∀ z ∈ B₀.1, z ≤ i ∨ j ≤ z := fun z hz ↦
    (lt_or_ge z j).imp (fun hzj ↦ hi_max z (mem_filter.2 ⟨hz, hzj⟩)) id
  obtain ⟨Q₀, hQ₀_nc, hPQ₀, hQ₀_part⟩ := hP₀_nc.exists_part_eq_union hiB hij.le hadj
  have hPQ₀_ne : P₀ ≠ Q₀ := fun heq ↦
    hji_not (heq ▸ hQ₀_part ▸ mem_union_right _ (P₀.mem_part_self.2 hjB))
  let g := Function.update f B₀ ⟨Q₀, hQ₀_nc⟩
  let θ := π.iicOrderIso.symm g
  have hfg : f < g := by
    rw [Pi.lt_def]; refine ⟨fun B ↦ ?_, B₀, ?_⟩
    · by_cases hB : B = B₀
      · subst hB; simp only [g, Function.update_self]; exact hPQ₀
      · simp [g, hB]
    · simp only [g, Function.update_self, lt_iff_le_and_ne]
      exact ⟨hPQ₀, fun heq ↦ hPQ₀_ne (congrArg Subtype.val heq)⟩
  have hσθ : σ < θ.1 :=
    Subtype.coe_lt_coe.2 (by simpa [f, θ] using π.iicOrderIso.symm.lt_iff_lt.2 hfg)
  refine ⟨θ.1, hσθ, lt_of_le_of_ne θ.2 fun hθ_eq ↦ ?_⟩
  have hcard_eq : #θ.1.1.parts = #π.1.parts :=
    congrArg (fun x : NoncrossingPartition s ↦ #x.1.parts) hθ_eq
  rw [hsum_parts g] at hcard_eq
  have hg_pos : ∀ B : π.1.parts, 1 ≤ #(g B).1.parts := fun B ↦
    card_pos.2 ((g B).1.parts_nonempty (π.1.nonempty_of_mem_parts B.2).ne_empty)
  by_cases hQ₀_top : Q₀ = ⊤
  · have hP₀_sub : P₀.parts ⊆ {P₀.part i, P₀.part j} := fun C hC ↦ by
      obtain ⟨x, hxC⟩ := P₀.nonempty_of_mem_parts hC
      have hxU : x ∈ P₀.part i ∪ P₀.part j := by
        rw [← hQ₀_part, hQ₀_top, Finpartition.part_top hiB]; exact P₀.le hC hxC
      rw [mem_insert, mem_singleton, ← P₀.part_eq_of_mem hC hxC]
      exact (mem_union.1 hxU).imp (P₀.part_eq_of_mem (P₀.part_mem.2 hiB))
        (P₀.part_eq_of_mem (P₀.part_mem.2 hjB))
    have hP₀_eq2 : #P₀.parts = 2 :=
      le_antisymm ((card_le_card hP₀_sub).trans card_le_two) hB₀_card
    have hQ₀_eq1 : #Q₀.parts = 1 := by
      rw [hQ₀_top, Finpartition.parts_top hB₀_ne.ne_empty, card_singleton]
    have hsum_diff : ∑ B : π.1.parts, #(g B).1.parts + 1 = ∑ B : π.1.parts, #(f B).1.parts := by
      rw [← sum_erase_add _ _ (mem_univ B₀),
        ← sum_erase_add _ (fun B ↦ #(f B).1.parts) (mem_univ B₀)]
      have heq_erase :
          ∑ x ∈ univ.erase B₀, #(g x).1.parts = ∑ x ∈ univ.erase B₀, #(f x).1.parts :=
        sum_congr rfl fun B hB ↦ by simp [g, (mem_erase.1 hB).1]
      rw [heq_erase]
      simp only [g, Function.update_self, hQ₀_eq1]; change _ + 1 + 1 = _ + #P₀.parts; omega
    omega
  · have hQ₀_ge2 : 2 ≤ #(g B₀).1.parts := by
      have h1 := hg_pos B₀; simp only [g, Function.update_self] at h1 ⊢
      have hne1 := mt (Finpartition.card_parts_eq_one_iff hB₀_ne.ne_empty).1 hQ₀_top; omega
    have hsum_gt : #π.1.parts < ∑ B : π.1.parts, #(g B).1.parts := by
      calc #π.1.parts = ∑ _B : π.1.parts, 1 := by simp
        _ < ∑ B : π.1.parts, #(g B).1.parts :=
            sum_lt_sum (fun B _ ↦ hg_pos B) ⟨B₀, mem_univ B₀, hQ₀_ge2⟩
    omega

/-- **Jordan–Dedekind step lemma for `NC(s)`.** Whenever `σ ≤ π` in `NC(s)` and
`#π.1.parts + 1 < #σ.1.parts`, there exists `τ` satisfying `σ < τ < π` and
`#τ.1.parts + 1 = #σ.1.parts`. -/
theorem exists_gt_lt_card_parts_add_one {σ π : NoncrossingPartition s} (h : σ ≤ π)
    (hc : #π.1.parts + 1 < #σ.1.parts) :
    ∃ τ : NoncrossingPartition s, σ < τ ∧ τ < π ∧ #τ.1.parts + 1 = #σ.1.parts := by
  obtain ⟨θ, hσθ, hθπ⟩ := exists_strict_between_of_card_parts_lt h hc
  have hlt₁ := card_parts_lt_of_lt hσθ; have _hlt₂ := card_parts_lt_of_lt hθπ
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt₁) with heq | hgt
  · exact ⟨θ, hσθ, hθπ, heq⟩
  · obtain ⟨τ, hστ, hτθ, hcard⟩ := exists_gt_lt_card_parts_add_one hσθ.le hgt
    exact ⟨τ, hστ, hτθ.trans hθπ, hcard⟩
termination_by #σ.1.parts - #π.1.parts
decreasing_by omega

/-- **Covering characterization in `NC(s)` by block counts.** A noncrossing partition `π` covers
`σ` (`σ ⋖ π`) if and only if `σ ≤ π` and `#σ.1.parts = #π.1.parts + 1`. -/
theorem covBy_iff_card_parts_eq {σ π : NoncrossingPartition s} :
    σ ⋖ π ↔ σ ≤ π ∧ #σ.1.parts = #π.1.parts + 1 := by
  rw [covBy_iff_lt_and_eq_or_eq]
  refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨hlt.le, ?_⟩, fun ⟨hle, hcard⟩ ↦ ?_⟩
  · have hlt_card := card_parts_lt_of_lt hlt
    by_contra hne
    obtain ⟨τ, hστ, hτπ, -⟩ := exists_gt_lt_card_parts_add_one hlt.le (by omega)
    exact (hcov τ hστ.le hτπ.le).elim (fun h ↦ hστ.ne h.symm) hτπ.ne
  · have hlt : σ < π := lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hcard; omega
    refine ⟨hlt, fun τ hστ hτπ ↦ ?_⟩
    by_contra! hne
    have hlt₁ := card_parts_lt_of_lt (lt_of_le_of_ne hστ hne.1.symm)
    have hlt₂ := card_parts_lt_of_lt (lt_of_le_of_ne hτπ hne.2)
    omega

/-- **Covering characterization in `NC(s)` by lattice rank.** A noncrossing partition `π` covers
`σ` (`σ ⋖ π`) if and only if `σ ≤ π` and `rank π = rank σ + 1`. -/
theorem covBy_iff_rank_eq {σ π : NoncrossingPartition s} :
    σ ⋖ π ↔ σ ≤ π ∧ rank π = rank σ + 1 := by
  rw [covBy_iff_card_parts_eq]
  refine and_congr_right fun hle ↦ ?_
  have hσ := rank_add_card_parts σ; have hπ := rank_add_card_parts π
  have _hmono : #π.1.parts ≤ #σ.1.parts := Finpartition.card_mono hle; omega
end RankAndCovering
end PaperLib.NoncrossingPartition

/-! ### Absolute reflection order on finite symmetric groups -/

namespace PaperLib.Equiv.Perm

section ReflectionLE
variable {α : Type*}
/-- **Absolute reflection order on `Equiv.Perm α`.** For permutations `σ, τ` of a finite type `α`,
`ReflectionLE σ τ` (`σ ≤_T τ`) means that `σ` lies on a minimal transposition geodesic from `1` to
`τ`, expressed without subtraction as
`TauCeti.orbitCount σ + TauCeti.orbitCount (σ⁻¹ * τ) = TauCeti.orbitCount τ + Fintype.card α`. -/
def ReflectionLE [Fintype α] (σ τ : Perm α) : Prop :=
  orbitCount σ + orbitCount (σ⁻¹ * τ) = orbitCount τ + Fintype.card α

/-- Definitional equation for `PaperLib.Equiv.Perm.ReflectionLE`. -/
theorem reflectionLE_def [Fintype α] (σ τ : Perm α) :
    ReflectionLE σ τ = (orbitCount σ + orbitCount (σ⁻¹ * τ) = orbitCount τ + Fintype.card α) :=
  (rfl)

/-- Orbit-count characterization of `PaperLib.Equiv.Perm.ReflectionLE`. -/
@[simp, grind =] theorem reflectionLE_iff [Fintype α] {σ τ : Perm α} :
    ReflectionLE σ τ ↔ orbitCount σ + orbitCount (σ⁻¹ * τ) = orbitCount τ + Fintype.card α :=
  Iff.rfl

/-- Decidability of `PaperLib.Equiv.Perm.ReflectionLE` on finite types with decidable equality. -/
instance instDecidableReflectionLE [Fintype α] [DecidableEq α] (σ τ : Perm α) :
    Decidable (ReflectionLE σ τ) :=
  decidable_of_iff
    (σ.partition.parts.card + (σ⁻¹ * τ).partition.parts.card =
      τ.partition.parts.card + Fintype.card α)
    (by
      rw [reflectionLE_iff, orbitCount_eq_card_parts_partition,
        orbitCount_eq_card_parts_partition, orbitCount_eq_card_parts_partition])

/-- Reflexivity of the absolute reflection order on `Perm α`. -/
theorem reflectionLE_refl [Fintype α] (σ : Perm α) : ReflectionLE σ σ := by
  simp [Nat.card_eq_fintype_card]

/-- The identity permutation `1` precedes every permutation in the absolute reflection order. -/
theorem one_reflectionLE [Fintype α] (τ : Perm α) : ReflectionLE (1 : Perm α) τ := by
  simp [Nat.card_eq_fintype_card, add_comm]

/-- Antisymmetry of the absolute reflection order on `Perm α`. -/
theorem reflectionLE_antisymm [Fintype α] {σ τ : Perm α}
    (h₁ : ReflectionLE σ τ) (h₂ : ReflectionLE τ σ) : σ = τ := by
  have hinv : orbitCount (τ⁻¹ * σ) = orbitCount (σ⁻¹ * τ) := by
    rw [← orbitCount_inv (τ⁻¹ * σ), mul_inv_rev, inv_inv]
  have hle : orbitCount (σ⁻¹ * τ) ≤ Fintype.card α := by
    simpa [Nat.card_eq_fintype_card] using (σ⁻¹ * τ).orbitCount_le_card
  have heq : orbitCount (σ⁻¹ * τ) = Nat.card α := by
    rw [Nat.card_eq_fintype_card]; rw [reflectionLE_iff] at h₁ h₂; omega
  have h1 : σ⁻¹ * τ = 1 := by
    by_contra hne; exact (orbitCount_lt_card_of_ne_one hne).ne heq
  exact inv_mul_eq_one.1 h1

private theorem orbitCount_add_orbitCount_le_orbitCount_mul_add_card [Fintype α] (π ρ : Perm α) :
    orbitCount π + orbitCount ρ ≤ orbitCount (π * ρ) + Fintype.card α := by
  have h := orbitCount_mul_add_orbitCount_le_orbitCount_add_card (π * ρ) ρ⁻¹
  rwa [mul_inv_cancel_right, orbitCount_inv, Nat.card_eq_fintype_card] at h

/-- Transitivity of the absolute reflection order on `Perm α`. -/
theorem ReflectionLE.trans [Fintype α] {ρ σ τ : Perm α}
    (h₁ : ReflectionLE ρ σ) (h₂ : ReflectionLE σ τ) : ReflectionLE ρ τ := by
  have htri₁ : orbitCount (ρ⁻¹ * σ) + orbitCount (σ⁻¹ * τ) ≤
      orbitCount (ρ⁻¹ * τ) + Fintype.card α := by
    simpa [mul_assoc] using
      orbitCount_add_orbitCount_le_orbitCount_mul_add_card (ρ⁻¹ * σ) (σ⁻¹ * τ)
  have htri₂ : orbitCount ρ + orbitCount (ρ⁻¹ * τ) ≤ orbitCount τ + Fintype.card α := by
    simpa [mul_inv_cancel_left] using
      orbitCount_add_orbitCount_le_orbitCount_mul_add_card ρ (ρ⁻¹ * τ)
  rw [reflectionLE_iff] at h₁ h₂ ⊢; omega

/-- If `σ` precedes `τ` in `ReflectionLE`, then `σ⁻¹ * τ` also precedes `τ`. -/
theorem ReflectionLE.inv_mul [Fintype α] {σ τ : Perm α} (h : ReflectionLE σ τ) :
    ReflectionLE (σ⁻¹ * τ) τ := by
  have hconj : (σ⁻¹ * τ)⁻¹ * τ = τ⁻¹ * σ * τ := by group
  have horb : orbitCount (τ⁻¹ * σ * τ) = orbitCount σ := by
    simpa [inv_inv] using orbitCount_conj τ⁻¹ σ
  rw [reflectionLE_iff] at h ⊢; rw [hconj, horb, add_comm]; exact h

/-- If `ρ` precedes `τ` in `ReflectionLE`, then `τ * ρ⁻¹` also precedes `τ`. -/
theorem ReflectionLE.mul_inv [Fintype α] {ρ τ : Perm α} (h : ReflectionLE ρ τ) :
    ReflectionLE (τ * ρ⁻¹) τ := by
  have h₁ : (τ * ρ⁻¹)⁻¹ * τ = ρ * τ⁻¹ * τ := by group
  rw [mul_assoc, inv_mul_cancel, mul_one] at h₁
  have h₂ : orbitCount (τ * ρ⁻¹) = orbitCount (ρ⁻¹ * τ) := orbitCount_mul_comm τ ρ⁻¹
  rw [reflectionLE_iff] at h ⊢; rw [h₁, h₂, add_comm]; exact h

/-- On the lower reflection interval below `τ`, `σ ↦ σ⁻¹ * τ` reverses `ReflectionLE`. -/
theorem inv_mul_reflectionLE_inv_mul_iff [Fintype α] {ρ σ τ : Perm α}
    (hρ : ReflectionLE ρ τ) (hσ : ReflectionLE σ τ) :
    ReflectionLE (σ⁻¹ * τ) (ρ⁻¹ * τ) ↔ ReflectionLE ρ σ := by
  have hprod : (σ⁻¹ * τ)⁻¹ * (ρ⁻¹ * τ) = τ⁻¹ * (σ * ρ⁻¹) * τ := by group
  have horb : orbitCount ((σ⁻¹ * τ)⁻¹ * (ρ⁻¹ * τ)) = orbitCount (ρ⁻¹ * σ) := by
    rw [hprod]; have hc := orbitCount_conj τ⁻¹ (σ * ρ⁻¹)
    rw [inv_inv] at hc; rw [hc, orbitCount_mul_comm]
  rw [reflectionLE_iff] at hρ hσ ⊢; rw [horb, reflectionLE_iff]; omega
end ReflectionLE

/-! ### Type synonym `ReflectionOrder` and geodesic interval anti-automorphism -/

section ReflectionOrder
/-- Type synonym for `Equiv.Perm α` equipped with `PaperLib.Equiv.Perm.ReflectionLE`. -/
@[expose] def ReflectionOrder (α : Type*) : Type _ := Perm α

/-- Canonical equivalence from `Equiv.Perm α` to `PaperLib.Equiv.Perm.ReflectionOrder α`. -/
@[expose] def toReflectionOrder {α : Type*} : Perm α ≃ ReflectionOrder α := _root_.Equiv.refl _

/-- Canonical inverse equivalence from `PaperLib.Equiv.Perm.ReflectionOrder α` to `Equiv.Perm α`. -/
@[expose] def ofReflectionOrder {α : Type*} : ReflectionOrder α ≃ Perm α := toReflectionOrder.symm

section SynonymAPI
variable {α : Type*}
/-- The inverse of `toReflectionOrder` is `ofReflectionOrder`. -/
@[simp] theorem toReflectionOrder_symm : (toReflectionOrder (α := α)).symm = ofReflectionOrder :=
  (rfl)

/-- The inverse of `ofReflectionOrder` is `toReflectionOrder`. -/
@[simp] theorem ofReflectionOrder_symm : (ofReflectionOrder (α := α)).symm = toReflectionOrder :=
  (rfl)

/-- Applying `toReflectionOrder` after `ofReflectionOrder` is the identity. -/
@[simp, grind =] theorem toReflectionOrder_ofReflectionOrder (σ : ReflectionOrder α) :
    toReflectionOrder (ofReflectionOrder σ) = σ := (rfl)

/-- Applying `ofReflectionOrder` after `toReflectionOrder` is the identity. -/
@[simp, grind =] theorem ofReflectionOrder_toReflectionOrder (σ : Perm α) :
    ofReflectionOrder (toReflectionOrder σ) = σ := (rfl)

/-- `ReflectionOrder α` is inhabited by `toReflectionOrder 1`. -/
instance instInhabitedReflectionOrder : Inhabited (ReflectionOrder α) := ⟨toReflectionOrder 1⟩

/-- `ReflectionOrder α` inherits finiteness from `α`. -/
instance instFiniteReflectionOrder [Finite α] : Finite (ReflectionOrder α) :=
  inferInstanceAs (Finite (Perm α))

/-- `ReflectionOrder α` inherits `Fintype` from `Perm α`. -/
instance instFintypeReflectionOrder [Fintype α] [DecidableEq α] : Fintype (ReflectionOrder α) :=
  inferInstanceAs (Fintype (Perm α))

/-- `ReflectionOrder α` inherits decidable equality from `Perm α`. -/
instance instDecidableEqReflectionOrder [Fintype α] [DecidableEq α] :
    DecidableEq (ReflectionOrder α) := inferInstanceAs (DecidableEq (Perm α))

/-- `ReflectionOrder α` inherits nontriviality from `Perm α`. -/
instance instNontrivialReflectionOrder [Nontrivial (Perm α)] : Nontrivial (ReflectionOrder α) :=
  inferInstanceAs (Nontrivial (Perm α))

/-- Partial order on `PaperLib.Equiv.Perm.ReflectionOrder α` given by
`PaperLib.Equiv.Perm.ReflectionLE`. -/
instance instPartialOrderReflectionOrder [Fintype α] : PartialOrder (ReflectionOrder α) where
  le σ τ := ReflectionLE (ofReflectionOrder σ) (ofReflectionOrder τ)
  le_refl σ := reflectionLE_refl (ofReflectionOrder σ)
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := ofReflectionOrder.injective (reflectionLE_antisymm h₁ h₂)

/-- Least element `⊥ = toReflectionOrder 1` of `PaperLib.Equiv.Perm.ReflectionOrder α`. -/
instance instOrderBotReflectionOrder [Fintype α] : OrderBot (ReflectionOrder α) where
  bot := toReflectionOrder 1
  bot_le σ := one_reflectionLE (ofReflectionOrder σ)

/-- Decidable order relation on `PaperLib.Equiv.Perm.ReflectionOrder α` for finite `α` with
decidable equality. -/
instance instDecidableLEReflectionOrder [Fintype α] [DecidableEq α] :
    DecidableLE (ReflectionOrder α) :=
  fun σ τ ↦ instDecidableReflectionLE (ofReflectionOrder σ) (ofReflectionOrder τ)

/-- Order comparison in `ReflectionOrder α` agrees with `PaperLib.Equiv.Perm.ReflectionLE`. -/
@[simp, grind =] theorem toReflectionOrder_le_toReflectionOrder [Fintype α] {σ τ : Perm α} :
    toReflectionOrder σ ≤ toReflectionOrder τ ↔ ReflectionLE σ τ := Iff.rfl

/-- `ReflectionLE` on `ofReflectionOrder` images agrees with `≤` in `ReflectionOrder α`. -/
theorem ofReflectionOrder_le_ofReflectionOrder [Fintype α] {σ τ : ReflectionOrder α} :
    ReflectionLE (ofReflectionOrder σ) (ofReflectionOrder τ) ↔ σ ≤ τ := Iff.rfl

/-- The underlying permutation of `⊥ : ReflectionOrder α` is `1`. -/
@[simp]
theorem ofReflectionOrder_bot [Fintype α] : ofReflectionOrder (⊥ : ReflectionOrder α) = 1 := (rfl)

/-- **Self-duality of lower reflection intervals.** For every `τ : ReflectionOrder α`, the right
geodesic complement `σ ↦ σ⁻¹ * τ` (with inverse `ρ ↦ τ * ρ⁻¹`) restricts to an order isomorphism
`Set.Iic τ ≃o (Set.Iic τ)ᵒᵈ`. -/
def reflectionIntervalDualIso [Fintype α] (τ : ReflectionOrder α) : Set.Iic τ ≃o (Set.Iic τ)ᵒᵈ where
  toFun σ := OrderDual.toDual
    ⟨toReflectionOrder ((ofReflectionOrder σ.1)⁻¹ * ofReflectionOrder τ), σ.2.inv_mul⟩
  invFun ρ :=
    ⟨toReflectionOrder (ofReflectionOrder τ * (ofReflectionOrder (OrderDual.ofDual ρ).1)⁻¹),
      (OrderDual.ofDual ρ).2.mul_inv⟩
  left_inv σ := Subtype.ext <| ofReflectionOrder.injective <| by
    simp only [OrderDual.ofDual_toDual, ofReflectionOrder_toReflectionOrder, mul_inv_rev, inv_inv]
    group
  right_inv ρ := OrderDual.ofDual.injective <| Subtype.ext <| ofReflectionOrder.injective <| by
    simp only [OrderDual.ofDual_toDual, ofReflectionOrder_toReflectionOrder, mul_inv_rev, inv_inv]
    group
  map_rel_iff' {ρ σ} := inv_mul_reflectionLE_inv_mul_iff ρ.2 σ.2

/-- Definitional formula for `reflectionIntervalDualIso τ`. -/
theorem reflectionIntervalDualIso_def [Fintype α] (τ : ReflectionOrder α) (σ : Set.Iic τ) :
    reflectionIntervalDualIso τ σ = OrderDual.toDual
      ⟨toReflectionOrder ((ofReflectionOrder σ.1)⁻¹ * ofReflectionOrder τ), σ.2.inv_mul⟩ := (rfl)

/-- Underlying permutation of `reflectionIntervalDualIso τ σ` is `σ⁻¹ * τ`. -/
@[simp, grind =] theorem ofReflectionOrder_ofDual_reflectionIntervalDualIso_apply [Fintype α]
    (τ : ReflectionOrder α) (σ : Set.Iic τ) :
    ofReflectionOrder (OrderDual.ofDual (reflectionIntervalDualIso τ σ)).1 =
      (ofReflectionOrder σ.1)⁻¹ * ofReflectionOrder τ := (rfl)

/-- Underlying permutation of `(reflectionIntervalDualIso τ).symm ρ` is `τ * ρ⁻¹`. -/
@[simp, grind =] theorem ofReflectionOrder_reflectionIntervalDualIso_symm_apply [Fintype α]
    (τ : ReflectionOrder α) (ρ : (Set.Iic τ)ᵒᵈ) :
    ofReflectionOrder ((reflectionIntervalDualIso τ).symm ρ).1 =
      ofReflectionOrder τ * (ofReflectionOrder (OrderDual.ofDual ρ).1)⁻¹ := (rfl)
end SynonymAPI
end ReflectionOrder

/-! ### Cycle monotonicity, fixed-point preservation, and `Perm (Fin 3)` witnesses -/

section CycleMonotonicity
variable {α : Type*}
private theorem orbitCount_le_orbitCount_mul_prod_add_length [DecidableEq α] [Finite α]
    (π : Perm α) {L : List (Perm α)} (hL : ∀ g ∈ L, g.IsSwap) :
    orbitCount π ≤ orbitCount (π * L.prod) + L.length := by
  induction L generalizing π with
  | nil => simp
  | cons t M ih =>
    obtain ⟨u, v, -, rfl⟩ := hL t List.mem_cons_self
    have hstep := π.orbitCount_le_orbitCount_mul_swap_add_one u v
    have hih := ih (π * swap u v) fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
    rw [List.prod_cons, ← mul_assoc, List.length_cons]; omega

private theorem sameCycle_mul_prod_of_orbitCount_add_length_eq [DecidableEq α] [Finite α]
    {L : List (Perm α)} (hL : ∀ g ∈ L, g.IsSwap) {σ : Perm α}
    (hc : orbitCount (σ * L.prod) + L.length = orbitCount σ)
    {x y : α} (hxy : σ.SameCycle x y) : (σ * L.prod).SameCycle x y := by
  induction L generalizing σ with
  | nil => simpa using hxy
  | cons t M ih =>
    obtain ⟨a, b, hab, rfl⟩ := hL t List.mem_cons_self
    have hM : ∀ g ∈ M, g.IsSwap := fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
    rw [List.prod_cons, ← mul_assoc] at hc ⊢; rw [List.length_cons] at hc
    have hstep₁ := σ.orbitCount_le_orbitCount_mul_swap_add_one a b
    have hstep₂ := orbitCount_le_orbitCount_mul_prod_add_length (σ * swap a b) hM
    have _hmerge : orbitCount (σ * swap a b) + 1 = orbitCount σ := by omega
    have hrem : orbitCount (σ * swap a b * M.prod) + M.length = orbitCount (σ * swap a b) := by
      omega
    have hnot : ¬ σ.SameCycle a b := fun hsc ↦ by
      have hsplit := orbitCount_mul_swap_of_sameCycle hab hsc; omega
    have hnot' : ¬ σ.SameCycle (σ a) (σ b) := by
      rwa [sameCycle_apply_left, sameCycle_apply_right]
    have hab_sc : (swap (σ a) (σ b) * σ).SameCycle (σ a) (σ b) :=
      sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle
        (σ.injective.mem_periodicPts (σ b)) hnot'
    have hxy' : (σ * swap a b).SameCycle x y := by
      rw [_root_.Equiv.mul_swap_eq_swap_mul]; exact hab_sc.swap_mul_of_sameCycle hxy
    exact ih hM hrem hxy'

/-- **Cycle monotonicity of `ReflectionLE`.** Whenever `ReflectionLE σ τ`, every orbit of `σ` is
contained in an orbit of `τ`: `σ.SameCycle x y → τ.SameCycle x y`. -/
theorem ReflectionLE.sameCycle [Fintype α] {σ τ : Perm α} (h : ReflectionLE σ τ)
    {x y : α} (hxy : σ.SameCycle x y) : τ.SameCycle x y := by
  classical
  obtain ⟨L, hL, hprod, hlen⟩ :=
    (σ⁻¹ * τ).exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card
  have hmul : σ * L.prod = τ := by rw [hprod, mul_inv_cancel_left]
  rw [← hmul]; refine sameCycle_mul_prod_of_orbitCount_add_length_eq hL ?_ hxy
  rw [hmul]; rw [Nat.card_eq_fintype_card] at hlen; rw [reflectionLE_iff] at h; omega

/-- **Fixed-point preservation under `ReflectionLE`.** Whenever `ReflectionLE σ τ`, every fixed
point of `τ` is also fixed by `σ`. -/
theorem ReflectionLE.apply_eq_self_of_apply_eq_self [Fintype α] {σ τ : Perm α}
    (h : ReflectionLE σ τ) {x : α} (hx : τ x = x) : σ x = x :=
  ((h.sameCycle (sameCycle_apply_right.2 (SameCycle.refl σ x))).eq_of_left hx).symm

/-- On `Perm (Fin 3)`, `swap 0 1` precedes `finRotate 3` in `ReflectionLE`. -/
theorem swap_zero_one_reflectionLE_finRotate_three :
    ReflectionLE (swap (0 : Fin 3) 1) (finRotate 3) := by
  rw [reflectionLE_iff]
  have hcomp : (swap (0 : Fin 3) 1)⁻¹ * finRotate 3 = swap (1 : Fin 3) 2 := by
    ext x; fin_cases x <;> decide
  have hc₁ : orbitCount (swap (0 : Fin 3) 1) + 1 = 3 := by
    simpa using orbitCount_swap_add_one (by decide : (0 : Fin 3) ≠ 1)
  have hc₂ : orbitCount (swap (1 : Fin 3) 2) + 1 = 3 := by
    simpa using orbitCount_swap_add_one (by decide : (1 : Fin 3) ≠ 2)
  have hc₃ : orbitCount (finRotate 3) = 1 := by simp
  rw [hcomp, hc₃, Fintype.card_fin]; omega

/-- On `Perm (Fin 3)`, `(finRotate 3)⁻¹` does not precede `finRotate 3` in `ReflectionLE`. -/
theorem not_finRotate_three_inv_reflectionLE_finRotate_three :
    ¬ ReflectionLE (finRotate 3)⁻¹ (finRotate 3) := by
  rw [reflectionLE_iff]
  have hsq : ((finRotate 3)⁻¹)⁻¹ * finRotate 3 = (finRotate 3)⁻¹ := by
    ext x; fin_cases x <;> decide
  have hc : orbitCount (finRotate 3) = 1 := by simp
  rw [hsq, orbitCount_inv, hc, Fintype.card_fin]; omega

/-- Nontriviality witness for `ReflectionLE` on `Perm (Fin 3)`: there exists a permutation strictly
between `1` and `finRotate 3` in the absolute reflection order. -/
theorem exists_ne_one_reflectionLE_finRotate_three :
    ∃ σ : Perm (Fin 3), σ ≠ 1 ∧ σ ≠ finRotate 3 ∧ ReflectionLE σ (finRotate 3) :=
  ⟨swap 0 1, by decide, by decide, swap_zero_one_reflectionLE_finRotate_three⟩

/-- Sharpness witness for `ReflectionLE.sameCycle` on `Perm (Fin 3)`: `(finRotate 3)⁻¹` has the
same cycles as `finRotate 3` yet fails `ReflectionLE`. -/
theorem exists_sameCycle_and_not_reflectionLE_finRotate_three : ∃ θ : Perm (Fin 3),
      (∀ x y : Fin 3, θ.SameCycle x y → (finRotate 3).SameCycle x y) ∧
        ¬ ReflectionLE θ (finRotate 3) :=
  ⟨(finRotate 3)⁻¹, fun _ _ h ↦ sameCycle_inv.1 h,
    not_finRotate_three_inv_reflectionLE_finRotate_three⟩
end CycleMonotonicity
end PaperLib.Equiv.Perm

/-! ### Biane's geodesic order isomorphism -/

namespace PaperLib.NoncrossingPartition
open PaperLib.Equiv.Perm

section BianeBind
variable {α : Type*} [LinearOrder α] {s : Finset α}
private theorem formPerm_inv_mul_formPerm_eq_bind {π ρ : NoncrossingPartition s} (h : π ≤ ρ) :
    π.1.formPerm⁻¹ * ρ.1.formPerm =
      (ρ.1.bind fun _B hB ↦ (π.1.restrict (ρ.1.le hB)).kreweras).formPerm := by
  let Q : ∀ B ∈ ρ.1.parts, Finpartition B := fun _B hB ↦ (π.1.restrict (ρ.1.le hB)).kreweras
  ext x; rw [Perm.mul_apply]
  by_cases hx : x ∈ s
  · set B := ρ.1.part x
    have hB : B ∈ ρ.1.parts := ρ.1.part_mem.2 hx; have hxB : x ∈ B := ρ.1.mem_part_self.2 hx
    have hρx : ρ.1.formPerm x = (⊤ : Finpartition B).formPerm x := by
      rw [Finpartition.formPerm_apply, Finpartition.formPerm_apply, Finpartition.part_top hxB]
    set y := (⊤ : Finpartition B).formPerm x
    have hyB : y ∈ B := by
      simpa [y, Finpartition.part_top hxB] using (⊤ : Finpartition B).formPerm_apply_mem_part hxB
    have hπy : π.1.formPerm⁻¹ y = (π.1.restrict (ρ.1.le hB)).formPerm⁻¹ y := by
      rw [Finpartition.formPerm_inv_apply, Finpartition.formPerm_inv_apply,
        Finpartition.part_restrict _ _ hyB, inter_eq_left.2]
      exact (Finpartition.part_mono h y).trans (ρ.1.part_eq_of_mem hB hyB).le
    have hK : (Q B hB).formPerm x = (π.1.restrict (ρ.1.le hB)).formPerm⁻¹ y := by
      dsimp only [Q]; rw [(π.2.restrict (ρ.1.le hB)).formPerm_kreweras, Perm.mul_apply]
    have hbind : (ρ.1.bind Q).formPerm x = (Q B hB).formPerm x := by
      rw [Finpartition.formPerm_apply, Finpartition.formPerm_apply, Finpartition.part_bind hB hxB]
    rw [hρx, hπy, ← hK, hbind]
  · rw [ρ.1.formPerm_apply_of_notMem hx, (ρ.1.bind Q).formPerm_apply_of_notMem hx,
      Perm.inv_eq_iff_eq, π.1.formPerm_apply_of_notMem hx]
end BianeBind

section BianeGeneral
variable {α : Type*} [Fintype α] [LinearOrder α] {s : Finset α}
private theorem orbitCount_formPerm_eq_card_parts_add (P : Finpartition s) :
    orbitCount P.formPerm = #P.parts + (Fintype.card α - #s) := by
  classical
  let Q : Finpartition (univ : Finset α) := Finpartition.ofSetoid (SameCycle.setoid P.formPerm)
  have hQpart_mem {x : α} (hx : x ∈ s) : Q.part x = P.part x := by
    ext y; rw [Finpartition.mem_part_ofSetoid_iff_rel]; exact P.sameCycle_formPerm_iff hx
  have hQpart_notMem {x : α} (hx : x ∉ s) : Q.part x = {x} := by
    ext y; rw [Finpartition.mem_part_ofSetoid_iff_rel, mem_singleton]
    refine ⟨fun h ↦ (h.eq_of_left (P.formPerm_apply_of_notMem hx)).symm, ?_⟩
    rintro rfl; exact SameCycle.refl _ _
  have hQform : Q.formPerm = P.formPerm := by
    ext x; by_cases hx : x ∈ s
    · rw [Finpartition.formPerm_apply, Finpartition.formPerm_apply, hQpart_mem hx]
    · rw [P.formPerm_apply_of_notMem hx, Finpartition.formPerm_apply, hQpart_notMem hx]; simp
  have hQparts : Q.parts = P.parts ∪ (univ \ s).image singleton := by
    ext C; simp only [mem_union, mem_image, mem_sdiff, mem_univ, true_and]
    refine ⟨fun hC ↦ ?_, ?_⟩
    · obtain ⟨x, hxC⟩ := Q.nonempty_of_mem_parts hC
      rw [← Q.part_eq_of_mem hC hxC]
      by_cases hx : x ∈ s
      · rw [hQpart_mem hx]; exact Or.inl (P.part_mem.2 hx)
      · rw [hQpart_notMem hx]; exact Or.inr ⟨x, hx, rfl⟩
    · rintro (hC | ⟨x, hx, rfl⟩)
      · obtain ⟨x, hxC⟩ := P.nonempty_of_mem_parts hC
        have hx : x ∈ s := P.le hC hxC
        rw [← P.part_eq_of_mem hC hxC, ← hQpart_mem hx]; exact Q.part_mem.2 (mem_univ x)
      · rw [← hQpart_notMem hx]; exact Q.part_mem.2 (mem_univ x)
  have hdisj : Disjoint P.parts ((univ \ s).image singleton) := by
    rw [disjoint_right]; intro C hC hCP
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    exact (mem_sdiff.1 hx).2 (P.le hCP (mem_singleton_self x))
  rw [← hQform, Finpartition.orbitCount_formPerm, hQparts, card_union_of_disjoint hdisj,
    card_image_of_injective _ singleton_injective, card_sdiff_of_subset (subset_univ s), card_univ]

/-- **Blockwise geodesic identity on `NC(s)`.** Whenever `π ≤ ρ` in `NC(s)`, the block count of `π`
plus the total orbit count of `π.1.formPerm⁻¹ * ρ.1.formPerm` on `α` equals the block count of `ρ`
plus `Fintype.card α`. -/
theorem card_parts_add_orbitCount_inv_mul_formPerm {π ρ : NoncrossingPartition s} (h : π ≤ ρ) :
    #π.1.parts + orbitCount (π.1.formPerm⁻¹ * ρ.1.formPerm) = #ρ.1.parts + Fintype.card α := by
  let Q : ∀ B ∈ ρ.1.parts, Finpartition B := fun _B hB ↦ (π.1.restrict (ρ.1.le hB)).kreweras
  rw [formPerm_inv_mul_formPerm_eq_bind h, orbitCount_formPerm_eq_card_parts_add]
  have hQcard : #(ρ.1.bind Q).parts = ∑ B ∈ ρ.1.parts.attach, #(Q B.1 B.2).parts := by
    simpa using Finpartition.sum_parts_bind ρ.1 Q fun _ ↦ (1 : ℕ)
  have hπcard : #π.1.parts = ∑ B ∈ ρ.1.parts.attach, #(π.1.restrict (ρ.1.le B.2)).parts := by
    conv_lhs => rw [← Finpartition.bind_restrict h]
    have hs :=
      Finpartition.sum_parts_bind ρ.1 (fun _B hB ↦ π.1.restrict (ρ.1.le hB)) fun _ ↦ (1 : ℕ)
    simpa using hs
  have hsumK : ∑ B ∈ ρ.1.parts.attach,
      (#(π.1.restrict (ρ.1.le B.2)).parts + #(Q B.1 B.2).parts) = #s + #ρ.1.parts := by
    have hstep : ∀ B ∈ ρ.1.parts.attach,
        #(π.1.restrict (ρ.1.le B.2)).parts + #(Q B.1 B.2).parts = #B.1 + 1 := fun B _ ↦
      (π.2.restrict (ρ.1.le B.2)).card_parts_add_card_parts_kreweras
        (ρ.1.nonempty_of_mem_parts B.2)
    rw [sum_congr rfl hstep, sum_add_distrib, sum_const, card_attach, smul_eq_mul, mul_one,
      sum_attach _ (fun B ↦ #B), ρ.1.sum_card_parts]
  rw [sum_add_distrib, ← hπcard, ← hQcard] at hsumK
  change #π.1.parts + (#(ρ.1.bind Q).parts + (Fintype.card α - #s)) = #ρ.1.parts + Fintype.card α
  have hs_le : #s ≤ Fintype.card α := s.card_le_univ; omega

/-- **Refinement in `NC(s)` matches the absolute reflection order.** For `π, ρ` in `NC(s)`, `π ≤ ρ`
holds in `NC(s)` if and only if `ReflectionLE π.1.formPerm ρ.1.formPerm` holds in `Perm α`. -/
theorem le_iff_reflectionLE_formPerm {π ρ : NoncrossingPartition s} :
    π ≤ ρ ↔ ReflectionLE π.1.formPerm ρ.1.formPerm := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [reflectionLE_iff, orbitCount_formPerm_eq_card_parts_add,
      orbitCount_formPerm_eq_card_parts_add]
    have hgeod := card_parts_add_orbitCount_inv_mul_formPerm h
    have _hs_le : #s ≤ Fintype.card α := s.card_le_univ; omega
  · refine Subtype.coe_le_coe.1 (Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ ?_)
    have hxs : x ∈ s := π.1.part_nonempty.1 ⟨y, hy⟩
    exact (ρ.1.sameCycle_formPerm_iff hxs).1 (h.sameCycle ((π.1.sameCycle_formPerm_iff hxs).2 hy))

/-- The cyclic block permutation of every `π ∈ NC(s)` precedes `(⊤ : Finpartition s).formPerm` in
the absolute reflection order. -/
theorem formPerm_reflectionLE_top (π : NoncrossingPartition s) :
    ReflectionLE π.1.formPerm (⊤ : Finpartition s).formPerm :=
  le_iff_reflectionLE_formPerm.1 (le_top : π ≤ ⊤)

private theorem exists_isNoncrossing_of_reflectionLE_top (s : Finset α) {σ : Perm α}
    (h : ReflectionLE σ (⊤ : Finpartition s).formPerm) :
    ∃ P : Finpartition s, P.IsNoncrossing ∧ P.formPerm = σ :=
  Finpartition.exists_isNoncrossing_formPerm_eq
    (fun _ hx ↦ h.apply_eq_self_of_apply_eq_self ((⊤ : Finpartition s).formPerm_apply_of_notMem hx))
    (by simpa [reflectionLE_iff, Nat.card_eq_fintype_card] using h)

variable (s) in
/-- **Biane's geodesic order isomorphism on `s`.** Sending each noncrossing partition `π ∈ NC(s)` to
its cyclic block permutation `π.1.formPerm` defines an order isomorphism from `NC(s)` onto the lower
reflection interval `Set.Iic (toReflectionOrder (⊤ : Finpartition s).formPerm)` in `Perm α`. -/
noncomputable def bianeOrderIso :
    NoncrossingPartition s ≃o Set.Iic (toReflectionOrder (⊤ : Finpartition s).formPerm) where
  toFun π := ⟨toReflectionOrder π.1.formPerm,
    toReflectionOrder_le_toReflectionOrder.2 (formPerm_reflectionLE_top π)⟩
  invFun σ :=
    let hex := exists_isNoncrossing_of_reflectionLE_top s
      (ofReflectionOrder_le_ofReflectionOrder.2 σ.2)
    ⟨hex.choose, hex.choose_spec.1⟩
  left_inv π := Subtype.ext <| Finpartition.formPerm_injective <|
    (exists_isNoncrossing_of_reflectionLE_top s (formPerm_reflectionLE_top π)).choose_spec.2
  right_inv σ := Subtype.ext <| ofReflectionOrder.injective <|
    (exists_isNoncrossing_of_reflectionLE_top s
      (ofReflectionOrder_le_ofReflectionOrder.2 σ.2)).choose_spec.2
  map_rel_iff' := toReflectionOrder_le_toReflectionOrder.trans le_iff_reflectionLE_formPerm.symm

/-- Underlying `ReflectionOrder α` value of `bianeOrderIso s π`. -/
@[simp, grind =] theorem coe_bianeOrderIso_apply (s : Finset α) (π : NoncrossingPartition s) :
    ((bianeOrderIso s π).1 : ReflectionOrder α) = toReflectionOrder π.1.formPerm := (rfl)

/-- Underlying permutation of `bianeOrderIso s π` is `π.1.formPerm`. -/
@[grind =]
theorem ofReflectionOrder_bianeOrderIso_apply (s : Finset α) (π : NoncrossingPartition s) :
    ofReflectionOrder (bianeOrderIso s π).1 = π.1.formPerm := (rfl)

/-- The cyclic block permutation of `(bianeOrderIso s).symm σ` is `ofReflectionOrder σ.1`. -/
@[simp, grind =] theorem formPerm_bianeOrderIso_symm_apply (s : Finset α)
    (σ : Set.Iic (toReflectionOrder (⊤ : Finpartition s).formPerm)) :
    ((bianeOrderIso s).symm σ).1.formPerm = ofReflectionOrder σ.1 :=
  (exists_isNoncrossing_of_reflectionLE_top s
    (ofReflectionOrder_le_ofReflectionOrder.2 σ.2)).choose_spec.2

/-- Under `bianeOrderIso s`, the Kreweras complement `kreweras π` maps to the right geodesic
complement `π.1.formPerm⁻¹ * (⊤ : Finpartition s).formPerm`. -/
theorem ofReflectionOrder_bianeOrderIso_kreweras (s : Finset α) (π : NoncrossingPartition s) :
    ofReflectionOrder (bianeOrderIso s (kreweras π)).1 =
      π.1.formPerm⁻¹ * (⊤ : Finpartition s).formPerm := by
  rw [ofReflectionOrder_bianeOrderIso_apply, coe_kreweras, π.2.formPerm_kreweras]

/-- Bundled commutation of `bianeOrderIso s` with `kreweras` and `reflectionIntervalDualIso`. -/
theorem bianeOrderIso_kreweras (s : Finset α) (π : NoncrossingPartition s) :
    bianeOrderIso s (kreweras π) = OrderDual.ofDual
      (reflectionIntervalDualIso (toReflectionOrder (⊤ : Finpartition s).formPerm)
        (bianeOrderIso s π)) :=
  Subtype.ext <| ofReflectionOrder.injective <| by
    rw [ofReflectionOrder_bianeOrderIso_kreweras,
      ofReflectionOrder_ofDual_reflectionIntervalDualIso_apply,
      ofReflectionOrder_bianeOrderIso_apply, ofReflectionOrder_toReflectionOrder]
end BianeGeneral

section BianeFin
private theorem formPerm_reflectionLE_finRotate (n : ℕ)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ReflectionLE π.1.formPerm (finRotate n) := by
  rw [← Finpartition.formPerm_top_eq_finRotate]; exact formPerm_reflectionLE_top π

private theorem exists_isNoncrossing_of_reflectionLE_finRotate (n : ℕ) {σ : Perm (Fin n)}
    (h : ReflectionLE σ (finRotate n)) :
    ∃ P : Finpartition (univ : Finset (Fin n)), P.IsNoncrossing ∧ P.formPerm = σ := by
  rw [← Finpartition.formPerm_top_eq_finRotate] at h
  exact exists_isNoncrossing_of_reflectionLE_top univ h

/-- **Biane's geodesic order isomorphism on `Fin n`.** For every `n : ℕ` (including `n = 0`),
sending `π ∈ NC(Fin n)` to `π.1.formPerm` defines an order isomorphism onto the lower reflection
interval `Set.Iic (toReflectionOrder (finRotate n))` below the cyclic shift `finRotate n`. -/
noncomputable def bianeFinOrderIso (n : ℕ) :
    NoncrossingPartition (univ : Finset (Fin n)) ≃o Set.Iic (toReflectionOrder (finRotate n)) where
  toFun π := ⟨toReflectionOrder π.1.formPerm,
    toReflectionOrder_le_toReflectionOrder.2 (formPerm_reflectionLE_finRotate n π)⟩
  invFun σ :=
    let hex := exists_isNoncrossing_of_reflectionLE_finRotate n
      (ofReflectionOrder_le_ofReflectionOrder.2 σ.2)
    ⟨hex.choose, hex.choose_spec.1⟩
  left_inv π := Subtype.ext <| Finpartition.formPerm_injective <|
    (exists_isNoncrossing_of_reflectionLE_finRotate n
      (formPerm_reflectionLE_finRotate n π)).choose_spec.2
  right_inv σ := Subtype.ext <| ofReflectionOrder.injective <|
    (exists_isNoncrossing_of_reflectionLE_finRotate n
      (ofReflectionOrder_le_ofReflectionOrder.2 σ.2)).choose_spec.2
  map_rel_iff' := toReflectionOrder_le_toReflectionOrder.trans le_iff_reflectionLE_formPerm.symm

/-- Underlying `ReflectionOrder (Fin n)` value of `bianeFinOrderIso n π`. -/
theorem coe_bianeFinOrderIso_apply (n : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ((bianeFinOrderIso n π).1 : ReflectionOrder (Fin n)) = toReflectionOrder π.1.formPerm := (rfl)

/-- Underlying permutation of `bianeFinOrderIso n π` is `π.1.formPerm`. -/
@[grind =] theorem ofReflectionOrder_bianeFinOrderIso_apply (n : ℕ)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ofReflectionOrder (bianeFinOrderIso n π).1 = π.1.formPerm := (rfl)

/-- The cyclic block permutation of `(bianeFinOrderIso n).symm σ` is `ofReflectionOrder σ.1`. -/
@[simp, grind =] theorem formPerm_bianeFinOrderIso_symm_apply (n : ℕ)
    (σ : Set.Iic (toReflectionOrder (finRotate n))) :
    ((bianeFinOrderIso n).symm σ).1.formPerm = ofReflectionOrder σ.1 :=
  (exists_isNoncrossing_of_reflectionLE_finRotate n
    (ofReflectionOrder_le_ofReflectionOrder.2 σ.2)).choose_spec.2

/-- **Kreweras intertwining of `bianeFinOrderIso`.** For every `n : ℕ` and `π ∈ NC(Fin n)`,
`bianeFinOrderIso n` maps `kreweras π` to the geodesic complement `π.1.formPerm⁻¹ * finRotate n`. -/
@[simp, grind =] theorem ofReflectionOrder_bianeFinOrderIso_kreweras (n : ℕ)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    ofReflectionOrder (bianeFinOrderIso n (kreweras π)).1 = π.1.formPerm⁻¹ * finRotate n :=
  formPerm_kreweras π

/-- Bundled commutation of `bianeFinOrderIso n` with `krewerasOrderIso n` and
`reflectionIntervalDualIso`. -/
theorem bianeFinOrderIso_kreweras (n : ℕ) (π : NoncrossingPartition (univ : Finset (Fin n))) :
    bianeFinOrderIso n (kreweras π) = OrderDual.ofDual
      (reflectionIntervalDualIso (toReflectionOrder (finRotate n)) (bianeFinOrderIso n π)) :=
  Subtype.ext <| ofReflectionOrder.injective <| by
    rw [ofReflectionOrder_bianeFinOrderIso_kreweras,
      ofReflectionOrder_ofDual_reflectionIntervalDualIso_apply,
      ofReflectionOrder_bianeFinOrderIso_apply, ofReflectionOrder_toReflectionOrder]
end BianeFin
end PaperLib.NoncrossingPartition
