module

public import PaperLib.Combinatorics.Grid.EmptyRectPair

import Mathlib.Tactic.Ring

/-!
# Fixed-Point-Free Involution on Non-Loop Empty Rectangle Pairs

This module constructs the canonical multiplicity-preserving decomposition involution
`Combinatorics.Grid.emptyPairInvolution` on composable two-step empty toroidal rectangle pairs and
proves endpoint preservation, square-multiplicity and marking-count invariance, dihedral
equivariance, involutivity, fixed-point-freeness when `p.dst ≠ p.src`, and cancellation of sums
over `Combinatorics.Grid.emptyRectPairsBetween x z` when `z ≠ x`.

## Main declarations
- `Combinatorics.Grid.emptyPairInvolution`, `Combinatorics.Grid.emptyPairInvolutionEquiv`:
  canonical decomposition involution on `EmptyRectPair n` and its self-inverse equivalence.
- `Combinatorics.Grid.emptyPairInvolution_src`, `Combinatorics.Grid.emptyPairInvolution_dst`,
  `Combinatorics.Grid.pairSquareMult_emptyPairInvolution`,
  `Combinatorics.Grid.pairMarkingCount_emptyPairInvolution`: endpoint and multiplicity invariance.
- `Combinatorics.Grid.emptyPairInvolution_rev`, `Combinatorics.Grid.emptyPairInvolution_transpose`,
  `Combinatorics.Grid.emptyPairInvolution_involutive`: dihedral equivariance and involutivity.
- `Combinatorics.Grid.emptyPairInvolution_ne_self`,
  `Combinatorics.Grid.sum_emptyRectPairsBetween_eq_zero_of_ne`: fixed-point-freeness away from loops
  and two-step sum cancellation over `AddCommMonoid`.
-/

@[expose] public section

section EmptyPairInvolution
namespace Combinatorics.Grid

private lemma snd_south_of_disjoint {n : ℕ} (p : EmptyRectPair n)
    (hw₁w₂ : p.fst.west ≠ p.snd.west) (he₁w₂ : p.fst.east ≠ p.snd.west) :
    p.snd.south = p.src p.snd.west := by
  rw [ToroidalRect.south_eq, p.snd_src, p.fst.dst_apply_of_ne hw₁w₂.symm he₁w₂.symm, p.src_eq]

private lemma snd_north_of_disjoint {n : ℕ} (p : EmptyRectPair n)
    (hw₁e₂ : p.fst.west ≠ p.snd.east) (he₁e₂ : p.fst.east ≠ p.snd.east) :
    p.snd.north = p.src p.snd.east := by
  rw [ToroidalRect.north_eq, p.snd_src, p.fst.dst_apply_of_ne hw₁e₂.symm he₁e₂.symm, p.src_eq]

/-- First rectangle in the commutation swap of a disjoint-column empty rectangle pair `p`. -/
def disjointFst {n : ℕ} (p : EmptyRectPair n) : ToroidalRect n :=
  ToroidalRect.mkOfEndpoints p.src p.snd.west_ne_east

/-- Second rectangle in the commutation swap of a disjoint-column empty rectangle pair `p`. -/
def disjointSnd {n : ℕ} (p : EmptyRectPair n) : ToroidalRect n :=
  ToroidalRect.mkOfEndpoints (disjointFst p).dst p.fst.west_ne_east

/-- When the four vertical boundary columns of `p` are pairwise distinct, `disjointFst p` is
empty. -/
lemma isEmpty_disjointFst {n : ℕ} (p : EmptyRectPair n)
    (hw₁w₂ : p.fst.west ≠ p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (he₁w₂ : p.fst.east ≠ p.snd.west) (he₁e₂ : p.fst.east ≠ p.snd.east) :
    (disjointFst p).IsEmpty := by
  have hs₂ := snd_south_of_disjoint p hw₁w₂ he₁w₂; have hn₂ := snd_north_of_disjoint p hw₁e₂ he₁e₂
  rw [ToroidalRect.isEmpty_iff_forall]; intro c hc
  simp only [disjointFst, ToroidalRect.containsInterior_iff, ToroidalRect.mkOfEndpoints_west,
    ToroidalRect.mkOfEndpoints_east, ToroidalRect.south_eq, ToroidalRect.north_eq,
    ToroidalRect.mkOfEndpoints_src, ← hs₂, ← hn₂] at hc
  have h1 := ToroidalRect.isEmpty_iff_forall.mp p.fst_isEmpty
  have h2 := ToroidalRect.isEmpty_iff_forall.mp p.snd_isEmpty
  by_cases hcw₁ : c = p.fst.west
  · subst hcw₁
    by_cases he₁_in : p.fst.east ∈ cyclicIoo p.snd.west p.snd.east
    · have hval : p.snd.src p.fst.east = p.src p.fst.west := by
        rw [p.snd_src, p.fst.dst_east, ToroidalRect.south_eq, ← p.src_eq]
      exact h2 p.fst.east ⟨he₁_in, hval.symm ▸ hc.2⟩
    · have he₁_not : p.fst.east ∉ cyclicIco p.snd.west p.snd.east :=
        fun hmem ↦ he₁_in (mem_cyclicIoo.mpr ⟨hmem, he₁w₂⟩)
      have hn₁_not : p.fst.north ∉ cyclicIoo p.snd.south p.snd.north :=
        fun hn₁ ↦ h2 p.fst.west ⟨hc.1, by rwa [p.snd_src, p.fst.dst_west]⟩
      have hn₁_ne_s₂ : p.fst.north ≠ p.snd.south := by
        rw [ToroidalRect.north_eq, hs₂, p.src_eq]; exact p.src.injective.ne he₁w₂
      have hn₁_ne_n₂ : p.fst.north ≠ p.snd.north := by
        rw [ToroidalRect.north_eq, hn₂, p.src_eq]; exact p.src.injective.ne he₁e₂
      refine h1 p.snd.east ⟨mem_cyclicIoo_of_mem_of_notMem hc.1 he₁_not he₁e₂, ?_⟩
      rw [← p.src_eq, ← hn₂]; exact mem_cyclicIoo_of_mem_of_notMem hc.2
        (fun hmem ↦ hn₁_not (mem_cyclicIoo.mpr ⟨hmem, hn₁_ne_s₂⟩)) hn₁_ne_n₂
  · by_cases hce₁ : c = p.fst.east
    · subst hce₁
      by_cases hw₁_in : p.fst.west ∈ cyclicIoo p.snd.west p.snd.east
      · have hval : p.snd.src p.fst.west = p.src p.fst.east := by
          rw [p.snd_src, p.fst.dst_west, ToroidalRect.north_eq, ← p.src_eq]
        exact h2 p.fst.west ⟨hw₁_in, hval.symm ▸ hc.2⟩
      · have hw₁_not : p.fst.west ∉ cyclicIco p.snd.west p.snd.east :=
          fun hmem ↦ hw₁_in (mem_cyclicIoo.mpr ⟨hmem, hw₁w₂⟩)
        have hs₁_not : p.fst.south ∉ cyclicIoo p.snd.south p.snd.north :=
          fun hs₁ ↦ h2 p.fst.east ⟨hc.1, by rwa [p.snd_src, p.fst.dst_east]⟩
        have hs₁_ne_s₂ : p.fst.south ≠ p.snd.south := by
          rw [ToroidalRect.south_eq, hs₂, p.src_eq]; exact p.src.injective.ne hw₁w₂
        refine h1 p.snd.west ⟨mem_cyclicIoo_left_of_mem_of_notMem hc.1 hw₁_not hw₁w₂, ?_⟩
        rw [← p.src_eq, ← hs₂]; exact mem_cyclicIoo_left_of_mem_of_notMem hc.2
          (fun hmem ↦ hs₁_not (mem_cyclicIoo.mpr ⟨hmem, hs₁_ne_s₂⟩)) hs₁_ne_s₂
    · exact h2 c ⟨hc.1, by rw [p.snd_src, p.fst.dst_apply_of_ne hcw₁ hce₁, ← p.src_eq]; exact hc.2⟩

/-- When the four vertical boundary columns of `p` are pairwise distinct, `disjointSnd p` is
empty. -/
lemma isEmpty_disjointSnd {n : ℕ} (p : EmptyRectPair n)
    (hw₁w₂ : p.fst.west ≠ p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (he₁w₂ : p.fst.east ≠ p.snd.west) (he₁e₂ : p.fst.east ≠ p.snd.east) :
    (disjointSnd p).IsEmpty := by
  have hs₂ := snd_south_of_disjoint p hw₁w₂ he₁w₂; have hn₂ := snd_north_of_disjoint p hw₁e₂ he₁e₂
  have hs₁' : (disjointFst p).dst p.fst.west = p.fst.south := by
    rw [(disjointFst p).dst_apply_of_ne hw₁w₂ hw₁e₂]; rfl
  have hn₁' : (disjointFst p).dst p.fst.east = p.fst.north := by
    rw [(disjointFst p).dst_apply_of_ne he₁w₂ he₁e₂]; rfl
  rw [ToroidalRect.isEmpty_iff_forall]; intro c hc
  simp only [disjointSnd, ToroidalRect.containsInterior_iff, ToroidalRect.mkOfEndpoints_west,
    ToroidalRect.mkOfEndpoints_east, ToroidalRect.south_eq, ToroidalRect.north_eq,
    ToroidalRect.mkOfEndpoints_src, hs₁', hn₁'] at hc
  have h1 := ToroidalRect.isEmpty_iff_forall.mp p.fst_isEmpty
  have h2 := ToroidalRect.isEmpty_iff_forall.mp p.snd_isEmpty
  by_cases hcw₂ : c = p.snd.west
  · subst hcw₂
    have hw_dst : (disjointFst p).dst p.snd.west = p.snd.north := by
      rw [disjointFst, ToroidalRect.mkOfEndpoints_dst, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, hn₂]
    rw [hw_dst] at hc
    by_cases he₂_in : p.snd.east ∈ cyclicIoo p.fst.west p.fst.east
    · exact h1 p.snd.east ⟨he₂_in, by rw [← p.src_eq, ← hn₂]; exact hc.2⟩
    · have he₂_not : p.snd.east ∉ cyclicIco p.fst.west p.fst.east :=
        fun hmem ↦ he₂_in (mem_cyclicIoo.mpr ⟨hmem, hw₁e₂.symm⟩)
      have hs₂_not : p.snd.south ∉ cyclicIoo p.fst.south p.fst.north :=
        fun hs₂_in ↦ h1 p.snd.west ⟨hc.1, by rw [← p.src_eq, ← hs₂]; exact hs₂_in⟩
      have hs₂_ne_s₁ : p.snd.south ≠ p.fst.south := by
        rw [hs₂, ToroidalRect.south_eq, p.src_eq]; exact p.src.injective.ne hw₁w₂.symm
      exact h2 p.fst.east ⟨mem_cyclicIoo_of_mem_of_notMem hc.1 he₂_not he₁e₂.symm, by
        rw [p.snd_src, p.fst.dst_east]; exact mem_cyclicIoo_left_of_mem_of_notMem hc.2
          (fun hmem ↦ hs₂_not (mem_cyclicIoo.mpr ⟨hmem, hs₂_ne_s₁⟩)) hs₂_ne_s₁⟩
  · by_cases hce₂ : c = p.snd.east
    · subst hce₂
      have he_dst : (disjointFst p).dst p.snd.east = p.snd.south := by
        rw [disjointFst, ToroidalRect.mkOfEndpoints_dst, Equiv.Perm.mul_apply,
          Equiv.swap_apply_right, hs₂]
      rw [he_dst] at hc
      by_cases hw₂_in : p.snd.west ∈ cyclicIoo p.fst.west p.fst.east
      · exact h1 p.snd.west ⟨hw₂_in, by rw [← p.src_eq, ← hs₂]; exact hc.2⟩
      · have hw₂_not : p.snd.west ∉ cyclicIco p.fst.west p.fst.east :=
          fun hmem ↦ hw₂_in (mem_cyclicIoo.mpr ⟨hmem, hw₁w₂.symm⟩)
        have hn₂_not : p.snd.north ∉ cyclicIoo p.fst.south p.fst.north :=
          fun hn₂_in ↦ h1 p.snd.east ⟨hc.1, by rw [← p.src_eq, ← hn₂]; exact hn₂_in⟩
        have hn₂_ne_s₁ : p.snd.north ≠ p.fst.south := by
          rw [hn₂, ToroidalRect.south_eq, p.src_eq]; exact p.src.injective.ne hw₁e₂.symm
        have hn₂_ne_n₁ : p.snd.north ≠ p.fst.north := by
          rw [hn₂, ToroidalRect.north_eq, p.src_eq]; exact p.src.injective.ne he₁e₂.symm
        exact h2 p.fst.west ⟨mem_cyclicIoo_left_of_mem_of_notMem hc.1 hw₂_not hw₁w₂.symm, by
          rw [p.snd_src, p.fst.dst_west]; exact mem_cyclicIoo_of_mem_of_notMem hc.2
            (fun hmem ↦ hn₂_not (mem_cyclicIoo.mpr ⟨hmem, hn₂_ne_s₁⟩)) hn₂_ne_n₁⟩
    · exact h1 c ⟨hc.1, (disjointFst p).dst_apply_of_ne hcw₂ hce₂ ▸ hc.2⟩

/-- Commutation swap of a two-step empty pair `p` with four pairwise distinct vertical columns. -/
def swapDisjoint {n : ℕ} (p : EmptyRectPair n)
    (hw₁w₂ : p.fst.west ≠ p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (he₁w₂ : p.fst.east ≠ p.snd.west) (he₁e₂ : p.fst.east ≠ p.snd.east) : EmptyRectPair n :=
  ⟨disjointFst p, disjointSnd p, rfl, isEmpty_disjointFst p hw₁w₂ hw₁e₂ he₁w₂ he₁e₂,
    isEmpty_disjointSnd p hw₁w₂ hw₁e₂ he₁w₂ he₁e₂⟩

/-- The disjoint-column commutation swap `swapDisjoint` preserves the destination state `p.dst`. -/
lemma swapDisjoint_dst {n : ℕ} (p : EmptyRectPair n)
    (hw₁w₂ : p.fst.west ≠ p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (he₁w₂ : p.fst.east ≠ p.snd.west) (he₁e₂ : p.fst.east ≠ p.snd.east) :
    (swapDisjoint p hw₁w₂ hw₁e₂ he₁w₂ he₁e₂).dst = p.dst := by
  have hw₁e₁ := p.fst.west_ne_east; have hw₂e₂ := p.snd.west_ne_east
  rw [EmptyRectPair.dst_eq, p.dst_eq_mul_swap_mul_swap]
  simp only [swapDisjoint, disjointSnd, disjointFst, ToroidalRect.mkOfEndpoints_dst]
  refine Equiv.Perm.ext fun k ↦ congrArg p.src ?_
  simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all

/-- The disjoint-column commutation swap `swapDisjoint` preserves `pairSquareMult` at every cell.
-/
lemma pairSquareMult_swapDisjoint {n : ℕ} (p : EmptyRectPair n)
    (hw₁w₂ : p.fst.west ≠ p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (he₁w₂ : p.fst.east ≠ p.snd.west) (he₁e₂ : p.fst.east ≠ p.snd.east) (col row : Fin n) :
    (swapDisjoint p hw₁w₂ hw₁e₂ he₁w₂ he₁e₂).pairSquareMult col row = p.pairSquareMult col row := by
  have hs₂ := snd_south_of_disjoint p hw₁w₂ he₁w₂; have hn₂ := snd_north_of_disjoint p hw₁e₂ he₁e₂
  have h1 : (swapDisjoint p hw₁w₂ hw₁e₂ he₁w₂ he₁e₂).fst.ContainsSquare col row ↔
      p.snd.ContainsSquare col row := by
    simp only [ToroidalRect.containsSquare_iff, swapDisjoint, disjointFst,
      ToroidalRect.mkOfEndpoints_west, ToroidalRect.mkOfEndpoints_east,
      ToroidalRect.south_eq, ToroidalRect.north_eq, ToroidalRect.mkOfEndpoints_src]
    rw [← hs₂, ← hn₂, ToroidalRect.south_eq, ToroidalRect.north_eq]
  have h2 : (swapDisjoint p hw₁w₂ hw₁e₂ he₁w₂ he₁e₂).snd.ContainsSquare col row ↔
      p.fst.ContainsSquare col row := by
    simp only [ToroidalRect.containsSquare_iff, swapDisjoint, disjointSnd,
      ToroidalRect.mkOfEndpoints_west, ToroidalRect.mkOfEndpoints_east,
      ToroidalRect.south_eq, ToroidalRect.north_eq, ToroidalRect.mkOfEndpoints_src]
    rw [(disjointFst p).dst_apply_of_ne hw₁w₂ hw₁e₂, (disjointFst p).dst_apply_of_ne he₁w₂ he₁e₂]
    rfl
  rw [EmptyRectPair.pairSquareMult_eq_ite, EmptyRectPair.pairSquareMult_eq_ite,
    if_congr h1 rfl rfl, if_congr h2 rfl rfl, add_comm]

private lemma snd_south_of_east_eq_west {n : ℕ} (p : EmptyRectPair n)
    (he₁w₂ : p.fst.east = p.snd.west) : p.snd.south = p.src p.fst.west := by
  rw [ToroidalRect.south_eq, p.snd_src, ← he₁w₂, p.fst.dst_east, ToroidalRect.south_eq, p.src_eq]

private lemma snd_north_of_east_eq_west {n : ℕ} (p : EmptyRectPair n)
    (he₁w₂ : p.fst.east = p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east) :
    p.snd.north = p.src p.snd.east := by
  have hme₂ : p.fst.east ≠ p.snd.east := he₁w₂ ▸ p.snd.west_ne_east
  rw [ToroidalRect.north_eq, p.snd_src, p.fst.dst_apply_of_ne hw₁e₂.symm hme₂.symm, p.src_eq]

/-- When `p.fst.east = p.snd.west` and `p.fst.west ≠ p.snd.east`, the shared column `p.fst.east`
lies strictly inside the cyclic interval `cyclicIoo p.fst.west p.snd.east`. -/
lemma east_mem_cyclicIoo_of_east_eq_west {n : ℕ} (p : EmptyRectPair n)
    (he₁w₂ : p.fst.east = p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east) :
    p.fst.east ∈ cyclicIoo p.fst.west p.snd.east := by
  have hme₂ : p.fst.east ≠ p.snd.east := he₁w₂ ▸ p.snd.west_ne_east
  have hs₂ := snd_south_of_east_eq_west p he₁w₂; have hn₂ := snd_north_of_east_eq_west p he₁w₂ hw₁e₂
  by_contra hnot
  have he₂_in : p.snd.east ∈ cyclicIoo p.fst.west p.fst.east :=
    mem_cyclicIoo_right_of_notMem p.fst.west_ne_east hme₂ hw₁e₂ hnot
  have hw₁_in : p.fst.west ∈ cyclicIoo p.snd.west p.snd.east :=
    he₁w₂ ▸ mem_cyclicIoo_left_of_notMem p.fst.west_ne_east hme₂ hw₁e₂ hnot
  have hc_not : p.src p.snd.east ∉ cyclicIoo p.fst.south p.fst.north := fun hc_in ↦
    ToroidalRect.isEmpty_iff_forall.mp p.fst_isEmpty p.snd.east ⟨he₂_in, hc_in⟩
  have hb_in : p.fst.north ∈ cyclicIoo p.fst.south (p.src p.snd.east) :=
    mem_cyclicIoo_right_of_notMem (p.src.injective.ne hw₁e₂) (p.src.injective.ne hme₂.symm)
      p.fst.south_ne_north hc_not
  exact ToroidalRect.isEmpty_iff_forall.mp p.snd_isEmpty p.fst.west ⟨hw₁_in, by
    rw [p.snd_src, p.fst.dst_west, hs₂, hn₂]; rwa [ToroidalRect.south_eq, ← p.src_eq] at hb_in⟩

/-- First rectangle in the upper $L$-shape corner swap when `p.fst.east = p.snd.west`. -/
def eastEqWestFstA {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west) :
    ToroidalRect n := ToroidalRect.mkOfEndpoints p.src (he₁w₂ ▸ p.snd.west_ne_east)

/-- Second rectangle in the upper $L$-shape corner swap when `p.fst.east = p.snd.west`. -/
def eastEqWestSndA {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west)
    (hw₁e₂ : p.fst.west ≠ p.snd.east) : ToroidalRect n :=
  ToroidalRect.mkOfEndpoints (eastEqWestFstA p he₁w₂).dst hw₁e₂

/-- First rectangle in the lower $L$-shape corner swap when `p.fst.west ≠ p.snd.east`. -/
def eastEqWestFstB {n : ℕ} (p : EmptyRectPair n) (hw₁e₂ : p.fst.west ≠ p.snd.east) :
    ToroidalRect n := ToroidalRect.mkOfEndpoints p.src hw₁e₂

/-- Second rectangle in the lower $L$-shape corner swap when `p.fst.west ≠ p.snd.east`. -/
def eastEqWestSndB {n : ℕ} (p : EmptyRectPair n) (hw₁e₂ : p.fst.west ≠ p.snd.east) :
    ToroidalRect n := ToroidalRect.mkOfEndpoints (eastEqWestFstB p hw₁e₂).dst p.fst.west_ne_east

/-- Emptiness of the first rectangle `eastEqWestFstA` in the upper $L$-shape corner swap. -/
lemma isEmpty_eastEqWestFstA {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west)
    (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (hb : p.src p.fst.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.snd.east)) :
    (eastEqWestFstA p he₁w₂).IsEmpty := by
  have hm := east_mem_cyclicIoo_of_east_eq_west p he₁w₂ hw₁e₂
  have hs₂ := snd_south_of_east_eq_west p he₁w₂; have hn₂ := snd_north_of_east_eq_west p he₁w₂ hw₁e₂
  rw [ToroidalRect.isEmpty_iff_forall]; intro k hk
  simp only [eastEqWestFstA, ToroidalRect.containsInterior_iff, ToroidalRect.mkOfEndpoints_west,
    ToroidalRect.mkOfEndpoints_east, ToroidalRect.south_eq, ToroidalRect.north_eq,
    ToroidalRect.mkOfEndpoints_src] at hk
  have hkw₁ : k ≠ p.fst.west := fun h ↦
    Finset.disjoint_left.mp (disjoint_cyclicIco_of_mem_cyclicIoo hm)
      (left_mem_cyclicIco.mpr p.fst.west_ne_east) (h ▸ (mem_cyclicIoo.mp hk.1).1)
  have hkm : k ≠ p.fst.east := (mem_cyclicIoo.mp hk.1).2
  exact ToroidalRect.isEmpty_iff_forall.mp p.snd_isEmpty k ⟨he₁w₂ ▸ hk.1, by
    rw [p.snd_src, p.fst.dst_apply_of_ne hkw₁ hkm, ← p.src_eq, hs₂, hn₂]
    exact cyclicIoo_subset_right_of_mem_cyclicIoo hb hk.2⟩

/-- Emptiness of the second rectangle `eastEqWestSndA` in the upper $L$-shape corner swap. -/
lemma isEmpty_eastEqWestSndA {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west)
    (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (hb : p.src p.fst.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.snd.east)) :
    (eastEqWestSndA p he₁w₂ hw₁e₂).IsEmpty := by
  have hm := east_mem_cyclicIoo_of_east_eq_west p he₁w₂ hw₁e₂
  have hs₂ := snd_south_of_east_eq_west p he₁w₂; have hn₂ := snd_north_of_east_eq_west p he₁w₂ hw₁e₂
  have hs' : (eastEqWestFstA p he₁w₂).dst p.fst.west = p.src p.fst.west :=
    (eastEqWestFstA p he₁w₂).dst_apply_of_ne p.fst.west_ne_east hw₁e₂
  have hn' : (eastEqWestFstA p he₁w₂).dst p.snd.east = p.src p.fst.east := by simp [eastEqWestFstA]
  rw [ToroidalRect.isEmpty_iff_forall]; intro k hk
  simp only [eastEqWestSndA, ToroidalRect.containsInterior_iff, ToroidalRect.mkOfEndpoints_west,
    ToroidalRect.mkOfEndpoints_east, ToroidalRect.south_eq, ToroidalRect.north_eq,
    ToroidalRect.mkOfEndpoints_src, hs', hn'] at hk
  rcases (mem_cyclicIoo_split_iff hm).mp hk.1 with hk1 | rfl | hk2
  · have hkm : k ≠ p.fst.east := fun h ↦ right_notMem_cyclicIoo _ _ (h ▸ hk1)
    have hke₂ : k ≠ p.snd.east := fun h ↦ right_notMem_cyclicIoo _ _ (h ▸ hk.1)
    exact ToroidalRect.isEmpty_iff_forall.mp p.fst_isEmpty k
      ⟨hk1, (eastEqWestFstA p he₁w₂).dst_apply_of_ne hkm hke₂ ▸ hk.2⟩
  · have hval : (eastEqWestFstA p he₁w₂).dst p.fst.east = p.src p.snd.east := by
      simp [eastEqWestFstA]
    exact right_notMem_cyclicIoo _ _ (cyclicIoo_subset_left_of_mem_cyclicIoo hb (hval ▸ hk.2))
  · have hkw₁ : k ≠ p.fst.west := fun h ↦
      Finset.disjoint_left.mp (disjoint_cyclicIco_of_mem_cyclicIoo hm)
        (left_mem_cyclicIco.mpr p.fst.west_ne_east) (h ▸ (mem_cyclicIoo.mp hk2).1)
    have hkm : k ≠ p.fst.east := (mem_cyclicIoo.mp hk2).2
    have hke₂ : k ≠ p.snd.east := fun h ↦ right_notMem_cyclicIoo _ _ (h ▸ hk2)
    have hval1 : (eastEqWestFstA p he₁w₂).dst k = p.src k :=
      (eastEqWestFstA p he₁w₂).dst_apply_of_ne hkm hke₂
    exact ToroidalRect.isEmpty_iff_forall.mp p.snd_isEmpty k ⟨he₁w₂ ▸ hk2, by
      rw [p.snd_src, p.fst.dst_apply_of_ne hkw₁ hkm, ← p.src_eq, hs₂, hn₂]
      exact cyclicIoo_subset_left_of_mem_cyclicIoo hb (hval1 ▸ hk.2)⟩

/-- Emptiness of the first rectangle `eastEqWestFstB` in the lower $L$-shape corner swap. -/
lemma isEmpty_eastEqWestFstB {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west)
    (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (hb : p.src p.fst.east ∉ cyclicIoo (p.src p.fst.west) (p.src p.snd.east)) :
    (eastEqWestFstB p hw₁e₂).IsEmpty := by
  have hm := east_mem_cyclicIoo_of_east_eq_west p he₁w₂ hw₁e₂
  have hme₂ : p.fst.east ≠ p.snd.east := he₁w₂ ▸ p.snd.west_ne_east
  have hc_in : p.src p.snd.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.fst.east) :=
    mem_cyclicIoo_right_of_notMem (p.src.injective.ne p.fst.west_ne_east)
      (p.src.injective.ne hme₂) (p.src.injective.ne hw₁e₂) hb
  have hs₂ := snd_south_of_east_eq_west p he₁w₂; have hn₂ := snd_north_of_east_eq_west p he₁w₂ hw₁e₂
  rw [ToroidalRect.isEmpty_iff_forall]; intro k hk
  simp only [eastEqWestFstB, ToroidalRect.containsInterior_iff, ToroidalRect.mkOfEndpoints_west,
    ToroidalRect.mkOfEndpoints_east, ToroidalRect.south_eq, ToroidalRect.north_eq,
    ToroidalRect.mkOfEndpoints_src] at hk
  rcases (mem_cyclicIoo_split_iff hm).mp hk.1 with hk1 | rfl | hk2
  · exact ToroidalRect.isEmpty_iff_forall.mp p.fst_isEmpty k
      ⟨hk1, cyclicIoo_subset_left_of_mem_cyclicIoo hc_in hk.2⟩
  · exact right_notMem_cyclicIoo _ _ (cyclicIoo_subset_left_of_mem_cyclicIoo hc_in hk.2)
  · have hkw₁ : k ≠ p.fst.west := fun h ↦
      Finset.disjoint_left.mp (disjoint_cyclicIco_of_mem_cyclicIoo hm)
        (left_mem_cyclicIco.mpr p.fst.west_ne_east) (h ▸ (mem_cyclicIoo.mp hk2).1)
    have hkm : k ≠ p.fst.east := (mem_cyclicIoo.mp hk2).2
    exact ToroidalRect.isEmpty_iff_forall.mp p.snd_isEmpty k ⟨he₁w₂ ▸ hk2, by
      rw [p.snd_src, p.fst.dst_apply_of_ne hkw₁ hkm, ← p.src_eq, hs₂, hn₂]; exact hk.2⟩

/-- Emptiness of the second rectangle `eastEqWestSndB` in the lower $L$-shape corner swap. -/
lemma isEmpty_eastEqWestSndB {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west)
    (hw₁e₂ : p.fst.west ≠ p.snd.east)
    (hb : p.src p.fst.east ∉ cyclicIoo (p.src p.fst.west) (p.src p.snd.east)) :
    (eastEqWestSndB p hw₁e₂).IsEmpty := by
  have hm := east_mem_cyclicIoo_of_east_eq_west p he₁w₂ hw₁e₂
  have hme₂ : p.fst.east ≠ p.snd.east := he₁w₂ ▸ p.snd.west_ne_east
  have hc_in : p.src p.snd.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.fst.east) :=
    mem_cyclicIoo_right_of_notMem (p.src.injective.ne p.fst.west_ne_east)
      (p.src.injective.ne hme₂) (p.src.injective.ne hw₁e₂) hb
  have hs' : (eastEqWestFstB p hw₁e₂).dst p.fst.west = p.src p.snd.east := by simp [eastEqWestFstB]
  have hn' : (eastEqWestFstB p hw₁e₂).dst p.fst.east = p.src p.fst.east :=
    (eastEqWestFstB p hw₁e₂).dst_apply_of_ne p.fst.west_ne_east.symm hme₂
  rw [ToroidalRect.isEmpty_iff_forall]; intro k hk
  simp only [eastEqWestSndB, ToroidalRect.containsInterior_iff, ToroidalRect.mkOfEndpoints_west,
    ToroidalRect.mkOfEndpoints_east, ToroidalRect.south_eq, ToroidalRect.north_eq,
    ToroidalRect.mkOfEndpoints_src, hs', hn'] at hk
  have hkw₁ : k ≠ p.fst.west := (mem_cyclicIoo.mp hk.1).2
  have hke₂ : k ≠ p.snd.east := fun h ↦
    right_notMem_cyclicIoo _ _ (cyclicIoo_subset_left_of_mem_cyclicIoo hm (h ▸ hk.1))
  exact ToroidalRect.isEmpty_iff_forall.mp p.fst_isEmpty k ⟨hk.1,
    cyclicIoo_subset_right_of_mem_cyclicIoo hc_in
      ((eastEqWestFstB p hw₁e₂).dst_apply_of_ne hkw₁ hke₂ ▸ hk.2)⟩

/-- $L$-shape decomposition swap when `p.fst.east = p.snd.west` and `p.fst.west ≠ p.snd.east`. -/
def swapEastEqWest {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west)
    (hw₁e₂ : p.fst.west ≠ p.snd.east) : EmptyRectPair n :=
  if hb : p.src p.fst.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.snd.east) then
    ⟨eastEqWestFstA p he₁w₂, eastEqWestSndA p he₁w₂ hw₁e₂, rfl,
      isEmpty_eastEqWestFstA p he₁w₂ hw₁e₂ hb, isEmpty_eastEqWestSndA p he₁w₂ hw₁e₂ hb⟩
  else ⟨eastEqWestFstB p hw₁e₂, eastEqWestSndB p hw₁e₂, rfl,
      isEmpty_eastEqWestFstB p he₁w₂ hw₁e₂ hb, isEmpty_eastEqWestSndB p he₁w₂ hw₁e₂ hb⟩

/-- Definitional expansion of `Combinatorics.Grid.swapEastEqWest`. -/
lemma swapEastEqWest_def {n : ℕ} (p : EmptyRectPair n) (he₁w₂ : p.fst.east = p.snd.west)
    (hw₁e₂ : p.fst.west ≠ p.snd.east) :
    swapEastEqWest p he₁w₂ hw₁e₂ =
      if hb : p.src p.fst.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.snd.east) then
        ⟨eastEqWestFstA p he₁w₂, eastEqWestSndA p he₁w₂ hw₁e₂, rfl,
          isEmpty_eastEqWestFstA p he₁w₂ hw₁e₂ hb, isEmpty_eastEqWestSndA p he₁w₂ hw₁e₂ hb⟩
      else ⟨eastEqWestFstB p hw₁e₂, eastEqWestSndB p hw₁e₂, rfl,
          isEmpty_eastEqWestFstB p he₁w₂ hw₁e₂ hb, isEmpty_eastEqWestSndB p he₁w₂ hw₁e₂ hb⟩ := rfl

/-- `Combinatorics.Grid.swapEastEqWest` preserves the source state `p.fst.src`. -/
@[simp, grind =] lemma swapEastEqWest_fst_src {n : ℕ} (p : EmptyRectPair n)
    (he₁w₂ : p.fst.east = p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east) :
    (swapEastEqWest p he₁w₂ hw₁e₂).fst.src = p.fst.src := by
  rw [swapEastEqWest_def]; split_ifs <;> rfl

/-- `Combinatorics.Grid.swapEastEqWest` preserves the destination state `p.snd.dst`. -/
@[simp, grind =] lemma swapEastEqWest_snd_dst {n : ℕ} (p : EmptyRectPair n)
    (he₁w₂ : p.fst.east = p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east) :
    (swapEastEqWest p he₁w₂ hw₁e₂).snd.dst = p.snd.dst := by
  have hme₂ : p.fst.east ≠ p.snd.east := he₁w₂ ▸ p.snd.west_ne_east
  have hw₁m : p.fst.west ≠ p.fst.east := p.fst.west_ne_east
  have hdst := p.dst_eq_mul_swap_mul_swap
  rw [EmptyRectPair.dst_eq, EmptyRectPair.src_eq, ← he₁w₂] at hdst; rw [swapEastEqWest_def]
  split_ifs <;> rw [hdst] <;>
    simp only [eastEqWestSndA, eastEqWestFstA, eastEqWestSndB, eastEqWestFstB,
      ToroidalRect.mkOfEndpoints_dst, p.src_eq] <;>
    refine Equiv.Perm.ext fun k ↦ congrArg p.fst.src ?_ <;>
    (simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all)

private lemma ite_and_one_zero (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∧ B then (1 : ℕ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

/-- `Combinatorics.Grid.swapEastEqWest` preserves `pairSquareMult` at every grid cell. -/
lemma pairSquareMult_swapEastEqWest {n : ℕ} (p : EmptyRectPair n)
    (he₁w₂ : p.fst.east = p.snd.west) (hw₁e₂ : p.fst.west ≠ p.snd.east) (col row : Fin n) :
    (swapEastEqWest p he₁w₂ hw₁e₂).pairSquareMult col row = p.pairSquareMult col row := by
  have hm := east_mem_cyclicIoo_of_east_eq_west p he₁w₂ hw₁e₂
  have hme₂ : p.fst.east ≠ p.snd.east := he₁w₂ ▸ p.snd.west_ne_east
  have hp1 : p.fst.ContainsSquare col row ↔
      col ∈ cyclicIco p.fst.west p.fst.east ∧
        row ∈ cyclicIco (p.src p.fst.west) (p.src p.fst.east) := by
    simp [ToroidalRect.containsSquare_iff, p.src_eq]
  have hp2 : p.snd.ContainsSquare col row ↔
      col ∈ cyclicIco p.fst.east p.snd.east ∧
        row ∈ cyclicIco (p.src p.fst.west) (p.src p.snd.east) := by
    rw [ToroidalRect.containsSquare_iff, snd_south_of_east_eq_west p he₁w₂,
      snd_north_of_east_eq_west p he₁w₂ hw₁e₂, ← he₁w₂]
  have hcol := ite_mem_cyclicIco_split (k := col) hm; rw [swapEastEqWest_def]; split_ifs with hb
  · have hrow := ite_mem_cyclicIco_split (k := row) hb
    have hfst : (eastEqWestFstA p he₁w₂).ContainsSquare col row ↔
        col ∈ cyclicIco p.fst.east p.snd.east ∧
          row ∈ cyclicIco (p.src p.fst.east) (p.src p.snd.east) := by simp [eastEqWestFstA]
    have hsnd : (eastEqWestSndA p he₁w₂ hw₁e₂).ContainsSquare col row ↔
        col ∈ cyclicIco p.fst.west p.snd.east ∧
          row ∈ cyclicIco (p.src p.fst.west) (p.src p.fst.east) := by
      rw [ToroidalRect.containsSquare_iff]
      simp only [eastEqWestSndA, ToroidalRect.mkOfEndpoints_west, ToroidalRect.mkOfEndpoints_east,
        ToroidalRect.south_eq, ToroidalRect.north_eq, ToroidalRect.mkOfEndpoints_src,
        (eastEqWestFstA p he₁w₂).dst_apply_of_ne p.fst.west_ne_east hw₁e₂]
      simp [eastEqWestFstA]
    rw [EmptyRectPair.pairSquareMult_eq_ite, EmptyRectPair.pairSquareMult_eq_ite,
      if_congr hfst rfl rfl, if_congr hsnd rfl rfl, if_congr hp1 rfl rfl, if_congr hp2 rfl rfl]
    simp only [ite_and_one_zero, ← hcol, ← hrow]; ring
  · have hc_in : p.src p.snd.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.fst.east) :=
      mem_cyclicIoo_right_of_notMem (p.src.injective.ne p.fst.west_ne_east)
        (p.src.injective.ne hme₂) (p.src.injective.ne hw₁e₂) hb
    have hrow := ite_mem_cyclicIco_split (k := row) hc_in
    have hfst : (eastEqWestFstB p hw₁e₂).ContainsSquare col row ↔
        col ∈ cyclicIco p.fst.west p.snd.east ∧
          row ∈ cyclicIco (p.src p.fst.west) (p.src p.snd.east) := by simp [eastEqWestFstB]
    have hsnd : (eastEqWestSndB p hw₁e₂).ContainsSquare col row ↔
        col ∈ cyclicIco p.fst.west p.fst.east ∧
          row ∈ cyclicIco (p.src p.snd.east) (p.src p.fst.east) := by
      rw [ToroidalRect.containsSquare_iff]
      simp only [eastEqWestSndB, ToroidalRect.mkOfEndpoints_west, ToroidalRect.mkOfEndpoints_east,
        ToroidalRect.south_eq, ToroidalRect.north_eq, ToroidalRect.mkOfEndpoints_src,
        (eastEqWestFstB p hw₁e₂).dst_apply_of_ne p.fst.west_ne_east.symm hme₂]
      simp [eastEqWestFstB]
    rw [EmptyRectPair.pairSquareMult_eq_ite, EmptyRectPair.pairSquareMult_eq_ite,
      if_congr hfst rfl rfl, if_congr hsnd rfl rfl, if_congr hp1 rfl rfl, if_congr hp2 rfl rfl]
    simp only [ite_and_one_zero, ← hcol, ← hrow]; ring

/-- For a non-loop pair with `p.fst.east = p.snd.west`, the outer columns `p.fst.west` and
`p.snd.east` are distinct. -/
lemma west_ne_east_of_east_eq_west {n : ℕ} {p : EmptyRectPair n} (h : p.dst ≠ p.src)
    (he : p.fst.east = p.snd.west) : p.fst.west ≠ p.snd.east :=
  fun hw ↦ h (p.dst_eq_src_iff.mpr (Or.inr ⟨he.symm, hw.symm⟩))

/-- Coordinate transpose maps `p.fst.west = p.snd.west` to `p.transpose.fst.east =
p.transpose.snd.west`. -/
lemma transpose_east_eq_west_iff {n : ℕ} (p : EmptyRectPair n) :
    p.transpose.fst.east = p.transpose.snd.west ↔ p.fst.west = p.snd.west := by
  rw [EmptyRectPair.transpose_fst, EmptyRectPair.transpose_snd, ToroidalRect.transpose_east,
    ToroidalRect.transpose_west, ← p.fst.dst_west, ToroidalRect.south_eq, p.snd_src]
  exact p.fst.dst.injective.eq_iff

/-- Coordinate transpose maps `p.fst.east = p.snd.east` to `p.transpose.fst.west =
p.transpose.snd.east`. -/
lemma transpose_west_eq_east_iff {n : ℕ} (p : EmptyRectPair n) :
    p.transpose.fst.west = p.transpose.snd.east ↔ p.fst.east = p.snd.east := by
  rw [EmptyRectPair.transpose_fst, EmptyRectPair.transpose_snd, ToroidalRect.transpose_west,
    ToroidalRect.transpose_east, ← p.fst.dst_east, ToroidalRect.north_eq, p.snd_src]
  exact p.fst.dst.injective.eq_iff

/-- Coordinate transpose maps `p.fst.east = p.snd.west` to `p.transpose.fst.west =
p.transpose.snd.west`. -/
lemma transpose_west_eq_west_iff {n : ℕ} (p : EmptyRectPair n) :
    p.transpose.fst.west = p.transpose.snd.west ↔ p.fst.east = p.snd.west := by
  rw [EmptyRectPair.transpose_fst, EmptyRectPair.transpose_snd, ToroidalRect.transpose_west,
    ToroidalRect.transpose_west, ← p.fst.dst_east, ToroidalRect.south_eq, p.snd_src]
  exact p.fst.dst.injective.eq_iff

/-- Coordinate transpose maps `p.fst.west = p.snd.east` to `p.transpose.fst.east =
p.transpose.snd.east`. -/
lemma transpose_east_eq_east_iff {n : ℕ} (p : EmptyRectPair n) :
    p.transpose.fst.east = p.transpose.snd.east ↔ p.fst.west = p.snd.east := by
  rw [EmptyRectPair.transpose_fst, EmptyRectPair.transpose_snd, ToroidalRect.transpose_east,
    ToroidalRect.transpose_east, ← p.fst.dst_west, ToroidalRect.north_eq, p.snd_src]
  exact p.fst.dst.injective.eq_iff

/-- Canonical decomposition involution on `EmptyRectPair n`: fixes loops (`p.dst = p.src`), swaps
horizontal and vertical $L$-shape decompositions when one boundary column is shared, and commutes
the two rectangles when all four vertical boundary columns are distinct. -/
def emptyPairInvolution {n : ℕ} (p : EmptyRectPair n) : EmptyRectPair n :=
  if h : p.dst = p.src then p
  else if h1 : p.fst.east = p.snd.west then swapEastEqWest p h1 (west_ne_east_of_east_eq_west h h1)
  else if h2 : p.fst.west = p.snd.east then (swapEastEqWest p.rev (by simp [h2])
      (west_ne_east_of_east_eq_west (p.dst_ne_src_rev h) (by simp [h2]))).rev
  else if h3 : p.fst.west = p.snd.west then
    (swapEastEqWest p.transpose ((transpose_east_eq_west_iff p).mpr h3)
      (west_ne_east_of_east_eq_west (p.dst_ne_src_transpose h)
        ((transpose_east_eq_west_iff p).mpr h3))).transpose
  else if h4 : p.fst.east = p.snd.east then
    (swapEastEqWest p.rev.transpose ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4]))
      (west_ne_east_of_east_eq_west (p.rev.dst_ne_src_transpose (p.dst_ne_src_rev h))
        ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4])))).transpose.rev
  else swapDisjoint p h3 h2 h1 h4

/-- Definitional expansion of `Combinatorics.Grid.emptyPairInvolution`. -/
lemma emptyPairInvolution_def {n : ℕ} (p : EmptyRectPair n) :
    emptyPairInvolution p =
      if h : p.dst = p.src then p
      else if h1 : p.fst.east = p.snd.west then
        swapEastEqWest p h1 (west_ne_east_of_east_eq_west h h1)
      else if h2 : p.fst.west = p.snd.east then (swapEastEqWest p.rev (by simp [h2])
          (west_ne_east_of_east_eq_west (p.dst_ne_src_rev h) (by simp [h2]))).rev
      else if h3 : p.fst.west = p.snd.west then
        (swapEastEqWest p.transpose ((transpose_east_eq_west_iff p).mpr h3)
          (west_ne_east_of_east_eq_west (p.dst_ne_src_transpose h)
            ((transpose_east_eq_west_iff p).mpr h3))).transpose
      else if h4 : p.fst.east = p.snd.east then
        (swapEastEqWest p.rev.transpose ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4]))
          (west_ne_east_of_east_eq_west (p.rev.dst_ne_src_transpose (p.dst_ne_src_rev h))
            ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4])))).transpose.rev
      else swapDisjoint p h3 h2 h1 h4 := rfl

/-- `emptyPairInvolution` fixes every loop pair (`p.dst = p.src`). -/
lemma emptyPairInvolution_of_dst_eq_src {n : ℕ} {p : EmptyRectPair n} (h : p.dst = p.src) :
    emptyPairInvolution p = p := by simp only [emptyPairInvolution, h, ↓reduceDIte]

/-- Reduction of `emptyPairInvolution` on a non-loop pair with `p.fst.east = p.snd.west`. -/
lemma emptyPairInvolution_case1 {n : ℕ} {p : EmptyRectPair n} (h : p.dst ≠ p.src)
    (h1 : p.fst.east = p.snd.west) :
    emptyPairInvolution p = swapEastEqWest p h1 (west_ne_east_of_east_eq_west h h1) := by
  have hd : ¬ p.dst = p.src := h; simp only [emptyPairInvolution, hd, h1, ↓reduceDIte]

/-- Reduction of `emptyPairInvolution` on a non-loop pair with `p.fst.west = p.snd.east`. -/
lemma emptyPairInvolution_case2 {n : ℕ} {p : EmptyRectPair n} (h : p.dst ≠ p.src)
    (h2 : p.fst.west = p.snd.east) : emptyPairInvolution p = (swapEastEqWest p.rev (by simp [h2])
      (west_ne_east_of_east_eq_west (p.dst_ne_src_rev h) (by simp [h2]))).rev := by
  have hd : ¬ p.dst = p.src := h
  have nh1 : ¬ p.fst.east = p.snd.west := fun h1 ↦ west_ne_east_of_east_eq_west h h1 h2
  simp only [emptyPairInvolution, hd, nh1, h2, ↓reduceDIte]

/-- Reduction of `emptyPairInvolution` on a non-loop pair with `p.fst.west = p.snd.west`. -/
lemma emptyPairInvolution_case3 {n : ℕ} {p : EmptyRectPair n} (h : p.dst ≠ p.src)
    (h3 : p.fst.west = p.snd.west) :
    emptyPairInvolution p = (swapEastEqWest p.transpose ((transpose_east_eq_west_iff p).mpr h3)
      (west_ne_east_of_east_eq_west (p.dst_ne_src_transpose h)
        ((transpose_east_eq_west_iff p).mpr h3))).transpose := by
  have hd : ¬ p.dst = p.src := h; have hne : ¬ p.snd.west = p.snd.east := p.snd.west_ne_east
  have nh1 : ¬ p.fst.east = p.snd.west := fun h1 ↦ p.fst.west_ne_east (h3.trans h1.symm)
  simp only [emptyPairInvolution, hd, nh1, h3, hne, ↓reduceDIte]

/-- Reduction of `emptyPairInvolution` on a non-loop pair with `p.fst.east = p.snd.east`. -/
lemma emptyPairInvolution_case4 {n : ℕ} {p : EmptyRectPair n} (h : p.dst ≠ p.src)
    (h4 : p.fst.east = p.snd.east) : emptyPairInvolution p =
      (swapEastEqWest p.rev.transpose ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4]))
        (west_ne_east_of_east_eq_west (p.rev.dst_ne_src_transpose (p.dst_ne_src_rev h))
          ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4])))).transpose.rev := by
  have hd : ¬ p.dst = p.src := h; have hne : ¬ p.snd.east = p.snd.west := p.snd.west_ne_east.symm
  have nh2 : ¬ p.fst.west = p.snd.east := fun h2 ↦ p.fst.west_ne_east (h2.trans h4.symm)
  have nh3 : ¬ p.fst.west = p.snd.west := fun h3 ↦
    h (p.dst_eq_src_iff.mpr (Or.inl ⟨h3.symm, h4.symm⟩))
  simp only [emptyPairInvolution, hd, nh2, nh3, h4, hne, ↓reduceDIte]

/-- Reduction of `emptyPairInvolution` on a non-loop pair with four pairwise distinct columns. -/
lemma emptyPairInvolution_disjoint {n : ℕ} {p : EmptyRectPair n} (h : p.dst ≠ p.src)
    (nh1 : p.fst.east ≠ p.snd.west) (nh2 : p.fst.west ≠ p.snd.east)
    (nh3 : p.fst.west ≠ p.snd.west) (nh4 : p.fst.east ≠ p.snd.east) :
    emptyPairInvolution p = swapDisjoint p nh3 nh2 nh1 nh4 := by
  have hd : ¬ p.dst = p.src := h
  have c1 : ¬ p.fst.east = p.snd.west := nh1; have c2 : ¬ p.fst.west = p.snd.east := nh2
  have c3 : ¬ p.fst.west = p.snd.west := nh3; have c4 : ¬ p.fst.east = p.snd.east := nh4
  simp only [emptyPairInvolution, hd, c1, c2, c3, c4, ↓reduceDIte]

/-- Proof-irrelevance congruence lemma for `Combinatorics.Grid.swapEastEqWest`. -/
lemma swapEastEqWest_congr {n : ℕ} {p₁ p₂ : EmptyRectPair n} (hp : p₁ = p₂)
    (he₁ : p₁.fst.east = p₁.snd.west) (hw₁ : p₁.fst.west ≠ p₁.snd.east)
    (he₂ : p₂.fst.east = p₂.snd.west) (hw₂ : p₂.fst.west ≠ p₂.snd.east) :
    swapEastEqWest p₁ he₁ hw₁ = swapEastEqWest p₂ he₂ hw₂ := by subst hp; rfl

/-- `Combinatorics.Grid.emptyPairInvolution` preserves `p.fst.src`. -/
@[simp, grind =] lemma emptyPairInvolution_fst_src {n : ℕ} (p : EmptyRectPair n) :
    (emptyPairInvolution p).fst.src = p.fst.src := by
  rw [emptyPairInvolution_def]
  split_ifs <;> simp [swapDisjoint, disjointFst, EmptyRectPair.src_eq]

/-- `Combinatorics.Grid.emptyPairInvolution` preserves `p.snd.dst`. -/
@[simp, grind =] lemma emptyPairInvolution_snd_dst {n : ℕ} (p : EmptyRectPair n) :
    (emptyPairInvolution p).snd.dst = p.snd.dst := by
  rw [emptyPairInvolution_def]; split_ifs with h h1 h2 h3 h4 <;>
    first | rfl | simp | exact swapDisjoint_dst p h3 h2 h1 h4

/-- `emptyPairInvolution` preserves the source grid state `p.src`. -/
@[simp, grind =] lemma emptyPairInvolution_src {n : ℕ} (p : EmptyRectPair n) :
    (emptyPairInvolution p).src = p.src := emptyPairInvolution_fst_src p

/-- `emptyPairInvolution` preserves the target grid state `p.dst`. -/
@[simp, grind =] lemma emptyPairInvolution_dst {n : ℕ} (p : EmptyRectPair n) :
    (emptyPairInvolution p).dst = p.dst := emptyPairInvolution_snd_dst p

/-- `emptyPairInvolution` preserves the combined square multiplicity at every grid cell. -/
theorem pairSquareMult_emptyPairInvolution {n : ℕ} (p : EmptyRectPair n) (col row : Fin n) :
    (emptyPairInvolution p).pairSquareMult col row = p.pairSquareMult col row := by
  rw [emptyPairInvolution_def]; split_ifs with h h1 h2 h3 h4
  · rfl
  · exact pairSquareMult_swapEastEqWest p h1 _ col row
  · rw [EmptyRectPair.pairSquareMult_rev, pairSquareMult_swapEastEqWest,
      ← EmptyRectPair.pairSquareMult_rev, p.rev_rev]
  · rw [EmptyRectPair.pairSquareMult_transpose, pairSquareMult_swapEastEqWest,
      ← EmptyRectPair.pairSquareMult_transpose, p.transpose_transpose]
  · rw [EmptyRectPair.pairSquareMult_rev, EmptyRectPair.pairSquareMult_transpose,
      pairSquareMult_swapEastEqWest, ← EmptyRectPair.pairSquareMult_transpose,
      p.rev.transpose_transpose, ← EmptyRectPair.pairSquareMult_rev, p.rev_rev]
  · exact pairSquareMult_swapDisjoint p h3 h2 h1 h4 col row

/-- `emptyPairInvolution` preserves the combined marking count for every marking permutation `P`. -/
theorem pairMarkingCount_emptyPairInvolution {n : ℕ} (p : EmptyRectPair n)
    (P : Equiv.Perm (Fin n)) :
    (emptyPairInvolution p).pairMarkingCount P = p.pairMarkingCount P := by
  simp_rw [EmptyRectPair.pairMarkingCount_eq_sum, pairSquareMult_emptyPairInvolution]

/-- `emptyPairInvolution` commutes with $180^\circ$ grid rotation `EmptyRectPair.rev`. -/
lemma emptyPairInvolution_rev {n : ℕ} (p : EmptyRectPair n) :
    emptyPairInvolution p.rev = (emptyPairInvolution p).rev := by
  by_cases h : p.dst = p.src
  · have hrev : p.rev.dst = p.rev.src := congrArg revPermState h
    rw [emptyPairInvolution_of_dst_eq_src h, emptyPairInvolution_of_dst_eq_src hrev]
  · have hrev : p.rev.dst ≠ p.rev.src := p.dst_ne_src_rev h
    by_cases h1 : p.fst.east = p.snd.west
    · rw [emptyPairInvolution_case2 hrev (by simp [h1]), emptyPairInvolution_case1 h h1]
      exact congrArg EmptyRectPair.rev (swapEastEqWest_congr p.rev_rev _ _ _ _)
    · by_cases h2 : p.fst.west = p.snd.east
      · rw [emptyPairInvolution_case1 hrev (by simp [h2]), emptyPairInvolution_case2 h h2,
          EmptyRectPair.rev_rev]
      · by_cases h3 : p.fst.west = p.snd.west
        · rw [emptyPairInvolution_case4 hrev (by simp [h3]), emptyPairInvolution_case3 h h3]
          exact congrArg (EmptyRectPair.rev ∘ EmptyRectPair.transpose)
            (swapEastEqWest_congr (congrArg EmptyRectPair.transpose p.rev_rev) _ _ _ _)
        · by_cases h4 : p.fst.east = p.snd.east
          · rw [emptyPairInvolution_case3 hrev (by simp [h4]), emptyPairInvolution_case4 h h4,
              EmptyRectPair.rev_rev]
          · rw [emptyPairInvolution_disjoint hrev
              (by simpa [Fin.rev_injective.eq_iff] using h2)
              (by simpa [Fin.rev_injective.eq_iff] using h1)
              (by simpa [Fin.rev_injective.eq_iff] using h4)
              (by simpa [Fin.rev_injective.eq_iff] using h3),
              emptyPairInvolution_disjoint h h1 h2 h3 h4]
            apply EmptyRectPair.ext_endpoints <;> simp [swapDisjoint, disjointFst, disjointSnd]

/-- `emptyPairInvolution` commutes with coordinate transpose `EmptyRectPair.transpose`. -/
lemma emptyPairInvolution_transpose {n : ℕ} (p : EmptyRectPair n) :
    emptyPairInvolution p.transpose = (emptyPairInvolution p).transpose := by
  by_cases h : p.dst = p.src
  · have htr : p.transpose.dst = p.transpose.src := congrArg Equiv.symm h
    rw [emptyPairInvolution_of_dst_eq_src h, emptyPairInvolution_of_dst_eq_src htr]
  · have htr : p.transpose.dst ≠ p.transpose.src := p.dst_ne_src_transpose h
    by_cases h1 : p.fst.east = p.snd.west
    · rw [emptyPairInvolution_case3 htr ((transpose_west_eq_west_iff p).mpr h1),
        emptyPairInvolution_case1 h h1]
      exact congrArg EmptyRectPair.transpose (swapEastEqWest_congr p.transpose_transpose _ _ _ _)
    · by_cases h2 : p.fst.west = p.snd.east
      · rw [emptyPairInvolution_case4 htr ((transpose_east_eq_east_iff p).mpr h2),
          emptyPairInvolution_case2 h h2]
        conv_rhs => rw [EmptyRectPair.rev_transpose]
        exact congrArg (EmptyRectPair.rev ∘ EmptyRectPair.transpose)
          (swapEastEqWest_congr (by rw [← p.rev_transpose, p.rev.transpose_transpose]) _ _ _ _)
      · by_cases h3 : p.fst.west = p.snd.west
        · rw [emptyPairInvolution_case1 htr ((transpose_east_eq_west_iff p).mpr h3),
            emptyPairInvolution_case3 h h3, EmptyRectPair.transpose_transpose]
        · by_cases h4 : p.fst.east = p.snd.east
          · rw [emptyPairInvolution_case2 htr ((transpose_west_eq_east_iff p).mpr h4),
              emptyPairInvolution_case4 h h4]
            conv_rhs => rw [← EmptyRectPair.rev_transpose, EmptyRectPair.transpose_transpose]
            exact congrArg EmptyRectPair.rev (swapEastEqWest_congr p.rev_transpose.symm _ _ _ _)
          · rw [emptyPairInvolution_disjoint htr
              (mt (transpose_east_eq_west_iff p).mp h3) (mt (transpose_west_eq_east_iff p).mp h4)
              (mt (transpose_west_eq_west_iff p).mp h1) (mt (transpose_east_eq_east_iff p).mp h2),
              emptyPairInvolution_disjoint h h1 h2 h3 h4]
            have hs₂ : p.snd.src p.snd.west = p.fst.src p.snd.west := by
              rw [p.snd_src, p.fst.dst_apply_of_ne (Ne.symm h3) (Ne.symm h1)]
            have hn₂ : p.snd.src p.snd.east = p.fst.src p.snd.east := by
              rw [p.snd_src, p.fst.dst_apply_of_ne (Ne.symm h2) (Ne.symm h4)]
            have hs₁' : (disjointFst p).dst p.fst.west = p.fst.south := by
              rw [(disjointFst p).dst_apply_of_ne h3 h2]; rfl
            have hn₁' : (disjointFst p).dst p.fst.east = p.fst.north := by
              rw [(disjointFst p).dst_apply_of_ne h1 h4]; rfl
            exact EmptyRectPair.ext_endpoints rfl
              (by simp [swapDisjoint, disjointFst, hs₂, EmptyRectPair.src_eq])
              (by simp [swapDisjoint, disjointFst, hn₂, EmptyRectPair.src_eq])
              (by simp [swapDisjoint, disjointSnd, hs₁'])
              (by simp [swapDisjoint, disjointSnd, hn₁'])

/-- Involutivity of `Combinatorics.Grid.emptyPairInvolution` in the case `p.fst.east =
p.snd.west` with `p.dst ≠ p.src`. -/
lemma emptyPairInvolution_involutive_east_eq_west {n : ℕ} (p : EmptyRectPair n)
    (h : p.dst ≠ p.src) (h1 : p.fst.east = p.snd.west) :
    emptyPairInvolution (emptyPairInvolution p) = p := by
  have hw₁e₂ : p.fst.west ≠ p.snd.east := west_ne_east_of_east_eq_west h h1
  have hm := east_mem_cyclicIoo_of_east_eq_west p h1 hw₁e₂
  have hme₂ : p.fst.east ≠ p.snd.east := h1 ▸ p.snd.west_ne_east
  rw [emptyPairInvolution_case1 h h1]; let q := swapEastEqWest p h1 hw₁e₂
  have hq : q.dst ≠ q.src := by
    dsimp only [q]; simpa [EmptyRectPair.dst_eq, EmptyRectPair.src_eq] using h
  by_cases hb : p.src p.fst.east ∈ cyclicIoo (p.src p.fst.west) (p.src p.snd.east)
  · have hq_def : q = ⟨eastEqWestFstA p h1, eastEqWestSndA p h1 hw₁e₂, rfl,
        isEmpty_eastEqWestFstA p h1 hw₁e₂ hb, isEmpty_eastEqWestSndA p h1 hw₁e₂ hb⟩ := by
      simp only [q, swapEastEqWest, hb, ↓reduceDIte]
    have hq4 : q.fst.east = q.snd.east := by rw [hq_def]; rfl
    rw [emptyPairInvolution_case4 hq hq4]; let q' := q.rev.transpose
    have hq'_src_w : q'.fst.src q'.fst.west = p.snd.east.rev := by simp [q', hq_def, eastEqWestFstA]
    have hq'_src_m : q'.fst.src q'.fst.east = p.fst.east.rev := by simp [q', hq_def, eastEqWestFstA]
    have hq'_src_e : q'.fst.src q'.snd.east = p.fst.west.rev := by
      simp [q', hq_def, eastEqWestSndA, eastEqWestFstA,
        Equiv.swap_apply_of_ne_of_ne p.fst.west_ne_east hw₁e₂]
    have hb' : q'.src q'.fst.east ∈ cyclicIoo (q'.src q'.fst.west) (q'.src q'.snd.east) := by
      rw [EmptyRectPair.src_eq, hq'_src_m, hq'_src_w, hq'_src_e, mem_cyclicIoo_rev]; exact hm
    let he' : q'.fst.east = q'.snd.west := (transpose_east_eq_west_iff q.rev).mpr (by simp [hq4])
    let hw' : q'.fst.west ≠ q'.snd.east :=
      west_ne_east_of_east_eq_west (q.rev.dst_ne_src_transpose (q.dst_ne_src_rev hq)) he'
    have hswap' : swapEastEqWest q' he' hw' = ⟨eastEqWestFstA q' he', eastEqWestSndA q' he' hw',
          rfl, isEmpty_eastEqWestFstA q' he' hw' hb', isEmpty_eastEqWestSndA q' he' hw' hb'⟩ := by
      simp only [swapEastEqWest, hb', ↓reduceDIte]
    rw [hswap']
    have hw'_q' : (eastEqWestFstA q' he').dst q'.fst.west = q'.fst.src q'.fst.west :=
      (eastEqWestFstA q' he').dst_apply_of_ne q'.fst.west_ne_east hw'
    refine EmptyRectPair.ext_endpoints (by simp [q', hq_def, eastEqWestFstA])
      (by simp [eastEqWestFstA, EmptyRectPair.src_eq, hq'_src_e])
      (by simp [eastEqWestFstA, EmptyRectPair.src_eq, hq'_src_m])
      (by simp [eastEqWestSndA, eastEqWestFstA, EmptyRectPair.src_eq, hq'_src_m, h1])
      (by simp [eastEqWestSndA, hw'_q', hq'_src_w])
  · have hq_def : q = ⟨eastEqWestFstB p hw₁e₂, eastEqWestSndB p hw₁e₂, rfl,
        isEmpty_eastEqWestFstB p h1 hw₁e₂ hb, isEmpty_eastEqWestSndB p h1 hw₁e₂ hb⟩ := by
      simp only [q, swapEastEqWest, hb, ↓reduceDIte]
    have hq3 : q.fst.west = q.snd.west := by rw [hq_def]; rfl
    rw [emptyPairInvolution_case3 hq hq3]; let q' := q.transpose
    have hq'_src_w : q'.fst.src q'.fst.west = p.fst.west := by simp [q', hq_def, eastEqWestFstB]
    have hq'_src_m : q'.fst.src q'.fst.east = p.snd.east := by simp [q', hq_def, eastEqWestFstB]
    have hq'_src_e : q'.fst.src q'.snd.east = p.fst.east := by
      simp [q', hq_def, eastEqWestSndB, eastEqWestFstB,
        Equiv.swap_apply_of_ne_of_ne p.fst.west_ne_east.symm hme₂]
    have hb' : q'.src q'.fst.east ∉ cyclicIoo (q'.src q'.fst.west) (q'.src q'.snd.east) := by
      rw [EmptyRectPair.src_eq, hq'_src_m, hq'_src_w, hq'_src_e]
      exact fun hin ↦ right_notMem_cyclicIoo _ _ (cyclicIoo_subset_left_of_mem_cyclicIoo hm hin)
    let he' : q'.fst.east = q'.snd.west := (transpose_east_eq_west_iff q).mpr hq3
    let hw' : q'.fst.west ≠ q'.snd.east :=
      west_ne_east_of_east_eq_west (q.dst_ne_src_transpose hq) he'
    have hswap' : swapEastEqWest q' he' hw' = ⟨eastEqWestFstB q' hw', eastEqWestSndB q' hw', rfl,
          isEmpty_eastEqWestFstB q' he' hw' hb', isEmpty_eastEqWestSndB q' he' hw' hb'⟩ := by
      simp only [swapEastEqWest, hb', ↓reduceDIte]
    rw [hswap']
    have he'_q' : (eastEqWestFstB q' hw').dst q'.fst.east = q'.fst.src q'.fst.east :=
      (eastEqWestFstB q' hw').dst_apply_of_ne q'.fst.west_ne_east.symm (he' ▸ q'.snd.west_ne_east)
    refine EmptyRectPair.ext_endpoints (by simp [q', hq_def, eastEqWestFstB])
      (by simp [eastEqWestFstB, EmptyRectPair.src_eq, hq'_src_w])
      (by simp [eastEqWestFstB, EmptyRectPair.src_eq, hq'_src_e])
      (by simp [eastEqWestSndB, eastEqWestFstB, EmptyRectPair.src_eq, hq'_src_e, h1])
      (by simp [eastEqWestSndB, he'_q', hq'_src_m])

/-- `emptyPairInvolution` is an involution on `EmptyRectPair n`. -/
theorem emptyPairInvolution_involutive {n : ℕ} :
    Function.Involutive (@emptyPairInvolution n) := by
  intro p; by_cases h : p.dst = p.src
  · rw [emptyPairInvolution_of_dst_eq_src h, emptyPairInvolution_of_dst_eq_src h]
  · by_cases h1 : p.fst.east = p.snd.west
    · exact emptyPairInvolution_involutive_east_eq_west p h h1
    · by_cases h2 : p.fst.west = p.snd.east
      · have hrev := emptyPairInvolution_involutive_east_eq_west p.rev
          (p.dst_ne_src_rev h) (by simp [h2])
        rw [emptyPairInvolution_rev, emptyPairInvolution_rev] at hrev
        simpa using congrArg EmptyRectPair.rev hrev
      · by_cases h3 : p.fst.west = p.snd.west
        · have htr := emptyPairInvolution_involutive_east_eq_west p.transpose
            (p.dst_ne_src_transpose h) ((transpose_east_eq_west_iff p).mpr h3)
          rw [emptyPairInvolution_transpose, emptyPairInvolution_transpose] at htr
          simpa using congrArg EmptyRectPair.transpose htr
        · by_cases h4 : p.fst.east = p.snd.east
          · have hrt := emptyPairInvolution_involutive_east_eq_west p.rev.transpose
              (p.rev.dst_ne_src_transpose (p.dst_ne_src_rev h))
              ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4]))
            rw [emptyPairInvolution_transpose, emptyPairInvolution_transpose,
              emptyPairInvolution_rev, emptyPairInvolution_rev] at hrt
            simpa using congrArg (EmptyRectPair.rev ∘ EmptyRectPair.transpose) hrt
          · rw [emptyPairInvolution_disjoint h h1 h2 h3 h4]
            let q := swapDisjoint p h3 h2 h1 h4
            have hq : q.dst ≠ q.src := by dsimp only [q]; rw [swapDisjoint_dst]; exact h
            rw [emptyPairInvolution_disjoint hq (Ne.symm h2) (Ne.symm h1) (Ne.symm h3) (Ne.symm h4)]
            apply EmptyRectPair.ext_endpoints <;> rfl

/-- Pointwise involutivity of `Combinatorics.Grid.emptyPairInvolution`. -/
@[simp, grind =] lemma emptyPairInvolution_apply_apply {n : ℕ} (p : EmptyRectPair n) :
    emptyPairInvolution (emptyPairInvolution p) = p := emptyPairInvolution_involutive p

/-- Self-inverse equivalence induced by `emptyPairInvolution` on `EmptyRectPair n`. -/
def emptyPairInvolutionEquiv (n : ℕ) : EmptyRectPair n ≃ EmptyRectPair n :=
  ⟨emptyPairInvolution, emptyPairInvolution, emptyPairInvolution_involutive,
    emptyPairInvolution_involutive⟩

/-- Definitional expansion of `Combinatorics.Grid.emptyPairInvolutionEquiv`. -/
lemma emptyPairInvolutionEquiv_def (n : ℕ) :
    emptyPairInvolutionEquiv n =
      ⟨emptyPairInvolution, emptyPairInvolution, emptyPairInvolution_involutive,
        emptyPairInvolution_involutive⟩ := rfl

/-- Forward application of `Combinatorics.Grid.emptyPairInvolutionEquiv`. -/
@[simp, grind =] lemma emptyPairInvolutionEquiv_apply {n : ℕ} (p : EmptyRectPair n) :
    emptyPairInvolutionEquiv n p = emptyPairInvolution p := rfl

/-- Inverse application of `Combinatorics.Grid.emptyPairInvolutionEquiv`. -/
@[simp, grind =] lemma emptyPairInvolutionEquiv_symm_apply {n : ℕ} (p : EmptyRectPair n) :
    (emptyPairInvolutionEquiv n).symm p = emptyPairInvolution p := rfl

/-- Fixed-point-freeness of `Combinatorics.Grid.emptyPairInvolution` in the case `p.fst.east =
p.snd.west` with `p.dst ≠ p.src`. -/
lemma emptyPairInvolution_ne_self_east_eq_west {n : ℕ} {p : EmptyRectPair n}
    (h : p.dst ≠ p.src) (h1 : p.fst.east = p.snd.west) : emptyPairInvolution p ≠ p := by
  rw [emptyPairInvolution_case1 h h1, swapEastEqWest]; split_ifs with hb <;> intro heq
  · exact p.snd.west_ne_east (h1.symm.trans (congrArg (fun r ↦ r.fst.east) heq).symm)
  · exact p.fst.west_ne_east ((congrArg (fun r ↦ r.snd.west) heq).trans h1.symm)

/-- Whenever `p.dst ≠ p.src`, `emptyPairInvolution p ≠ p`. -/
theorem emptyPairInvolution_ne_self {n : ℕ} {p : EmptyRectPair n} (h : p.dst ≠ p.src) :
    emptyPairInvolution p ≠ p := by
  by_cases h1 : p.fst.east = p.snd.west
  · exact emptyPairInvolution_ne_self_east_eq_west h h1
  · by_cases h2 : p.fst.west = p.snd.east
    · exact fun heq ↦ emptyPairInvolution_ne_self_east_eq_west (p.dst_ne_src_rev h)
        (by simp [h2]) (by rw [emptyPairInvolution_rev, heq])
    · by_cases h3 : p.fst.west = p.snd.west
      · exact fun heq ↦ emptyPairInvolution_ne_self_east_eq_west (p.dst_ne_src_transpose h)
          ((transpose_east_eq_west_iff p).mpr h3) (by rw [emptyPairInvolution_transpose, heq])
      · by_cases h4 : p.fst.east = p.snd.east
        · exact fun heq ↦ emptyPairInvolution_ne_self_east_eq_west
            (p.rev.dst_ne_src_transpose (p.dst_ne_src_rev h))
            ((transpose_east_eq_west_iff p.rev).mpr (by simp [h4]))
            (by rw [emptyPairInvolution_transpose, emptyPairInvolution_rev, heq])
        · rw [emptyPairInvolution_disjoint h h1 h2 h3 h4]
          exact fun heq ↦ h3 (congrArg (fun r ↦ r.fst.west) heq).symm

/-- Involution cancellation of sums over `emptyRectPairsBetween x z` whenever `z ≠ x`. -/
theorem sum_emptyRectPairsBetween_eq_zero_of_ne {n : ℕ} {M : Type*} [AddCommMonoid M]
    {x z : Equiv.Perm (Fin n)} (hz : z ≠ x) {f : EmptyRectPair n → M}
    (hadd : ∀ p ∈ emptyRectPairsBetween x z, f p + f (emptyPairInvolution p) = 0) :
    ∑ p ∈ emptyRectPairsBetween x z, f p = 0 := by
  refine Finset.sum_involution (fun p _ ↦ emptyPairInvolution p)
    (fun p hp ↦ hadd p hp) (fun p hp _ ↦ ?_) (fun p hp ↦ ?_)
    (fun p _ ↦ emptyPairInvolution_apply_apply p)
  · rw [mem_emptyRectPairsBetween] at hp; exact emptyPairInvolution_ne_self (by rwa [hp.1, hp.2])
  · rw [mem_emptyRectPairsBetween] at hp ⊢
    rw [emptyPairInvolution_src, emptyPairInvolution_dst]; exact hp

/-- Active non-vacuity witness on the $3 \times 3$ discrete torus: `EmptyRectPair 3` is nontrivial
and contains a non-loop pair `p` (`p.dst ≠ p.src`) moved by `emptyPairInvolution`. -/
lemma exists_emptyPairInvolution_ne_self :
    Nontrivial (EmptyRectPair 3) ∧
      ∃ p : EmptyRectPair 3, p.dst ≠ p.src ∧ emptyPairInvolution p ≠ p := by
  let r₁ : ToroidalRect 3 := ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 1) (by decide)
  let r₂ : ToroidalRect 3 := ToroidalRect.mkOfEndpoints r₁.dst (w := 1) (e := 2) (by decide)
  let p : EmptyRectPair 3 := ⟨r₁, r₂, rfl, by simp only [ToroidalRect.isEmpty_iff]; decide,
    by simp only [ToroidalRect.isEmpty_iff]; decide⟩
  have hne : p.dst ≠ p.src := by simp only [EmptyRectPair.dst_eq, EmptyRectPair.src_eq]; decide
  exact ⟨⟨⟨p, emptyPairInvolution p, (emptyPairInvolution_ne_self hne).symm⟩⟩, p, hne,
    emptyPairInvolution_ne_self hne⟩

end Combinatorics.Grid
end EmptyPairInvolution
