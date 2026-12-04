module

public import PaperLib.Combinatorics.LatinSquare.RoutedSameCoset

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Intra-Coset Cross-Symbol-Coset Prolonged Swap Routing

This module establishes intra-coset cross-symbol-coset column-swap routing (`r_a.1 = r_b.1`,
`a.1 ≠ b.1`) on `G = ZMod m × (Fin D → ZMod 2)` inside `(G ⊕ Fin t) × (G ⊕ Fin t)`:

- **Decoupled shifted alternating-coset chain gadget (`LatinSquare.exists_shiftedChain_gadget`)**:
  for an odd prime `m` under the sharp counting threshold
  `(3 * m + 20) * B + 14 * S_snd.card + (2 * m + 8) * k + 5 < 2 ^ D`, whenever `r_a.1 = r_b.1`,
  `r_a ≠ r_b`, `a.1 ≠ b.1`, and `r_a, r_b ∉ badRows`, a `4`-swap second-coordinate-shifting bridge
  through `R₃ = (r_a.1 + d_half, r_a.2 + w₁)` and `R₂ = (r_a.1 + δ, r_a.2 + u)` combined with the
  `(m - 1)`-swap alternating-coset chain tail (`LatinSquare.exists_chainTail_colSwap`) yields an
  `(m + 3)`-swap exchange of `(a.1, y)` and `(b.1, y)` between `r_a` and `r_b` sparing all four
  endpoint cells needed for same-symbol-coset completion.
- **Full intra-coset cross-symbol-coset routing (`LatinSquare.routedDiffSymSwapBoundOf`,
  `LatinSquare.routedDiffSymSwapBound`, `LatinSquare.exists_routed_sameRowDiffSym`)**: combining
  the `(m + 3)`-swap gadget with two sequential calls to a same-symbol-coset router of length at
  most `sameBound` gives a total swap budget `routedDiffSymSwapBoundOf m sameBound =
  m + 3 + 2 * sameBound`; specializing `sameBound = 24` via
  `LatinSquare.exists_routed_sameRowSameSym` under the sufficient numeric budget `11 ≤ D`,
  `24 * S_snd.card ≤ 2 ^ D`, and `(1000 * m + 600) * (B + k + 1) + 40000 ≤ 2 ^ D` yields at most
  `routedDiffSymSwapBound m = m + 51` swaps.

## Main declarations

- `LatinSquare.routedDiffSymSwapBoundOf`: parameterized swap-count budget `m + 3 + 2 * sameBound`.
- `LatinSquare.routedDiffSymSwapBound`, `LatinSquare.routedDiffSymSwapBound_eq`,
  `LatinSquare.routedDiffSymSwapBound_eq_of`: specialized swap-count budget `m + 51`
  (`sameBound = 24`).
- `LatinSquare.exists_shiftedChain_gadget`: decoupled `(m + 3)`-swap shifted alternating-coset
  chain gadget under the sharp counting threshold.
- `LatinSquare.exists_routed_sameRowDiffSym`: specialized intra-coset cross-symbol-coset router
  (`≤ m + 51` swaps).
-/

public section

namespace LatinSquare

/-- Parameterized swap-length upper bound `m + 3 + 2 * sameBound` for an intra-coset
cross-symbol-coset exchange built from the `(m + 3)`-swap shifted-chain gadget and two calls to
an intra-coset same-symbol-coset router of length at most `sameBound`. -/
@[expose]
def routedDiffSymSwapBoundOf (m sameBound : ℕ) : ℕ := m + 3 + 2 * sameBound

/-- Swap-length upper bound `m + 51 = routedDiffSymSwapBoundOf m 24` for an intra-coset
cross-symbol-coset exchange on `(ZMod m × (Fin D → ZMod 2)) ⊕ Fin t`. -/
@[expose]
def routedDiffSymSwapBound (m : ℕ) : ℕ := m + 51

/-- Definitional unfolding of `LatinSquare.routedDiffSymSwapBound`. -/
lemma routedDiffSymSwapBound_eq (m : ℕ) : routedDiffSymSwapBound m = m + 51 := rfl

/-- `routedDiffSymSwapBound m` is the `sameBound = 24` specialization of
`routedDiffSymSwapBoundOf`. -/
lemma routedDiffSymSwapBound_eq_of (m : ℕ) :
    routedDiffSymSwapBound m = routedDiffSymSwapBoundOf m 24 := by
  change m + 51 = m + 3 + 2 * 24
  omega

section SameRowDiffSym

private lemma card_filter_exists_fin_le {Ω : Type*} [Fintype Ω] (n : ℕ)
    (P : Fin n → Ω → Prop) [∀ j, DecidablePred (P j)]
    [DecidablePred (fun ω ↦ ∃ j : Fin n, P j ω)] {M : ℕ}
    (hP : ∀ j : Fin n, (Finset.univ.filter (P j)).card ≤ M) :
    (Finset.univ.filter (fun ω ↦ ∃ j : Fin n, P j ω)).card ≤ n * M := by
  classical
  rw [Finset.filter_congr_decidable]
  have hsub : Finset.univ.filter (fun ω ↦ ∃ j : Fin n, P j ω) ⊆
      Finset.univ.biUnion (fun j : Fin n ↦ Finset.univ.filter (P j)) := fun ω hω ↦ by
    rcases (Finset.mem_filter.mp hω).2 with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hj⟩⟩
  calc (Finset.univ.filter (fun ω ↦ ∃ j : Fin n, P j ω)).card
      ≤ (Finset.univ.biUnion (fun j : Fin n ↦ Finset.univ.filter (P j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j : Fin n, (Finset.univ.filter (P j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin n, M := Finset.sum_le_sum fun j _ ↦ by
        rw [Finset.filter_congr_decidable Finset.univ (P j)]; exact hP j
    _ = n * M := by simp

private lemma half_add_half_zmod {m : ℕ} (hodd : Odd m) :
    (((m + 1) / 2 : ℕ) : ZMod m) + (((m + 1) / 2 : ℕ) : ZMod m) = 1 := by
  rcases hodd with ⟨q, hq⟩
  have hnat : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
  rw [← Nat.cast_add, hnat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private def bridgeCellList {m D : ℕ}
    (r_a a b : ZMod m × (Fin D → ZMod 2)) (y w₁ u : Fin D → ZMod 2) :
    List ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))) :=
  let δ : ZMod m := b.1 - a.1
  let dh : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m) * δ
  let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
  let s_b : ZMod m × (Fin D → ZMod 2) := (b.1, y)
  let R_3 : ZMod m × (Fin D → ZMod 2) := (r_a.1 + dh, r_a.2 + w₁)
  let R_2 : ZMod m × (Fin D → ZMod 2) := (r_a.1 + δ, r_a.2 + u)
  let C_1 := s_a - r_a
  let C_2 := s_b - R_3
  let C_3 := s_a - R_3
  let C_4 := s_b - R_2
  [(r_a, C_1), (R_3, C_1), (r_a, C_2), (R_3, C_2),
   (R_3, C_3), (R_2, C_3), (R_3, C_4), (R_2, C_4)]

private def shiftedChainPart1 {m D : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2)))
    (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (y w₁ u : Fin D → ZMod 2) : Prop :=
  let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
  let s_b : ZMod m × (Fin D → ZMod 2) := (b.1, y)
  (y ≠ a.2 ∧ y ≠ b.2 ∧ u ≠ 0 ∧ u ≠ w₁ ∧ w₁ ≠ r_a.2 + r_b.2) ∧
  (s_a ∉ badSyms ∧ s_b ∉ badSyms ∧ s_a - r_b ∉ badCols ∧ s_b - r_a ∉ badCols ∧
    (r_b, s_a - r_b) ∉ exclG ∧ (s_a - r_b).2 - φ₂ r_b.2 ∉ S_snd ∧
    (r_a, s_b - r_a) ∉ exclG ∧ (s_b - r_a).2 - φ₂ r_a.2 ∉ S_snd)

private def shiftedChainPart2 {m D : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (y w₁ u : Fin D → ZMod 2) : Prop :=
  let δ : ZMod m := b.1 - a.1
  let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
  let R_2 : ZMod m × (Fin D → ZMod 2) := (r_a.1 + δ, r_a.2 + u)
  let r_av : ZMod m × (Fin D → ZMod 2) := (r_a.1, r_a.2 + u)
  let c_ev := (s_a - r_av).2
  let c_od := (s_a - r_av).2 + (r_b.2 - r_av.2)
  (∀ rc ∈ bridgeCellList r_a a b y w₁ u, rc ∉ exclG ∧ rc.2.2 - φ₂ rc.1.2 ∉ S_snd) ∧
  (c_ev - φ₂ r_b.2 ∉ S_snd ∧ c_od - φ₂ r_b.2 ∉ S_snd ∧
    c_ev - φ₂ R_2.2 ∉ S_snd ∧ c_od - φ₂ R_2.2 ∉ S_snd)

private def shiftedChainPart3 {m D t : ℕ}
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (y w₁ u : Fin D → ZMod 2) : Prop :=
  let δ : ZMod m := b.1 - a.1
  let dh : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m) * δ
  let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
  let s_b : ZMod m × (Fin D → ZMod 2) := (b.1, y)
  let R_3 : ZMod m × (Fin D → ZMod 2) := (r_a.1 + dh, r_a.2 + w₁)
  let R_2 : ZMod m × (Fin D → ZMod 2) := (r_a.1 + δ, r_a.2 + u)
  let r_av : ZMod m × (Fin D → ZMod 2) := (r_a.1, r_a.2 + u)
  let u_1 : ZMod m × (Fin D → ZMod 2) := (a.1 + dh, y + w₁)
  let u_2 : ZMod m × (Fin D → ZMod 2) := (a.1 + dh, y + w₁ + u)
  let C_1 := s_a - r_a
  let C_2 := s_b - R_3
  let C_3 := s_a - R_3
  let C_4 := s_b - R_2
  (Sum.inl u_1 ∉ A (Sum.inl r_a) (Sum.inl C_1) ∧
    Sum.inl s_a ∉ A (Sum.inl R_3) (Sum.inl C_1) ∧
    Sum.inl s_b ∉ A (Sum.inl r_a) (Sum.inl C_2) ∧
    Sum.inl u_1 ∉ A (Sum.inl R_3) (Sum.inl C_2) ∧
    Sum.inl u_2 ∉ A (Sum.inl R_3) (Sum.inl C_3) ∧
    Sum.inl s_a ∉ A (Sum.inl R_2) (Sum.inl C_3) ∧
    Sum.inl s_b ∉ A (Sum.inl R_3) (Sum.inl C_4) ∧
    Sum.inl u_2 ∉ A (Sum.inl R_2) (Sum.inl C_4)) ∧
  ∀ j : Fin m, 1 ≤ j.val →
    (r_b, chainCol r_av r_b s_a s_b j) ∉ exclG ∧
    (R_2, chainCol r_av r_b s_a s_b j) ∉ exclG ∧
    Sum.inl (R_2 + chainCol r_av r_b s_a s_b j) ∉
      A (Sum.inl r_b) (Sum.inl (chainCol r_av r_b s_a s_b j)) ∧
    Sum.inl (r_b + chainCol r_av r_b s_a s_b j) ∉
      A (Sum.inl R_2) (Sum.inl (chainCol r_av r_b s_a s_b j))

private def shiftedChainComb {m D t : ℕ}
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    (exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))))
    (badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2)))
    (A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))
    (r_a r_b a b : ZMod m × (Fin D → ZMod 2)) (y w₁ u : Fin D → ZMod 2) : Prop :=
  shiftedChainPart1 φ₂ S_snd exclG badCols badSyms r_a r_b a b y w₁ u ∧
  shiftedChainPart2 φ₂ S_snd exclG r_a r_b a b y w₁ u ∧
  shiftedChainPart3 exclG A r_a r_b a b y w₁ u

private lemma exists_sw_of_shiftedChainComb {m D t : ℕ} [NeZero m]
    (hm : Nat.Prime m) (hodd : Odd m)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)}
    {S_snd : Finset (Fin D → ZMod 2)}
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hs_fst : a.1 ≠ b.1) (hr_ne : r_a ≠ r_b)
    {y w₁ u : Fin D → ZMod 2}
    (hcomb : shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b y w₁ u) :
    let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
    let s_b : ZMod m × (Fin D → ZMod 2) := (b.1, y)
    let prot4 : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))) :=
      {(r_a, a - r_a), (r_b, s_a - r_b), (r_a, s_b - r_a), (r_b, b - r_b)}
    ∃ sw, sw.length ≤ m + 3 ∧
      ValidColSwapList M A (allowed \ prot4.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2)))
        (Sum.inl r_a) (Sum.inl r_b) (Sum.inl s_a) (Sum.inl s_b) sw := by
  classical
  have : Fact (Nat.Prime m) := ⟨hm⟩
  intro s_a s_b prot4
  let δ : ZMod m := b.1 - a.1
  let dh : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m) * δ
  let R_3 : ZMod m × (Fin D → ZMod 2) := (r_a.1 + dh, r_a.2 + w₁)
  let R_2 : ZMod m × (Fin D → ZMod 2) := (r_a.1 + δ, r_a.2 + u)
  let r_av : ZMod m × (Fin D → ZMod 2) := (r_a.1, r_a.2 + u)
  let u_1 : ZMod m × (Fin D → ZMod 2) := (a.1 + dh, y + w₁)
  let u_2 : ZMod m × (Fin D → ZMod 2) := (a.1 + dh, y + w₁ + u)
  let C_1 := s_a - r_a
  let C_2 := s_b - R_3
  let C_3 := s_a - R_3
  let C_4 := s_b - R_2
  obtain ⟨⟨⟨hya, hyb, hu0, huw1, hw1_sum⟩, _⟩, ⟨hbr_cl, ⟨hse_b, hso_b, hse_2, hso_2⟩⟩,
    ⟨hav1, hav2, hav3, hav4, hav5, hav6, hav7, hav8⟩, htail⟩ := hcomb
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hs_fst.symm
  have hdh_sum : dh + dh = δ := by
    dsimp only [dh]
    rw [← add_mul, half_add_half_zmod hodd, one_mul]
  have hdh_ne0 : dh ≠ 0 := fun h ↦ hδ (by rw [← hdh_sum, h, zero_add])
  have hdh_neδ : dh ≠ δ := fun h ↦ hdh_ne0 (add_left_cancel (by rw [hdh_sum, ← h, add_zero]))
  have hR3_ra : R_3.1 ≠ r_a.1 := fun h ↦
    hdh_ne0 (add_left_cancel (h.trans (add_zero r_a.1).symm))
  have hR2_ra : R_2.1 ≠ r_a.1 := fun h ↦
    hδ (add_left_cancel (h.trans (add_zero r_a.1).symm))
  have hR3_R2 : R_3.1 ≠ R_2.1 := fun h ↦ hdh_neδ (add_left_cancel h)
  have hC1_fst : C_1.1 = a.1 - r_a.1 := rfl
  have hC2_fst : C_2.1 = a.1 - r_a.1 + dh := by
    change b.1 - (r_a.1 + dh) = a.1 - r_a.1 + dh
    have : b.1 = a.1 + (dh + dh) := by rw [hdh_sum]; dsimp [δ]; ring
    rw [this]; ring
  have hC3_fst : C_3.1 = a.1 - r_a.1 - dh := by change a.1 - (r_a.1 + dh) = _; ring
  have hC4_fst : C_4.1 = a.1 - r_a.1 := by change b.1 - (r_a.1 + (b.1 - a.1)) = _; ring
  have hC12 : C_1 ≠ C_2 := fun h ↦ hdh_ne0 (add_left_cancel (by
    have := congrArg Prod.fst h
    rw [hC1_fst, hC2_fst] at this
    exact this.symm.trans (add_zero _).symm))
  have hC13 : C_1 ≠ C_3 := fun h ↦ hdh_ne0 (by
    have := congrArg Prod.fst h
    rw [hC1_fst, hC3_fst] at this
    calc dh = (a.1 - r_a.1) - (a.1 - r_a.1 - dh) := by ring
      _ = 0 := by rw [← this, sub_self])
  have hC14 : C_1 ≠ C_4 := fun h ↦ by
    have h2 : y - r_a.2 = y - (r_a.2 + u) := congrArg Prod.snd h
    rw [elemTwo_sub_eq_add, elemTwo_sub_eq_add] at h2
    have h3 : r_a.2 + 0 = r_a.2 + u := add_left_cancel (by rwa [add_zero])
    exact hu0 (add_left_cancel h3).symm
  have hC23 : C_2 ≠ C_3 := fun h ↦ hδ (by
    have := congrArg Prod.fst h
    rw [hC2_fst, hC3_fst] at this
    rw [← hdh_sum]
    calc dh + dh = (a.1 - r_a.1 + dh) - (a.1 - r_a.1 - dh) := by ring
      _ = 0 := by rw [this, sub_self])
  have hC24 : C_2 ≠ C_4 := fun h ↦ hdh_ne0 (add_left_cancel (by
    have := congrArg Prod.fst h
    rw [hC2_fst, hC4_fst] at this
    exact this.trans (add_zero _).symm))
  have hC34 : C_3 ≠ C_4 := fun h ↦ hdh_ne0 (by
    have := congrArg Prod.fst h
    rw [hC3_fst, hC4_fst] at this
    calc dh = (a.1 - r_a.1) - (a.1 - r_a.1 - dh) := by ring
      _ = 0 := by rw [this, sub_self])
  let prot4S : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    prot4.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  let allowP := allowed \ prot4S
  have hbr_not_prot : ∀ rc ∈ bridgeCellList r_a a b y w₁ u, rc ∉ prot4 := by
    intro rc hrc hmp
    dsimp only [bridgeCellList] at hrc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
    simp only [prot4, Finset.mem_insert, Finset.mem_singleton] at hmp
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hmp with h | h | h | h
      · exact hya (congrArg Prod.snd (sub_left_injective (Prod.mk.inj h).2))
      · exact hr_ne (Prod.mk.inj h).1
      · have hf : s_a.1 = s_b.1 := congrArg Prod.fst (sub_left_injective (Prod.mk.inj h).2)
        exact hs_fst hf
      · exact hr_ne (Prod.mk.inj h).1
    · rcases hmp with h | h | h | h <;>
        first
        | exact hR3_ra (congrArg Prod.fst (Prod.mk.inj h).1)
        | exact hR3_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm)
    · rcases hmp with h | h | h | h
      · have hc := congrArg Prod.fst (Prod.mk.inj h).2
        rw [hC2_fst] at hc
        exact hdh_ne0 (add_left_cancel (hc.trans (add_zero _).symm))
      · exact hr_ne (Prod.mk.inj h).1
      · have hc := congrArg Prod.fst (Prod.mk.inj h).2
        rw [hC2_fst] at hc
        exact hdh_neδ (add_left_cancel (hc.trans (by dsimp [δ]; ring)))
      · exact hr_ne (Prod.mk.inj h).1
    · rcases hmp with h | h | h | h <;>
        first
        | exact hR3_ra (congrArg Prod.fst (Prod.mk.inj h).1)
        | exact hR3_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm)
    · rcases hmp with h | h | h | h <;>
        first
        | exact hR3_ra (congrArg Prod.fst (Prod.mk.inj h).1)
        | exact hR3_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm)
    · rcases hmp with h | h | h | h <;>
        first
        | exact hR2_ra (congrArg Prod.fst (Prod.mk.inj h).1)
        | exact hR2_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm)
    · rcases hmp with h | h | h | h <;>
        first
        | exact hR3_ra (congrArg Prod.fst (Prod.mk.inj h).1)
        | exact hR3_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm)
    · rcases hmp with h | h | h | h <;>
        first
        | exact hR2_ra (congrArg Prod.fst (Prod.mk.inj h).1)
        | exact hR2_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm)
  have hcl_br : ∀ rc ∈ bridgeCellList r_a a b y w₁ u, IsCleanAddCell M allowP rc.1 rc.2 := by
    intro rc hrc
    have hc := hclean rc.1 rc.2 (hbr_cl rc hrc).1 (hbr_cl rc hrc).2
    refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm ↦ hbr_not_prot rc hrc ?_⟩, hc.2⟩
    rcases Finset.mem_image.mp hm with ⟨rc', hrc', heq⟩
    have : rc = rc' :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
    rwa [this]
  have htail_not_prot : ∀ j : Fin m, 1 ≤ j.val →
      (r_b, chainCol r_av r_b s_a s_b j) ∉ prot4 ∧
      (R_2, chainCol r_av r_b s_a s_b j) ∉ prot4 := by
    intro j hj1
    refine ⟨fun hmp ↦ ?_, fun hmp ↦ ?_⟩
    · simp only [prot4, Finset.mem_insert, Finset.mem_singleton] at hmp
      rcases hmp with h | h | h | h
      · exact hr_ne.symm (Prod.mk.inj h).1
      · have hc1 : (chainCol r_av r_b s_a s_b j).1 = (s_a - r_b).1 :=
          congrArg Prod.fst (Prod.mk.inj h).2
        have hmul0 : (j.val : ZMod m) * δ = 0 := by
          have : (a.1 - r_a.1) + (j.val : ZMod m) * δ = a.1 - r_a.1 := by
            simpa [chainCol_def, s_a, s_b, r_av, δ, ← hr_fst] using hc1
          exact add_left_cancel (this.trans (add_zero _).symm)
        have hjz : (j.val : ZMod m) = 0 := (mul_eq_zero.mp hmul0).resolve_right hδ
        have hjv := congrArg ZMod.val hjz
        simp only [ZMod.val_natCast_of_lt j.isLt, ZMod.val_zero] at hjv
        omega
      · exact hr_ne.symm (Prod.mk.inj h).1
      · have hc1 : (chainCol r_av r_b s_a s_b j).1 = (b - r_b).1 :=
          congrArg Prod.fst (Prod.mk.inj h).2
        have hmul1 : (j.val : ZMod m) * δ = 1 * δ := by
          have hlhs : (a.1 - r_a.1) + (j.val : ZMod m) * δ = b.1 - r_a.1 := by
            simpa [chainCol_def, s_a, s_b, r_av, δ, ← hr_fst] using hc1
          apply add_left_cancel (a := a.1 - r_a.1)
          rw [hlhs]; dsimp [δ]; ring
        have hj1_z : (j.val : ZMod m) = ((1 : ℕ) : ZMod m) := by
          simpa using mul_right_cancel₀ hδ hmul1
        have hm3 : 1 < m := hm.one_lt
        have hj_eq1 : j.val = 1 := by
          have hv := congrArg ZMod.val hj1_z
          simpa only [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt hm3] using hv
        have hc2 : (chainCol r_av r_b s_a s_b j).2 = (b - r_b).2 :=
          congrArg Prod.snd (Prod.mk.inj h).2
        have hjodd : j.val % 2 = 1 := by rw [hj_eq1]
        rw [chainCol_def] at hc2
        dsimp only [s_a, r_av] at hc2
        simp only [hjodd, ↓reduceIte, Prod.snd_sub, elemTwo_sub_eq_add] at hc2
        have hy_eq : y + r_b.2 = b.2 + r_b.2 := by
          calc y + r_b.2
              = y + (r_a.2 + u) + (r_b.2 + (r_a.2 + u)) := by
                calc y + r_b.2 = y + r_b.2 + ((r_a.2 + u) + (r_a.2 + u)) := by
                      rw [elemTwo_add_self, add_zero]
                  _ = y + (r_a.2 + u) + (r_b.2 + (r_a.2 + u)) := by abel
            _ = b.2 + r_b.2 := hc2
        exact hyb (add_right_cancel hy_eq)
    · simp only [prot4, Finset.mem_insert, Finset.mem_singleton] at hmp
      rcases hmp with h | h | h | h <;>
        first
        | exact hR2_ra (congrArg Prod.fst (Prod.mk.inj h).1)
        | exact hR2_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm)
  have hbr_disj_tail : ∀ rc ∈ bridgeCellList r_a a b y w₁ u, ∀ j : Fin m, 1 ≤ j.val →
      rc ≠ (r_b, chainCol r_av r_b s_a s_b j) ∧ rc ≠ (R_2, chainCol r_av r_b s_a s_b j) := by
    intro rc hrc j hj1
    dsimp only [bridgeCellList] at hrc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
    have hR3_rb : R_3 ≠ r_b := fun h ↦ hR3_ra ((congrArg Prod.fst h).trans hr_fst.symm)
    have hR3_R2' : R_3 ≠ R_2 := fun h ↦ hR3_R2 (congrArg Prod.fst h)
    have hra_R2 : r_a ≠ R_2 := fun h ↦ hR2_ra (congrArg Prod.fst h).symm
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun h ↦ hr_ne (Prod.mk.inj h).1, fun h ↦ hra_R2 (Prod.mk.inj h).1⟩
    · exact ⟨fun h ↦ hR3_rb (Prod.mk.inj h).1, fun h ↦ hR3_R2' (Prod.mk.inj h).1⟩
    · exact ⟨fun h ↦ hr_ne (Prod.mk.inj h).1, fun h ↦ hra_R2 (Prod.mk.inj h).1⟩
    · exact ⟨fun h ↦ hR3_rb (Prod.mk.inj h).1, fun h ↦ hR3_R2' (Prod.mk.inj h).1⟩
    · exact ⟨fun h ↦ hR3_rb (Prod.mk.inj h).1, fun h ↦ hR3_R2' (Prod.mk.inj h).1⟩
    · refine ⟨fun h ↦ hR2_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm), fun h ↦ ?_⟩
      have hc2 : C_3.2 = (chainCol r_av r_b s_a s_b j).2 := congrArg Prod.snd (Prod.mk.inj h).2
      rw [chainCol_def] at hc2
      dsimp only [C_3, s_a, R_3, r_av] at hc2
      split_ifs at hc2 with hjodd
      · simp only [Prod.snd_sub, elemTwo_sub_eq_add] at hc2
        have hrhs : y + (r_a.2 + u) + (r_b.2 + (r_a.2 + u)) = y + r_b.2 := by
          calc y + (r_a.2 + u) + (r_b.2 + (r_a.2 + u))
              = y + r_b.2 + ((r_a.2 + u) + (r_a.2 + u)) := by abel
            _ = y + r_b.2 := by rw [elemTwo_add_self, add_zero]
        rw [hrhs] at hc2
        have : r_a.2 + w₁ = r_b.2 := add_left_cancel hc2
        apply hw1_sum
        calc w₁ = r_a.2 + (r_a.2 + w₁) := (elemTwo_add_cancel_left w₁ r_a.2).symm
          _ = r_a.2 + r_b.2 := by rw [this]
      · simp only [Prod.snd_sub, elemTwo_sub_eq_add] at hc2
        exact huw1 (add_left_cancel (add_left_cancel hc2)).symm
    · exact ⟨fun h ↦ hR3_rb (Prod.mk.inj h).1, fun h ↦ hR3_R2' (Prod.mk.inj h).1⟩
    · refine ⟨fun h ↦ hR2_ra ((congrArg Prod.fst (Prod.mk.inj h).1).trans hr_fst.symm), fun h ↦ ?_⟩
      have hc1 : C_4.1 = (chainCol r_av r_b s_a s_b j).1 := congrArg Prod.fst (Prod.mk.inj h).2
      rw [hC4_fst] at hc1
      have hmul0 : (j.val : ZMod m) * δ = 0 := by
        have : a.1 - r_a.1 = (a.1 - r_a.1) + (j.val : ZMod m) * δ := by
          simpa [chainCol_def, s_a, s_b, r_av, δ] using hc1
        exact add_left_cancel (this.symm.trans (add_zero _).symm)
      have hjz : (j.val : ZMod m) = 0 := (mul_eq_zero.mp hmul0).resolve_right hδ
      have hjv := congrArg ZMod.val hjz
      simp only [ZMod.val_natCast_of_lt j.isLt, ZMod.val_zero] at hjv
      omega
  let bridgeAllow : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    (bridgeCellList r_a a b y w₁ u).toFinset.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  have hbr_sub : bridgeAllow ⊆ allowP := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨rc, hrc, rfl⟩
    exact (hcl_br rc (List.mem_toFinset.mp hrc)).1
  have mk_br : ∀ r c, (r, c) ∈ bridgeCellList r_a a b y w₁ u →
      (Sum.inl r, Sum.inl c) ∈ bridgeAllow ∧ M (Sum.inl r) (Sum.inl c) = Sum.inl (r + c) := by
    intro r c hm
    exact ⟨Finset.mem_image.mpr ⟨(r, c), List.mem_toFinset.mpr hm, rfl⟩, (hcl_br (r, c) hm).2⟩
  have hadd_R3_C1 : R_3 + C_1 = u_1 := Prod.ext
    (by change (r_a.1 + dh) + (a.1 - r_a.1) = a.1 + dh; ring)
    (by
      change (r_a.2 + w₁) + (y - r_a.2) = y + w₁
      rw [elemTwo_sub_eq_add]
      calc (r_a.2 + w₁) + (y + r_a.2) = (r_a.2 + r_a.2) + (y + w₁) := by abel
        _ = y + w₁ := by rw [elemTwo_add_self, zero_add])
  have hadd_ra_C2 : r_a + C_2 = u_1 := Prod.ext
    (by rw [Prod.fst_add, hC2_fst]; ring)
    (by
      change r_a.2 + (y - (r_a.2 + w₁)) = y + w₁
      rw [elemTwo_sub_eq_add]
      calc r_a.2 + (y + (r_a.2 + w₁)) = (r_a.2 + r_a.2) + (y + w₁) := by abel
        _ = y + w₁ := by rw [elemTwo_add_self, zero_add])
  have hadd_R2_C3 : R_2 + C_3 = u_2 := Prod.ext
    (by change (r_a.1 + δ) + (a.1 - (r_a.1 + dh)) = a.1 + dh; rw [← hdh_sum]; ring)
    (by
      change (r_a.2 + u) + (y - (r_a.2 + w₁)) = y + w₁ + u
      rw [elemTwo_sub_eq_add]
      calc (r_a.2 + u) + (y + (r_a.2 + w₁)) = (r_a.2 + r_a.2) + (y + w₁ + u) := by abel
        _ = y + w₁ + u := by rw [elemTwo_add_self, zero_add])
  have hadd_R3_C4 : R_3 + C_4 = u_2 := Prod.ext
    (by rw [Prod.fst_add, hC4_fst]; change (r_a.1 + dh) + (a.1 - r_a.1) = a.1 + dh; ring)
    (by
      change (r_a.2 + w₁) + (y - (r_a.2 + u)) = y + w₁ + u
      rw [elemTwo_sub_eq_add]
      calc (r_a.2 + w₁) + (y + (r_a.2 + u)) = (r_a.2 + r_a.2) + (y + w₁ + u) := by abel
        _ = y + w₁ + u := by rw [elemTwo_add_self, zero_add])
  let αS := (ZMod m × (Fin D → ZMod 2)) ⊕ Fin t
  let sw1 : List (αS × αS × αS) := [(Sum.inl C_1, Sum.inl r_a, Sum.inl R_3)]
  let sw2 : List (αS × αS × αS) := [(Sum.inl C_2, Sum.inl r_a, Sum.inl R_3)]
  let sw3 : List (αS × αS × αS) := [(Sum.inl C_3, Sum.inl R_3, Sum.inl R_2)]
  let sw4 : List (αS × αS × αS) := [(Sum.inl C_4, Sum.inl R_3, Sum.inl R_2)]
  have hbl_eq : bridgeCellList r_a a b y w₁ u =
      [(r_a, C_1), (R_3, C_1), (r_a, C_2), (R_3, C_2),
       (R_3, C_3), (R_2, C_3), (R_3, C_4), (R_2, C_4)] := rfl
  have hm_b1 := mk_br r_a C_1 (by rw [hbl_eq]; simp)
  have hm_b2 := mk_br R_3 C_1 (by rw [hbl_eq]; simp)
  have hm_b3 := mk_br r_a C_2 (by rw [hbl_eq]; simp)
  have hm_b4 := mk_br R_3 C_2 (by rw [hbl_eq]; simp)
  have hm_b5 := mk_br R_3 C_3 (by rw [hbl_eq]; simp)
  have hm_b6 := mk_br R_2 C_3 (by rw [hbl_eq]; simp)
  have hm_b7 := mk_br R_3 C_4 (by rw [hbl_eq]; simp)
  have hm_b8 := mk_br R_2 C_4 (by rw [hbl_eq]; simp)
  have hv1 : ValidColSwapList M A bridgeAllow
      (Sum.inl r_a) (Sum.inl R_3) (Sum.inl s_a) (Sum.inl u_1) sw1 :=
    ValidColSwapList.single hm_b1.1 hm_b2.1
      (hm_b1.2.trans (congrArg Sum.inl (add_sub_cancel r_a s_a)))
      (hm_b2.2.trans (congrArg Sum.inl hadd_R3_C1)) hav1 hav2
  have hnot_1_2a : (Sum.inl r_a, Sum.inl C_2) ∉ colSwapCells sw1 := by
    simp [sw1, Prod.ext_iff, hC12.symm]
  have hnot_1_2b : (Sum.inl R_3, Sum.inl C_2) ∉ colSwapCells sw1 := by
    simp [sw1, Prod.ext_iff, hC12.symm]
  have hv2 : ValidColSwapList (applyColSwaps M sw1) A (bridgeAllow \ colSwapCells sw1)
      (Sum.inl r_a) (Sum.inl R_3) (Sum.inl u_1) (Sum.inl s_b) sw2 :=
    ValidColSwapList.single
      (Finset.mem_sdiff.mpr ⟨hm_b3.1, hnot_1_2a⟩)
      (Finset.mem_sdiff.mpr ⟨hm_b4.1, hnot_1_2b⟩)
      ((applyColSwaps_eq_of_notMem M sw1 hnot_1_2a).trans
        (hm_b3.2.trans (congrArg Sum.inl hadd_ra_C2)))
      ((applyColSwaps_eq_of_notMem M sw1 hnot_1_2b).trans
        (hm_b4.2.trans (congrArg Sum.inl (add_sub_cancel R_3 s_b)))) hav3 hav4
  have hv12 := hv1.trans_sym hv2
  have hnot_12_3a : (Sum.inl R_3, Sum.inl C_3) ∉ colSwapCells (sw1 ++ sw2) := by
    simp [sw1, sw2, Prod.ext_iff, hC13.symm, hC23.symm]
  have hnot_12_3b : (Sum.inl R_2, Sum.inl C_3) ∉ colSwapCells (sw1 ++ sw2) := by
    simp [sw1, sw2, Prod.ext_iff, hC13.symm, hC23.symm]
  have hv3 : ValidColSwapList (applyColSwaps M (sw1 ++ sw2)) A
      (bridgeAllow \ colSwapCells (sw1 ++ sw2))
      (Sum.inl R_3) (Sum.inl R_2) (Sum.inl s_a) (Sum.inl u_2) sw3 :=
    ValidColSwapList.single
      (Finset.mem_sdiff.mpr ⟨hm_b5.1, hnot_12_3a⟩)
      (Finset.mem_sdiff.mpr ⟨hm_b6.1, hnot_12_3b⟩)
      ((applyColSwaps_eq_of_notMem M (sw1 ++ sw2) hnot_12_3a).trans
        (hm_b5.2.trans (congrArg Sum.inl (add_sub_cancel R_3 s_a))))
      ((applyColSwaps_eq_of_notMem M (sw1 ++ sw2) hnot_12_3b).trans
        (hm_b6.2.trans (congrArg Sum.inl hadd_R2_C3))) hav5 hav6
  have hnot_3_4a : (Sum.inl R_3, Sum.inl C_4) ∉ colSwapCells sw3 := by
    simp [sw3, Prod.ext_iff, hC34.symm]
  have hnot_3_4b : (Sum.inl R_2, Sum.inl C_4) ∉ colSwapCells sw3 := by
    simp [sw3, Prod.ext_iff, hC34.symm]
  have hnot_12_4a : (Sum.inl R_3, Sum.inl C_4) ∉ colSwapCells (sw1 ++ sw2) := by
    simp [sw1, sw2, Prod.ext_iff, hC14.symm, hC24.symm]
  have hnot_12_4b : (Sum.inl R_2, Sum.inl C_4) ∉ colSwapCells (sw1 ++ sw2) := by
    simp [sw1, sw2, Prod.ext_iff, hC14.symm, hC24.symm]
  have hv4 : ValidColSwapList (applyColSwaps (applyColSwaps M (sw1 ++ sw2)) sw3) A
      ((bridgeAllow \ colSwapCells (sw1 ++ sw2)) \ colSwapCells sw3)
      (Sum.inl R_3) (Sum.inl R_2) (Sum.inl u_2) (Sum.inl s_b) sw4 :=
    ValidColSwapList.single
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm_b7.1, hnot_12_4a⟩, hnot_3_4a⟩)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm_b8.1, hnot_12_4b⟩, hnot_3_4b⟩)
      ((applyColSwaps_eq_of_notMem _ sw3 hnot_3_4a).trans
        ((applyColSwaps_eq_of_notMem M (sw1 ++ sw2) hnot_12_4a).trans
          (hm_b7.2.trans (congrArg Sum.inl hadd_R3_C4))))
      ((applyColSwaps_eq_of_notMem _ sw3 hnot_3_4b).trans
        ((applyColSwaps_eq_of_notMem M (sw1 ++ sw2) hnot_12_4b).trans
          (hm_b8.2.trans (congrArg Sum.inl (add_sub_cancel R_2 s_b))))) hav7 hav8
  have hv34 := hv3.trans_sym hv4
  let sw_br := (sw1 ++ sw2) ++ (sw3 ++ sw4)
  have hv_br : ValidColSwapList M A bridgeAllow
      (Sum.inl r_a) (Sum.inl R_2) (Sum.inl s_a) (Sum.inl s_b) sw_br :=
    hv12.trans_row
      (fun h ↦ hR3_ra (congrArg Prod.fst (Sum.inl.inj h)).symm)
      (fun h ↦ hR3_R2 (congrArg Prod.fst (Sum.inl.inj h)))
      (fun h ↦ hR2_ra (congrArg Prod.fst (Sum.inl.inj h)).symm) hv34
  obtain ⟨sw_tl, hlen_tl, hv_tl⟩ := exists_chainTail_colSwap hm hodd
    (M := applyColSwaps M sw_br) (A := A) (allowed := allowP \ colSwapCells sw_br)
    (r_a := r_av) (r_b := r_b) (a := s_a) (b := s_b)
    hr_fst hs_fst rfl (fun j hj1 ↦ by
      obtain ⟨hex_b, hex_2, hav_b, hav_2⟩ := htail j hj1
      obtain ⟨hpr_b, hpr_2⟩ := htail_not_prot j hj1
      have hsnd_b : (chainCol r_av r_b s_a s_b j).2 - φ₂ r_b.2 ∉ S_snd := by
        rw [chainCol_def]; dsimp only; split_ifs; exacts [hso_b, hse_b]
      have hsnd_2 : (chainCol r_av r_b s_a s_b j).2 - φ₂ R_2.2 ∉ S_snd := by
        rw [chainCol_def]; dsimp only; split_ifs; exacts [hso_2, hse_2]
      have hcl_b0 : IsCleanAddCell M allowP r_b (chainCol r_av r_b s_a s_b j) := by
        have hc := hclean r_b _ hex_b hsnd_b
        refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm ↦ hpr_b ?_⟩, hc.2⟩
        rcases Finset.mem_image.mp hm with ⟨rc', hrc', heq⟩
        have : (r_b, chainCol r_av r_b s_a s_b j) = rc' :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
        rwa [this]
      have hcl_20 : IsCleanAddCell M allowP R_2 (chainCol r_av r_b s_a s_b j) := by
        have hc := hclean R_2 _ hex_2 hsnd_2
        refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm ↦ hpr_2 ?_⟩, hc.2⟩
        rcases Finset.mem_image.mp hm with ⟨rc', hrc', heq⟩
        have : (R_2, chainCol r_av r_b s_a s_b j) = rc' :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
        rwa [this]
      have hnot_br_b : (Sum.inl r_b, Sum.inl (chainCol r_av r_b s_a s_b j)) ∉
          colSwapCells sw_br := by
        intro hm
        rcases Finset.mem_image.mp (hv_br.1 hm) with ⟨rc, hrc, heq⟩
        have hrc_eq : rc = (r_b, chainCol r_av r_b s_a s_b j) :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
        exact (hbr_disj_tail rc (List.mem_toFinset.mp hrc) j hj1).1 hrc_eq
      have hnot_br_2 : (Sum.inl R_2, Sum.inl (chainCol r_av r_b s_a s_b j)) ∉
          colSwapCells sw_br := by
        intro hm
        rcases Finset.mem_image.mp (hv_br.1 hm) with ⟨rc, hrc, heq⟩
        have hrc_eq : rc = (R_2, chainCol r_av r_b s_a s_b j) :=
          Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
        exact (hbr_disj_tail rc (List.mem_toFinset.mp hrc) j hj1).2 hrc_eq
      exact ⟨hcl_b0.of_applyColSwaps sw_br hnot_br_b,
        hcl_20.of_applyColSwaps sw_br hnot_br_2, hav_b, hav_2⟩)
  have hm_pos := hm.pos
  have hlen_br : sw_br.length = 4 := rfl
  exact ⟨sw_br ++ sw_tl, by rw [List.length_append, hlen_br]; omega,
    (hv_br.mono hbr_sub).trans_row
      (fun h ↦ hR2_ra (congrArg Prod.fst (Sum.inl.inj h)).symm)
      (fun h ↦ hR2_ra ((congrArg Prod.fst (Sum.inl.inj h)).trans hr_fst.symm))
      (fun h ↦ hr_ne (Sum.inl.inj h)) hv_tl⟩

private def equivW1 {D : ℕ} :
    ((Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2))) ≃
      ((Fin D → ZMod 2) × (Fin D → ZMod 2)) × (Fin D → ZMod 2) where
  toFun := fun ⟨y, w₁, u⟩ ↦ ((y, u), w₁)
  invFun := fun ⟨⟨y, u⟩, w₁⟩ ↦ (y, (w₁, u))
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma card_not_shiftedChainPart1_le {m D B : ℕ} [NeZero m]
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hra_good : r_a ∉ badRows) (hrb_good : r_b ∉ badRows)
    [DecidablePred (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainPart1 φ₂ S_snd exclG badCols badSyms r_a r_b a b ω.1 ω.2.1 ω.2.2)] :
    (Finset.univ.filter (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainPart1 φ₂ S_snd exclG badCols badSyms r_a r_b a b ω.1 ω.2.1 ω.2.2)).card ≤
      (6 * B + 2 * S_snd.card + 5) * (2 ^ D * 2 ^ D) := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let Ω := V × (V × V)
  let eY : Ω ≃ (V × V) × V := Equiv.prodComm V (V × V)
  let eW1 : Ω ≃ (V × V) × V := equivW1
  let eU : Ω ≃ (V × V) × V := (Equiv.prodAssoc V V V).symm
  have b_eq1 := pullback_eq_card_le eY (fun _ ↦ a.2)
  have b_eq2 := pullback_eq_card_le eY (fun _ ↦ b.2)
  have b_eq3 := pullback_eq_card_le eU (fun _ ↦ 0)
  have b_eq4 := pullback_eq_card_le eU (fun yw ↦ yw.2)
  have b_eq5 := pullback_eq_card_le eW1 (fun _ ↦ r_a.2 + r_b.2)
  have b_y1 := pullback_mem_finset_card_le eY (g := fun _ y ↦ (a.1, y))
    (fun _ _ _ h ↦ (Prod.mk.inj h).2) (fun _ ↦ badSyms) (fun _ ↦ hexcl.2.2.1)
  have b_y2 := pullback_mem_finset_card_le eY (g := fun _ y ↦ (b.1, y))
    (fun _ _ _ h ↦ (Prod.mk.inj h).2) (fun _ ↦ badSyms) (fun _ ↦ hexcl.2.2.1)
  have b_y3 := pullback_mem_finset_card_le eY (g := fun _ y ↦ (a.1, y) - r_b)
    (fun _ _ _ h ↦ (Prod.mk.inj (sub_left_injective h)).2) (fun _ ↦ badCols) (fun _ ↦ hexcl.2.1)
  have b_y4 := pullback_mem_finset_card_le eY (g := fun _ y ↦ (b.1, y) - r_a)
    (fun _ _ _ h ↦ (Prod.mk.inj (sub_left_injective h)).2) (fun _ ↦ badCols) (fun _ ↦ hexcl.2.1)
  have b_y5 := pullback_excl_row_card_le hexcl eY hrb_good (a.1 - r_b.1) (fun _ ↦ r_b.2)
  have b_y6 := pullback_mem_finset_card_le eY (g := fun _ y ↦ (y - r_b.2) - φ₂ r_b.2)
    (fun _ _ _ h ↦ sub_left_injective (sub_left_injective h)) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_y7 := pullback_excl_row_card_le hexcl eY hra_good (b.1 - r_a.1) (fun _ ↦ r_a.2)
  have b_y8 := pullback_mem_finset_card_le eY (g := fun _ y ↦ (y - r_a.2) - φ₂ r_a.2)
    (fun _ _ _ h ↦ sub_left_injective (sub_left_injective h)) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have hG1 := card_filter_or_bound b_eq1 (card_filter_or_bound b_eq2
    (card_filter_or_bound b_eq3 (card_filter_or_bound b_eq4 b_eq5)))
  have hG2 := card_filter_or_bound b_y1 (card_filter_or_bound b_y2 (card_filter_or_bound b_y3
    (card_filter_or_bound b_y4 (card_filter_or_bound b_y5 (card_filter_or_bound b_y6
      (card_filter_or_bound b_y7 b_y8))))))
  have h12 := card_filter_or_bound hG1 hG2
  refine card_filter_mono h12 (fun ⟨y, w₁, u⟩ hnot ↦ ?_) ?_
  · by_contra hnone; push Not at hnone
    rcases hnone with ⟨⟨he1, he2, he3, he4, he5⟩,
      ⟨hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8⟩⟩
    apply hnot
    have hp5 : (r_b, (a.1, y) - r_b) = (r_b, (a.1 - r_b.1, y + r_b.2)) :=
      Prod.ext rfl (Prod.ext rfl (elemTwo_sub_eq_add y r_b.2))
    have hp7 : (r_a, (b.1, y) - r_a) = (r_a, (b.1 - r_a.1, y + r_a.2)) :=
      Prod.ext rfl (Prod.ext rfl (elemTwo_sub_eq_add y r_a.2))
    exact ⟨⟨he1, he2, he3, he4, he5⟩,
      ⟨hy1, hy2, hy3, hy4, by rwa [hp5], hy6, by rwa [hp7], hy8⟩⟩
  · simp only [V, Fintype.card_prod, card_vec_elemTwo]
    exact le_of_eq (by ring)

private lemma card_not_shiftedChainPart2_le {m D B : ℕ} [NeZero m]
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {r_a : ZMod m × (Fin D → ZMod 2)} (r_b a b : ZMod m × (Fin D → ZMod 2))
    (hra_good : r_a ∉ badRows)
    [DecidablePred (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainPart2 φ₂ S_snd exclG r_a r_b a b ω.1 ω.2.1 ω.2.2)] :
    (Finset.univ.filter (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainPart2 φ₂ S_snd exclG r_a r_b a b ω.1 ω.2.1 ω.2.2)).card ≤
      (14 * B + 12 * S_snd.card) * (2 ^ D * 2 ^ D) := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let Ω := V × (V × V)
  let δ : ZMod m := b.1 - a.1
  let dh : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m) * δ
  let eY : Ω ≃ (V × V) × V := Equiv.prodComm V (V × V)
  let eW1 : Ω ≃ (V × V) × V := equivW1
  let exR3C1 : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((u, r_a.2 + w₁), y + r_a.2)
      invFun := fun ⟨⟨u, r2⟩, c2⟩ ↦ (c2 + r_a.2, (r_a.2 + r2, u))
      left_inv := fun ⟨y, w₁, _⟩ ↦ Prod.ext (elemTwo_add_cancel_right y r_a.2)
        (Prod.ext (elemTwo_add_cancel_left w₁ r_a.2) rfl)
      right_inv := fun ⟨⟨_, r2⟩, c2⟩ ↦ Prod.ext
        (Prod.ext rfl (elemTwo_add_cancel_left r2 r_a.2))
        (elemTwo_add_cancel_right c2 r_a.2) }
  let exR3C2 : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((u, r_a.2 + w₁), y + (r_a.2 + w₁))
      invFun := fun ⟨⟨u, r2⟩, c2⟩ ↦ (c2 + r2, (r_a.2 + r2, u))
      left_inv := fun ⟨y, w₁, _⟩ ↦ Prod.ext (elemTwo_add_cancel_right y (r_a.2 + w₁))
        (Prod.ext (elemTwo_add_cancel_left w₁ r_a.2) rfl)
      right_inv := fun ⟨⟨_, r2⟩, c2⟩ ↦ Prod.ext
        (Prod.ext rfl (elemTwo_add_cancel_left r2 r_a.2))
        (by
          calc c2 + r2 + (r_a.2 + (r_a.2 + r2))
              = c2 + (r2 + r2) + (r_a.2 + r_a.2) := by abel
            _ = c2 := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero]) }
  let exR2C3 : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((w₁, r_a.2 + u), y + (r_a.2 + w₁))
      invFun := fun ⟨⟨w₁, r2⟩, c2⟩ ↦ (c2 + (r_a.2 + w₁), (w₁, r_a.2 + r2))
      left_inv := fun ⟨y, w₁, u⟩ ↦ Prod.ext (elemTwo_add_cancel_right y (r_a.2 + w₁))
        (Prod.ext rfl (elemTwo_add_cancel_left u r_a.2))
      right_inv := fun ⟨⟨w₁, r2⟩, c2⟩ ↦ Prod.ext
        (Prod.ext rfl (elemTwo_add_cancel_left r2 r_a.2))
        (elemTwo_add_cancel_right c2 (r_a.2 + w₁)) }
  let exR3C4 : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((u, r_a.2 + w₁), y + (r_a.2 + u))
      invFun := fun ⟨⟨u, r2⟩, c2⟩ ↦ (c2 + (r_a.2 + u), (r_a.2 + r2, u))
      left_inv := fun ⟨y, w₁, u⟩ ↦ Prod.ext (elemTwo_add_cancel_right y (r_a.2 + u))
        (Prod.ext (elemTwo_add_cancel_left w₁ r_a.2) rfl)
      right_inv := fun ⟨⟨u, r2⟩, c2⟩ ↦ Prod.ext
        (Prod.ext rfl (elemTwo_add_cancel_left r2 r_a.2))
        (elemTwo_add_cancel_right c2 (r_a.2 + u)) }
  let exR2C4 : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((w₁, r_a.2 + u), y + (r_a.2 + u))
      invFun := fun ⟨⟨w₁, r2⟩, c2⟩ ↦ (c2 + r2, (w₁, r_a.2 + r2))
      left_inv := fun ⟨y, _, u⟩ ↦ Prod.ext (elemTwo_add_cancel_right y (r_a.2 + u))
        (Prod.ext rfl (elemTwo_add_cancel_left u r_a.2))
      right_inv := fun ⟨⟨_, r2⟩, c2⟩ ↦ Prod.ext
        (Prod.ext rfl (elemTwo_add_cancel_left r2 r_a.2))
        (by
          calc c2 + r2 + (r_a.2 + (r_a.2 + r2))
              = c2 + (r2 + r2) + (r_a.2 + r_a.2) := by abel
            _ = c2 := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero]) }
  have b_bx1 := pullback_excl_row_card_le hexcl eY hra_good (a.1 - r_a.1) (fun _ ↦ r_a.2)
  have b_bx2 := card_pullback_exclG_le hexcl exR3C1 (r_a.1 + dh) (a.1 - r_a.1)
  have b_bx3 := pullback_excl_row_card_le hexcl eW1 hra_good (b.1 - (r_a.1 + dh))
    (fun yu ↦ yu.1 + r_a.2)
  have b_bx4 := card_pullback_exclG_le hexcl exR3C2 (r_a.1 + dh) (b.1 - (r_a.1 + dh))
  have b_bx5 := card_pullback_exclG_le hexcl exR3C2 (r_a.1 + dh) (a.1 - (r_a.1 + dh))
  have b_bx6 := card_pullback_exclG_le hexcl exR2C3 (r_a.1 + δ) (a.1 - (r_a.1 + dh))
  have b_bx7 := card_pullback_exclG_le hexcl exR3C4 (r_a.1 + dh) (b.1 - (r_a.1 + δ))
  have b_bx8 := card_pullback_exclG_le hexcl exR2C4 (r_a.1 + δ) (b.1 - (r_a.1 + δ))
  have hinj_y_shift : ∀ c d : V, Function.Injective (fun y : V ↦ (y - c) - d) :=
    fun _ _ _ _ h ↦ sub_left_injective (sub_left_injective h)
  have b_s1 := pullback_mem_finset_card_le eY (g := fun _ y ↦ (y - r_a.2) - φ₂ r_a.2)
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s2 := pullback_mem_finset_card_le eY (g := fun wu y ↦ (y - r_a.2) - φ₂ (r_a.2 + wu.1))
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s3 := pullback_mem_finset_card_le eY (g := fun wu y ↦ (y - (r_a.2 + wu.1)) - φ₂ r_a.2)
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s4 := pullback_mem_finset_card_le eY
    (g := fun wu y ↦ (y - (r_a.2 + wu.1)) - φ₂ (r_a.2 + wu.1))
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s6 := pullback_mem_finset_card_le eY
    (g := fun wu y ↦ (y - (r_a.2 + wu.1)) - φ₂ (r_a.2 + wu.2))
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s7 := pullback_mem_finset_card_le eY
    (g := fun wu y ↦ (y - (r_a.2 + wu.2)) - φ₂ (r_a.2 + wu.1))
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s8 := pullback_mem_finset_card_le eY
    (g := fun wu y ↦ (y - (r_a.2 + wu.2)) - φ₂ (r_a.2 + wu.2))
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s9 := pullback_mem_finset_card_le eY
    (g := fun wu y ↦ (y - (r_a.2 + wu.2)) - φ₂ r_b.2)
    (fun _ ↦ hinj_y_shift _ _) (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s10 := pullback_mem_finset_card_le eY
    (g := fun wu y ↦ ((y - (r_a.2 + wu.2)) + (r_b.2 - (r_a.2 + wu.2))) - φ₂ r_b.2)
    (fun _ _ _ h ↦ sub_left_injective (add_right_cancel (sub_left_injective h)))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have b_s11 := pullback_mem_finset_card_le eY
    (g := fun wu y ↦ ((y - (r_a.2 + wu.2)) + (r_b.2 - (r_a.2 + wu.2))) - φ₂ (r_a.2 + wu.2))
    (fun _ _ _ h ↦ sub_left_injective (add_right_cancel (sub_left_injective h)))
    (fun _ ↦ S_snd) (fun _ ↦ le_rfl)
  have hG3 := card_filter_or_bound b_bx1 (card_filter_or_bound b_bx2 (card_filter_or_bound b_bx3
    (card_filter_or_bound b_bx4 (card_filter_or_bound b_bx5 (card_filter_or_bound b_bx6
      (card_filter_or_bound b_bx7 b_bx8))))))
  have hG4 := card_filter_or_bound b_s1 (card_filter_or_bound b_s2 (card_filter_or_bound b_s3
    (card_filter_or_bound b_s4 (card_filter_or_bound b_s6 (card_filter_or_bound b_s7
      (card_filter_or_bound b_s8 (card_filter_or_bound b_s9 (card_filter_or_bound b_s10
        b_s11))))))))
  have h34 := card_filter_or_bound hG3 hG4
  refine card_filter_mono h34 (fun ⟨y, w₁, u⟩ hnot ↦ ?_) ?_
  · by_contra hnone; push Not at hnone
    rcases hnone with ⟨⟨hbx1, hbx2, hbx3, hbx4, hbx5, hbx6, hbx7, hbx8⟩,
      ⟨hs1, hs2, hs3, hs4, hs6, hs7, hs8, hs9, hs10, hs11⟩⟩
    apply hnot
    have hsub_ya : y - r_a.2 = y + r_a.2 := elemTwo_sub_eq_add y r_a.2
    have hsub_yw1 : y - (r_a.2 + w₁) = y + (r_a.2 + w₁) := elemTwo_sub_eq_add y (r_a.2 + w₁)
    have hsub_yu : y - (r_a.2 + u) = y + (r_a.2 + u) := elemTwo_sub_eq_add y (r_a.2 + u)
    refine ⟨fun rc hrc ↦ ?_, ⟨hs9, hs10, hs8, hs11⟩⟩
    dsimp only [bridgeCellList] at hrc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrc
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp : (r_a, (a.1, y) - r_a) = (r_a, (a.1 - r_a.1, y + r_a.2)) :=
        Prod.ext rfl (Prod.ext rfl hsub_ya)
      exact ⟨by rwa [hp], hs1⟩
    · have hp : ((r_a.1 + dh, r_a.2 + w₁), (a.1, y) - r_a) =
          ((r_a.1 + dh, r_a.2 + w₁), (a.1 - r_a.1, y + r_a.2)) :=
        Prod.ext rfl (Prod.ext rfl hsub_ya)
      exact ⟨by rwa [hp], hs2⟩
    · have hp : (r_a, (b.1, y) - (r_a.1 + dh, r_a.2 + w₁)) =
          (r_a, (b.1 - (r_a.1 + dh), w₁ + (y + r_a.2))) :=
        Prod.ext rfl (Prod.ext rfl
          (by change y - (r_a.2 + w₁) = w₁ + (y + r_a.2); rw [hsub_yw1]; abel))
      exact ⟨by rwa [hp], hs3⟩
    · have hp : ((r_a.1 + dh, r_a.2 + w₁), (b.1, y) - (r_a.1 + dh, r_a.2 + w₁)) =
          ((r_a.1 + dh, r_a.2 + w₁), (b.1 - (r_a.1 + dh), y + (r_a.2 + w₁))) :=
        Prod.ext rfl (Prod.ext rfl hsub_yw1)
      exact ⟨by rwa [hp], hs4⟩
    · have hp : ((r_a.1 + dh, r_a.2 + w₁), (a.1, y) - (r_a.1 + dh, r_a.2 + w₁)) =
          ((r_a.1 + dh, r_a.2 + w₁), (a.1 - (r_a.1 + dh), y + (r_a.2 + w₁))) :=
        Prod.ext rfl (Prod.ext rfl hsub_yw1)
      exact ⟨by rwa [hp], hs4⟩
    · have hp : ((r_a.1 + δ, r_a.2 + u), (a.1, y) - (r_a.1 + dh, r_a.2 + w₁)) =
          ((r_a.1 + δ, r_a.2 + u), (a.1 - (r_a.1 + dh), y + (r_a.2 + w₁))) :=
        Prod.ext rfl (Prod.ext rfl hsub_yw1)
      exact ⟨by rwa [hp], hs6⟩
    · have hp : ((r_a.1 + dh, r_a.2 + w₁), (b.1, y) - (r_a.1 + δ, r_a.2 + u)) =
          ((r_a.1 + dh, r_a.2 + w₁), (b.1 - (r_a.1 + δ), y + (r_a.2 + u))) :=
        Prod.ext rfl (Prod.ext rfl hsub_yu)
      exact ⟨by rwa [hp], hs7⟩
    · have hp : ((r_a.1 + δ, r_a.2 + u), (b.1, y) - (r_a.1 + δ, r_a.2 + u)) =
          ((r_a.1 + δ, r_a.2 + u), (b.1 - (r_a.1 + δ), y + (r_a.2 + u))) :=
        Prod.ext rfl (Prod.ext rfl hsub_yu)
      exact ⟨by rwa [hp], hs8⟩
  · simp only [V, Fintype.card_prod, card_vec_elemTwo]
    calc B * (2 ^ D * 2 ^ D) + (2 * B * 2 ^ D * 2 ^ D + (B * (2 ^ D * 2 ^ D) +
            (2 * B * 2 ^ D * 2 ^ D + (2 * B * 2 ^ D * 2 ^ D + (2 * B * 2 ^ D * 2 ^ D +
            (2 * B * 2 ^ D * 2 ^ D + 2 * B * 2 ^ D * 2 ^ D)))))) +
          (S_snd.card * (2 ^ D * 2 ^ D) + (S_snd.card * (2 ^ D * 2 ^ D) +
            (S_snd.card * (2 ^ D * 2 ^ D) + (S_snd.card * (2 ^ D * 2 ^ D) +
            (S_snd.card * (2 ^ D * 2 ^ D) + (S_snd.card * (2 ^ D * 2 ^ D) +
            (S_snd.card * (2 ^ D * 2 ^ D) + (S_snd.card * (2 ^ D * 2 ^ D) +
            (S_snd.card * (2 ^ D * 2 ^ D) + S_snd.card * (2 ^ D * 2 ^ D))))))))))
        = (14 * B + 10 * S_snd.card) * (2 ^ D * 2 ^ D) := by ring
      _ ≤ (14 * B + 12 * S_snd.card) * (2 ^ D * 2 ^ D) :=
          Nat.mul_le_mul_right _ (by omega)

private lemma card_not_shiftedChainPart3_le {m D t k B : ℕ} [NeZero m]
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    (r_a : ZMod m × (Fin D → ZMod 2)) {r_b : ZMod m × (Fin D → ZMod 2)}
    (a b : ZMod m × (Fin D → ZMod 2)) (hrb_good : r_b ∉ badRows)
    [DecidablePred (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainPart3 exclG A r_a r_b a b ω.1 ω.2.1 ω.2.2)] :
    (Finset.univ.filter (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainPart3 exclG A r_a r_b a b ω.1 ω.2.1 ω.2.2)).card ≤
      (3 * m * B + (2 * m + 8) * k) * (2 ^ D * 2 ^ D) := by
  classical
  rw [Finset.filter_congr_decidable]
  let V := Fin D → ZMod 2
  let Ω := V × (V × V)
  let δ : ZMod m := b.1 - a.1
  let dh : ZMod m := (((m + 1) / 2 : ℕ) : ZMod m) * δ
  let eY : Ω ≃ (V × V) × V := Equiv.prodComm V (V × V)
  let eW1 : Ω ≃ (V × V) × V := equivW1
  let eU : Ω ≃ (V × V) × V := (Equiv.prodAssoc V V V).symm
  let eYW1_W1 : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((u, y + w₁), w₁)
      invFun := fun ⟨⟨u, z⟩, w₁⟩ ↦ (z + w₁, (w₁, u))
      left_inv := fun ⟨y, w₁, _⟩ ↦ Prod.ext (elemTwo_add_cancel_right y w₁) rfl
      right_inv := fun ⟨⟨_, z⟩, w₁⟩ ↦
        Prod.ext (Prod.ext rfl (elemTwo_add_cancel_right z w₁)) rfl }
  let eYU_U : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((w₁, y + u), u)
      invFun := fun ⟨⟨w₁, z⟩, u⟩ ↦ (z + u, (w₁, u))
      left_inv := fun ⟨y, _, u⟩ ↦ Prod.ext (elemTwo_add_cancel_right y u) rfl
      right_inv := fun ⟨⟨_, z⟩, u⟩ ↦
        Prod.ext (Prod.ext rfl (elemTwo_add_cancel_right z u)) rfl }
  let exR2C4 : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((w₁, r_a.2 + u), y + (r_a.2 + u))
      invFun := fun ⟨⟨w₁, r2⟩, c2⟩ ↦ (c2 + r2, (w₁, r_a.2 + r2))
      left_inv := fun ⟨y, _, u⟩ ↦ Prod.ext (elemTwo_add_cancel_right y (r_a.2 + u))
        (Prod.ext rfl (elemTwo_add_cancel_left u r_a.2))
      right_inv := fun ⟨⟨_, r2⟩, c2⟩ ↦ Prod.ext
        (Prod.ext rfl (elemTwo_add_cancel_left r2 r_a.2))
        (by
          calc c2 + r2 + (r_a.2 + (r_a.2 + r2))
              = c2 + (r2 + r2) + (r_a.2 + r_a.2) := by abel
            _ = c2 := by rw [elemTwo_add_self, elemTwo_add_self, add_zero, add_zero]) }
  let exR2Odd : Ω ≃ (V × V) × V :=
    { toFun := fun ⟨y, w₁, u⟩ ↦ ((w₁, r_a.2 + u), y + r_b.2)
      invFun := fun ⟨⟨w₁, r2⟩, c2⟩ ↦ (c2 + r_b.2, (w₁, r_a.2 + r2))
      left_inv := fun ⟨y, _, u⟩ ↦ Prod.ext (elemTwo_add_cancel_right y r_b.2)
        (Prod.ext rfl (elemTwo_add_cancel_left u r_a.2))
      right_inv := fun ⟨⟨_, r2⟩, c2⟩ ↦ Prod.ext
        (Prod.ext rfl (elemTwo_add_cancel_left r2 r_a.2))
        (elemTwo_add_cancel_right c2 r_b.2) }
  have b_ba1 := pullback_avoid_cell_card_le hA eW1
    (fun _ ↦ r_a) (fun yu ↦ (a.1, yu.1) - r_a) (fun _ ↦ a.1 + dh) (fun yu ↦ yu.1)
  have b_ba2 := pullback_avoid_colSym_card_le hA eW1
    (fun yu ↦ (a.1, yu.1) - r_a) (fun yu ↦ (a.1, yu.1)) (fun _ ↦ r_a.1 + dh) (fun _ ↦ r_a.2)
  have b_ba3 := pullback_avoid_rowSym_card_le hA eW1
    (fun _ ↦ r_a) (fun yu ↦ (b.1, yu.1)) (fun _ ↦ b.1 - (r_a.1 + dh)) (fun yu ↦ yu.1 + r_a.2)
  have b_ba4 := pullback_avoid_colSym_card_le hA eYW1_W1
    (fun uz ↦ (b.1 - (r_a.1 + dh), uz.2 + r_a.2)) (fun uz ↦ (a.1 + dh, uz.2))
    (fun _ ↦ r_a.1 + dh) (fun _ ↦ r_a.2)
  have b_ba5 := pullback_avoid_cell_card_le hA eU
    (fun yw ↦ (r_a.1 + dh, r_a.2 + yw.2))
    (fun yw ↦ (a.1, yw.1) - (r_a.1 + dh, r_a.2 + yw.2))
    (fun _ ↦ a.1 + dh) (fun yw ↦ yw.1 + yw.2)
  have b_ba6 := pullback_avoid_colSym_card_le hA eU
    (fun yw ↦ (a.1, yw.1) - (r_a.1 + dh, r_a.2 + yw.2))
    (fun yw ↦ (a.1, yw.1)) (fun _ ↦ r_a.1 + δ) (fun _ ↦ r_a.2)
  have b_ba7 := pullback_avoid_rowSym_card_le hA eU
    (fun yw ↦ (r_a.1 + dh, r_a.2 + yw.2)) (fun yw ↦ (b.1, yw.1))
    (fun _ ↦ b.1 - (r_a.1 + δ)) (fun yw ↦ yw.1 + r_a.2)
  have b_ba8 := pullback_avoid_colSym_card_le hA eYU_U
    (fun wz ↦ (b.1 - (r_a.1 + δ), wz.2 + r_a.2)) (fun wz ↦ (a.1 + dh, wz.2 + wz.1))
    (fun _ ↦ r_a.1 + δ) (fun _ ↦ r_a.2)
  have hG5 := card_filter_or_bound b_ba1 (card_filter_or_bound b_ba2 (card_filter_or_bound b_ba3
    (card_filter_or_bound b_ba4 (card_filter_or_bound b_ba5 (card_filter_or_bound b_ba6
      (card_filter_or_bound b_ba7 b_ba8))))))
  let tailBad (j : Fin m) (ω : Ω) : Prop :=
    1 ≤ j.val ∧ ¬ (
      (r_b, chainCol (r_a.1, r_a.2 + ω.2.2) r_b (a.1, ω.1) (b.1, ω.1) j) ∉ exclG ∧
      ((r_a.1 + δ, r_a.2 + ω.2.2),
        chainCol (r_a.1, r_a.2 + ω.2.2) r_b (a.1, ω.1) (b.1, ω.1) j) ∉ exclG ∧
      Sum.inl ((r_a.1 + δ, r_a.2 + ω.2.2) +
        chainCol (r_a.1, r_a.2 + ω.2.2) r_b (a.1, ω.1) (b.1, ω.1) j) ∉
        A (Sum.inl r_b)
          (Sum.inl (chainCol (r_a.1, r_a.2 + ω.2.2) r_b (a.1, ω.1) (b.1, ω.1) j)) ∧
      Sum.inl (r_b + chainCol (r_a.1, r_a.2 + ω.2.2) r_b (a.1, ω.1) (b.1, ω.1) j) ∉
        A (Sum.inl (r_a.1 + δ, r_a.2 + ω.2.2))
          (Sum.inl (chainCol (r_a.1, r_a.2 + ω.2.2) r_b (a.1, ω.1) (b.1, ω.1) j)))
  have hG6 : (Finset.univ.filter (fun ω : Ω ↦ ∃ j : Fin m, tailBad j ω)).card ≤
      m * ((3 * B + 2 * k) * (2 ^ D * 2 ^ D)) := by
    refine card_filter_exists_fin_le m tailBad fun j ↦ ?_
    let cj1 : ZMod m := (a.1 - r_a.1) + (j.val : ZMod m) * δ
    by_cases hjodd : j.val % 2 = 1
    · have hc_eq : ∀ y u : V,
          chainCol (r_a.1, r_a.2 + u) r_b (a.1, y) (b.1, y) j = (cj1, y + r_b.2) := fun y u ↦ by
        refine Prod.ext rfl ?_
        rw [chainCol_def]
        dsimp only
        simp only [V, hjodd, ↓reduceIte, Prod.snd_sub, elemTwo_sub_eq_add]
        calc y + (r_a.2 + u) + (r_b.2 + (r_a.2 + u))
            = y + r_b.2 + ((r_a.2 + u) + (r_a.2 + u)) := by abel
          _ = y + r_b.2 := by rw [elemTwo_add_self, add_zero]
      have t1 := pullback_excl_row_card_le hexcl eY hrb_good cj1 (fun _ ↦ r_b.2)
      have t2 := card_pullback_exclG_le hexcl exR2Odd (r_a.1 + δ) cj1
      have t3 := pullback_avoid_cell_card_le hA eU
        (fun _ ↦ r_b) (fun yw ↦ (cj1, yw.1 + r_b.2))
        (fun _ ↦ r_a.1 + δ + cj1) (fun yw ↦ r_a.2 + (yw.1 + r_b.2))
      have t4 := pullback_avoid_colSym_card_le hA eU
        (fun yw ↦ (cj1, yw.1 + r_b.2)) (fun yw ↦ r_b + (cj1, yw.1 + r_b.2))
        (fun _ ↦ r_a.1 + δ) (fun _ ↦ r_a.2)
      have ht_all := card_filter_or_bound t1 (card_filter_or_bound t2 (card_filter_or_bound t3 t4))
      refine card_filter_mono ht_all (fun ⟨y, w₁, u⟩ ⟨_, hnot⟩ ↦ ?_) ?_
      · rw [hc_eq y u] at hnot
        by_contra hnone; push Not at hnone
        rcases hnone with ⟨h1, h2, h3, h4⟩
        apply hnot
        refine ⟨h1, h2, ?_, ?_⟩
        · have hs : (r_a.1 + δ, r_a.2 + u) + (cj1, y + r_b.2) =
              (r_a.1 + δ + cj1, u + (r_a.2 + (y + r_b.2))) :=
            Prod.ext rfl
              (by change (r_a.2 + u) + (y + r_b.2) = u + (r_a.2 + (y + r_b.2)); abel)
          rwa [hs]
        · rwa [add_comm r_a.2 u]
      · simp only [V, Fintype.card_prod, card_vec_elemTwo]; exact le_of_eq (by ring)
    · have hc_eq : ∀ y u : V,
          chainCol (r_a.1, r_a.2 + u) r_b (a.1, y) (b.1, y) j = (cj1, y + (r_a.2 + u)) :=
        fun y u ↦ Prod.ext rfl (by
          rw [chainCol_def]
          dsimp only
          simp only [V, hjodd, ↓reduceIte, Prod.snd_sub, elemTwo_sub_eq_add])
      have t1 := pullback_excl_row_card_le hexcl eY hrb_good cj1 (fun wu ↦ r_a.2 + wu.2)
      have t2 := card_pullback_exclG_le hexcl exR2C4 (r_a.1 + δ) cj1
      have t3 := pullback_avoid_rowSym_card_le hA eU
        (fun _ ↦ r_b) (fun yw ↦ (r_a.1 + δ + cj1, yw.1)) (fun _ ↦ cj1) (fun yw ↦ yw.1 + r_a.2)
      have t4 := pullback_avoid_colSym_card_le hA eYU_U
        (fun wz ↦ (cj1, wz.2 + r_a.2)) (fun wz ↦ r_b + (cj1, wz.2 + r_a.2))
        (fun _ ↦ r_a.1 + δ) (fun _ ↦ r_a.2)
      have ht_all := card_filter_or_bound t1 (card_filter_or_bound t2 (card_filter_or_bound t3 t4))
      refine card_filter_mono ht_all (fun ⟨y, w₁, u⟩ ⟨_, hnot⟩ ↦ ?_) ?_
      · rw [hc_eq y u] at hnot
        by_contra hnone; push Not at hnone
        rcases hnone with ⟨h1, h2, h3, h4⟩
        apply hnot
        refine ⟨h1, h2, ?_, ?_⟩
        · have hsum_y : (r_a.1 + δ, r_a.2 + u) + (cj1, y + (r_a.2 + u)) = (r_a.1 + δ + cj1, y) :=
            Prod.ext rfl (by
              change (r_a.2 + u) + (y + (r_a.2 + u)) = y
              calc (r_a.2 + u) + (y + (r_a.2 + u)) = y + ((r_a.2 + u) + (r_a.2 + u)) := by abel
                _ = y := by rw [elemTwo_add_self, add_zero])
          have hcol_u : y + (r_a.2 + u) = u + (y + r_a.2) := by abel
          rw [hsum_y, hcol_u]; exact h3
        · have hcol_z : y + (r_a.2 + u) = (y + u) + r_a.2 := by abel
          rw [hcol_z, add_comm r_a.2 u]; exact h4
      · simp only [V, Fintype.card_prod, card_vec_elemTwo]; exact le_of_eq (by ring)
  have h56 := card_filter_or_bound hG5 hG6
  refine card_filter_mono h56 (fun ⟨y, w₁, u⟩ hnot ↦ ?_) ?_
  · by_contra hnone; push Not at hnone
    rcases hnone with ⟨⟨hba1, hba2, hba3, hba4, hba5, hba6, hba7, hba8⟩, htl⟩
    apply hnot
    have hsub_yw1 : y - (r_a.2 + w₁) = y + (r_a.2 + w₁) := elemTwo_sub_eq_add y (r_a.2 + w₁)
    have hsub_yu : y - (r_a.2 + u) = y + (r_a.2 + u) := elemTwo_sub_eq_add y (r_a.2 + u)
    have hc2_w : (b.1, y) - (r_a.1 + dh, r_a.2 + w₁) =
        (b.1 - (r_a.1 + dh), w₁ + (y + r_a.2)) :=
      Prod.ext rfl (by change y - (r_a.2 + w₁) = w₁ + (y + r_a.2); rw [hsub_yw1]; abel)
    have hc4_u : (b.1, y) - (r_a.1 + δ, r_a.2 + u) =
        (b.1 - (r_a.1 + δ), u + (y + r_a.2)) :=
      Prod.ext rfl (by change y - (r_a.2 + u) = u + (y + r_a.2); rw [hsub_yu]; abel)
    refine ⟨⟨by rwa [add_comm y w₁], by rwa [add_comm r_a.2 w₁], by rwa [hc2_w], ?_,
        by rwa [add_comm (y + w₁) u], by rwa [add_comm r_a.2 u], by rwa [hc4_u], ?_⟩,
      fun j hj1 ↦ ?_⟩
    · have hc2 : (b.1, y) - (r_a.1 + dh, r_a.2 + w₁) =
          (b.1 - (r_a.1 + dh), (y + w₁) + r_a.2) :=
        Prod.ext rfl (by change y - (r_a.2 + w₁) = (y + w₁) + r_a.2; rw [hsub_yw1]; abel)
      rwa [hc2, add_comm r_a.2 w₁]
    · have hc4 : (b.1, y) - (r_a.1 + δ, r_a.2 + u) =
          (b.1 - (r_a.1 + δ), (y + u) + r_a.2) :=
        Prod.ext rfl (by change y - (r_a.2 + u) = (y + u) + r_a.2; rw [hsub_yu]; abel)
      have hu2 : (a.1 + dh, y + w₁ + u) = (a.1 + dh, (y + u) + w₁) :=
        Prod.ext rfl (by change y + w₁ + u = (y + u) + w₁; abel)
      rwa [hc4, hu2, add_comm r_a.2 u]
    · by_contra hbadj
      exact htl j ⟨hj1, hbadj⟩
  · simp only [V, Fintype.card_prod, card_vec_elemTwo]; exact le_of_eq (by ring)

private lemma card_not_shiftedChainComb_le {m D t k B : ℕ} [NeZero m]
    (φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2))
    (S_snd : Finset (Fin D → ZMod 2))
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hra_good : r_a ∉ badRows) (hrb_good : r_b ∉ badRows)
    [DecidablePred (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b ω.1 ω.2.1 ω.2.2)] :
    (Finset.univ.filter (fun ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)) ↦
      ¬ shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b ω.1 ω.2.1 ω.2.2)).card ≤
      ((3 * m + 20) * B + 14 * S_snd.card + (2 * m + 8) * k + 5) * (2 ^ D * 2 ^ D) := by
  classical
  rw [Finset.filter_congr_decidable]
  have p1 := card_not_shiftedChainPart1_le φ₂ S_snd hexcl (a := a) (b := b) hra_good hrb_good
  have p2 := card_not_shiftedChainPart2_le φ₂ S_snd hexcl r_b a b hra_good
  have p3 := card_not_shiftedChainPart3_le hexcl hA r_a a b hrb_good
  have p123 := card_filter_or_bound p1 (card_filter_or_bound p2 p3)
  refine card_filter_mono p123 (fun ⟨y, w₁, u⟩ hnot ↦ ?_) (by ring_nf; exact le_rfl)
  by_contra hnone; push Not at hnone
  exact hnot ⟨hnone.1, hnone.2.1, hnone.2.2⟩

/-- **Decoupled Shifted Alternating-Coset Chain Gadget**: for an odd prime `m` on
`G = ZMod m × (Fin D → ZMod 2)` under the sharp counting threshold
`(3 * m + 20) * B + 14 * S_snd.card + (2 * m + 8) * k + 5 < 2 ^ D`, whenever `r_a.1 = r_b.1`,
`a.1 ≠ b.1`, `r_a ≠ r_b`, and `r_a, r_b ∉ badRows`, there exist a second coordinate `y` and a
column-swap list of length at most `m + 3` exchanging `s_a = (a.1, y)` and `s_b = (b.1, y)`
between `r_a` and `r_b` while avoiding the four endpoint cells
`(r_a, a - r_a)`, `(r_b, s_a - r_b)`, `(r_a, s_b - r_a)`, `(r_b, b - r_b)` and ensuring that
`s_a`, `s_b`, and their endpoint columns are good and clean. -/
theorem exists_shiftedChain_gadget {m D t k B : ℕ} [NeZero m]
    (hm : Nat.Prime m) (hodd : Odd m)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)}
    (S_snd : Finset (Fin D → ZMod 2))
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    (hcount : (3 * m + 20) * B + 14 * S_snd.card + (2 * m + 8) * k + 5 < 2 ^ D)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hs_fst : a.1 ≠ b.1) (hr_ne : r_a ≠ r_b)
    (hra_good : r_a ∉ badRows) (hrb_good : r_b ∉ badRows) :
    ∃ y : Fin D → ZMod 2,
      let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
      let s_b : ZMod m × (Fin D → ZMod 2) := (b.1, y)
      y ≠ a.2 ∧ y ≠ b.2 ∧
      s_a ∉ badSyms ∧ s_b ∉ badSyms ∧
      s_a - r_b ∉ badCols ∧ s_b - r_a ∉ badCols ∧
      IsCleanAddCell M allowed r_b (s_a - r_b) ∧
      IsCleanAddCell M allowed r_a (s_b - r_a) ∧
      ∃ sw, sw.length ≤ m + 3 ∧
        ValidColSwapList M A allowed
          (Sum.inl r_a) (Sum.inl r_b) (Sum.inl s_a) (Sum.inl s_b) sw ∧
        (Sum.inl r_a, Sum.inl (a - r_a)) ∉ colSwapCells sw ∧
        (Sum.inl r_b, Sum.inl (s_a - r_b)) ∉ colSwapCells sw ∧
        (Sum.inl r_a, Sum.inl (s_b - r_a)) ∉ colSwapCells sw ∧
        (Sum.inl r_b, Sum.inl (b - r_b)) ∉ colSwapCells sw := by
  have hex : ∃ ω : (Fin D → ZMod 2) × ((Fin D → ZMod 2) × (Fin D → ZMod 2)),
      shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b ω.1 ω.2.1 ω.2.2 := by
    classical
    let V := Fin D → ZMod 2
    let Ω := V × (V × V)
    let bad := Finset.univ.filter (fun ω : Ω ↦
      ¬ shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b ω.1 ω.2.1 ω.2.2)
    have hbad : bad.card ≤
        ((3 * m + 20) * B + 14 * S_snd.card + (2 * m + 8) * k + 5) * (2 ^ D * 2 ^ D) :=
      card_not_shiftedChainComb_le φ₂ S_snd hexcl hA (a := a) (b := b) hra_good hrb_good
    have hpos : 0 < 2 ^ D * 2 ^ D :=
      Nat.mul_pos (Nat.pow_pos (Nat.zero_lt_succ 1)) (Nat.pow_pos (Nat.zero_lt_succ 1))
    have hlt : bad.card < (Finset.univ : Finset Ω).card := by
      have huniv : (Finset.univ : Finset Ω).card = 2 ^ D * (2 ^ D * 2 ^ D) := by
        rw [Finset.card_univ]
        simp only [Ω, V, Fintype.card_prod, card_vec_elemTwo]
      rw [huniv]
      exact Nat.lt_of_le_of_lt hbad (Nat.mul_lt_mul_of_pos_right hcount hpos)
    have hnot_all : ∃ ω : Ω, ω ∉ bad := by
      by_contra hall
      push Not at hall
      have hle : (Finset.univ : Finset Ω).card ≤ bad.card :=
        Finset.card_le_card fun ω _ ↦ hall ω
      omega
    obtain ⟨ω, hnot⟩ := hnot_all
    refine ⟨ω, ?_⟩
    by_contra hnc
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩)
  obtain ⟨⟨y, w₁, u⟩, hcomb⟩ := hex
  obtain ⟨sw, hlen, hvalid⟩ :=
    exists_sw_of_shiftedChainComb hm hodd hclean hr_fst hs_fst hr_ne hcomb
  obtain ⟨⟨⟨hya, hyb, _, _, _⟩, ⟨hsa_sym, hsb_sym, hsa_col, hsb_col,
    hsa_ex, hsa_s, hsb_ex, hsb_s⟩⟩, _, _⟩ := hcomb
  let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
  let s_b : ZMod m × (Fin D → ZMod 2) := (b.1, y)
  let prot4 : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))) :=
    {(r_a, a - r_a), (r_b, s_a - r_b), (r_a, s_b - r_a), (r_b, b - r_b)}
  have hsub : allowed \ prot4.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2)) ⊆ allowed :=
    fun _ hp ↦ (Finset.mem_sdiff.mp hp).1
  have hnot_prot : ∀ rc ∈ prot4, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells sw :=
    fun rc hrc hp ↦
      (Finset.mem_sdiff.mp (hvalid.1 hp)).2 (Finset.mem_image.mpr ⟨rc, hrc, rfl⟩)
  exact ⟨y, hya, hyb, hsa_sym, hsb_sym, hsa_col, hsb_col,
    hclean r_b (s_a - r_b) hsa_ex hsa_s,
    hclean r_a (s_b - r_a) hsb_ex hsb_s,
    sw, hlen, hvalid.mono hsub,
    hnot_prot (r_a, a - r_a) (by simp [prot4]),
    hnot_prot (r_b, s_a - r_b) (by simp [prot4]),
    hnot_prot (r_a, s_b - r_a) (by simp [prot4]),
    hnot_prot (r_b, b - r_b) (by simp [prot4])⟩

/-- **Intra-Coset Cross-Symbol-Coset Router**: specialized corollary of
`LatinSquare.exists_shiftedChain_gadget` for an odd prime `m` on `G = ZMod m × (Fin D → ZMod 2)`
under the sufficient numeric budget `11 ≤ D`, `24 * S_snd.card ≤ 2 ^ D`, and
`(1000 * m + 600) * (B + k + 1) + 40000 ≤ 2 ^ D`. Whenever `r_a.1 = r_b.1`, `a.1 ≠ b.1`,
`r_a ≠ r_b`, and the endpoints `(r_a, r_b, a - r_a, b - r_b, a, b)` are good and clean, combining
the `(m + 3)`-swap gadget with two `24`-swap calls to `LatinSquare.exists_routed_sameRowSameSym`
exchanges `a` and `b` between `r_a` and `r_b` in at most
`routedDiffSymSwapBound m = routedDiffSymSwapBoundOf m 24 = m + 51` column swaps. -/
theorem exists_routed_sameRowDiffSym {m D t k B : ℕ} [NeZero m]
    (hm : Nat.Prime m) (hodd : Odd m) (hD : 11 ≤ D)
    {φ₂ : (Fin D → ZMod 2) → (Fin D → ZMod 2)} (hφ₂ : IsAddOrthomorphism φ₂)
    (S_snd : Finset (Fin D → ZMod 2)) (hS_snd : 24 * S_snd.card ≤ 2 ^ D)
    {M : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    {A : ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) → ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) →
      Finset ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)}
    (hA : IsBoundedForbiddenArray k A)
    {allowed : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t))}
    {exclG : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2)))}
    {badRows badCols badSyms : Finset (ZMod m × (Fin D → ZMod 2))}
    (hexcl : IsGoodExclSlice B exclG badRows badCols badSyms)
    (hclean : ∀ r c, (r, c) ∉ exclG → c.2 - φ₂ r.2 ∉ S_snd → IsCleanAddCell M allowed r c)
    (hslack : (1000 * m + 600) * (B + k + 1) + 40000 ≤ 2 ^ D)
    {r_a r_b a b : ZMod m × (Fin D → ZMod 2)}
    (hr_fst : r_a.1 = r_b.1) (hs_fst : a.1 ≠ b.1) (hr_ne : r_a ≠ r_b)
    (hra_good : r_a ∉ badRows) (hrb_good : r_b ∉ badRows)
    (hca_good : a - r_a ∉ badCols) (hcb_good : b - r_b ∉ badCols)
    (ha_good : a ∉ badSyms) (hb_good : b ∉ badSyms)
    (hca_clean : IsCleanAddCell M allowed r_a (a - r_a))
    (hcb_clean : IsCleanAddCell M allowed r_b (b - r_b)) :
    ∃ sw, sw.length ≤ routedDiffSymSwapBound m ∧
      ValidColSwapList M A allowed (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl b) sw := by
  classical
  let V := Fin D → ZMod 2
  let Ω := V × (V × V)
  have hQ : Fintype.card V = 2 ^ D := card_vec_elemTwo D
  have hQ2048 : 2048 ≤ 2 ^ D := Nat.pow_le_pow_right (n := 2) (by omega) hD
  have hΩ : Fintype.card Ω = 2 ^ D * (2 ^ D * 2 ^ D) := by
    simp [Ω, Fintype.card_prod, hQ]
  have hbad_le := card_not_shiftedChainComb_le φ₂ S_snd hexcl hA
    (a := a) (b := b) hra_good hrb_good
  have hcoeff_lt : (3 * m + 20) * B + 14 * S_snd.card + (2 * m + 8) * k + 5 < 2 ^ D := by
    have hmul : (3 * m + 20) * B + (2 * m + 8) * k ≤ (3 * m + 20) * (B + k + 1) := by
      calc (3 * m + 20) * B + (2 * m + 8) * k
          ≤ (3 * m + 20) * B + (3 * m + 20) * k :=
            Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) _
        _ ≤ (3 * m + 20) * (B + k + 1) := by ring_nf; omega
    have h72 : 24 * ((3 * m + 20) * (B + k + 1)) ≤ (1000 * m + 600) * (B + k + 1) := by
      have : 24 * (3 * m + 20) ≤ 1000 * m + 600 := by omega
      calc 24 * ((3 * m + 20) * (B + k + 1))
          = (24 * (3 * m + 20)) * (B + k + 1) := by ring
        _ ≤ (1000 * m + 600) * (B + k + 1) := Nat.mul_le_mul_right _ this
    omega
  have hbad_lt : (Finset.univ.filter (fun ω : Ω ↦
      ¬ shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b ω.1 ω.2.1 ω.2.2)).card <
      Fintype.card Ω := by
    rw [hΩ]
    have hpos : 0 < 2 ^ D * 2 ^ D := Nat.mul_pos (Nat.two_pow_pos D) (Nat.two_pow_pos D)
    calc (Finset.univ.filter (fun ω : Ω ↦
          ¬ shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b ω.1 ω.2.1 ω.2.2)).card
        ≤ ((3 * m + 20) * B + 14 * S_snd.card + (2 * m + 8) * k + 5) * (2 ^ D * 2 ^ D) := hbad_le
      _ < 2 ^ D * (2 ^ D * 2 ^ D) := Nat.mul_lt_mul_of_pos_right hcoeff_lt hpos
  obtain ⟨⟨y, w₁, u⟩, hmem⟩ := Finset.nonempty_of_ne_empty
    (s := Finset.univ \ Finset.univ.filter (fun ω : Ω ↦
      ¬ shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b ω.1 ω.2.1 ω.2.2))
    (fun hemp ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      rw [Finset.card_univ] at hle
      omega)
  have hcomb : shiftedChainComb φ₂ S_snd exclG badCols badSyms A r_a r_b a b y w₁ u := by
    by_contra hbad
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
  let s_a : ZMod m × (Fin D → ZMod 2) := (a.1, y)
  let s_b : ZMod m × (Fin D → ZMod 2) := (b.1, y)
  let prot4 : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))) :=
    {(r_a, a - r_a), (r_b, s_a - r_b), (r_a, s_b - r_a), (r_b, b - r_b)}
  obtain ⟨swM, hlenM, hvalM⟩ := exists_sw_of_shiftedChainComb hm hodd hclean
    hr_fst hs_fst hr_ne hcomb
  obtain ⟨⟨_, hsa_sym, hsb_sym, hsa_col, hsb_col, hex_sab, hsnd_sab, hex_sba, hsnd_sba⟩, _⟩ :=
    hcomb
  have hnot_M : ∀ rc ∈ prot4, (Sum.inl rc.1, Sum.inl rc.2) ∉ colSwapCells swM := fun rc hrc hm_sw ↦
    (Finset.mem_sdiff.mp (hvalM.1 hm_sw)).2 (Finset.mem_image.mpr ⟨rc, hrc, rfl⟩)
  -- First same-coset exchange `(r_a, r_b, a, s_a)` protecting `{(r_a, s_b - r_a), (r_b, b - r_b)}`
  let prot2 : Finset ((ZMod m × (Fin D → ZMod 2)) × (ZMod m × (Fin D → ZMod 2))) :=
    {(r_a, s_b - r_a), (r_b, b - r_b)}
  let prot2S : Finset (((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t) ×
      ((ZMod m × (Fin D → ZMod 2)) ⊕ Fin t)) :=
    prot2.image (fun rc ↦ (Sum.inl rc.1, Sum.inl rc.2))
  have hprot2_le : prot2.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hswM_card : (colSwapCellsG swM).card ≤ 2 * (m + 3) :=
    (card_colSwapCellsG_le swM).trans (by omega)
  have hclean_M1 : ∀ r c, (r, c) ∉ (exclG ∪ colSwapCellsG swM) ∪ prot2 →
      c.2 - φ₂ r.2 ∉ S_snd →
      IsCleanAddCell (applyColSwaps M swM) ((allowed \ colSwapCells swM) \ prot2S) r c := by
    intro r c hnot hsnd
    have hnot1 : (r, c) ∉ exclG ∪ colSwapCellsG swM := fun h ↦ hnot (Finset.mem_union_left _ h)
    have hnot2 : (r, c) ∉ prot2 := fun h ↦ hnot (Finset.mem_union_right _ h)
    have hc := clean_after_applyColSwaps (proj := Prod.snd) hclean swM r c hnot1 hsnd
    refine ⟨Finset.mem_sdiff.mpr ⟨hc.1, fun hm_p ↦ hnot2 ?_⟩, hc.2⟩
    rcases Finset.mem_image.mp hm_p with ⟨rc', hrc', heq⟩
    have : (r, c) = rc' :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1).symm (Sum.inl.inj (Prod.mk.inj heq).2).symm
    rwa [this]
  have hca_not_p2 : (Sum.inl r_a, Sum.inl (a - r_a)) ∉ prot2S := by
    intro hm_p
    rcases Finset.mem_image.mp hm_p with ⟨rc', hrc', heq⟩
    have hrc_eq : rc' = (r_a, a - r_a) :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
    rw [hrc_eq] at hrc'
    simp only [prot2, Finset.mem_insert, Finset.mem_singleton] at hrc'
    rcases hrc' with h | h
    · have hf : a.1 = s_b.1 := congrArg Prod.fst (sub_left_injective (Prod.mk.inj h).2)
      exact hs_fst hf
    · exact hr_ne (Prod.mk.inj h).1
  have hsab_not_p2 : (Sum.inl r_b, Sum.inl (s_a - r_b)) ∉ prot2S := by
    intro hm_p
    rcases Finset.mem_image.mp hm_p with ⟨rc', hrc', heq⟩
    have hrc_eq : rc' = (r_b, s_a - r_b) :=
      Prod.ext (Sum.inl.inj (Prod.mk.inj heq).1) (Sum.inl.inj (Prod.mk.inj heq).2)
    rw [hrc_eq] at hrc'
    simp only [prot2, Finset.mem_insert, Finset.mem_singleton] at hrc'
    rcases hrc' with h | h
    · exact hr_ne.symm (Prod.mk.inj h).1
    · have hf : s_a.1 = b.1 := congrArg Prod.fst (sub_left_injective (Prod.mk.inj h).2)
      exact hs_fst hf
  have hca_cl1 : IsCleanAddCell (applyColSwaps M swM) ((allowed \ colSwapCells swM) \ prot2S)
      r_a (a - r_a) := by
    have hc := hca_clean.of_applyColSwaps swM (hnot_M (r_a, a - r_a) (by simp [prot4]))
    exact ⟨Finset.mem_sdiff.mpr ⟨hc.1, hca_not_p2⟩, hc.2⟩
  have hsab_cl1 : IsCleanAddCell (applyColSwaps M swM) ((allowed \ colSwapCells swM) \ prot2S)
      r_b (s_a - r_b) := by
    have hc := (hclean r_b (s_a - r_b) hex_sab hsnd_sab).of_applyColSwaps swM
      (hnot_M (r_b, s_a - r_b) (by simp [prot4]))
    exact ⟨Finset.mem_sdiff.mpr ⟨hc.1, hsab_not_p2⟩, hc.2⟩
  have hm_lin : 500 * (B + k) + 1000 * m ≤ (1000 * m + 600) * (B + k + 1) := by
    calc 500 * (B + k) + 1000 * m
        ≤ (1000 * m + 600) * (B + k) + (1000 * m + 600) :=
          Nat.add_le_add (Nat.mul_le_mul_right (B + k) (by omega)) (by omega)
      _ = (1000 * m + 600) * (B + k + 1) := by ring
  have hslack1 : 500 * (B + (colSwapCellsG swM).card + prot2.card + k + 26) ≤ 2 ^ D := by omega
  obtain ⟨sw₁, hlen₁, hval₁⟩ := exists_routed_sameRowSameSym hD hφ₂ S_snd hS_snd hA
    ((hexcl.union_right (colSwapCellsG swM)).union_right prot2) hclean_M1 hslack1
    (r_a := r_a) (r_b := r_b) (a := a) (b := s_a)
    hr_fst rfl hr_ne hra_good hrb_good hca_good hsa_col ha_good hsa_sym hca_cl1 hsab_cl1
  have hvalM1 : ValidColSwapList M A allowed
      (Sum.inl r_a) (Sum.inl r_b) (Sum.inl a) (Sum.inl s_b) (swM ++ sw₁) :=
    (hvalM.mono Finset.sdiff_subset).trans_sym_left (hval₁.mono Finset.sdiff_subset)
  -- Second same-coset exchange `(r_a, r_b, s_b, b)` on `applyColSwaps M (swM ++ sw₁)`
  have hnot_M1_sba : (Sum.inl r_a, Sum.inl (s_b - r_a)) ∉ colSwapCells (swM ++ sw₁) := by
    rw [colSwapCells_append]
    intro hm_u
    rcases Finset.mem_union.mp hm_u with h₁ | h₂
    · exact hnot_M (r_a, s_b - r_a) (by simp [prot4]) h₁
    · exact (Finset.mem_sdiff.mp (hval₁.1 h₂)).2
        (Finset.mem_image.mpr ⟨(r_a, s_b - r_a), by simp [prot2], rfl⟩)
  have hnot_M1_bb : (Sum.inl r_b, Sum.inl (b - r_b)) ∉ colSwapCells (swM ++ sw₁) := by
    rw [colSwapCells_append]
    intro hm_u
    rcases Finset.mem_union.mp hm_u with h₁ | h₂
    · exact hnot_M (r_b, b - r_b) (by simp [prot4]) h₁
    · exact (Finset.mem_sdiff.mp (hval₁.1 h₂)).2
        (Finset.mem_image.mpr ⟨(r_b, b - r_b), by simp [prot2], rfl⟩)
  have hswM1_card : (colSwapCellsG (swM ++ sw₁)).card ≤ 2 * (m + 27) :=
    (card_colSwapCellsG_le (swM ++ sw₁)).trans (by rw [List.length_append]; omega)
  have hslack2 : 500 * (B + (colSwapCellsG (swM ++ sw₁)).card + k + 26) ≤ 2 ^ D := by omega
  obtain ⟨sw₂, hlen₂, hval₂⟩ := exists_routed_sameRowSameSym hD hφ₂ S_snd hS_snd hA
    (hexcl.union_right (colSwapCellsG (swM ++ sw₁)))
    (clean_after_applyColSwaps (proj := Prod.snd) hclean (swM ++ sw₁)) hslack2
    (r_a := r_a) (r_b := r_b) (a := s_b) (b := b)
    hr_fst rfl hr_ne hra_good hrb_good hsb_col hcb_good hsb_sym hb_good
    ((hclean r_a (s_b - r_a) hex_sba hsnd_sba).of_applyColSwaps (swM ++ sw₁) hnot_M1_sba)
    (hcb_clean.of_applyColSwaps (swM ++ sw₁) hnot_M1_bb)
  refine ⟨(swM ++ sw₁) ++ sw₂, ?_, hvalM1.trans_sym hval₂⟩
  rw [List.length_append, List.length_append, routedDiffSymSwapBound_eq]
  omega

end SameRowDiffSym

end LatinSquare
