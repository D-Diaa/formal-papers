module

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import PaperLib.GroupTheory.PowerGraph.Basic

import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Rainbow Connection of Power Graphs and Enhanced Power Graphs

This module develops the rainbow connection theory of the power graph `Group.powerGraph G` and the
enhanced power graph `Group.enhancedPowerGraph G` of a group `G`, culminating in the Ma–Feng–Wang
classification of `(Group.powerGraph G).rainbowConnectionNumber`:

1. **Pendant lower bounds and spanning-subgraph comparison**: proves unconditional monotonicity
   `(enhancedPowerGraph G).rainbowConnectionNumber ≤ (powerGraph G).rainbowConnectionNumber` and
   the pendant-vertex lower bounds from `Group.maximalInvolutions G` in full `ℕ∞` generality
   (`encard` and finite `ncard`), together with finiteness, subsingleton evaluations, and the
   completeness threshold characterizations for `rainbowConnectionNumber = 1`.
2. **Universal star coloring and Ma–Feng–Wang upper bound**: shows via a max-cut bipartition of
   the non-pendant non-identity vertices that every finite group `G` satisfies
   `(powerGraph G).IsKRainbowConnected (max 3 (maximalInvolutions G).ncard)`. Derives the upper
   bounds `≤ max 3 (maximalInvolutions G).ncard`, `≤ 3` when `(maximalInvolutions G).ncard ≤ 2`,
   and the exact evaluation `= (maximalInvolutions G).ncard` whenever
   `3 ≤ (maximalInvolutions G).ncard` for both `powerGraph G` and `enhancedPowerGraph G`.
3. **Finite cyclic power graph upper bound**: proves that every finite cyclic group `G` satisfies
   `(powerGraph G).IsKRainbowConnected 2` (and hence `(powerGraph G).rainbowConnectionNumber ≤ 2`)
   via the totient-power inequality `n ≤ 2 ^ (φ(n) + 1)` and universal-vertex encoding, yielding
   the exact prime-power vs. composite dichotomy for finite nontrivial cyclic groups.
4. **Maximal-involution lower bound and Ma–Feng–Wang classification**: constructs a prime-order
   element `x ∉ {1, u}` for any maximal involution `u` in a finite group of order at least `3` so
   that `{u, x, x * u}` forms a unique-common-neighbor triple at `1` in `powerGraph G`, forcing
   `3 ≤ (powerGraph G).rainbowConnectionNumber`. Assembles all branches of the Ma–Feng–Wang
   classification theorem and records concrete evaluations on `Multiplicative (ZMod 6)`.

## Main declarations

- `Group.rainbowConnectionNumber_enhancedPowerGraph_le_powerGraph`,
  `Group.encard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph`,
  `Group.encard_maximalInvolutions_le_rainbowConnectionNumber_powerGraph`,
  `Group.ncard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph`,
  `Group.ncard_maximalInvolutions_le_rainbowConnectionNumber_powerGraph`,
  `Group.rainbowConnectionNumber_powerGraph_ne_top`,
  `Group.rainbowConnectionNumber_enhancedPowerGraph_ne_top`,
  `Group.rainbowConnectionNumber_powerGraph_eq_zero_of_subsingleton`,
  `Group.rainbowConnectionNumber_enhancedPowerGraph_eq_zero_of_subsingleton`,
  `Group.rainbowConnectionNumber_enhancedPowerGraph_eq_one_iff_of_nontrivial`,
  `Group.rainbowConnectionNumber_powerGraph_eq_one_iff_of_nontrivial`,
  `Group.rainbowConnectionNumber_powerGraph_le_card_sub_one`.
- `Group.isKRainbowConnected_powerGraph_max`,
  `Group.rainbowConnectionNumber_powerGraph_le_max`,
  `Group.rainbowConnectionNumber_enhancedPowerGraph_le_max`,
  `Group.rainbowConnectionNumber_powerGraph_le_three`,
  `Group.rainbowConnectionNumber_enhancedPowerGraph_le_three`,
  `Group.rainbowConnectionNumber_powerGraph_eq_ncard_maximalInvolutions`,
  `Group.rainbowConnectionNumber_enhancedPowerGraph_eq_ncard_maximalInvolutions`.
- `Group.isKRainbowConnected_powerGraph_two_of_isCyclic`,
  `Group.rainbowConnectionNumber_powerGraph_le_two_of_isCyclic`,
  `Group.rainbowConnectionNumber_powerGraph_eq_one_of_isCyclic_of_isPrimePow`,
  `Group.rainbowConnectionNumber_powerGraph_eq_two_of_isCyclic_of_not_isPrimePow`.
- `Group.three_le_rainbowConnectionNumber_powerGraph_of_maximalInvolutions_nonempty`,
  `Group.rainbowConnectionNumber_powerGraph_eq_three`,
  `Group.rainbowConnectionNumber_powerGraph_eq_max_of_maximalInvolutions_nonempty`,
  `Group.rainbowConnectionNumber_powerGraph_eq_if_of_maximalInvolutions_nonempty`,
  `Group.rainbowConnectionNumber_powerGraph_eq_two_or_three`.
- `Group.rainbowConnectionNumber_enhancedPowerGraph_zmod_six`,
  `Group.rainbowConnectionNumber_powerGraph_zmod_six`.
-/

@[expose] public section

namespace Group

/-! ### Pendant Lower Bounds and Spanning-Subgraph Comparison -/

section ComparisonAndPendant

variable {G : Type*} [Group G]

variable (G) in
/-- Because `Group.powerGraph G` is a spanning subgraph of `Group.enhancedPowerGraph G`, the
rainbow connection number of the enhanced power graph never exceeds that of the power graph. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_le_powerGraph :
    (enhancedPowerGraph G).rainbowConnectionNumber ≤ (powerGraph G).rainbowConnectionNumber :=
  SimpleGraph.rainbowConnectionNumber_anti (powerGraph_le_enhancedPowerGraph G)

variable (G) in
/-- Every maximal involution is pendant at `1` in `Group.enhancedPowerGraph G`, so the extended
cardinality of `Group.maximalInvolutions G` lower-bounds
`(enhancedPowerGraph G).rainbowConnectionNumber`. -/
theorem encard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph :
    (maximalInvolutions G).encard ≤ (enhancedPowerGraph G).rainbowConnectionNumber :=
  SimpleGraph.encard_le_rainbowConnectionNumber_of_unique_adj (w := (1 : G)) fun _ hu ↦
    ⟨enhancedPowerGraph_adj_one_right.mpr hu.ne_one,
      fun _ hz ↦ eq_one_of_enhancedPowerGraph_adj_of_isMaximalInvolution hu hz⟩

variable (G) in
/-- The extended cardinality of `Group.maximalInvolutions G` lower-bounds
`(powerGraph G).rainbowConnectionNumber`. -/
theorem encard_maximalInvolutions_le_rainbowConnectionNumber_powerGraph :
    (maximalInvolutions G).encard ≤ (powerGraph G).rainbowConnectionNumber :=
  (encard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph G).trans
    (rainbowConnectionNumber_enhancedPowerGraph_le_powerGraph G)

variable (G) in
/-- For any finite group `G`, the number of maximal involutions lower-bounds
`(enhancedPowerGraph G).rainbowConnectionNumber`. -/
theorem ncard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph [Finite G] :
    ((maximalInvolutions G).ncard : ℕ∞) ≤ (enhancedPowerGraph G).rainbowConnectionNumber := by
  rw [(Set.toFinite (maximalInvolutions G)).cast_ncard_eq]
  exact encard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph G

variable (G) in
/-- For any finite group `G`, the number of maximal involutions lower-bounds
`(powerGraph G).rainbowConnectionNumber`. -/
theorem ncard_maximalInvolutions_le_rainbowConnectionNumber_powerGraph [Finite G] :
    ((maximalInvolutions G).ncard : ℕ∞) ≤ (powerGraph G).rainbowConnectionNumber :=
  (ncard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph G).trans
    (rainbowConnectionNumber_enhancedPowerGraph_le_powerGraph G)

variable (G) in
/-- The power graph of any finite group has finite rainbow connection number. -/
theorem rainbowConnectionNumber_powerGraph_ne_top [Finite G] :
    (powerGraph G).rainbowConnectionNumber ≠ ⊤ :=
  SimpleGraph.rainbowConnectionNumber_ne_top_iff_preconnected.mpr
    (connected_powerGraph G).preconnected

variable (G) in
/-- The enhanced power graph of any finite group has finite rainbow connection number. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_ne_top [Finite G] :
    (enhancedPowerGraph G).rainbowConnectionNumber ≠ ⊤ :=
  SimpleGraph.rainbowConnectionNumber_ne_top_iff_preconnected.mpr
    (connected_enhancedPowerGraph G).preconnected

variable (G) in
/-- The power graph of a trivial (subsingleton) group has rainbow connection number `0`. -/
theorem rainbowConnectionNumber_powerGraph_eq_zero_of_subsingleton [Subsingleton G] :
    (powerGraph G).rainbowConnectionNumber = 0 :=
  SimpleGraph.rainbowConnectionNumber_eq_zero_of_subsingleton (powerGraph G)

variable (G) in
/-- The enhanced power graph of a trivial (subsingleton) group has rainbow connection number `0`. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_eq_zero_of_subsingleton [Subsingleton G] :
    (enhancedPowerGraph G).rainbowConnectionNumber = 0 :=
  SimpleGraph.rainbowConnectionNumber_eq_zero_of_subsingleton (enhancedPowerGraph G)

/-- For any finite nontrivial group `G`, `(enhancedPowerGraph G).rainbowConnectionNumber = 1`
if and only if `G` is cyclic. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_eq_one_iff_of_nontrivial
    [Finite G] [Nontrivial G] :
    (enhancedPowerGraph G).rainbowConnectionNumber = 1 ↔ IsCyclic G :=
  SimpleGraph.rainbowConnectionNumber_eq_one_iff_of_nontrivial.trans enhancedPowerGraph_eq_top_iff

/-- For any finite nontrivial group `G`, `(powerGraph G).rainbowConnectionNumber = 1` if and only
if `G` is cyclic of prime-power order. -/
theorem rainbowConnectionNumber_powerGraph_eq_one_iff_of_nontrivial [Finite G] [Nontrivial G] :
    (powerGraph G).rainbowConnectionNumber = 1 ↔ IsCyclic G ∧ IsPrimePow (Nat.card G) :=
  SimpleGraph.rainbowConnectionNumber_eq_one_iff_of_nontrivial.trans
    powerGraph_eq_top_iff_of_nontrivial

variable (G) in
/-- Because `1` is a universal vertex of `Group.powerGraph G`, the star-graph bound yields
`(powerGraph G).rainbowConnectionNumber ≤ Nat.card G - 1` for every finite group `G`. -/
theorem rainbowConnectionNumber_powerGraph_le_card_sub_one [Finite G] :
    (powerGraph G).rainbowConnectionNumber ≤ ((Nat.card G - 1 : ℕ) : ℕ∞) := by
  have : Fintype G := Fintype.ofFinite G
  have hle : SimpleGraph.starGraph (1 : G) ≤ powerGraph G := by
    intro u v huv
    rw [SimpleGraph.starGraph_adj] at huv
    rcases huv.2 with rfl | rfl
    · exact powerGraph_adj_one_left.mpr huv.1.symm
    · exact powerGraph_adj_one_right.mpr huv.1
  calc
    (powerGraph G).rainbowConnectionNumber ≤
        (SimpleGraph.starGraph (1 : G)).rainbowConnectionNumber :=
      SimpleGraph.rainbowConnectionNumber_anti hle
    _ = ((Fintype.card G - 1 : ℕ) : ℕ∞) :=
      SimpleGraph.rainbowConnectionNumber_starGraph_of_fintype (1 : G)
    _ = ((Nat.card G - 1 : ℕ) : ℕ∞) := by rw [Nat.card_eq_fintype_card]

end ComparisonAndPendant

/-! ### Universal Star Coloring and Ma–Feng–Wang Upper Bound -/

section UniversalStarColoring

variable {G : Type*} [Group G]

private lemma mem_zpowers_iff_eq_one_or_self_of_orderOf_eq_two {x u : G} (hx : orderOf x = 2) :
    u ∈ Subgroup.zpowers x ↔ u = 1 ∨ u = x := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    rw [← zpow_mod_orderOf x k, hx]
    have h0 : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg k (by norm_num)
    have h2 : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos k (by norm_num)
    have hcases : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
    rcases hcases with h | h
    · left
      rw [show k % ((2 : ℕ) : ℤ) = 0 from h, zpow_zero]
    · right
      rw [show k % ((2 : ℕ) : ℤ) = 1 from h, zpow_one]
  · rintro (h | h)
    · rw [h]; exact one_mem _
    · rw [h]; exact Subgroup.mem_zpowers x

/-- Every non-identity element of a finite group that is not a maximal involution has a neighbor
in `Group.powerGraph G` which is also a non-identity non-maximal-involution. -/
private lemma exists_nonMaxInv_adj_of_nonMaxInv [Finite G] {w : G} (hw1 : w ≠ 1)
    (hwm : ¬ IsMaximalInvolution w) :
    ∃ w' : G, w' ≠ 1 ∧ ¬ IsMaximalInvolution w' ∧ (powerGraph G).Adj w w' := by
  by_cases hord : orderOf w = 2
  · rw [isMaximalInvolution_iff_forall_zpowers_eq] at hwm
    push Not at hwm
    obtain ⟨y, hwy, hne⟩ := hwm hord
    have hy1 : y ≠ 1 := by
      rintro rfl
      rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hwy
      exact hw1 hwy
    have hwy_ne : w ≠ y := fun h ↦ hne (h ▸ rfl)
    have hym : ¬ IsMaximalInvolution y := by
      intro hym
      rcases (mem_zpowers_iff_eq_one_or_self_of_orderOf_eq_two hym.orderOf_eq_two).mp hwy with
        rfl | rfl
      · exact hw1 rfl
      · exact hwy_ne rfl
    exact ⟨y, hy1, hym, powerGraph_adj.mpr ⟨hwy_ne, Or.inl hwy⟩⟩
  · have hinv_ne : w ≠ w⁻¹ := by
      intro heq
      have hsq : w ^ 2 = 1 := by
        calc
          w ^ 2 = w * w := sq w
          _ = w * w⁻¹ := congrArg (w * ·) heq
          _ = 1 := mul_inv_cancel w
      have hdvd : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      have hpos : 0 < orderOf w := orderOf_pos w
      have hne1 : orderOf w ≠ 1 := fun h1 ↦ hw1 (orderOf_eq_one_iff.mp h1)
      have hle : orderOf w ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hinv1 : w⁻¹ ≠ 1 := inv_ne_one.mpr hw1
    have hinvm : ¬ IsMaximalInvolution w⁻¹ := fun hm ↦
      hord (by simpa [orderOf_inv] using hm.orderOf_eq_two)
    have hadj : (powerGraph G).Adj w w⁻¹ :=
      powerGraph_adj.mpr ⟨hinv_ne, Or.inr ⟨-1, zpow_neg_one w⟩⟩
    exact ⟨w⁻¹, hinv1, hinvm, hadj⟩

/-- Max-cut bipartition on the non-identity non-maximal-involution vertices of a finite group:
there exists a `Fin 2`-coloring of `G` in which every non-identity non-maximal-involution vertex
has a power-graph neighbor of the same kind receiving the opposite color. -/
private lemma exists_bipartition_nonMaxInv [Finite G] :
    ∃ f : G → Fin 2, ∀ w : G, w ≠ 1 → ¬ IsMaximalInvolution w →
      ∃ w' : G, w' ≠ 1 ∧ ¬ IsMaximalInvolution w' ∧ (powerGraph G).Adj w w' ∧ f w ≠ f w' := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let R : Finset G := Finset.univ.filter fun x ↦ x ≠ 1 ∧ ¬ IsMaximalInvolution x
  let cutSet : (G → Fin 2) → Finset (G × G) := fun f ↦
    (R ×ˢ R).filter fun p ↦ (powerGraph G).Adj p.1 p.2 ∧ f p.1 ≠ f p.2
  obtain ⟨f, -, hfmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (G → Fin 2)) (fun g ↦ (cutSet g).card)
      ⟨fun _ ↦ 0, Finset.mem_univ _⟩
  refine ⟨f, fun w hw1 hwm ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hsame : ∀ y ∈ R, (powerGraph G).Adj w y → f w = f y := by
    intro y hy hadj
    have hy' := (Finset.mem_filter.mp hy).2
    exact hnone y hy'.1 hy'.2 hadj
  let opp : Fin 2 := if f w = 0 then 1 else 0
  have hopp : opp ≠ f w := by
    dsimp only [opp]
    split_ifs with h0
    · rw [h0]; decide
    · intro heq; exact h0 heq.symm
  let f' : G → Fin 2 := Function.update f w opp
  have hsub : cutSet f ⊆ cutSet f' := by
    intro p hp
    simp only [cutSet, Finset.mem_filter, Finset.mem_product] at hp ⊢
    refine ⟨hp.1, hp.2.1, ?_⟩
    have h1ne : p.1 ≠ w := by
      rintro rfl
      exact hp.2.2 (hsame p.2 hp.1.2 hp.2.1)
    have h2ne : p.2 ≠ w := by
      rintro rfl
      exact hp.2.2 (hsame p.1 hp.1.1 hp.2.1.symm).symm
    simpa [f', Function.update_of_ne h1ne, Function.update_of_ne h2ne] using hp.2.2
  obtain ⟨w', hw'1, hw'm, hadj⟩ := exists_nonMaxInv_adj_of_nonMaxInv hw1 hwm
  have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw1, hwm⟩
  have hw'R : w' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ w', hw'1, hw'm⟩
  have hmem' : (w, w') ∈ cutSet f' := by
    simp only [cutSet, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hwR, hw'R⟩, hadj, ?_⟩
    have hne : w' ≠ w := hadj.ne.symm
    rw [show f' w = opp from Function.update_self w opp f,
      show f' w' = f w' from Function.update_of_ne hne opp f, ← hsame w' hw'R hadj]
    exact hopp
  have hnotmem : (w, w') ∉ cutSet f := by
    simp only [cutSet, Finset.mem_filter, Finset.mem_product]
    rintro ⟨-, -, hne⟩
    exact hne (hsame w' hw'R hadj)
  have hlt : (cutSet f).card < (cutSet f').card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnotmem (h ▸ hmem')⟩)
  exact not_lt_of_ge (hfmax f' (Finset.mem_univ f')) hlt

private lemma isRainbow_three_step {V α : Type*} {G : SimpleGraph V} {u a b v : V}
    (h₁ : G.Adj u a) (h₂ : G.Adj a b) (h₃ : G.Adj b v) (c : G.EdgeLabeling α)
    (h12 : c ⟨s(u, a), h₁⟩ ≠ c ⟨s(a, b), h₂⟩) (h13 : c ⟨s(u, a), h₁⟩ ≠ c ⟨s(b, v), h₃⟩)
    (h23 : c ⟨s(a, b), h₂⟩ ≠ c ⟨s(b, v), h₃⟩) :
    (SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ h₃.toWalk)).IsRainbow c := by
  change (SimpleGraph.Walk.cons h₁
    (SimpleGraph.Walk.cons h₂ (SimpleGraph.Walk.cons h₃ SimpleGraph.Walk.nil))).IsRainbow c
  simp [h12, h13, h23]

variable (G) in
/-- **Ma–Feng–Wang Universal Star Coloring**: the power graph of any finite group `G` is
`max 3 (maximalInvolutions G).ncard`-rainbow-connected. -/
theorem isKRainbowConnected_powerGraph_max [Finite G] :
    (powerGraph G).IsKRainbowConnected (max 3 (maximalInvolutions G).ncard) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set k := max 3 (maximalInvolutions G).ncard
  have hk3 : 3 ≤ k := le_max_left 3 _
  have hkm : (maximalInvolutions G).ncard ≤ k := le_max_right 3 _
  have hkpos : 0 < k := by omega
  have hcard : Fintype.card (maximalInvolutions G) ≤ Fintype.card (Fin k) := by
    rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]
    exact hkm
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨f, hf⟩ := exists_bipartition_nonMaxInv (G := G)
  let cStar : G → Fin k := fun x ↦
    if hx : IsMaximalInvolution x then emb ⟨x, hx⟩ else (f x).castLE (by omega)
  let colorPair : G → G → Fin k := fun x y ↦
    if x = 1 then cStar y else if y = 1 then cStar x else ⟨2, by omega⟩
  have hsymm : ∀ x y : G, colorPair x y = colorPair y x := by
    intro x y
    dsimp only [colorPair]
    by_cases hx : x = 1 <;> by_cases hy : y = 1 <;> simp [hx, hy]
  let c₀ : Sym2 G → Fin k := Sym2.lift ⟨colorPair, hsymm⟩
  have hc₀_one_right : ∀ x : G, x ≠ 1 → c₀ s(x, 1) = cStar x := fun x hx ↦ by
    change colorPair x 1 = cStar x
    simp [colorPair, hx]
  have hc₀_one_left : ∀ x : G, x ≠ 1 → c₀ s(1, x) = cStar x := fun x hx ↦ by
    change colorPair 1 x = cStar x
    simp [colorPair]
  have hc₀_ne_one : ∀ x y : G, x ≠ 1 → y ≠ 1 → c₀ s(x, y) = ⟨2, by omega⟩ := fun x y hx hy ↦ by
    change colorPair x y = ⟨2, by omega⟩
    simp [colorPair, hx, hy]
  let c : (powerGraph G).EdgeLabeling (Fin k) := SimpleGraph.EdgeLabeling.ofSym2 (powerGraph G) c₀
  have hstep : ∀ {u v : G}, u ≠ 1 → v ≠ 1 → ¬ IsMaximalInvolution v → cStar u = cStar v →
      ∃ p : (powerGraph G).Walk u v, p.IsRainbow c := by
    intro u v hu1 hv1 hvm hceq
    obtain ⟨v', hv'1, hv'm, hadj_vv', hfv⟩ := hf v hv1 hvm
    have h₁ : (powerGraph G).Adj u 1 := powerGraph_adj_one_right.mpr hu1
    have h₂ : (powerGraph G).Adj 1 v' := powerGraph_adj_one_left.mpr hv'1
    have h₃ : (powerGraph G).Adj v' v := hadj_vv'.symm
    refine ⟨SimpleGraph.Walk.cons h₁ (SimpleGraph.Walk.cons h₂ h₃.toWalk), ?_⟩
    apply isRainbow_three_step h₁ h₂ h₃ c
    · simp only [c, SimpleGraph.EdgeLabeling.ofSym2_apply, hc₀_one_right u hu1,
        hc₀_one_left v' hv'1, hceq]
      simp only [cStar, hvm, hv'm, ↓reduceDIte]
      intro heq
      exact hfv (Fin.ext (by simpa using congrArg Fin.val heq))
    · simp only [c, SimpleGraph.EdgeLabeling.ofSym2_apply, hc₀_one_right u hu1,
        hc₀_ne_one v' v hv'1 hv1, hceq]
      simp only [cStar, hvm, ↓reduceDIte]
      intro heq
      have hval : (f v).val = 2 := by simpa using congrArg Fin.val heq
      omega
    · simp only [c, SimpleGraph.EdgeLabeling.ofSym2_apply, hc₀_one_left v' hv'1,
        hc₀_ne_one v' v hv'1 hv1]
      simp only [cStar, hv'm, ↓reduceDIte]
      intro heq
      have hval : (f v').val = 2 := by simpa using congrArg Fin.val heq
      omega
  rw [SimpleGraph.isKRainbowConnected_iff_exists_sym2 hkpos]
  refine ⟨c₀, fun u v huv ↦ ?_⟩
  by_cases hu1 : u = 1
  · subst hu1
    have hadj : (powerGraph G).Adj 1 v := powerGraph_adj_one_left.mpr huv.symm
    exact ⟨hadj.toWalk, SimpleGraph.Walk.isRainbow_toWalk hadj _⟩
  · by_cases hv1 : v = 1
    · subst hv1
      have hadj : (powerGraph G).Adj u 1 := powerGraph_adj_one_right.mpr hu1
      exact ⟨hadj.toWalk, SimpleGraph.Walk.isRainbow_toWalk hadj _⟩
    · by_cases hceq : cStar u = cStar v
      · by_cases hvm : IsMaximalInvolution v
        · have hum : ¬ IsMaximalInvolution u := by
            intro hum
            simp only [cStar, hum, hvm, ↓reduceDIte] at hceq
            exact huv (congrArg Subtype.val (emb.injective hceq))
          obtain ⟨p, hp⟩ := hstep hv1 hu1 hum hceq.symm
          exact ⟨p.reverse, hp.reverse⟩
        · exact hstep hu1 hv1 hvm hceq
      · have h₁ : (powerGraph G).Adj u 1 := powerGraph_adj_one_right.mpr hu1
        have h₂ : (powerGraph G).Adj 1 v := powerGraph_adj_one_left.mpr hv1
        refine ⟨SimpleGraph.Walk.cons h₁ h₂.toWalk,
          (SimpleGraph.Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
        simpa [SimpleGraph.EdgeLabeling.ofSym2_apply, hc₀_one_right u hu1,
          hc₀_one_left v hv1] using hceq

variable (G) in
/-- For every finite group `G`, the rainbow connection number of `Group.powerGraph G` is at most
`max 3 (maximalInvolutions G).ncard`. -/
theorem rainbowConnectionNumber_powerGraph_le_max [Finite G] :
    (powerGraph G).rainbowConnectionNumber ≤ max (3 : ℕ∞) (maximalInvolutions G).ncard := by
  have hmax : ((max 3 (maximalInvolutions G).ncard : ℕ) : ℕ∞) =
      max (3 : ℕ∞) (maximalInvolutions G).ncard := by
    rcases le_total 3 (maximalInvolutions G).ncard with h | h
    · have h' : (3 : ℕ∞) ≤ (maximalInvolutions G).ncard := by exact_mod_cast h
      rw [max_eq_right h, max_eq_right h']
    · have h' : ((maximalInvolutions G).ncard : ℕ∞) ≤ 3 := by exact_mod_cast h
      rw [max_eq_left h, max_eq_left h']
      rfl
  exact hmax ▸ (isKRainbowConnected_powerGraph_max G).rainbowConnectionNumber_le

variable (G) in
/-- For every finite group `G`, the rainbow connection number of `Group.enhancedPowerGraph G` is
at most `max 3 (maximalInvolutions G).ncard`. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_le_max [Finite G] :
    (enhancedPowerGraph G).rainbowConnectionNumber ≤ max (3 : ℕ∞) (maximalInvolutions G).ncard :=
  (rainbowConnectionNumber_enhancedPowerGraph_le_powerGraph G).trans
    (rainbowConnectionNumber_powerGraph_le_max G)

/-- If a finite group `G` has at most `2` maximal involutions, then
`(powerGraph G).rainbowConnectionNumber ≤ 3`. -/
theorem rainbowConnectionNumber_powerGraph_le_three [Finite G]
    (h : (maximalInvolutions G).ncard ≤ 2) :
    (powerGraph G).rainbowConnectionNumber ≤ 3 := by
  have hle : ((maximalInvolutions G).ncard : ℕ∞) ≤ 3 :=
    Nat.cast_le.mpr (h.trans (by decide))
  exact (rainbowConnectionNumber_powerGraph_le_max G).trans (max_le le_rfl hle)

/-- If a finite group `G` has at most `2` maximal involutions, then
`(enhancedPowerGraph G).rainbowConnectionNumber ≤ 3`. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_le_three [Finite G]
    (h : (maximalInvolutions G).ncard ≤ 2) :
    (enhancedPowerGraph G).rainbowConnectionNumber ≤ 3 :=
  (rainbowConnectionNumber_enhancedPowerGraph_le_powerGraph G).trans
    (rainbowConnectionNumber_powerGraph_le_three h)

/-- If a finite group `G` has at least `3` maximal involutions, then the rainbow connection number
of `Group.powerGraph G` equals `(maximalInvolutions G).ncard`. -/
theorem rainbowConnectionNumber_powerGraph_eq_ncard_maximalInvolutions [Finite G]
    (h : 3 ≤ (maximalInvolutions G).ncard) :
    (powerGraph G).rainbowConnectionNumber = (maximalInvolutions G).ncard := by
  refine le_antisymm ?_ (ncard_maximalInvolutions_le_rainbowConnectionNumber_powerGraph G)
  have h3 : (3 : ℕ∞) ≤ (maximalInvolutions G).ncard := by exact_mod_cast h
  exact (rainbowConnectionNumber_powerGraph_le_max G).trans (max_le h3 le_rfl)

/-- If a finite group `G` has at least `3` maximal involutions, then the rainbow connection number
of `Group.enhancedPowerGraph G` equals `(maximalInvolutions G).ncard`. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_eq_ncard_maximalInvolutions [Finite G]
    (h : 3 ≤ (maximalInvolutions G).ncard) :
    (enhancedPowerGraph G).rainbowConnectionNumber = (maximalInvolutions G).ncard := by
  refine le_antisymm ?_ (ncard_maximalInvolutions_le_rainbowConnectionNumber_enhancedPowerGraph G)
  have h3 : (3 : ℕ∞) ≤ (maximalInvolutions G).ncard := by exact_mod_cast h
  exact (rainbowConnectionNumber_enhancedPowerGraph_le_max G).trans (max_le h3 le_rfl)

end UniversalStarColoring

/-! ### Finite Cyclic Power Graph Upper Bound -/

section CyclicPowerGraph

variable {G : Type*} [Group G]

private lemma le_mul_totient_sq (n : ℕ) (hn : 0 < n) :
    n ≤ (if Even n then 2 else 1) * (Nat.totient n) ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hn (lt_irrefl 0)
  | one => simp
  | prime_pow p k hp hk =>
    rw [Nat.totient_prime_pow hp hk]
    rcases hp.eq_two_or_odd' with rfl | hodd
    · have heven : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 hk.ne')
      simp only [heven, ↓reduceIte]
      have h1 : 2 ^ (k - 1) * (2 - 1) = 2 ^ (k - 1) := by simp
      rw [h1, sq, ← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · have hnot : ¬ Even (p ^ k) := by
        rw [Nat.not_even_iff_odd]
        exact hodd.pow
      simp only [hnot, ↓reduceIte, one_mul, mul_pow]
      have hp3 : 3 ≤ p := by
        have hp2 := hp.two_le
        have hne2 : p ≠ 2 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hodd) even_two
        omega
      have hsq : p ≤ (p - 1) ^ 2 := by
        calc
          p ≤ (p - 1) * 2 := by omega
          _ ≤ (p - 1) * (p - 1) := Nat.mul_le_mul_left (p - 1) (by omega)
          _ = (p - 1) ^ 2 := (sq (p - 1)).symm
      calc
        p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
        _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := by
          refine Nat.mul_le_mul ?_ hsq
          rw [sq]
          exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hha := iha ha0
    have hhb := ihb hb0
    rw [Nat.totient_mul hcop, mul_pow]
    by_cases hae : Even a
    · have hbo : ¬ Even b := by
        intro hbe
        have h2a : 2 ∣ a := even_iff_two_dvd.mp hae
        have h2b : 2 ∣ b := even_iff_two_dvd.mp hbe
        have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
        rw [hcop.gcd_eq_one] at h2g
        omega
      have hab : Even (a * b) := hae.mul_right b
      simp only [hae, ↓reduceIte] at hha
      simp only [hbo, ↓reduceIte, one_mul] at hhb
      simp only [hab, ↓reduceIte]
      calc
        a * b ≤ 2 * a.totient ^ 2 * b.totient ^ 2 := Nat.mul_le_mul hha hhb
        _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := Nat.mul_assoc 2 _ _
    · by_cases hbe : Even b
      · have hab : Even (a * b) := hbe.mul_left a
        simp only [hae, ↓reduceIte, one_mul] at hha
        simp only [hbe, ↓reduceIte] at hhb
        simp only [hab, ↓reduceIte]
        calc
          a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul hha hhb
          _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by
            rw [Nat.mul_left_comm]
      · have hab : ¬ Even (a * b) := by
          rw [Nat.not_even_iff_odd] at hae hbe ⊢
          exact hae.mul hbe
        simp only [hae, ↓reduceIte, one_mul] at hha
        simp only [hbe, ↓reduceIte, one_mul] at hhb
        simp only [hab, ↓reduceIte, one_mul]
        exact Nat.mul_le_mul hha hhb

private lemma sq_le_two_pow_of_ne_three (t : ℕ) (ht : t ≠ 3) : t ^ 2 ≤ 2 ^ t := by
  induction t with
  | zero => simp
  | succ m ih =>
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with
      rfl | rfl | rfl | rfl | hm4
    · norm_num
    · norm_num
    · exact absurd rfl ht
    · norm_num
    · have ihm : m ^ 2 ≤ 2 ^ m := ih (by omega)
      have h2m : 2 * m + 1 ≤ m ^ 2 := by
        calc
          2 * m + 1 ≤ 3 * m := by omega
          _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
          _ = m ^ 2 := (sq m).symm
      calc
        (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by
          rw [sq, sq, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
          omega
        _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left h2m (m ^ 2)
        _ = 2 * m ^ 2 := by omega
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ihm
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

private lemma le_two_pow_totient_succ (n : ℕ) (hn : 0 < n) : n ≤ 2 ^ (Nat.totient n + 1) := by
  have h1 : n ≤ 2 * (Nat.totient n) ^ 2 := by
    have h := le_mul_totient_sq n hn
    split_ifs at h
    · exact h
    · omega
  have hne3 : Nat.totient n ≠ 3 := by
    rcases (show n = 1 ∨ n = 2 ∨ 2 < n by omega) with rfl | rfl | hn2
    · norm_num
    · norm_num
    · intro h3
      have hev := Nat.totient_even hn2
      rw [h3] at hev
      obtain ⟨k, hk⟩ := hev
      omega
  have h2 : (Nat.totient n) ^ 2 ≤ 2 ^ (Nat.totient n) := sq_le_two_pow_of_ne_three _ hne3
  calc
    n ≤ 2 * (Nat.totient n) ^ 2 := h1
    _ ≤ 2 * 2 ^ (Nat.totient n) := Nat.mul_le_mul_left 2 h2
    _ = 2 ^ (Nat.totient n + 1) := by rw [pow_succ']

variable (G) in
/-- Every finite cyclic group `G` has a `2`-rainbow-connected power graph. -/
theorem isKRainbowConnected_powerGraph_two_of_isCyclic [Finite G] [IsCyclic G] :
    (powerGraph G).IsKRainbowConnected 2 := by
  by_cases hsub : Subsingleton G
  · exact SimpleGraph.isKRainbowConnected_of_subsingleton (powerGraph G) 2
  · classical
    have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    have : Fintype G := Fintype.ofFinite G
    let gens : Finset G := Finset.univ.filter fun g : G ↦ orderOf g = Fintype.card G
    let U : Finset G := insert 1 gens
    have hcard_gt : 1 < Fintype.card G := Fintype.one_lt_card
    have h1notmem : (1 : G) ∉ gens := by
      simp only [gens, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_one]
      omega
    have hgens_card : gens.card = Nat.totient (Fintype.card G) :=
      IsCyclic.card_orderOf_eq_totient dvd_rfl
    have hU_card : U.card = Nat.totient (Fintype.card G) + 1 := by
      rw [Finset.card_insert_of_notMem h1notmem, hgens_card, add_comm]
    have hU_univ : ∀ u ∈ U, ∀ v : G, u ≠ v → (powerGraph G).Adj u v := by
      intro u hu v huv
      rcases Finset.mem_insert.mp hu with rfl | hgen
      · exact powerGraph_adj_one_left.mpr huv.symm
      · have hord : orderOf u = Fintype.card G := (Finset.mem_filter.mp hgen).2
        have htop : Subgroup.zpowers u = ⊤ := by
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card]
        exact powerGraph_adj.mpr ⟨huv, Or.inr (htop.symm ▸ Subgroup.mem_top v)⟩
    have hcard_le : Fintype.card {x : G // x ∉ U} ≤ Fintype.card (U → Fin 2) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hU_card]
      calc
        Fintype.card {x : G // x ∉ U} ≤ Fintype.card G := Fintype.card_subtype_le _
        _ ≤ 2 ^ (Nat.totient (Fintype.card G) + 1) :=
          le_two_pow_totient_succ (Fintype.card G) Fintype.card_pos
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hcard_le
    let colorPair : G → G → Fin 2 := fun x y ↦
      if hx : x ∈ U then
        if hy : y ∈ U then 0 else enc ⟨y, hy⟩ ⟨x, hx⟩
      else
        if hy : y ∈ U then enc ⟨x, hx⟩ ⟨y, hy⟩ else 0
    have hsymm : ∀ x y : G, colorPair x y = colorPair y x := by
      intro x y
      dsimp only [colorPair]
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [hx, hy]
    let c₀ : Sym2 G → Fin 2 := Sym2.lift ⟨colorPair, hsymm⟩
    rw [SimpleGraph.isKRainbowConnected_iff_exists_sym2 (by decide)]
    refine ⟨c₀, fun u v huv ↦ ?_⟩
    by_cases hu : u ∈ U
    · have hadj : (powerGraph G).Adj u v := hU_univ u hu v huv
      exact ⟨hadj.toWalk, SimpleGraph.Walk.isRainbow_toWalk hadj _⟩
    · by_cases hv : v ∈ U
      · have hadj : (powerGraph G).Adj u v := (hU_univ v hv u huv.symm).symm
        exact ⟨hadj.toWalk, SimpleGraph.Walk.isRainbow_toWalk hadj _⟩
      · have hne_enc : enc ⟨u, hu⟩ ≠ enc ⟨v, hv⟩ := fun heq ↦
          huv (congrArg Subtype.val (enc.injective heq))
        have hex : ∃ w : U, enc ⟨u, hu⟩ w ≠ enc ⟨v, hv⟩ w := by
          by_contra hall
          push Not at hall
          exact hne_enc (funext hall)
        obtain ⟨⟨w, hw⟩, hdiff⟩ := hex
        have h₁ : (powerGraph G).Adj u w := (hU_univ w hw u fun h ↦ hu (h ▸ hw)).symm
        have h₂ : (powerGraph G).Adj w v := hU_univ w hw v fun h ↦ hv (h ▸ hw)
        refine ⟨SimpleGraph.Walk.cons h₁ h₂.toWalk,
          (SimpleGraph.Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
        simp only [SimpleGraph.EdgeLabeling.ofSym2_apply]
        change colorPair u w ≠ colorPair w v
        simpa [colorPair, hu, hv, hw] using hdiff

variable (G) in
/-- Every finite cyclic group `G` satisfies `(powerGraph G).rainbowConnectionNumber ≤ 2`. -/
theorem rainbowConnectionNumber_powerGraph_le_two_of_isCyclic [Finite G] [IsCyclic G] :
    (powerGraph G).rainbowConnectionNumber ≤ 2 :=
  (isKRainbowConnected_powerGraph_two_of_isCyclic G).rainbowConnectionNumber_le

/-- A finite nontrivial cyclic group of prime-power order has power-graph rainbow connection
number `1`. -/
theorem rainbowConnectionNumber_powerGraph_eq_one_of_isCyclic_of_isPrimePow
    [Finite G] [Nontrivial G] [IsCyclic G] (hpp : IsPrimePow (Nat.card G)) :
    (powerGraph G).rainbowConnectionNumber = 1 :=
  rainbowConnectionNumber_powerGraph_eq_one_iff_of_nontrivial.mpr ⟨‹IsCyclic G›, hpp⟩

/-- A finite nontrivial cyclic group whose order is not a prime power has power-graph rainbow
connection number `2`. -/
theorem rainbowConnectionNumber_powerGraph_eq_two_of_isCyclic_of_not_isPrimePow
    [Finite G] [Nontrivial G] [IsCyclic G] (hnp : ¬ IsPrimePow (Nat.card G)) :
    (powerGraph G).rainbowConnectionNumber = 2 := by
  refine le_antisymm (rainbowConnectionNumber_powerGraph_le_two_of_isCyclic G) ?_
  have hne1 : (powerGraph G).rainbowConnectionNumber ≠ 1 := fun h1 ↦
    hnp (rainbowConnectionNumber_powerGraph_eq_one_iff_of_nontrivial.mp h1).2
  have h1le : (1 : ℕ∞) ≤ (powerGraph G).rainbowConnectionNumber :=
    SimpleGraph.one_le_rainbowConnectionNumber (powerGraph G)
  have h1lt : (1 : ℕ∞) < (powerGraph G).rainbowConnectionNumber :=
    lt_of_le_of_ne h1le hne1.symm
  exact (ENat.add_one_le_iff (ENat.natCast_ne_top 1)).mpr h1lt

end CyclicPowerGraph

/-! ### Maximal-Involution Lower Bound and Ma–Feng–Wang Classification -/

section MaFengWang

variable {G : Type*} [Group G]

private lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

/-- Any finite group of order at least `3` possessing a maximal involution satisfies
`3 ≤ (powerGraph G).rainbowConnectionNumber`. -/
theorem three_le_rainbowConnectionNumber_powerGraph_of_maximalInvolutions_nonempty [Finite G]
    (hne : (maximalInvolutions G).Nonempty) (hcard : 3 ≤ Nat.card G) :
    (3 : ℕ∞) ≤ (powerGraph G).rainbowConnectionNumber := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨u, hu⟩ := hne
  have hu_max : IsMaximalInvolution u := hu
  have hcard_fin : 3 ≤ Fintype.card G := by rwa [← Nat.card_eq_fintype_card]
  have hex_x0 : ∃ x₀ : G, x₀ ≠ 1 ∧ x₀ ≠ u := by
    have hlt : ({1, u} : Finset G).card < (Finset.univ : Finset G).card := by
      have hle2 : ({1, u} : Finset G).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ]
      omega
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₀
    exact ⟨x₀, hx₀.1, hx₀.2⟩
  obtain ⟨x₀, hx₀1, hx₀u⟩ := hex_x0
  have hord_ne1 : orderOf x₀ ≠ 1 := fun h1 ↦ hx₀1 (orderOf_eq_one_iff.mp h1)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hord_ne1
  let x : G := x₀ ^ (orderOf x₀ / p)
  have hx_ord : orderOf x = p := by
    have hpos : 0 < orderOf x₀ := orderOf_pos x₀
    have hdiv_pos : 0 < orderOf x₀ / p := Nat.div_pos (Nat.le_of_dvd hpos hpdvd) hp.pos
    have hdiv_lt : orderOf x₀ / p < orderOf x₀ := Nat.div_lt_self hpos hp.one_lt
    have hx_ne1 : x ≠ 1 := by
      intro h1
      have hle : orderOf x₀ ≤ orderOf x₀ / p :=
        Nat.le_of_dvd hdiv_pos (orderOf_dvd_of_pow_eq_one h1)
      omega
    have hx_pow : x ^ p = 1 := by
      dsimp only [x]
      rw [← pow_mul, Nat.div_mul_cancel hpdvd, pow_orderOf_eq_one]
    have : Fact p.Prime := ⟨hp⟩
    exact orderOf_eq_prime hx_pow hx_ne1
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx_ord
    exact hp.ne_one hx_ord.symm
  have hxu : x ≠ u := by
    intro heq
    have hu_mem : u ∈ Subgroup.zpowers x₀ := heq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers x₀) _
    have hzpeq : Subgroup.zpowers u = Subgroup.zpowers x₀ := hu_max.zpowers_eq_of_mem hu_mem
    have hx₀_mem : x₀ ∈ Subgroup.zpowers u := hzpeq ▸ Subgroup.mem_zpowers x₀
    rcases (mem_zpowers_iff_eq_one_or_self_of_orderOf_eq_two hu_max.orderOf_eq_two).mp hx₀_mem with
      h | h
    · exact hx₀1 h
    · exact hx₀u h
  let y : G := x * u
  have hy1 : y ≠ 1 := by
    intro h1
    have hxeq : x = u⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [hu_max.inv_eq_self] at hxeq
    exact hxu hxeq
  have hyu : y ≠ u := fun h ↦ hx1 (mul_eq_right.mp h)
  have hxy : x ≠ y := fun h ↦ hu_max.ne_one (mul_eq_left.mp h.symm)
  have hnadj_ux : ¬ (powerGraph G).Adj u x := fun hadj ↦
    hx1 (eq_one_of_powerGraph_adj_of_isMaximalInvolution hu_max hadj)
  have hnadj_uy : ¬ (powerGraph G).Adj u y := fun hadj ↦
    hy1 (eq_one_of_powerGraph_adj_of_isMaximalInvolution hu_max hadj)
  have hnadj_xy : ¬ (powerGraph G).Adj x y := by
    intro hadj
    rcases hadj.2 with hxy_mem | hyx_mem
    · have hu_mem : u ∈ Subgroup.zpowers y := by
        have h : x⁻¹ * y ∈ Subgroup.zpowers y :=
          mul_mem (inv_mem hxy_mem) (Subgroup.mem_zpowers y)
        simpa [y] using h
      have hzpeq : Subgroup.zpowers u = Subgroup.zpowers y := hu_max.zpowers_eq_of_mem hu_mem
      have hy_mem : y ∈ Subgroup.zpowers u := hzpeq ▸ Subgroup.mem_zpowers y
      rcases (mem_zpowers_iff_eq_one_or_self_of_orderOf_eq_two hu_max.orderOf_eq_two).mp hy_mem
        with h | h
      · exact hy1 h
      · exact hyu h
    · have hu_mem : u ∈ Subgroup.zpowers x := by
        have h : x⁻¹ * y ∈ Subgroup.zpowers x :=
          mul_mem (inv_mem (Subgroup.mem_zpowers x)) hyx_mem
        simpa [y] using h
      have hzpeq : Subgroup.zpowers u = Subgroup.zpowers x := hu_max.zpowers_eq_of_mem hu_mem
      have hx_mem : x ∈ Subgroup.zpowers u := hzpeq ▸ Subgroup.mem_zpowers x
      rcases (mem_zpowers_iff_eq_one_or_self_of_orderOf_eq_two hu_max.orderOf_eq_two).mp hx_mem
        with h | h
      · exact hx1 h
      · exact hxu h
  have hcommon_xy : ∀ z : G, (powerGraph G).Adj x z → (powerGraph G).Adj y z → z = 1 := by
    intro z hxz hyz
    by_contra hz1
    have hx_in_z : x ∈ Subgroup.zpowers z := by
      rcases hxz.2 with h | h
      · exact h
      · have hdvd : orderOf z ∣ p := hx_ord ▸ orderOf_dvd_of_mem_zpowers h
        have hne1 : orderOf z ≠ 1 := fun h1 ↦ hz1 (orderOf_eq_one_iff.mp h1)
        have hord_z : orderOf z = p := ((hp.dvd_iff_eq hne1).mp hdvd).symm
        have hle : Subgroup.zpowers z ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr h
        have hcard_eq : Nat.card (Subgroup.zpowers z) = Nat.card (Subgroup.zpowers x) := by
          rw [Nat.card_zpowers, Nat.card_zpowers, hord_z, hx_ord]
        have hzpeq : Subgroup.zpowers z = Subgroup.zpowers x := by
          apply SetLike.coe_injective
          exact Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) hle
            (by simpa [Nat.card_eq_fintype_card] using hcard_eq.ge)
        exact hzpeq.symm ▸ Subgroup.mem_zpowers x
    rcases hyz.2 with hy_in_z | hz_in_y
    · have hu_mem : u ∈ Subgroup.zpowers z := by
        have h : x⁻¹ * y ∈ Subgroup.zpowers z := mul_mem (inv_mem hx_in_z) hy_in_z
        simpa [y] using h
      have hzpeq : Subgroup.zpowers u = Subgroup.zpowers z := hu_max.zpowers_eq_of_mem hu_mem
      have hx_mem : x ∈ Subgroup.zpowers u := hzpeq ▸ hx_in_z
      rcases (mem_zpowers_iff_eq_one_or_self_of_orderOf_eq_two hu_max.orderOf_eq_two).mp hx_mem
        with h | h
      · exact hx1 h
      · exact hxu h
    · have hx_in_y : x ∈ Subgroup.zpowers y :=
        (Subgroup.zpowers_le.mpr hz_in_y) hx_in_z
      exact hnadj_xy (powerGraph_adj.mpr ⟨hxy, Or.inl hx_in_y⟩)
  exact SimpleGraph.three_le_rainbowConnectionNumber_of_unique_common_adj
    hxu.symm hyu.symm hxy hnadj_ux hnadj_uy hnadj_xy
    (fun _ h _ ↦ eq_one_of_powerGraph_adj_of_isMaximalInvolution hu_max h)
    (fun _ h _ ↦ eq_one_of_powerGraph_adj_of_isMaximalInvolution hu_max h)
    hcommon_xy

/-- **Ma–Feng–Wang Classification (1 or 2 maximal involutions)**: if `G` is a finite group with
`3 ≤ Nat.card G` and `1 ≤ (maximalInvolutions G).ncard ≤ 2`, then
`(powerGraph G).rainbowConnectionNumber = 3`. -/
theorem rainbowConnectionNumber_powerGraph_eq_three [Finite G]
    (hne : (maximalInvolutions G).Nonempty) (hle : (maximalInvolutions G).ncard ≤ 2)
    (hcard : 3 ≤ Nat.card G) :
    (powerGraph G).rainbowConnectionNumber = 3 :=
  le_antisymm (rainbowConnectionNumber_powerGraph_le_three hle)
    (three_le_rainbowConnectionNumber_powerGraph_of_maximalInvolutions_nonempty hne hcard)

/-- **Ma–Feng–Wang Classification (nonempty maximal involutions, `max` form)**: if `G` is a finite
group with `3 ≤ Nat.card G` and at least one maximal involution, then
`(powerGraph G).rainbowConnectionNumber = max 3 (maximalInvolutions G).ncard`. -/
theorem rainbowConnectionNumber_powerGraph_eq_max_of_maximalInvolutions_nonempty [Finite G]
    (hne : (maximalInvolutions G).Nonempty) (hcard : 3 ≤ Nat.card G) :
    (powerGraph G).rainbowConnectionNumber = max (3 : ℕ∞) (maximalInvolutions G).ncard :=
  le_antisymm (rainbowConnectionNumber_powerGraph_le_max G)
    (max_le (three_le_rainbowConnectionNumber_powerGraph_of_maximalInvolutions_nonempty hne hcard)
      (ncard_maximalInvolutions_le_rainbowConnectionNumber_powerGraph G))

/-- **Ma–Feng–Wang Classification (nonempty maximal involutions, branch form)**: if `G` is a
finite group with `3 ≤ Nat.card G` and at least one maximal involution, then
`(powerGraph G).rainbowConnectionNumber` equals `3` when `(maximalInvolutions G).ncard ≤ 2` and
equals `(maximalInvolutions G).ncard` otherwise. -/
theorem rainbowConnectionNumber_powerGraph_eq_if_of_maximalInvolutions_nonempty [Finite G]
    (hne : (maximalInvolutions G).Nonempty) (hcard : 3 ≤ Nat.card G) :
    (powerGraph G).rainbowConnectionNumber =
      if (maximalInvolutions G).ncard ≤ 2 then 3 else ((maximalInvolutions G).ncard : ℕ∞) := by
  split_ifs with hle
  · exact rainbowConnectionNumber_powerGraph_eq_three hne hle hcard
  · exact rainbowConnectionNumber_powerGraph_eq_ncard_maximalInvolutions (by omega)

/-- **Ma–Feng–Wang Classification (noncyclic group without maximal involutions)**: if `G` is a
finite noncyclic group with no maximal involutions, then `(powerGraph G).rainbowConnectionNumber`
equals `2` or `3`. -/
theorem rainbowConnectionNumber_powerGraph_eq_two_or_three [Finite G]
    (hempty : maximalInvolutions G = ∅) (hncyc : ¬ IsCyclic G) :
    (powerGraph G).rainbowConnectionNumber = 2 ∨ (powerGraph G).rainbowConnectionNumber = 3 := by
  have hnt : Nontrivial G := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    exact hncyc isCyclic_of_subsingleton
  have h1le : (1 : ℕ∞) ≤ (powerGraph G).rainbowConnectionNumber :=
    SimpleGraph.one_le_rainbowConnectionNumber (powerGraph G)
  have hne1 : (powerGraph G).rainbowConnectionNumber ≠ 1 := fun h1 ↦
    hncyc (rainbowConnectionNumber_powerGraph_eq_one_iff_of_nontrivial.mp h1).1
  have h2le : (2 : ℕ∞) ≤ (powerGraph G).rainbowConnectionNumber :=
    (ENat.add_one_le_iff (ENat.natCast_ne_top 1)).mpr (lt_of_le_of_ne h1le hne1.symm)
  have hle3 : (powerGraph G).rainbowConnectionNumber ≤ 3 :=
    rainbowConnectionNumber_powerGraph_le_three (by simp [hempty])
  have hne_top : (powerGraph G).rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_powerGraph_ne_top G
  set m := (powerGraph G).rainbowConnectionNumber.toNat
  have hm : (m : ℕ∞) = (powerGraph G).rainbowConnectionNumber := ENat.natCast_toNat hne_top
  rw [← hm] at h2le hle3 ⊢
  have h2m : 2 ≤ m := by exact_mod_cast h2le
  have hm3 : m ≤ 3 := by exact_mod_cast hle3
  rcases (show m = 2 ∨ m = 3 by omega) with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

end MaFengWang

/-! ### Concrete Evaluations -/

section ConcreteEvaluations

private lemma zmod_six_isCyclic : IsCyclic (Multiplicative (ZMod 6)) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨Multiplicative.ofAdd (1 : ZMod 6), (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℤ) • (1 : ZMod 6)) = x
  simp

private lemma zmod_six_nontrivial : Nontrivial (Multiplicative (ZMod 6)) :=
  ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1,
    fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide)⟩⟩

/-- Concrete evaluation: the enhanced power graph of `Multiplicative (ZMod 6)` has rainbow
connection number `1`. -/
theorem rainbowConnectionNumber_enhancedPowerGraph_zmod_six :
    (enhancedPowerGraph (Multiplicative (ZMod 6))).rainbowConnectionNumber = 1 := by
  have : Fintype (Multiplicative (ZMod 6)) := Fintype.ofEquiv (ZMod 6) Multiplicative.ofAdd
  have : Nontrivial (Multiplicative (ZMod 6)) := zmod_six_nontrivial
  have : IsCyclic (Multiplicative (ZMod 6)) := zmod_six_isCyclic
  exact rainbowConnectionNumber_enhancedPowerGraph_eq_one_iff_of_nontrivial.mpr ‹_›

/-- Concrete evaluation: the power graph of `Multiplicative (ZMod 6)` has rainbow connection
number `2`, witnessing strict separation from `(enhancedPowerGraph _).rainbowConnectionNumber`. -/
theorem rainbowConnectionNumber_powerGraph_zmod_six :
    (powerGraph (Multiplicative (ZMod 6))).rainbowConnectionNumber = 2 := by
  have : Fintype (Multiplicative (ZMod 6)) := Fintype.ofEquiv (ZMod 6) Multiplicative.ofAdd
  have : Nontrivial (Multiplicative (ZMod 6)) := zmod_six_nontrivial
  have : IsCyclic (Multiplicative (ZMod 6)) := zmod_six_isCyclic
  refine rainbowConnectionNumber_powerGraph_eq_two_of_isCyclic_of_not_isPrimePow ?_
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard, isPrimePow_nat_iff]
  rintro ⟨p, k, hp, hk, hpk⟩
  have h2dvd : 2 ∣ p ^ k := hpk.symm ▸ (by decide : 2 ∣ 6)
  have h3dvd : 3 ∣ p ^ k := hpk.symm ▸ (by decide : 3 ∣ 6)
  have h2p : p = 2 := (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)
  have h3p : p = 3 :=
    (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3dvd)
  omega

end ConcreteEvaluations

end Group
