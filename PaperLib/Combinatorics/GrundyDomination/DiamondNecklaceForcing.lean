module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.DiamondNecklace
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Zero Forcing and Independence Bounds for Diamond-Necklaces

This module establishes a propagation principle for the zero forcing closure and derives explicit
upper bounds on the zero forcing number and lower bounds on the independence number of the
diamond-necklace graph `SimpleGraph.diamondNecklace k`.

All proofs use only standard Lean axioms.

## Main Results

- `SimpleGraph.mem_zeroForcingClosure_of_forall_adj_ne_mem`: single-step propagation inside the
  zero forcing closure of a finite graph.
- `SimpleGraph.zeroForcingNumber_diamondNecklace_le`: for `k ≥ 2`,
  `Z(diamondNecklace k) ≤ k + 2`.
- `SimpleGraph.le_indepNum_diamondNecklace`: for `k ≥ 2`,
  `k + ⌊k / 2⌋ ≤ α(diamondNecklace k)`.
- `SimpleGraph.three_mul_zeroForcingNumber_diamondNecklace_le`: for `k ≥ 3`,
  `3 * Z(diamondNecklace k) ≤ |V| + 3`.
- `SimpleGraph.zeroForcingNumber_le_indepNum_diamondNecklace`: for `k ≥ 4`,
  `Z(diamondNecklace k) ≤ α(diamondNecklace k)`.
-/

public section

namespace SimpleGraph

/-- If `u` belongs to the zero forcing closure of `B` in a finite graph `G`, `u` is adjacent
to `v`, and every neighbor of `u` other than `v` already belongs to the zero forcing closure
of `B`, then `v` also belongs to the zero forcing closure of `B`. -/
theorem mem_zeroForcingClosure_of_forall_adj_ne_mem {V : Type*} [Finite V]
    {G : SimpleGraph V} {B : Set V} {u v : V}
    (hu : u ∈ G.zeroForcingClosure B) (huv : G.Adj u v)
    (huniq : ∀ w, G.Adj u w → w ≠ v → w ∈ G.zeroForcingClosure B) :
    v ∈ G.zeroForcingClosure B := by
  by_cases hv : v ∈ G.zeroForcingClosure B
  · exact hv
  · have hzf : G.ZeroForces (G.zeroForcingClosure B) u v := by
      rw [zeroForces_iff]
      refine ⟨hu, hv, huv, fun w huw hw ↦ ?_⟩
      by_contra hne
      exact hw (huniq w huw hne)
    rw [← G.zeroForcingStep_zeroForcingClosure B, mem_zeroForcingStep]
    exact Or.inr ⟨u, hzf⟩

private lemma diamondNecklace_adj_two {k : ℕ} {i : Fin k} {w : Fin k × Fin 4}
    (h : (diamondNecklace k).Adj (i, 2) w) :
    w = (i, 0) ∨ w = (i, 1) ∨ w = (i, 3) := by
  rw [diamondNecklace_adj] at h
  rcases h with ⟨h1, h2, _⟩ | ⟨_, h2⟩
  · rcases w with ⟨j, t⟩
    dsimp at h1 h2
    subst h1
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl h2
    · exact Or.inr (Or.inr rfl)
  · rcases h2 with ⟨h0, _, _⟩ | ⟨_, h1, _⟩
    · simp at h0
    · simp at h1

private lemma diamondNecklace_adj_zero {k : ℕ} {m : ℕ} (hm1 : m + 1 < k)
    {w : Fin k × Fin 4} (h : (diamondNecklace k).Adj (⟨m, by omega⟩, 0) w) :
    w = (⟨m, by omega⟩, 2) ∨ w = (⟨m, by omega⟩, 3) ∨ w = (⟨m + 1, hm1⟩, 1) := by
  rw [diamondNecklace_adj] at h
  rcases w with ⟨j, t⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨_, h2⟩
  · dsimp at h1 h2 h3
    subst h1
    fin_cases t
    · exact absurd rfl h2
    · exact absurd (Or.inl ⟨rfl, rfl⟩) h3
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · dsimp at h2
    rcases h2 with ⟨_, ht, hj⟩ | ⟨_, h01, _⟩
    · subst ht
      have hj' : j = ⟨m + 1, hm1⟩ := by
        ext
        rw [hj, Nat.mod_eq_of_lt hm1]
      exact Or.inr (Or.inr (Prod.ext hj' rfl))
    · simp at h01

private lemma diamondNecklace_adj_one {k : ℕ} {m : ℕ} (hm1 : m + 1 < k)
    {w : Fin k × Fin 4} (h : (diamondNecklace k).Adj (⟨m + 1, hm1⟩, 1) w) :
    w = (⟨m + 1, hm1⟩, 2) ∨ w = (⟨m + 1, hm1⟩, 3) ∨ w = (⟨m, by omega⟩, 0) := by
  rw [diamondNecklace_adj] at h
  rcases w with ⟨j, t⟩
  rcases h with ⟨h1, h2, h3⟩ | ⟨_, h2⟩
  · dsimp at h1 h2 h3
    subst h1
    fin_cases t
    · exact absurd (Or.inr ⟨rfl, rfl⟩) h3
    · exact absurd rfl h2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · dsimp at h2
    rcases h2 with ⟨h10, _, _⟩ | ⟨ht, _, hj⟩
    · simp at h10
    · subst ht
      have hjval : j.val = m := by
        by_cases hlt : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hj
          omega
        · have heq : j.val + 1 = k := by omega
          rw [heq, Nat.mod_self] at hj
          omega
      have hj' : j = ⟨m, by omega⟩ := Fin.ext hjval
      exact Or.inr (Or.inr (Prod.ext hj' rfl))

/-- For `k ≥ 2`, the zero forcing number of the diamond-necklace `diamondNecklace k` is at most
`k + 2`. -/
theorem zeroForcingNumber_diamondNecklace_le {k : ℕ} (hk : 2 ≤ k) :
    (diamondNecklace k).zeroForcingNumber ≤ k + 2 := by
  let z0 : Fin k := ⟨0, by omega⟩
  let img2 : Finset (Fin k × Fin 4) := Finset.univ.image fun i : Fin k ↦ (i, (2 : Fin 4))
  let B : Finset (Fin k × Fin 4) := insert (z0, (0 : Fin 4)) (insert (z0, (3 : Fin 4)) img2)
  have hmem2 : ∀ i : Fin k, (i, (2 : Fin 4)) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) :=
    fun i ↦ subset_zeroForcingClosure _ _ <| by
      simp [B, img2]
  have hmem00 : (z0, (0 : Fin 4)) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) :=
    subset_zeroForcingClosure _ _ (by simp [B])
  have hmem03 : (z0, (3 : Fin 4)) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) :=
    subset_zeroForcingClosure _ _ (by simp [B])
  have hunit : ∀ (m : ℕ) (hm : m < k) (t : Fin 4),
      (⟨m, hm⟩, t) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) := by
    intro m
    induction m with
    | zero =>
      intro hm t
      have h01 : (z0, (1 : Fin 4)) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) := by
        refine mem_zeroForcingClosure_of_forall_adj_ne_mem (hmem2 z0) ?_ ?_
        · rw [diamondNecklace_adj]
          exact Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩
        · intro w hw hne
          rcases diamondNecklace_adj_two hw with rfl | rfl | rfl
          · exact hmem00
          · exact absurd rfl hne
          · exact hmem03
      fin_cases t
      · exact hmem00
      · exact h01
      · exact hmem2 z0
      · exact hmem03
    | succ m ih =>
      intro hm1 t
      have hm : m < k := by omega
      let im : Fin k := ⟨m, hm⟩
      let im1 : Fin k := ⟨m + 1, hm1⟩
      have h1 : (im1, (1 : Fin 4)) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) := by
        refine mem_zeroForcingClosure_of_forall_adj_ne_mem (ih hm 0) ?_ ?_
        · rw [diamondNecklace_adj]
          refine Or.inr ⟨?_, Or.inl ⟨rfl, rfl, ?_⟩⟩
          · intro h
            have := congrArg Fin.val h
            dsimp [im, im1] at this
            omega
          · dsimp [im, im1]
            exact (Nat.mod_eq_of_lt hm1).symm
        · intro w hw hne
          rcases diamondNecklace_adj_zero hm1 hw with rfl | rfl | rfl
          · exact ih hm 2
          · exact ih hm 3
          · exact absurd rfl hne
      have h3 : (im1, (3 : Fin 4)) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) := by
        refine mem_zeroForcingClosure_of_forall_adj_ne_mem h1 ?_ ?_
        · rw [diamondNecklace_adj]
          exact Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩
        · intro w hw hne
          rcases diamondNecklace_adj_one hm1 hw with rfl | rfl | rfl
          · exact hmem2 im1
          · exact absurd rfl hne
          · exact ih hm 0
      have h0 : (im1, (0 : Fin 4)) ∈ (diamondNecklace k).zeroForcingClosure (B : Set _) := by
        refine mem_zeroForcingClosure_of_forall_adj_ne_mem (hmem2 im1) ?_ ?_
        · rw [diamondNecklace_adj]
          exact Or.inl ⟨rfl, by dsimp; decide, by dsimp; decide⟩
        · intro w hw hne
          rcases diamondNecklace_adj_two hw with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact h1
          · exact h3
      fin_cases t
      · exact h0
      · exact h1
      · exact hmem2 im1
      · exact h3
  have hzf : (diamondNecklace k).IsZeroForcingSet (B : Set _) := by
    rw [isZeroForcingSet_iff, Set.eq_univ_iff_forall]
    rintro ⟨⟨m, hm⟩, t⟩
    exact hunit m hm t
  have hcard : B.card = k + 2 := by
    have himg : img2.card = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hnot3 : (z0, (3 : Fin 4)) ∉ img2 := by
      simp [img2]
    have hnot0 : (z0, (0 : Fin 4)) ∉ insert (z0, (3 : Fin 4)) img2 := by
      simp [img2]
    rw [Finset.card_insert_of_notMem hnot0, Finset.card_insert_of_notMem hnot3, himg]
  calc
    (diamondNecklace k).zeroForcingNumber ≤ (B : Set _).ncard :=
      zeroForcingNumber_le_of_isZeroForcingSet hzf
    _ = B.card := Set.ncard_coe_finset B
    _ = k + 2 := hcard

/-- For `k ≥ 2`, the independence number of the diamond-necklace `diamondNecklace k` is at least
`k + ⌊k / 2⌋`. -/
theorem le_indepNum_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    k + k / 2 ≤ (diamondNecklace k).indepNum := by
  let evenUnits : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ Even i.val ∧ i.val + 1 < k
  let S0 : Finset (Fin k × Fin 4) := evenUnits.image fun i ↦ (i, (0 : Fin 4))
  let S1 : Finset (Fin k × Fin 4) := evenUnits.image fun i ↦ (i, (1 : Fin 4))
  let S2 : Finset (Fin k × Fin 4) := (Finset.univ \ evenUnits).image fun i ↦ (i, (2 : Fin 4))
  let S : Finset (Fin k × Fin 4) := S0 ∪ S1 ∪ S2
  have heven_card : evenUnits.card = k / 2 := by
    have hbi : evenUnits =
      Finset.univ.image (fun j : Fin (k / 2) ↦ (⟨2 * j.val, by omega⟩ : Fin k)) := by
      ext i
      simp only [evenUnits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨m, hm⟩, hlt⟩
        refine ⟨⟨m, by omega⟩, ?_⟩
        ext
        dsimp
        omega
      · rintro ⟨j, rfl⟩
        dsimp
        refine ⟨⟨j.val, by omega⟩, by omega⟩
    rw [hbi, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    have := congrArg Fin.val hab
    dsimp at this
    exact Fin.ext (by omega)
  have hS0 : S0.card = evenUnits.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hS1 : S1.card = evenUnits.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hS2 : S2.card = (Finset.univ \ evenUnits).card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, Finset.mem_image] at hx0 hx1
    rcases hx0 with ⟨_, _, rfl⟩
    rcases hx1 with ⟨_, _, h⟩
    have := (Prod.mk.inj h).2
    simp at this
  have hdisj012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro x hx01 hx2
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_image] at hx01 hx2
    rcases hx2 with ⟨_, _, rfl⟩
    rcases hx01 with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · have := (Prod.mk.inj h).2
      simp at this
    · have := (Prod.mk.inj h).2
      simp at this
  have hScard : S.card = k + k / 2 := by
    rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
      hS0, hS1, hS2, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, heven_card]
    omega
  have hindep : (diamondNecklace k).IsIndepSet (S : Set _) := by
    intro u hu v hv hne hadj
    simp only [Finset.mem_coe, S, S0, S1, S2, Finset.mem_union, Finset.mem_image,
      Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    rw [diamondNecklace_adj] at hadj
    rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rcases hu with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;>
        rcases hv with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ <;>
        dsimp at h1 h2 h3
      · exact h2 rfl
      · exact h3 (Or.inl ⟨rfl, rfl⟩)
      · exact hj (h1 ▸ hi)
      · exact h3 (Or.inr ⟨rfl, rfl⟩)
      · exact h2 rfl
      · exact hj (h1 ▸ hi)
      · exact hi (h1.symm ▸ hj)
      · exact hi (h1.symm ▸ hj)
      · exact h2 rfl
    · rcases h2 with ⟨hu0, hv1, hstep⟩ | ⟨hv0, hu1, hstep⟩
      · have hui : u.1 ∈ evenUnits := by
          rcases hu with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
          · exact hi
          · simp at hu0
          · simp at hu0
        have hvi : v.1 ∈ evenUnits := by
          rcases hv with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
          · simp at hv1
          · exact hj
          · simp at hv1
        simp only [evenUnits, Finset.mem_filter, Finset.mem_univ, true_and] at hui hvi
        rcases hui with ⟨⟨a, ha⟩, hlt⟩
        rcases hvi with ⟨⟨b, hb⟩, _⟩
        rw [Nat.mod_eq_of_lt hlt] at hstep
        omega
      · have hvi : v.1 ∈ evenUnits := by
          rcases hv with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
          · exact hj
          · simp at hv0
          · simp at hv0
        have hui : u.1 ∈ evenUnits := by
          rcases hu with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
          · simp at hu1
          · exact hi
          · simp at hu1
        simp only [evenUnits, Finset.mem_filter, Finset.mem_univ, true_and] at hui hvi
        rcases hvi with ⟨⟨a, ha⟩, hlt⟩
        rcases hui with ⟨⟨b, hb⟩, _⟩
        rw [Nat.mod_eq_of_lt hlt] at hstep
        omega
  calc
    k + k / 2 = S.card := hScard.symm
    _ ≤ (diamondNecklace k).indepNum := hindep.card_le_indepNum

/-- For `k ≥ 3`, three times the zero forcing number of `diamondNecklace k` is at most the
order of the graph plus `3`. -/
theorem three_mul_zeroForcingNumber_diamondNecklace_le {k : ℕ} (hk : 3 ≤ k) :
    3 * (diamondNecklace k).zeroForcingNumber ≤ Fintype.card (Fin k × Fin 4) + 3 := by
  have hzf : (diamondNecklace k).zeroForcingNumber ≤ k + 2 :=
    zeroForcingNumber_diamondNecklace_le (by omega)
  have hcard : Fintype.card (Fin k × Fin 4) = 4 * k := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  omega

/-- For `k ≥ 4`, the zero forcing number of `diamondNecklace k` does not exceed its independence
number. -/
theorem zeroForcingNumber_le_indepNum_diamondNecklace {k : ℕ} (hk : 4 ≤ k) :
    (diamondNecklace k).zeroForcingNumber ≤ (diamondNecklace k).indepNum := by
  have hzf : (diamondNecklace k).zeroForcingNumber ≤ k + 2 :=
    zeroForcingNumber_diamondNecklace_le (by omega)
  have hind : k + k / 2 ≤ (diamondNecklace k).indepNum :=
    le_indepNum_diamondNecklace (by omega)
  omega

end SimpleGraph
