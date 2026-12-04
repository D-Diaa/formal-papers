module

public import PaperLib.Combinatorics.Digraph.OrientedAbsorbSlots
public import PaperLib.Combinatorics.HypergraphRegularity.RobustTupleSampler

import PaperLib.Combinatorics.Digraph.RobustOrientedAbsorb
import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Length KOT Swapper Gadgets and Dense Avoiding Tuple Counting

This module provides the fixed-length KOT `+1`-absorber path construction and dense avoiding
counting lemmas used by the switch-poor oriented-path absorber in
`PaperLib.Combinatorics.Digraph.OrientedAbsorbDirected`:

1. **Fixed-length KOT `+1`-absorber (`Digraph.kotAbsorber_fixedLen_paths`)**:
   connecting an odd-order KOT absorbing gadget `g : Fin (2 * (2 * m + 1)) → V` via `2 * m`
   fixed-length directed connectors `Q j : Fin (K_conn + 1) → V` produces both an OFF path of
   length `2 * m * (K_conn + 1) + 2` and, for any `x` with `IsAbsGadget D _ x g`, an ON path of
   length `2 * m * (K_conn + 1) + 3` with identical endpoints and vertex set `insert x P_out`.
2. **Avoiding KOT gadgets (`Digraph.card_absGadgets_avoiding_ge`)**:
   dense counting of `IsAbsGadget D _ x g` avoiding any small forbidden set `B`, derived directly
   from two-sided robust expansion `D.IsRobustExpander ν'' ν'' (2 * τ)`.
3. **Directed swap tuples (`Digraph.IsDirSwapTuple`, `Digraph.card_dirSwapTuples_ge`)**:
   dense counting of disjoint triples `(y, g_w, g_y)` pairing a directed 2-path midpoint
   `c_v → y → d_v` with KOT gadgets `g_w` for `w` and `g_y` for `y`, avoiding `B`.

## Main declarations

- `Digraph.kotAbsorber_fixedLen_paths`
- `Digraph.card_absGadgets_avoiding_ge`
- `Digraph.IsDirSwapTuple`, `Digraph.isDirSwapTuple_def`, `Digraph.card_dirSwapTuples_ge`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Fixed-Length KOT `+1`-Absorber -/

section DirectedSwapper

/-- Construct both the OFF (`length = 2 * m * (K_conn + 1) + 2`) and ON (`+1` vertex) directed
paths through an odd-order KOT absorbing gadget `g : Fin (2 * (2 * m + 1)) → V` whose `2 * m`
internal jump pairs are connected by fixed-length directed paths `Q j : Fin (K_conn + 1) → V`. -/
theorem kotAbsorber_fixedLen_paths {V : Type*} [DecidableEq V] (D : Digraph V)
    {m K_conn : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K_conn)
    (g : Fin (2 * (2 * m + 1)) → V) (hginj : Function.Injective g)
    (hgedge : ∀ i : Fin (2 * m + 1),
      D.Adj (g ⟨2 * i.val, by omega⟩) (g ⟨2 * i.val + 1, by omega⟩))
    (Q : Fin (2 * m) → Fin (K_conn + 1) → V)
    (hQ_inj : ∀ j : Fin (2 * m), Function.Injective (Q j))
    (hQ_ends : ∀ j : Fin (2 * m),
      Q j 0 = g ⟨2 * j.val + 1, by omega⟩ ∧
      Q j (Fin.last K_conn) = g ⟨2 * j.val + 2, by omega⟩)
    (hQ_adj : ∀ (j : Fin (2 * m)) (r : Fin K_conn), D.Adj (Q j r.castSucc) (Q j r.succ))
    (hQ_disj : ∀ j₁ j₂ : Fin (2 * m), j₁ ≠ j₂ →
      Disjoint (slotInteriorFinset (Q j₁)) (slotInteriorFinset (Q j₂)))
    (hQ_av : ∀ j : Fin (2 * m), ∀ v ∈ slotInteriorFinset (Q j), v ∉ univ.image g) :
    ∃ P_out : List V,
      P_out.Nodup ∧ P_out.IsChain D.Adj ∧ P_out.length = 2 * m * (K_conn + 1) + 2 ∧
      P_out.head? = some (g ⟨0, by omega⟩) ∧
      P_out.getLast? = some (g ⟨4 * m + 1, by omega⟩) ∧
      P_out.toFinset = univ.image g ∪
        (univ.biUnion fun j : Fin (2 * m) ↦ slotInteriorFinset (Q j)) ∧
      ∀ x : V, IsAbsGadget D (by omega : 1 ≤ 2 * m + 1) x g → x ∉ P_out.toFinset →
        ∃ P_in : List V,
          P_in.Nodup ∧ P_in.IsChain D.Adj ∧ P_in.length = 2 * m * (K_conn + 1) + 3 ∧
          P_in.head? = some (g ⟨0, by omega⟩) ∧
          P_in.getLast? = some (g ⟨4 * m + 1, by omega⟩) ∧
          P_in.toFinset = insert x P_out.toFinset := by
  let QL : Fin (2 * m) → List V := fun j ↦ List.ofFn (Q j)
  have hQL_ok : ∀ j : Fin (2 * m), QL j ≠ [] ∧ (QL j).Nodup ∧ (QL j).IsChain D.Adj := fun j ↦
    ⟨by intro h; have := congrArg List.length h; simp [QL] at this,
      nodup_ofFn_of_inj (hQ_inj j),
      isChain_ofFn (Q j) fun i hi ↦ by
        convert hQ_adj j ⟨i, by omega⟩ <;> simp⟩
  have hQL_head : ∀ j : Fin (2 * m), (QL j).head? = some (g ⟨2 * j.val + 1, by omega⟩) :=
    fun j ↦ by simp [QL, (hQ_ends j).1]
  have hQL_last : ∀ j : Fin (2 * m), (QL j).getLast? = some (g ⟨2 * j.val + 2, by omega⟩) :=
    fun j ↦ by
      have h := getLast?_ofFn_eq (Nat.succ_pos K_conn) (Q j)
      have hlast : (⟨K_conn + 1 - 1, by omega⟩ : Fin (K_conn + 1)) = Fin.last K_conn := rfl
      rw [hlast, (hQ_ends j).2] at h; exact h
  have hQL_mem : ∀ (j : Fin (2 * m)) (v : V), v ∈ QL j ↔
      v = g ⟨2 * j.val + 1, by omega⟩ ∨ v = g ⟨2 * j.val + 2, by omega⟩ ∨
        v ∈ slotInteriorFinset (Q j) := fun j v ↦ by
    simp only [QL, List.mem_ofFn, mem_slotInteriorFinset_iff]
    constructor
    · rintro ⟨r, rfl⟩
      by_cases hr0 : r.val = 0
      · exact Or.inl (by rw [show r = 0 from Fin.ext hr0, (hQ_ends j).1])
      · by_cases hrK : r.val = K_conn
        · exact Or.inr (Or.inl (by
            rw [show r = Fin.last K_conn from Fin.ext hrK, (hQ_ends j).2]))
        · exact Or.inr (Or.inr ⟨r, ⟨by omega, by have := r.isLt; omega⟩, rfl⟩)
    · rintro (rfl | rfl | ⟨r, _, rfl⟩)
      · exact ⟨0, (hQ_ends j).1⟩
      · exact ⟨Fin.last K_conn, (hQ_ends j).2⟩
      · exact ⟨r, rfl⟩
  have hQL_pw : ∀ j₁ j₂ : Fin (2 * m), j₁ ≠ j₂ → ∀ w, w ∈ QL j₁ → w ∉ QL j₂ := by
    intro j₁ j₂ hne w hw1 hw2
    rw [hQL_mem] at hw1 hw2
    rcases hw1 with rfl | rfl | hw1 <;> rcases hw2 with h2 | h2 | hw2
    · exact hne (Fin.ext (by have := congrArg Fin.val (hginj h2); dsimp at this; omega))
    · have := congrArg Fin.val (hginj h2); dsimp at this; omega
    · exact hQ_av j₂ _ hw2 (mem_image_of_mem g (mem_univ _))
    · have := congrArg Fin.val (hginj h2); dsimp at this; omega
    · exact hne (Fin.ext (by have := congrArg Fin.val (hginj h2); dsimp at this; omega))
    · exact hQ_av j₂ _ hw2 (mem_image_of_mem g (mem_univ _))
    · exact hQ_av j₁ _ hw1 (h2 ▸ mem_image_of_mem g (mem_univ _))
    · exact hQ_av j₁ _ hw1 (h2 ▸ mem_image_of_mem g (mem_univ _))
    · exact disjoint_left.mp (hQ_disj j₁ j₂ hne) hw1 hw2
  have hQL_not0 : ∀ j : Fin (2 * m), g ⟨0, by omega⟩ ∉ QL j := fun j hj ↦ by
    rcases (hQL_mem j _).mp hj with h | h | h
    · have := congrArg Fin.val (hginj h); dsimp at this; omega
    · have := congrArg Fin.val (hginj h); dsimp at this; omega
    · exact hQ_av j _ h (mem_image_of_mem g (mem_univ _))
  have hQL_notLast : ∀ j : Fin (2 * m), g ⟨4 * m + 1, by omega⟩ ∉ QL j := fun j hj ↦ by
    rcases (hQL_mem j _).mp hj with h | h | h
    · have := congrArg Fin.val (hginj h); dsimp at this; omega
    · have := congrArg Fin.val (hginj h); dsimp at this; omega
    · exact hQ_av j _ h (mem_image_of_mem g (mem_univ _))
  let v_out : Fin (2 * m + 2) → List V := fun i ↦
    if h0 : i.val = 0 then [g ⟨0, by omega⟩]
    else if hL : i.val = 2 * m + 1 then [g ⟨4 * m + 1, by omega⟩]
    else QL ⟨i.val - 1, by omega⟩
  let L_out : List (List V) := List.ofFn v_out
  have hLout_ne : L_out ≠ [] := by
    intro h; have := congrArg List.length h; simp [L_out] at this
  have hLout_ok : ∀ p ∈ L_out, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj := by
    intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; dsimp only [v_out]
    split_ifs <;> first
      | exact ⟨by simp, List.nodup_singleton _, List.isChain_singleton _⟩
      | exact hQL_ok _
  have hLout_pw : L_out.Pairwise fun p q ↦ ∀ w, w ∈ p → w ∉ q := by
    refine pairwise_ofFn_of_ne v_out fun i j hij w hwi hwj ↦ ?_
    dsimp only [v_out] at hwi hwj
    split_ifs at hwi hwj <;> try simp only [List.mem_singleton] at hwi hwj
    all_goals first
      | exact hij (Fin.ext (by omega))
      | exact hQL_not0 _ (hwi ▸ hwj) | exact hQL_not0 _ (hwj ▸ hwi)
      | exact hQL_notLast _ (hwi ▸ hwj) | exact hQL_notLast _ (hwj ▸ hwi)
      | (have := congrArg Fin.val (hginj (hwi.symm.trans hwj)); dsimp at this; omega)
      | exact hQL_pw _ _
          (fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) w hwi hwj
  have hLout_link : L_out.IsChain fun p q ↦ ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, D.Adj a b := by
    refine isChain_ofFn v_out fun i hi a ha b hb ↦ ?_
    have hstep : ∀ {x y : Fin (2 * (2 * m + 1))},
        x.val = 2 * i → y.val = 2 * i + 1 → D.Adj (g x) (g y) := fun {x y} hx hy ↦ by
      rw [show x = ⟨2 * i, by omega⟩ from Fin.ext hx,
        show y = ⟨2 * i + 1, by omega⟩ from Fin.ext hy]
      exact hgedge ⟨i, by omega⟩
    by_cases h0 : i = 0
    · subst h0
      simp only [v_out, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 * m + 1 by omega,
        List.getLast?_singleton, hQL_head, Option.mem_def, Option.some.injEq] at ha hb
      subst ha; subst hb; exact hstep rfl rfl
    · by_cases hL : i = 2 * m
      · subst hL
        simp only [v_out, h0, ↓reduceDIte, show 2 * m ≠ 2 * m + 1 by omega,
          show 2 * m + 1 ≠ 0 by omega, List.head?_singleton, hQL_last,
          Option.mem_def, Option.some.injEq] at ha hb
        subst ha; subst hb; exact hstep (by dsimp; omega) (by dsimp; omega)
      · simp only [v_out, h0, ↓reduceDIte, show i ≠ 2 * m + 1 by omega,
          show i + 1 ≠ 0 by omega, show i + 1 ≠ 2 * m + 1 by omega,
          hQL_last, hQL_head, Option.mem_def, Option.some.injEq] at ha hb
        subst ha; subst hb
        exact hstep (by change 2 * (i - 1) + 2 = 2 * i; omega)
          (by change 2 * (i + 1 - 1) + 1 = 2 * i + 1; omega)
  obtain ⟨_, hPout_nod, hPout_ch, hPout_hd, hPout_lt⟩ :=
    chain_flatten_of_links D L_out hLout_ne hLout_ok hLout_pw hLout_link
  have hPout_len : L_out.flatten.length = 2 * m * (K_conn + 1) + 2 := by
    rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have hsum : ∑ i : Fin (2 * m + 2), (v_out i).length =
        1 + 1 + ∑ j : Fin (2 * m), (QL j).length := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      simp only [v_out, Fin.val_zero, ↓reduceDIte, List.length_singleton]
      have hlast : (v_out (Fin.last (2 * m)).succ).length = 1 := by
        simp [v_out, Fin.val_last]
      rw [hlast]
      have hmid : ∑ i : Fin (2 * m), (v_out i.castSucc.succ).length =
          ∑ j : Fin (2 * m), (QL j).length :=
        sum_congr rfl fun j _ ↦ by
          simp only [v_out, Fin.val_succ, Fin.val_castSucc, show j.val + 1 ≠ 0 by omega,
            show j.val + 1 ≠ 2 * m + 1 by omega, ↓reduceDIte]
          exact congrArg (fun k ↦ (QL k).length) (Fin.ext (Nat.add_sub_cancel j.val 1))
      rw [hmid]; omega
    have hQL_len : ∀ j : Fin (2 * m), (QL j).length = K_conn + 1 := fun j ↦ by simp [QL]
    simp only [Function.comp_apply, hsum, hQL_len, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]; omega
  have hPout_hd' : L_out.flatten.head? = some (g ⟨0, by omega⟩) := by
    rw [hPout_hd]
    have h2 := head?_ofFn_eq (by omega : 0 < 2 * m + 2) v_out
    rw [List.head?_eq_some_head hLout_ne, Option.some.injEq] at h2; rw [h2]; simp [v_out]
  have hPout_lt' : L_out.flatten.getLast? = some (g ⟨4 * m + 1, by omega⟩) := by
    rw [hPout_lt]
    have h2 := getLast?_ofFn_eq (by omega : 0 < 2 * m + 2) v_out
    rw [List.getLast?_eq_some_getLast hLout_ne, Option.some.injEq] at h2; rw [h2]; simp [v_out]
  have hPout_mem : ∀ w : V, w ∈ L_out.flatten ↔
      w = g ⟨0, by omega⟩ ∨ w = g ⟨4 * m + 1, by omega⟩ ∨ ∃ j : Fin (2 * m), w ∈ QL j := by
    intro w; simp only [List.mem_flatten, L_out, List.mem_ofFn]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, hw⟩; dsimp only [v_out] at hw
      split_ifs at hw
      · exact Or.inl (List.mem_singleton.mp hw)
      · exact Or.inr (Or.inl (List.mem_singleton.mp hw))
      · exact Or.inr (Or.inr ⟨⟨i.val - 1, by omega⟩, hw⟩)
    · rintro (rfl | rfl | ⟨j, hj⟩)
      · exact ⟨v_out ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, by simp [v_out]⟩
      · exact ⟨v_out ⟨2 * m + 1, by omega⟩, ⟨⟨2 * m + 1, by omega⟩, rfl⟩, by simp [v_out]⟩
      · refine ⟨v_out ⟨j.val + 1, by omega⟩, ⟨⟨j.val + 1, by omega⟩, rfl⟩, ?_⟩
        simp only [v_out, show j.val + 1 ≠ 0 by omega, show j.val + 1 ≠ 2 * m + 1 by omega,
          ↓reduceDIte]
        exact (Fin.ext (Nat.add_sub_cancel j.val 1).symm : j = ⟨j.val + 1 - 1, by omega⟩) ▸ hj
  have hPout_set : L_out.flatten.toFinset =
      univ.image g ∪ (univ.biUnion fun j : Fin (2 * m) ↦ slotInteriorFinset (Q j)) := by
    ext w; simp only [List.mem_toFinset, hPout_mem, mem_union, mem_image, mem_univ, true_and,
      mem_biUnion]
    constructor
    · rintro (rfl | rfl | ⟨j, hj⟩)
      · exact Or.inl ⟨⟨0, by omega⟩, rfl⟩
      · exact Or.inl ⟨⟨4 * m + 1, by omega⟩, rfl⟩
      · rcases (hQL_mem j w).mp hj with rfl | rfl | hw
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr ⟨j, hw⟩
    · rintro (⟨a, rfl⟩ | ⟨j, hw⟩)
      · by_cases ha0 : a.val = 0
        · exact Or.inl (congrArg g (Fin.ext ha0))
        · by_cases haL : a.val = 4 * m + 1
          · exact Or.inr (Or.inl (congrArg g (Fin.ext haL)))
          · refine Or.inr (Or.inr ⟨⟨(a.val - 1) / 2, by omega⟩, (hQL_mem _ _).mpr ?_⟩)
            by_cases hpar : a.val % 2 = 1
            · exact Or.inl (congrArg g (Fin.ext (by dsimp; omega)))
            · exact Or.inr (Or.inl (congrArg g (Fin.ext (by dsimp; omega))))
      · exact Or.inr (Or.inr ⟨j, (hQL_mem j w).mpr (Or.inr (Or.inr hw))⟩)
  refine ⟨L_out.flatten, hPout_nod, hPout_ch, hPout_len, hPout_hd', hPout_lt', hPout_set, ?_⟩
  intro x hgad hxnot
  rw [List.mem_toFinset] at hxnot
  obtain ⟨_, hgx, _, hgalt, hglastx, hgx1⟩ := (isAbsGadget_iff D _ x g).mp hgad
  have hxQ : ∀ j : Fin (2 * m), x ∉ QL j := fun j hj ↦
    hxnot ((hPout_mem x).mpr (Or.inr (Or.inr ⟨j, hj⟩)))
  let v_in : Fin (2 * m + 3) → List V := fun i ↦
    if h0 : i.val = 0 then [g ⟨0, by omega⟩]
    else if h1 : i.val ≤ m then QL ⟨2 * (i.val - 1) + 1, by omega⟩
    else if h2 : i.val = m + 1 then [x]
    else if h3 : i.val ≤ 2 * m + 1 then QL ⟨2 * (i.val - m - 2), by omega⟩
    else [g ⟨4 * m + 1, by omega⟩]
  let L_in : List (List V) := List.ofFn v_in
  have hLin_ne : L_in ≠ [] := by intro h; have := congrArg List.length h; simp [L_in] at this
  have hLin_ok : ∀ p ∈ L_in, p ≠ [] ∧ p.Nodup ∧ p.IsChain D.Adj := by
    intro p hp; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; dsimp only [v_in]
    split_ifs <;> first
      | exact ⟨by simp, List.nodup_singleton _, List.isChain_singleton _⟩
      | exact hQL_ok _
  have hLin_pw : L_in.Pairwise fun p q ↦ ∀ w, w ∈ p → w ∉ q := by
    refine pairwise_ofFn_of_ne v_in fun i j hij w hwi hwj ↦ ?_
    dsimp only [v_in] at hwi hwj
    split_ifs at hwi hwj <;> try simp only [List.mem_singleton] at hwi hwj
    all_goals first
      | exact hij (Fin.ext (by omega))
      | exact hQL_not0 _ (hwi ▸ hwj) | exact hQL_not0 _ (hwj ▸ hwi)
      | exact hQL_notLast _ (hwi ▸ hwj) | exact hQL_notLast _ (hwj ▸ hwi)
      | exact hxQ _ (hwi ▸ hwj) | exact hxQ _ (hwj ▸ hwi)
      | exact hgx _ (hwi.symm.trans hwj) | exact hgx _ (hwj.symm.trans hwi)
      | (have := congrArg Fin.val (hginj (hwi.symm.trans hwj)); dsimp at this; omega)
      | exact hQL_pw _ _
          (fun h ↦ hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) w hwi hwj
  have hLin_link : L_in.IsChain fun p q ↦ ∀ a ∈ p.getLast?, ∀ b ∈ q.head?, D.Adj a b := by
    refine isChain_ofFn v_in fun i hi a ha b hb ↦ ?_
    have halt : ∀ (k : ℕ) (hk : k < 2 * m) {u v : Fin (2 * (2 * m + 1))},
        u.val = 2 * k → v.val = 2 * (k + 1) + 1 → D.Adj (g u) (g v) := fun k hk {u v} hu hv ↦ by
      rw [show u = ⟨2 * k, by omega⟩ from Fin.ext hu,
        show v = ⟨2 * (k + 1) + 1, by omega⟩ from Fin.ext hv]
      exact hgalt ⟨k, by omega⟩
    by_cases h0 : i = 0
    · subst h0
      simp only [v_in, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≤ m by omega,
        List.getLast?_singleton, hQL_head, Option.mem_def, Option.some.injEq] at ha hb
      subst ha; subst hb
      exact halt 0 (by omega) rfl (by change 2 * (2 * (1 - 1) + 1) + 1 = 2 * (0 + 1) + 1; omega)
    · by_cases hm_lt : i < m
      · simp only [v_in, h0, ↓reduceDIte, show i ≤ m by omega, show i + 1 ≠ 0 by omega,
          show i + 1 ≤ m by omega, hQL_last, hQL_head, Option.mem_def, Option.some.injEq] at ha hb
        subst ha; subst hb
        exact halt (2 * (i - 1) + 2) (by omega)
          (by change 2 * (2 * (i - 1) + 1) + 2 = 2 * (2 * (i - 1) + 2); omega)
          (by change 2 * (2 * (i + 1 - 1) + 1) + 1 = 2 * (2 * (i - 1) + 2 + 1) + 1; omega)
      · by_cases hm_eq : i = m
        · subst i
          simp only [v_in, h0, ↓reduceDIte, le_refl, show m + 1 ≠ 0 by omega,
            show ¬ (m + 1 ≤ m) by omega, hQL_last, List.head?_singleton,
            Option.mem_def, Option.some.injEq] at ha hb
          subst ha; subst hb
          convert hglastx using 2; exact Fin.ext (by dsimp; omega)
        · by_cases hm1 : i = m + 1
          · subst i
            simp only [v_in, h0, ↓reduceDIte, show ¬ (m + 1 ≤ m) by omega,
              show m + 1 + 1 ≠ 0 by omega, show ¬ (m + 1 + 1 ≤ m) by omega,
              show m + 1 + 1 ≠ m + 1 by omega, show m + 1 + 1 ≤ 2 * m + 1 by omega,
              List.getLast?_singleton, hQL_head, Option.mem_def, Option.some.injEq] at ha hb
            subst ha; subst hb
            convert hgx1 using 2
            exact Fin.ext (by
              change 2 * (2 * (m + 1 + 1 - m - 2)) + 1 = 1 % (2 * (2 * m + 1))
              rw [Nat.mod_eq_of_lt (by omega)]; omega)
          · by_cases h2m : i < 2 * m + 1
            · simp only [v_in, h0, ↓reduceDIte, show ¬ (i ≤ m) by omega, hm1,
                show i ≤ 2 * m + 1 by omega, show i + 1 ≠ 0 by omega,
                show ¬ (i + 1 ≤ m) by omega, show i + 1 ≠ m + 1 by omega,
                show i + 1 ≤ 2 * m + 1 by omega,
                hQL_last, hQL_head, Option.mem_def, Option.some.injEq] at ha hb
              subst ha; subst hb
              exact halt (2 * (i - m - 2) + 1) (by omega)
                (by change 2 * (2 * (i - m - 2)) + 2 = 2 * (2 * (i - m - 2) + 1); omega)
                (by change 2 * (2 * (i + 1 - m - 2)) + 1 =
                      2 * (2 * (i - m - 2) + 1 + 1) + 1; omega)
            · have hi_eq : i = 2 * m + 1 := by omega
              subst i
              simp only [v_in, h0, ↓reduceDIte, show ¬ (2 * m + 1 ≤ m) by omega, hm1, le_refl,
                show 2 * m + 1 + 1 ≠ 0 by omega, show ¬ (2 * m + 1 + 1 ≤ m) by omega,
                show 2 * m + 1 + 1 ≠ m + 1 by omega, show ¬ (2 * m + 1 + 1 ≤ 2 * m + 1) by omega,
                hQL_last, List.head?_singleton, Option.mem_def, Option.some.injEq] at ha hb
              subst ha; subst hb
              exact halt (2 * m - 1) (by omega)
                (by change 2 * (2 * (2 * m + 1 - m - 2)) + 2 = 2 * (2 * m - 1); omega)
                (by change 4 * m + 1 = 2 * (2 * m - 1 + 1) + 1; omega)
  obtain ⟨_, hPin_nod, hPin_ch, hPin_hd, hPin_lt⟩ :=
    chain_flatten_of_links D L_in hLin_ne hLin_ok hLin_pw hLin_link
  have hv_in_0 : v_in ⟨0, by omega⟩ = [g ⟨0, by omega⟩] := by dsimp [v_in]
  have hv_in_x : v_in ⟨m + 1, by omega⟩ = [x] := by
    simp only [v_in, show m + 1 ≠ 0 by omega, show ¬ (m + 1 ≤ m) by omega, ↓reduceDIte]
  have hv_in_last : v_in ⟨2 * m + 2, by omega⟩ = [g ⟨4 * m + 1, by omega⟩] := by
    simp only [v_in, show 2 * m + 2 ≠ 0 by omega, show ¬ (2 * m + 2 ≤ m) by omega,
      show 2 * m + 2 ≠ m + 1 by omega, show ¬ (2 * m + 2 ≤ 2 * m + 1) by omega, ↓reduceDIte]
  have hPin_hd' : L_in.flatten.head? = some (g ⟨0, by omega⟩) := by
    rw [hPin_hd]
    have h2 := head?_ofFn_eq (by omega : 0 < 2 * m + 3) v_in
    rw [List.head?_eq_some_head hLin_ne, Option.some.injEq] at h2
    rw [h2, hv_in_0]; rfl
  have hPin_lt' : L_in.flatten.getLast? = some (g ⟨4 * m + 1, by omega⟩) := by
    rw [hPin_lt]
    have h2 := getLast?_ofFn_eq (by omega : 0 < 2 * m + 3) v_in
    rw [List.getLast?_eq_some_getLast hLin_ne, Option.some.injEq] at h2
    have hidx : (⟨2 * m + 3 - 1, by omega⟩ : Fin (2 * m + 3)) = ⟨2 * m + 2, by omega⟩ := rfl
    rw [h2, hidx, hv_in_last]; rfl
  have hPin_set : L_in.flatten.toFinset = insert x L_out.flatten.toFinset := by
    ext w; simp only [List.mem_toFinset, mem_insert, hPout_mem, List.mem_flatten, L_in,
      List.mem_ofFn]
    constructor
    · rintro ⟨p, ⟨i, rfl⟩, hw⟩; dsimp only [v_in] at hw
      split_ifs at hw
      · exact Or.inr (Or.inl (List.mem_singleton.mp hw))
      · exact Or.inr (Or.inr (Or.inr ⟨_, hw⟩))
      · exact Or.inl (List.mem_singleton.mp hw)
      · exact Or.inr (Or.inr (Or.inr ⟨_, hw⟩))
      · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.mp hw)))
    · rintro (rfl | rfl | rfl | ⟨j, hj⟩)
      · exact ⟨v_in ⟨m + 1, by omega⟩, ⟨⟨m + 1, by omega⟩, rfl⟩, by rw [hv_in_x]; simp⟩
      · exact ⟨v_in ⟨0, by omega⟩, ⟨⟨0, by omega⟩, rfl⟩, by rw [hv_in_0]; simp⟩
      · exact ⟨v_in ⟨2 * m + 2, by omega⟩, ⟨⟨2 * m + 2, by omega⟩, rfl⟩, by rw [hv_in_last]; simp⟩
      · by_cases hpar : j.val % 2 = 1
        · refine ⟨v_in ⟨j.val / 2 + 1, by omega⟩, ⟨⟨j.val / 2 + 1, by omega⟩, rfl⟩, ?_⟩
          simp only [v_in, show j.val / 2 + 1 ≠ 0 by omega,
            show j.val / 2 + 1 ≤ m by omega, ↓reduceDIte]
          exact (Fin.ext (by dsimp; omega) : j = ⟨2 * (j.val / 2 + 1 - 1) + 1, by omega⟩) ▸ hj
        · refine ⟨v_in ⟨m + 2 + j.val / 2, by omega⟩, ⟨⟨m + 2 + j.val / 2, by omega⟩, rfl⟩, ?_⟩
          simp only [v_in, show m + 2 + j.val / 2 ≠ 0 by omega,
            show ¬ (m + 2 + j.val / 2 ≤ m) by omega,
            show m + 2 + j.val / 2 ≠ m + 1 by omega,
            show m + 2 + j.val / 2 ≤ 2 * m + 1 by omega, ↓reduceDIte]
          exact (Fin.ext (by dsimp; omega) :
            j = ⟨2 * (m + 2 + j.val / 2 - m - 2), by omega⟩) ▸ hj
  have hPin_len : L_in.flatten.length = 2 * m * (K_conn + 1) + 3 := by
    have h1 := (List.toFinset_card_of_nodup hPin_nod).symm
    have h2 := (List.toFinset_card_of_nodup hPout_nod).symm
    rw [h1, hPin_set, card_insert_of_notMem (by rwa [List.mem_toFinset]), ← h2, hPout_len]
  exact ⟨L_in.flatten, hPin_nod, hPin_ch, hPin_len, hPin_hd', hPin_lt', hPin_set⟩

end DirectedSwapper

/-! ### Section 2: Avoiding KOT Gadget and Directed Swap-Tuple Counting -/

section DirSwapCounting

/-- Dense counting of KOT absorbing gadgets `IsAbsGadget D hk x g` avoiding a forbidden set `B`,
derived directly from two-sided robust expansion `D.IsRobustExpander ν'' ν'' (2 * τ)` without
requiring `64 * τ ≤ η` or `η ≤ 1 / 2`. -/
theorem card_absGadgets_avoiding_ge {V : Type*} [Fintype V] {D : Digraph V} {ν'' τ η : ℝ}
    (hexp : D.IsRobustExpander ν'' ν'' (2 * τ))
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν''0 : 0 < ν'') (hν''η : ν'' + 2 * τ ≤ η) (h4τ : 4 * τ < 1) (hτ0 : 0 < τ)
    {k : ℕ} (hk_ge : Nat.ceil (1 / (2 * ν'')) + 2 ≤ k)
    (B : Finset V) (hB : (#B : ℝ) + 2 * (k : ℝ) + 1 ≤ (ν'' / 2) * (Fintype.card V : ℝ))
    (x : V) :
    ∃ S : Finset (Fin (2 * k) → V),
      (∀ g ∈ S, IsAbsGadget D (by omega : 1 ≤ k) x g ∧ ∀ a : Fin (2 * k), g a ∉ B) ∧
      (ν'' / 2) ^ (2 * k) * (Fintype.card V : ℝ) ^ (2 * k) ≤ (#S : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hk1 : 1 ≤ k := by omega
  have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hn_pos : 0 < n := pos_of_mul_pos_right (a := ν'' / 2) (by linarith) (by positivity)
  have : Nonempty V := ⟨x⟩
  let v4 : Finset V → Finset V := D.robustInNeighborhood ν''
  let v5 : Finset V → Finset V := D.robustOutNeighborhood ν''
  let v6 : Finset V → Finset V := fun A ↦ v5 (v4 A)
  let v1 : ℕ → Finset V := fun j ↦ v6^[j] (univ.filter fun v ↦ D.Adj x v)
  let v2 : ℕ → Finset V := fun j ↦ v4 (v1 j)
  have hv1_succ : ∀ j : ℕ, v1 (j + 1) = v5 (v2 j) := fun j ↦ Function.iterate_succ_apply' v6 j _
  have hv1_0 : η * n ≤ (#(v1 0) : ℝ) := by
    change η * n ≤ (#(univ.filter fun v ↦ D.Adj x v) : ℝ)
    rw [← D.outDegree_eq_card_filter x]; exact (real_le_minSemidegree_iff.mp hdeg x).1
  have hv1_grow : ∀ j : ℕ,
      v1 j = univ ∨ (#(v1 0) : ℝ) + (j : ℝ) * (2 * ν'' * n) ≤ (#(v1 j) : ℝ) := by
    intro j; induction j with
    | zero => right; simp
    | succ j ih =>
      rcases ih with huniv | hgrow
      · left; rw [hv1_succ]
        have hU : v2 j = univ := robustInNeighborhood_eq_univ_of_gt hdeg hν''η (by
          rw [huniv, card_univ]; change (1 - 2 * τ) * n < n; nlinarith)
        exact robustOutNeighborhood_eq_univ_of_gt hdeg hν''η (by
          rw [hU, card_univ]; change (1 - 2 * τ) * n < n; nlinarith)
      · by_cases hbig1 : (1 - 2 * τ) * n < (#(v1 j) : ℝ)
        · left; rw [hv1_succ]
          have hU : v2 j = univ := robustInNeighborhood_eq_univ_of_gt hdeg hν''η hbig1
          exact robustOutNeighborhood_eq_univ_of_gt hdeg hν''η (by
            rw [hU, card_univ]; change (1 - 2 * τ) * n < n; nlinarith)
        · push Not at hbig1
          have hj_nn : (0 : ℝ) ≤ (j : ℝ) * (2 * ν'' * n) := by positivity
          have hv1_lo : 2 * τ * n ≤ (#(v1 j) : ℝ) := by nlinarith
          have hv2_grow : (#(v1 j) : ℝ) + ν'' * n ≤ (#(v2 j) : ℝ) :=
            isRobustParamInExpander_iff.mp (isRobustExpander_iff.mp hexp).2 (v1 j) hv1_lo hbig1
          by_cases hbig2 : (1 - 2 * τ) * n < (#(v2 j) : ℝ)
          · left; rw [hv1_succ]; exact robustOutNeighborhood_eq_univ_of_gt hdeg hν''η hbig2
          · push Not at hbig2
            have hv2_lo : 2 * τ * n ≤ (#(v2 j) : ℝ) := by nlinarith
            have hv1_next : (#(v2 j) : ℝ) + ν'' * n ≤ (#(v1 (j + 1)) : ℝ) := by
              rw [hv1_succ]
              exact isRobustParamOutExpander_iff.mp (isRobustExpander_iff.mp hexp).1 (v2 j)
                hv2_lo hbig2
            right; push_cast; linarith
  have hv2_top : v2 (k - 1) = univ := by
    have hv1_top : v1 (k - 1) = univ := by
      rcases hv1_grow (k - 1) with huniv | hgrow
      · exact huniv
      · exfalso
        have hk_gt : 1 / (2 * ν'') < ((k - 1 : ℕ) : ℝ) :=
          lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (by omega))
        have hmul : n < ((k - 1 : ℕ) : ℝ) * (2 * ν'' * n) := by
          have := (div_lt_iff₀ (by positivity : 0 < 2 * ν'')).mp hk_gt; nlinarith
        have hle_n : (#(v1 (k - 1)) : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
        have hv10_nn : (0 : ℝ) ≤ (#(v1 0) : ℝ) := Nat.cast_nonneg _
        linarith
    exact robustInNeighborhood_eq_univ_of_gt hdeg hν''η (by
      rw [hv1_top, card_univ]; change (1 - 2 * τ) * n < n; nlinarith)
  let P : ∀ s : ℕ, (Fin s → V) → Prop := fun s h ↦
    Function.Injective h ∧ (∀ a : Fin s, h a ≠ x ∧ h a ∉ B) ∧
    (∀ a : Fin s, if a.val % 2 = 0 then h a ∈ v2 (k - 1 - a.val / 2)
      else h a ∈ v1 (k - 1 - a.val / 2)) ∧
    (∀ h0 : 0 < s, D.Adj (h ⟨0, h0⟩) x) ∧
    (∀ a : Fin s, ∀ ha : a.val + 1 < s,
      if a.val % 2 = 0 then D.Adj (h a) (h ⟨a.val + 1, ha⟩)
      else D.Adj (h ⟨a.val + 1, ha⟩) (h a))
  have hP0 : P 0 Fin.elim0 :=
    ⟨fun a ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0, fun h ↦ by omega, fun a ↦ a.elim0⟩
  have hP_step : ∀ s, s < 2 * k → ∀ f : Fin s → V, P s f →
      (ν'' / 2) * n ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) := by
    intro s hs f ⟨hfinj, hfav, hfmem, hf0, hfadj⟩
    let Used : Finset V := insert x (B ∪ univ.image f)
    have hUsed_le : (#Used : ℝ) ≤ (#B : ℝ) + (s : ℝ) + 1 := by
      have h1 : #Used ≤ (#B + #(univ.image f)) + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
      have h2 : #(univ.image f) ≤ s := card_image_le.trans (by simp)
      exact_mod_cast (by omega : #Used ≤ #B + s + 1)
    have hmkP : ∀ w : V, w ∉ Used →
        (if s % 2 = 0 then w ∈ v2 (k - 1 - s / 2) else w ∈ v1 (k - 1 - s / 2)) →
        (s = 0 → D.Adj w x) →
        (∀ _hsp : 0 < s,
          if (s - 1) % 2 = 0 then D.Adj (f ⟨s - 1, by omega⟩) w
          else D.Adj w (f ⟨s - 1, by omega⟩)) →
        P (s + 1) (Fin.snoc f w) := by
      intro w hwU hwMem hw0 hwAdj
      have hwx : w ≠ x := fun h ↦ hwU (by rw [h]; exact mem_insert_self _ _)
      have hwB : w ∉ B := fun h ↦ hwU (mem_insert_of_mem (mem_union_left _ h))
      have hwf : ∀ a : Fin s, f a ≠ w := fun a h ↦
        hwU (mem_insert_of_mem (mem_union_right _ (h ▸ mem_image_of_mem f (mem_univ a))))
      refine ⟨snoc_injective_of_ne hfinj hwf,
        fun a ↦ Fin.lastCases (by simpa using ⟨hwx, hwB⟩) (fun a' ↦ by simpa using hfav a') a,
        fun a ↦ Fin.lastCases (by simpa using hwMem) (fun a' ↦ by simpa using hfmem a') a,
        ?_, ?_⟩
      · intro _
        by_cases hs0 : s = 0
        · subst hs0
          have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 := rfl
          rw [h0, Fin.snoc_last]; exact hw0 rfl
        · have heq : (⟨0, by omega⟩ : Fin (s + 1)) = (⟨0, by omega⟩ : Fin s).castSucc := rfl
          rw [heq, Fin.snoc_castSucc]; exact hf0 (by omega)
      · intro a ha
        by_cases ha_last : a.val + 1 = s
        · have ha_eq : a = (⟨s - 1, by omega⟩ : Fin s).castSucc := Fin.ext (by dsimp; omega)
          have ha1_eq : (⟨a.val + 1, ha⟩ : Fin (s + 1)) = Fin.last s := Fin.ext (by dsimp; omega)
          have haval : a.val = s - 1 := by omega
          rw [ha1_eq, Fin.snoc_last, ha_eq, Fin.snoc_castSucc]
          simpa [haval] using hwAdj (by omega)
        · have ha_lt : a.val + 1 < s := by omega
          let a' : Fin s := ⟨a.val, by omega⟩
          have ha_eq : a = a'.castSucc := rfl
          have ha1_eq :
              (⟨a.val + 1, ha⟩ : Fin (s + 1)) = (⟨a.val + 1, ha_lt⟩ : Fin s).castSucc := rfl
          have h1 : Fin.snoc (α := fun _ ↦ V) f w a = f a' := by rw [ha_eq, Fin.snoc_castSucc]
          rw [ha1_eq, Fin.snoc_castSucc, h1]; exact hfadj a' ha_lt
    have hext : ∀ Base : Finset V, ν'' * n ≤ (#Base : ℝ) →
        (∀ w ∈ Base, w ∉ Used → P (s + 1) (Fin.snoc f w)) →
        (ν'' / 2) * n ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) := by
      intro Base hBase hok
      have hsub : Base \ Used ⊆ univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w) := fun w hw ↦
        mem_filter.mpr ⟨mem_univ _, hok w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2⟩
      have h1 := card_sdiff_add_card_inter Base Used
      have h2 := card_le_card (inter_subset_right (s₁ := Base) (s₂ := Used))
      have h3 := card_le_card hsub
      have hdiff : (#Base : ℝ) - (#Used : ℝ) ≤
          (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) := by
        have h4 : (#Base : ℝ) ≤ (#(univ.filter fun w : V ↦ P (s + 1) (Fin.snoc f w)) : ℝ) +
            (#Used : ℝ) := by exact_mod_cast (show #Base ≤ _ + #Used by omega)
        linarith
      have hs_r : (s : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hs.le
      linarith
    by_cases hs0 : s = 0
    · subst hs0
      refine hext (univ.filter fun w ↦ D.Adj w x) ?_ (fun w hw hwU ↦
        hmkP w hwU (by simp [hv2_top]) (fun _ ↦ (mem_filter.mp hw).2) (fun h ↦ by omega))
      have hdegx : η * n ≤ (#(univ.filter fun w ↦ D.Adj w x) : ℝ) := by
        rw [← D.inDegree_eq_card_filter x]; exact (real_le_minSemidegree_iff.mp hdeg x).2
      have := mul_le_mul_of_nonneg_right (show ν'' ≤ η by linarith) hn_pos.le; linarith
    · by_cases hpar : s % 2 = 0
      · have hodd : (s - 1) % 2 ≠ 0 := by omega
        have hprev := hfmem ⟨s - 1, by omega⟩
        simp only [hodd, ↓reduceIte] at hprev
        rw [show k - 1 - (s - 1) / 2 = (k - 1 - s / 2) + 1 by omega, hv1_succ] at hprev
        have hcnt : ν'' * n ≤ (#((v2 (k - 1 - s / 2)).filter fun w ↦
            D.Adj w (f ⟨s - 1, by omega⟩)) : ℝ) := by
          simpa [v5, ncard_inNeighborSet_inter_eq_card_filter, n] using
            mem_robustOutNeighborhood_iff.mp hprev
        exact hext _ hcnt fun w hw hwU ↦ hmkP w hwU (by simp [hpar, (mem_filter.mp hw).1])
          (fun h ↦ (hs0 h).elim) (fun _ ↦ by simp [hodd, (mem_filter.mp hw).2])
      · have heven : (s - 1) % 2 = 0 := by omega
        have hprev := hfmem ⟨s - 1, by omega⟩
        simp only [heven, ↓reduceIte] at hprev
        rw [show (s - 1) / 2 = s / 2 by omega] at hprev
        have hcnt : ν'' * n ≤ (#((v1 (k - 1 - s / 2)).filter fun w ↦
            D.Adj (f ⟨s - 1, by omega⟩) w) : ℝ) := by
          simpa [v4, ncard_outNeighborSet_inter_eq_card_filter, n] using
            mem_robustInNeighborhood_iff.mp hprev
        exact hext _ hcnt fun w hw hwU ↦ hmkP w hwU (by simp [hpar, (mem_filter.mp hw).1])
          (fun h ↦ (hs0 h).elim) (fun _ ↦ by simp [heven, (mem_filter.mp hw).2])
  have hcnt := count_snoc_tuples P (m := 2 * k) (M := (ν'' / 2) * n) (by positivity) hP0 hP_step
  let σ : Fin (2 * k) → Fin (2 * k) := fun a ↦ ⟨2 * (k - 1 - a.val / 2) + a.val % 2, by omega⟩
  have hσ_inv : ∀ a : Fin (2 * k), σ (σ a) = a := fun a ↦ Fin.ext (by dsimp [σ]; omega)
  have hσ_inj : Function.Injective σ := Function.Involutive.injective hσ_inv
  refine ⟨univ.filter fun g ↦ IsAbsGadget D hk1 x g ∧ ∀ a : Fin (2 * k), g a ∉ B,
    fun _ h ↦ (mem_filter.mp h).2, ?_⟩
  have hle : #(univ.filter (P (2 * k))) ≤
      #(univ.filter fun g ↦ IsAbsGadget D hk1 x g ∧ ∀ a : Fin (2 * k), g a ∉ B) := by
    refine card_le_card_of_injOn (fun h ↦ h ∘ σ) ?_ ?_
    · intro h hh
      rcases (mem_filter.mp hh).2 with ⟨hhinj, hhav, hhmem, hh0, hhadj⟩
      refine mem_filter.mpr ⟨mem_univ _,
        (isAbsGadget_iff D hk1 x (h ∘ σ)).mpr
          ⟨hhinj.comp hσ_inj, fun a ↦ (hhav (σ a)).1, ?_, ?_, ?_, ?_⟩,
        fun a ↦ (hhav (σ a)).2⟩
      · intro i
        have h1 : σ ⟨2 * i.val, by omega⟩ = ⟨2 * (k - 1 - i.val), by omega⟩ :=
          Fin.ext (by dsimp [σ]; omega)
        have h2 : σ ⟨2 * i.val + 1, by omega⟩ = ⟨2 * (k - 1 - i.val) + 1, by omega⟩ :=
          Fin.ext (by dsimp [σ]; omega)
        change D.Adj (h (σ ⟨2 * i.val, by omega⟩)) (h (σ ⟨2 * i.val + 1, by omega⟩))
        rw [h1, h2]; simpa using hhadj ⟨2 * (k - 1 - i.val), by omega⟩ (by dsimp; omega)
      · intro i
        have h1 : σ ⟨2 * i.val, by omega⟩ = ⟨2 * (k - 1 - (i.val + 1)) + 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [σ]; omega)
        have h2 : σ ⟨2 * (i.val + 1) + 1, by omega⟩ = ⟨2 * (k - 1 - (i.val + 1)) + 1, by omega⟩ :=
          Fin.ext (by dsimp [σ]; omega)
        change D.Adj (h (σ ⟨2 * i.val, by omega⟩)) (h (σ ⟨2 * (i.val + 1) + 1, by omega⟩))
        rw [h1, h2]
        have hodd : (2 * (k - 1 - (i.val + 1)) + 1) % 2 ≠ 0 := by omega
        simpa [hodd] using hhadj ⟨2 * (k - 1 - (i.val + 1)) + 1, by omega⟩ (by dsimp; omega)
      · have h1 : σ ⟨2 * (k - 1), by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by dsimp [σ]; omega)
        change D.Adj (h (σ ⟨2 * (k - 1), by omega⟩)) x; rw [h1]; exact hh0 (by omega)
      · have h1 : σ ⟨1, by omega⟩ = ⟨2 * (k - 1) + 1, by omega⟩ := Fin.ext (by dsimp [σ])
        change D.Adj x (h (σ ⟨1, by omega⟩)); rw [h1]
        have hm := hhmem ⟨2 * (k - 1) + 1, by omega⟩
        have hodd : (2 * (k - 1) + 1) % 2 ≠ 0 := by omega
        have ht : k - 1 - (2 * (k - 1) + 1) / 2 = 0 := by omega
        simp only [hodd, ↓reduceIte, ht] at hm; exact (mem_filter.mp hm).2
    · intro h₁ _ h₂ _ hEq; funext a
      simpa [Function.comp_apply, hσ_inv] using congrFun hEq (σ a)
  rw [← mul_pow]; exact hcnt.trans (Nat.cast_le.mpr hle)

/-- A **directed swap tuple** `g : Fin (1 + 4 * k) → V` for `(w, c_v, d_v)` avoiding `B`:
- `g 0 = y` is a directed 2-path midpoint (`c_v → y → d_v`),
- `g (1 .. 2 * k)` is a KOT absorbing gadget `IsAbsGadget D hk w`, and
- `g (2 * k + 1 .. 4 * k)` is a KOT absorbing gadget `IsAbsGadget D hk y`. -/
def IsDirSwapTuple {V : Type*} (D : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (w c_v d_v : V) (B : Finset V) (g : Fin (1 + 4 * k) → V) : Prop :=
  Function.Injective g ∧ (∀ p : Fin (1 + 4 * k), g p ≠ w ∧ g p ∉ B) ∧
  D.Adj c_v (g ⟨0, by omega⟩) ∧ D.Adj (g ⟨0, by omega⟩) d_v ∧
  IsAbsGadget D hk w (fun a : Fin (2 * k) ↦ g ⟨1 + a.val, by omega⟩) ∧
  IsAbsGadget D hk (g ⟨0, by omega⟩) (fun a : Fin (2 * k) ↦ g ⟨1 + 2 * k + a.val, by omega⟩)

lemma isDirSwapTuple_def {V : Type*} (D : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (w c_v d_v : V) (B : Finset V) (g : Fin (1 + 4 * k) → V) :
    IsDirSwapTuple D hk w c_v d_v B g =
      (Function.Injective g ∧ (∀ p : Fin (1 + 4 * k), g p ≠ w ∧ g p ∉ B) ∧
        D.Adj c_v (g ⟨0, by omega⟩) ∧ D.Adj (g ⟨0, by omega⟩) d_v ∧
        IsAbsGadget D hk w (fun a : Fin (2 * k) ↦ g ⟨1 + a.val, by omega⟩) ∧
        IsAbsGadget D hk (g ⟨0, by omega⟩)
          (fun a : Fin (2 * k) ↦ g ⟨1 + 2 * k + a.val, by omega⟩)) := by rfl

/-- Dense counting of directed swap tuples `IsDirSwapTuple`: at least
`(ν'' / 2) ^ (1 + 4 * k) * |V| ^ (1 + 4 * k)` tuples avoid `B` whenever `(c_v, d_v)` has at least
`(η ^ 2 / 2) * |V|` directed 2-path midpoints `y`. -/
theorem card_dirSwapTuples_ge {V : Type*} [Fintype V] {D : Digraph V} {ν'' τ η : ℝ}
    (hexp : D.IsRobustExpander ν'' ν'' (2 * τ))
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν''0 : 0 < ν'') (hν''η : ν'' + 2 * τ ≤ η) (hν''_eta2 : ν'' ≤ η ^ 2 / 2)
    (h4τ : 4 * τ < 1) (hτ0 : 0 < τ)
    {k : ℕ} (hk_ge : Nat.ceil (1 / (2 * ν'')) + 2 ≤ k)
    (B : Finset V) (hB : (#B : ℝ) + 4 * (k : ℝ) + 2 ≤ (ν'' / 2) * (Fintype.card V : ℝ))
    (w c_v d_v : V) [DecidableRel D.Adj]
    (hcd : (η ^ 2 / 2) * (Fintype.card V : ℝ) ≤
      (#(univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v) : ℝ)) :
    ∃ S : Finset (Fin (1 + 4 * k) → V),
      (∀ g ∈ S, IsDirSwapTuple D (by omega : 1 ≤ k) w c_v d_v B g) ∧
      (ν'' / 2) ^ (1 + 4 * k) * (Fintype.card V : ℝ) ^ (1 + 4 * k) ≤ (#S : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hk1 : 1 ≤ k := by omega
  have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have hn_pos : 0 < n := pos_of_mul_pos_right (a := ν'' / 2) (by linarith) (by positivity)
  let Yset : Finset V := (univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v) \ insert w B
  have hY_card : (ν'' / 2) * n ≤ (#Yset : ℝ) := by
    have h1 := card_sdiff_add_card_inter (univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v)
      (insert w B)
    change #Yset + #((univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v) ∩ insert w B) =
      #(univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v) at h1
    have h2 : #((univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v) ∩ insert w B) ≤ #B + 1 :=
      (card_le_card inter_subset_right).trans (card_insert_le w B)
    have h3 : (#(univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v) : ℝ) ≤
        (#Yset : ℝ) + (#B : ℝ) + 1 := by
      exact_mod_cast (show #(univ.filter fun y ↦ D.Adj c_v y ∧ D.Adj y d_v) ≤
        #Yset + #B + 1 by omega)
    have := mul_le_mul_of_nonneg_right hν''_eta2 hn_pos.le; linarith
  let Gw : V → Finset (Fin (2 * k) → V) := fun y ↦
    univ.filter fun gw ↦ IsAbsGadget D hk1 w gw ∧ ∀ a : Fin (2 * k), gw a ∉ insert y B
  have hGw_card : ∀ y : V, (ν'' / 2) ^ (2 * k) * n ^ (2 * k) ≤ (#(Gw y) : ℝ) := fun y ↦ by
    have hBy : (#(insert y B) : ℝ) + 2 * (k : ℝ) + 1 ≤ (ν'' / 2) * n := by
      have h1 : (#(insert y B) : ℝ) ≤ (#B : ℝ) + 1 := by exact_mod_cast card_insert_le y B
      linarith
    obtain ⟨S, hS_sub, hS_lb⟩ :=
      card_absGadgets_avoiding_ge hexp hdeg hν''0 hν''η h4τ hτ0 hk_ge (insert y B) hBy w
    exact hS_lb.trans (Nat.cast_le.mpr
      (card_le_card fun g hg ↦ mem_filter.mpr ⟨mem_univ _, hS_sub g hg⟩))
  let Gy : V → (Fin (2 * k) → V) → Finset (Fin (2 * k) → V) := fun y gw ↦
    univ.filter fun gy ↦ IsAbsGadget D hk1 y gy ∧
      ∀ a : Fin (2 * k), gy a ∉ insert w (B ∪ univ.image gw)
  have hGy_card : ∀ (y : V) (gw : Fin (2 * k) → V),
      (ν'' / 2) ^ (2 * k) * n ^ (2 * k) ≤ (#(Gy y gw) : ℝ) := fun y gw ↦ by
    have hBgy : (#(insert w (B ∪ univ.image gw)) : ℝ) + 2 * (k : ℝ) + 1 ≤ (ν'' / 2) * n := by
      have h1 : #(insert w (B ∪ univ.image gw)) ≤ (#B + 2 * k) + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right
          ((card_union_le _ _).trans (Nat.add_le_add_left
            (card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])) _)) 1)
      have h1r : (#(insert w (B ∪ univ.image gw)) : ℝ) ≤ (#B : ℝ) + 2 * (k : ℝ) + 1 := by
        exact_mod_cast h1
      linarith
    obtain ⟨S, hS_sub, hS_lb⟩ :=
      card_absGadgets_avoiding_ge hexp hdeg hν''0 hν''η h4τ hτ0 hk_ge
        (insert w (B ∪ univ.image gw)) hBgy y
    exact hS_lb.trans (Nat.cast_le.mpr
      (card_le_card fun g hg ↦ mem_filter.mpr ⟨mem_univ _, hS_sub g hg⟩))
  let Triples := (Yset.sigma Gw).sigma fun p ↦ Gy p.1 p.2
  let pack : (Σ p : (Σ _ : V, Fin (2 * k) → V), Fin (2 * k) → V) → (Fin (1 + 4 * k) → V) :=
    fun t p ↦
      if h0 : p.val = 0 then t.1.1
      else if h1 : p.val < 1 + 2 * k then t.1.2 ⟨p.val - 1, by omega⟩
      else t.2 ⟨p.val - (1 + 2 * k), by omega⟩
  have hpack_inj : Set.InjOn pack (Triples : Set _) := by
    rintro ⟨⟨y₁, gw₁⟩, gy₁⟩ _ ⟨⟨y₂, gw₂⟩, gy₂⟩ _ hEq
    have hy : y₁ = y₂ := by simpa [pack] using congrFun hEq ⟨0, by omega⟩
    have hgw : gw₁ = gw₂ := funext fun a ↦ by
      have h := congrFun hEq ⟨1 + a.val, by omega⟩
      simpa [pack, show 1 + a.val ≠ 0 by omega, show 1 + a.val < 1 + 2 * k by omega] using h
    have hgy : gy₁ = gy₂ := funext fun a ↦ by
      have h := congrFun hEq ⟨1 + 2 * k + a.val, by omega⟩
      simpa [pack, show 1 + 2 * k + a.val ≠ 0 by omega,
        show ¬ (1 + 2 * k + a.val < 1 + 2 * k) by omega] using h
    subst hy; subst hgw; subst hgy; rfl
  have hpack_maps : Set.MapsTo pack (Triples : Set _)
      ((univ.filter (IsDirSwapTuple D hk1 w c_v d_v B)) : Set _) := by
    rintro ⟨⟨y, gw⟩, gy⟩ ht
    rcases mem_sigma.mp ht with ⟨hp, hgy⟩
    rcases mem_sigma.mp hp with ⟨hy, hgw⟩
    rcases mem_sdiff.mp hy with ⟨hy_cd, hy_not⟩
    rcases (mem_filter.mp hgw).2 with ⟨hgw_gad, hgw_av⟩
    rcases (mem_filter.mp hgy).2 with ⟨hgy_gad, hgy_av⟩
    dsimp only at hgw_av hgy_av
    obtain ⟨hgw_inj, hgw_ne, _, _, _, _⟩ := (isAbsGadget_iff D hk1 w gw).mp hgw_gad
    obtain ⟨hgy_inj, hgy_ne, _, _, _, _⟩ := (isAbsGadget_iff D hk1 y gy).mp hgy_gad
    have hyw : y ≠ w := fun h ↦ hy_not (by rw [h]; exact mem_insert_self _ _)
    have hyB : y ∉ B := fun h ↦ hy_not (mem_insert_of_mem h)
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p₁ p₂ hEq
      dsimp only [pack] at hEq; split_ifs at hEq with h10 h20 h21 h11 h20' h21' h20'' h21''
      all_goals try exact Fin.ext (by omega)
      · exfalso; exact hgw_av ⟨p₂.val - 1, by omega⟩ (by rw [← hEq]; exact mem_insert_self _ _)
      · exfalso; exact hgy_ne _ hEq.symm
      · exfalso; exact hgw_av ⟨p₁.val - 1, by omega⟩ (by rw [hEq]; exact mem_insert_self _ _)
      · have := congrArg Fin.val (hgw_inj hEq); dsimp at this; exact Fin.ext (by omega)
      · exfalso; exact hgy_av _ (mem_insert_of_mem (mem_union_right _
          (hEq ▸ mem_image_of_mem gw (mem_univ _))))
      · exfalso; exact hgy_ne _ hEq
      · exfalso; exact hgy_av _ (mem_insert_of_mem (mem_union_right _
          (hEq.symm ▸ mem_image_of_mem gw (mem_univ _))))
      · have := congrArg Fin.val (hgy_inj hEq); dsimp at this; exact Fin.ext (by omega)
    · intro p; dsimp only [pack]; split_ifs with h0 h1
      · exact ⟨hyw, hyB⟩
      · exact ⟨hgw_ne _, fun h ↦ hgw_av _ (mem_insert_of_mem h)⟩
      · exact ⟨fun h ↦ hgy_av ⟨p.val - (1 + 2 * k), by omega⟩
            (by rw [h]; exact mem_insert_self _ _),
          fun h ↦ hgy_av _ (mem_insert_of_mem (mem_union_left _ h))⟩
    · simpa [pack] using (mem_filter.mp hy_cd).2.1
    · simpa [pack] using (mem_filter.mp hy_cd).2.2
    · convert hgw_gad using 1; funext a
      simp [pack, show 1 + a.val < 1 + 2 * k by omega]
    · have h0 : pack ⟨⟨y, gw⟩, gy⟩ ⟨0, by omega⟩ = y := rfl
      rw [h0]; convert hgy_gad using 1; funext a
      simp [pack, show ¬ (1 + 2 * k + a.val < 1 + 2 * k) by omega]
  have hTriples_lb : (ν'' / 2) ^ (1 + 4 * k) * n ^ (1 + 4 * k) ≤ (#Triples : ℝ) := by
    set M := (ν'' / 2) ^ (2 * k) * n ^ (2 * k)
    have hM0 : 0 ≤ M := by positivity
    have h1 : (#(Yset.sigma Gw) : ℝ) * M ≤ (#Triples : ℝ) := by
      have hcardT : (#Triples : ℝ) = ∑ p ∈ Yset.sigma Gw, (#(Gy p.1 p.2) : ℝ) := by
        dsimp only [Triples]; rw [Finset.card_sigma, Nat.cast_sum]
      rw [hcardT]
      calc (#(Yset.sigma Gw) : ℝ) * M = ∑ _p ∈ Yset.sigma Gw, M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ Yset.sigma Gw, (#(Gy p.1 p.2) : ℝ) := sum_le_sum fun p _ ↦ hGy_card p.1 p.2
    have h2 : (#Yset : ℝ) * M ≤ (#(Yset.sigma Gw) : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc (#Yset : ℝ) * M = ∑ _y ∈ Yset, M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Yset, (#(Gw y) : ℝ) := sum_le_sum fun y _ ↦ hGw_card y
    have h3 : (ν'' / 2) ^ (1 + 4 * k) * n ^ (1 + 4 * k) = ((ν'' / 2) * n) * M * M := by
      dsimp only [M]
      rw [show 1 + 4 * k = 1 + (2 * k + 2 * k) by omega, pow_add, pow_add, pow_add, pow_add,
        pow_one, pow_one]
      ring
    rw [h3]
    exact (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hY_card hM0).trans h2) hM0).trans h1
  refine ⟨univ.filter (IsDirSwapTuple D hk1 w c_v d_v B), fun _ h ↦ (mem_filter.mp h).2, ?_⟩
  exact hTriples_lb.trans (Nat.cast_le.mpr (card_le_card_of_injOn pack hpack_maps hpack_inj))

end DirSwapCounting

/-! ### Section 3: Non-Vacuity and Non-Tautology Witnesses -/

section GadgetWitnesses

/-- Positive witness: in the complete loopless digraph on `Fin 6`, `g = [1, 2, 3, 4, 5]` is a
directed swap tuple of order `k = 1` for `(0, 0, 0)` avoiding `∅`. -/
theorem isDirSwapTuple_top_loopless_fin6 :
    IsDirSwapTuple (⊤ : Digraph (Fin 6)).loopless (le_refl 1) (0 : Fin 6) 0 0 ∅
      (fun p : Fin 5 ↦ ⟨p.val + 1, by omega⟩) := by
  refine ⟨fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
    fun p ↦ ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, notMem_empty _⟩,
    by simp [loopless_adj], by simp [loopless_adj], ?_, ?_⟩
  · exact (isAbsGadget_iff _ _ _ _).mpr
      ⟨fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
        fun a h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun i ↦ by fin_cases i; simp [loopless_adj], fun i ↦ i.elim0,
        by simp [loopless_adj], by simp [loopless_adj]⟩
  · exact (isAbsGadget_iff _ _ _ _).mpr
      ⟨fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega),
        fun a h ↦ by have := congrArg Fin.val h; dsimp at this; omega,
        fun i ↦ by fin_cases i; simp [loopless_adj], fun i ↦ i.elim0,
        by simp [loopless_adj], by simp [loopless_adj]⟩

/-- Negative witness: the empty digraph `⊥` admits no directed swap tuple. -/
theorem not_isDirSwapTuple_bot {V : Type*} {k : ℕ} (hk : 1 ≤ k) (w c_v d_v : V) (B : Finset V)
    (g : Fin (1 + 4 * k) → V) : ¬ IsDirSwapTuple (⊥ : Digraph V) hk w c_v d_v B g :=
  fun h ↦ h.2.2.1

end GadgetWitnesses

end Digraph
