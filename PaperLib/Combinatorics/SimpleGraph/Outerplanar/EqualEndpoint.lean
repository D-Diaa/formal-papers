module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.IntervalStep
import PaperLib.Data.Finset.PairCounting

/-!
# Equal-Endpoint Interval Extensions and Simultaneous Induction Step

Completes the inductive-step analysis for boundary-constrained proper conflict-free interval list
extensions on non-crossing interval graphs (`SimpleGraph.IsNoncrossingInterval`) and assembles the
full stage-$m$ interval induction theorem:
- **Case B ($p_1 \sim_H m - 1$), equal endpoints ($b = a$)**: three-piece separator gluing across
  $([0..q], [q..p_1], [p_1..m - 1])$, Subcase B0a ($0 \sim_H q$), Subcase B0c ($0 \not\sim_H q$ and
  $p_1 - q \ge 2$, using both mutual anchoring and the stage-$k$ precolored outerplanar induction
  hypothesis when $H[\{q, \dots, p_1\}]$ is chordless of size $5$ with constant $4$-lists), and
  Subcase B0b ($0 \not\sim_H q$ and $p_1 - q = 1$, via reversal symmetry and sharp $m = 3$
  mutual-anchoring pair counts).
- **Stage-$m$ interval induction step**: combines the $m = 3$, chordless $m = 4$, and chordless
  $m = 5$ base cases with Case A, Case B ($b = a$), and Case B ($b \ne a$).

## Main declarations

- `SimpleGraph.interval_step_case_B_equal`: equal-endpoint extension ($b = a$) when an interior
  vertex $p_1$ is adjacent to both $0$ and $m - 1$.
- `SimpleGraph.intervalIHAt_of_lt`: establishes `SimpleGraph.IntervalIHAt C m` from
  `IntervalIHAt C k` and `PrecoloredIHAt C k` for all $k < m$.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.Finset
open PaperLib.SimpleGraph (le_ncard_neighborSet_of_strictMono
  ncard_neighborSet_comap_finSubinterval_add_le_of_strictMono
  glueFinColoring glueFinColoring_of_le glueFinColoring_of_ge
  isIntervalExtensionColoring_glue unique_neighbor_at_zero unique_neighbor_at_last
  unique_neighbor_at_interior_left unique_neighbor_at_interior_right)

/-! ### 1. Separator Geometry, Degree Helpers, and Three-Piece Gluing -/

section ThreePieceGluing

variable {C : Type*}

private abbrev subGraph {m : ℕ} (H : SimpleGraph (Fin m)) {a₀ k : ℕ} (h : a₀ + k ≤ m) :
    SimpleGraph (Fin k) :=
  H.comap (finSubintervalOrderEmb h).toEmbedding

private abbrev subList {m : ℕ} (L : Fin m → Finset C) {a₀ k : ℕ} (h : a₀ + k ≤ m) :
    Fin k → Finset C :=
  L ∘ finSubintervalOrderEmb h

private abbrev SubExt {m : ℕ} (H : SimpleGraph (Fin m)) (L : Fin m → Finset C)
    {a₀ k : ℕ} (h : a₀ + k ≤ m) (a b ξ η : C) : Prop :=
  (subGraph H h).AdmitsIntervalExtension (subList L h) a b ξ η

private abbrev IntListCond {m : ℕ} (H : SimpleGraph (Fin m)) (L : Fin m → Finset C) : Prop :=
  ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card

private abbrev SepSub {m s : ℕ} (H : SimpleGraph (Fin m)) (hsm : 0 + (s + 1) ≤ m) (q : ℕ) : Prop :=
  ∀ x y : Fin (s + 1), x.val < q → q < y.val →
    ¬ (x.val = 0 ∧ y.val + 1 = s + 1) → ¬ (subGraph H hsm).Adj x y

/-- Bundled separator and minimum-positive-left-neighbor data at `(s, q)` inside `H`. -/
private abbrev MinSepAt {m s q : ℕ} (hm : 4 ≤ m) (hsm : s + 2 ≤ m) (hqs : q < s)
    (H : SimpleGraph (Fin m)) : Prop :=
  H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩ ∧ H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩ ∧
    H.Adj ⟨q, by omega⟩ ⟨s, by omega⟩ ∧
    (∀ x : Fin m, 0 < x.val → x.val < q → ¬ H.Adj x ⟨s, by omega⟩) ∧
    SepSub H (show 0 + (s + 1) ≤ m by omega) q

private lemma fin_mk_lt {m a b : ℕ} (ha : a < m) (hb : b < m) (hab : a < b) :
    (⟨a, ha⟩ : Fin m) < ⟨b, hb⟩ := by rwa [Fin.lt_def]

private lemma adj_pred_of_pos {m k : ℕ} {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hk1 : 1 ≤ k) (hkm : k < m) : H.Adj ⟨k, hkm⟩ ⟨k - 1, by omega⟩ := by
  have hstep := hH.adj_succ ⟨k - 1, by omega⟩ (by dsimp; omega)
  have heq : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, hkm⟩ := Fin.ext (by dsimp; omega)
  exact (heq ▸ hstep).symm

private lemma two_le_of_not_adj_zero {m q : ℕ} (hq1 : 1 ≤ q) (hqm : q < m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hnot : ¬ H.Adj ⟨0, by omega⟩ ⟨q, hqm⟩) : 2 ≤ q := by
  by_contra hlt2
  have heq : (⟨q, hqm⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
  exact hnot (heq ▸ hH.adj_succ ⟨0, by omega⟩ (by dsimp; omega))

private lemma card_pair_union_le [DecidableEq C] (a b : C) {F : Finset C} {r : ℕ}
    (hF : F.card ≤ r) : ({a, b} ∪ F).card ≤ 2 + r := by
  have := Finset.card_union_le ({a, b} : Finset C) F
  have := Finset.card_le_two (a := a) (b := b); omega

private lemma pick_avoiding_triple (a ξ η : C) {F : Finset C} (S : Finset C)
    (hF : F.card ≤ 1) (hS : 5 ≤ S.card) :
    ∃ δ ∈ S, δ ≠ a ∧ δ ≠ ξ ∧ δ ≠ η ∧ δ ∉ F := by
  classical
  have := Finset.card_union_le ({a, ξ, η} : Finset C) F
  have := Finset.card_le_three (a := a) (b := ξ) (c := η)
  obtain ⟨δ, hδS, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {a, ξ, η} ∪ F) (t := S) (by omega)
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact ⟨δ, hδS, hnot.1.1, hnot.1.2.1, hnot.1.2.2, hnot.2⟩

private lemma four_le_card_of_adj₂ {m p u₁ u₂ : ℕ} {H : SimpleGraph (Fin m)}
    {L : Fin m → Finset C} (hL : IntListCond H L)
    (hp0 : 0 < p) (hpm : p + 1 < m) (hu₂ : u₂ < m) (h12 : u₁ < u₂)
    (ha1 : H.Adj ⟨p, by omega⟩ ⟨u₁, by omega⟩) (ha2 : H.Adj ⟨p, by omega⟩ ⟨u₂, hu₂⟩) :
    4 ≤ (L ⟨p, by omega⟩).card := by
  have : 2 ≤ (H.neighborSet ⟨p, by omega⟩).ncard :=
    le_ncard_neighborSet_of_strictMono ![⟨u₁, by omega⟩, ⟨u₂, hu₂⟩]
      (Fin.strictMono_iff_lt_succ.mpr fun | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
      (fun | ⟨0, _⟩ => ha1 | ⟨1, _⟩ => ha2)
  have := hL ⟨p, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega

private lemma five_le_card_of_adj₃ {m p u₁ u₂ u₃ : ℕ} {H : SimpleGraph (Fin m)}
    {L : Fin m → Finset C} (hL : IntListCond H L)
    (hp0 : 0 < p) (hpm : p + 1 < m) (hu₃ : u₃ < m) (h12 : u₁ < u₂) (h23 : u₂ < u₃)
    (ha1 : H.Adj ⟨p, by omega⟩ ⟨u₁, by omega⟩) (ha2 : H.Adj ⟨p, by omega⟩ ⟨u₂, by omega⟩)
    (ha3 : H.Adj ⟨p, by omega⟩ ⟨u₃, hu₃⟩) :
    5 ≤ (L ⟨p, by omega⟩).card := by
  have : 3 ≤ (H.neighborSet ⟨p, by omega⟩).ncard :=
    le_ncard_neighborSet_of_strictMono ![⟨u₁, by omega⟩, ⟨u₂, by omega⟩, ⟨u₃, hu₃⟩]
      (Fin.strictMono_iff_lt_succ.mpr fun
        | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
        | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
      (fun | ⟨0, _⟩ => ha1 | ⟨1, _⟩ => ha2 | ⟨2, _⟩ => ha3)
  have := hL ⟨p, by omega⟩ (by dsimp; omega) (by dsimp; omega); omega

/-- Unified list-size lower bound at `s`: `0 < q < m - 1` give `5`, `s - 1` adds `1` when
`2 ≤ s - q`, and `s + 1` adds `1` when `s + 3 ≤ m`. -/
private lemma card_list_at_s_ge {m s q : ℕ} (hq1 : 1 ≤ q) (hqs : q < s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩) (hadj_qs : H.Adj ⟨q, by omega⟩ ⟨s, by omega⟩)
    (hadjm : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩)
    {L : Fin m → Finset C} (hL : IntListCond H L) :
    5 + (if 2 ≤ s - q then 1 else 0) + (if s + 3 ≤ m then 1 else 0) ≤
      (L ⟨s, by omega⟩).card := by
  have hLs := hL ⟨s, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  have hprev := adj_pred_of_pos hH (by omega) (show s < m by omega)
  by_cases hsq2 : 2 ≤ s - q <;> by_cases hsm3 : s + 3 ≤ m
  · have : 5 ≤ (H.neighborSet ⟨s, by omega⟩).ncard :=
      le_ncard_neighborSet_of_strictMono
        ![⟨0, by omega⟩, ⟨q, by omega⟩, ⟨s - 1, by omega⟩, ⟨s + 1, by omega⟩, ⟨m - 1, by omega⟩]
        (Fin.strictMono_iff_lt_succ.mpr fun
          | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨2, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨3, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
        (fun
          | ⟨0, _⟩ => hadj0.symm
          | ⟨1, _⟩ => hadj_qs.symm
          | ⟨2, _⟩ => hprev
          | ⟨3, _⟩ => hH.adj_succ ⟨s, by omega⟩ (by dsimp; omega)
          | ⟨4, _⟩ => hadjm)
    simp only [hsq2, hsm3, ↓reduceIte]; omega
  · have : 4 ≤ (H.neighborSet ⟨s, by omega⟩).ncard :=
      le_ncard_neighborSet_of_strictMono
        ![⟨0, by omega⟩, ⟨q, by omega⟩, ⟨s - 1, by omega⟩, ⟨m - 1, by omega⟩]
        (Fin.strictMono_iff_lt_succ.mpr fun
          | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨2, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
        (fun | ⟨0, _⟩ => hadj0.symm | ⟨1, _⟩ => hadj_qs.symm | ⟨2, _⟩ => hprev | ⟨3, _⟩ => hadjm)
    simp only [hsq2, hsm3, ↓reduceIte]; omega
  · have : 4 ≤ (H.neighborSet ⟨s, by omega⟩).ncard :=
      le_ncard_neighborSet_of_strictMono
        ![⟨0, by omega⟩, ⟨q, by omega⟩, ⟨s + 1, by omega⟩, ⟨m - 1, by omega⟩]
        (Fin.strictMono_iff_lt_succ.mpr fun
          | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨2, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
        (fun
          | ⟨0, _⟩ => hadj0.symm
          | ⟨1, _⟩ => hadj_qs.symm
          | ⟨2, _⟩ => hH.adj_succ ⟨s, by omega⟩ (by dsimp; omega)
          | ⟨3, _⟩ => hadjm)
    simp only [hsq2, hsm3, ↓reduceIte]; omega
  · have : 3 ≤ (H.neighborSet ⟨s, by omega⟩).ncard :=
      le_ncard_neighborSet_of_strictMono
        ![⟨0, by omega⟩, ⟨q, by omega⟩, ⟨m - 1, by omega⟩]
        (Fin.strictMono_iff_lt_succ.mpr fun
          | ⟨0, _⟩ => by rw [Fin.lt_def]; dsimp; omega
          | ⟨1, _⟩ => by rw [Fin.lt_def]; dsimp; omega)
        (fun | ⟨0, _⟩ => hadj0.symm | ⟨1, _⟩ => hadj_qs.symm | ⟨2, _⟩ => hadjm)
    simp only [hsq2, hsm3, ↓reduceIte]; omega

private lemma adj_zero_and_last_comap_revPerm {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s)
    (hsm : s + 2 ≤ m) {H : SimpleGraph (Fin m)}
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩) (hadjm : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩) :
    (H.comap Fin.revPerm.toEmbedding).Adj ⟨0, by omega⟩ ⟨m - 1 - s, by omega⟩ ∧
      (H.comap Fin.revPerm.toEmbedding).Adj ⟨m - 1 - s, by omega⟩ ⟨m - 1, by omega⟩ := by
  have h0 : (Fin.rev (⟨0, by omega⟩ : Fin m)) = ⟨m - 1, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev])
  have hs : (Fin.rev (⟨m - 1 - s, by omega⟩ : Fin m)) = ⟨s, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  have hm1 : (Fin.rev (⟨m - 1, by omega⟩ : Fin m)) = ⟨0, by omega⟩ :=
    Fin.ext (by simp [Fin.val_rev]; omega)
  refine ⟨?_, ?_⟩
  · change H.Adj (Fin.rev ⟨0, by omega⟩) (Fin.rev ⟨m - 1 - s, by omega⟩)
    rw [h0, hs]; exact hadjm.symm
  · change H.Adj (Fin.rev ⟨m - 1 - s, by omega⟩) (Fin.rev ⟨m - 1, by omega⟩)
    rw [hs, hm1]; exact hadj0.symm

private lemma sep_of_adj_zero_and_last {m s : ℕ} (hm : 4 ≤ m) (hs1 : 1 ≤ s) (hsm : s + 2 ≤ m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩) (hadjm : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩) :
    ∀ x y : Fin m, x.val < s → s < y.val → ¬ (x.val = 0 ∧ y.val + 1 = m) → ¬ H.Adj x y := by
  intro x y hxs hsy hnot hadj
  by_cases hx0 : x.val = 0
  · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0] at hadj
    exact hH.hasNoncrossingEdges.not_adj_of_lt (fin_mk_lt _ _ hs1) (by rwa [Fin.lt_def])
      (show y < ⟨m - 1, by omega⟩ by rw [Fin.lt_def]; dsimp; have := y.isLt; omega) hadj hadjm
  · exact hH.hasNoncrossingEdges.not_adj_of_lt
      (show (⟨0, by omega⟩ : Fin m) < x by rw [Fin.lt_def]; dsimp; omega)
      (by rwa [Fin.lt_def]) (by rwa [Fin.lt_def]) hadj0 hadj

private lemma connected_of_isNoncrossingInterval {k : ℕ} {G : SimpleGraph (Fin k)}
    (hG : G.IsNoncrossingInterval) : G.Connected := by
  have hk2 : 2 ≤ k := hG.two_le
  have reach_zero : ∀ (n : ℕ) (hn : n < k), G.Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Reachable.rfl
    | succ n ih => intro hn; exact (ih (by omega)).trans (hG.adj_succ ⟨n, by omega⟩ hn).reachable
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact ⟨fun u v ↦ (reach_zero u.val u.isLt).symm.trans (reach_zero v.val v.isLt)⟩

private lemma eta_right_of_isIntervalExtensionColoring {k : ℕ} {G : SimpleGraph (Fin k)}
    {L : Fin k → Finset C} {a₀ b₀ ξ₀ η₀ : C} {c : Fin k → C}
    (hc : G.IsIntervalExtensionColoring L a₀ b₀ ξ₀ η₀ c) :
    G.IsIntervalExtensionColoring L a₀ b₀ ξ₀ b₀ c := by
  rw [isIntervalExtensionColoring_iff_existsUnique] at hc ⊢
  rcases hc with ⟨hk, h0, hk1, hL, hprop, huniq, hξ, _⟩
  refine ⟨hk, h0, hk1, hL, hprop, huniq, hξ, fun z p hzk hp0 hpk hzp heq ↦ ?_⟩
  exact hprop z p hzp (by omega) (by omega) ((hk1 z hzk).trans heq.symm)

private lemma mem_comp_subinterval_zero {m s q : ℕ} (hsm : 0 + (s + 1) ≤ m) (hq : q < s + 1)
    (L : Fin m → Finset C) {x : C} (hx : x ∈ L ⟨q, by omega⟩) :
    x ∈ (subList L hsm) ⟨q, hq⟩ := by
  change x ∈ L (finSubintervalOrderEmb hsm ⟨q, hq⟩)
  rwa [show finSubintervalOrderEmb hsm ⟨q, hq⟩ = ⟨q, by omega⟩ from Fin.ext (by simp)]

private lemma comap_subinterval_comp_eq {m a₁ k₁ a₂ k₂ a₃ : ℕ} (h1 : a₁ + k₁ ≤ m)
    (h2 : a₂ + k₂ ≤ k₁) (h3 : a₃ + k₂ ≤ m) (ha : a₁ + a₂ = a₃) (H : SimpleGraph (Fin m)) :
    subGraph (subGraph H h1) h2 = subGraph H h3 := by
  ext x y
  change H.Adj (finSubintervalOrderEmb h1 (finSubintervalOrderEmb h2 x))
      (finSubintervalOrderEmb h1 (finSubintervalOrderEmb h2 y)) ↔
    H.Adj (finSubintervalOrderEmb h3 x) (finSubintervalOrderEmb h3 y)
  rw [show finSubintervalOrderEmb h1 (finSubintervalOrderEmb h2 x) =
      finSubintervalOrderEmb h3 x from Fin.ext (by simp; omega),
    show finSubintervalOrderEmb h1 (finSubintervalOrderEmb h2 y) =
      finSubintervalOrderEmb h3 y from Fin.ext (by simp; omega)]

private lemma comp_subinterval_comp_eq {m a₁ k₁ a₂ k₂ a₃ : ℕ} (h1 : a₁ + k₁ ≤ m)
    (h2 : a₂ + k₂ ≤ k₁) (h3 : a₃ + k₂ ≤ m) (ha : a₁ + a₂ = a₃) (L : Fin m → Finset C) :
    subList (subList L h1) h2 = subList L h3 := by
  funext x; exact congrArg L (Fin.ext (by simp; omega))

/-- Glues `cL` on `H[0..s]` ($s \ge 2$) and `H[s..m - 1]` across `s`, anchoring `s` at `q`. -/
private lemma glue_at_s_anchor_q {m s q : ℕ} (hm : 4 ≤ m) (hs2 : 2 ≤ s) (hsm : s + 2 ≤ m)
    (hqs : q < s) {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hms : MinSepAt hm hsm hqs H)
    {L : Fin m → Finset C} {a γ δ ξ η ηL : C} {cL : Fin (s + 1) → C}
    (hcL : (subGraph H (show 0 + (s + 1) ≤ m by omega)).IsIntervalExtensionColoring
      (subList L (show 0 + (s + 1) ≤ m by omega)) a δ ξ ηL cL)
    (hcLq : cL ⟨q, by omega⟩ = γ)
    (hmid_ne : ∀ x : Fin (s + 1), q < x.val → x.val < s →
      H.Adj ⟨s, by omega⟩ ⟨x.val, by omega⟩ → cL x ≠ γ)
    (hR_ext : s + 2 = m ∨ SubExt H L (show s + (m - s) ≤ m by omega) δ a γ η)
    (hγa : γ ≠ a) (hδL : δ ∈ L ⟨s, by omega⟩)
    (hδa : δ ≠ a) (hδξ : δ ≠ ξ) (hδη : δ ≠ η) :
    H.AdmitsIntervalExtension L a a ξ η := by
  rcases hms with ⟨hadj0, hadjm, hadj_qs, hmin_q, _⟩
  have hsep_s := sep_of_adj_zero_and_last hm (by omega) hsm hH hadj0 hadjm
  obtain ⟨cR, hcR⟩ := build_right_half hsm hR_ext
  have hcL0 : cL ⟨0, by omega⟩ = a :=
    (isIntervalExtensionColoring_iff_existsUnique.mp hcL).2.1 ⟨0, by omega⟩ rfl
  have hcLs : cL ⟨s, by omega⟩ = δ :=
    (isIntervalExtensionColoring_iff_existsUnique.mp hcL).2.2.1 ⟨s, by omega⟩ rfl
  refine ⟨glueFinColoring (by omega) cL cR,
    isIntervalExtensionColoring_glue hm (by omega) hsm hsep_s (Or.inr hcL) hcR
      hδL (fun _ ↦ ⟨hδa, hδξ⟩) (fun _ ↦ ⟨hδa, hδη⟩) ?_⟩
  refine unique_neighbor_at_interior_left hm hs2 hsm hcLs hcR (u₀ := ⟨q, by omega⟩) hqs
    hadj_qs.symm hcLq (fun x hx0 hxs hadj_sx hcx ↦ ?_)
    (fun _ ↦ hcL0.symm ▸ hγa.symm) (fun _ ↦ hγa.symm)
  rcases lt_trichotomy x.val q with hlt | heq | hgt
  · exact False.elim (hmin_q ⟨x.val, by omega⟩ hx0 hlt hadj_sx.symm)
  · exact Fin.ext heq
  · exact False.elim (hmid_ne x hgt hxs hadj_sx hcx)

private lemma build_mid_half_upgraded {m s q : ℕ} (hsm : s + 2 ≤ m) (hqs : q < s)
    {H : SimpleGraph (Fin m)} {L : Fin m → Finset C} {γ δ ξJ : C}
    (hJ_ext : s - q = 1 ∨ SubExt H L (show q + (s + 1 - q) ≤ m by omega) γ δ ξJ γ) :
    ∃ cJ : Fin (s + 1 - q) → C,
      ((q + 2 = s + 1 ∧ cJ ⟨0, by omega⟩ = γ ∧ cJ ⟨1, by omega⟩ = δ) ∨
        (subGraph (subGraph H (show 0 + (s + 1) ≤ m by omega))
          (show q + (s + 1 - q) ≤ s + 1 by omega)).IsIntervalExtensionColoring
          (subList (subList L (show 0 + (s + 1) ≤ m by omega))
            (show q + (s + 1 - q) ≤ s + 1 by omega)) γ δ ξJ δ cJ) ∧
      cJ ⟨0, by omega⟩ = γ ∧
      (∀ x : Fin (s + 1), q < x.val → x.val < s →
        H.Adj ⟨s, by omega⟩ ⟨x.val, by omega⟩ → cJ ⟨x.val - q, by omega⟩ ≠ γ) := by
  rcases hJ_ext with h1 | ⟨cJ, hcJ⟩
  · exact ⟨fun i ↦ if i.val = 0 then γ else δ,
      ⟨Or.inl ⟨by omega, rfl, rfl⟩, rfl, fun x hqx hxs _ _ ↦ by omega⟩⟩
  · have hcJ0 : cJ ⟨0, by omega⟩ = γ :=
      (isIntervalExtensionColoring_iff_existsUnique.mp hcJ).2.1 ⟨0, by omega⟩ rfl
    have hηJ := (isIntervalExtensionColoring_iff_existsUnique.mp hcJ).2.2.2.2.2.2.2
    have hcJ_δ := eta_right_of_isIntervalExtensionColoring hcJ
    rw [← comap_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
        (show q + (s + 1 - q) ≤ s + 1 by omega) (show q + (s + 1 - q) ≤ m by omega)
        (Nat.zero_add q) H,
      ← comp_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
        (show q + (s + 1 - q) ≤ s + 1 by omega) (show q + (s + 1 - q) ≤ m by omega)
        (Nat.zero_add q) L] at hcJ_δ
    refine ⟨cJ, Or.inr hcJ_δ, hcJ0, fun x hqx hxs hadj_sx ↦ ?_⟩
    refine hηJ ⟨s - q, by omega⟩ ⟨x.val - q, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      (by dsimp; omega) ?_
    change H.Adj ⟨q + (s - q), _⟩ ⟨q + (x.val - q), _⟩
    rwa [show (⟨q + (s - q), by omega⟩ : Fin m) = ⟨s, by omega⟩ from Fin.ext (by dsimp; omega),
      show (⟨q + (x.val - q), by omega⟩ : Fin m) = ⟨x.val, by omega⟩ from
        Fin.ext (by dsimp; omega)]

/-- Glues `H[0..q]` and `H[q..s]` across `q` inside `H[0..s]` ($s \ge 3$). -/
private lemma build_I₀_glued {m s q : ℕ} (hs3 : 3 ≤ s) (hsm : s + 2 ≤ m)
    (hq1 : 1 ≤ q) (hqs : q < s) {H : SimpleGraph (Fin m)}
    (hsep_q : SepSub H (show 0 + (s + 1) ≤ m by omega) q)
    {L : Fin m → Finset C} {a γ δ ξ η₀ ξJ : C} {c₀' : Fin (q + 1) → C}
    (hc₀' : (q = 1 ∧ c₀' ⟨0, by omega⟩ = a ∧ c₀' ⟨1, by omega⟩ = γ) ∨
      (subGraph (subGraph H (show 0 + (s + 1) ≤ m by omega))
        (show 0 + (q + 1) ≤ s + 1 by omega)).IsIntervalExtensionColoring
        (subList (subList L (show 0 + (s + 1) ≤ m by omega))
          (show 0 + (q + 1) ≤ s + 1 by omega)) a γ ξ η₀ c₀')
    (hJ_ext : s - q = 1 ∨ SubExt H L (show q + (s + 1 - q) ≤ m by omega) γ δ ξJ γ)
    (hγL : γ ∈ L ⟨q, by omega⟩)
    (hγ0 : (subGraph H (show 0 + (s + 1) ≤ m by omega)).Adj ⟨0, by omega⟩ ⟨q, by omega⟩ →
      γ ≠ a ∧ γ ≠ ξ)
    (hδγ : δ ≠ γ)
    (huniq_q : ∀ (cJ : Fin (s + 1 - q) → C),
      ((q + 2 = s + 1 ∧ cJ ⟨0, by omega⟩ = γ ∧ cJ ⟨1, by omega⟩ = δ) ∨
        (subGraph (subGraph H (show 0 + (s + 1) ≤ m by omega))
          (show q + (s + 1 - q) ≤ s + 1 by omega)).IsIntervalExtensionColoring
          (subList (subList L (show 0 + (s + 1) ≤ m by omega))
            (show q + (s + 1 - q) ≤ s + 1 by omega)) γ δ ξJ δ cJ) →
      ∃ α : C, ∃! u : Fin (s + 1),
        (subGraph H (show 0 + (s + 1) ≤ m by omega)).Adj ⟨q, by omega⟩ u ∧
          glueFinColoring (by omega) c₀' cJ u = α) :
    ∃ cL : Fin (s + 1) → C,
      (subGraph H (show 0 + (s + 1) ≤ m by omega)).IsIntervalExtensionColoring
        (subList L (show 0 + (s + 1) ≤ m by omega)) a δ ξ δ cL ∧
      cL ⟨q, by omega⟩ = γ ∧
      (∀ x : Fin (s + 1), q < x.val → x.val < s →
        H.Adj ⟨s, by omega⟩ ⟨x.val, by omega⟩ → cL x ≠ γ) := by
  obtain ⟨cJ, hcJ, hcJ0, hmid⟩ := build_mid_half_upgraded hsm hqs hJ_ext
  have hc₀'q : c₀' ⟨q, by omega⟩ = γ := by
    rcases hc₀' with ⟨rfl, _, h1⟩ | h'
    · exact h1
    · exact (isIntervalExtensionColoring_iff_existsUnique.mp h').2.2.1 ⟨q, by omega⟩ rfl
  refine ⟨glueFinColoring (by omega) c₀' cJ,
    isIntervalExtensionColoring_glue (m := s + 1) (s := q) (by omega) hq1 (by omega)
      hsep_q hc₀' hcJ (mem_comp_subinterval_zero _ _ L hγL) hγ0
      (fun _ ↦ ⟨hδγ.symm, hδγ.symm⟩) (huniq_q cJ hcJ),
    by rw [glueFinColoring_of_le _ c₀' cJ le_rfl]; exact hc₀'q, fun x hqx hxs hadj_sx ↦ ?_⟩
  rw [glueFinColoring_of_ge _ c₀' cJ (hc₀'q.trans hcJ0.symm) (by omega)]
  exact hmid x hqx hxs hadj_sx

/-- Glues `H[0..q]` and `H[q..s]` inside `H[0..s]` ($0 \not\sim_H q$, $q \ge 2$, $s \ge 3$) by
anchoring `q` at `s` of color `δ`. -/
private lemma build_I₀_anchor_s {m s q : ℕ} (hs3 : 3 ≤ s) (hsm : s + 2 ≤ m)
    (hq2 : 2 ≤ q) (hqs : q < s) {H : SimpleGraph (Fin m)}
    (hnot_0q : ¬ H.Adj ⟨0, by omega⟩ ⟨q, by omega⟩) (hadj_qs : H.Adj ⟨q, by omega⟩ ⟨s, by omega⟩)
    (hsep_q : SepSub H (show 0 + (s + 1) ≤ m by omega) q)
    {L : Fin m → Finset C} {a γ δ ξ : C}
    (h0'_ext : SubExt H L (show 0 + (q + 1) ≤ m by omega) a γ ξ δ)
    (hJ_ext : s - q = 1 ∨ SubExt H L (show q + (s + 1 - q) ≤ m by omega) γ δ δ γ)
    (hγL : γ ∈ L ⟨q, by omega⟩) (hδa : δ ≠ a) (hδγ : δ ≠ γ) :
    ∃ cL : Fin (s + 1) → C,
      (subGraph H (show 0 + (s + 1) ≤ m by omega)).IsIntervalExtensionColoring
        (subList L (show 0 + (s + 1) ≤ m by omega)) a δ ξ δ cL ∧
      cL ⟨q, by omega⟩ = γ ∧
      (∀ x : Fin (s + 1), q < x.val → x.val < s →
        H.Adj ⟨s, by omega⟩ ⟨x.val, by omega⟩ → cL x ≠ γ) := by
  obtain ⟨c₀', hc₀'⟩ := h0'_ext
  rw [← comap_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
      (show 0 + (q + 1) ≤ s + 1 by omega) (show 0 + (q + 1) ≤ m by omega) rfl H,
    ← comp_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
      (show 0 + (q + 1) ≤ s + 1 by omega) (show 0 + (q + 1) ≤ m by omega) rfl L] at hc₀'
  have hadj_qs_I₀ : (subGraph H (show 0 + (s + 1) ≤ m by omega)).Adj
      ⟨q, by omega⟩ ⟨s, by omega⟩ := by change H.Adj ⟨0 + q, _⟩ ⟨0 + s, _⟩; simpa using hadj_qs
  have hnot_0q_I₀ : ¬ (subGraph H (show 0 + (s + 1) ≤ m by omega)).Adj
      ⟨0, by omega⟩ ⟨q, by omega⟩ := by change ¬ H.Adj ⟨0 + 0, _⟩ ⟨0 + q, _⟩; simpa using hnot_0q
  exact build_I₀_glued hs3 hsm (by omega) hqs hsep_q (Or.inr hc₀') hJ_ext hγL
    (fun h0q ↦ absurd h0q hnot_0q_I₀) hδγ fun cJ hcJ ↦
      unique_neighbor_at_last (by omega) (by omega) (by omega) (Or.inr hc₀') hcJ
        hadj_qs_I₀ (fun _ ↦ hδa.symm)

end ThreePieceGluing

/-! ### 2. Sharp General-Extractor, Mid-Interval Dichotomy, and Mutual-Anchoring Pair Count -/

section MutualAnchoringHelpers

variable {C : Type*}

private lemma general_avoid_one {k : ℕ} (ih : IntervalIHAt C k) (hk : 3 ≤ k)
    {G : SimpleGraph (Fin k)} (hG : G.IsNoncrossingInterval)
    {L : Fin k → Finset C} (hL : IntListCond G L) (a₀ ξ₀ : C) :
    ∃ E_ex : Finset C, E_ex.card ≤ 1 ∧
      ∀ η₀ : C, η₀ ∉ E_ex → ∃ F : Finset C, F.card ≤ 1 ∧
        ∀ b : C, b ≠ a₀ → b ∉ F → G.AdmitsIntervalExtension L a₀ b ξ₀ η₀ := by
  classical
  rcases ih.general_sharp hk hG hL a₀ ξ₀ with
      ⟨η_star, _, _, _, hother⟩ | ⟨_, _, _, h3⟩ | ⟨_, hgt⟩
  · exact ⟨{η_star}, (Finset.card_singleton η_star).le, fun η₀ hη₀ ↦
      ⟨∅, by simp, fun b hba _ ↦ hother η₀ (Finset.notMem_singleton.mp hη₀) b hba⟩⟩
  · exact ⟨∅, by simp, fun η₀ _ ↦ let ⟨F, hF1, _, hFb⟩ := h3 η₀; ⟨F, hF1, hFb⟩⟩
  · exact ⟨∅, by simp, fun η₀ _ ↦ hgt η₀⟩

private lemma right_half_avoid_one {m s : ℕ} (hs2 : 2 ≤ s) (hsm : s + 2 ≤ m)
    (ih_int : ∀ k < m, IntervalIHAt C k)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    {L : Fin m → Finset C} (hL : IntListCond H L) (a η : C) :
    ∃ E_ex : Finset C, E_ex.card ≤ 1 ∧
      ∀ γ : C, γ ∉ E_ex → ∃ FR : Finset C, FR.card ≤ (if s + 3 ≤ m then 1 else 0) ∧
        ∀ δ : C, δ ≠ a → δ ∉ FR →
          s + 2 = m ∨ SubExt H L (show s + (m - s) ≤ m by omega) δ a γ η := by
  classical
  by_cases hsm3 : s + 3 ≤ m
  · obtain ⟨E_ex, hE1, hE⟩ := general_avoid_one (ih_int (m - s) (by omega)) (by omega)
      (hH.comap_finSubinterval (by omega) (show s + (m - s) ≤ m by omega)).comap_revPerm
      (list_cond_comap_revPerm
        (list_cond_comap_finSubinterval (show s + (m - s) ≤ m by omega) hL)) a η
    refine ⟨E_ex, hE1, fun γ hγE ↦ ?_⟩
    obtain ⟨FR, hFR1, hFR⟩ := hE γ hγE
    exact ⟨FR, by simp [hsm3, hFR1], fun δ hδa hδFR ↦
      Or.inr ((admitsIntervalExtension_comap_revPerm_iff _ _ δ a γ η).mp (hFR δ hδa hδFR))⟩
  · exact ⟨∅, by simp, fun _ _ ↦ ⟨∅, by simp [hsm3], fun _ _ _ ↦ Or.inl (by omega)⟩⟩

private lemma mid_interval_dichotomy {m q k : ℕ} (hk3 : 3 ≤ k) (hkm : k < m) (hqk : q + k ≤ m)
    (ih_int : ∀ r < m, IntervalIHAt C r)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    {L : Fin m → Finset C} (hL : IntListCond H L) :
    (∀ γ δ : C, γ ≠ δ → SubExt H L hqk γ δ δ γ) ∨
    (∀ γ δ β : C, δ ≠ γ → δ ≠ β → SubExt H L hqk γ δ β γ) := by
  classical
  have hJ_nc := hH.comap_finSubinterval (by omega) hqk
  have hJL := list_cond_comap_finSubinterval hqk hL
  by_cases hJ5 : k = 5 ∧ (subGraph H hqk).IsChordlessInterval
  · rcases hJ5 with ⟨rfl, hch⟩
    have hcard4 : ∀ i : Fin 5, 0 < i.val → i.val + 1 < 5 → 4 ≤ (subList L hqk i).card :=
        fun i hi0 hi5 ↦ by
      have := hJ_nc.ncard_neighborSet_interior_of_isChordlessInterval hch hi0 hi5
      have := hJL i hi0 hi5; dsimp only [subList] at *; omega
    by_cases hconst : subList L hqk 1 = subList L hqk 2 ∧
        subList L hqk 3 = subList L hqk 2 ∧ (subList L hqk 2).card = 4
    · exact Or.inr fun γ δ β hδγ hδβ ↦
        hJ_nc.admitsIntervalExtension_five_chordless_of_const_four hch hconst.2.2
          hconst.1 rfl hconst.2.1 hδγ hδβ
    · refine Or.inl fun γ δ hne ↦ ?_
      rcases hJ_nc.admitsIntervalExtension_five_chordless_coupled_or_const hch
          (hcard4 1 (by decide) (by decide)) (hcard4 2 (by decide) (by decide))
          (hcard4 3 (by decide) (by decide)) hne with hadm | ⟨h12, h32, hc2, _, _⟩
      · exact hadm
      · exact absurd ⟨h12, h32, hc2⟩ hconst
  · refine Or.inl fun γ δ hne ↦ ?_
    obtain ⟨FJ, _, hFJ_emp, hFJ⟩ := (ih_int k hkm).right_anchor_uniform hk3 hJ_nc hJL γ δ
    rw [hFJ_emp hJ5] at hFJ
    exact hFJ δ hne.symm (Finset.notMem_empty δ)

private lemma mutual_pair_bound {v u s₀ s₁ : ℕ}
    (h : (2 ≤ v ∧ 2 ≤ u ∧ s₀ = 0 ∧ s₁ = 0) ∨ (3 ≤ v ∧ 2 ≤ u ∧ s₀ = 0 ∧ s₁ ≤ v) ∨
         (2 ≤ v ∧ 3 ≤ u ∧ s₀ ≤ u ∧ s₁ = 0) ∨ (3 ≤ v ∧ 3 ≤ u ∧ s₀ ≤ 2 ∧ s₁ ≤ v) ∨
         (4 ≤ v ∧ 3 ≤ u ∧ s₀ ≤ u ∧ s₁ ≤ v)) : min v u + s₀ + s₁ < v * u := by
  have hmL := min_le_left v u; have hmR := min_le_right v u
  rcases h with ⟨hv, hu, rfl, rfl⟩ | ⟨hv, hu, rfl, _⟩ | ⟨hv, hu, _, rfl⟩ |
      ⟨hv, hu, _, _⟩ | ⟨hv, hu, _, _⟩
  · rcases le_total v u with _ | _ <;>
      [have := Nat.mul_le_mul_right u hv; have := Nat.mul_le_mul_left v hu] <;> omega
  · rcases eq_or_lt_of_le hu with rfl | h' <;> [omega; (have := Nat.mul_le_mul_left v h'; omega)]
  · rcases eq_or_lt_of_le hv with rfl | h' <;> [omega; (have := Nat.mul_le_mul_right u h'; omega)]
  · rcases eq_or_lt_of_le hu with rfl | h' <;> [omega; (have := Nat.mul_le_mul_left v h'; omega)]
  · rcases eq_or_lt_of_le hu with rfl | h'
    · omega
    · rcases le_total v u with _ | _ <;>
        [have := Nat.mul_le_mul_right u hv; have := Nat.mul_le_mul_left v h'] <;> omega

private lemma exists_mutual_anchor_pair {m s q : ℕ} (hq2 : 2 ≤ q) (hq_lt : q + 1 < m)
    (hs_ge : 3 ≤ m - s) (hs_lt : m - s < m) (ih_int : ∀ r < m, IntervalIHAt C r)
    {I₀' : SimpleGraph (Fin (q + 1))} (hI₀' : I₀'.IsNoncrossingInterval)
    {L₀' : Fin (q + 1) → Finset C} (hL₀' : IntListCond I₀' L₀')
    {I₁_rev : SimpleGraph (Fin (m - s))} (hI₁ : I₁_rev.IsNoncrossingInterval)
    {L₁ : Fin (m - s) → Finset C} (hL₁ : IntListCond I₁_rev L₁)
    {a ξ η : C} {Aq Us : Finset C} (ha_Aq : a ∉ Aq) (ha_Us : a ∉ Us)
    (hAq3 : 3 ≤ Aq.card) (hUs3 : 3 ≤ Us.card) (hq_or : q = 2 ∨ 4 ≤ Aq.card) :
    ∃ γ ∈ Aq, ∃ δ ∈ Us, γ ≠ δ ∧
      I₀'.AdmitsIntervalExtension L₀' a γ ξ δ ∧
      I₁_rev.AdmitsIntervalExtension L₁ a δ η γ := by
  classical
  have hL_pack : ∃ U₀ ⊆ Us, ∃ F₀ : C → Finset C,
      ((2 ≤ U₀.card ∧ (∑ δ ∈ U₀, (F₀ δ).card) = 0) ∨
       (3 ≤ U₀.card ∧ (∑ δ ∈ U₀, (F₀ δ).card) ≤ 2 ∧ (∑ δ ∈ U₀, (F₀ δ).card) ≤ U₀.card) ∨
       (4 ≤ Aq.card ∧ 3 ≤ U₀.card ∧ (∑ δ ∈ U₀, (F₀ δ).card) ≤ U₀.card)) ∧
      ∀ δ ∈ U₀, ∀ γ ∈ Aq, γ ∉ F₀ δ → I₀'.AdmitsIntervalExtension L₀' a γ ξ δ := by
    rcases (ih_int (q + 1) hq_lt).general_sharp (by omega) hI₀' hL₀' a ξ with
        ⟨δ_star, _, _, _, hL_ex⟩ | ⟨_, E, hE2, hL_3⟩ | ⟨hq_ne3, hL_gt⟩
    · refine ⟨Us \ {δ_star}, Finset.sdiff_subset, fun _ ↦ ∅,
        Or.inl ⟨card_sdiff_ge_of_le hUs3 (Finset.card_singleton δ_star).le, by simp⟩,
        fun δ hδ γ hγ _ ↦ hL_ex δ (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hδ).2) γ
          (fun h ↦ ha_Aq (h ▸ hγ))⟩
    · refine ⟨Us, Finset.Subset.rfl, fun δ ↦ (hL_3 δ).choose,
        Or.inr (Or.inl ⟨hUs3, le_trans (sum_card_le_of_eq_empty_outside
          (fun δ _ ↦ (hL_3 δ).choose_spec.1) (fun δ _ ↦ (hL_3 δ).choose_spec.2.1)) hE2,
          sum_card_le_card_of_le_one (fun δ _ ↦ (hL_3 δ).choose_spec.1)⟩),
        fun δ _ γ hγ hγF ↦ (hL_3 δ).choose_spec.2.2 γ (fun h ↦ ha_Aq (h ▸ hγ)) hγF⟩
    · refine ⟨Us, Finset.Subset.rfl, fun δ ↦ (hL_gt δ).choose,
        Or.inr (Or.inr ⟨hq_or.resolve_left (by omega), hUs3,
          sum_card_le_card_of_le_one (fun δ _ ↦ (hL_gt δ).choose_spec.1)⟩),
        fun δ _ γ hγ hγF ↦ (hL_gt δ).choose_spec.2 γ (fun h ↦ ha_Aq (h ▸ hγ)) hγF⟩
  have hR_pack : ∃ V₀ ⊆ Aq, ∃ F₁ : C → Finset C,
      ((Aq.card - 1 ≤ V₀.card ∧ 2 ≤ V₀.card ∧ (∑ γ ∈ V₀, (F₁ γ).card) = 0) ∨
       (V₀ = Aq ∧ (∑ γ ∈ V₀, (F₁ γ).card) ≤ V₀.card)) ∧
      ∀ γ ∈ V₀, ∀ δ ∈ Us, δ ∉ F₁ γ → I₁_rev.AdmitsIntervalExtension L₁ a δ η γ := by
    rcases (ih_int (m - s) hs_lt).general_sharp hs_ge hI₁ hL₁ a η with
        ⟨γ_star, _, _, _, hother⟩ | ⟨_, _, _, h3⟩ | ⟨_, hgt⟩
    · have hge := card_sdiff_ge_of_le (le_refl Aq.card) (Finset.card_singleton γ_star).le
      refine ⟨Aq \ {γ_star}, Finset.sdiff_subset, fun _ ↦ ∅, Or.inl ⟨hge, by omega, by simp⟩,
        fun γ hγ δ hδ _ ↦ hother γ (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hγ).2) δ
          (fun h ↦ ha_Us (h ▸ hδ))⟩
    · refine ⟨Aq, Finset.Subset.rfl, fun γ ↦ (h3 γ).choose,
        Or.inr ⟨rfl, sum_card_le_card_of_le_one (fun γ _ ↦ (h3 γ).choose_spec.1)⟩,
        fun γ _ δ hδ hδF ↦ (h3 γ).choose_spec.2.2 δ (fun h ↦ ha_Us (h ▸ hδ)) hδF⟩
    · refine ⟨Aq, Finset.Subset.rfl, fun γ ↦ (hgt γ).choose,
        Or.inr ⟨rfl, sum_card_le_card_of_le_one (fun γ _ ↦ (hgt γ).choose_spec.1)⟩,
        fun γ _ δ hδ hδF ↦ (hgt γ).choose_spec.2 δ (fun h ↦ ha_Us (h ▸ hδ)) hδF⟩
  obtain ⟨U₀, hU₀_sub, F₀, hL_bd, hL_ok⟩ := hL_pack
  obtain ⟨V₀, hV₀_sub, F₁, hR_bd, hR_ok⟩ := hR_pack
  have hineq : min V₀.card U₀.card + (∑ δ ∈ U₀, (F₀ δ).card) +
      (∑ γ ∈ V₀, (F₁ γ).card) < V₀.card * U₀.card := by
    refine mutual_pair_bound ?_
    rcases hL_bd with ⟨hu2, hs₀0⟩ | ⟨hu3, hs₀2, hs₀u⟩ | ⟨hAq4, hu3, hs₀u⟩ <;>
      rcases hR_bd with ⟨_, hv2, hs₁0⟩ | ⟨rfl, hs₁v⟩
    · exact Or.inl ⟨hv2, hu2, hs₀0, hs₁0⟩
    · exact Or.inr (Or.inl ⟨hAq3, hu2, hs₀0, hs₁v⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hv2, hu3, hs₀u, hs₁0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hAq3, hu3, hs₀2, hs₁v⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨hv2, hu3, hs₀u, hs₁0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hAq4, hu3, hs₀u, hs₁v⟩)))
  obtain ⟨γ, hγV, δ, hδU, hne, hγF₀, hδF₁⟩ := exists_pair_not_mem_bad V₀ U₀ F₀ F₁ hineq
  exact ⟨γ, hV₀_sub hγV, δ, hU₀_sub hδU, hne,
    hL_ok δ hδU γ (hV₀_sub hγV) hγF₀, hR_ok γ hγV δ (hU₀_sub hδU) hδF₁⟩

private lemma mutual_anchor_step {m s q : ℕ} (hm : 4 ≤ m) (hs3 : 3 ≤ s) (hsm3 : s + 3 ≤ m)
    (hq2 : 2 ≤ q) (hqs : q < s) (ih_int : ∀ k < m, IntervalIHAt C k)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hms : MinSepAt hm (show s + 2 ≤ m by omega) hqs H)
    (hnot_0q : ¬ H.Adj ⟨0, by omega⟩ ⟨q, by omega⟩)
    {L : Fin m → Finset C} (hL : IntListCond H L) {a ξ η : C}
    (hJ_coupled : ∀ γ δ : C, γ ≠ δ →
      s - q = 1 ∨ SubExt H L (show q + (s + 1 - q) ≤ m by omega) γ δ δ γ)
    (hLq4 : 4 ≤ (L ⟨q, by omega⟩).card)
    (hq_or_L : q = 2 ∨ 5 ≤ (L ⟨q, by omega⟩).card ∨ a ∉ L ⟨q, by omega⟩) :
    H.AdmitsIntervalExtension L a a ξ η := by
  classical
  have hLs6 : 6 ≤ (L ⟨s, by omega⟩).card := by
    have := card_list_at_s_ge (by omega) hqs (by omega) hH hms.1 hms.2.2.1 hms.2.1 hL
    simp only [hsm3, ↓reduceIte] at this; omega
  have hAq3 : 3 ≤ (L ⟨q, by omega⟩ \ {a}).card :=
    card_sdiff_ge_of_le hLq4 (Finset.card_singleton a).le
  have hUs3 : 3 ≤ (L ⟨s, by omega⟩ \ {a, ξ, η}).card :=
    card_sdiff_ge_of_le hLs6 Finset.card_le_three
  have hq_or : q = 2 ∨ 4 ≤ (L ⟨q, by omega⟩ \ {a}).card := by
    rcases hq_or_L with rfl | h5 | ha_not
    · exact Or.inl rfl
    · exact Or.inr (card_sdiff_ge_of_le h5 (Finset.card_singleton a).le)
    · rw [Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr ha_not)]
      exact Or.inr hLq4
  obtain ⟨γ, hγA, δ, hδU, hne, h0'_ext, h1_rev⟩ :=
    exists_mutual_anchor_pair hq2 (by omega) (by omega) (by omega) ih_int
      (hH.comap_finSubinterval (by omega) (show 0 + (q + 1) ≤ m by omega))
      (list_cond_comap_finSubinterval (show 0 + (q + 1) ≤ m by omega) hL)
      (hH.comap_finSubinterval (by omega) (show s + (m - s) ≤ m by omega)).comap_revPerm
      (list_cond_comap_revPerm
        (list_cond_comap_finSubinterval (show s + (m - s) ≤ m by omega) hL))
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self a))
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self a {ξ, η}))
      hAq3 hUs3 hq_or
  obtain ⟨hγL, hγa⟩ := Finset.mem_sdiff.mp hγA
  obtain ⟨hδL, hδnot⟩ := Finset.mem_sdiff.mp hδU
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγa hδnot
  obtain ⟨cL, hcL, hcLq, hmid⟩ := build_I₀_anchor_s hs3 (by omega) hq2 hqs hnot_0q hms.2.2.1
    hms.2.2.2.2 h0'_ext (hJ_coupled γ δ hne) hγL hδnot.1 hne.symm
  exact glue_at_s_anchor_q hm (by omega) (by omega) hqs hH hms hcL hcLq hmid
    (Or.inr ((admitsIntervalExtension_comap_revPerm_iff _ _ δ a γ η).mp h1_rev))
    hγa hδL hδnot.1 hδnot.2.1 hδnot.2.2

end MutualAnchoringHelpers

/-! ### 3. Subcases B0a, B0c, and B0b, and Case B Equal-Endpoint Theorem -/

section CaseBEqual

variable {C : Type*}

private lemma subcase_B0a {m s q : ℕ} (hm : 4 ≤ m) (hs2 : 2 ≤ s) (hsm : s + 2 ≤ m)
    (hq1 : 1 ≤ q) (hqs : q < s) (ih_int : ∀ k < m, IntervalIHAt C k)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hms : MinSepAt hm hsm hqs H) (hadj_0q : H.Adj ⟨0, by omega⟩ ⟨q, by omega⟩)
    {L : Fin m → Finset C} (hL : IntListCond H L) (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η := by
  classical
  have exists_Sq : ∃ Sq : Finset C, 2 ≤ Sq.card ∧
      ∀ γ ∈ Sq, γ ∈ L ⟨q, by omega⟩ ∧ γ ≠ a ∧ γ ≠ ξ ∧
        (q = 1 ∨ SubExt H L (show 0 + (q + 1) ≤ m by omega) a γ ξ a) := by
    by_cases hq_eq1 : q = 1
    · have hLq4 := four_le_card_of_adj₂ hL (by omega) (by omega) (by omega) (show 0 < s by omega)
        hadj_0q.symm hms.2.2.1
      refine ⟨L ⟨q, by omega⟩ \ {a, ξ}, card_sdiff_ge_of_le hLq4 Finset.card_le_two, fun γ hγ ↦ ?_⟩
      obtain ⟨hγL, hγ_not⟩ := Finset.mem_sdiff.mp hγ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hγ_not
      exact ⟨hγL, hγ_not.1, hγ_not.2, Or.inl hq_eq1⟩
    · have hLq5 := five_le_card_of_adj₃ hL (by omega) (by omega) (by omega)
        (show 0 < q - 1 by omega) (show q - 1 < s by omega)
        hadj_0q.symm (adj_pred_of_pos hH hq1 (by omega)) hms.2.2.1
      obtain ⟨FQ, hFQ1, _, hFQ⟩ := (ih_int (q + 1) (by omega)).right_anchor_uniform (by omega)
        (hH.comap_finSubinterval (by omega) (show 0 + (q + 1) ≤ m by omega))
        (list_cond_comap_finSubinterval (show 0 + (q + 1) ≤ m by omega) hL) a ξ
      refine ⟨L ⟨q, by omega⟩ \ ({a, ξ} ∪ FQ),
        card_sdiff_ge_of_le hLq5 (card_pair_union_le a ξ hFQ1), fun γ hγ ↦ ?_⟩
      obtain ⟨hγL, hγ_not⟩ := Finset.mem_sdiff.mp hγ
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγ_not
      exact ⟨hγL, hγ_not.1.1, hγ_not.1.2, Or.inr (hFQ γ hγ_not.1.1 hγ_not.2)⟩
  obtain ⟨Sq, hSq2, hSq_spec⟩ := exists_Sq
  obtain ⟨E_ex, hE1, hE_spec⟩ := right_half_avoid_one hs2 hsm ih_int hH hL a η
  obtain ⟨γ, hγSq, hγE⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := E_ex) (t := Sq) (by omega)
  obtain ⟨hγL, hγa, hγξ, h0'_ext⟩ := hSq_spec γ hγSq
  obtain ⟨FR, hFR_card, hFR_ext⟩ := hE_spec γ hγE
  have exists_FJ : ∃ FJ : Finset C, FJ.card ≤ (if 2 ≤ s - q then 1 else 0) ∧
      ∀ δ : C, δ ≠ γ → δ ∉ FJ →
        s - q = 1 ∨ SubExt H L (show q + (s + 1 - q) ≤ m by omega) γ δ a γ := by
    by_cases hsq2 : 2 ≤ s - q
    · obtain ⟨FJ, hFJ1, _, hFJ⟩ := (ih_int (s + 1 - q) (by omega)).right_anchor_uniform (by omega)
        (hH.comap_finSubinterval (by omega) (show q + (s + 1 - q) ≤ m by omega))
        (list_cond_comap_finSubinterval (show q + (s + 1 - q) ≤ m by omega) hL) γ a
      exact ⟨FJ, by simp [hsq2, hFJ1], fun δ hδγ hδFJ ↦ Or.inr (hFJ δ hδγ hδFJ)⟩
    · exact ⟨∅, by simp [hsq2], fun _ _ _ ↦ Or.inl (by omega)⟩
  obtain ⟨FJ, hFJ_card, hFJ_ext⟩ := exists_FJ
  have hLs_gt : ({a, ξ, η, γ} ∪ FJ ∪ FR).card < (L ⟨s, by omega⟩).card := by
    have := Finset.card_insert_le a ({ξ, η, γ} : Finset C)
    have := Finset.card_le_three (a := ξ) (b := η) (c := γ)
    have := Finset.card_union_le ({a, ξ, η, γ} ∪ FJ) FR
    have := Finset.card_union_le ({a, ξ, η, γ} : Finset C) FJ
    have := card_list_at_s_ge hq1 hqs hsm hH hms.1 hms.2.2.1 hms.2.1 hL; omega
  obtain ⟨δ, hδL, hδnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hLs_gt
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hδnot
  rcases hδnot with ⟨⟨⟨hδa, hδξ, hδη, hδγ⟩, hδFJ⟩, hδFR⟩
  by_cases hs_eq2 : s = 2
  · subst hs_eq2; obtain rfl : q = 1 := by omega
    have hI₀_nc := hH.comap_finSubinterval (by decide) (show 0 + 3 ≤ m by omega)
    have hstep_ne : ∀ u v : Fin 3, u.val + 1 = v.val → (![a, γ, δ] : Fin 3 → C) u ≠ ![a, γ, δ] v :=
      fun u v huv ↦ by
        rcases (by have := v.isLt; omega : u.val = 0 ∨ u.val = 1) with hu | hu
        · rw [show u = 0 from Fin.ext hu, show v = 1 from Fin.ext (by omega)]; exact hγa.symm
        · rw [show u = 1 from Fin.ext hu, show v = 2 from Fin.ext (by omega)]; exact Ne.symm hδγ
    have hcL_col : (subGraph H (show 0 + 3 ≤ m by omega)).IsIntervalExtensionColoring
        (subList L (show 0 + 3 ≤ m by omega)) a δ ξ a ![a, γ, δ] := by
      refine isIntervalExtensionColoring_iff_existsUnique.mpr
        ⟨by decide, fun p hp0 ↦ by rw [show p = 0 from Fin.ext hp0]; rfl,
         fun p hp3 ↦ by rw [show p = 2 from Fin.ext (by omega)]; rfl,
         fun p hp0 hp3 ↦ by rw [show p = 1 from Fin.ext (by omega)]; exact
           mem_comp_subinterval_zero (show 0 + 3 ≤ m by omega) (by decide) L hγL, ?_, ?_,
         fun _ p _ hp0 hp3 _ ↦ by rw [show p = 1 from Fin.ext (by omega)]; exact hγξ,
         fun _ p _ hp0 hp3 _ ↦ by rw [show p = 1 from Fin.ext (by omega)]; exact hγa⟩
      · intro x y hxy hn1 hn2
        rcases (hI₀_nc.adj_iff_of_isChordlessInterval (isChordlessInterval_three _)
            hn1 hn2).mp hxy with h1 | h1
        · exact hstep_ne x y h1
        · exact (hstep_ne y x h1).symm
      · intro p hp0 hp3 _; rw [show p = 1 from Fin.ext (by omega)]
        refine ⟨a, 0, ⟨(hI₀_nc.adj_succ 0 (by decide)).symm, rfl⟩, fun w ⟨h1w, hcw⟩ ↦ ?_⟩
        rcases (by have := w.isLt; omega : w.val = 0 ∨ w.val = 1 ∨ w.val = 2) with hw | hw | hw
        · exact Fin.ext hw
        · exact False.elim (h1w.ne (Fin.ext hw).symm)
        · rw [show w = 2 from Fin.ext hw] at hcw; exact False.elim (hδa hcw)
    exact glue_at_s_anchor_q (γ := γ) hm le_rfl hsm (by omega) hH hms hcL_col rfl
      (fun x hqx hxs _ _ ↦ by omega) (hFR_ext δ hδa hδFR) hγa hδL hδa hδξ hδη
  · dsimp only [SubExt] at h0'_ext
    rw [← comap_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
        (show 0 + (q + 1) ≤ s + 1 by omega) (show 0 + (q + 1) ≤ m by omega) rfl H,
      ← comp_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
        (show 0 + (q + 1) ≤ s + 1 by omega) (show 0 + (q + 1) ≤ m by omega) rfl L] at h0'_ext
    obtain ⟨c₀', hc₀'⟩ := build_left_half hq1 (by omega) h0'_ext
    have hadj_0q' : (subGraph H (show 0 + (s + 1) ≤ m by omega)).Adj
        ⟨0, by omega⟩ ⟨q, by omega⟩ := by change H.Adj ⟨0 + 0, _⟩ ⟨0 + q, _⟩; simpa using hadj_0q
    obtain ⟨cL, hcL, hcLq, hmid⟩ := build_I₀_glued (by omega) hsm hq1 hqs hms.2.2.2.2 hc₀'
      (hFJ_ext δ hδγ hδFJ) hγL (fun _ ↦ ⟨hγa, hγξ⟩) hδγ fun cJ hcJ ↦
        unique_neighbor_at_zero (by omega) hq1 (by omega) hc₀' hcJ hadj_0q' (fun _ ↦ hδa)
    exact glue_at_s_anchor_q hm hs2 hsm hqs hH hms hcL hcLq hmid (hFR_ext δ hδa hδFR)
      hγa hδL hδa hδξ hδη

private lemma subcase_B0c {m s q : ℕ} (hm : 4 ≤ m) (hsm : s + 2 ≤ m)
    (hq1 : 1 ≤ q) (hsq2 : 2 ≤ s - q) (hqs : q < s)
    (ih_int : ∀ k < m, IntervalIHAt C k) (ih_pre : ∀ k < m, PrecoloredIHAt C k)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hms : MinSepAt hm hsm hqs H) (hnot_0q : ¬ H.Adj ⟨0, by omega⟩ ⟨q, by omega⟩)
    {L : Fin m → Finset C} (hL : IntListCond H L) (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η := by
  classical
  have hq2 := two_le_of_not_adj_zero hq1 (by omega) hH hnot_0q
  have hqm : 0 + (q + 1) ≤ m := by omega
  have hI₀'_nc := hH.comap_finSubinterval (by omega) hqm
  have hI₀'_L := list_cond_comap_finSubinterval hqm hL
  have hLs_b := card_list_at_s_ge hq1 hqs hsm hH hms.1 hms.2.2.1 hms.2.1 hL
  simp only [hsq2, ↓reduceIte] at hLs_b
  rcases mid_interval_dichotomy (k := s + 1 - q) (by omega) (by omega)
      (show q + (s + 1 - q) ≤ m by omega) ih_int hH hL with hJ_coupled | hJ_const
  · have hLq5 := five_le_card_of_adj₃ hL (by omega) (by omega) (by omega)
      (show q - 1 < q + 1 by omega) (show q + 1 < s by omega)
      (adj_pred_of_pos hH hq1 (by omega)) (hH.adj_succ ⟨q, by omega⟩ (by dsimp; omega)) hms.2.2.1
    by_cases hsm3 : s + 3 ≤ m
    · exact mutual_anchor_step hm (by omega) hsm3 hq2 hqs ih_int hH hms hnot_0q hL
        (fun γ δ hne ↦ Or.inr (hJ_coupled γ δ hne)) (by omega) (Or.inr (Or.inl hLq5))
    · obtain ⟨E_ex, hE1, hE⟩ := general_avoid_one (ih_int (q + 1) (by omega)) (by omega)
        hI₀'_nc hI₀'_L a ξ
      obtain ⟨δ, hδL, hδa, hδξ, hδη, hδE⟩ :=
        pick_avoiding_triple a ξ η (L ⟨s, by omega⟩) hE1 (by omega)
      obtain ⟨F₀, hF₀1, hF₀⟩ := hE δ hδE
      have hbad3 := card_pair_union_le a δ hF₀1
      obtain ⟨γ, hγL, hγnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {a, δ} ∪ F₀) (t := L ⟨q, by omega⟩) (by omega)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hγnot
      rcases hγnot with ⟨⟨hγa, hγδ⟩, hγF₀⟩
      obtain ⟨cL, hcL, hcLq, hmid⟩ := build_I₀_anchor_s (by omega) hsm hq2 hqs hnot_0q hms.2.2.1
        hms.2.2.2.2 (hF₀ γ hγa hγF₀) (Or.inr (hJ_coupled γ δ hγδ)) hγL hδa (Ne.symm hγδ)
      exact glue_at_s_anchor_q hm (by omega) hsm hqs hH hms hcL hcLq hmid (Or.inl (by omega))
        hγa hδL hδa hδξ hδη
  · obtain ⟨E_ex, hE1, hE_spec⟩ := right_half_avoid_one (by omega) hsm ih_int hH hL a η
    let L' : Fin (q + 1) → Finset C := fun x ↦
      if x.val = q then L ⟨q, by omega⟩ \ ({a} ∪ E_ex) else subList L hqm x
    have hL'_cond : ∀ v : Fin (q + 1), v ≠ ⟨0, by omega⟩ →
        ((subGraph H hqm).neighborSet v).ncard + 2 ≤ (L' v).card := by
      intro v hv0
      have hv_pos : 0 < v.val := by have : v.val ≠ 0 := fun h ↦ hv0 (Fin.ext h); omega
      by_cases hvq : v.val = q
      · have hq_emb : finSubintervalOrderEmb hqm ⟨q, by omega⟩ = ⟨q, by omega⟩ :=
          Fin.ext (by simp)
        have hdeg_le := ncard_neighborSet_comap_finSubinterval_add_le_of_strictMono H hqm
          ⟨q, by omega⟩ ![⟨q + 1, by omega⟩, ⟨s, by omega⟩]
          (Fin.strictMono_iff_lt_succ.mpr fun
            | ⟨0, _⟩ => fin_mk_lt _ _ (show q + 1 < s by omega))
          (fun
            | ⟨0, _⟩ => Or.inr (show 0 + (q + 1) ≤ q + 1 by omega)
            | ⟨1, _⟩ => Or.inr (show 0 + (q + 1) ≤ s by omega))
          (fun
            | ⟨0, _⟩ => by rw [hq_emb]; exact hH.adj_succ ⟨q, by omega⟩ (by dsimp; omega)
            | ⟨1, _⟩ => by rw [hq_emb]; exact hms.2.2.1)
        rw [hq_emb] at hdeg_le
        have hLq_b := hL ⟨q, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hbad2 : ({a} ∪ E_ex).card ≤ 2 := by
          have := Finset.card_union_le ({a} : Finset C) E_ex
          have := Finset.card_singleton a; omega
        have hsdiff := card_sdiff_ge_of_le
          (show ((subGraph H hqm).neighborSet ⟨q, by omega⟩).ncard + 4 ≤
            (L ⟨q, by omega⟩).card by dsimp only [subGraph] at *; omega) hbad2
        rw [show v = ⟨q, by omega⟩ from Fin.ext hvq]
        dsimp only [L']; simp only [↓reduceIte]; omega
      · dsimp only [L']; simp only [hvq, ↓reduceIte]
        exact hI₀'_L v hv_pos (by have := v.isLt; omega)
    obtain ⟨c₀, hc₀⟩ := ih_pre (q + 1) (by omega) (subGraph H hqm)
      hI₀'_nc.hasNoncrossingEdges.isOuterplanar (connected_of_isNoncrossingInterval hI₀'_nc)
      ⟨0, by omega⟩ a ξ L' hL'_cond
    let γ := c₀ ⟨q, by omega⟩
    have hγ_mem : γ ∈ L' ⟨q, by omega⟩ :=
      hc₀.2.1 ⟨q, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    dsimp only [L'] at hγ_mem; simp only [↓reduceIte] at hγ_mem
    obtain ⟨hγL, hγ_not⟩ := Finset.mem_sdiff.mp hγ_mem
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hγ_not
    obtain ⟨hγa, hγE⟩ := hγ_not
    have hc₀_ext_L' := hc₀.isIntervalExtensionColoring (by omega)
    have hc₀_ext : (subGraph H hqm).IsIntervalExtensionColoring (subList L hqm) a γ ξ γ c₀ := by
      rw [isIntervalExtensionColoring_iff_existsUnique] at hc₀_ext_L' ⊢
      rcases hc₀_ext_L' with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine ⟨h1, h2, h3, fun p hp0 hpq ↦ ?_, h5, h6, h7, h8⟩
      have hmem := h4 p hp0 hpq
      have hp_ne : p.val ≠ q := by omega
      dsimp only [L'] at hmem; simpa only [hp_ne, ↓reduceIte] using hmem
    obtain ⟨β_q, w₀, ⟨hadj_qw₀, hcw₀⟩, hw₀_uniq⟩ := hc₀.2.2.2.1 ⟨q, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      ⟨⟨q - 1, by omega⟩, adj_pred_of_pos hI₀'_nc hq1 (by omega)⟩
    have hw₀_lt : w₀.val < q := by
      have hne : w₀.val ≠ q := fun h ↦ hadj_qw₀.ne (Fin.ext h).symm
      have := w₀.isLt; omega
    obtain ⟨FR, hFR_card, hFR_ext⟩ := hE_spec γ hγE
    have hLs_gt : ({a, ξ, η, γ, β_q} ∪ FR).card < (L ⟨s, by omega⟩).card := by
      have := Finset.card_insert_le a ({ξ, η, γ, β_q} : Finset C)
      have := Finset.card_insert_le ξ ({η, γ, β_q} : Finset C)
      have := Finset.card_le_three (a := η) (b := γ) (c := β_q)
      have := Finset.card_union_le ({a, ξ, η, γ, β_q} : Finset C) FR; omega
    obtain ⟨δ, hδL, hδnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hLs_gt
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hδnot
    rcases hδnot with ⟨⟨hδa, hδξ, hδη, hδγ, hδβ⟩, hδFR⟩
    have hc₀q : c₀ ⟨q, by omega⟩ = γ := rfl
    rw [← comap_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
        (show 0 + (q + 1) ≤ s + 1 by omega) hqm rfl H,
      ← comp_subinterval_comp_eq (show 0 + (s + 1) ≤ m by omega)
        (show 0 + (q + 1) ≤ s + 1 by omega) hqm rfl L] at hc₀_ext
    have hnot_0q_I₀ : ¬ (subGraph H (show 0 + (s + 1) ≤ m by omega)).Adj
        ⟨0, by omega⟩ ⟨q, by omega⟩ := by change ¬ H.Adj ⟨0 + 0, _⟩ ⟨0 + q, _⟩; simpa using hnot_0q
    have hadj_qw₀_I₀ : (subGraph H (show 0 + (s + 1) ≤ m by omega)).Adj
        ⟨q, by omega⟩ ⟨w₀.val, by omega⟩ := by
      change H.Adj ⟨0 + q, _⟩ ⟨0 + w₀.val, _⟩; exact hadj_qw₀
    obtain ⟨cL, hcL, hcLq, hmid⟩ := build_I₀_glued (by omega) hsm hq1 hqs hms.2.2.2.2
      (Or.inr hc₀_ext) (Or.inr (hJ_const γ δ β_q hδγ hδβ)) hγL (fun h0q ↦ absurd h0q hnot_0q_I₀)
      hδγ fun cJ hcJ ↦ unique_neighbor_at_interior_left (by omega) hq2 (by omega) hc₀q hcJ
        (u₀ := ⟨w₀.val, by omega⟩) hw₀_lt hadj_qw₀_I₀ hcw₀
        (fun x _ _ hadj_qx hcx ↦ Fin.ext (by
          have hy := hw₀_uniq ⟨x.val, by omega⟩ ⟨hadj_qx, hcx⟩
          have hv := congrArg Fin.val hy; dsimp at hv ⊢; omega))
        (fun h0q ↦ absurd h0q hnot_0q_I₀) (fun _ ↦ hδβ)
    exact glue_at_s_anchor_q hm (by omega) hsm hqs hH hms hcL hcLq hmid (hFR_ext δ hδa hδFR)
      hγa hδL hδa hδξ hδη

private lemma subcase_B0b {m s q : ℕ} (hm : 4 ≤ m) (hsm : s + 2 ≤ m)
    (hq1 : 1 ≤ q) (hsq1 : s - q = 1) (hqs : q < s)
    (ih_int : ∀ k < m, IntervalIHAt C k) (ih_pre : ∀ k < m, PrecoloredIHAt C k)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hms : MinSepAt hm hsm hqs H) (hnot_0q : ¬ H.Adj ⟨0, by omega⟩ ⟨q, by omega⟩)
    {L : Fin m → Finset C} (hL : IntListCond H L) (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η := by
  classical
  have hq2 := two_le_of_not_adj_zero hq1 (by omega) hH hnot_0q
  have hs3 : 3 ≤ s := by omega
  by_cases hsm3 : s + 3 ≤ m
  · let H' := H.comap Fin.revPerm.toEmbedding
    have hH' : H'.IsNoncrossingInterval := hH.comap_revPerm
    have hL' := list_cond_comap_revPerm hL
    let s' : Fin m := ⟨m - 1 - s, by omega⟩
    have hs'2 : 2 ≤ s'.val := by dsimp [s']; omega
    obtain ⟨hadj0', hadjm'⟩ := adj_zero_and_last_comap_revPerm hm (by omega) hsm hms.1 hms.2.1
    obtain ⟨q', hq'1, hq's', hadj_q's', hmin_q', hsep_q'⟩ :=
      PaperLib.SimpleGraph.IsNoncrossingInterval.exists_min_left_neighbor hH' s' hs'2
    have hms' : MinSepAt hm (show s'.val + 2 ≤ m by dsimp [s']; omega) hq's' H' :=
      ⟨hadj0', hadjm', hadj_q's', hmin_q', hsep_q'⟩
    by_cases hadj_0q' : H'.Adj ⟨0, by omega⟩ q'
    · exact (admitsIntervalExtension_comap_revPerm_iff H L a a ξ η).mp
        (subcase_B0a hm hs'2 (by dsimp [s']; omega) hq'1 hq's' ih_int hH' hms' hadj_0q' hL' a η ξ)
    · by_cases hsq'2 : 2 ≤ s'.val - q'.val
      · exact (admitsIntervalExtension_comap_revPerm_iff H L a a ξ η).mp
          (subcase_B0c hm (by dsimp [s']; omega) hq'1 hsq'2 hq's' ih_int ih_pre hH' hms'
            hadj_0q' hL' a η ξ)
      · have hq'2 := two_le_of_not_adj_zero hq'1 q'.isLt hH' hadj_0q'
        have hsm4 : s + 4 ≤ m := by dsimp [s'] at hq's' hsq'2; omega
        by_cases hqa : 3 ≤ q ∧ a ∈ L ⟨q, by omega⟩
        · obtain ⟨hq3, haLq⟩ := hqa
          have hno_right : ∀ y : Fin m, s + 1 < y.val → y.val + 1 < m →
              ¬ H.Adj ⟨s, by omega⟩ y := fun y hsy hym hadj_sy ↦ by
            have hadj_H' : H'.Adj y.rev s' := by
              change H.Adj y.rev.rev s'.rev
              rw [show y.rev.rev = y by simp,
                show s'.rev = ⟨s, by omega⟩ from Fin.ext (by simp [s', Fin.val_rev]; omega)]
              exact hadj_sy.symm
            exact hmin_q' y.rev (by simp [Fin.val_rev]; omega)
              (by simp only [Fin.val_rev]; dsimp [s'] at hq's' hsq'2; omega) hadj_H'
          have hLs_b := card_list_at_s_ge hq1 hqs hsm hH hms.1 hms.2.2.1 hms.2.1 hL
          simp only [hsm3, ↓reduceIte] at hLs_b
          obtain ⟨FQ₁, hFQ₁1, _, hFQ₁⟩ := (ih_int (m - s) (by omega)).right_anchor_uniform
            (by omega) (hH.comap_finSubinterval (by omega)
              (show s + (m - s) ≤ m by omega)).comap_revPerm
            (list_cond_comap_revPerm
              (list_cond_comap_finSubinterval (show s + (m - s) ≤ m by omega) hL)) a η
          obtain ⟨δ, hδL, hδa, hδξ, hδη, hδFQ₁⟩ :=
            pick_avoiding_triple a ξ η (L ⟨s, by omega⟩) hFQ₁1 (by omega)
          have h0'_eq := ((ih_int (q + 1) (by omega)) (by omega) _
            (hH.comap_finSubinterval (by omega) (show 0 + (q + 1) ≤ m by omega)) _
            (list_cond_comap_finSubinterval (show 0 + (q + 1) ≤ m by omega) hL)).1 (by omega) a ξ δ
          obtain ⟨cL, hcL, hcLq, _⟩ := build_I₀_anchor_s hs3 hsm hq2 hqs hnot_0q hms.2.2.1
            hms.2.2.2.2 h0'_eq (Or.inl hsq1) haLq hδa hδa
          obtain ⟨cR, hcR⟩ := (admitsIntervalExtension_comap_revPerm_iff _ _ δ a a η).mp
            (hFQ₁ δ hδa hδFQ₁)
          have hsep_s := sep_of_adj_zero_and_last hm (by omega) hsm hH hms.1 hms.2.1
          have hcL0 := (isIntervalExtensionColoring_iff_existsUnique.mp hcL).2.1 ⟨0, by omega⟩ rfl
          have hcLs := (isIntervalExtensionColoring_iff_existsUnique.mp hcL).2.2.1 ⟨s, by omega⟩ rfl
          have hcR0 := (isIntervalExtensionColoring_iff_existsUnique.mp hcR).2.1 ⟨0, by omega⟩ rfl
          have hcRm := (isIntervalExtensionColoring_iff_existsUnique.mp hcR).2.2.1
            ⟨m - 1 - s, by omega⟩ (by dsimp; omega)
          have hcR1_ne_a : cR ⟨1, by omega⟩ ≠ a := by
            refine (isIntervalExtensionColoring_iff_existsUnique.mp hcR).2.2.2.2.2.2.1
              ⟨0, by omega⟩ ⟨1, by omega⟩ rfl (by dsimp; omega) (by dsimp; omega) ?_
            change H.Adj ⟨s + 0, _⟩ ⟨s + 1, _⟩
            simpa using hH.adj_succ ⟨s, by omega⟩ (by dsimp; omega)
          refine ⟨glueFinColoring (by omega) cL cR,
            isIntervalExtensionColoring_glue hm (by omega) hsm hsep_s (Or.inr hcL) (Or.inr hcR)
              hδL (fun _ ↦ ⟨hδa, hδξ⟩) (fun _ ↦ ⟨hδa, hδη⟩) ?_⟩
          refine unique_neighbor_at_interior_right hm hsm3 hcLs hcR0 hcRm
            (u₀ := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
            (hH.adj_succ ⟨s, by omega⟩ (by dsimp; omega)) rfl
            (fun y _ _ hadj_sy _ ↦ ?_) (fun x hxs hadj_sx ↦ ?_) (fun _ ↦ hcR1_ne_a.symm)
          · by_cases hy1 : y.val = 1
            · exact Fin.ext hy1
            · exact False.elim (hno_right ⟨s + y.val, by omega⟩ (by dsimp; omega)
                (by dsimp; omega) hadj_sy)
          · by_cases hx0 : x.val = 0
            · rw [show x = ⟨0, by omega⟩ from Fin.ext hx0, hcL0]; exact hcR1_ne_a.symm
            · rcases lt_or_eq_of_le (show x.val ≤ q by omega) with hlt | heq
              · exact False.elim (hms.2.2.2.1 ⟨x.val, by omega⟩ (by dsimp; omega) hlt hadj_sx.symm)
              · rw [show x = ⟨q, by omega⟩ from Fin.ext heq, hcLq]; exact hcR1_ne_a.symm
        · exact mutual_anchor_step hm hs3 hsm3 hq2 hqs ih_int hH hms hnot_0q hL
            (fun _ _ _ ↦ Or.inl hsq1)
            (four_le_card_of_adj₂ hL (by omega) (by omega) (by omega) (show q - 1 < s by omega)
              (adj_pred_of_pos hH hq1 (by omega)) hms.2.2.1)
            (if hq_eq2 : q = 2 then Or.inl hq_eq2
             else Or.inr (Or.inr fun ha ↦ hqa ⟨by omega, ha⟩))
  · obtain ⟨FQ, hFQ1, _, hFQ⟩ := (ih_int (s + 1) (by omega)).right_anchor_uniform (by omega)
      (hH.comap_finSubinterval (by omega) (show 0 + (s + 1) ≤ m by omega))
      (list_cond_comap_finSubinterval (show 0 + (s + 1) ≤ m by omega) hL) a ξ
    have hLs_b := card_list_at_s_ge hq1 hqs hsm hH hms.1 hms.2.2.1 hms.2.1 hL
    obtain ⟨δ, hδL, hδa, hδξ, hδη, hδFQ⟩ :=
      pick_avoiding_triple a ξ η (L ⟨s, by omega⟩) hFQ1 (by omega)
    obtain ⟨cL, hcL⟩ := hFQ δ hδa hδFQ
    have hcLq_ne_a : cL ⟨q, by omega⟩ ≠ a := by
      refine (isIntervalExtensionColoring_iff_existsUnique.mp hcL).2.2.2.2.2.2.2
        ⟨s, by omega⟩ ⟨q, by omega⟩ (by dsimp) (by dsimp; omega) (by dsimp; omega) ?_
      change H.Adj ⟨0 + s, _⟩ ⟨0 + q, _⟩; simpa using hms.2.2.1.symm
    exact glue_at_s_anchor_q hm (by omega) hsm hqs hH hms hcL rfl
      (fun x hqx hxs _ _ ↦ by omega) (Or.inl (by omega)) hcLq_ne_a hδL hδa hδξ hδη

private lemma case_B_equal_ge_two {m s : ℕ} (hm : 4 ≤ m) (hs2 : 2 ≤ s) (hsm : s + 2 ≤ m)
    (ih_int : ∀ k < m, IntervalIHAt C k) (ih_pre : ∀ k < m, PrecoloredIHAt C k)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (hadj0 : H.Adj ⟨0, by omega⟩ ⟨s, by omega⟩) (hadjm : H.Adj ⟨s, by omega⟩ ⟨m - 1, by omega⟩)
    {L : Fin m → Finset C} (hL : IntListCond H L) (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η := by
  obtain ⟨q, hq1, hqs, hadj_qs, hmin_q, hsep_q⟩ :=
    PaperLib.SimpleGraph.IsNoncrossingInterval.exists_min_left_neighbor hH ⟨s, by omega⟩ hs2
  dsimp only at hqs
  have hms : MinSepAt hm hsm hqs H := ⟨hadj0, hadjm, hadj_qs, hmin_q, hsep_q⟩
  by_cases hadj_0q : H.Adj ⟨0, by omega⟩ q
  · exact subcase_B0a hm hs2 hsm hq1 hqs ih_int hH hms hadj_0q hL a ξ η
  · by_cases hsq2 : 2 ≤ s - q.val
    · exact subcase_B0c hm hsm hq1 hsq2 hqs ih_int ih_pre hH hms hadj_0q hL a ξ η
    · exact subcase_B0b hm hsm hq1 (by omega) hqs ih_int ih_pre hH hms hadj_0q hL a ξ η

/-- Equal-endpoint interval extension ($b = a$) for any non-crossing interval graph `H` on `Fin m`
($m \ge 4$) admitting an interior vertex `p₁` ($1 \le p_1 \le m - 2$) adjacent to both `0` and
`m - 1`, given the interval and precolored outerplanar induction hypotheses strictly below `m`. -/
theorem interval_step_case_B_equal {m : ℕ} (hm : 4 ≤ m)
    {H : SimpleGraph (Fin m)} (hH : H.IsNoncrossingInterval)
    (ih_int : ∀ k < m, IntervalIHAt C k)
    (ih_pre : ∀ k < m, PrecoloredIHAt C k)
    {p₁ : Fin m} (hp₁_1 : 1 ≤ p₁.val) (hp₁_le : p₁.val + 2 ≤ m)
    (hadj0 : H.Adj ⟨0, by omega⟩ p₁)
    (hadjm : H.Adj p₁ ⟨m - 1, by omega⟩)
    {L : Fin m → Finset C}
    (hL : ∀ p : Fin m, 0 < p.val → p.val + 1 < m → (H.neighborSet p).ncard + 2 ≤ (L p).card)
    (a ξ η : C) :
    H.AdmitsIntervalExtension L a a ξ η := by
  by_cases hp₁_2 : 2 ≤ p₁.val
  · exact case_B_equal_ge_two hm hp₁_2 hp₁_le ih_int ih_pre hH hadj0 hadjm hL a ξ η
  · have hp₁_eq1 : p₁ = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hp₁_eq1] at hadj0 hadjm
    obtain ⟨hadj0', hadjm'⟩ := adj_zero_and_last_comap_revPerm (s := 1) hm le_rfl (by omega)
      hadj0 hadjm
    have hrev := case_B_equal_ge_two (s := m - 1 - 1) hm (by omega) (by omega) ih_int ih_pre
      hH.comap_revPerm hadj0' hadjm' (list_cond_comap_revPerm hL) a η ξ
    exact (admitsIntervalExtension_comap_revPerm_iff H L a a ξ η).mp hrev

end CaseBEqual

/-! ### 4. Full Stage-$m$ Interval Induction Step -/

section IntervalInductionStep

variable {C : Type*}

private lemma four_le_card_of_isChordless {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.IsNoncrossingInterval) (hch : H.IsChordlessInterval) {L : Fin m → Finset C}
    (hL : IntListCond H L) (i : Fin m) (hi0 : 0 < i.val) (him : i.val + 1 < m) :
    4 ≤ (L i).card := by
  have := hH.ncard_neighborSet_interior_of_isChordlessInterval hch hi0 him
  have := hL i hi0 him; omega

/-- Establishes the full stage-$m$ boundary-constrained interval-extension induction hypothesis
(`SimpleGraph.IntervalIHAt C m`) from the interval and precolored outerplanar induction hypotheses
at all sizes $k < m$, combining the $m = 3$, chordless $m = 4$, and chordless $m = 5$ base cases
with Case A and Case B. -/
theorem intervalIHAt_of_lt {m : ℕ} (ih_int : ∀ k < m, IntervalIHAt C k)
    (ih_pre : ∀ k < m, PrecoloredIHAt C k) : IntervalIHAt C m := by
  intro hm H hH L hL
  by_cases hm3 : m = 3
  · subst hm3
    have hL1 := four_le_card_of_isChordless hH (isChordlessInterval_three H) hL 1
      (by decide) (by decide)
    exact ⟨fun h4 ↦ absurd h4 (by decide),
      fun a ξ ↦ ⟨fun ⟨h5, _⟩ ↦ absurd h5 (by decide),
        fun _ _ hba ↦ hH.admitsIntervalExtension_three_right_anchor hL1 hba⟩,
      fun a ξ ↦ ⟨fun ⟨h4, _⟩ ↦ absurd h4 (by decide),
        fun _ ↦ hH.admitsIntervalExtension_three_general_sharp hL1 a ξ,
        fun ⟨_, hne3⟩ ↦ absurd rfl hne3⟩⟩
  · by_cases h4 : m = 4 ∧ H.IsChordlessInterval
    · rcases h4 with ⟨rfl, hch⟩; have hc4 := four_le_card_of_isChordless hH hch hL
      have hL1 := hc4 1 (by decide) (by decide); have hL2 := hc4 2 (by decide) (by decide)
      exact ⟨fun _ a ξ η ↦ hH.admitsIntervalExtension_four_chordless_equal hch hL1 hL2 a ξ η,
        fun a ξ ↦ ⟨fun ⟨h5, _⟩ ↦ absurd h5 (by decide),
          fun _ b _ ↦ hH.admitsIntervalExtension_four_chordless_right_anchor hch hL1 hL2 a b ξ⟩,
        fun a ξ ↦ ⟨fun _ ↦ hH.admitsIntervalExtension_four_chordless_general hch hL1 hL2 a ξ,
          fun ⟨hn4, _⟩ ↦ absurd ⟨rfl, hch⟩ hn4, fun ⟨hn4, _⟩ ↦ absurd ⟨rfl, hch⟩ hn4⟩⟩
    · by_cases h5 : m = 5 ∧ H.IsChordlessInterval
      · rcases h5 with ⟨rfl, hch⟩; have hc4 := four_le_card_of_isChordless hH hch hL
        have hL1 := hc4 1 (by decide) (by decide); have hL2 := hc4 2 (by decide) (by decide)
        have hL3 := hc4 3 (by decide) (by decide)
        have h5g := hH.admitsIntervalExtension_five_chordless_general hch hL1 hL2 hL3
        exact ⟨fun _ a ξ η ↦ hH.admitsIntervalExtension_five_chordless_equal hch hL1 hL2 hL3 a ξ η,
          fun a ξ ↦ ⟨fun _ ↦ h5g a ξ a, fun hn5 ↦ absurd ⟨rfl, hch⟩ hn5⟩,
          fun a ξ ↦ ⟨fun ⟨hm4, _⟩ ↦ absurd hm4 (by decide),
            fun ⟨_, hm_eq3⟩ ↦ absurd hm_eq3 (by decide), fun _ η ↦ h5g a ξ η⟩⟩
      · have hm4 : 4 ≤ m := by omega
        obtain ⟨p₁, hp₁_1, hp₁_le, hadj0, hmax, hsep⟩ :=
          PaperLib.SimpleGraph.IsNoncrossingInterval.exists_max_interior_neighbor_zero hm4 hH
        by_cases hadjm : H.Adj p₁ ⟨m - 1, by omega⟩
        · obtain ⟨hB_right, hB_gen⟩ :=
            interval_step_case_B_diff hm4 hH ih_int hp₁_1 hp₁_le hadj0 hsep hadjm hL
          exact ⟨fun _ ↦ interval_step_case_B_equal hm4 hH ih_int ih_pre hp₁_1 hp₁_le
              hadj0 hadjm hL,
            fun a ξ ↦ ⟨fun h5' ↦ absurd h5' h5, fun _ b hba ↦ hB_right a b ξ hba⟩,
            fun a ξ ↦ ⟨fun h4' ↦ absurd h4' h4, fun ⟨_, hm_eq3⟩ ↦ absurd hm_eq3 hm3,
              fun _ η ↦ hB_gen a ξ η⟩⟩
        · obtain ⟨hA_eq, hA_diff⟩ :=
            interval_step_case_A hm4 hH h4 h5 ih_int hp₁_1 hp₁_le hadj0 hmax hsep hadjm hL
          exact ⟨fun _ ↦ hA_eq,
            fun a ξ ↦ ⟨fun h5' ↦ absurd h5' h5, fun _ b hba ↦ hA_diff a b ξ a hba⟩,
            fun a ξ ↦ ⟨fun h4' ↦ absurd h4' h4, fun ⟨_, hm_eq3⟩ ↦ absurd hm_eq3 hm3,
              fun _ η ↦ ⟨∅, by simp, fun b hba _ ↦ hA_diff a b ξ η hba⟩⟩⟩

end IntervalInductionStep

end SimpleGraph
