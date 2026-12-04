module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
import Mathlib.Data.Finset.Sort

/-!
# Non-Crossing Graphs, Non-Crossing Intervals, and Discrete Jordan Separation

Develops the combinatorial theory of simple graphs on `Fin m` with pairwise non-crossing edges
(`SimpleGraph.HasNoncrossingEdges`), non-crossing interval graphs
(`SimpleGraph.IsNoncrossingInterval`), chordless intervals (`SimpleGraph.IsChordlessInterval`), and
discrete Jordan separation (`SimpleGraph.HasNoncrossingEdges.exists_mem_support_of_lt`), proving
that every graph on `Fin m` with non-crossing edges is outerplanar.

## Main declarations

- **Non-crossing graphs and interval predicates**:
  `SimpleGraph.HasNoncrossingEdges`, `SimpleGraph.hasNoncrossingEdges_def`,
  `SimpleGraph.hasNoncrossingEdges_iff`, `SimpleGraph.HasNoncrossingEdges.not_adj_of_lt`,
  `SimpleGraph.HasNoncrossingEdges.mono`, `SimpleGraph.HasNoncrossingEdges.comap_orderEmb`,
  `SimpleGraph.HasNoncrossingEdges.comap_revPerm`,
  `SimpleGraph.HasNoncrossingEdges.not_adj_of_chord`,
  `SimpleGraph.finSubintervalOrderEmb`, `SimpleGraph.IsNoncrossingInterval`,
  `SimpleGraph.isNoncrossingInterval_def`, `SimpleGraph.isNoncrossingInterval_iff`,
  `SimpleGraph.IsNoncrossingInterval.comap_revPerm`,
  `SimpleGraph.IsNoncrossingInterval.comap_finSubinterval`,
  `SimpleGraph.IsChordlessInterval`, `SimpleGraph.isChordlessInterval_def`,
  `SimpleGraph.isChordlessInterval_iff`,
  `SimpleGraph.IsNoncrossingInterval.eq_cycleGraph_of_isChordlessInterval`.
- **Discrete Jordan separation, cyclic shifts, and outerplanarity**:
  `SimpleGraph.HasNoncrossingEdges.exists_mem_support_of_lt`,
  `SimpleGraph.HasNoncrossingEdges.comap_finRotate`,
  `SimpleGraph.HasNoncrossingEdges.comap_finCycle`,
  `SimpleGraph.hasNoncrossingEdges_comap_finCycle_iff`,
  `SimpleGraph.HasNoncrossingEdges.isOuterplanar`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Non-Crossing Graphs and Non-Crossing Intervals on `Fin m` -/

section NoncrossingIntervals

/-- A simple graph $H$ on `Fin m` has *non-crossing edges* (`SimpleGraph.HasNoncrossingEdges`) if
there do not exist $0 \le i < j < k < l < m$ with $i \sim_H k$ and $j \sim_H l$. -/
def HasNoncrossingEdges {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ¬ ∃ i j k l : Fin m, i < j ∧ j < k ∧ k < l ∧ H.Adj i k ∧ H.Adj j l

/-- Definitional expansion of `SimpleGraph.HasNoncrossingEdges`. -/
lemma hasNoncrossingEdges_def {m : ℕ} (H : SimpleGraph (Fin m)) :
    H.HasNoncrossingEdges =
      ¬ ∃ i j k l : Fin m, i < j ∧ j < k ∧ k < l ∧ H.Adj i k ∧ H.Adj j l := rfl

/-- Unfolding characterization of `SimpleGraph.HasNoncrossingEdges`. -/
@[simp, grind =]
lemma hasNoncrossingEdges_iff {m : ℕ} (H : SimpleGraph (Fin m)) :
    H.HasNoncrossingEdges ↔
      ¬ ∃ i j k l : Fin m, i < j ∧ j < k ∧ k < l ∧ H.Adj i k ∧ H.Adj j l := Iff.rfl

/-- Elimination rule for `SimpleGraph.HasNoncrossingEdges` on strictly ordered quadruples. -/
theorem HasNoncrossingEdges.not_adj_of_lt {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.HasNoncrossingEdges) {i j k l : Fin m}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hik : H.Adj i k) : ¬ H.Adj j l :=
  fun hjl ↦ h ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩

/-- Spanning-subgraph monotonicity of `SimpleGraph.HasNoncrossingEdges`. -/
theorem HasNoncrossingEdges.mono {m : ℕ} {H₁ H₂ : SimpleGraph (Fin m)}
    (h₂ : H₂.HasNoncrossingEdges) (hle : H₁ ≤ H₂) : H₁.HasNoncrossingEdges :=
  fun ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩ ↦
    h₂ ⟨i, j, k, l, hij, hjk, hkl, hle hik, hle hjl⟩

/-- Pullback along any strictly order-preserving embedding preserves `HasNoncrossingEdges`. -/
theorem HasNoncrossingEdges.comap_orderEmb {m n : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.HasNoncrossingEdges) (f : Fin n ↪o Fin m) :
    (H.comap f.toEmbedding).HasNoncrossingEdges :=
  fun ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩ ↦
    h ⟨f i, f j, f k, f l, f.strictMono hij, f.strictMono hjk, f.strictMono hkl, hik, hjl⟩

/-- Reversal `Fin.revPerm` ($t \mapsto m - 1 - t$) preserves `HasNoncrossingEdges`. -/
theorem HasNoncrossingEdges.comap_revPerm {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.HasNoncrossingEdges) : (H.comap Fin.revPerm.toEmbedding).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  exact h ⟨l.rev, k.rev, j.rev, i.rev,
    Fin.rev_lt_rev.mpr hkl, Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, hjl.symm, hik.symm⟩

/-- Chord separation in a non-crossing graph: if $p < q$ and $p \sim_H q$, then no vertex strictly
between $p$ and $q$ is adjacent to any vertex strictly outside $[p, q]$. -/
theorem HasNoncrossingEdges.not_adj_of_chord {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.HasNoncrossingEdges) {p q x y : Fin m}
    (hadj : H.Adj p q) (hx : x < p ∨ q < x) (hy : p < y ∧ y < q) : ¬ H.Adj x y := by
  intro hxy
  rcases hx with hxp | hqx
  · exact h.not_adj_of_lt hxp hy.1 hy.2 hxy hadj
  · exact h.not_adj_of_lt hy.1 hy.2 hqx hadj hxy.symm

/-- Order-preserving embedding of a contiguous sub-interval `{a, ..., a + k - 1}` into `Fin m`. -/
def finSubintervalOrderEmb {m a k : ℕ} (hak : a + k ≤ m) : Fin k ↪o Fin m :=
  OrderEmbedding.ofStrictMono (fun t ↦ ⟨a + t.val, by omega⟩) (fun x y hlt ↦ by
    rw [Fin.lt_def] at hlt ⊢; dsimp; omega)

@[simp]
lemma finSubintervalOrderEmb_val {m a k : ℕ} (hak : a + k ≤ m) (t : Fin k) :
    (finSubintervalOrderEmb hak t).val = a + t.val := rfl

/-- A simple graph $H$ on `Fin m` is a *non-crossing interval graph*
(`SimpleGraph.IsNoncrossingInterval`) if $m \ge 2$, $H$ has non-crossing edges, and consecutive
indices $i$ and $i + 1$ ($0 \le i < m - 1$) are adjacent in $H$. -/
def IsNoncrossingInterval {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  2 ≤ m ∧ H.HasNoncrossingEdges ∧ ∀ (i : Fin m) (hi : i.val + 1 < m), H.Adj i ⟨i.val + 1, hi⟩

/-- Definitional expansion of `SimpleGraph.IsNoncrossingInterval`. -/
lemma isNoncrossingInterval_def {m : ℕ} (H : SimpleGraph (Fin m)) :
    H.IsNoncrossingInterval =
      (2 ≤ m ∧ H.HasNoncrossingEdges ∧
        ∀ (i : Fin m) (hi : i.val + 1 < m), H.Adj i ⟨i.val + 1, hi⟩) := rfl

/-- Unfolding characterization of `SimpleGraph.IsNoncrossingInterval`. -/
@[simp, grind =]
lemma isNoncrossingInterval_iff {m : ℕ} (H : SimpleGraph (Fin m)) :
    H.IsNoncrossingInterval ↔
      2 ≤ m ∧ H.HasNoncrossingEdges ∧
        ∀ (i : Fin m) (hi : i.val + 1 < m), H.Adj i ⟨i.val + 1, hi⟩ := Iff.rfl

/-- Lower bound $m \ge 2$ for a non-crossing interval graph on `Fin m`. -/
theorem IsNoncrossingInterval.two_le {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.IsNoncrossingInterval) : 2 ≤ m := h.1

/-- Every non-crossing interval graph has non-crossing edges. -/
theorem IsNoncrossingInterval.hasNoncrossingEdges {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.IsNoncrossingInterval) : H.HasNoncrossingEdges := h.2.1

/-- Consecutive vertices $i$ and $i + 1$ are adjacent in a non-crossing interval graph. -/
theorem IsNoncrossingInterval.adj_succ {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.IsNoncrossingInterval) (i : Fin m) (hi : i.val + 1 < m) :
    H.Adj i ⟨i.val + 1, hi⟩ := h.2.2 i hi

/-- Reversal `Fin.revPerm` preserves `IsNoncrossingInterval`. -/
theorem IsNoncrossingInterval.comap_revPerm {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.IsNoncrossingInterval) : (H.comap Fin.revPerm.toEmbedding).IsNoncrossingInterval := by
  refine ⟨h.1, h.2.1.comap_revPerm, fun i hi ↦ ?_⟩
  rw [comap_adj]
  simp only [Equiv.coe_toEmbedding, Fin.revPerm_apply]
  have hlt : (Fin.rev ⟨i.val + 1, hi⟩).val + 1 < m := by simp [Fin.val_rev]; omega
  have heq : i.rev = ⟨(Fin.rev ⟨i.val + 1, hi⟩).val + 1, hlt⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [heq]
  exact (h.adj_succ _ hlt).symm

/-- Restricting a non-crossing interval graph to any contiguous sub-interval of length $k \ge 2$
yields a non-crossing interval graph. -/
theorem IsNoncrossingInterval.comap_finSubinterval {m a k : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.IsNoncrossingInterval) (hk : 2 ≤ k) (hak : a + k ≤ m) :
    (H.comap (finSubintervalOrderEmb hak).toEmbedding).IsNoncrossingInterval := by
  refine ⟨hk, h.2.1.comap_orderEmb _, fun i hi ↦ ?_⟩
  change H.Adj (finSubintervalOrderEmb hak i) (finSubintervalOrderEmb hak ⟨i.val + 1, hi⟩)
  have hlt : (finSubintervalOrderEmb hak i).val + 1 < m := by
    rw [finSubintervalOrderEmb_val]; omega
  have heq : finSubintervalOrderEmb hak ⟨i.val + 1, hi⟩ =
      ⟨(finSubintervalOrderEmb hak i).val + 1, hlt⟩ := by
    ext; simp [finSubintervalOrderEmb_val]; omega
  rw [heq]
  exact h.adj_succ _ hlt

/-- A simple graph $H$ on `Fin m` is *chordless* (`SimpleGraph.IsChordlessInterval`) if it has no
internal chords: no $i, j \in \mathrm{Fin}\, m$ with $i + 2 \le j$ and $(i, j) \ne (0, m - 1)$ are
adjacent in $H$. -/
def IsChordlessInterval {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∀ i j : Fin m, i.val + 2 ≤ j.val → ¬ (i.val = 0 ∧ j.val + 1 = m) → ¬ H.Adj i j

/-- Definitional expansion of `SimpleGraph.IsChordlessInterval`. -/
lemma isChordlessInterval_def {m : ℕ} (H : SimpleGraph (Fin m)) :
    H.IsChordlessInterval =
      (∀ i j : Fin m, i.val + 2 ≤ j.val → ¬ (i.val = 0 ∧ j.val + 1 = m) → ¬ H.Adj i j) := rfl

/-- Unfolding characterization of `SimpleGraph.IsChordlessInterval`. -/
@[simp, grind =]
lemma isChordlessInterval_iff {m : ℕ} (H : SimpleGraph (Fin m)) :
    H.IsChordlessInterval ↔
      ∀ i j : Fin m, i.val + 2 ≤ j.val → ¬ (i.val = 0 ∧ j.val + 1 = m) → ¬ H.Adj i j := Iff.rfl

/-- Reversal `Fin.revPerm` preserves `IsChordlessInterval`. -/
theorem IsChordlessInterval.comap_revPerm {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.IsChordlessInterval) : (H.comap Fin.revPerm.toEmbedding).IsChordlessInterval := by
  intro i j hij hnot hadj
  have hrev_le : j.rev.val + 2 ≤ i.rev.val := by simp [Fin.val_rev]; omega
  have hrev_not : ¬ (j.rev.val = 0 ∧ i.rev.val + 1 = m) := by
    simp only [Fin.val_rev]; omega
  exact h j.rev i.rev hrev_le hrev_not hadj.symm

/-- Reversal `Fin.revPerm` reflects and preserves `IsChordlessInterval`. -/
theorem isChordlessInterval_comap_revPerm_iff {m : ℕ} (H : SimpleGraph (Fin m)) :
    (H.comap Fin.revPerm.toEmbedding).IsChordlessInterval ↔ H.IsChordlessInterval := by
  refine ⟨fun h ↦ ?_, IsChordlessInterval.comap_revPerm⟩
  have hrev := h.comap_revPerm
  have heq : (H.comap Fin.revPerm.toEmbedding).comap Fin.revPerm.toEmbedding = H := by
    ext u v; simp [Fin.revPerm]
  rwa [heq] at hrev

private lemma fin_sub_val {m : ℕ} (a b : Fin m) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else m + a.val - b.val := by
  change (m - b.val + a.val) % m = _
  have ha := a.isLt
  have hb := b.isLt
  split_ifs with hba
  · have hge : m ≤ m - b.val + a.val := by omega
    rw [Nat.mod_eq_sub_mod hge, show m - b.val + a.val - m = a.val - b.val by omega,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Every cycle graph `cycleGraph m` has non-crossing edges. -/
theorem hasNoncrossingEdges_cycleGraph (m : ℕ) : (cycleGraph m).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  rw [cycleGraph_adj'] at hik hjl
  rw [Fin.lt_def] at hij hjk hkl
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; have hl := l.isLt
  rw [fin_sub_val, fin_sub_val] at hik hjl
  split_ifs at hik hjl <;> omega

/-- For $m \ge 2$, `cycleGraph m` is a non-crossing interval graph. -/
theorem isNoncrossingInterval_cycleGraph {m : ℕ} (hm : 2 ≤ m) :
    (cycleGraph m).IsNoncrossingInterval := by
  refine ⟨hm, hasNoncrossingEdges_cycleGraph m, fun i hi ↦ ?_⟩
  rw [cycleGraph_adj']
  right
  rw [fin_sub_val]
  dsimp
  split_ifs <;> omega

/-- Every cycle graph `cycleGraph m` is chordless as an interval graph. -/
theorem isChordlessInterval_cycleGraph (m : ℕ) : (cycleGraph m).IsChordlessInterval := by
  intro i j hij hnot hadj
  rw [cycleGraph_adj', fin_sub_val, fin_sub_val] at hadj
  have hi := i.isLt; have hj := j.isLt
  split_ifs at hadj <;> omega

/-- A chordless non-crossing interval graph on `Fin m` ($m \ge 3$) containing the closing edge
$0 \sim_H m - 1$ is equal to `cycleGraph m`. -/
theorem IsNoncrossingInterval.eq_cycleGraph_of_isChordlessInterval {m : ℕ}
    {H : SimpleGraph (Fin m)} (hm : 3 ≤ m) (hH : H.IsNoncrossingInterval)
    (hch : H.IsChordlessInterval) (hroot : H.Adj ⟨0, by omega⟩ ⟨m - 1, by omega⟩) :
    H = cycleGraph m := by
  have hm0 : 0 < m := by omega
  have hm1 : m - 1 < m := by omega
  have sym : ∀ u v : Fin m, u < v → (H.Adj u v ↔ (cycleGraph m).Adj u v) := by
    intro u v huv
    rw [Fin.lt_def] at huv
    have hu_lt := u.isLt; have hv_lt := v.isLt
    by_cases h1 : v.val = u.val + 1
    · have hu1 : u.val + 1 < m := by omega
      have hv : v = ⟨u.val + 1, hu1⟩ := Fin.ext h1
      rw [hv]
      exact ⟨fun _ ↦ (isNoncrossingInterval_cycleGraph (by omega)).adj_succ u hu1,
        fun _ ↦ hH.adj_succ u hu1⟩
    · by_cases h0m : u.val = 0 ∧ v.val + 1 = m
      · have hu : u = ⟨0, hm0⟩ := Fin.ext h0m.1
        have hv : v = ⟨m - 1, hm1⟩ := Fin.ext (by dsimp; omega)
        rw [hu, hv]
        refine ⟨fun _ ↦ ?_, fun _ ↦ hroot⟩
        rw [cycleGraph_adj', fin_sub_val]
        left
        dsimp
        split_ifs <;> omega
      · exact ⟨fun hadj ↦ False.elim (hch u v (by omega) h0m hadj),
          fun hadj ↦ False.elim (isChordlessInterval_cycleGraph m u v (by omega) h0m hadj)⟩
  ext u v
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact sym u v huv
  · simp
  · rw [adj_comm, (cycleGraph m).adj_comm]
    exact sym v u hvu

end NoncrossingIntervals

/-! ### 2. Discrete Jordan Separation, Cyclic Shifts, and Outerplanarity -/

section DiscreteJordan

private def betweenInd {m : ℕ} (u v x : Fin m) : Bool :=
  decide (min u v < x ∧ x < max u v)

private lemma betweenInd_comm {m : ℕ} (u v x : Fin m) :
    betweenInd u v x = betweenInd v u x := by
  simp only [betweenInd, min_comm, max_comm]

private lemma betweenInd_eq_of_adj {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) {u₁ v₁ u₂ v₂ : Fin m}
    (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂)
    (h12 : u₁ ≠ u₂) (h12' : u₁ ≠ v₂) (h21 : v₁ ≠ u₂) (h21' : v₁ ≠ v₂) :
    betweenInd u₁ v₁ u₂ = betweenInd u₁ v₁ v₂ := by
  by_contra hne
  wlog huv₁ : u₁ < v₁ generalizing u₁ v₁
  · rcases lt_trichotomy u₁ v₁ with h | rfl | h
    · exact absurd h huv₁
    · exact h₁.ne rfl
    · rw [betweenInd_comm u₁ v₁ u₂, betweenInd_comm u₁ v₁ v₂] at hne
      exact this h₁.symm h21 h21' h12 h12' hne h
  have hstep : ∀ {a b : Fin m}, H.Adj a b → a ≠ u₁ → a ≠ v₁ → b ≠ u₁ → b ≠ v₁ →
      betweenInd u₁ v₁ a = true → betweenInd u₁ v₁ b = false → False := by
    intro a b hab _ _ hbu hbv haT hbF
    simp only [betweenInd, min_eq_left huv₁.le, max_eq_right huv₁.le,
      decide_eq_true_eq, decide_eq_false_iff_not] at haT hbF
    rcases lt_or_gt_of_ne hbu with hbu_lt | hu₁_b
    · exact hH.not_adj_of_lt hbu_lt haT.1 haT.2 hab.symm h₁
    · rcases lt_or_gt_of_ne hbv with hbv_lt | hv₁_b
      · exact absurd ⟨hu₁_b, hbv_lt⟩ hbF
      · exact hH.not_adj_of_lt haT.1 haT.2 hv₁_b h₁ hab
  cases hb₁ : betweenInd u₁ v₁ u₂ <;> cases hb₂ : betweenInd u₁ v₁ v₂
  · rw [hb₁, hb₂] at hne; exact hne rfl
  · exact hstep h₂.symm h12'.symm h21'.symm h12.symm h21.symm hb₂ hb₁
  · exact hstep h₂ h12.symm h21.symm h12'.symm h21'.symm hb₁ hb₂
  · rw [hb₁, hb₂] at hne; exact hne rfl

private lemma walk_betweenInd_eq {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) {u₁ v₁ : Fin m} (h₁ : H.Adj u₁ v₁)
    {x y : Fin m} (Q : H.Walk x y) (hu : u₁ ∉ Q.support) (hv : v₁ ∉ Q.support) :
    betweenInd u₁ v₁ x = betweenInd u₁ v₁ y := by
  induction Q with
  | nil => rfl
  | @cons a b c hab p ih =>
    have ha : a ∈ (Walk.cons hab p).support := Walk.start_mem_support _
    have hb : b ∈ (Walk.cons hab p).support := by simp [Walk.support_cons]
    have h12 : u₁ ≠ a := fun h ↦ hu (h ▸ ha)
    have h12' : u₁ ≠ b := fun h ↦ hu (h ▸ hb)
    have h21 : v₁ ≠ a := fun h ↦ hv (h ▸ ha)
    have h21' : v₁ ≠ b := fun h ↦ hv (h ▸ hb)
    exact (betweenInd_eq_of_adj hH h₁ hab h12 h12' h21 h21').trans
      (ih (fun h ↦ hu (by simp [Walk.support_cons, h]))
        (fun h ↦ hv (by simp [Walk.support_cons, h])))

private lemma betweenInd_flip_of_eq {m : ℕ} {b d u v : Fin m} (hbd : b < d)
    (hub : u ≠ b) (hud : u ≠ d) (hvb : v ≠ b) (hvd : v ≠ d)
    (heq : betweenInd u v b = betweenInd u v d) :
    betweenInd b d u = betweenInd b d v := by
  simp only [betweenInd, min_eq_left hbd.le, max_eq_right hbd.le,
    min_def, max_def, Fin.lt_def] at heq hub hud hvb hvd ⊢
  rw [Fin.lt_def] at hbd
  split_ifs at heq ⊢ <;> simp_all only [decide_eq_decide] <;> omega

/-- **Discrete Jordan separation**: in a graph `H` on `Fin m` with non-crossing edges, any walk
from `a` to `c` and any walk from `b` to `d` with `a < b < c < d` share at least one vertex. -/
theorem HasNoncrossingEdges.exists_mem_support_of_lt {m : ℕ} {H : SimpleGraph (Fin m)}
    (hH : H.HasNoncrossingEdges) {a b c d : Fin m}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (P : H.Walk a c) (Q : H.Walk b d) :
    ∃ z : Fin m, z ∈ P.support ∧ z ∈ Q.support := by
  by_contra hdisj
  push Not at hdisj
  have hwalk_P : ∀ {x y : Fin m} (W : H.Walk x y),
      (∀ z ∈ W.support, z ∉ Q.support) → betweenInd b d x = betweenInd b d y := by
    intro x y W hW
    induction W with
    | nil => rfl
    | @cons u v w huv p ih =>
      have huQ : u ∉ Q.support := hW u (Walk.start_mem_support _)
      have hvQ : v ∉ Q.support := hW v (by simp [Walk.support_cons])
      have hub : u ≠ b := fun h ↦ huQ (h ▸ Q.start_mem_support)
      have hud : u ≠ d := fun h ↦ huQ (h ▸ Q.end_mem_support)
      have hvb : v ≠ b := fun h ↦ hvQ (h ▸ Q.start_mem_support)
      have hvd : v ≠ d := fun h ↦ hvQ (h ▸ Q.end_mem_support)
      have heq_bd := walk_betweenInd_eq hH huv Q huQ hvQ
      exact (betweenInd_flip_of_eq (hbc.trans hcd) hub hud hvb hvd heq_bd).trans
        (ih fun z hz ↦ hW z (by simp [Walk.support_cons, hz]))
  have ha_eq_c := hwalk_P P hdisj
  simp only [betweenInd, min_eq_left (hbc.trans hcd).le,
    max_eq_right (hbc.trans hcd).le, Fin.lt_def] at ha_eq_c
  rw [Fin.lt_def] at hab hbc hcd
  have hF : decide (b.val < a.val ∧ a.val < d.val) = false := decide_eq_false (by omega)
  have hT : decide (b.val < c.val ∧ c.val < d.val) = true := decide_eq_true ⟨hbc, hcd⟩
  rw [hF, hT] at ha_eq_c
  cases ha_eq_c

/-- Single-step cyclic rotation `finRotate m` preserves `HasNoncrossingEdges`. -/
theorem HasNoncrossingEdges.comap_finRotate {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.HasNoncrossingEdges) :
    (H.comap (finRotate m).toEmbedding).HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  rcases m with _ | _ | n
  · exact i.elim0
  · exact absurd (hij.trans (hjk.trans hkl)) (by
      have hi := i.isLt; have hl := l.isLt; rw [Fin.lt_def]; omega)
  · rw [comap_adj, Equiv.coe_toEmbedding] at hik hjl
    let f := finRotate (n + 2)
    change H.Adj (f i) (f k) at hik
    change H.Adj (f j) (f l) at hjl
    have hne_last : ∀ x : Fin (n + 2), x < l → x ≠ Fin.last (n + 1) := fun x hx ↦
      (lt_of_lt_of_le hx (Fin.le_last l)).ne
    have hi_ne := hne_last i (hij.trans (hjk.trans hkl))
    have hj_ne := hne_last j (hjk.trans hkl)
    have hk_ne := hne_last k hkl
    have hi_lt_j : f i < f j := by
      rw [Fin.lt_def, coe_finRotate_of_ne_last hi_ne, coe_finRotate_of_ne_last hj_ne]
      exact Nat.add_lt_add_right (Fin.lt_def.mp hij) 1
    have hj_lt_k : f j < f k := by
      rw [Fin.lt_def, coe_finRotate_of_ne_last hj_ne, coe_finRotate_of_ne_last hk_ne]
      exact Nat.add_lt_add_right (Fin.lt_def.mp hjk) 1
    by_cases hl : l = Fin.last (n + 1)
    · have hfl : f l = 0 := by dsimp [f]; rw [hl, finRotate_last]
      have hfl_lt : f l < f i := by
        rw [hfl, Fin.lt_def, coe_finRotate_of_ne_last hi_ne]; simp
      exact h.not_adj_of_lt hfl_lt hi_lt_j hj_lt_k hjl.symm hik
    · have hk_lt_l : f k < f l := by
        rw [Fin.lt_def, coe_finRotate_of_ne_last hk_ne, coe_finRotate_of_ne_last hl]
        exact Nat.add_lt_add_right (Fin.lt_def.mp hkl) 1
      exact h.not_adj_of_lt hi_lt_j hj_lt_k hk_lt_l hik hjl

/-- Arbitrary cyclic shifts `finCycle s` preserve `HasNoncrossingEdges`. -/
theorem HasNoncrossingEdges.comap_finCycle {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.HasNoncrossingEdges) (s : Fin m) :
    (H.comap (finCycle s).toEmbedding).HasNoncrossingEdges := by
  have himp : ∀ r : ℕ, ∀ K : SimpleGraph (Fin m), K.HasNoncrossingEdges →
      (K.comap ((finRotate m ^ r : Equiv.Perm (Fin m)).toEmbedding)).HasNoncrossingEdges := by
    intro r
    induction r with
    | zero => intro K hK; simpa using hK
    | succ r ih =>
      intro K hK
      have heq : K.comap ((finRotate m ^ (r + 1) : Equiv.Perm (Fin m)).toEmbedding) =
          (K.comap ((finRotate m ^ r : Equiv.Perm (Fin m)).toEmbedding)).comap
            (finRotate m).toEmbedding := by
        ext u v
        simp only [comap_adj, Equiv.coe_toEmbedding, pow_succ, Equiv.Perm.mul_apply]
      rw [heq]
      exact (ih K hK).comap_finRotate
  have hc : H.comap (finCycle s).toEmbedding =
      H.comap ((finRotate m ^ s.val : Equiv.Perm (Fin m)).toEmbedding) := by
    ext u v
    simp only [comap_adj, Equiv.coe_toEmbedding, finCycle_eq_finRotate_iterate, Equiv.Perm.coe_pow]
  rw [hc]
  exact himp s.val H h

/-- Cyclic shifts preserve and reflect `HasNoncrossingEdges`. -/
theorem hasNoncrossingEdges_comap_finCycle_iff {m : ℕ} (H : SimpleGraph (Fin m)) (s : Fin m) :
    (H.comap (finCycle s).toEmbedding).HasNoncrossingEdges ↔ H.HasNoncrossingEdges := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comap_finCycle s⟩
  have hneg := h.comap_finCycle (-s)
  have heq : (H.comap (finCycle s).toEmbedding).comap (finCycle (-s)).toEmbedding = H := by
    ext u v
    let _ : NeZero m := ⟨s.pos.ne'⟩
    simp [finCycle]
  rwa [heq] at hneg

private lemma not_isTopologicalMinor_completeGraph_fin4_of_noncrossing
    {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.HasNoncrossingEdges) :
    ¬ IsTopologicalMinor (completeGraph (Fin 4)) H := by
  rintro ⟨f, hf⟩
  obtain ⟨Q, _, _, _, hdisj⟩ := hf.2
  let S : Finset (Fin m) := Finset.univ.image f
  have hScard : S.card = 4 := by
    rw [Finset.card_image_of_injective Finset.univ hf.injective, Finset.card_fin]
  let g : Fin 4 ↪o Fin m := S.orderEmbOfFin hScard
  have hg_mem : ∀ t : Fin 4, g t ∈ S := fun t ↦ S.orderEmbOfFin_mem hScard t
  let a : Fin 4 → Fin 4 := fun t ↦ (Finset.mem_image.mp (hg_mem t)).choose
  have ha_eq : ∀ t : Fin 4, f (a t) = g t := fun t ↦ (Finset.mem_image.mp (hg_mem t)).choose_spec.2
  have ha_inj : Function.Injective a := fun s t hst ↦ g.injective <| by
    rw [← ha_eq s, ← ha_eq t, hst]
  have h02 : (completeGraph (Fin 4)).Adj (a 0) (a 2) := ha_inj.ne (by decide)
  have h13 : (completeGraph (Fin 4)).Adj (a 1) (a 3) := ha_inj.ne (by decide)
  have hs_ne : s(a 0, a 2) ≠ s(a 1, a 3) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact absurd (ha_inj h1) (by decide)
  let P02 : H.Walk (g 0) (g 2) := (Q h02).copy (ha_eq 0) (ha_eq 2)
  let P13 : H.Walk (g 1) (g 3) := (Q h13).copy (ha_eq 1) (ha_eq 3)
  obtain ⟨z, hz02, hz13⟩ := hH.exists_mem_support_of_lt
    (g.strictMono (by decide : (0 : Fin 4) < 1))
    (g.strictMono (by decide : (1 : Fin 4) < 2))
    (g.strictMono (by decide : (2 : Fin 4) < 3)) P02 P13
  rw [Walk.support_copy] at hz02 hz13
  obtain ⟨hza, hzb⟩ := hdisj h02 h13 hs_ne z hz02 hz13
  rcases hza with rfl | rfl <;> rcases hzb with heq | heq <;>
    exact absurd (hf.injective heq) (ha_inj.ne (by decide))

private lemma not_isTopologicalMinor_completeBipartite_fin2_fin3_of_noncrossing
    {m : ℕ} {H : SimpleGraph (Fin m)} (hH : H.HasNoncrossingEdges) :
    ¬ IsTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin 3)) H := by
  rintro ⟨f₀, hf₀⟩
  let s := f₀ (Sum.inl 0)
  let _ : NeZero m := ⟨s.pos.ne'⟩
  let e : H.comap (finCycle s).toEmbedding ≃g H :=
    { toEquiv := finCycle s, map_rel_iff' := Iff.rfl }
  have hH' : (H.comap (finCycle s).toEmbedding).HasNoncrossingEdges := hH.comap_finCycle s
  let f : Fin 2 ⊕ Fin 3 → Fin m := e.symm.toCopy ∘ f₀
  have hf : IsTopologicalMinorModel (completeBipartiteGraph (Fin 2) (Fin 3))
      (H.comap (finCycle s).toEmbedding) f :=
    hf₀.comp e.symm.toCopy.isTopologicalMinorModel
  obtain ⟨Q, _, hpath, _, hdisj⟩ := hf.2
  have hf_zero : f (Sum.inl 0) = 0 := by
    change (finCycle s).symm (f₀ (Sum.inl 0)) = 0
    simp [s, finCycle]
  let y : Fin m := f (Sum.inl 1)
  have hy_pos : (0 : Fin m) < y := by
    rw [Fin.pos_iff_ne_zero]
    intro hy0
    have heq := hf.injective (hf_zero.trans hy0.symm)
    cases heq
  have hadj0 : ∀ r : Fin 3, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl 0) (Sum.inr r) :=
    fun _ ↦ Or.inl ⟨rfl, rfl⟩
  have hadj1 : ∀ r : Fin 3, (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr r) (Sum.inl 1) :=
    fun _ ↦ Or.inr ⟨rfl, rfl⟩
  have hP_nn : ∀ r : Fin 3, ¬ (Q (hadj0 r)).Nil := fun r hnil ↦ by
    have heq := hf.injective hnil.eq
    cases heq
  let u : Fin 3 → Fin m := fun r ↦ (Q (hadj0 r)).snd
  have hu_adj : ∀ r : Fin 3, (H.comap (finCycle s).toEmbedding).Adj 0 (u r) := fun r ↦
    hf_zero ▸ (Q (hadj0 r)).adj_snd (hP_nn r)
  have hu_mem0 : ∀ r : Fin 3, u r ∈ (Q (hadj0 r)).support := fun r ↦ by
    rw [← (Q (hadj0 r)).cons_support_tail (hP_nn r)]
    exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
  have hu_ne0 : ∀ r : Fin 3, 0 < u r := fun r ↦ Fin.pos_iff_ne_zero.mpr (hu_adj r).ne'
  have hu_ney : ∀ r : Fin 3, u r ≠ y := fun r heq ↦ by
    have hs_ne : s(Sum.inl (0 : Fin 2), Sum.inr r) ≠ s(Sum.inr r, Sum.inl 1) := by
      rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
    have hy_mem : y ∈ (Q (hadj0 r)).support := heq ▸ hu_mem0 r
    rcases (hdisj (hadj0 r) (hadj1 r) hs_ne y hy_mem (Walk.end_mem_support _)).1 with h | h
    · have hinj := hf.injective h; simp at hinj
    · exact Sum.inr_ne_inl (hf.injective h).symm
  have hu_inj : Function.Injective u := fun r₁ r₂ heq ↦ by
    by_contra hne
    have hs_ne : s(Sum.inl (0 : Fin 2), Sum.inr r₁) ≠ s(Sum.inl 0, Sum.inr r₂) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hne (Sum.inr.inj h)
      · cases h
    rcases hdisj (hadj0 r₁) (hadj0 r₂) hs_ne (u r₁) (hu_mem0 r₁) (heq ▸ hu_mem0 r₂) with ⟨h, h2⟩
    rcases h with h0 | h1
    · exact (hu_adj r₁).ne' (h0.trans hf_zero)
    · rcases h2 with h0' | h2'
      · exact (hu_adj r₁).ne' (h0'.trans hf_zero)
      · exact hne (Sum.inr.inj (hf.injective (h1.symm.trans h2')))
  have tail_walk : ∀ r : Fin 3,
      ∃ T : (H.comap (finCycle s).toEmbedding).Walk (u r) y,
        (0 : Fin m) ∉ T.support ∧
        ∀ z ∈ T.support, z ∈ (Q (hadj0 r)).support ∨ z ∈ (Q (hadj1 r)).support := fun r ↦ by
    refine ⟨(Q (hadj0 r)).tail.append (Q (hadj1 r)), ?_, ?_⟩
    · rw [Walk.mem_support_append_iff]; push Not
      refine ⟨?_, ?_⟩
      · intro h0
        have hp := (hpath (hadj0 r)).support_nodup
        rw [← (Q (hadj0 r)).cons_support_tail (hP_nn r), List.nodup_cons] at hp
        let l : List (Fin m) := (Q (hadj0 r)).tail.support
        have hnot : f (Sum.inl 0) ∉ l := hp.1
        rw [hf_zero] at hnot
        exact hnot h0
      · intro h0
        have hs_ne : s(Sum.inl (0 : Fin 2), Sum.inr r) ≠ s(Sum.inr r, Sum.inl 1) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        rcases (hdisj (hadj0 r) (hadj1 r) hs_ne 0
            (hf_zero ▸ Walk.start_mem_support _) h0).2 with h | h
        · exact Sum.inl_ne_inr (hf.injective (hf_zero.trans h))
        · have hinj := hf.injective (hf_zero.trans h); simp at hinj
    · intro z hz
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · refine Or.inl ?_
        rw [← (Q (hadj0 r)).cons_support_tail (hP_nn r)]
        exact List.mem_cons_of_mem _ hz
      · exact Or.inr hz
  have edge_disj_T : ∀ {r s' : Fin 3}, r ≠ s' →
      ∀ z ∈ (Walk.cons (hu_adj s') .nil).support,
      z ∉ (tail_walk r).choose.support := by
    intro r s' hrs z hz hzT
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (tail_walk r).choose_spec.1 hzT
    · rcases (tail_walk r).choose_spec.2 (u s') hzT with hu0 | hu1
      · have hs_ne : s(Sum.inl (0 : Fin 2), Sum.inr s') ≠ s(Sum.inl 0, Sum.inr r) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hrs (Sum.inr.inj h).symm
          · cases h
        rcases hdisj (hadj0 s') (hadj0 r) hs_ne (u s') (hu_mem0 s') hu0 with ⟨hA, hB⟩
        rcases hA with h | h <;> rcases hB with h' | h'
        · exact (hu_adj s').ne' (h.trans hf_zero)
        · exact (hu_adj s').ne' (h.trans hf_zero)
        · exact (hu_adj s').ne' (h'.trans hf_zero)
        · exact hrs (Sum.inr.inj (hf.injective (h'.symm.trans h)))
      · have hs_ne : s(Sum.inl (0 : Fin 2), Sum.inr s') ≠ s(Sum.inr r, Sum.inl 1) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
        rcases hdisj (hadj0 s') (hadj1 r) hs_ne (u s') (hu_mem0 s') hu1 with ⟨hA, hB⟩
        rcases hA with h | h <;> rcases hB with h' | h'
        · exact (hu_adj s').ne' (h.trans hf_zero)
        · exact (hu_adj s').ne' (h.trans hf_zero)
        · exact hrs (Sum.inr.inj (hf.injective (h'.symm.trans h)))
        · exact hu_ney s' h'
  have two_lt_or_two_gt : (∃ r s' : Fin 3, r ≠ s' ∧ u r < u s' ∧ u s' < y) ∨
      (∃ r s' : Fin 3, r ≠ s' ∧ y < u r ∧ u r < u s') := by
    let A := Finset.univ.filter fun r : Fin 3 ↦ u r < y
    let B := Finset.univ.filter fun r : Fin 3 ↦ y < u r
    have hsum : A.card + B.card = 3 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun r _ h1 h2 ↦
        lt_asymm h1 h2)]
      have hunion : A ∪ B = Finset.univ := by
        ext r; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact lt_or_gt_of_ne (hu_ney r)
      rw [hunion, Finset.card_fin]
    have pair_in : ∀ S : Finset (Fin 3), 2 ≤ S.card →
        ∃ r s' : Fin 3, r ∈ S ∧ s' ∈ S ∧ r ≠ s' ∧ u r < u s' := by
      intro S hS
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      rcases lt_or_gt_of_ne (hu_inj.ne hab) with hlt | hlt
      · exact ⟨a, b, ha, hb, hab, hlt⟩
      · exact ⟨b, a, hb, ha, hab.symm, hlt⟩
    by_cases hA : 2 ≤ A.card
    · obtain ⟨r, s', _, hs', hrs, hlt⟩ := pair_in A hA
      exact Or.inl ⟨r, s', hrs, hlt, (Finset.mem_filter.mp hs').2⟩
    · obtain ⟨r, s', hr, _, hrs, hlt⟩ := pair_in B (by omega)
      exact Or.inr ⟨r, s', hrs, (Finset.mem_filter.mp hr).2, hlt⟩
  rcases two_lt_or_two_gt with ⟨r, s', hrs, hur_us, hus_y⟩ | ⟨r, s', hrs, hy_ur, hur_us⟩
  · obtain ⟨z, hzP, hzQ⟩ := hH'.exists_mem_support_of_lt (hu_ne0 r) hur_us hus_y
      (Walk.cons (hu_adj s') .nil) (tail_walk r).choose
    exact edge_disj_T hrs z hzP hzQ
  · obtain ⟨z, hzP, hzQ⟩ := hH'.exists_mem_support_of_lt hy_pos hy_ur hur_us
      (Walk.cons (hu_adj r) .nil) (tail_walk s').choose.reverse
    rw [Walk.support_reverse, List.mem_reverse] at hzQ
    exact edge_disj_T hrs.symm z hzP hzQ

/-- Every simple graph on `Fin m` with non-crossing edges is outerplanar. -/
theorem HasNoncrossingEdges.isOuterplanar {m : ℕ} {H : SimpleGraph (Fin m)}
    (h : H.HasNoncrossingEdges) : H.IsOuterplanar := by
  rw [isOuterplanar_iff_not_isTopologicalMinor]
  exact ⟨not_isTopologicalMinor_completeGraph_fin4_of_noncrossing h,
    not_isTopologicalMinor_completeBipartite_fin2_fin3_of_noncrossing h⟩

end DiscreteJordan

end SimpleGraph
