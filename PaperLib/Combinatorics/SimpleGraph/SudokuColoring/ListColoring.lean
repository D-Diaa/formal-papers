module

public import PaperLib.Combinatorics.SimpleGraph.Kempe.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# List Colorings on Path and Cycle Graphs

Lower bounds on the number of proper list colorings on finite path graphs `pathGraph n` and cycle
graphs `cycleGraph n`, used to rule out unique extendability of partial colorings in Sudoku coloring
problems.

## Main results

- `PaperLib.SimpleGraph.exists_two_respectsList_pathGraph`: every list assignment
  `L : Fin n → Finset α` (`1 ≤ n`) with `2 ≤ (L i).card` at each vertex admits two distinct
  `L`-list colorings on `pathGraph n`.
- `PaperLib.SimpleGraph.two_le_ncard_respectsList_pathGraph`: cardinality lower bound
  `2 ≤ {c : (pathGraph n).Coloring α | c.RespectsList L}.ncard` under the same hypotheses.
- `PaperLib.SimpleGraph.exists_two_respectsList_cycleGraph`: every `L`-list-colorable cycle
  `cycleGraph n` (`3 ≤ n`) with `2 ≤ (L i).card` and `L i ⊆ s` (`s.card ≤ 3`) admits two distinct
  `L`-list colorings.
- `PaperLib.SimpleGraph.two_le_ncard_respectsList_cycleGraph`: cardinality lower bound
  `2 ≤ {c : (cycleGraph n).Coloring α | c.RespectsList L}.ncard` under the same hypotheses.
- Concrete `[Nontrivial]` witnesses: `PaperLib.SimpleGraph.exists_two_respectsList_pathGraph_three`,
  `PaperLib.SimpleGraph.two_le_ncard_respectsList_pathGraph_three`,
  `PaperLib.SimpleGraph.exists_two_respectsList_cycleGraph_three`,
  `PaperLib.SimpleGraph.two_le_ncard_respectsList_cycleGraph_three`,
  `PaperLib.SimpleGraph.exists_two_respectsList_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_two_le_ncard_respectsList_pathGraph_singleton`,
  `PaperLib.SimpleGraph.not_hasListColoring_cycleGraph_three_two_colors`.

## References

- C. Thomassen, *Every Planar Graph Is 5-Choosable*, Journal of Combinatorial Theory, Series B
  (1994), DOI:10.1006/jctb.1994.1062.
- C. Thomassen, *3-List-Coloring Planar Graphs of Girth 5*, Journal of Combinatorial Theory,
  Series B (1995), DOI:10.1006/jctb.1995.1027.
- J. Kratochvíl and Z. Tuza, *Algorithmic complexity of list colorings*, Discrete Applied
  Mathematics (1994), DOI:10.1016/0166-218x(94)90150-3.
- J. Kratochvíl, Z. Tuza, and M. Voigt, *New trends in the theory of graph colorings: Choosability
  and list coloring*, DIMACS Series in Discrete Mathematics and Theoretical Computer Science,
  American Mathematical Society (1999), DOI:10.1090/dimacs/049/13.
- R. Diestel, *Graph Theory*, Springer (2017), DOI:10.1007/978-3-662-53622-3.
- G. Chartrand and P. Zhang, *Chromatic Graph Theory*, Chapman and Hall/CRC (2008),
  DOI:10.1201/9780429438868.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Shared Cardinality and List Helpers -/

private lemma exists_mem_ne_of_two_le {α : Type*} {s : Finset α}
    (hs : 2 ≤ s.card) (a : α) : ∃ b ∈ s, b ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  by_cases hxa : x = a
  · exact ⟨y, hy, fun hya ↦ hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hx, hxa⟩

private lemma two_le_ncard_respectsList_of_exists {V α : Type*} [Finite V]
    {G : SimpleGraph V} {L : V → Finset α}
    (h : ∃ c₁ c₂ : G.Coloring α, c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L) :
    2 ≤ {c : G.Coloring α | c.RespectsList L}.ncard := by
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := h
  have hpi : {f : V → α | ∀ v : V, f v ∈ (L v : Set α)}.Finite :=
    Set.Finite.pi' fun v ↦ (L v).finite_toSet
  have hfin : {c : G.Coloring α | c.RespectsList L}.Finite := by
    refine (hpi.preimage (DFunLike.coe_injective (F := G.Coloring α)).injOn).subset ?_
    intro c hc v
    exact hc v
  have hlt : 1 < {c : G.Coloring α | c.RespectsList L}.ncard :=
    (Set.one_lt_ncard hfin).mpr ⟨c₁, hc₁, c₂, hc₂, hne⟩
  omega

/-! ### 2. Path Graphs -/

section PathGraph

private def extendPathColoring {k : ℕ} {α : Type*} (c : (pathGraph (k + 1)).Coloring α)
    (x : α) (hx : x ≠ c (Fin.last k)) : (pathGraph (k + 2)).Coloring α :=
  Coloring.mk (fun i ↦ if hi : i.val < k + 1 then c ⟨i.val, hi⟩ else x) fun {u v} huv ↦ by
    rw [pathGraph_adj] at huv
    by_cases hu : u.val < k + 1 <;> by_cases hv : v.val < k + 1
    · simp only [hu, hv, ↓reduceDIte]
      exact c.valid (pathGraph_adj.mpr huv)
    · simp only [hu, hv, ↓reduceDIte]
      have huk : u.val = k := by omega
      have hu_last : (⟨u.val, hu⟩ : Fin (k + 1)) = Fin.last k := Fin.ext huk
      rw [hu_last]
      exact hx.symm
    · simp only [hu, hv, ↓reduceDIte]
      have hvk : v.val = k := by omega
      have hv_last : (⟨v.val, hv⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hvk
      rw [hv_last]
      exact hx
    · omega

private lemma extendPathColoring_respectsList {k : ℕ} {α : Type*}
    {L : Fin (k + 2) → Finset α} {c : (pathGraph (k + 1)).Coloring α}
    (hc : c.RespectsList (fun i ↦ L i.castSucc)) {x : α} (hx : x ≠ c (Fin.last k))
    (hxL : x ∈ L (Fin.last (k + 1))) :
    (extendPathColoring c x hx).RespectsList L := by
  intro i
  change (if hi : i.val < k + 1 then c ⟨i.val, hi⟩ else x) ∈ L i
  by_cases hi : i.val < k + 1
  · simp only [hi, ↓reduceDIte]
    have hc' : c ⟨i.val, hi⟩ ∈ L (⟨i.val, hi⟩ : Fin (k + 1)).castSucc := hc ⟨i.val, hi⟩
    rwa [show (⟨i.val, hi⟩ : Fin (k + 1)).castSucc = i from Fin.ext rfl] at hc'
  · simp only [hi, ↓reduceDIte]
    have hlast : i = Fin.last (k + 1) := Fin.ext (by simp; omega)
    rw [hlast]
    exact hxL

private lemma exists_two_respectsList_pathGraph_succ :
    ∀ (m : ℕ) {α : Type*} (L : Fin (m + 1) → Finset α),
      (∀ i : Fin (m + 1), 2 ≤ (L i).card) →
      ∃ c₁ c₂ : (pathGraph (m + 1)).Coloring α,
        c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L
  | 0, _, L, hL => by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by have := hL 0; omega : 1 < (L 0).card)
    refine ⟨Coloring.mk (fun _ ↦ a) fun {u v} huv ↦ ?_,
      Coloring.mk (fun _ ↦ b) fun {u v} huv ↦ ?_, ?_, ?_, ?_⟩
    · rw [pathGraph_adj] at huv; omega
    · rw [pathGraph_adj] at huv; omega
    · intro heq; exact hab (DFunLike.congr_fun heq 0)
    · intro i; rw [Fin.eq_zero i]; exact ha
    · intro i; rw [Fin.eq_zero i]; exact hb
  | k + 1, _, L, hL => by
    obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ :=
      exists_two_respectsList_pathGraph_succ k (fun i ↦ L i.castSucc) fun i ↦ hL i.castSucc
    obtain ⟨x₁, hx₁L, hx₁ne⟩ := exists_mem_ne_of_two_le (hL (Fin.last (k + 1))) (c₁ (Fin.last k))
    obtain ⟨x₂, hx₂L, hx₂ne⟩ := exists_mem_ne_of_two_le (hL (Fin.last (k + 1))) (c₂ (Fin.last k))
    refine ⟨extendPathColoring c₁ x₁ hx₁ne, extendPathColoring c₂ x₂ hx₂ne, ?_,
      extendPathColoring_respectsList hc₁ hx₁ne hx₁L,
      extendPathColoring_respectsList hc₂ hx₂ne hx₂L⟩
    intro heq
    apply hne
    ext i
    have hcongr := DFunLike.congr_fun heq i.castSucc
    have hi : i.castSucc.val < k + 1 := i.isLt
    change (if h : i.castSucc.val < k + 1 then c₁ ⟨i.castSucc.val, h⟩ else x₁) =
        (if h : i.castSucc.val < k + 1 then c₂ ⟨i.castSucc.val, h⟩ else x₂) at hcongr
    simp only [hi, ↓reduceDIte] at hcongr
    exact hcongr

/-- Any list assignment `L : Fin n → Finset α` (`1 ≤ n`) with `2 ≤ (L i).card` at every vertex
admits at least two distinct proper `L`-list colorings of `pathGraph n`. -/
theorem exists_two_respectsList_pathGraph {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (L : Fin n → Finset α) (hL : ∀ i : Fin n, 2 ≤ (L i).card) :
    ∃ c₁ c₂ : (pathGraph n).Coloring α,
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact exists_two_respectsList_pathGraph_succ m L hL

/-- Under the hypotheses of `PaperLib.SimpleGraph.exists_two_respectsList_pathGraph`, the set of
proper `L`-list colorings of `pathGraph n` has cardinality at least `2`. -/
theorem two_le_ncard_respectsList_pathGraph {n : ℕ} (hn : 1 ≤ n) {α : Type*}
    (L : Fin n → Finset α) (hL : ∀ i : Fin n, 2 ≤ (L i).card) :
    2 ≤ {c : (pathGraph n).Coloring α | c.RespectsList L}.ncard :=
  two_le_ncard_respectsList_of_exists (exists_two_respectsList_pathGraph hn L hL)

end PathGraph

/-! ### 3. Cycle Graphs -/

section CycleGraph

private lemma cycleGraph_adj_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).Adj v (v - 1) := by
  have h := TauCeti.cycleGraph_adj_add_one hn (v - 1)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma cycleGraph_adj_iff_succ_or_pred {n : ℕ} [NeZero n] {u v : Fin n}
    (h : (cycleGraph n).Adj u v) : v = u + 1 ∨ v = u - 1 := by
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (eq_sub_of_add_eq h2.symm)

private lemma cycleGraph_recolorVertex_of_available {n : ℕ} [NeZero n] {α : Type*}
    {L : Fin n → Finset α} {c : (cycleGraph n).Coloring α} (hc : c.RespectsList L)
    (i : Fin n) {a : α} (haL : a ∈ L i) (hai : a ≠ c i) (ham : a ≠ c (i - 1))
    (hap : a ≠ c (i + 1)) :
    ∃ c₁ c₂ : (cycleGraph n).Coloring α,
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  have ha_adj : ∀ u : Fin n, (cycleGraph n).Adj i u → c u ≠ a := by
    intro u hiu
    rcases cycleGraph_adj_iff_succ_or_pred hiu with rfl | rfl
    · exact hap.symm
    · exact ham.symm
  let c' := c.recolorVertex i a ha_adj
  refine ⟨c, c', fun heq ↦ ?_, hc, fun v ↦ ?_⟩
  · have hi := DFunLike.congr_fun heq i
    rw [c.recolorVertex_self] at hi
    exact hai hi.symm
  · by_cases hvi : v = i
    · subst hvi; rw [c.recolorVertex_self]; exact haL
    · rw [c.recolorVertex_of_ne i a ha_adj hvi]; exact hc v

private lemma cycleGraph_shift_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : Type*}
    {L : Fin n → Finset α} {c : (cycleGraph n).Coloring α} (hc : c.RespectsList L)
    (hshift : ∀ i : Fin n, c (i + 1) ∈ L i) :
    ∃ c₁ c₂ : (cycleGraph n).Coloring α,
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  let c' : (cycleGraph n).Coloring α :=
    Coloring.mk (fun i ↦ c (i + 1)) fun {u v} huv ↦ by
      apply c.valid
      rcases cycleGraph_adj_iff_succ_or_pred huv with rfl | rfl
      · exact TauCeti.cycleGraph_adj_add_one hn (u + 1)
      · rw [sub_add_cancel]
        exact (TauCeti.cycleGraph_adj_add_one hn u).symm
  refine ⟨c, c', fun heq ↦ ?_, hc, hshift⟩
  have h0 := DFunLike.congr_fun heq 0
  exact c.valid (by simpa using TauCeti.cycleGraph_adj_add_one hn 0) h0

private lemma cycleGraph_shift_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : Type*}
    {L : Fin n → Finset α} {c : (cycleGraph n).Coloring α} (hc : c.RespectsList L)
    (hshift : ∀ i : Fin n, c (i - 1) ∈ L i) :
    ∃ c₁ c₂ : (cycleGraph n).Coloring α,
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  let c' : (cycleGraph n).Coloring α :=
    Coloring.mk (fun i ↦ c (i - 1)) fun {u v} huv ↦ by
      apply c.valid
      rcases cycleGraph_adj_iff_succ_or_pred huv with rfl | rfl
      · rw [add_sub_cancel_right]
        exact (cycleGraph_adj_pred hn u).symm
      · exact cycleGraph_adj_pred hn (u - 1)
  refine ⟨c, c', fun heq ↦ ?_, hc, hshift⟩
  have h1 := DFunLike.congr_fun heq 1
  change c 1 = c (1 - 1) at h1
  rw [sub_self] at h1
  have hadj : (cycleGraph n).Adj (1 : Fin n) 0 := by
    simpa using cycleGraph_adj_pred hn 1
  exact c.valid hadj h1

private abbrev cycleStep {n : ℕ} [NeZero n] (k : Fin n) (t : ℕ) : Fin n :=
  (fun x : Fin n ↦ x + 1)^[t] k

private lemma cycleStep_succ {n : ℕ} [NeZero n] (k : Fin n) (t : ℕ) :
    cycleStep k (t + 1) = cycleStep k t + 1 :=
  Function.iterate_succ_apply' (fun x : Fin n ↦ x + 1) t k

private lemma cycleStep_eq_add_mod {n : ℕ} [NeZero n] (k : Fin n) (t : ℕ) :
    cycleStep k t = k + ⟨t % n, Nat.mod_lt t (NeZero.pos n)⟩ := by
  induction t with
  | zero =>
    simp only [cycleStep, Function.iterate_zero_apply, Nat.zero_mod]
    change k = k + 0
    rw [add_zero]
  | succ t ih =>
    rw [cycleStep_succ, ih, add_assoc]
    congr 1
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod]

private lemma cycleGraph_alternating_of_max_filter {n : ℕ} [NeZero n] {α : Type*}
    (c : (cycleGraph n).Coloring α) (k : Fin n) {m t₀ : ℕ}
    (hstep_eq : ∀ t : ℕ, t₀ < t → t < m → c (cycleStep k t - 1) = c (cycleStep k t + 1)) :
    ∀ d : ℕ, t₀ + d ≤ m →
      c (cycleStep k (m - d)) =
        if Even d then c (cycleStep k m) else c (cycleStep k (m - 1)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    rcases d with _ | _ | d'
    · simp
    · simp
    · have htwo := hstep_eq (m - (d' + 2) + 1) (by omega) (by omega)
      rw [cycleStep_succ, add_sub_cancel_right, ← cycleStep_succ, ← cycleStep_succ,
        show m - (d' + 2) + 1 + 1 = m - d' by omega] at htwo
      rw [show d' + 1 + 1 = d' + 2 from rfl, htwo, ih d' (by omega) (by omega)]
      simp [Nat.even_add_one]

private lemma cycleGraph_kempeComponent_segment_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : Type*}
    (c : (cycleGraph n).Coloring α) (k : Fin n) {t₀ m : ℕ} (ht₀ : t₀ < m)
    (hc_seg : ∀ t : ℕ, t₀ ≤ t → t ≤ m →
      c (cycleStep k t) = c (cycleStep k (m - 1)) ∨
        c (cycleStep k t) = c (cycleStep k m))
    (hr_not : c (cycleStep k t₀ - 1) ≠ c (cycleStep k (m - 1)) ∧
      c (cycleStep k t₀ - 1) ≠ c (cycleStep k m))
    (hj_not : c (cycleStep k m + 1) ≠ c (cycleStep k (m - 1)) ∧
      c (cycleStep k m + 1) ≠ c (cycleStep k m)) :
    c.kempeComponent (c (cycleStep k (m - 1))) (c (cycleStep k m)) (cycleStep k m) =
      {x : Fin n | ∃ t : ℕ, t₀ ≤ t ∧ t ≤ m ∧ x = cycleStep k t} := by
  let a₀ := c (cycleStep k (m - 1))
  let b₀ := c (cycleStep k m)
  let S : Set (Fin n) := {x : Fin n | ∃ t : ℕ, t₀ ≤ t ∧ t ≤ m ∧ x = cycleStep k t}
  have hcomp_sub : ∀ d : ℕ, t₀ + d ≤ m →
      cycleStep k (m - d) ∈ c.kempeComponent a₀ b₀ (cycleStep k m) := by
    intro d
    induction d with
    | zero => intro _; simp [a₀, b₀]
    | succ d' ih =>
      intro hd
      have hmem_next := ih (by omega)
      have hadj : (cycleGraph n).Adj (cycleStep k (m - d')) (cycleStep k (m - (d' + 1))) := by
        have hm1 : m - (d' + 1) + 1 = m - d' := by omega
        rw [← hm1, cycleStep_succ]
        exact (TauCeti.cycleGraph_adj_add_one hn _).symm
      exact c.kempeComponent_adj_mem hmem_next hadj
        (hc_seg (m - (d' + 1)) (by omega) (by omega))
  ext u
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨_, _, ⟨w⟩⟩ := Coloring.mem_kempeComponent_iff.mp hu
    have hwalk : ∀ {x y : {z : Fin n | c z = a₀ ∨ c z = b₀}},
        ((cycleGraph n).induce {z : Fin n | c z = a₀ ∨ c z = b₀}).Walk x y →
        x.1 ∈ S → y.1 ∈ S := by
      intro x y q
      induction q with
      | nil => exact id
      | @cons x' z' _ hxz _ ihq =>
        intro hxS
        apply ihq
        obtain ⟨t, ht1, ht2, hx_eq⟩ := hxS
        rcases cycleGraph_adj_iff_succ_or_pred hxz with hz_eq | hz_eq
        · change z'.1 = x'.1 + 1 at hz_eq
          by_cases htm : t < m
          · exact ⟨t + 1, by omega, by omega, by rw [hz_eq, hx_eq, cycleStep_succ]⟩
          · have hteq : t = m := by omega
            rw [hteq] at hx_eq
            have hzj : z'.1 = cycleStep k m + 1 := by rw [hz_eq, hx_eq]
            have hz2 := z'.2
            rw [hzj] at hz2
            exact (hz2.elim hj_not.1 hj_not.2).elim
        · change z'.1 = x'.1 - 1 at hz_eq
          by_cases htt : t₀ < t
          · refine ⟨t - 1, by omega, by omega, ?_⟩
            rw [hz_eq, hx_eq]
            conv_lhs => rw [show t = t - 1 + 1 by omega, cycleStep_succ]
            exact add_sub_cancel_right (cycleStep k (t - 1)) 1
          · have hteq : t = t₀ := by omega
            rw [hteq] at hx_eq
            have hzr : z'.1 = cycleStep k t₀ - 1 := by rw [hz_eq, hx_eq]
            have hz2 := z'.2
            rw [hzr] at hz2
            exact (hz2.elim hr_not.1 hr_not.2).elim
    exact hwalk w ⟨m, ht₀.le, le_rfl, rfl⟩
  · rintro ⟨t, ht1, ht2, rfl⟩
    have h := hcomp_sub (m - t) (by omega)
    rwa [show m - (m - t) = t by omega] at h

private lemma cycleGraph_kempeSwap_segment {n : ℕ} [NeZero n] (hn : 3 ≤ n) {α : Type*}
    {L : Fin n → Finset α} {c : (cycleGraph n).Coloring α} (hc : c.RespectsList L)
    (hor : ∀ i : Fin n, c (i - 1) ∈ L i ∨ c (i + 1) ∈ L i)
    {k : Fin n} (hk_not : c (k - 1) ∉ L k) {i₀ : Fin n} (hi₀_not : c (i₀ + 1) ∉ L i₀) :
    ∃ c₁ c₂ : (cycleGraph n).Coloring α,
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  classical
  have hk_succ : c (k + 1) ∈ L k := (hor k).resolve_left hk_not
  have hk_ne : c (k - 1) ≠ c (k + 1) := fun h ↦ hk_not (h ▸ hk_succ)
  have hm_ex : ∃ m : ℕ, 0 < m ∧ c (cycleStep k m + 1) ∉ L (cycleStep k m) := by
    let m₀ : ℕ := (i₀ - k).val
    have hm₀_eq : cycleStep k m₀ = i₀ := by
      rw [cycleStep_eq_add_mod]
      have hcast : (⟨m₀ % n, Nat.mod_lt m₀ (NeZero.pos n)⟩ : Fin n) = i₀ - k :=
        Fin.ext (by simp [m₀, Nat.mod_eq_of_lt (i₀ - k).isLt])
      rw [hcast, add_sub_cancel]
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      rw [hm0] at hm₀_eq
      change k = i₀ at hm₀_eq
      rw [hm₀_eq] at hk_succ
      exact hi₀_not hk_succ
    exact ⟨m₀, hm₀_pos, hm₀_eq ▸ hi₀_not⟩
  let m := Nat.find hm_ex
  have hm_spec := Nat.find_spec hm_ex
  have hm_pos : 0 < m := hm_spec.1
  let j : Fin n := cycleStep k m
  let i : Fin n := cycleStep k (m - 1)
  have hij : i + 1 = j := by
    dsimp [i, j]; rw [← cycleStep_succ, show m - 1 + 1 = m by omega]
  have hji : j - 1 = i := (eq_sub_of_add_eq hij).symm
  have hj_pred : c i ∈ L j := by rw [← hji]; exact (hor j).resolve_right hm_spec.2
  have hj_ne : c (j + 1) ≠ c i := fun h ↦ hm_spec.2 (h ▸ hj_pred)
  have ht_succ : ∀ t : ℕ, t < m → c (cycleStep k t + 1) ∈ L (cycleStep k t) := by
    intro t ht
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · exact hk_succ
    · by_contra hnot
      exact Nat.find_min hm_ex ht ⟨ht_pos, hnot⟩
  let T : Finset ℕ := (Finset.range m).filter
    fun t ↦ c (cycleStep k t - 1) ≠ c (cycleStep k t + 1)
  have hT_ne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_pos, hk_ne⟩⟩
  let t₀ := T.max' hT_ne
  have ht₀_mem := Finset.mem_filter.mp (Finset.max'_mem T hT_ne)
  have ht₀_lt : t₀ < m := Finset.mem_range.mp ht₀_mem.1
  let r : Fin n := cycleStep k t₀
  have hstep_eq : ∀ t : ℕ, t₀ < t → t < m →
      c (cycleStep k t - 1) = c (cycleStep k t + 1) := by
    intro t ht1 ht2
    by_contra hne
    have := Finset.le_max' T t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hne⟩)
    omega
  have halt := cycleGraph_alternating_of_max_filter c k hstep_eq
  have hc_seg : ∀ t : ℕ, t₀ ≤ t → t ≤ m → c (cycleStep k t) = c i ∨ c (cycleStep k t) = c j := by
    intro t ht1 ht2
    have h := halt (m - t) (by omega)
    rw [show m - (m - t) = t by omega] at h
    split_ifs at h with he
    · exact Or.inr h
    · exact Or.inl h
  have hswap_seg : ∀ t : ℕ, t₀ ≤ t → t < m →
      Equiv.swap (c i) (c j) (c (cycleStep k t)) = c (cycleStep k (t + 1)) := by
    intro t ht1 ht2
    have h1 := halt (m - t) (by omega)
    have h2 := halt (m - (t + 1)) (by omega)
    rw [show m - (m - t) = t by omega] at h1
    rw [show m - (m - (t + 1)) = t + 1 by omega] at h2
    have hdiff : m - t = (m - (t + 1)) + 1 := by omega
    by_cases he : Even (m - t)
    · have ho : ¬ Even (m - (t + 1)) := by rw [hdiff, Nat.even_add_one] at he; simpa using he
      simp only [he, ↓reduceIte] at h1; simp only [ho, ↓reduceIte] at h2
      rw [h1, h2, Equiv.swap_apply_right]
    · have ho : Even (m - (t + 1)) := by rw [hdiff, Nat.even_add_one] at he; simpa using he
      simp only [he, ↓reduceIte] at h1; simp only [ho, ↓reduceIte] at h2
      rw [h1, h2, Equiv.swap_apply_left]
  have hr_colors : (c r = c i ∧ c (r + 1) = c j) ∨ (c r = c j ∧ c (r + 1) = c i) := by
    have hr_mem := hc_seg t₀ le_rfl ht₀_lt.le
    have hsw := hswap_seg t₀ le_rfl ht₀_lt
    rw [cycleStep_succ k t₀] at hsw
    rcases hr_mem with hri | hrj
    · left; refine ⟨hri, ?_⟩; rw [← hsw, hri, Equiv.swap_apply_left]
    · right; refine ⟨hrj, ?_⟩; rw [← hsw, hrj, Equiv.swap_apply_right]
  have hr_not_ij : c (r - 1) ≠ c i ∧ c (r - 1) ≠ c j := by
    have hrr : c (r - 1) ≠ c r := (c.valid (cycleGraph_adj_pred hn r)).symm
    rcases hr_colors with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hrr, h2 ▸ ht₀_mem.2⟩
    · exact ⟨h2 ▸ ht₀_mem.2, h1 ▸ hrr⟩
  have hj_not_ij : c (j + 1) ≠ c i ∧ c (j + 1) ≠ c j :=
    ⟨hj_ne, (c.valid (TauCeti.cycleGraph_adj_add_one hn j)).symm⟩
  have hcomp_eq := cycleGraph_kempeComponent_segment_eq hn c k ht₀_lt hc_seg hr_not_ij hj_not_ij
  have hj_mem : j ∈ c.kempeComponent (c i) (c j) j :=
    Coloring.mem_kempeComponent_self_iff.mpr (Or.inr rfl)
  have hvalid : (cycleGraph n).IsListValidKempeSwap L c (c i) (c j) j := by
    rw [isListValidKempeSwap_iff_forall_mem_kempeComponent hc]
    intro u hu
    rw [hcomp_eq] at hu
    obtain ⟨t, ht1, ht2, rfl⟩ := hu
    by_cases htm : t < m
    · have hsw := hswap_seg t ht1 htm
      have hsucc := ht_succ t htm
      rw [cycleStep_succ] at hsw
      refine ⟨fun hci ↦ ?_, fun hcj ↦ ?_⟩
      · rw [hci, Equiv.swap_apply_left] at hsw; rw [hsw]; exact hsucc
      · rw [hcj, Equiv.swap_apply_right] at hsw; rw [hsw]; exact hsucc
    · have hteq : t = m := by omega
      subst hteq
      have hij_ne : c i ≠ c j := c.valid (by rw [← hij]; exact TauCeti.cycleGraph_adj_add_one hn i)
      exact ⟨fun h ↦ absurd h hij_ne.symm, fun _ ↦ hj_pred⟩
  refine ⟨c, c.kempeSwap (c i) (c j) j, fun heq ↦ ?_, hc, hvalid⟩
  have h0 := DFunLike.congr_fun heq j
  rw [c.kempeSwap_apply_of_mem_right hj_mem rfl] at h0
  exact (c.valid (by rw [← hij]; exact TauCeti.cycleGraph_adj_add_one hn i)).symm h0

/-- Any `L`-list-colorable cycle graph `cycleGraph n` (`3 ≤ n`) with `2 ≤ (L i).card` and
`L i ⊆ s` (`s.card ≤ 3`) admits at least two distinct proper `L`-list colorings. -/
theorem exists_two_respectsList_cycleGraph {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    {s : Finset α} (hs : s.card ≤ 3) (L : Fin n → Finset α)
    (hL_card : ∀ i : Fin n, 2 ≤ (L i).card) (hL_sub : ∀ i : Fin n, L i ⊆ s)
    (hex : (cycleGraph n).HasListColoring L) :
    ∃ c₁ c₂ : (cycleGraph n).Coloring α,
      c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨c, hc⟩ := hasListColoring_iff_exists_respectsList.mp hex
  rcases Nat.lt_or_eq_of_le hs with hs2 | _
  · have hc01 : c 0 ≠ c 1 := c.valid (by simpa using TauCeti.cycleGraph_adj_add_one hn 0)
    have hsub01 : ({c 0, c 1} : Finset α) ⊆ s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hL_sub 0 (hc 0)
      · rw [Finset.mem_singleton.mp hx1]
        exact hL_sub 1 (hc 1)
    have hs_eq : ({c 0, c 1} : Finset α) = s :=
      Finset.eq_of_subset_of_card_le hsub01 (by rw [Finset.card_pair hc01]; omega)
    let c' := c.swapColors (c 0) (c 1)
    refine ⟨c, c', fun heq ↦ ?_, hc, fun i ↦ ?_⟩
    · have h0 := DFunLike.congr_fun heq 0
      simp only [c', Coloring.swapColors_apply, Equiv.swap_apply_left] at h0
      exact hc01 h0
    · have hLi : L i = s := Finset.eq_of_subset_of_card_le (hL_sub i) (by have := hL_card i; omega)
      rw [hLi, ← hs_eq]
      have hci : c i ∈ ({c 0, c 1} : Finset α) := by
        rw [hs_eq]; exact hL_sub i (hc i)
      rcases Finset.mem_insert.mp hci with h0 | h1
      · simp [c', h0]
      · simp [c', Finset.mem_singleton.mp h1]
  · by_cases h1 : ∃ i : Fin n, ∃ a ∈ L i, a ≠ c i ∧ a ≠ c (i - 1) ∧ a ≠ c (i + 1)
    · obtain ⟨i, a, haL, hai, ham, hap⟩ := h1
      exact cycleGraph_recolorVertex_of_available hc i haL hai ham hap
    · push Not at h1
      have hor : ∀ i : Fin n, c (i - 1) ∈ L i ∨ c (i + 1) ∈ L i := by
        intro i
        obtain ⟨a, haL, hai⟩ := exists_mem_ne_of_two_le (hL_card i) (c i)
        by_cases ham : a = c (i - 1)
        · exact Or.inl (ham ▸ haL)
        · exact Or.inr ((h1 i a haL hai ham) ▸ haL)
      by_cases h2 : ∀ i : Fin n, c (i + 1) ∈ L i
      · exact cycleGraph_shift_succ hn hc h2
      · by_cases h3 : ∀ i : Fin n, c (i - 1) ∈ L i
        · exact cycleGraph_shift_pred hn hc h3
        · push Not at h2 h3
          obtain ⟨i₀, hi₀⟩ := h2
          obtain ⟨k, hk⟩ := h3
          exact cycleGraph_kempeSwap_segment hn hc hor hk hi₀

/-- Under the hypotheses of `PaperLib.SimpleGraph.exists_two_respectsList_cycleGraph`, the set of
proper `L`-list colorings of `cycleGraph n` has cardinality at least `2`. -/
theorem two_le_ncard_respectsList_cycleGraph {n : ℕ} (hn : 3 ≤ n) {α : Type*}
    {s : Finset α} (hs : s.card ≤ 3) (L : Fin n → Finset α)
    (hL_card : ∀ i : Fin n, 2 ≤ (L i).card) (hL_sub : ∀ i : Fin n, L i ⊆ s)
    (hex : (cycleGraph n).HasListColoring L) :
    2 ≤ {c : (cycleGraph n).Coloring α | c.RespectsList L}.ncard :=
  two_le_ncard_respectsList_of_exists
    (exists_two_respectsList_cycleGraph hn hs L hL_card hL_sub hex)

end CycleGraph

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `PaperLib.SimpleGraph.exists_two_respectsList_pathGraph`
on `pathGraph 3`. -/
theorem exists_two_respectsList_pathGraph_three :
    ∃ (L : Fin 3 → Finset (Fin 3)) (c₁ c₂ : (pathGraph 3).Coloring (Fin 3)),
      (∀ i : Fin 3, 2 ≤ (L i).card) ∧
        c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  let L : Fin 3 → Finset (Fin 3) := fun i ↦
    if i = 0 then {0, 1} else if i = 1 then {1, 2} else {0, 2}
  have hL : ∀ i : Fin 3, 2 ≤ (L i).card := fun i ↦ by fin_cases i <;> decide
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := exists_two_respectsList_pathGraph (by decide : 1 ≤ 3) L hL
  exact ⟨L, c₁, c₂, hL, hne, hc₁, hc₂⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.SimpleGraph.two_le_ncard_respectsList_pathGraph`
on `pathGraph 3`. -/
theorem two_le_ncard_respectsList_pathGraph_three :
    ∃ L : Fin 3 → Finset (Fin 3),
      (∀ i : Fin 3, 2 ≤ (L i).card) ∧
        2 ≤ {c : (pathGraph 3).Coloring (Fin 3) | c.RespectsList L}.ncard := by
  let L : Fin 3 → Finset (Fin 3) := fun i ↦
    if i = 0 then {0, 1} else if i = 1 then {1, 2} else {0, 2}
  have hL : ∀ i : Fin 3, 2 ≤ (L i).card := fun i ↦ by fin_cases i <;> decide
  exact ⟨L, hL, two_le_ncard_respectsList_pathGraph (by decide : 1 ≤ 3) L hL⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.SimpleGraph.exists_two_respectsList_cycleGraph`
on `cycleGraph 3`. -/
theorem exists_two_respectsList_cycleGraph_three :
    ∃ (L : Fin 3 → Finset (Fin 3)) (c₁ c₂ : (cycleGraph 3).Coloring (Fin 3)),
      (∀ i : Fin 3, 2 ≤ (L i).card) ∧
        c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  let L : Fin 3 → Finset (Fin 3) := fun i ↦
    if i = 0 then {0, 1} else if i = 1 then {1, 2} else {0, 2}
  have hL_card : ∀ i : Fin 3, 2 ≤ (L i).card := fun i ↦ by fin_cases i <;> decide
  have hex : (cycleGraph 3).HasListColoring L := by
    refine hasListColoring_iff_exists_respectsList.mpr ⟨Coloring.mk id ?_, ?_⟩
    · intro u v huv heq
      rw [cycleGraph_three_eq_top] at huv
      exact huv heq
    · intro i; fin_cases i <;> decide
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := exists_two_respectsList_cycleGraph
    (by decide : 3 ≤ 3) (by decide : (Finset.univ : Finset (Fin 3)).card ≤ 3)
    L hL_card (fun _ ↦ Finset.subset_univ _) hex
  exact ⟨L, c₁, c₂, hL_card, hne, hc₁, hc₂⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.SimpleGraph.two_le_ncard_respectsList_cycleGraph`
on `cycleGraph 3`. -/
theorem two_le_ncard_respectsList_cycleGraph_three :
    ∃ L : Fin 3 → Finset (Fin 3),
      (∀ i : Fin 3, 2 ≤ (L i).card) ∧
        2 ≤ {c : (cycleGraph 3).Coloring (Fin 3) | c.RespectsList L}.ncard := by
  let L : Fin 3 → Finset (Fin 3) := fun i ↦
    if i = 0 then {0, 1} else if i = 1 then {1, 2} else {0, 2}
  have hL_card : ∀ i : Fin 3, 2 ≤ (L i).card := fun i ↦ by fin_cases i <;> decide
  have hex : (cycleGraph 3).HasListColoring L := by
    refine hasListColoring_iff_exists_respectsList.mpr ⟨Coloring.mk id ?_, ?_⟩
    · intro u v huv heq
      rw [cycleGraph_three_eq_top] at huv
      exact huv heq
    · intro i; fin_cases i <;> decide
  exact ⟨L, hL_card, two_le_ncard_respectsList_cycleGraph
    (by decide : 3 ≤ 3) (by decide : (Finset.univ : Finset (Fin 3)).card ≤ 3)
    L hL_card (fun _ ↦ Finset.subset_univ _) hex⟩

/-- Positive `[Nontrivial]` witness for `PaperLib.SimpleGraph.exists_two_respectsList_cycleGraph`
on `cycleGraph 4`. -/
theorem exists_two_respectsList_cycleGraph_four :
    ∃ (L : Fin 4 → Finset (Fin 3)) (c₁ c₂ : (cycleGraph 4).Coloring (Fin 3)),
      (∀ i : Fin 4, 2 ≤ (L i).card) ∧
        c₁ ≠ c₂ ∧ c₁.RespectsList L ∧ c₂.RespectsList L := by
  let L : Fin 4 → Finset (Fin 3) := fun i ↦
    if i = 0 then {0, 1} else if i = 1 then {1, 2} else if i = 2 then {2, 1} else {1, 0}
  have hL_card : ∀ i : Fin 4, 2 ≤ (L i).card := fun i ↦ by fin_cases i <;> decide
  let f₀ : Fin 4 → Fin 3 := fun i ↦ if i = 0 then 0 else if i = 2 then 2 else 1
  have hf₀_adj : ∀ {u v : Fin 4}, (cycleGraph 4).Adj u v → f₀ u ≠ f₀ v := by
    intro u v huv
    dsimp only [f₀]
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  have hex : (cycleGraph 4).HasListColoring L :=
    hasListColoring_iff_exists_respectsList.mpr
      ⟨Coloring.mk f₀ hf₀_adj, fun i ↦ by change f₀ i ∈ L i; fin_cases i <;> simp [L, f₀]⟩
  obtain ⟨c₁, c₂, hne, hc₁, hc₂⟩ := exists_two_respectsList_cycleGraph
    (by decide : 3 ≤ 4) (by decide : (Finset.univ : Finset (Fin 3)).card ≤ 3)
    L hL_card (fun _ ↦ Finset.subset_univ _) hex
  exact ⟨L, c₁, c₂, hL_card, hne, hc₁, hc₂⟩

/-- Negative `[Nontrivial]` sharpness witness: on `pathGraph 3` with singleton lists
`L i = {i}`, every `L`-list coloring equals `Coloring.mk id`, so there are fewer than `2`
list colorings (`2 ≤ (L i).card` cannot be relaxed to `1 ≤ (L i).card`). -/
theorem not_two_le_ncard_respectsList_pathGraph_singleton :
    ¬ (2 ≤ {c : (pathGraph 3).Coloring (Fin 3) | c.RespectsList (fun i ↦ {i})}.ncard) := by
  intro hle
  have hsub : {c : (pathGraph 3).Coloring (Fin 3) | c.RespectsList (fun i ↦ {i})}.Subsingleton :=
    fun c₁ hc₁ c₂ hc₂ ↦ DFunLike.ext c₁ c₂ fun i ↦
      (Finset.mem_singleton.mp (hc₁ i)).trans (Finset.mem_singleton.mp (hc₂ i)).symm
  have hle1 : {c : (pathGraph 3).Coloring (Fin 3) | c.RespectsList (fun i ↦ {i})}.ncard ≤ 1 :=
    (Set.ncard_le_one hsub.finite).mpr hsub
  omega

/-- Negative `[Nontrivial]` sharpness witness: `cycleGraph 3` admits no `L`-list coloring when
every vertex receives the constant `2`-element list `{0, 1}`, showing that the `HasListColoring`
hypothesis in `PaperLib.SimpleGraph.exists_two_respectsList_cycleGraph` is essential. -/
theorem not_hasListColoring_cycleGraph_three_two_colors :
    ¬ (cycleGraph 3).HasListColoring (fun _ : Fin 3 ↦ (Finset.univ : Finset (Fin 2))) := by
  rintro ⟨c, -⟩
  have h01 : (c 0).val ≠ (c 1).val :=
    Fin.val_injective.ne (c.valid (by decide : (cycleGraph 3).Adj 0 1))
  have h02 : (c 0).val ≠ (c 2).val :=
    Fin.val_injective.ne (c.valid (by decide : (cycleGraph 3).Adj 0 2))
  have h12 : (c 1).val ≠ (c 2).val :=
    Fin.val_injective.ne (c.valid (by decide : (cycleGraph 3).Adj 1 2))
  omega

end Witnesses

end PaperLib.SimpleGraph
