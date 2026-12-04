module

public import PaperLib.Combinatorics.Quiver.PeriodicGraph.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic

/-!
# Walk Chains, Walkability, Walk Decomposition, Unique Path Lifting, and Witnesses

This module develops integral `1`-chains of directed walks `PaperLib.Quiver.Path.chain`,
walkability of path–cycle pairs `PaperLib.Quiver.Path.IsWalkable`, and the three-part
walk-decomposition and lifting theorem:
1. `PaperLib.Quiver.Path.exists_isWalkable_chain_eq`: decomposition of any directed walk into a
   vertex-simple path and a list of vertex-simple cycles with matching `1`-chain and vertex
   support.
2. `PaperLib.Quiver.Path.isWalkable_iff_exists_perm`: permutation attachment characterization of
   `PaperLib.Quiver.Path.IsWalkable`.
3. `PaperLib.Quiver.IsPeriodic.existsUnique_path_lift`: unique path lifting along
   `PaperLib.Quiver.quotientPrefunctor` from any basepoint lifting the source vertex.

It also provides concrete `[Nontrivial]` periodic graph witnesses of lattice rank `1`
(`PaperLib.Quiver.TwoOrbitVertex`) and lattice rank `0` (`PaperLib.Quiver.PeriodicZModTwo`).

## Main declarations

* `PaperLib.Quiver.Path.chain`, `PaperLib.Quiver.Path.chain_eq_symmPathChain`,
  `PaperLib.Quiver.Path.chain_comp`, `PaperLib.Quiver.Path.chain_mapPath`,
  `PaperLib.Quiver.Path.chain_mem_cycleSpace`, `PaperLib.Quiver.Path.posWeight_eq_sum_chain`,
  `PaperLib.Quiver.Path.length_eq_sum_chain`.
* `PaperLib.Quiver.Path.IsWalkable`, `PaperLib.Quiver.Path.exists_isWalkable_chain_eq`,
  `PaperLib.Quiver.Path.isWalkable_iff_exists_perm`.
* `PaperLib.Quiver.IsPeriodic.liftPath`, `PaperLib.Quiver.IsPeriodic.existsUnique_path_lift`.
* `PaperLib.Quiver.TwoOrbitVertex`, `PaperLib.Quiver.twoOrbitWeight`,
  `PaperLib.Quiver.PeriodicZModTwo`, `PaperLib.Quiver.periodicZModTwoWeight`.

## References

* T. Sunada, *Topological Crystallography*, Springer, Tokyo, 2012.
  DOI: 10.1007/978-4-431-54177-6.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998.
  DOI: 10.1007/978-1-4612-0619-4.
* M. Kotani and T. Sunada, *Albanese maps and off diagonal long time asymptotics for the heat
  kernel*, Comm. Math. Phys. (2000). DOI: 10.1007/s002200050033.
* J. L. Gross, *Voltage graphs*, Discrete Math. 9 (1974), 239–246.
  DOI: 10.1016/0012-365x(74)90006-5.
* C. Godsil, *Periodic graphs*, Electron. J. Combin. 18 (2011), P23.
  DOI: 10.37236/510.
-/

public section

universe uL u v u₁ v₁ u₂ v₂

/-! ### 1. Directed walk chains and weight/length summation formulas -/

namespace PaperLib.Quiver.Path

open _root_.Quiver _root_.Quiver.Path

section Chain

variable {V : Type u} [Quiver.{v} V]

/-- The integral `1`-chain `(Total V →₀ ℤ)` of a directed walk `p : Quiver.Path a b`. -/
@[expose] noncomputable def chain {a : V} :
    ∀ {b : V}, _root_.Quiver.Path a b → (Total V →₀ ℤ)
  | _, .nil => 0
  | _, .cons p e => chain p + Finsupp.single ⟨_, _, e⟩ 1

/-- Defining equation for `PaperLib.Quiver.Path.chain`. -/
lemma chain_def {a b : V} (p : _root_.Quiver.Path a b) :
    chain p = match p with
      | .nil => 0
      | .cons q e => chain q + Finsupp.single ⟨_, _, e⟩ 1 := by
  cases p <;> rfl

/-- The stationary walk has zero `chain`. -/
@[simp, grind =] theorem chain_nil (a : V) :
    chain (_root_.Quiver.Path.nil : _root_.Quiver.Path a a) = 0 := rfl

/-- Extending a walk by an arrow adds `Finsupp.single ⟨b, c, e⟩ 1` to `chain`. -/
@[simp, grind =] theorem chain_cons {a b c : V} (p : _root_.Quiver.Path a b) (e : b ⟶ c) :
    chain (p.cons e) = chain p + Finsupp.single ⟨b, c, e⟩ 1 := rfl

/-- Single-arrow walk value of `PaperLib.Quiver.Path.chain`. -/
@[simp] theorem chain_toPath {a b : V} (e : a ⟶ b) :
    chain e.toPath = Finsupp.single ⟨a, b, e⟩ 1 := by
  simp [Hom.toPath]

/-- Casting a walk along endpoint equalities preserves `chain`. -/
@[simp] theorem chain_cast {a a' b b' : V} (ha : a = a') (hb : b = b')
    (p : _root_.Quiver.Path a b) :
    chain (p.cast ha hb) = chain p := by
  subst ha hb; rfl

/-- `PaperLib.Quiver.Path.chain` agrees with `Quiver.symmPathChain` of its forward image in
`Quiver.Symmetrify V`. -/
theorem chain_eq_symmPathChain {a b : V} (p : _root_.Quiver.Path a b) :
    chain p = symmPathChain (Symmetrify.of.mapPath p) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [chain_cons, ih, _root_.Prefunctor.mapPath_cons, symmPathChain_cons, symmHomChain_inl]

/-- Concatenating directed walks adds their `chain`s. -/
@[simp, grind =] theorem chain_comp {a b c : V} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) :
    chain (p.comp q) = chain p + chain q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [_root_.Quiver.Path.comp_cons, chain_cons, chain_cons, ih, add_assoc]

/-- Pushing a directed walk along a prefunctor `F : V ⥤q W` commutes with `chain` via
`Prefunctor.mapChain`. -/
@[simp] theorem chain_mapPath {W : Type u₂} [Quiver.{v₂} W] (F : V ⥤q W)
    {a b : V} (p : _root_.Quiver.Path a b) :
    chain (F.mapPath p) = F.mapChain (chain p) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [_root_.Prefunctor.mapPath_cons, chain_cons, chain_cons, ih, map_add,
      _root_.Prefunctor.mapChain_single]
    rfl

/-- Telescoping boundary formula for `PaperLib.Quiver.Path.chain`. -/
@[simp] theorem boundaryMap_chain {a b : V} (p : _root_.Quiver.Path a b) :
    boundaryMap V (chain p) = Finsupp.single b 1 - Finsupp.single a 1 := by
  rw [chain_eq_symmPathChain, boundaryMap_symmPathChain]; rfl

/-- Every closed directed walk defines a cycle in `Quiver.cycleSpace V`. -/
theorem chain_mem_cycleSpace {a : V} (p : _root_.Quiver.Path a a) : chain p ∈ cycleSpace V := by
  rw [chain_eq_symmPathChain]
  exact symmPathChain_mem_cycleSpace (Symmetrify.of.mapPath p)

/-- Every arrow multiplicity in `chain p` is nonnegative. -/
theorem chain_nonneg {a b : V} (p : _root_.Quiver.Path a b) (e : Total V) :
    0 ≤ chain p e := by
  classical
  induction p with
  | nil => simp
  | cons p f ih =>
    rw [chain_cons, Finsupp.add_apply]
    refine add_nonneg ih ?_
    rw [Finsupp.single_apply]
    split_ifs <;> decide

/-- Because arrow multiplicities are nonnegative, `e` lies in `(chain (p.cons f)).support` iff it
lies in `(chain p).support` or equals `⟨b, c, f⟩`. -/
theorem mem_support_chain_cons {a b c : V} (p : _root_.Quiver.Path a b) (f : b ⟶ c) (e : Total V) :
    e ∈ (chain (p.cons f)).support ↔ e ∈ (chain p).support ∨ e = ⟨b, c, f⟩ := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, chain_cons, Finsupp.add_apply]
  have hp : 0 ≤ chain p e := chain_nonneg p e
  have hf : 0 ≤ (Finsupp.single (⟨b, c, f⟩ : Total V) (1 : ℤ)) e := by
    rw [Finsupp.single_apply]; split_ifs <;> decide
  constructor
  · intro h
    by_cases h1 : chain p e = 0
    · rw [h1, zero_add] at h
      right
      by_contra hne
      exact h (Finsupp.single_eq_of_ne hne)
    · exact Or.inl h1
  · rintro (h | rfl)
    · omega
    · rw [Finsupp.single_eq_same]; omega

/-- An arrow `e` lies in `(chain (p.comp q)).support` iff it lies in `(chain p).support` or
`(chain q).support`. -/
theorem mem_support_chain_comp {a b c : V} (p : _root_.Quiver.Path a b)
    (q : _root_.Quiver.Path b c) (e : Total V) :
    e ∈ (chain (p.comp q)).support ↔ e ∈ (chain p).support ∨ e ∈ (chain q).support := by
  induction q with
  | nil => simp
  | cons q f ih =>
    rw [_root_.Quiver.Path.comp_cons, mem_support_chain_cons, mem_support_chain_cons, ih, or_assoc]

/-- Every arrow in `(chain p).support` has its source vertex in `p.vertices`. -/
theorem left_mem_vertices_of_mem_support_chain {a b : V} {p : _root_.Quiver.Path a b}
    {e : Total V} (he : e ∈ (chain p).support) : e.left ∈ p.vertices := by
  induction p with
  | nil => simp at he
  | cons p f ih =>
    rw [mem_support_chain_cons] at he
    rw [mem_vertices_cons]
    rcases he with hp | rfl
    · exact Or.inl (ih hp)
    · exact Or.inl (end_mem_vertices p)

/-- Every arrow in `(chain p).support` has its target vertex in `p.vertices`. -/
theorem right_mem_vertices_of_mem_support_chain {a b : V} {p : _root_.Quiver.Path a b}
    {e : Total V} (he : e ∈ (chain p).support) : e.right ∈ p.vertices := by
  induction p with
  | nil => simp at he
  | cons p f ih =>
    rw [mem_support_chain_cons] at he
    rw [mem_vertices_cons]
    rcases he with hp | rfl
    · exact Or.inl (ih hp)
    · exact Or.inr rfl

/-- Along any positive-length walk, every visited vertex is an endpoint of some arrow in
`(chain p).support`. -/
theorem exists_mem_support_chain_of_length_pos {a b : V} {p : _root_.Quiver.Path a b}
    (hp : 0 < p.length) {v : V} (hv : v ∈ p.vertices) :
    ∃ e ∈ (chain p).support, e.left = v ∨ e.right = v := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | @cons x y p f ih =>
    rw [mem_vertices_cons] at hv
    rcases hv with hpv | rfl
    · by_cases hlen : 0 < p.length
      · obtain ⟨e, he, hend⟩ := ih hlen hpv
        exact ⟨e, (mem_support_chain_cons p f e).mpr (Or.inl he), hend⟩
      · have hp0 : p.length = 0 := Nat.eq_zero_of_not_pos hlen
        obtain rfl : x = a := (p.eq_of_length_zero hp0).symm
        obtain rfl : p = _root_.Quiver.Path.nil := p.eq_nil_of_length_zero hp0
        rw [_root_.Quiver.Path.vertices_nil, List.mem_singleton] at hpv
        subst hpv
        exact ⟨⟨_, _, f⟩,
          (mem_support_chain_cons _root_.Quiver.Path.nil f _).mpr (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨⟨_, _, f⟩, (mem_support_chain_cons p f _).mpr (Or.inr rfl), Or.inr rfl⟩

/-- Every positive-length walk has nonempty `(chain p).support`. -/
theorem support_chain_nonempty_of_length_pos {a b : V} {p : _root_.Quiver.Path a b}
    (hp : 0 < p.length) : (chain p).support.Nonempty := by
  obtain ⟨e, he, _⟩ := exists_mem_support_chain_of_length_pos hp (start_mem_vertices p)
  exact ⟨e, he⟩

/-- Weighted path sum via `chain`: `(posWeight w p : ℤ) = ∑ e, chain p e * w e`. -/
theorem posWeight_eq_sum_chain (w : PaperLib.Quiver.PosWeight V) {a b : V}
    (p : _root_.Quiver.Path a b) :
    (posWeight w p : ℤ) = (chain p).sum fun e c ↦ c * (w e.hom : ℤ) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [posWeight_cons, Nat.cast_add, ih, chain_cons,
      Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring),
      Finsupp.sum_single_index (by ring), one_mul]

/-- Path length via `chain`: `(p.length : ℤ) = ∑ e, chain p e`. -/
theorem length_eq_sum_chain {a b : V} (p : _root_.Quiver.Path a b) :
    (p.length : ℤ) = (chain p).sum fun _ c ↦ c := by
  rw [chain_eq_symmPathChain]
  exact (sum_symmPathChain_mapPath_symmetrifyOf p).symm

end Chain

/-! ### 2. Walkability and the walk decomposition theorems -/

section WalkDecomp

variable {V : Type u} [Quiver.{v} V]

/-- A pair `(q₀, C)` consisting of a walk `q₀ : Quiver.Path a b` and a list of based closed walks
`C` is *walkable* if `q₀` visits no vertex twice, every member of `C` is a vertex-simple cycle, and
`chain q₀ + ∑ c ∈ C, chain c.2` is realized as `chain q'` for some walk
`q' : Quiver.Path a b`. -/
@[expose] def IsWalkable {a b : V} (q₀ : _root_.Quiver.Path a b)
    (C : List (Σ v : V, _root_.Quiver.Path v v)) : Prop :=
  q₀.vertices.Nodup ∧ (∀ c ∈ C, c.2.IsCycle) ∧
    ∃ q' : _root_.Quiver.Path a b, chain q' = chain q₀ + (C.map (fun c ↦ chain c.2)).sum

/-- Defining equation for `PaperLib.Quiver.Path.IsWalkable`. -/
lemma isWalkable_def {a b : V} (q₀ : _root_.Quiver.Path a b)
    (C : List (Σ v : V, _root_.Quiver.Path v v)) :
    IsWalkable q₀ C =
      (q₀.vertices.Nodup ∧ (∀ c ∈ C, c.2.IsCycle) ∧
        ∃ q' : _root_.Quiver.Path a b, chain q' = chain q₀ + (C.map (fun c ↦ chain c.2)).sum) :=
  rfl

/-- Characterization of `PaperLib.Quiver.Path.IsWalkable`. -/
@[grind =] theorem isWalkable_iff {a b : V} {q₀ : _root_.Quiver.Path a b}
    {C : List (Σ v : V, _root_.Quiver.Path v v)} :
    IsWalkable q₀ C ↔
      q₀.vertices.Nodup ∧ (∀ c ∈ C, c.2.IsCycle) ∧
        ∃ q' : _root_.Quiver.Path a b, chain q' = chain q₀ + (C.map (fun c ↦ chain c.2)).sum :=
  Iff.rfl

/-- A walkable pair `(q₀, C)` has a vertex-duplicate-free base walk `q₀`. -/
theorem IsWalkable.nodup {a b : V} {q₀ : _root_.Quiver.Path a b}
    {C : List (Σ v : V, _root_.Quiver.Path v v)} (h : IsWalkable q₀ C) : q₀.vertices.Nodup :=
  h.1

/-- Every closed walk in a walkable pair `(q₀, C)` is a vertex-simple cycle. -/
theorem IsWalkable.isCycle {a b : V} {q₀ : _root_.Quiver.Path a b}
    {C : List (Σ v : V, _root_.Quiver.Path v v)} (h : IsWalkable q₀ C) :
    ∀ c ∈ C, c.2.IsCycle :=
  h.2.1

private lemma mem_vertices_comp_iff {a w b : V} (p₁ : _root_.Quiver.Path a w)
    (p₂ : _root_.Quiver.Path w b) (v : V) :
    v ∈ (p₁.comp p₂).vertices ↔ v ∈ p₁.vertices ∨ v ∈ p₂.vertices := by
  rw [vertices_comp, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl (List.dropLast_subset _ h)
    · exact Or.inr h
  · rintro (h | h)
    · have h' := h
      rw [← p₁.dropLast_append_end_eq, List.mem_append, List.mem_singleton] at h'
      rcases h' with hdl | rfl
      · exact Or.inl hdl
      · exact Or.inr (start_mem_vertices p₂)
    · exact Or.inr h

private lemma exists_comp_isCycle_of_not_nodup {a b : V} (q : _root_.Quiver.Path a b)
    (h : ¬ q.vertices.Nodup) :
    ∃ (w : V) (p₁ : _root_.Quiver.Path a w) (c : _root_.Quiver.Path w w)
      (p₂ : _root_.Quiver.Path w b),
      q = p₁.comp (c.comp p₂) ∧ c.IsCycle := by
  induction q with
  | nil => simp at h
  | @cons x y r e ih =>
    rw [vertices_cons, List.nodup_concat] at h
    by_cases hnr : r.vertices.Nodup
    · have hy : y ∈ r.vertices := by
        by_contra hny
        exact h ⟨hny, hnr⟩
      obtain ⟨p₁, p₂, rfl⟩ := r.exists_eq_comp_of_mem_vertices hy
      have hnd2 : p₂.vertices.Nodup := by
        rw [vertices_comp, List.nodup_append] at hnr
        exact hnr.2.1
      refine ⟨y, p₁, p₂.cons e, _root_.Quiver.Path.nil, by simp, ?_⟩
      refine ⟨by simp, ?_⟩
      simpa [vertices_cons, List.concat_eq_append] using hnd2
    · obtain ⟨w, p₁, c, p₂, rfl, hc⟩ := ih hnr
      exact ⟨w, p₁, c, p₂.cons e, by simp, hc⟩

/-- Every directed walk `q' : Quiver.Path a b` decomposes into a vertex-simple path
`q₀ : Quiver.Path a b` and a list `C` of vertex-simple cycles with `(q₀, C)` walkable, matching
`1`-chain, and matching set of visited vertices. -/
theorem exists_isWalkable_chain_eq {a b : V} (q' : _root_.Quiver.Path a b) :
    ∃ (q₀ : _root_.Quiver.Path a b) (C : List (Σ v : V, _root_.Quiver.Path v v)),
      IsWalkable q₀ C ∧
      chain q' = chain q₀ + (C.map (fun c ↦ chain c.2)).sum ∧
      {v | v ∈ q'.vertices} = {v | v ∈ q₀.vertices} ∪ ⋃ c ∈ C, {v | v ∈ c.2.vertices} := by
  suffices ∀ (n : ℕ) (q' : _root_.Quiver.Path a b), q'.length = n →
      ∃ (q₀ : _root_.Quiver.Path a b) (C : List (Σ v : V, _root_.Quiver.Path v v)),
        IsWalkable q₀ C ∧
        chain q' = chain q₀ + (C.map (fun c ↦ chain c.2)).sum ∧
        {v | v ∈ q'.vertices} = {v | v ∈ q₀.vertices} ∪ ⋃ c ∈ C, {v | v ∈ c.2.vertices} from
    this q'.length q' rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro q' hlen
  by_cases hnd : q'.vertices.Nodup
  · refine ⟨q', [], ⟨hnd, by simp, q', by simp⟩, by simp, by simp⟩
  · obtain ⟨w, p₁, c, p₂, rfl, hc⟩ := exists_comp_isCycle_of_not_nodup q' hnd
    let q'' : _root_.Quiver.Path a b := p₁.comp p₂
    have hlt : q''.length < (p₁.comp (c.comp p₂)).length := by
      have hpos := hc.length_pos
      simp only [q'', length_comp]
      omega
    obtain ⟨q₀, C', hW, hchain, hverts⟩ := ih q''.length (hlen ▸ hlt) q'' rfl
    let C : List (Σ v : V, _root_.Quiver.Path v v) := ⟨w, c⟩ :: C'
    have hchain' : chain (p₁.comp (c.comp p₂)) =
        chain q₀ + (C.map (fun x ↦ chain x.2)).sum := by
      simp only [C, List.map_cons, List.sum_cons, chain_comp] at hchain ⊢
      rw [← add_assoc, add_comm (chain p₁) (chain c), add_assoc,
        ← chain_comp p₁ p₂, hchain]
      abel
    have hW' : IsWalkable q₀ C := by
      refine ⟨hW.nodup, ?_, p₁.comp (c.comp p₂), hchain'⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hc
      · exact hW.isCycle x hx'
    refine ⟨q₀, C, hW', hchain', ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, C, List.mem_cons]
    rw [mem_vertices_comp_iff, mem_vertices_comp_iff, or_left_comm,
      ← mem_vertices_comp_iff p₁ p₂ v]
    have hv_sub : v ∈ (p₁.comp p₂).vertices ↔
        v ∈ q₀.vertices ∨ ∃ x ∈ C', v ∈ x.2.vertices := by
      have := congrArg (v ∈ ·) hverts
      simpa [q''] using this
    simp only [exists_prop, exists_eq_or_imp]
    rw [hv_sub]
    tauto

private lemma sum_map_chain_eq (C : List (Σ v : V, _root_.Quiver.Path v v)) :
    (C.map (fun c ↦ chain c.2)).sum = ∑ i : Fin C.length, chain (C[i]).2 := by
  induction C with
  | nil => simp
  | cons c C ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    rfl

private lemma isWalkable_of_exists_perm {a b : V} {q₀ : _root_.Quiver.Path a b}
    (hq₀ : q₀.vertices.Nodup) {C : List (Σ v : V, _root_.Quiver.Path v v)}
    (hC : ∀ c ∈ C, c.2.IsCycle) (σ : Equiv.Perm (Fin C.length))
    (hσ : ∀ k : Fin C.length, ∃ v, v ∈ (C[σ k]).2.vertices ∧
      (v ∈ q₀.vertices ∨ ∃ i < k, v ∈ (C[σ i]).2.vertices)) :
    IsWalkable q₀ C := by
  have step : ∀ m ≤ C.length, ∃ q : _root_.Quiver.Path a b,
      chain q = chain q₀ + ∑ i : Fin C.length, (if i.1 < m then chain (C[σ i]).2 else 0) ∧
      ∀ v : V, v ∈ q.vertices ↔
        v ∈ q₀.vertices ∨ ∃ i : Fin C.length, i.1 < m ∧ v ∈ (C[σ i]).2.vertices := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨q₀, by simp, fun v ↦ by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨q_m, hq_m_chain, hq_m_verts⟩ := ih (Nat.le_of_succ_le hm)
      let k : Fin C.length := ⟨m, hm⟩
      obtain ⟨v, hvc, hvm⟩ := hσ k
      have hv_qm : v ∈ q_m.vertices := (hq_m_verts v).mpr <| by
        rcases hvm with hq₀v | ⟨i, hik, hiv⟩
        · exact Or.inl hq₀v
        · exact Or.inr ⟨i, hik, hiv⟩
      obtain ⟨r₁, r₂, hr_eq⟩ := (C[σ k]).2.exists_eq_comp_of_mem_vertices hvc
      let r' : _root_.Quiver.Path v v := r₂.comp r₁
      obtain ⟨p₁, p₂, hp_eq⟩ := q_m.exists_eq_comp_of_mem_vertices hv_qm
      refine ⟨p₁.comp (r'.comp p₂), ?_, ?_⟩
      · have hsum :
            ∑ i : Fin C.length, (if i.1 < m + 1 then chain (C[σ i]).2 else 0) =
              (∑ i : Fin C.length, (if i.1 < m then chain (C[σ i]).2 else 0)) +
                chain (C[σ k]).2 := by
          have hsplit : ∀ i : Fin C.length,
              (if i.1 < m + 1 then chain (C[σ i]).2 else 0) =
                (if i.1 < m then chain (C[σ i]).2 else 0) +
                  (if i = k then chain (C[σ i]).2 else 0) := fun i ↦ by
            by_cases hik : i.1 < m
            · have hne : i ≠ k := Fin.ne_of_val_ne (by dsimp [k]; omega)
              have hlt : i.1 < m + 1 := Nat.lt_succ_of_lt hik
              simp [hik, hne, hlt]
            · by_cases hieq : i = k
              · subst hieq; simp [k]
              · have hnot : ¬ i.1 < m + 1 := by
                  intro hlt
                  exact hieq (Fin.ext (by dsimp [k]; omega))
                simp [hik, hieq, hnot]
          simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte]
        have hr'_chain : chain r' = chain (C[σ k]).2 := by
          dsimp only [r']
          rw [hr_eq, chain_comp, chain_comp, add_comm]
        calc
          chain (p₁.comp (r'.comp p₂)) = chain p₁ + chain r' + chain p₂ := by
            simp only [chain_comp, add_assoc]
          _ = (chain p₁ + chain p₂) + chain r' := by abel
          _ = chain q_m + chain (C[σ k]).2 := by
            rw [← chain_comp p₁ p₂, ← hp_eq, hr'_chain]
          _ = chain q₀ + ∑ i : Fin C.length,
                (if i.1 < m + 1 then chain (C[σ i]).2 else 0) := by
            rw [hq_m_chain, hsum, add_assoc]
      · intro u
        have hr'_verts : u ∈ r'.vertices ↔ u ∈ (C[σ k]).2.vertices := by
          dsimp only [r']
          rw [hr_eq, mem_vertices_comp_iff, mem_vertices_comp_iff, or_comm]
        rw [mem_vertices_comp_iff, mem_vertices_comp_iff, or_left_comm, hr'_verts,
          ← mem_vertices_comp_iff p₁ p₂ u, ← hp_eq, hq_m_verts u]
        constructor
        · rintro (h | (hq₀u | ⟨i, him, hiu⟩))
          · exact Or.inr ⟨k, Nat.lt_succ_self m, h⟩
          · exact Or.inl hq₀u
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt him, hiu⟩
        · rintro (hq₀u | ⟨i, him, hiu⟩)
          · exact Or.inr (Or.inl hq₀u)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp him with hlt | heq
            · exact Or.inr (Or.inr ⟨i, hlt, hiu⟩)
            · have hik : i = k := Fin.ext heq
              subst hik
              exact Or.inl hiu
  obtain ⟨q', hq'_chain, _⟩ := step C.length le_rfl
  refine ⟨hq₀, hC, q', ?_⟩
  rw [hq'_chain]
  congr 1
  calc
    ∑ i : Fin C.length, (if i.1 < C.length then chain (C[σ i]).2 else 0)
      = ∑ i : Fin C.length, chain (C[σ i]).2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    _ = ∑ i : Fin C.length, chain (C[i]).2 := Equiv.sum_comp σ (fun i ↦ chain (C[i]).2)
    _ = (C.map (fun c ↦ chain c.2)).sum := (sum_map_chain_eq C).symm

private lemma notMem_vertices_of_closed_subset {U : Set V} {a b : V} (p : _root_.Quiver.Path a b)
    (ha : a ∉ U) (hp : ∀ e ∈ (chain p).support, e.left ∈ U ↔ e.right ∈ U) :
    ∀ v ∈ p.vertices, v ∉ U := by
  induction p with
  | nil =>
    intro v hv
    rw [_root_.Quiver.Path.vertices_nil, List.mem_singleton] at hv
    exact hv ▸ ha
  | cons q f ih =>
    intro v hv
    have hq_edges : ∀ e ∈ (chain q).support, e.left ∈ U ↔ e.right ∈ U := fun e he ↦
      hp e ((mem_support_chain_cons q f e).mpr (Or.inl he))
    have hq_verts := ih hq_edges
    rw [mem_vertices_cons] at hv
    rcases hv with hqv | rfl
    · exact hq_verts v hqv
    · have hx_not := hq_verts _ (end_mem_vertices q)
      have hf_mem : (⟨_, _, f⟩ : Total V) ∈ (chain (q.cons f)).support :=
        (mem_support_chain_cons q f ⟨_, _, f⟩).mpr (Or.inr rfl)
      exact fun hy ↦ hx_not ((hp ⟨_, _, f⟩ hf_mem).mpr hy)

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → (α →₀ M)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]

private lemma exists_perm_of_isWalkable {a b : V} {q₀ : _root_.Quiver.Path a b}
    {C : List (Σ v : V, _root_.Quiver.Path v v)} (hC : ∀ c ∈ C, c.2.IsCycle)
    {q' : _root_.Quiver.Path a b} (hq' : chain q' = chain q₀ + (C.map (fun c ↦ chain c.2)).sum) :
    ∃ σ : Equiv.Perm (Fin C.length), ∀ k : Fin C.length, ∃ v, v ∈ (C[σ k]).2.vertices ∧
      (v ∈ q₀.vertices ∨ ∃ i < k, v ∈ (C[σ i]).2.vertices) := by
  classical
  have hsum_map : (C.map (fun c ↦ chain c.2)).sum = ∑ i : Fin C.length, chain (C[i]).2 :=
    sum_map_chain_eq C
  have hsupport_sub : ∀ (i : Fin C.length) (e : Total V),
      e ∈ (chain (C[i]).2).support → e ∈ (chain q').support := fun i e he ↦ by
    rw [Finsupp.mem_support_iff, hq', hsum_map, Finsupp.add_apply, finsupp_sum_apply]
    have h0 : 0 ≤ chain q₀ e := chain_nonneg q₀ e
    have hsum0 : 0 ≤ ∑ j ∈ Finset.univ.erase i, chain (C[j]).2 e :=
      Finset.sum_nonneg fun j _ ↦ chain_nonneg (C[j]).2 e
    have hi : 0 < chain (C[i]).2 e :=
      lt_of_le_of_ne (chain_nonneg (C[i]).2 e) (Finsupp.mem_support_iff.mp he).symm
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin C.length ↦ chain (C[j]).2 e)
      (Finset.mem_univ i)
    omega
  have hsupport_or : ∀ e ∈ (chain q').support,
      e ∈ (chain q₀).support ∨ ∃ i : Fin C.length, e ∈ (chain (C[i]).2).support := fun e he ↦ by
    rw [Finsupp.mem_support_iff, hq', hsum_map, Finsupp.add_apply, finsupp_sum_apply] at he
    by_contra hnone
    push Not at hnone
    have hq0 : chain q₀ e = 0 := Finsupp.notMem_support_iff.mp hnone.1
    have hsum0 : ∑ i : Fin C.length, chain (C[i]).2 e = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finsupp.notMem_support_iff.mp (hnone.2 i)
    rw [hq0, hsum0, add_zero] at he
    exact he rfl
  have step : ∀ m ≤ C.length, ∃ f : Fin m ↪ Fin C.length,
      ∀ k : Fin m, ∃ v, v ∈ (C[f k]).2.vertices ∧
        (v ∈ q₀.vertices ∨ ∃ i < k, v ∈ (C[f i]).2.vertices) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun k ↦ Fin.elim0 k⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hm)
      let S : Finset (Fin C.length) := Finset.univ.image f
      let R : Finset (Fin C.length) := Finset.univ \ S
      have hS_card : S.card = m := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      have hR_nonempty : R.Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have hsub : S ⊆ Finset.univ := Finset.subset_univ S
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_fin, hS_card]
        omega
      let Vm : Set V := {v | v ∈ q₀.vertices} ∪ ⋃ i : Fin m, {v | v ∈ (C[f i]).2.vertices}
      let U : Set V := ⋃ j ∈ R, {v | v ∈ (C[j]).2.vertices}
      have hattach : ∃ j ∈ R, ∃ v : V, v ∈ (C[j]).2.vertices ∧ v ∈ Vm := by
        by_contra hdisj
        push Not at hdisj
        have hdisj_UV : ∀ {v : V}, v ∈ U → v ∉ Vm := fun {v} hvU hvVm ↦ by
          simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hvU
          obtain ⟨j, hjR, hvj⟩ := hvU
          exact hdisj j hjR v hvj hvVm
        have ha_not_U : a ∉ U := fun haU ↦ hdisj_UV haU (Or.inl (start_mem_vertices q₀))
        have h_closed : ∀ e ∈ (chain q').support, e.left ∈ U ↔ e.right ∈ U := fun e he ↦ by
          rcases hsupport_or e he with heq0 | ⟨j, hej⟩
          · have hl : e.left ∉ U := fun hlU ↦
              hdisj_UV hlU (Or.inl (left_mem_vertices_of_mem_support_chain heq0))
            have hr : e.right ∉ U := fun hrU ↦
              hdisj_UV hrU (Or.inl (right_mem_vertices_of_mem_support_chain heq0))
            exact iff_of_false hl hr
          · by_cases hjR : j ∈ R
            · have hl : e.left ∈ U := Set.mem_iUnion₂.mpr
                ⟨j, hjR, left_mem_vertices_of_mem_support_chain hej⟩
              have hr : e.right ∈ U := Set.mem_iUnion₂.mpr
                ⟨j, hjR, right_mem_vertices_of_mem_support_chain hej⟩
              exact iff_of_true hl hr
            · have hjS : j ∈ S := by
                by_contra hns
                exact hjR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hns⟩)
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hjS
              have hl : e.left ∉ U := fun hlU ↦ hdisj_UV hlU <|
                Or.inr (Set.mem_iUnion.mpr ⟨i, left_mem_vertices_of_mem_support_chain hej⟩)
              have hr : e.right ∉ U := fun hrU ↦ hdisj_UV hrU <|
                Or.inr (Set.mem_iUnion.mpr ⟨i, right_mem_vertices_of_mem_support_chain hej⟩)
              exact iff_of_false hl hr
        have hq'_not_U := notMem_vertices_of_closed_subset q' ha_not_U h_closed
        obtain ⟨j₀, hj₀R⟩ := hR_nonempty
        have hcyc : (C[j₀]).2.IsCycle := hC (C[j₀]) (List.getElem_mem j₀.2)
        obtain ⟨e₀, he₀⟩ := support_chain_nonempty_of_length_pos hcyc.length_pos
        have he₀_q' := hsupport_sub j₀ e₀ he₀
        have he₀_not_U := hq'_not_U e₀.left (left_mem_vertices_of_mem_support_chain he₀_q')
        have he₀_in_U : e₀.left ∈ U :=
          Set.mem_iUnion₂.mpr ⟨j₀, hj₀R, left_mem_vertices_of_mem_support_chain he₀⟩
        exact he₀_not_U he₀_in_U
      obtain ⟨j, hjR, v, hvj, hvVm⟩ := hattach
      have hj_not_range : j ∉ Set.range f := fun ⟨i, hi⟩ ↦
        (Finset.mem_sdiff.mp hjR).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      let f' : Fin (m + 1) ↪ Fin C.length := Fin.Embedding.snoc f hj_not_range
      have hget_last : C[f' (Fin.last m)] = C[j] :=
        congrArg (fun idx : Fin C.length ↦ C[idx]) (Fin.Embedding.snoc_last)
      have hget_cast : ∀ i : Fin m, C[f' i.castSucc] = C[f i] := fun i ↦
        congrArg (fun idx : Fin C.length ↦ C[idx]) (Fin.Embedding.snoc_castSucc)
      refine ⟨f', fun k ↦ ?_⟩
      induction k using Fin.lastCases with
      | last =>
        refine ⟨v, ?_, ?_⟩
        · rw [hget_last]; exact hvj
        · rcases hvVm with hq₀v | hvU
          · exact Or.inl hq₀v
          · rw [Set.mem_iUnion] at hvU
            obtain ⟨i, hi⟩ := hvU
            refine Or.inr ⟨i.castSucc, Fin.castSucc_lt_last i, ?_⟩
            rw [hget_cast i]; exact hi
      | cast k₀ =>
        obtain ⟨u, huk, huVm⟩ := hf k₀
        refine ⟨u, ?_, ?_⟩
        · rw [hget_cast k₀]; exact huk
        · rcases huVm with hq₀u | ⟨i, hik, hiu⟩
          · exact Or.inl hq₀u
          · refine Or.inr ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hik, ?_⟩
            rw [hget_cast i]; exact hiu
  obtain ⟨f, hf⟩ := step C.length le_rfl
  let σ : Equiv.Perm (Fin C.length) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  exact ⟨σ, hf⟩

/-- For a vertex-simple path `q₀ : Quiver.Path a b` and a list `C` of vertex-simple cycles,
`(q₀, C)` is walkable if and only if the cycles in `C` can be ordered by a permutation `σ` of
`Fin C.length` so that each cycle shares at least one vertex with `q₀` or an earlier cycle in the
ordering. -/
theorem isWalkable_iff_exists_perm {a b : V} {q₀ : _root_.Quiver.Path a b}
    (hq₀ : q₀.vertices.Nodup) {C : List (Σ v : V, _root_.Quiver.Path v v)}
    (hC : ∀ c ∈ C, c.2.IsCycle) :
    IsWalkable q₀ C ↔
      ∃ σ : Equiv.Perm (Fin C.length), ∀ k : Fin C.length, ∃ v, v ∈ (C[σ k]).2.vertices ∧
        (v ∈ q₀.vertices ∨ ∃ i < k, v ∈ (C[σ i]).2.vertices) :=
  ⟨fun ⟨_, _, _, hq'⟩ ↦ exists_perm_of_isWalkable hC hq',
   fun ⟨σ, hσ⟩ ↦ isWalkable_of_exists_perm hq₀ hC σ hσ⟩

end WalkDecomp

end PaperLib.Quiver.Path

/-! ### 3. Unique path lifting for periodic quivers -/

namespace PaperLib.Quiver.IsPeriodic

open _root_.Quiver

section PathLift

variable {L : Type uL} {V : Type u} [AddCommGroup L] [Quiver.{v} V]
  [AddAction L V] [AddAction L (Total V)] {w : PosWeight V} [IsPeriodic L V w]

/-- Unique lifting of walks from `AddQuotient L V` to `V` given a basepoint `x₀ : V` whose
quotient image equals `s(q')`. -/
theorem existsUnique_path_lift {q₁ q₂ : AddQuotient L V} (q' : _root_.Quiver.Path q₁ q₂) (x₀ : V)
    (hx₀ : (quotientPrefunctor L V).obj x₀ = q₁) :
    ∃! s : PathStar x₀, (quotientPrefunctor L V).pathStar x₀ s = ⟨q₂, q'.cast hx₀.symm rfl⟩ :=
  (quotientPrefunctor_isCovering (L := L) (V := V) (w := w)).pathStar_bijective x₀
    |>.existsUnique ⟨q₂, q'.cast hx₀.symm rfl⟩

/-- Direct form of unique walk lifting when the quotient walk starts at
`(quotientPrefunctor L V).obj x₀`. -/
theorem existsUnique_path_lift_of_obj (x₀ : V) {q₂ : AddQuotient L V}
    (q' : _root_.Quiver.Path ((quotientPrefunctor L V).obj x₀) q₂) :
    ∃! s : PathStar x₀, (quotientPrefunctor L V).pathStar x₀ s = ⟨q₂, q'⟩ :=
  (quotientPrefunctor_isCovering (L := L) (V := V) (w := w)).pathStar_bijective x₀
    |>.existsUnique ⟨q₂, q'⟩

/-- The canonical lifted endpoint-and-path pair in `Quiver.PathStar x₀` corresponding to a
quotient walk starting at `(quotientPrefunctor L V).obj x₀`. -/
noncomputable def liftPath (x₀ : V) {q₂ : AddQuotient L V}
    (q' : _root_.Quiver.Path ((quotientPrefunctor L V).obj x₀) q₂) : PathStar x₀ :=
  (Equiv.ofBijective _
    ((quotientPrefunctor_isCovering (L := L) (V := V) (w := w)).pathStar_bijective x₀)).symm
    ⟨q₂, q'⟩

/-- Pushing `liftPath x₀ q'` along `quotientPrefunctor L V` recovers `⟨q₂, q'⟩`. -/
@[simp] theorem liftPath_spec (x₀ : V) {q₂ : AddQuotient L V}
    (q' : _root_.Quiver.Path ((quotientPrefunctor L V).obj x₀) q₂) :
    (quotientPrefunctor L V).pathStar x₀ (liftPath (L := L) (w := w) x₀ q') = ⟨q₂, q'⟩ :=
  (Equiv.ofBijective _
    ((quotientPrefunctor_isCovering (L := L) (V := V) (w := w)).pathStar_bijective x₀))
    |>.apply_symm_apply ⟨q₂, q'⟩

/-- Uniqueness of `liftPath`. -/
theorem liftPath_unique (x₀ : V) {q₂ : AddQuotient L V}
    (q' : _root_.Quiver.Path ((quotientPrefunctor L V).obj x₀) q₂) {s : PathStar x₀}
    (hs : (quotientPrefunctor L V).pathStar x₀ s = ⟨q₂, q'⟩) :
    s = liftPath (L := L) (w := w) x₀ q' :=
  (existsUnique_path_lift_of_obj (L := L) (w := w) x₀ q').unique hs
    (liftPath_spec (L := L) (w := w) x₀ q')

end PathLift

end PaperLib.Quiver.IsPeriodic

/-! ### 4. Concrete `[Nontrivial]` periodic graph witnesses -/

namespace PaperLib.Quiver

open _root_.Quiver

section Witnesses

/-! #### Rank-1 `ℤ`-periodic 2-vertex-per-orbit ladder quiver -/

/-- Vertex type of the rank-`1` `ℤ`-periodic two-orbit ladder quiver (`ℤ × Bool`). -/
@[ext]
structure TwoOrbitVertex : Type where
  /-- Lattice coordinate in `ℤ`. -/
  coord : ℤ
  /-- Orbit selector in `Bool`. -/
  bit : Bool
  deriving DecidableEq

/-- `TwoOrbitVertex` is nontrivial (`⟨0, false⟩ ≠ ⟨0, true⟩`). -/
instance instNontrivialTwoOrbitVertex : Nontrivial TwoOrbitVertex :=
  ⟨⟨⟨0, false⟩, ⟨0, true⟩, by decide⟩⟩

/-- Arrows of `TwoOrbitVertex`: vertical flips `(k, b) ⟶ (k, !b)` and horizontal shifts
`(k, false) ⟶ (k + 1, false)`. -/
instance instQuiverTwoOrbitVertex : _root_.Quiver.{0} TwoOrbitVertex where
  Hom x y := PLift ((y.coord = x.coord ∧ y.bit = !x.bit) ∨
    (x.bit = false ∧ y.bit = false ∧ y.coord = x.coord + 1))

private instance instSubsingletonHomTwoOrbitVertex (x y : TwoOrbitVertex) :
    Subsingleton (x ⟶ y) :=
  ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩

/-- Left `ℤ`-translation on `TwoOrbitVertex`. -/
instance instAddActionZTwoOrbitVertex : AddAction ℤ TwoOrbitVertex where
  vadd u x := ⟨u + x.coord, x.bit⟩
  zero_vadd x := TwoOrbitVertex.ext (zero_add x.coord) rfl
  add_vadd u v x := TwoOrbitVertex.ext (add_assoc u v x.coord) rfl

private lemma twoOrbit_vadd_def (u : ℤ) (x : TwoOrbitVertex) :
    u +ᵥ x = ⟨u + x.coord, x.bit⟩ := rfl

/-- Extensionality for `Total TwoOrbitVertex` from endpoint equalities (since hom-types are
subsingletons). -/
theorem TwoOrbitVertex.total_ext {l₁ r₁ l₂ r₂ : TwoOrbitVertex} {h₁ : l₁ ⟶ r₁} {h₂ : l₂ ⟶ r₂}
    (hl : l₁ = l₂) (hr : r₁ = r₂) :
    (⟨l₁, r₁, h₁⟩ : Total TwoOrbitVertex) = ⟨l₂, r₂, h₂⟩ := by
  subst hl hr
  exact congrArg (Total.mk _ _) (Subsingleton.elim _ _)

/-- Left `ℤ`-translation on `Total TwoOrbitVertex`. -/
instance instAddActionZTotalTwoOrbitVertex : AddAction ℤ (Total TwoOrbitVertex) where
  vadd u e :=
    ⟨u +ᵥ e.left, u +ᵥ e.right, ⟨by
      rcases e.hom.down with ⟨hc, hb⟩ | ⟨hb1, hb2, hc⟩
      · exact Or.inl ⟨by simp [twoOrbit_vadd_def, hc], hb⟩
      · exact Or.inr ⟨hb1, hb2, by simp [twoOrbit_vadd_def]; omega⟩⟩⟩
  zero_vadd e := TwoOrbitVertex.total_ext (zero_vadd ℤ e.left) (zero_vadd ℤ e.right)
  add_vadd u v e := TwoOrbitVertex.total_ext (add_vadd u v e.left) (add_vadd u v e.right)

/-- Positive arrow weight on `TwoOrbitVertex`: `1` on vertical flips and `2` on horizontal
shifts. -/
@[expose] def twoOrbitWeight : PosWeight TwoOrbitVertex :=
  fun {x y} _ ↦ if x.bit = y.bit then ⟨2, by decide⟩ else 1

/-- `TwoOrbitVertex` with `twoOrbitWeight` is a rank-`1` `ℤ`-periodic quiver. -/
instance instIsPeriodicTwoOrbitVertex : IsPeriodic ℤ TwoOrbitVertex twoOrbitWeight where
  vadd_left _ _ := rfl
  vadd_right _ _ := rfl
  isWeightInvariant _ _ := rfl
  isCancelVAdd_vertex := ⟨fun u v x h ↦ by
    have := congrArg TwoOrbitVertex.coord h
    simp only [twoOrbit_vadd_def] at this
    omega⟩
  isCancelVAdd_total := ⟨fun u v e h ↦ by
    have := congrArg (fun t : Total TwoOrbitVertex ↦ t.left.coord) h
    change u + e.left.coord = v + e.left.coord at this
    omega⟩
  finite_quotient_vertex :=
    Finite.of_surjective (fun b : Bool ↦ Quotient.mk (AddAction.orbitRel ℤ TwoOrbitVertex) ⟨0, b⟩)
      fun q ↦ Quotient.inductionOn q fun x ↦ ⟨x.bit, Quotient.sound ⟨-x.coord, by
        ext <;> simp [twoOrbit_vadd_def]⟩⟩
  finite_quotient_total := by
    let rep : Bool ⊕ Unit → AddAction.orbitRel.Quotient ℤ (Total TwoOrbitVertex)
      | .inl b => Quotient.mk (AddAction.orbitRel ℤ (Total TwoOrbitVertex))
          ⟨⟨0, b⟩, ⟨0, !b⟩, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩
      | .inr () => Quotient.mk (AddAction.orbitRel ℤ (Total TwoOrbitVertex))
          ⟨⟨0, false⟩, ⟨1, false⟩, ⟨Or.inr ⟨rfl, rfl, rfl⟩⟩⟩
    refine Finite.of_surjective rep fun q ↦ Quotient.inductionOn q fun e ↦ ?_
    rcases e with ⟨⟨x, xb⟩, ⟨y, yb⟩, ⟨⟨hc, hb⟩ | ⟨hb1, hb2, hc⟩⟩⟩
    · dsimp only at hc hb
      refine ⟨.inl xb, Quotient.sound ⟨-x, TwoOrbitVertex.total_ext ?_ ?_⟩⟩
      · ext <;> simp [twoOrbit_vadd_def]
      · ext <;> simp [twoOrbit_vadd_def, hc, hb]
    · dsimp only at hb1 hb2 hc
      refine ⟨.inr (), Quotient.sound ⟨-x, TwoOrbitVertex.total_ext ?_ ?_⟩⟩
      · ext <;> simp [twoOrbit_vadd_def, hb1]
      · ext
        · simp [twoOrbit_vadd_def]; omega
        · simp [twoOrbit_vadd_def, hb2]
  addGroup_fg := inferInstance
  isAddTorsionFree := inferInstance

/-- Positive distance sanity check on `TwoOrbitVertex`:
`dist twoOrbitWeight ⟨0, false⟩ ⟨1, true⟩ = 3`. -/
theorem dist_twoOrbitVertex_zero_false_one_true :
    dist twoOrbitWeight ⟨0, false⟩ ⟨1, true⟩ = 3 := by
  let a : TwoOrbitVertex := ⟨0, false⟩
  let b : TwoOrbitVertex := ⟨1, false⟩
  let c : TwoOrbitVertex := ⟨1, true⟩
  let e₁ : a ⟶ b := ⟨Or.inr ⟨rfl, rfl, rfl⟩⟩
  let e₂ : b ⟶ c := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let p₀ : _root_.Quiver.Path a c := e₁.toPath.cons e₂
  have hp₀ : Path.posWeight twoOrbitWeight p₀ = 3 := by
    simp [p₀, twoOrbitWeight, a, b, c]
  refine le_antisymm ?_ ?_
  · simpa [hp₀] using dist_le (w := twoOrbitWeight) p₀
  · refine le_sInf ?_
    rintro d ⟨p, rfl⟩
    suffices ∀ {y : TwoOrbitVertex} (q : _root_.Quiver.Path a y),
        (y.coord - a.coord) * 2 + (if y.bit = a.bit then 0 else 1) ≤
          (Path.posWeight twoOrbitWeight q : ℤ) by
      have h := this p
      norm_cast at h ⊢
      simpa [a, c] using h
    intro y q
    induction q with
    | nil => simp
    | @cons u v q e ih =>
      rw [Path.posWeight_cons, Nat.cast_add]
      rcases e with ⟨⟨hc, hb⟩ | ⟨hb1, hb2, hc⟩⟩
      · have hbit : (if v.bit = a.bit then (0 : ℤ) else 1) ≤
            (if u.bit = a.bit then (0 : ℤ) else 1) + 1 := by
          cases h1 : u.bit <;> cases h2 : v.bit <;> cases h3 : a.bit <;> simp
        have hw : (twoOrbitWeight ⟨Or.inl ⟨hc, hb⟩⟩ : ℤ) = 1 := by
          simp [twoOrbitWeight, hb]
        rw [hw, hc]
        omega
      · have hbit : (if v.bit = a.bit then (0 : ℤ) else 1) =
            (if u.bit = a.bit then (0 : ℤ) else 1) := by
          simp [hb1, hb2]
        have hw : (twoOrbitWeight ⟨Or.inr ⟨hb1, hb2, hc⟩⟩ : ℤ) = 2 := by
          simp [twoOrbitWeight, hb1, hb2]
        rw [hw, hc, hbit]
        omega

/-- Walkability and translation-homomorphism sanity on `TwoOrbitVertex`:
1. The length-`4` walk `(0, false) → (0, true) → (0, false) → (1, false) → (1, true)` decomposes
   into a vertex-simple path of length `2` and a `2`-cycle, with `Nodup` and
   `PaperLib.Quiver.Path.IsWalkable`.
2. The quotient shift arrow `(0, false) ⟶ (1, false)` evaluates under
   `PaperLib.Quiver.IsPeriodic.chainTranslationHom` to `1 : ℤ`. -/
theorem twoOrbitVertex_walk_and_translation_properties :
    (∃ (q₀ : _root_.Quiver.Path ⟨0, false⟩ ⟨1, true⟩)
      (C : List (Σ v : TwoOrbitVertex, _root_.Quiver.Path v v)),
      Path.IsWalkable q₀ C ∧ C.length = 1 ∧ q₀.length = 2) ∧
    (IsPeriodic.chainTranslationHom (L := ℤ) (w := twoOrbitWeight)
      ⟨symmPathChain (Symmetrify.of.mapPath
          ((quotientPrefunctor ℤ TwoOrbitVertex).mapPath
            (_root_.Quiver.Hom.toPath (⟨Or.inr ⟨rfl, rfl, rfl⟩⟩ :
              (⟨0, false⟩ : TwoOrbitVertex) ⟶ ⟨1, false⟩)))),
        IsPeriodic.dirPathChain_quotient_mem_cycleSpace _
          (quotientPrefunctor_obj_vadd (L := ℤ) (V := TwoOrbitVertex) (1 : ℤ) ⟨0, false⟩).symm⟩ =
      1) := by
  constructor
  · let a : TwoOrbitVertex := ⟨0, false⟩
    let a' : TwoOrbitVertex := ⟨0, true⟩
    let b : TwoOrbitVertex := ⟨1, false⟩
    let c : TwoOrbitVertex := ⟨1, true⟩
    let f₀ : a ⟶ a' := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let f₁ : a' ⟶ a := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let cyc : _root_.Quiver.Path a a := f₀.toPath.cons f₁
    let g₁ : a ⟶ b := ⟨Or.inr ⟨rfl, rfl, rfl⟩⟩
    let g₂ : b ⟶ c := ⟨Or.inl ⟨rfl, rfl⟩⟩
    let q₀ : _root_.Quiver.Path a c := g₁.toPath.cons g₂
    let q' : _root_.Quiver.Path a c := cyc.comp q₀
    have hq₀_nd : q₀.vertices.Nodup := by
      simp [q₀, _root_.Quiver.Hom.toPath, a, b, c]
    have hcyc_isCyc : cyc.IsCycle := by
      refine ⟨by simp [cyc], ?_⟩
      simp [cyc, _root_.Quiver.Hom.toPath, a, a']
    refine ⟨q₀, [⟨a, cyc⟩], ⟨hq₀_nd, by simp [hcyc_isCyc], q', by simp [q', add_comm]⟩, rfl, rfl⟩
  · rw [IsPeriodic.chainTranslationHom_mapPath]
    exact IsPeriodic.orbitDiff_vadd_right (L := ℤ) (w := twoOrbitWeight) 1 ⟨0, false⟩

/-- Negative walkability benchmark on `TwoOrbitVertex`: `Quiver.Path.nil` at `(0, false)` paired
with a `2`-cycle at `(1, false)` is NOT walkable (`¬ PaperLib.Quiver.Path.IsWalkable`), witnessed by
`PaperLib.Quiver.Path.isWalkable_iff_exists_perm`. -/
theorem not_isWalkable_twoOrbitVertex_disjoint_cycle :
    ¬ Path.IsWalkable
        (_root_.Quiver.Path.nil : _root_.Quiver.Path (⟨0, false⟩ : TwoOrbitVertex) ⟨0, false⟩)
        [⟨⟨1, false⟩,
          (_root_.Quiver.Hom.toPath (⟨Or.inl ⟨rfl, rfl⟩⟩ :
            (⟨1, false⟩ : TwoOrbitVertex) ⟶ ⟨1, true⟩)).cons
            (⟨Or.inl ⟨rfl, rfl⟩⟩ : (⟨1, true⟩ : TwoOrbitVertex) ⟶ ⟨1, false⟩)⟩] := by
  let b : TwoOrbitVertex := ⟨1, false⟩
  let b' : TwoOrbitVertex := ⟨1, true⟩
  let f₀ : b ⟶ b' := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let f₁ : b' ⟶ b := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let c : _root_.Quiver.Path b b := f₀.toPath.cons f₁
  have hc : c.IsCycle := by
    refine ⟨by simp [c], ?_⟩
    simp [c, _root_.Quiver.Hom.toPath, b, b']
  rw [Path.isWalkable_iff_exists_perm (by simp) (fun x hx ↦ by
    rw [List.mem_singleton] at hx; subst hx; exact hc)]
  rintro ⟨σ, hσ⟩
  obtain ⟨v, hvc, hv⟩ := hσ 0
  have hget0 : ([⟨b, c⟩] : List (Σ v : TwoOrbitVertex, _root_.Quiver.Path v v))[σ 0] =
      ([⟨b, c⟩] : List (Σ v : TwoOrbitVertex, _root_.Quiver.Path v v))[0] :=
    congrArg (fun idx : Fin 1 ↦
        ([⟨b, c⟩] : List (Σ v : TwoOrbitVertex, _root_.Quiver.Path v v))[idx])
      (Fin.eq_zero (σ 0))
  rcases hv with hv₀ | ⟨i, hi, _⟩
  · rw [_root_.Quiver.Path.vertices_nil, List.mem_singleton] at hv₀
    subst hv₀
    rw [hget0] at hvc
    simp [c, _root_.Quiver.Hom.toPath, b, b'] at hvc
  · exact absurd hi (Nat.not_lt_zero i)

/-! #### Rank-`0` finite periodic quiver on `ZMod 2` -/

/-- Vertex type of the rank-`0` finite periodic quiver on `ZMod 2`. -/
@[ext]
structure PeriodicZModTwo : Type where
  /-- Underlying element of `ZMod 2`. -/
  val : ZMod 2
  deriving DecidableEq

/-- `PeriodicZModTwo` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivialPeriodicZModTwo : Nontrivial PeriodicZModTwo :=
  ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- `PeriodicZModTwo` is finite (`Fintype`). -/
instance instFintypePeriodicZModTwo : Fintype PeriodicZModTwo :=
  Fintype.ofEquiv (ZMod 2)
    { toFun := PeriodicZModTwo.mk
      invFun := PeriodicZModTwo.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Directed `2`-cycle quiver structure on `PeriodicZModTwo`: `a ⟶ b` iff `b.val = a.val + 1`. -/
instance instQuiverPeriodicZModTwo : _root_.Quiver.{0} PeriodicZModTwo where
  Hom a b := PLift (b.val = a.val + 1)

/-- Trivial `Unit` additive action on `PeriodicZModTwo`. -/
instance instAddActionUnitPeriodicZModTwo : AddAction Unit PeriodicZModTwo where
  vadd _ x := x
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- Trivial `Unit` additive action on `Total PeriodicZModTwo`. -/
instance instAddActionUnitTotalPeriodicZModTwo :
    AddAction Unit (Total PeriodicZModTwo) where
  vadd _ e := e
  zero_vadd _ := rfl
  add_vadd _ _ _ := rfl

/-- Unit weight `1` on every arrow of `PeriodicZModTwo`. -/
@[expose] def periodicZModTwoWeight : PosWeight PeriodicZModTwo := fun _ _ _ ↦ 1

private instance instAddGroupFGUnit : AddGroup.FG Unit :=
  AddGroup.isAddFG_iff.mpr ⟨∅, by ext x; simp⟩

/-- `PeriodicZModTwo` with `periodicZModTwoWeight` and trivial `Unit` action is a rank-`0`
periodic quiver. -/
instance instIsPeriodicPeriodicZModTwo :
    IsPeriodic Unit PeriodicZModTwo periodicZModTwoWeight where
  vadd_left _ _ := rfl
  vadd_right _ _ := rfl
  isWeightInvariant _ _ := rfl
  isCancelVAdd_vertex := ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  isCancelVAdd_total := ⟨fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  finite_quotient_vertex := Quotient.finite _
  finite_quotient_total := by
    have : Finite (Total PeriodicZModTwo) :=
      Finite.of_injective (fun e : Total PeriodicZModTwo ↦ (e.left, e.right))
        fun ⟨_, _, ⟨_⟩⟩ ⟨_, _, ⟨_⟩⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    exact Quotient.finite _
  addGroup_fg := instAddGroupFGUnit
  isAddTorsionFree := inferInstance

/-- Rank-`0` lattice isomorphism and distance sanity on `PeriodicZModTwo`. -/
theorem periodicZModTwo_rank_zero_and_dist :
    Nonempty (Unit ≃+ (Fin 0 → ℤ)) ∧
    dist periodicZModTwoWeight ⟨0⟩ ⟨1⟩ = 1 ∧
    {y : PeriodicZModTwo | dist periodicZModTwoWeight ⟨0⟩ y ≤ (1 : ℕ∞)} = Set.univ := by
  let e₀₁ : (⟨0⟩ : PeriodicZModTwo) ⟶ ⟨1⟩ := ⟨rfl⟩
  refine ⟨⟨⟨⟨fun _ ↦ Fin.elim0, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩,
    fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩⟩, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · simpa [periodicZModTwoWeight] using
        dist_le (w := periodicZModTwoWeight) e₀₁.toPath
    · refine le_sInf ?_
      rintro d ⟨p, rfl⟩
      cases p with
      | cons q e =>
        have h1 : (1 : ℕ∞) ≤ (Path.posWeight periodicZModTwoWeight q +
            (periodicZModTwoWeight e : ℕ) : ℕ) := by
          have := (periodicZModTwoWeight e).pos
          exact_mod_cast Nat.le_add_left 1 _ |>.trans (Nat.add_le_add_left this _)
        simpa using h1
  · ext ⟨y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    fin_cases y
    · change dist periodicZModTwoWeight ⟨0⟩ ⟨0⟩ ≤ 1
      simp
    · change dist periodicZModTwoWeight ⟨0⟩ ⟨1⟩ ≤ 1
      simpa [periodicZModTwoWeight] using
        dist_le (w := periodicZModTwoWeight) e₀₁.toPath

end Witnesses

end PaperLib.Quiver
