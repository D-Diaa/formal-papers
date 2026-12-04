module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Saturation.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Füredi–Kim Graph Construction and `C_k`-Freeness

Constructs the explicit Füredi–Kim vertex type `FKVertex t m r` and graph `fkGraph t m r` under
standard Lean axioms, gives vertex cardinality and neighborhood characterizations, and proves that
`fkGraph t m r` is `cycleGraph (t + 4)`-free for all `3 ≤ t` and `1 ≤ m`.

## Main declarations

* `SimpleGraph.FurediKimInternal.FKVertex`, `SimpleGraph.FurediKimInternal.fkVertexEquiv`,
  `SimpleGraph.FurediKimInternal.card_fkVertex`
* `SimpleGraph.FurediKimInternal.fkDirAdj`, `SimpleGraph.FurediKimInternal.fkGraph`
* `SimpleGraph.FurediKimInternal.fkGraph_cycleGraph_free`
-/

@[expose] public section

namespace SimpleGraph

namespace FurediKimInternal

/-- Vertex type for the Füredi–Kim `C_{t+4}`-saturated construction on `4 + (t - 1) + m * t + r`
vertices: core vertices `x, y, z, w`, clique vertices `clique a`, internal path vertices
`path p i`, and pendant vertices `pend j`. -/
inductive FKVertex (t m r : ℕ) : Type
  | x | y | z | w
  | clique (a : Fin (t - 1))
  | path (p : Fin m) (i : Fin t)
  | pend (j : Fin r)
  deriving DecidableEq

/-- Canonical equivalence decomposing `FKVertex t m r` into finite sum and product types. -/
def fkVertexEquiv (t m r : ℕ) :
    FKVertex t m r ≃ Fin 4 ⊕ Fin (t - 1) ⊕ (Fin m × Fin t) ⊕ Fin r where
  toFun
    | .x => .inl 0
    | .y => .inl 1
    | .z => .inl 2
    | .w => .inl 3
    | .clique a => .inr (.inl a)
    | .path p i => .inr (.inr (.inl (p, i)))
    | .pend j => .inr (.inr (.inr j))
  invFun
    | .inl 0 => .x
    | .inl 1 => .y
    | .inl 2 => .z
    | .inl 3 => .w
    | .inr (.inl a) => .clique a
    | .inr (.inr (.inl (p, i))) => .path p i
    | .inr (.inr (.inr j)) => .pend j
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with i | a | ⟨p, i⟩ | j
    · fin_cases i <;> rfl
    · rfl
    · rfl
    · rfl

@[simp]
lemma fkVertexEquiv_x (t m r : ℕ) : fkVertexEquiv t m r .x = .inl 0 := rfl

@[simp]
lemma fkVertexEquiv_y (t m r : ℕ) : fkVertexEquiv t m r .y = .inl 1 := rfl

@[simp]
lemma fkVertexEquiv_z (t m r : ℕ) : fkVertexEquiv t m r .z = .inl 2 := rfl

@[simp]
lemma fkVertexEquiv_w (t m r : ℕ) : fkVertexEquiv t m r .w = .inl 3 := rfl

@[simp]
lemma fkVertexEquiv_clique {t m r : ℕ} (a : Fin (t - 1)) :
    fkVertexEquiv t m r (.clique a) = .inr (.inl a) := rfl

@[simp]
lemma fkVertexEquiv_path {t m r : ℕ} (p : Fin m) (i : Fin t) :
    fkVertexEquiv t m r (.path p i) = .inr (.inr (.inl (p, i))) := rfl

@[simp]
lemma fkVertexEquiv_pend {t m r : ℕ} (j : Fin r) :
    fkVertexEquiv t m r (.pend j) = .inr (.inr (.inr j)) := rfl

@[simp]
lemma fkVertexEquiv_symm_inl_0 (t m r : ℕ) : (fkVertexEquiv t m r).symm (.inl 0) = .x := rfl

@[simp]
lemma fkVertexEquiv_symm_inl_1 (t m r : ℕ) : (fkVertexEquiv t m r).symm (.inl 1) = .y := rfl

@[simp]
lemma fkVertexEquiv_symm_inl_2 (t m r : ℕ) : (fkVertexEquiv t m r).symm (.inl 2) = .z := rfl

@[simp]
lemma fkVertexEquiv_symm_inl_3 (t m r : ℕ) : (fkVertexEquiv t m r).symm (.inl 3) = .w := rfl

@[simp]
lemma fkVertexEquiv_symm_clique {t m r : ℕ} (a : Fin (t - 1)) :
    (fkVertexEquiv t m r).symm (.inr (.inl a)) = .clique a := rfl

@[simp]
lemma fkVertexEquiv_symm_path {t m r : ℕ} (p : Fin m) (i : Fin t) :
    (fkVertexEquiv t m r).symm (.inr (.inr (.inl (p, i)))) = .path p i := rfl

@[simp]
lemma fkVertexEquiv_symm_pend {t m r : ℕ} (j : Fin r) :
    (fkVertexEquiv t m r).symm (.inr (.inr (.inr j))) = .pend j := rfl

/-- Finite vertex type instance for `FKVertex t m r` via `fkVertexEquiv`. -/
instance instFintypeFKVertex (t m r : ℕ) : Fintype (FKVertex t m r) :=
  Fintype.ofEquiv _ (fkVertexEquiv t m r).symm

/-- Cardinality of the Füredi–Kim vertex type `FKVertex t m r`. -/
lemma card_fkVertex (t m r : ℕ) :
    Fintype.card (FKVertex t m r) = 4 + (t - 1) + m * t + r := by
  rw [Fintype.card_congr (fkVertexEquiv t m r)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Oriented generating adjacency relation for the Füredi–Kim graph `fkGraph t m r`. -/
def fkDirAdj (t m r : ℕ) : FKVertex t m r → FKVertex t m r → Prop
  | .x, .y => True
  | .y, .z => True
  | .z, .x => True
  | .z, .w => True
  | .x, .clique _ => True
  | .w, .clique _ => True
  | .clique a, .clique b => a ≠ b
  | .x, .path _ i => i.val = 0
  | .path p₁ i₁, .path p₂ i₂ => p₁ = p₂ ∧ i₁.val + 1 = i₂.val
  | .path _ i, .y => i.val + 1 = t
  | .z, .path _ i => m = 1 ∧ i.val = 0
  | .pend j, .clique a => j.val = a.val
  | _, _ => False

/-- Decidable relation instance for `fkDirAdj t m r`. -/
instance instDecidableRelFkDirAdj (t m r : ℕ) : DecidableRel (fkDirAdj t m r) :=
  fun u v ↦ by
    cases u <;> cases v <;> simp only [fkDirAdj] <;> infer_instance

/-- The explicit Füredi–Kim simple graph on `FKVertex t m r`. -/
def fkGraph (t m r : ℕ) : SimpleGraph (FKVertex t m r) where
  Adj u v := fkDirAdj t m r u v ∨ fkDirAdj t m r v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;> cases v <;> simp only [fkDirAdj] at h
    · exact h rfl
    · omega
    · exact h rfl
    · omega⟩

/-- Decidable adjacency instance for `fkGraph t m r`. -/
instance instDecidableRelFkGraphAdj (t m r : ℕ) :
    DecidableRel (fkGraph t m r).Adj :=
  fun u v ↦ by change Decidable (fkDirAdj t m r u v ∨ fkDirAdj t m r v u); infer_instance

@[simp, grind =]
lemma fkGraph_adj_iff {t m r : ℕ} {u v : FKVertex t m r} :
    (fkGraph t m r).Adj u v ↔ fkDirAdj t m r u v ∨ fkDirAdj t m r v u :=
  Iff.rfl

lemma fkGraph_pend_adj_iff {t m r : ℕ} (j : Fin r) (v : FKVertex t m r) :
    (fkGraph t m r).Adj (.pend j) v ↔
      ∃ a : Fin (t - 1), v = .clique a ∧ j.val = a.val := by
  cases v <;> simp [fkGraph_adj_iff, fkDirAdj]

lemma fkGraph_x_adj_iff {t m r : ℕ} (v : FKVertex t m r) :
    (fkGraph t m r).Adj .x v ↔
      v = .y ∨ v = .z ∨ (∃ a, v = .clique a) ∨ (∃ p i, v = .path p i ∧ i.val = 0) := by
  cases v <;> simp [fkGraph_adj_iff, fkDirAdj]

lemma fkGraph_y_adj_iff {t m r : ℕ} (v : FKVertex t m r) :
    (fkGraph t m r).Adj .y v ↔
      v = .x ∨ v = .z ∨ (∃ p i, v = .path p i ∧ i.val + 1 = t) := by
  cases v <;> simp [fkGraph_adj_iff, fkDirAdj]

lemma fkGraph_z_adj_iff {t m r : ℕ} (v : FKVertex t m r) :
    (fkGraph t m r).Adj .z v ↔
      v = .x ∨ v = .y ∨ v = .w ∨ (∃ p i, v = .path p i ∧ m = 1 ∧ i.val = 0) := by
  cases v <;> simp [fkGraph_adj_iff, fkDirAdj]

lemma fkGraph_w_adj_iff {t m r : ℕ} (v : FKVertex t m r) :
    (fkGraph t m r).Adj .w v ↔ v = .z ∨ (∃ a, v = .clique a) := by
  cases v <;> simp [fkGraph_adj_iff, fkDirAdj]

lemma fkGraph_clique_adj_iff {t m r : ℕ} (a : Fin (t - 1)) (v : FKVertex t m r) :
    (fkGraph t m r).Adj (.clique a) v ↔
      v = .x ∨ v = .w ∨ (∃ b, v = .clique b ∧ b ≠ a) ∨
        (∃ j : Fin r, v = .pend j ∧ j.val = a.val) := by
  cases v with
  | clique b => simp [fkGraph_adj_iff, fkDirAdj, ne_comm]
  | _ => simp [fkGraph_adj_iff, fkDirAdj]

lemma fkGraph_path_adj_iff {t m r : ℕ} (p : Fin m) (i : Fin t) (v : FKVertex t m r) :
    (fkGraph t m r).Adj (.path p i) v ↔
      (v = .x ∧ i.val = 0) ∨
      (v = .y ∧ i.val + 1 = t) ∨
      (v = .z ∧ m = 1 ∧ i.val = 0) ∨
      (∃ j : Fin t, v = .path p j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) := by
  cases v with
  | path q j =>
    simp only [fkGraph_adj_iff, fkDirAdj, FKVertex.path.injEq]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨j, ⟨rfl, rfl⟩, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, ⟨rfl, rfl⟩, Or.inr h⟩))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨j', ⟨rfl, rfl⟩, h⟩)
      · cases h
      · cases h
      · cases h
      · exact h.elim (fun h1 ↦ Or.inl ⟨rfl, h1⟩) (fun h2 ↦ Or.inr ⟨rfl, h2⟩)
  | _ => simp [fkGraph_adj_iff, fkDirAdj, eq_comm]

private lemma walk_snd_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : w.snd ∈ w.support := by
  cases w <;> simp [Walk.support_cons]

private lemma walk_penultimate_mem_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) : w.penultimate ∈ w.support := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    cases w with
    | nil => simp
    | cons _ _ =>
      rw [Walk.penultimate_cons_of_not_nil _ _ Walk.not_nil_cons, Walk.support_cons]
      exact List.mem_cons_of_mem _ ih

private lemma isCycle_two_neighbors {V : Type*} {G : SimpleGraph V} {root u : V}
    {c : G.Walk root root} (hc : c.IsCycle) (hu : u ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj u a ∧ G.Adj u b ∧ a ∈ c.support ∧ b ∈ c.support := by
  classical
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := (Walk.isCycle_rotate hu).mpr hc
  have hnil := hc'.not_nil
  refine ⟨c'.snd, c'.penultimate, hc'.snd_ne_penultimate, c'.adj_snd hnil,
    G.adj_symm (c'.adj_penultimate hnil), ?_, ?_⟩
  · exact (Walk.mem_support_rotate_iff c u hu).mp (walk_snd_mem_support c')
  · exact (Walk.mem_support_rotate_iff c u hu).mp (walk_penultimate_mem_support c')

private lemma fkGraph_path_suffix_contradiction {t m r : ℕ} (ht : 3 ≤ t) (p : Fin m)
    {j : ℕ} (hj : j + 1 < t)
    (W : (fkGraph t m r).Walk (.path p ⟨j, by omega⟩) .y)
    (hW : W.IsPath) (hlen : W.length = j + 4)
    (hno_next : FKVertex.path p ⟨j + 1, hj⟩ ∉ W.support)
    (hno_last : FKVertex.path p ⟨t - 1, by omega⟩ ∉ W.support) : False := by
  induction j with
  | zero =>
    have h4 : W.length = 4 := hlen
    cases W with
    | @cons _ v₁ _ h₁ W₁ =>
      cases W₁ with
      | nil => simp at h4
      | @cons _ v₂ _ h₂ W₂ =>
        cases W₂ with
        | nil => simp at h4
        | @cons _ v₃ _ h₃ W₃ =>
          cases W₃ with
          | nil => simp at h4
          | @cons _ v₄ _ h₄ W₄ =>
            cases W₄ with
            | cons _ _ => simp at h4
            | nil =>
              have hnd := hW.support_nodup
              simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons,
                List.mem_cons, not_or] at hnd
              have hv₁_ne : v₁ ≠ .path p ⟨1, hj⟩ := fun heq ↦
                hno_next (by simp [Walk.support_cons, heq])
              have hv₁_xz : v₁ = .x ∨ v₁ = .z := by
                rw [fkGraph_path_adj_iff] at h₁
                rcases h₁ with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨rfl, _, _⟩ | ⟨q, rfl, hq⟩
                · exact Or.inl rfl
                · dsimp at h; omega
                · exact Or.inr rfl
                · exfalso; apply hv₁_ne; congr 1; ext; dsimp at hq ⊢; omega
              have hv₃_adj : (fkGraph t m r).Adj .y v₃ := (fkGraph t m r).adj_symm h₄
              rw [fkGraph_y_adj_iff] at hv₃_adj
              have hv₃_xz : v₃ = .x ∨ v₃ = .z := by
                rcases hv₃_adj with rfl | rfl | ⟨q, i, rfl, hi⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exfalso
                  have hqp : q ≠ p := by
                    rintro rfl
                    apply hno_last
                    have hmem : FKVertex.path q i ∈ (Walk.cons h₁ (Walk.cons h₂
                        (Walk.cons h₃ (Walk.cons h₄ Walk.nil)))).support := by
                      simp [Walk.support_cons]
                    have heq : (FKVertex.path q ⟨t - 1, by omega⟩ : FKVertex t m r) =
                        FKVertex.path q i :=
                      congrArg (FKVertex.path q) (Fin.ext (by dsimp; omega))
                    rwa [heq]
                  have hv₂_adj : (fkGraph t m r).Adj (.path q i) v₂ :=
                    (fkGraph t m r).adj_symm h₃
                  rw [fkGraph_path_adj_iff] at hv₂_adj
                  have hv₂_eq : v₂ = .path q ⟨t - 2, by omega⟩ := by
                    rcases hv₂_adj with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨_, _, h⟩ | ⟨k, rfl, hk⟩
                    · omega
                    · exact False.elim (hnd.2.2.1.2.1 rfl)
                    · omega
                    · congr 1; ext; dsimp; omega
                  rw [hv₂_eq] at h₂
                  rcases hv₁_xz with rfl | rfl
                  · rw [fkGraph_x_adj_iff] at h₂
                    rcases h₂ with h | h | ⟨_, h⟩ | ⟨_, _, h, h0⟩
                    · cases h
                    · cases h
                    · cases h
                    · injection h with _ h0'
                      have : (⟨t - 2, by omega⟩ : Fin t).val = 0 := by
                        rw [h0']; exact h0
                      dsimp at this; omega
                  · rw [fkGraph_z_adj_iff] at h₂
                    rcases h₂ with h | h | h | ⟨_, _, h, _, h0⟩
                    · cases h
                    · cases h
                    · cases h
                    · injection h with _ h0'
                      have : (⟨t - 2, by omega⟩ : Fin t).val = 0 := by
                        rw [h0']; exact h0
                      dsimp at this; omega
              have hv₁_ne_v₃ : v₁ ≠ v₃ := hnd.2.1.2.1
              have hcommon : (fkGraph t m r).Adj .x v₂ ∧ (fkGraph t m r).Adj .z v₂ := by
                rcases hv₁_xz with rfl | rfl <;> rcases hv₃_xz with rfl | rfl
                · exact False.elim (hv₁_ne_v₃ rfl)
                · exact ⟨h₂, (fkGraph t m r).adj_symm h₃⟩
                · exact ⟨(fkGraph t m r).adj_symm h₃, h₂⟩
                · exact False.elim (hv₁_ne_v₃ rfl)
              rw [fkGraph_x_adj_iff, fkGraph_z_adj_iff] at hcommon
              rcases hcommon with ⟨hxa, hza⟩
              rcases hxa with rfl | rfl | ⟨_, rfl⟩ | ⟨q, i, rfl, hi0⟩
              · exact hnd.2.2.1.2.1 rfl
              · rcases hza with h | h | h | ⟨_, _, h, _⟩ <;> cases h
              · rcases hza with h | h | h | ⟨_, _, h, _⟩ <;> cases h
              · rcases hza with h | h | h | ⟨q', i', h, hm1, _⟩
                · cases h
                · cases h
                · cases h
                · injection h with hq hi
                  have hqp : q = p := Fin.ext (by omega : q.val = p.val)
                  have hip : i = ⟨0, by omega⟩ := Fin.ext hi0
                  exact hnd.1.2.1 (congrArg₂ FKVertex.path hqp.symm hip.symm)
  | succ j ih =>
    cases W with
    | @cons _ v₁ _ h₁ W₁ =>
      have hv₁_ne : v₁ ≠ .path p ⟨j + 2, hj⟩ := fun heq ↦
        hno_next (by
          simp only [Walk.support_cons, List.mem_cons]
          exact Or.inr (heq ▸ Walk.start_mem_support _))
      have hj_lt : j < t := by omega
      have hv₁_eq : v₁ = .path p ⟨j, hj_lt⟩ := by
        rw [fkGraph_path_adj_iff] at h₁
        rcases h₁ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨k, rfl, hk⟩
        · dsimp at h; omega
        · dsimp at h; omega
        · dsimp at h; omega
        · rcases hk with hk1 | hk2
          · exfalso; apply hv₁_ne; congr 1; ext; dsimp at hk1 ⊢; omega
          · congr 1; ext; dsimp at hk2 ⊢; omega
      rcases hv₁_eq with rfl
      have hW₁ : W₁.IsPath := hW.of_cons
      have hlen₁ : W₁.length = j + 4 := by
        rw [Walk.length_cons] at hlen
        omega
      have hno_next₁ : FKVertex.path p ⟨j + 1, by omega⟩ ∉ W₁.support := by
        have hnd := hW.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hno_last₁ : FKVertex.path p ⟨t - 1, by omega⟩ ∉ W₁.support := fun hm ↦
        hno_last (by simp [Walk.support_cons, hm])
      exact ih (by omega) W₁ hW₁ hlen₁ hno_next₁ hno_last₁

/-- For `3 ≤ t` and `1 ≤ m`, the Füredi–Kim graph `fkGraph t m r` contains no `(t + 4)`-cycle. -/
lemma fkGraph_cycleGraph_free {t m r : ℕ} (ht : 3 ≤ t) (hm : 1 ≤ m) :
    (cycleGraph (t + 4)).Free (fkGraph t m r) := by
  rw [Free, cycleGraph_isContained_iff (by omega : 2 < t + 4)]
  rintro ⟨root, c, hc, hlen⟩
  have hno_pend : ∀ j : Fin r, FKVertex.pend j ∉ c.support := by
    intro j hj
    obtain ⟨a, b, hab, ha, hb, _, _⟩ := isCycle_two_neighbors hc hj
    rw [fkGraph_pend_adj_iff] at ha hb
    rcases ha with ⟨a', rfl, ha'⟩
    rcases hb with ⟨b', rfl, hb'⟩
    exact hab (congrArg FKVertex.clique (Fin.ext (by omega)))
  have hhas_path : ∃ p : Fin m, ∃ i : Fin t, FKVertex.path p i ∈ c.support := by
    by_contra hno
    push Not at hno
    let f : FKVertex t m r → Option (Fin (t + 3))
      | .x => some ⟨0, by omega⟩
      | .y => some ⟨1, by omega⟩
      | .z => some ⟨2, by omega⟩
      | .w => some ⟨3, by omega⟩
      | .clique a => some ⟨4 + a.val, by omega⟩
      | .path _ _ => none
      | .pend _ => none
    have hinj : ∀ u ∈ c.support.tail, ∃ k : Fin (t + 3), f u = some k := by
      intro u hu
      have hu' : u ∈ c.support := List.mem_of_mem_tail hu
      cases u with
      | x => exact ⟨_, rfl⟩
      | y => exact ⟨_, rfl⟩
      | z => exact ⟨_, rfl⟩
      | w => exact ⟨_, rfl⟩
      | clique a => exact ⟨_, rfl⟩
      | path p i => exact False.elim (hno p i hu')
      | pend j => exact False.elim (hno_pend j hu')
    let S : Finset (Fin (t + 3)) :=
      (c.support.tail.pmap (fun u hu ↦ (hinj u hu).choose) (fun _ hu ↦ hu)).toFinset
    have hcard_tail : c.support.tail.length = t + 4 := by
      rw [List.length_tail, Walk.length_support, hlen]
      omega
    have hnd_pmap : (c.support.tail.pmap (fun u hu ↦ (hinj u hu).choose)
        (fun _ hu ↦ hu)).Nodup := by
      refine hc.support_nodup.pmap fun a ha b hb hab ↦ ?_
      have hfa := (hinj a ha).choose_spec
      have hfb := (hinj b hb).choose_spec
      have hfeq : f a = f b := hfa.trans ((congrArg some hab).trans hfb.symm)
      cases a <;> cases b <;> simp only [f, Option.some.injEq, Fin.ext_iff] at hfeq
      all_goals first
        | rfl
        | (exfalso; omega)
        | exact congrArg FKVertex.clique (Fin.ext (by omega))
        | exact False.elim (hno _ _ (List.mem_of_mem_tail ha))
        | exact False.elim (hno _ _ (List.mem_of_mem_tail hb))
        | exact False.elim (hno_pend _ (List.mem_of_mem_tail ha))
        | exact False.elim (hno_pend _ (List.mem_of_mem_tail hb))
    have hlen_le : c.support.tail.length ≤ t + 3 := by
      calc c.support.tail.length
          = (c.support.tail.pmap (fun u hu ↦ (hinj u hu).choose)
              (fun _ hu ↦ hu)).length := (List.length_pmap).symm
        _ = S.card := (List.toFinset_card_of_nodup hnd_pmap).symm
        _ ≤ Fintype.card (Fin (t + 3)) := Finset.card_le_univ S
        _ = t + 3 := Fintype.card_fin _
    omega
  obtain ⟨p, i, hpi⟩ := hhas_path
  by_cases hnonzero : ∃ (p' : Fin m) (i' : Fin t),
      FKVertex.path p' i' ∈ c.support ∧ (2 ≤ m ∨ 1 ≤ i'.val)
  · obtain ⟨p', i', hp'i', hcond⟩ := hnonzero
    have hstep_up : ∀ j : ℕ, (hj : i'.val ≤ j) → (hjt : j + 1 < t) →
        FKVertex.path p' ⟨j, by omega⟩ ∈ c.support →
        FKVertex.path p' ⟨j + 1, hjt⟩ ∈ c.support := by
      intro j hj hjt hmem
      obtain ⟨a, b, hab, ha, hb, has, hbs⟩ := isCycle_two_neighbors hc hmem
      rw [fkGraph_path_adj_iff] at ha hb
      by_cases hj0 : j = 0
      · have hm2 : 2 ≤ m := by
          rcases hcond with hm2 | hi1
          · exact hm2
          · omega
        have ha' : (a = .x) ∨ ∃ q, a = .path p' q ∧ q.val = 1 := by
          rcases ha with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, hm1, _⟩ | ⟨q, rfl, hq⟩
          · exact Or.inl rfl
          · dsimp at h; omega
          · omega
          · exact Or.inr ⟨q, rfl, by dsimp at hq; omega⟩
        have hb' : (b = .x) ∨ ∃ q, b = .path p' q ∧ q.val = 1 := by
          rcases hb with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, hm1, _⟩ | ⟨q, rfl, hq⟩
          · exact Or.inl rfl
          · dsimp at h; omega
          · omega
          · exact Or.inr ⟨q, rfl, by dsimp at hq; omega⟩
        rcases ha' with rfl | ⟨q, rfl, hq⟩
        · rcases hb' with rfl | ⟨q, rfl, hq⟩
          · exact False.elim (hab rfl)
          · have hq_eq : q = ⟨j + 1, hjt⟩ := Fin.ext (by dsimp; omega)
            rwa [← hq_eq]
        · have hq_eq : q = ⟨j + 1, hjt⟩ := Fin.ext (by dsimp; omega)
          rwa [← hq_eq]
      · have ha' : ∃ q, a = .path p' q ∧ (j + 1 = q.val ∨ q.val + 1 = j) := by
          rcases ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨q, rfl, hq⟩
          · dsimp at h; omega
          · dsimp at h; omega
          · dsimp at h; omega
          · exact ⟨q, rfl, by dsimp at hq; exact hq⟩
        have hb' : ∃ q, b = .path p' q ∧ (j + 1 = q.val ∨ q.val + 1 = j) := by
          rcases hb with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨q, rfl, hq⟩
          · dsimp at h; omega
          · dsimp at h; omega
          · dsimp at h; omega
          · exact ⟨q, rfl, by dsimp at hq; exact hq⟩
        rcases ha' with ⟨qa, rfl, hqa⟩
        rcases hb' with ⟨qb, rfl, hqb⟩
        rcases hqa with hqa1 | hqa2 <;> rcases hqb with hqb1 | hqb2
        · exact False.elim (hab (congrArg (FKVertex.path p') (Fin.ext (by omega))))
        · have hqa_eq : qa = ⟨j + 1, hjt⟩ := Fin.ext (by dsimp; omega)
          rwa [← hqa_eq]
        · have hqb_eq : qb = ⟨j + 1, hjt⟩ := Fin.ext (by dsimp; omega)
          rwa [← hqb_eq]
        · exact False.elim (hab (congrArg (FKVertex.path p') (Fin.ext (by omega))))
    have hlast_mem : FKVertex.path p' ⟨t - 1, by omega⟩ ∈ c.support := by
      have hrec : ∀ d : ℕ, (hd : i'.val + d < t) →
          FKVertex.path p' ⟨i'.val + d, hd⟩ ∈ c.support := by
        intro d hd
        induction d with
        | zero => simpa using hp'i'
        | succ d ih =>
          have hprev : FKVertex.path p' ⟨i'.val + d, by omega⟩ ∈ c.support := ih (by omega)
          have hstep := hstep_up (i'.val + d) (by omega) hd hprev
          have heq : (⟨i'.val + d + 1, hd⟩ : Fin t) = ⟨i'.val + (d + 1), hd⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [← heq]
      have hfin := hrec (t - 1 - i'.val) (by omega)
      have heq : (⟨i'.val + (t - 1 - i'.val), by omega⟩ : Fin t) = ⟨t - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [← heq]
    let c₀ := c.rotate (.path p' ⟨t - 1, by omega⟩) hlast_mem
    have hc₀ : c₀.IsCycle := (Walk.isCycle_rotate hlast_mem).mpr hc
    have hc₀len : c₀.length = t + 4 := (c.length_rotate _ hlast_mem).trans hlen
    have hpen_ne_snd := hc₀.snd_ne_penultimate
    have hsnd_adj := c₀.adj_snd hc₀.not_nil
    have hpen_adj := (fkGraph t m r).adj_symm (c₀.adj_penultimate hc₀.not_nil)
    rw [fkGraph_path_adj_iff] at hsnd_adj hpen_adj
    have hpair : (c₀.snd = .y ∧ c₀.penultimate = .path p' ⟨t - 2, by omega⟩) ∨
        (c₀.penultimate = .y ∧ c₀.snd = .path p' ⟨t - 2, by omega⟩) := by
      have hs : c₀.snd = .y ∨ c₀.snd = .path p' ⟨t - 2, by omega⟩ := by
        rcases hsnd_adj with ⟨_, h⟩ | ⟨hs_y, _⟩ | ⟨_, _, h⟩ | ⟨q, hq, hq'⟩
        · dsimp at h; omega
        · exact Or.inl hs_y
        · dsimp at h; omega
        · exact Or.inr (hq.trans (congrArg (FKVertex.path p') (Fin.ext (by dsimp at hq' ⊢; omega))))
      have hp : c₀.penultimate = .y ∨ c₀.penultimate = .path p' ⟨t - 2, by omega⟩ := by
        rcases hpen_adj with ⟨_, h⟩ | ⟨hp_y, _⟩ | ⟨_, _, h⟩ | ⟨q, hq, hq'⟩
        · dsimp at h; omega
        · exact Or.inl hp_y
        · dsimp at h; omega
        · exact Or.inr (hq.trans (congrArg (FKVertex.path p') (Fin.ext (by dsimp at hq' ⊢; omega))))
      rcases hs with hs | hs <;> rcases hp with hp | hp
      · exact False.elim (hpen_ne_snd (hs.trans hp.symm))
      · exact Or.inl ⟨hs, hp⟩
      · exact Or.inr ⟨hp, hs⟩
      · exact False.elim (hpen_ne_snd (hs.trans hp.symm))
    let c₁ := if c₀.snd = .path p' ⟨t - 2, by omega⟩ then c₀ else c₀.reverse
    have hc₁ : c₁.IsCycle := by
      dsimp only [c₁]; split_ifs
      · exact hc₀
      · exact hc₀.reverse
    have hc₁len : c₁.length = t + 4 := by
      dsimp only [c₁]; split_ifs
      · exact hc₀len
      · simp [hc₀len]
    have hc₁_snd : c₁.snd = .path p' ⟨t - 2, by omega⟩ := by
      dsimp only [c₁]; split_ifs with h
      · exact h
      · rw [Walk.snd_reverse]
        rcases hpair with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h2
        · exact False.elim (h h2)
    have hc₁_pen : c₁.penultimate = .y := by
      dsimp only [c₁]; split_ifs with h
      · rcases hpair with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact False.elim (hpen_ne_snd (h.trans h2.symm))
        · exact h1
      · rw [Walk.penultimate_reverse]
        rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exact False.elim (h h2)
    have hc₁_tail_pen : c₁.tail.penultimate = .y :=
      (Walk.penultimate_tail_eq_penultimate (by omega)).trans hc₁_pen
    let P : (fkGraph t m r).Walk (.path p' ⟨t - 2, by omega⟩) .y :=
      (c₁.tail.dropLast).copy hc₁_snd hc₁_tail_pen
    have hP_path : P.IsPath := (Walk.isPath_copy _ _ _).mpr hc₁.isPath_tail.dropLast
    have h1_tail : c₁.tail.length = t + 3 := by
      have := c₁.length_tail_add_one hc₁.not_nil
      omega
    have htnil : ¬c₁.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      omega
    have hP_len : P.length = t + 2 := by
      have := Walk.length_dropLast_add_one htnil
      simpa [P] using (by omega : c₁.tail.dropLast.length = t + 2)
    have hP_no_last : FKVertex.path p' ⟨t - 1, by omega⟩ ∉ P.support := by
      intro hm
      have hdl : FKVertex.path p' ⟨t - 1, by omega⟩ ∈ c₁.tail.dropLast.support := by
        simpa [P] using hm
      have hnil := hc₁.not_nil
      have hcons : c₁.support = .path p' ⟨t - 1, by omega⟩ :: c₁.tail.support :=
        (c₁.cons_support_tail hnil).symm
      have hlast_eq : (c₁.tail.support).getLast (Walk.support_ne_nil _) =
          .path p' ⟨t - 1, by omega⟩ := by
        simp [Walk.getLast_support]
      have hnd_tail : c₁.tail.support.Nodup := by
        have := hc₁.support_nodup
        rw [hcons, List.tail_cons] at this
        exact this
      rw [Walk.support_dropLast htnil] at hdl
      have hsplit : c₁.tail.support =
          c₁.tail.support.dropLast ++ [c₁.tail.support.getLast (Walk.support_ne_nil _)] :=
        (List.dropLast_append_getLast (Walk.support_ne_nil _)).symm
      rw [hsplit, List.nodup_append] at hnd_tail
      exact hnd_tail.2.2 _ hdl _ (by simp [hlast_eq]) rfl
    have hno_pred : FKVertex.path p' ⟨t - 2 + 1, by omega⟩ ∉ P.support := by
      have ht1 : t - 2 + 1 < t := by omega
      have heq : (FKVertex.path p' ⟨t - 2 + 1, ht1⟩ : FKVertex t m r) =
          FKVertex.path p' ⟨t - 1, by omega⟩ :=
        congrArg (FKVertex.path p') (Fin.ext (by dsimp; omega))
      rwa [heq]
    have hP_len' : P.length = (t - 2) + 4 := by omega
    exact fkGraph_path_suffix_contradiction ht p' (by omega) P hP_path hP_len'
      hno_pred hP_no_last
  · push Not at hnonzero
    have hm1 : m = 1 := by
      have := (hnonzero p i hpi).1
      omega
    have hi0 : i.val = 0 := by
      have := (hnonzero p i hpi).2
      omega
    have hpi0 : FKVertex.path p ⟨0, by omega⟩ ∈ c.support := by
      have heq : (⟨0, by omega⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
      rwa [heq]
    have hno_other_path : ∀ q : Fin m, ∀ j : Fin t,
        FKVertex.path q j ∈ c.support → q = p ∧ j.val = 0 := by
      intro q j hqj
      have hqm : q.val = 0 ∧ p.val = 0 := ⟨by omega, by omega⟩
      have hj0 : j.val = 0 := by
        have := (hnonzero q j hqj).2
        omega
      exact ⟨Fin.ext (hqm.1.trans hqm.2.symm), hj0⟩
    let c' := c.rotate (.path p ⟨0, by omega⟩) hpi0
    have hc' : c'.IsCycle := (Walk.isCycle_rotate hpi0).mpr hc
    have hc'len : c'.length = t + 4 := (c.length_rotate _ hpi0).trans hlen
    have hpen_ne_snd := hc'.snd_ne_penultimate
    have hsnd_adj := c'.adj_snd hc'.not_nil
    have hpen_adj := (fkGraph t m r).adj_symm (c'.adj_penultimate hc'.not_nil)
    have hsnd_mem : c'.snd ∈ c.support :=
      (Walk.mem_support_rotate_iff c _ hpi0).mp (walk_snd_mem_support c')
    have hpen_mem : c'.penultimate ∈ c.support :=
      (Walk.mem_support_rotate_iff c _ hpi0).mp (walk_penultimate_mem_support c')
    have hne_p1 : c'.snd ≠ .path p ⟨1, by omega⟩ := fun h ↦ by
      have := (hno_other_path p ⟨1, by omega⟩ (h ▸ hsnd_mem)).2
      simp at this
    have hpen_ne_p1 : c'.penultimate ≠ .path p ⟨1, by omega⟩ := fun h ↦ by
      have := (hno_other_path p ⟨1, by omega⟩ (h ▸ hpen_mem)).2
      simp at this
    rw [fkGraph_path_adj_iff] at hsnd_adj hpen_adj
    have hs_xz : c'.snd = .x ∨ c'.snd = .z := by
      rcases hsnd_adj with ⟨hs_x, _⟩ | ⟨_, h⟩ | ⟨hs_z, _, _⟩ | ⟨k, hk, hk'⟩
      · exact Or.inl hs_x
      · dsimp at h; omega
      · exact Or.inr hs_z
      · exfalso; apply hne_p1; rw [hk]
        exact congrArg (FKVertex.path p) (Fin.ext (by dsimp at hk' ⊢; omega))
    have hp_xz : c'.penultimate = .x ∨ c'.penultimate = .z := by
      rcases hpen_adj with ⟨hp_x, _⟩ | ⟨_, h⟩ | ⟨hp_z, _, _⟩ | ⟨k, hk, hk'⟩
      · exact Or.inl hp_x
      · dsimp at h; omega
      · exact Or.inr hp_z
      · exfalso; apply hpen_ne_p1; rw [hk]
        exact congrArg (FKVertex.path p) (Fin.ext (by dsimp at hk' ⊢; omega))
    let c₁ := if c'.snd = .x then c' else c'.reverse
    have hc₁ : c₁.IsCycle := by
      dsimp only [c₁]; split_ifs
      · exact hc'
      · exact hc'.reverse
    have hc₁len : c₁.length = t + 4 := by
      dsimp only [c₁]; split_ifs
      · exact hc'len
      · simp [hc'len]
    have hc₁_snd : c₁.snd = .x := by
      dsimp only [c₁]; split_ifs with h
      · exact h
      · rw [Walk.snd_reverse]
        rcases hp_xz with hp' | hp'
        · exact hp'
        · rcases hs_xz with hs' | hs'
          · exact False.elim (h hs')
          · exact False.elim (hpen_ne_snd (hs'.trans hp'.symm))
    have hc₁_pen : c₁.penultimate = .z := by
      dsimp only [c₁]; split_ifs with h
      · rcases hp_xz with hp' | hp'
        · exact False.elim (hpen_ne_snd (h.trans hp'.symm))
        · exact hp'
      · rw [Walk.penultimate_reverse]
        rcases hs_xz with hs' | hs'
        · exact False.elim (h hs')
        · exact hs'
    have hc₁_tail_pen : c₁.tail.penultimate = .z :=
      (Walk.penultimate_tail_eq_penultimate (by omega)).trans hc₁_pen
    let P : (fkGraph t m r).Walk .x .z := (c₁.tail.dropLast).copy hc₁_snd hc₁_tail_pen
    have hP_path : P.IsPath := (Walk.isPath_copy _ _ _).mpr hc₁.isPath_tail.dropLast
    have h1_tail : c₁.tail.length = t + 3 := by
      have := c₁.length_tail_add_one hc₁.not_nil
      omega
    have htnil : ¬c₁.tail.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      omega
    have hP_len : P.length = t + 2 := by
      have := Walk.length_dropLast_add_one htnil
      simpa [P] using (by omega : c₁.tail.dropLast.length = t + 2)
    have hy_in_c : FKVertex.y ∈ c.support := by
      by_contra hy_no
      let f : FKVertex t m r → Option (Fin (t + 3))
        | .x => some ⟨0, by omega⟩
        | .z => some ⟨1, by omega⟩
        | .w => some ⟨2, by omega⟩
        | .path _ _ => some ⟨3, by omega⟩
        | .clique a => some ⟨4 + a.val, by omega⟩
        | .y => none
        | .pend _ => none
      have hinj : ∀ u ∈ c.support.tail, ∃ k : Fin (t + 3), f u = some k := by
        intro u hu
        have hu' := List.mem_of_mem_tail hu
        cases u with
        | x => exact ⟨_, rfl⟩
        | y => exact False.elim (hy_no hu')
        | z => exact ⟨_, rfl⟩
        | w => exact ⟨_, rfl⟩
        | clique a => exact ⟨_, rfl⟩
        | path q j => exact ⟨_, rfl⟩
        | pend j => exact False.elim (hno_pend j hu')
      let S : Finset (Fin (t + 3)) :=
        (c.support.tail.pmap (fun u hu ↦ (hinj u hu).choose) (fun _ hu ↦ hu)).toFinset
      have hcard_tail : c.support.tail.length = t + 4 := by
        rw [List.length_tail, Walk.length_support, hlen]
        omega
      have hnd_pmap : (c.support.tail.pmap (fun u hu ↦ (hinj u hu).choose)
          (fun _ hu ↦ hu)).Nodup := by
        refine hc.support_nodup.pmap fun a ha b hb hab ↦ ?_
        have hfa := (hinj a ha).choose_spec
        have hfb := (hinj b hb).choose_spec
        have hfeq : f a = f b := hfa.trans ((congrArg some hab).trans hfb.symm)
        cases a <;> cases b <;> simp only [f, Option.some.injEq, Fin.ext_iff] at hfeq
        all_goals first
          | rfl
          | (exfalso; omega)
          | exact congrArg FKVertex.clique (Fin.ext (by omega))
          | (have ha' := hno_other_path _ _ (List.mem_of_mem_tail ha)
             have hb' := hno_other_path _ _ (List.mem_of_mem_tail hb)
             exact congrArg₂ FKVertex.path (ha'.1.trans hb'.1.symm)
               (Fin.ext (ha'.2.trans hb'.2.symm)))
          | exact False.elim (hy_no (List.mem_of_mem_tail ha))
          | exact False.elim (hy_no (List.mem_of_mem_tail hb))
          | exact False.elim (hno_pend _ (List.mem_of_mem_tail ha))
          | exact False.elim (hno_pend _ (List.mem_of_mem_tail hb))
      have hlen_le : c.support.tail.length ≤ t + 3 := by
        calc c.support.tail.length
            = (c.support.tail.pmap (fun u hu ↦ (hinj u hu).choose)
                (fun _ hu ↦ hu)).length := (List.length_pmap).symm
          _ = S.card := (List.toFinset_card_of_nodup hnd_pmap).symm
          _ ≤ Fintype.card (Fin (t + 3)) := Finset.card_le_univ S
          _ = t + 3 := Fintype.card_fin _
      omega
    have hy_in_P : FKVertex.y ∈ P.support := by
      have hy_in_c₁ : FKVertex.y ∈ c₁.support := by
        have h1 : FKVertex.y ∈ c'.support := (Walk.mem_support_rotate_iff c _ hpi0).mpr hy_in_c
        dsimp only [c₁]; split_ifs
        · exact h1
        · exact Walk.support_reverse c' ▸ List.mem_reverse.mpr h1
      have hcons : c₁.support = .path p ⟨0, by omega⟩ :: c₁.tail.support :=
        (c₁.cons_support_tail hc₁.not_nil).symm
      have hy_in_tail : FKVertex.y ∈ c₁.tail.support := by
        rw [hcons, List.mem_cons] at hy_in_c₁
        exact hy_in_c₁.resolve_left (by simp)
      have hdl : FKVertex.y ∈ c₁.tail.support.dropLast := by
        have hsplit := List.dropLast_append_getLast (Walk.support_ne_nil c₁.tail)
        rw [← hsplit, List.mem_append, List.mem_singleton] at hy_in_tail
        have hlast : c₁.tail.support.getLast (Walk.support_ne_nil c₁.tail) =
            .path p ⟨0, by omega⟩ := by
          simp [Walk.getLast_support]
        rw [hlast] at hy_in_tail
        exact hy_in_tail.resolve_right (by simp)
      rw [← Walk.support_dropLast htnil] at hdl
      simpa [P] using hdl
    let P₁ := P.takeUntil .y hy_in_P
    let P₂ := P.dropUntil .y hy_in_P
    have hP₁_nil : ¬P₁.Nil := fun hn ↦ by cases hn
    have hP₂_nil : ¬P₂.Nil := fun hn ↦ by cases hn
    have hP₁_adj : (fkGraph t m r).Adj P₁.penultimate .y := P₁.adj_penultimate hP₁_nil
    have hP₂_adj : (fkGraph t m r).Adj .y P₂.snd := P₂.adj_snd hP₂_nil
    have hP₁_pen_mem : P₁.penultimate ∈ c.support := by
      have hm : P₁.penultimate ∈ P.support :=
        Walk.support_takeUntil_subset_support P hy_in_P (walk_penultimate_mem_support P₁)
      have hm' : P₁.penultimate ∈ c₁.tail.support :=
        List.dropLast_subset _ (Walk.support_dropLast htnil ▸ by simpa [P] using hm)
      have hm'' : P₁.penultimate ∈ c₁.support :=
        c₁.cons_support_tail hc₁.not_nil ▸ List.mem_cons_of_mem _ hm'
      have hm''' : P₁.penultimate ∈ c'.support := by
        dsimp only [c₁] at hm''; split_ifs at hm''
        · exact hm''
        · exact List.mem_reverse.mp (Walk.support_reverse c' ▸ hm'')
      exact (Walk.mem_support_rotate_iff c _ hpi0).mp hm'''
    have hP₂_snd_mem : P₂.snd ∈ c.support := by
      have hm : P₂.snd ∈ P.support :=
        Walk.support_dropUntil_subset_support P hy_in_P (walk_snd_mem_support P₂)
      have hm' : P₂.snd ∈ c₁.tail.support :=
        List.dropLast_subset _ (Walk.support_dropLast htnil ▸ by simpa [P] using hm)
      have hm'' : P₂.snd ∈ c₁.support :=
        c₁.cons_support_tail hc₁.not_nil ▸ List.mem_cons_of_mem _ hm'
      have hm''' : P₂.snd ∈ c'.support := by
        dsimp only [c₁] at hm''; split_ifs at hm''
        · exact hm''
        · exact List.mem_reverse.mp (Walk.support_reverse c' ▸ hm'')
      exact (Walk.mem_support_rotate_iff c _ hpi0).mp hm'''
    have hpen_xz : P₁.penultimate = .x ∨ P₁.penultimate = .z := by
      have := (fkGraph t m r).adj_symm hP₁_adj
      rw [fkGraph_y_adj_iff] at this
      rcases this with hx | hz | ⟨q, i, heq, hi⟩
      · exact Or.inl hx
      · exact Or.inr hz
      · exfalso
        have := (hno_other_path q i (heq ▸ hP₁_pen_mem)).2
        omega
    have hsnd_xz : P₂.snd = .x ∨ P₂.snd = .z := by
      rw [fkGraph_y_adj_iff] at hP₂_adj
      rcases hP₂_adj with hx | hz | ⟨q, i, heq, hi⟩
      · exact Or.inl hx
      · exact Or.inr hz
      · exfalso
        have := (hno_other_path q i (heq ▸ hP₂_snd_mem)).2
        omega
    have hP₁_ne_z : P₁.penultimate ≠ .z := fun h ↦ by
      have hz_mem : FKVertex.z ∈ P₁.support := h ▸ walk_penultimate_mem_support P₁
      have hnd := hP_path.support_nodup
      have hsplit := P.take_spec hy_in_P
      have hsupp : P.support = P₁.support ++ P₂.support.tail := by
        rw [← hsplit, Walk.support_append]
      rw [hsupp, List.nodup_append] at hnd
      have hz_tail : FKVertex.z ∈ P₂.support.tail := by
        have hm := Walk.end_mem_support P₂
        rw [← P₂.cons_support_tail hP₂_nil, List.mem_cons] at hm
        rw [← P₂.support_tail_of_not_nil hP₂_nil]
        exact hm.resolve_left (by simp)
      exact hnd.2.2 .z hz_mem .z hz_tail rfl
    have hP₂_ne_x : P₂.snd ≠ .x := fun h ↦ by
      have hx_mem : FKVertex.x ∈ P₂.support.tail := by
        have hm := walk_snd_mem_support P₂
        rw [← P₂.cons_support_tail hP₂_nil, List.mem_cons] at hm
        rw [← P₂.support_tail_of_not_nil hP₂_nil, ← h]
        exact hm.resolve_left (by simp [h])
      have hx_mem₁ : FKVertex.x ∈ P₁.support := Walk.start_mem_support P₁
      have hnd := hP_path.support_nodup
      have hsplit := P.take_spec hy_in_P
      have hsupp : P.support = P₁.support ++ P₂.support.tail := by
        rw [← hsplit, Walk.support_append]
      rw [hsupp, List.nodup_append] at hnd
      exact hnd.2.2 .x hx_mem₁ .x hx_mem rfl
    have hP₁_x : P₁.penultimate = .x := hpen_xz.resolve_right hP₁_ne_z
    have hP₂_z : P₂.snd = .z := hsnd_xz.resolve_left hP₂_ne_x
    have hP₁_len1 : P₁.length = 1 := by
      have hP₁_path : P₁.IsPath := hP_path.takeUntil hy_in_P
      have haux : ∀ (Q : (fkGraph t m r).Walk .x .y), Q.IsPath → Q.penultimate = .x →
          Q.length = 1 := by
        intro Q hQ hQpen
        cases Q with
        | @cons _ _ _ _ rest =>
          cases rest with
          | nil => rfl
          | @cons _ _ _ _ rest₂ =>
            exfalso
            rw [Walk.penultimate_cons_of_not_nil _ _ Walk.not_nil_cons] at hQpen
            have hx : FKVertex.x ∈ (Walk.cons ‹_› rest₂).support :=
              hQpen ▸ walk_penultimate_mem_support _
            have hnd := hQ.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hx
      exact haux P₁ hP₁_path hP₁_x
    have hP₂_len1 : P₂.length = 1 := by
      have hP₂_path : P₂.IsPath := hP_path.dropUntil hy_in_P
      have haux : ∀ (Q : (fkGraph t m r).Walk .y .z), Q.IsPath → Q.snd = .z →
          Q.length = 1 := by
        intro Q hQ hQsnd
        cases Q with
        | @cons _ _ _ _ rest =>
          rw [Walk.snd_cons] at hQsnd
          subst hQsnd
          cases rest with
          | nil => rfl
          | @cons _ _ _ _ rest₂ =>
            exfalso
            have hz : FKVertex.z ∈ rest₂.support := Walk.end_mem_support _
            have hnd := hQ.of_cons.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 hz
      exact haux P₂ hP₂_path hP₂_z
    have hsum_len : P.length = P₁.length + P₂.length := by
      have hsp := congrArg Walk.length (P.take_spec hy_in_P)
      rw [Walk.length_append] at hsp
      exact hsp.symm
    omega

end FurediKimInternal

end SimpleGraph
