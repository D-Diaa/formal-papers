module

public import PaperLib.GroupTheory.Semigroup.PlanarDiagram

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Quotient

/-!
# Vertex-Purity Transition Counting and Dipole Cancellation in Planar `R`-Diagrams

This module establishes the corner-alternation balance, interior dipole extraction, and dipole
elimination steps on planar `R`-diagrams for cycle-free positive semigroup presentations,
culminating in `PresentedSemigroup.toPresentedGroup_ne_one_of_isCycleFree`: no element of a
cycle-free presented semigroup maps to `1` in its presented group.

## Main declarations

- `PresentedSemigroup.PlanarMap.IsVertexPure`: predicate asserting that all darts in the vertex
  orbit of `d` under `M.σ` have the same orientation `M.dir`.
- `PresentedSemigroup.PlanarMap.numTransitions`: number of orientation transitions along the cycle
  orbit of a dart under a permutation on `M.D`.
- `PresentedSemigroup.PlanarMap.dualWordMap`: orientation-reversed combinatorial map keeping `α`,
  `σ`, and `lbl` fixed while negating `dir`.
- `PresentedSemigroup.PlanarMap.pure_interior_vertex_has_dipole`: any pure interior vertex in a
  planar `R`-diagram over a cycle-free presentation `R` admits an adjacent opposite `R`-relator
  dipole edge.
- `PresentedSemigroup.PlanarMap.eliminate_dipole_edge`: merges and zips an interior dipole edge to
  produce a strictly smaller planar `R`-diagram with the same outer `faceWord`.
- `PresentedSemigroup.PlanarMap.no_posWord_relDiagram`: no planar `R`-diagram over a cycle-free
  presentation has a purely positive outer `faceWord`.
- `PresentedSemigroup.toPresentedGroup_ne_one_of_isCycleFree`: for any cycle-free positive semigroup
  presentation `R`, every element `s : PresentedSemigroup R` satisfies `toPresentedGroup R s ≠ 1`.
-/

@[expose] public section

universe u

namespace PresentedSemigroup.PlanarMap

section Helpers

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

private lemma perm_apply_inv_self {D : Type*} (f : Equiv.Perm D) (x : D) : f (f⁻¹ x) = x := by
  change (f * f⁻¹) x = x; simp

private lemma perm_inv_pow_pred {D : Type*} (f : Equiv.Perm D) (s d : D) {k : ℕ}
    (hk : 0 < k) (h : (f ^ k) s = d) : f⁻¹ d = (f ^ (k - 1)) s :=
  f.injective (by
    rw [perm_apply_inv_self, ← h, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk])

private lemma pow_conj' {D₁ D₂ : Type*} (f : Equiv.Perm D₁) (g : Equiv.Perm D₂)
    (ψ : D₁ → D₂) (hψ : ∀ x, ψ (f x) = g (ψ x)) (n : ℕ) (x : D₁) :
    ψ ((f ^ n) x) = (g ^ n) (ψ x) := by
  induction n with
  | zero => rfl
  | succ n' ih => rw [pow_succ', Equiv.Perm.mul_apply, hψ, ih, pow_succ', Equiv.Perm.mul_apply]

/-- Applying `FreeGroup.invRev` to `posWord w` yields `negWord w`. -/
lemma invRev_pos (w : FreeSemigroup X) : FreeGroup.invRev (posWord w) = negWord w := by
  change ((w.toList.map fun x ↦ (x, true)).map fun p ↦ (p.1, !p.2)).reverse = _
  rw [List.map_map]; rfl

/-- Applying `FreeGroup.invRev` to `negWord w` yields `posWord w`. -/
lemma invRev_neg (w : FreeSemigroup X) : FreeGroup.invRev (negWord w) = posWord w := by
  rw [← invRev_pos w, FreeGroup.invRev_invRev]

/-- Face-cycle length of a dart whose `faceWord` is `posWord u ++ negWord v`. -/
lemma cycleLen_of_pos_neg {M : CMap X} {d : M.D} {u v : FreeSemigroup X}
    (hfw : faceWord M d = posWord u ++ negWord v) : cycleLen M.φ d = u.length + v.length := by
  have := congrArg List.length hfw
  rwa [faceWord_length, List.length_append, posWord_length, negWord_length] at this

/-- Indexing along the `φ`-orbit of a `posWord u ++ negWord v` face. -/
lemma get_of_pos_neg {M : CMap X} {d : M.D} {u v : FreeSemigroup X}
    (hfw : faceWord M d = posWord u ++ negWord v) (t : ℕ) (ht : t < cycleLen M.φ d) :
    (M.lbl ((M.φ ^ t) d), M.dir ((M.φ ^ t) d)) =
      (posWord u ++ negWord v)[t]'(by rw [← hfw, faceWord_length]; exact ht) := by
  rw [← faceWord_getElem M d t (by rw [faceWord_length]; exact ht)]; congr 1

/-- Orientation of the `k`-th dart along a `posWord u ++ negWord v` face. -/
lemma dir_of_pos_neg {M : CMap X} {d : M.D} {u v : FreeSemigroup X}
    (hfw : faceWord M d = posWord u ++ negWord v) (k : ℕ) (hk : k < cycleLen M.φ d) :
    M.dir ((M.φ ^ k) d) = decide (k < u.length) := by
  have hd := congrArg Prod.snd (get_of_pos_neg hfw k hk); dsimp only at hd; rw [hd]
  by_cases hi : k < u.length
  · rw [List.getElem_append_left (by rw [posWord_length]; exact hi), posWord_getElem]; simp [hi]
  · rw [List.getElem_append_right (by rw [posWord_length]; omega), negWord_getElem]; simp [hi]

/-- Applying `M.φ` to `M.α x` recovers `M.σ x`. -/
lemma φ_α_eq_σ (M : CMap X) (x : M.D) : M.φ (M.α x) = M.σ x := by
  change M.σ (M.α (M.α x)) = M.σ x; rw [M.α_apply_α]

private lemma φ_inv_σ_eq_α (M : CMap X) (x : M.D) : M.φ⁻¹ (M.σ x) = M.α x :=
  M.φ.injective (by rw [perm_apply_inv_self, φ_α_eq_σ])

end Helpers

section TransitionCounting

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-- A vertex orbit (represented by dart `d`) is pure if every dart in the `M.σ`-cycle of `d` has
the same orientation `M.dir`. -/
def IsVertexPure (M : CMap X) (d : M.D) : Prop :=
  ∀ e : M.D, M.σ.SameCycle d e → M.dir e = M.dir d

/-- Definitional unfolding of `IsVertexPure`. -/
lemma isVertexPure_def (M : CMap X) (d : M.D) :
    IsVertexPure M d ↔ ∀ e : M.D, M.σ.SameCycle d e → M.dir e = M.dir d :=
  Iff.rfl

/-- Number of orientation transitions `M.dir e ≠ M.dir (τ e)` along the `τ`-cycle of `d`. -/
noncomputable def numTransitions (M : CMap X) (τ : Equiv.Perm M.D) (d : M.D) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin (cycleLen τ d) ↦
    M.dir ((τ ^ i.1) d) ≠ M.dir ((τ ^ ((i.1 + 1) % cycleLen τ d)) d)).card

/-- Definitional unfolding of `numTransitions`. -/
lemma numTransitions_def (M : CMap X) (τ : Equiv.Perm M.D) (d : M.D) :
    numTransitions M τ d = by
      classical
      exact (Finset.univ.filter fun i : Fin (cycleLen τ d) ↦
        M.dir ((τ ^ i.1) d) ≠ M.dir ((τ ^ ((i.1 + 1) % cycleLen τ d)) d)).card :=
  rfl

private lemma numTransitions_even (M : CMap X) (τ : Equiv.Perm M.D) (d : M.D) :
    Even (numTransitions M τ d) := by
  classical
  exact even_card_bool_transitions (cycleLen_pos τ d) fun i ↦ M.dir ((τ ^ i.1) d)

/-- Expresses `numTransitions M τ d` as the cardinality of transition darts in the `τ`-cycle of
`d`. -/
lemma numTransitions_eq_card_sameCycle (M : CMap X) (τ : Equiv.Perm M.D) (d : M.D) :
    numTransitions M τ d = by
      classical
      exact (Finset.univ.filter
        fun e : M.D ↦ τ.SameCycle d e ∧ M.dir e ≠ M.dir (τ e)).card := by
  classical
  refine Finset.card_bij (fun i _ ↦ (τ ^ i.1) d) (fun i hi ↦ ?_)
    (fun i _ j _ h ↦ pow_inj_on_fin_cycleLen τ d h) fun e he ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨⟨(i.1 : ℕ), by simp⟩, by
      rwa [← Equiv.Perm.mul_apply, ← pow_succ', ← pow_mod_cycleLen τ d (i.1 + 1)]⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen τ d e).mp he.1
    refine ⟨i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pow_mod_cycleLen τ d (i.1 + 1), pow_succ', Equiv.Perm.mul_apply]; exact he.2

private lemma numTransitions_eq_of_sameCycle (M : CMap X) (τ : Equiv.Perm M.D) {d e : M.D}
    (h : τ.SameCycle d e) : numTransitions M τ d = numTransitions M τ e := by
  classical
  rw [numTransitions_eq_card_sameCycle, numTransitions_eq_card_sameCycle]
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hx, hd⟩ ↦ ⟨h.symm.trans hx, hd⟩,
    fun ⟨hx, hd⟩ ↦ ⟨h.trans hx, hd⟩⟩

private lemma sum_numTransitions_eq_total (M : CMap X) (τ : Equiv.Perm M.D)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid τ))] :
    ∑ c : Quotient (Equiv.Perm.SameCycle.setoid τ),
        Quotient.lift (numTransitions M τ)
          (fun _ _ h ↦ numTransitions_eq_of_sameCycle M τ h) c =
      (Finset.univ.filter fun e : M.D ↦ M.dir e ≠ M.dir (τ e)).card := by
  classical
  have hpart : ∀ c : Quotient (Equiv.Perm.SameCycle.setoid τ),
      Quotient.lift (numTransitions M τ)
          (fun _ _ h ↦ numTransitions_eq_of_sameCycle M τ h) c =
        (Finset.univ.filter fun e : M.D ↦
          Quotient.mk (Equiv.Perm.SameCycle.setoid τ) e = c ∧
            M.dir e ≠ M.dir (τ e)).card := by
    intro c; induction c using Quotient.ind with | _ d =>
    rw [Quotient.lift_mk, numTransitions_eq_card_sameCycle]
    congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hs, hd⟩ ↦ ⟨Quotient.sound hs.symm, hd⟩,
      fun ⟨hq, hd⟩ ↦ ⟨(Quotient.exact hq).symm, hd⟩⟩
  simp_rw [hpart]
  rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))]
  congr 1; ext e; simp

private lemma total_σ_transitions_add_φ_transitions (M : CMap X) :
    (Finset.univ.filter fun e : M.D ↦ M.dir e ≠ M.dir (M.σ e)).card +
      (Finset.univ.filter fun e : M.D ↦ M.dir e ≠ M.dir (M.φ e)).card = Fintype.card M.D := by
  classical
  have hbij : (Finset.univ.filter fun e : M.D ↦ M.dir e ≠ M.dir (M.φ e)).card =
      (Finset.univ.filter fun e : M.D ↦ M.dir e = M.dir (M.σ e)).card := by
    refine Finset.card_bij (fun e _ ↦ M.α e) (fun e he ↦ ?_)
      (fun _ _ _ _ h ↦ M.α.injective h) fun e he ↦ ⟨M.α e, ?_, M.α_apply_α e⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [M.hdir, show M.σ (M.α e) = M.φ e from rfl]
      cases h1 : M.dir e <;> cases h2 : M.dir (M.φ e) <;> simp_all
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      rw [M.hdir, φ_α_eq_σ]; cases h1 : M.dir e <;> cases h3 : M.dir (M.σ e) <;> simp_all
  rw [hbij, ← Finset.card_union_of_disjoint]
  · convert Finset.card_univ (α := M.D); ext e; simp [em']
  · rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma numTransitions_φ_of_isRelFace {M : CMap X} {d : M.D} (h : IsRelFace R M d) :
    numTransitions M M.φ d = 2 := by
  classical
  obtain ⟨s, hds, p, q, _, hfw⟩ := h
  rw [numTransitions_eq_of_sameCycle M M.φ hds]; unfold numTransitions
  have hlen := cycleLen_of_pos_neg hfw
  have hp := freeSemigroup_length_pos p; have hq := freeSemigroup_length_pos q
  let i₁ : Fin (cycleLen M.φ s) := ⟨p.length - 1, by omega⟩
  let i₂ : Fin (cycleLen M.φ s) := ⟨p.length + q.length - 1, by omega⟩
  have hset : (Finset.univ.filter fun i : Fin (cycleLen M.φ s) ↦
      M.dir ((M.φ ^ i.1) s) ≠
        M.dir ((M.φ ^ ((i.1 + 1) % cycleLen M.φ s)) s)) = {i₁, i₂} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [dir_of_pos_neg hfw i.1 i.2, dir_of_pos_neg hfw _ (Nat.mod_lt _ (cycleLen_pos M.φ s))]
    refine ⟨fun hne_b ↦ ?_, ?_⟩
    · by_cases hlast : i.1 + 1 = cycleLen M.φ s
      · exact Or.inr (Fin.ext (by dsimp [i₂]; omega))
      · rw [Nat.mod_eq_of_lt (by omega)] at hne_b
        by_cases hlt : i.1 < p.length
        · by_cases hlt1 : i.1 + 1 < p.length
          · simp [hlt, hlt1] at hne_b
          · exact Or.inl (Fin.ext (by dsimp [i₁]; omega))
        · simp [hlt, show ¬ (i.1 + 1 < p.length) by omega] at hne_b
    · rintro (rfl | rfl)
      · dsimp [i₁]; rw [show p.length - 1 + 1 = p.length by omega, Nat.mod_eq_of_lt (by omega)]
        simp [show p.length - 1 < p.length by omega]
      · dsimp [i₂]
        rw [show p.length + q.length - 1 + 1 = cycleLen M.φ s by omega, Nat.mod_self]
        simp [hp, show ¬ (p.length + q.length - 1 < p.length) by omega]
  rw [hset, Finset.card_pair fun heq ↦ by
    have := congrArg Fin.val heq; dsimp [i₁, i₂] at this; omega]

private lemma numTransitions_φ_posWord_append_negWord {M : CMap X} {d₀ : M.D}
    {u v : FreeSemigroup X} (hfw : faceWord M d₀ = posWord u ++ negWord v) :
    numTransitions M M.φ d₀ = 2 :=
  numTransitions_φ_of_isRelFace (R := {(u, v)}) ⟨d₀, .rfl, u, v, Or.inl rfl, hfw⟩

private lemma numTransitions_σ_eq_zero_iff (M : CMap X) (d : M.D) :
    numTransitions M M.σ d = 0 ↔ IsVertexPure M d := by
  classical
  unfold numTransitions IsVertexPure
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h e he ↦ ?_, fun h i _ ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen M.σ d e).mp he
    have hstep : ∀ k ≤ i.1, M.dir ((M.σ ^ k) d) = M.dir d := fun k ↦ by
      induction k with
      | zero => intro _; rfl
      | succ k' ih =>
        intro hk; have h' := not_not.mp (h (Finset.mem_univ ⟨k', by omega⟩))
        dsimp only at h'; rw [Nat.mod_eq_of_lt (by omega)] at h'
        exact h'.symm.trans (ih (by omega))
    exact hstep i.1 le_rfl
  · rw [not_not, h _ ⟨(i.1 : ℕ), by simp⟩, h _ ⟨((i.1 + 1) % cycleLen M.σ d : ℕ),
      DFunLike.congr_fun (zpow_natCast M.σ ((i.1 + 1) % cycleLen M.σ d)) d⟩]

private lemma two_le_numTransitions_σ_of_not_pure {M : CMap X} {d : M.D}
    (h : ¬ IsVertexPure M d) : 2 ≤ numTransitions M M.σ d := by
  have hne : numTransitions M M.σ d ≠ 0 :=
    fun h0 ↦ h ((numTransitions_σ_eq_zero_iff M d).mp h0)
  obtain ⟨k, hk⟩ := numTransitions_even M M.σ d; omega

private noncomputable def numPureVertices (M : CMap X) : ℕ := by
  classical
  exact Fintype.card {c : Quotient (Equiv.Perm.SameCycle.setoid M.σ) //
    Quotient.lift (numTransitions M M.σ)
      (fun _ _ h ↦ numTransitions_eq_of_sameCycle M M.σ h) c = 0}

private lemma pureVertices_balance {M : CMap X} {d₀ : M.D} (hM : IsRelDiagram R M d₀) :
    numTransitions M M.φ d₀ + 2 ≤ 2 * numPureVertices M ∧
      (2 * numPureVertices M = numTransitions M M.φ d₀ + 2 →
        ∀ d : M.D, ¬ IsVertexPure M d → numTransitions M M.σ d = 2) := by
  classical
  let fV : Quotient (Equiv.Perm.SameCycle.setoid M.σ) → ℕ :=
    Quotient.lift (numTransitions M M.σ) fun _ _ h ↦ numTransitions_eq_of_sameCycle M M.σ h
  let fF : Quotient (Equiv.Perm.SameCycle.setoid M.φ) → ℕ :=
    Quotient.lift (numTransitions M M.φ) fun _ _ h ↦ numTransitions_eq_of_sameCycle M M.φ h
  let c₀ : Quotient (Equiv.Perm.SameCycle.setoid M.φ) := Quotient.mk _ d₀
  have hnumF : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid M.φ)) = numCycles M.φ :=
    Fintype.card_congr (Equiv.refl _)
  have hnumV : Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid M.σ)) = numCycles M.σ :=
    Fintype.card_congr (Equiv.refl _)
  have hsumF : ∑ c, fF c + 2 = 2 * numCycles M.φ + numTransitions M M.φ d₀ := by
    have hinner : ∀ c ∈ Finset.univ.erase c₀, fF c = 2 := fun c hc ↦ by
      have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
      induction c using Quotient.ind with | _ d =>
      exact numTransitions_φ_of_isRelFace (hM.2 d fun h ↦ hne (Quotient.sound h.symm))
    rw [← Finset.add_sum_erase Finset.univ fF (Finset.mem_univ c₀), Finset.sum_congr rfl hinner,
      Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ, hnumF]
    have hpos : 1 ≤ numCycles M.φ := hnumF ▸ Fintype.card_pos_iff.mpr ⟨c₀⟩
    change numTransitions M M.φ d₀ + (numCycles M.φ - 1) * 2 + 2 = _; omega
  let P := Finset.univ.filter fun c ↦ fV c = 0
  let Q := Finset.univ.filter fun c ↦ fV c ≠ 0
  have hP_eq : P.card = numPureVertices M :=
    (Fintype.card_subtype (fun c ↦ fV c = 0)).symm.trans (Fintype.card_congr (Equiv.refl _))
  have hQge2 : ∀ c ∈ Q, 2 ≤ fV c := fun c hc ↦ by
    have hne : fV c ≠ 0 := (Finset.mem_filter.mp hc).2
    induction c using Quotient.ind with | _ d =>
    exact two_le_numTransitions_σ_of_not_pure fun hp ↦
      hne ((numTransitions_σ_eq_zero_iff M d).mpr hp)
  have hcard : P.card + Q.card = numCycles M.σ := by
    simpa only [Finset.card_univ, hnumV] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun c ↦ fV c = 0)
  have hsumV : ∑ c, fV c = (∑ c ∈ Q, (fV c - 2)) + 2 * (numCycles M.σ - P.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c ↦ fV c = 0) fV,
      Finset.sum_eq_zero fun c hc ↦ (Finset.mem_filter.mp hc).2, zero_add,
      Finset.sum_congr rfl fun c hc ↦ (Nat.sub_add_cancel (hQge2 c hc)).symm,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
      show Q.card = numCycles M.σ - P.card by omega]
  have htot : ∑ c, fV c + ∑ c, fF c = Fintype.card M.D := by
    rw [sum_numTransitions_eq_total M M.σ, sum_numTransitions_eq_total M M.φ]
    exact total_σ_transitions_add_φ_transitions M
  have heul := hM.1.2
  refine ⟨by omega, fun htight d hnp ↦ ?_⟩
  have hsum0 : ∑ c ∈ Q, (fV c - 2) = 0 := by omega
  have hmemQ : Quotient.mk (Equiv.Perm.SameCycle.setoid M.σ) d ∈ Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦
      hnp ((numTransitions_σ_eq_zero_iff M d).mp h0)⟩
  have h0 := Finset.sum_eq_zero_iff.mp hsum0 _ hmemQ; have h2 := hQge2 _ hmemQ
  dsimp only [fV, Quotient.lift_mk] at h0 h2; omega

private lemma exists_pure_vertex {M : CMap X} {d₀ : M.D} (hM : IsRelDiagram R M d₀) :
    ∃ v : M.D, IsVertexPure M v := by
  classical
  have hlb := (pureVertices_balance hM).1
  have hpos : 0 < numPureVertices M := by omega
  unfold numPureVertices at hpos
  obtain ⟨⟨c, hc⟩⟩ := Fintype.card_pos_iff.mp hpos
  induction c using Quotient.ind with | _ v =>
  exact ⟨v, (numTransitions_σ_eq_zero_iff M v).mp hc⟩

private lemma exists_pure_vertex_not_sameCycle_two {M : CMap X} (u₁ u₂ : M.D)
    (h3 : 3 ≤ numPureVertices M) :
    ∃ v : M.D, IsVertexPure M v ∧ ¬ M.σ.SameCycle u₁ v ∧ ¬ M.σ.SameCycle u₂ v := by
  classical
  let PSub := {c : Quotient (Equiv.Perm.SameCycle.setoid M.σ) //
    Quotient.lift (numTransitions M M.σ)
      (fun _ _ h ↦ numTransitions_eq_of_sameCycle M M.σ h) c = 0}
  have h3' : 3 ≤ Fintype.card PSub := by
    unfold numPureVertices at h3; exact h3.trans_eq (Fintype.card_congr (Equiv.refl _))
  by_contra hall; push Not at hall
  have hle_bool : Fintype.card PSub ≤ Fintype.card Bool := by
    by_cases hemp : IsEmpty PSub
    · rw [@Fintype.card_eq_zero PSub _ hemp]; decide
    · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hemp
      let f : Bool → PSub := fun b ↦
        if b then if h1 : ∃ x : PSub, x.1 = Quotient.mk _ u₁ then Classical.choose h1 else x₀
        else if h2 : ∃ x : PSub, x.1 = Quotient.mk _ u₂ then Classical.choose h2 else x₀
      refine Fintype.card_le_of_surjective f fun ⟨c, hc⟩ ↦ ?_
      induction c using Quotient.ind with | _ v =>
      by_cases hv1 : M.σ.SameCycle u₁ v
      · have hex1 : ∃ x : PSub, x.1 = Quotient.mk _ u₁ :=
          ⟨⟨Quotient.mk _ v, hc⟩, Quotient.sound hv1.symm⟩
        exact ⟨true, Subtype.ext (by
          simp only [f, ↓reduceIte, hex1]
          exact (Classical.choose_spec hex1).trans (Quotient.sound hv1))⟩
      · have hv2 := hall v ((numTransitions_σ_eq_zero_iff M v).mp hc) hv1
        have hex2 : ∃ x : PSub, x.1 = Quotient.mk _ u₂ :=
          ⟨⟨Quotient.mk _ v, hc⟩, Quotient.sound hv2.symm⟩
        exact ⟨false, Subtype.ext (by
          simp only [f, Bool.false_eq_true, ↓reduceIte, hex2]
          exact (Classical.choose_spec hex2).trans (Quotient.sound hv2))⟩
  have : Fintype.card PSub ≤ 2 := by simpa using hle_bool
  omega

private lemma isVertexPure_of_forall_sameCycle_or {M : CMap X} {x y : M.D}
    (h2 : 2 ≤ numPureVertices M)
    (hcov : ∀ w : M.D, IsVertexPure M w → M.σ.SameCycle x w ∨ M.σ.SameCycle y w) :
    IsVertexPure M x := by
  classical
  by_contra hnp
  have hle1 : numPureVertices M ≤ 1 := by
    unfold numPureVertices
    refine Fintype.card_le_one_iff.mpr fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ Subtype.ext ?_
    induction c₁ using Quotient.ind with | _ v₁ =>
    induction c₂ using Quotient.ind with | _ v₂ =>
    have hp1 := (numTransitions_σ_eq_zero_iff M v₁).mp hc₁
    have hp2 := (numTransitions_σ_eq_zero_iff M v₂).mp hc₂
    have h1' : M.σ.SameCycle y v₁ := (hcov v₁ hp1).resolve_left fun hs ↦
      hnp fun z hz ↦ (hp1 z (hs.symm.trans hz)).trans (hp1 x hs.symm).symm
    have h2' : M.σ.SameCycle y v₂ := (hcov v₂ hp2).resolve_left fun hs ↦
      hnp fun z hz ↦ (hp2 z (hs.symm.trans hz)).trans (hp2 x hs.symm).symm
    exact Quotient.sound (h1'.symm.trans h2')
  omega

/-- When every pure vertex of a `posWord u ++ negWord v` planar `R`-diagram lies in the `σ`-orbit
of `d₀` or `(M.φ ^ u.length) d₀`, both boundary transition vertices are pure and every non-pure
vertex has exactly `2` `σ`-transitions. -/
lemma boundary_pure_and_transitions_of_forall_sameCycle_or {M : CMap X} {d₀ : M.D}
    {u v : FreeSemigroup X} (hM : IsRelDiagram R M d₀)
    (hfw : faceWord M d₀ = posWord u ++ negWord v)
    (hcov : ∀ vp : M.D, IsVertexPure M vp →
      M.σ.SameCycle d₀ vp ∨ M.σ.SameCycle ((M.φ ^ u.length) d₀) vp) :
    IsVertexPure M d₀ ∧ IsVertexPure M ((M.φ ^ u.length) d₀) ∧
      (∀ x : M.D, ¬ IsVertexPure M x → numTransitions M M.σ x = 2) := by
  have hnt_d := numTransitions_φ_posWord_append_negWord hfw
  have hbal := pureVertices_balance hM; rw [hnt_d] at hbal
  have hcard_le2 : numPureVertices M ≤ 2 := by
    by_contra h3
    obtain ⟨vp, hpure, h1, h2⟩ :=
      exists_pure_vertex_not_sameCycle_two d₀ ((M.φ ^ u.length) d₀) (by omega)
    exact (hcov vp hpure).elim h1 h2
  have h2 : 2 ≤ numPureVertices M := by omega
  exact ⟨isVertexPure_of_forall_sameCycle_or h2 hcov,
    isVertexPure_of_forall_sameCycle_or h2 fun w hw ↦ (hcov w hw).symm,
    hbal.2 (by omega)⟩

end TransitionCounting

section DipoleCancellation

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-- Normalizes an `R`-relator face at a dart `d` where `M.dir` switches from `false` to `true`. -/
lemma isRelFace_of_false_to_true {M : CMap X} {d : M.D} (hrel : IsRelFace R M d)
    (hd : M.dir d = true) (hprev : M.dir (M.φ⁻¹ d) = false) :
    ∃ p q : FreeSemigroup X, SymRel R p q ∧
      faceWord M d = posWord p ++ negWord q ∧
      M.lbl d = p.firstLetter ∧ M.lbl (M.φ⁻¹ d) = q.firstLetter := by
  obtain ⟨s, hds, p, q, hpq, hfw⟩ := hrel
  have hlen := cycleLen_of_pos_neg hfw
  have hp := freeSemigroup_length_pos p; have hq := freeSemigroup_length_pos q
  obtain ⟨i, hi⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ s d).mp hds.symm
  have hi_lt_p : i.1 < p.length := by
    have := dir_of_pos_neg hfw i.1 i.2; rw [hi, hd] at this; simpa using this.symm
  have hi_eq0 : i.1 = 0 := by
    by_contra hne0
    have := dir_of_pos_neg hfw (i.1 - 1) (by omega)
    rw [← perm_inv_pow_pred M.φ s d (by omega) hi, hprev] at this
    simp [show i.1 - 1 < p.length by omega] at this
  have hds_eq : d = s := by rw [← hi, hi_eq0, pow_zero, Equiv.Perm.one_apply]
  subst hds_eq; refine ⟨p, q, hpq, hfw, ?_, ?_⟩
  · have hg := congrArg Prod.fst (get_of_pos_neg hfw 0 (by omega))
    rw [pow_zero, Equiv.Perm.one_apply,
      List.getElem_append_left (by rw [posWord_length]; exact hp), posWord_getElem] at hg
    exact hg.trans (by rw [FreeSemigroup.firstLetter_eq_toList_head, List.head_eq_getElem])
  · have hpred : M.φ⁻¹ d = (M.φ ^ (p.length + q.length - 1)) d := by
      simpa [pow_one, hlen] using pow_inv_eq_pow_sub M.φ d (k := 1) (by omega)
    have hg := congrArg Prod.fst (get_of_pos_neg hfw (p.length + q.length - 1) (by omega))
    rw [← hpred, List.getElem_append_right (by rw [posWord_length]; omega), negWord_getElem] at hg
    dsimp only at hg
    exact hg.trans (by
      rw [FreeSemigroup.firstLetter_eq_toList_head, List.head_eq_getElem]
      congr 1; rw [posWord_length]; omega)

private lemma pure_true_interior_vertex_has_dipole (hL : SemigroupPresentation.IsLeftCycleFree R)
    {M : CMap X} {d₀ : M.D} (hM : IsRelDiagram R M d₀)
    {v : M.D} (hpure : IsVertexPure M v) (hv : M.dir v = true)
    (hint : ∀ e : M.D, M.σ.SameCycle v e → ¬ M.φ.SameCycle d₀ e) :
    ∃ e : M.D, ¬ M.φ.SameCycle d₀ e ∧ ¬ M.φ.SameCycle d₀ (M.α e) ∧
      ¬ M.φ.SameCycle e (M.α e) ∧
      faceWord M (M.φ (M.α e)) = FreeGroup.invRev (faceWord M e) := by
  set k := cycleLen M.σ v; have hk : 0 < k := cycleLen_pos M.σ v
  have hsc : ∀ i : Fin k, M.σ.SameCycle v ((M.σ ^ i.1) v) := fun i ↦ ⟨(i.1 : ℕ), by simp⟩
  have hdir_i : ∀ x : M.D, M.σ.SameCycle v x → M.dir x = true :=
    fun x hx ↦ (hpure x hx).trans hv
  have hrel_step : ∀ x : M.D, M.σ.SameCycle v x →
      ∃ p q : FreeSemigroup X, SymRel R p q ∧ faceWord M (M.σ x) = posWord p ++ negWord q ∧
        M.lbl (M.σ x) = p.firstLetter ∧ M.lbl x = q.firstLetter := fun x hx ↦ by
    have hx' : M.σ.SameCycle v (M.σ x) := hx.trans ⟨1, rfl⟩
    obtain ⟨p, q, hpq, hfw, hl1, hl2⟩ := isRelFace_of_false_to_true
      (hM.2 (M.σ x) (hint _ hx')) (hdir_i _ hx') (by rw [φ_inv_σ_eq_α, M.hdir, hdir_i x hx]; rfl)
    rw [φ_inv_σ_eq_α, M.hlbl] at hl2; exact ⟨p, q, hpq, hfw, hl1, hl2⟩
  have hadj : ∀ i : Fin k, (SemigroupPresentation.leftSimpleGraph R).Adj
      (M.lbl ((M.σ ^ i.1) v)) (M.lbl ((M.σ ^ ((i.1 + 1) % k)) v)) := fun i ↦ by
    obtain ⟨p, q, hpq, _, hl1, hl2⟩ := hrel_step ((M.σ ^ i.1) v) (hsc i)
    rw [show M.σ ((M.σ ^ i.1) v) = (M.σ ^ ((i.1 + 1) % k)) v by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_mod_cycleLen]] at hl1
    rw [SemigroupPresentation.leftSimpleGraph_adj]
    exact hpq.elim (fun h ↦ ⟨fun heq ↦ hL.1 (p, q) h (by rw [← hl1, ← hl2, heq]),
      (p, q), h, by rw [hl1, hl2, Sym2.eq_swap]⟩)
      fun h ↦ ⟨fun heq ↦ hL.1 (q, p) h (by rw [← hl2, ← hl1, heq]), (q, p), h, by rw [hl1, hl2]⟩
  obtain ⟨i, hbt⟩ := acyclic_cyclic_seq_has_backtrack hL.2.2 hk
    (fun j : Fin k ↦ M.lbl ((M.σ ^ j.1) v)) hadj
  set x := (M.σ ^ i.1) v; set e := M.σ x
  have hx_sc : M.σ.SameCycle v x := hsc i
  have he_sc : M.σ.SameCycle v e := hx_sc.trans ⟨1, rfl⟩
  have hσe_sc : M.σ.SameCycle v (M.σ e) := he_sc.trans ⟨1, rfl⟩
  have hlbl_bt : M.lbl x = M.lbl (M.σ e) := by
    rwa [show M.σ e = (M.σ ^ ((i.1 + 2) % k)) v by
      rw [show e = (M.σ ^ (i.1 + 1)) v by rw [pow_succ', Equiv.Perm.mul_apply],
        ← Equiv.Perm.mul_apply, ← pow_succ', pow_mod_cycleLen]]
  obtain ⟨p₁, q₁, hpq₁, hfw₁, hp₁, hq₁⟩ := hrel_step x hx_sc
  obtain ⟨p₂, q₂, hpq₂, hfw₂, hp₂, hq₂⟩ := hrel_step e he_sc
  have huniq := symRel_unique_of_firstLetter hL hpq₁ (symRel_symm hpq₂)
    (by rw [← hp₁, ← hq₂]) (by rw [← hq₁, ← hp₂, hlbl_bt])
  have hns : ¬ M.φ.SameCycle e (M.α e) := fun hsame ↦ by
    have hne_lbl : M.lbl e ≠ M.lbl x := by
      rw [hp₁, hq₁]; exact hpq₁.elim (hL.1 (p₁, q₁)) fun h ↦ (hL.1 (q₁, p₁) h).symm
    obtain ⟨j, hj⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ e (M.σ e)).mp
      (hsame.trans ⟨1, φ_α_eq_σ M e⟩)
    have hlen₁ := cycleLen_of_pos_neg hfw₁
    have hj_lt : j.1 < p₁.length := by
      have := dir_of_pos_neg hfw₁ j.1 j.2; rw [hj, hdir_i _ hσe_sc] at this
      simpa using this.symm
    have hj0 : j.1 = 0 := by
      by_contra hne0; have := dir_of_pos_neg hfw₁ (j.1 - 1) (by omega)
      rw [← perm_inv_pow_pred M.φ e (M.σ e) (by omega) hj, φ_inv_σ_eq_α, M.hdir,
        hdir_i e he_sc] at this
      simp [show j.1 - 1 < p₁.length by omega] at this
    exact hne_lbl (by rw [hlbl_bt, ← hj, hj0, pow_zero, Equiv.Perm.one_apply])
  refine ⟨e, hint e he_sc, fun h ↦ hint (M.σ e) hσe_sc (h.trans ⟨1, φ_α_eq_σ M e⟩), hns, ?_⟩
  rw [φ_α_eq_σ, hfw₂, hfw₁, huniq.2.symm, huniq.1.symm, FreeGroup.invRev_append, invRev_neg,
    invRev_pos]

/-- Orientation-reversed combinatorial map keeping `D`, `α`, `σ`, and `lbl` while negating `dir`. -/
abbrev dualWordMap (M : CMap X) : CMap X :=
  { D := M.D, α := M.α, σ := M.σ, dir := fun d ↦ !M.dir d, lbl := M.lbl
    hα2 := M.hα2, hαf := M.hαf, hdir := fun d ↦ by simp [M.hdir d], hlbl := M.hlbl }

@[simp]
lemma dualWordMap_φ (M : CMap X) : (dualWordMap M).φ = M.φ := rfl

@[simp]
lemma dualWordMap_α (M : CMap X) : (dualWordMap M).α = M.α := rfl

@[simp]
lemma dualWordMap_faceWord (M : CMap X) (x : M.D) :
    faceWord (dualWordMap M) x = (faceWord M x).map fun r ↦ (r.1, !r.2) := by
  change (cycleList M.φ x).map _ = ((cycleList M.φ x).map _).map _; rw [List.map_map]; rfl

/-- Negating dart orientations sends a planar `R`-diagram to a planar `reverseRels R`-diagram. -/
lemma dualWordMap_isRelDiagram {M : CMap X} {d₀ : M.D} (h : IsRelDiagram R M d₀) :
    IsRelDiagram (SemigroupPresentation.reverseRels R) (dualWordMap M) d₀ :=
  ⟨h.1, fun d hd ↦ by
    obtain ⟨s, hds, p, q, hpq, hfw⟩ := h.2 d hd
    refine ⟨(M.φ ^ p.length) s, hds.trans ⟨(p.length : ℕ), by simp⟩, q.reverse, p.reverse,
      hpq.elim
        (fun h1 ↦ Or.inr (SemigroupPresentation.mem_reverseRels_iff.mpr (by simpa using h1)))
        fun h2 ↦ Or.inl (SemigroupPresentation.mem_reverseRels_iff.mpr (by simpa using h2)), ?_⟩
    rw [dualWordMap_faceWord, faceWord_rotate, hfw, show p.length = (posWord p).length from
      (posWord_length p).symm, List.rotate_append_length_eq, List.map_append]
    congr 1
    · change ((q.toList.map fun x ↦ (x, false)).reverse).map (fun r ↦ (r.1, !r.2)) =
        q.reverse.toList.map fun x ↦ (x, true)
      rw [List.map_reverse, List.map_map, FreeSemigroup.toList_reverse, List.map_reverse]; rfl
    · change (p.toList.map fun x ↦ (x, true)).map (fun r ↦ (r.1, !r.2)) =
        (p.reverse.toList.map fun x ↦ (x, false)).reverse
      rw [FreeSemigroup.toList_reverse, List.map_reverse, List.reverse_reverse, List.map_map]
      rfl⟩

/-- Every pure interior vertex in a planar `R`-diagram over a cycle-free presentation `R` has two
consecutive incident faces spelling inverse `R`-relators across a shared edge. -/
lemma pure_interior_vertex_has_dipole (hR : SemigroupPresentation.IsCycleFree R)
    {M : CMap X} {d₀ : M.D} (hM : IsRelDiagram R M d₀)
    {v : M.D} (hpure : IsVertexPure M v)
    (hint : ∀ e : M.D, M.σ.SameCycle v e → ¬ M.φ.SameCycle d₀ e) :
    ∃ e : M.D, ¬ M.φ.SameCycle d₀ e ∧ ¬ M.φ.SameCycle d₀ (M.α e) ∧
      ¬ M.φ.SameCycle e (M.α e) ∧
      faceWord M (M.φ (M.α e)) = FreeGroup.invRev (faceWord M e) := by
  cases hv : M.dir v with
  | true => exact pure_true_interior_vertex_has_dipole hR.1 hM hpure hv hint
  | false =>
    obtain ⟨e, he_d₀, hαe_d₀, hns, hopp⟩ := pure_true_interior_vertex_has_dipole
      ((SemigroupPresentation.isRightCycleFree_iff_left_reverse R).mp hR.2)
      (dualWordMap_isRelDiagram hM) (fun x hx ↦ congrArg (! ·) (hpure x hx))
      (by change !M.dir v = true; simp [hv]) hint
    refine ⟨e, he_d₀, hαe_d₀, hns, ?_⟩
    rw [dualWordMap_faceWord, dualWordMap_faceWord] at hopp
    refine List.map_injective_iff.mpr
      (fun ⟨_, b₁⟩ ⟨_, b₂⟩ h ↦ by cases b₁ <;> cases b₂ <;> simp_all) (hopp.trans ?_)
    change (((faceWord M e).map fun r ↦ (r.1, !r.2)).map fun r ↦ (r.1, !r.2)).reverse =
      ((faceWord M e).map fun r ↦ (r.1, !r.2)).reverse.map fun r ↦ (r.1, !r.2)
    rw [List.map_reverse, List.map_map]

private lemma lift_component_avoiding {M M₁ : CMap X} {d₀ : M.D}
    (eqv₁ : M₁.D ≃ M.D) (hφ₁ : ∀ x : M₁.D, eqv₁ (M₁.φ x) = M.φ (eqv₁ x))
    (hlbl₁ : ∀ x : M₁.D, M₁.lbl x = M.lbl (eqv₁ x))
    (hdir₁ : ∀ x : M₁.D, M₁.dir x = M.dir (eqv₁ x))
    (hgen₁ : 2 * numCycles M₁.σ + 2 * numCycles M₁.φ =
      Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ) :
    ∃ (M₂ : CMap X) (ι : M₂.D → M₁.D) (d₀₂ : M₂.D),
      Function.Injective ι ∧ ι d₀₂ = eqv₁.symm d₀ ∧ M₂.IsPlanar ∧
      Fintype.card M₂.D ≤ Fintype.card M₁.D ∧
      (∀ x : M₂.D, ι (M₂.α x) = M₁.α (ι x)) ∧
      (∀ x : M₂.D, ι (M₂.φ x) = M₁.φ (ι x)) ∧
      (∀ x : M₂.D, faceWord M₂ x = faceWord M (eqv₁ (ι x))) ∧
      (∀ x y : M₂.D, M₂.φ.SameCycle x y ↔ M.φ.SameCycle (eqv₁ (ι x)) (eqv₁ (ι y))) ∧
      (∀ e : M₁.D, MapRel M₁.α M₁.σ (eqv₁.symm d₀) e → ∃ x : M₂.D, ι x = e) ∧
      (∀ x : M₂.D, MapRel M₁.α M₁.σ (eqv₁.symm d₀) (ι x)) ∧
      (∀ x : M₂.D, IsRelFace R M (eqv₁ (ι x)) → IsRelFace R M₂ x) := by
  obtain ⟨M₂, ι, d₀₂, hι_inj, hd₀₂, hplan₂, hcard₂, hια, _, hιφ, hιfw, hιsc, _, hreach, hmem⟩ :=
    restrict_component_map (R := R) (eqv₁.symm d₀) hgen₁
  have hpc := pow_conj' M₁.φ M.φ eqv₁ hφ₁
  have hfw_map : ∀ z : M₂.D, faceWord M₂ z = faceWord M (eqv₁ (ι z)) := fun z ↦
    (hιfw z).trans (faceWord_eq_of_orbit_map (M₁ := M₁) (M₂ := M) eqv₁ eqv₁.injective (ι z)
      (fun e _ ↦ hφ₁ e) (fun e _ ↦ (hlbl₁ e).symm) (fun e _ ↦ (hdir₁ e).symm)).symm
  have hsc_map : ∀ x y : M₂.D, M₂.φ.SameCycle x y ↔ M.φ.SameCycle (eqv₁ (ι x)) (eqv₁ (ι y)) :=
    fun x y ↦ (hιsc x y).trans ⟨fun h ↦ by
        obtain ⟨k, hk⟩ := h.exists_nat_pow_eq; exact ⟨(k : ℕ), by rw [zpow_natCast, ← hpc, hk]⟩,
      fun h ↦ by
        obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        exact ⟨(k : ℕ), eqv₁.injective (by rw [zpow_natCast, hpc, hk])⟩⟩
  refine ⟨M₂, ι, d₀₂, hι_inj, hd₀₂, hplan₂, hcard₂, hια, hιφ, hfw_map, hsc_map, hreach, hmem,
    fun z ⟨s, hzs, p', q', hpq', hfws⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hzs.exists_nat_pow_eq
  have hsc₁ : M₁.φ.SameCycle (ι z) (eqv₁.symm s) :=
    ⟨(k : ℕ), eqv₁.injective (by rw [zpow_natCast, hpc, Equiv.apply_symm_apply]; exact hk)⟩
  obtain ⟨s', hs'⟩ := hreach (eqv₁.symm s) ((hmem z).trans _ _ _ (mapRel_of_φ_sameCycle hsc₁))
  exact ⟨s', (hιsc z s').mpr (hs' ▸ hsc₁), p', q', hpq',
    (hfw_map s').trans (by rw [hs', Equiv.apply_symm_apply]; exact hfws)⟩

private lemma extract_outer_component_avoiding_inner {M M₁ : CMap X} {d₀ a : M.D}
    (eqv₁ : M₁.D ≃ M.D) (hcard₁ : Fintype.card M₁.D = Fintype.card M.D)
    (hφ₁ : ∀ x : M₁.D, eqv₁ (M₁.φ x) = M.φ (eqv₁ x))
    (hlbl₁ : ∀ x : M₁.D, M₁.lbl x = M.lbl (eqv₁ x))
    (hdir₁ : ∀ x : M₁.D, M₁.dir x = M.dir (eqv₁ x))
    (hgen₁ : 2 * numCycles M₁.σ + 2 * numCycles M₁.φ =
      Fintype.card M₁.D + 4 * numComponents M₁.α M₁.σ)
    (hother : ∀ d : M.D, ¬ M.φ.SameCycle d₀ d → ¬ M.φ.SameCycle a d → IsRelFace R M d)
    (hnot_reach : ¬ MapRel M₁.α M₁.σ (eqv₁.symm d₀) (eqv₁.symm a)) :
    ∃ (M' : CMap X) (d₀' : M'.D),
      IsRelDiagram R M' d₀' ∧ faceWord M' d₀' = faceWord M d₀ ∧
      Fintype.card M'.D < Fintype.card M.D := by
  classical
  obtain ⟨M', ι, d₀', hι_inj, hd₀', hplan', _, _, _, hfw_map, hsc_map, _, hmem, hrel_map⟩ :=
    lift_component_avoiding (R := R) (d₀ := d₀) eqv₁ hφ₁ hlbl₁ hdir₁ hgen₁
  let a₁ := eqv₁.symm a
  have hlt : Fintype.card M'.D < Fintype.card M.D := by
    rw [← hcard₁]
    have hle : Fintype.card M'.D ≤ Fintype.card {u : M₁.D // u ≠ a₁} :=
      Fintype.card_le_of_injective (fun z ↦ ⟨ι z, fun hz ↦ by
        have hm := hmem z; rw [hz] at hm; exact hnot_reach hm⟩)
        fun _ _ h ↦ hι_inj (Subtype.ext_iff.mp h)
    have hcompl := Fintype.card_subtype_compl (fun u : M₁.D ↦ u = a₁)
    have h1 : Fintype.card {u : M₁.D // u = a₁} = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card M₁.D := Fintype.card_pos_iff.mpr ⟨a₁⟩
    change Fintype.card M'.D ≤ Fintype.card {u : M₁.D // ¬ (u = a₁)} at hle; omega
  refine ⟨M', d₀', ⟨hplan', fun z hz ↦ hrel_map z (hother _ ?_ ?_)⟩,
    by rw [hfw_map, hd₀', Equiv.apply_symm_apply], hlt⟩
  · exact fun hs ↦ hz ((hsc_map d₀' z).mpr (by rwa [hd₀', Equiv.apply_symm_apply]))
  · intro hs; obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    have hsc₁ : M₁.φ.SameCycle a₁ (ι z) := ⟨(k : ℕ), eqv₁.injective (by
      rw [zpow_natCast, pow_conj' M₁.φ M.φ eqv₁ hφ₁, Equiv.apply_symm_apply, hk])⟩
    exact hnot_reach ((hmem z).trans _ _ _ (mapRel_of_φ_sameCycle hsc₁.symm))

private lemma zip_trivial_inner_face {M : CMap X} {d₀ a : M.D} (hplan : M.IsPlanar)
    (ha_ne : ¬ M.φ.SameCycle d₀ a)
    (hother : ∀ d : M.D, ¬ M.φ.SameCycle d₀ d → ¬ M.φ.SameCycle a d → IsRelFace R M d)
    (W : List (X × Bool)) (hW : W ≠ []) (hfw : faceWord M a = W ++ FreeGroup.invRev W) :
    ∃ (M' : CMap X) (d₀' : M'.D),
      IsRelDiagram R M' d₀' ∧ faceWord M' d₀' = faceWord M d₀ ∧
      Fintype.card M'.D < Fintype.card M.D := by
  classical
  induction hlenW : W.length generalizing M d₀ a W with
  | zero => exact False.elim (hW (List.eq_nil_of_length_eq_zero hlenW))
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlenW
      have hlen2 : cycleLen M.φ a = 2 := by
        have := congrArg List.length hfw; rw [faceWord_length] at this; exact this
      have ha2 : M.φ (M.φ a) = a := by
        have := pow_cycleLen M.φ a; rwa [hlen2, pow_two, Equiv.Perm.mul_apply] at this
      have h0 : (M.lbl a, M.dir a) = p := by
        simpa [hfw] using (faceWord_getElem M a 0 (by rw [faceWord_length, hlen2]; omega)).symm
      have h1 : (M.lbl (M.φ a), M.dir (M.φ a)) = (p.1, !p.2) := by
        simpa [hfw, FreeGroup.invRev] using
          (faceWord_getElem M a 1 (by rw [faceWord_length, hlen2]; omega)).symm
      have hisol : ∀ (N : CMap X) (u : N.D), N.φ u = N.α u → N.φ (N.φ u) = u →
          ∀ x y : N.D, MapRel N.α N.σ x y → ((x = u ∨ x = N.α u) ↔ (y = u ∨ y = N.α u)) :=
        fun N u huα hu2 x y hmr ↦ by
          have hfix2 : N.σ u = u := by rw [← φ_α_eq_σ, ← huα, hu2]
          induction hmr with
          | refl => exact Iff.rfl | symm _ _ _ ih' => exact ih'.symm
          | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
          | rel w z hwz =>
            rcases hwz with rfl | rfl
            · exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (congrArg N.α h1))
                  (fun h2 ↦ Or.inl (by rw [h2, N.α_apply_α])),
                fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [← h1, N.α_apply_α]))
                  (fun h2 ↦ Or.inl (N.α.injective h2))⟩
            · exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by rw [h1, hfix2]))
                  (fun h2 ↦ Or.inr (by rw [h2]; exact huα)),
                fun h ↦ h.elim (fun h1 ↦ Or.inl (N.σ.injective (h1.trans hfix2.symm)))
                  (fun h2 ↦ Or.inr (N.σ.injective (h2.trans huα.symm)))⟩
      have hne_α : M.φ a ≠ M.α a := fun hα ↦ by
        rcases (hisol M a hα ha2 a d₀
            (mapRel_all_of_numComponents_eq_one hplan.1 a d₀)).mp (Or.inl rfl) with rfl | rfl
        · exact ha_ne .rfl
        · exact ha_ne (hα ▸ ⟨-1, by apply M.φ.injective; simp⟩)
      obtain ⟨M₁, eqv₁, hcard₁, hα₁, hφ₁, hlbl₁, hdir₁, hgen₁, _⟩ := foldMidMap hplan hne_α
        ((Prod.mk.inj h0).1.trans (Prod.mk.inj h1).1.symm)
        (by rw [(Prod.mk.inj h0).2, (Prod.mk.inj h1).2, Bool.not_not])
      let a₁ := eqv₁.symm a
      have ha₁_α : M₁.φ a₁ = M₁.α a₁ :=
        eqv₁.injective (by rw [hα₁, hφ₁, Equiv.apply_symm_apply])
      have ha₁_2 : M₁.φ (M₁.φ a₁) = a₁ := eqv₁.injective (by
        rw [hφ₁, hφ₁, Equiv.apply_symm_apply, ha2])
      refine extract_outer_component_avoiding_inner eqv₁ hcard₁ hφ₁ hlbl₁ hdir₁ hgen₁ hother
        fun hmr ↦ ?_
      rcases (hisol M₁ a₁ ha₁_α ha₁_2 _ _ hmr).mpr (Or.inl rfl) with heq | heq
      · exact ha_ne (by
          have := congrArg eqv₁ heq; simp only [a₁, Equiv.apply_symm_apply] at this; rw [this])
      · have : d₀ = M.φ a := by
          have := congrArg eqv₁ heq; simp only [a₁, Equiv.apply_symm_apply] at this
          rw [this, ← ha₁_α, hφ₁, Equiv.apply_symm_apply]
        exact ha_ne (this ▸ ⟨-1, by apply M.φ.injective; simp⟩)
    | succ m =>
      obtain ⟨p, W_rev', hrev⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hW)
      let W' := W_rev'.reverse
      have hW_eq : W = W' ++ [p] := by simpa [W'] using congrArg List.reverse hrev
      subst hW_eq
      have hlenW' : W'.length = m + 1 := by
        rw [List.length_append, List.length_singleton] at hlenW; omega
      have hW'_ne : W' ≠ [] := fun h ↦ by rw [h] at hlenW'; simp at hlenW'
      set a₁ := (M.φ ^ W'.length) a
      have ha_sc_a₁ : M.φ.SameCycle a a₁ := ⟨(W'.length : ℕ), by simp [a₁]⟩
      have hrot : faceWord M a₁ = p :: (p.1, !p.2) :: (FreeGroup.invRev W' ++ W') := by
        have h1 := faceWord_rotate M a W'.length
        rw [hfw, List.append_assoc, List.rotate_append_length_eq, FreeGroup.invRev_append] at h1
        simpa [FreeGroup.invRev] using h1
      have hlen_a₁ : cycleLen M.φ a₁ = 2 * W'.length + 2 := by
        have := congrArg List.length hrot; rw [faceWord_length] at this
        simp only [List.length_cons, List.length_append, FreeGroup.invRev, List.length_reverse,
          List.length_map] at this; omega
      have h0 : (M.lbl a₁, M.dir a₁) = p := by
        simpa [hrot] using (faceWord_getElem M a₁ 0 (by rw [faceWord_length]; omega)).symm
      have h1 : (M.lbl (M.φ a₁), M.dir (M.φ a₁)) = (p.1, !p.2) := by
        simpa [hrot] using (faceWord_getElem M a₁ 1 (by rw [faceWord_length]; omega)).symm
      have hspur_step : ∀ (M₂ : CMap X) (d₀₂ d₂ : M₂.D),
          M₂.IsPlanar → Fintype.card M₂.D ≤ Fintype.card M.D → ¬ M₂.φ.SameCycle d₀₂ d₂ →
          (∀ z : M₂.D, ¬ M₂.φ.SameCycle d₀₂ z → ¬ M₂.φ.SameCycle d₂ z → IsRelFace R M₂ z) →
          faceWord M₂ d₀₂ = faceWord M d₀ →
          faceWord M₂ d₂ = p :: (p.1, !p.2) :: (FreeGroup.invRev W' ++ W') → M₂.φ d₂ = M₂.α d₂ →
          ∃ (M' : CMap X) (d₀' : M'.D),
            IsRelDiagram R M' d₀' ∧ faceWord M' d₀' = faceWord M d₀ ∧
            Fintype.card M'.D < Fintype.card M.D := by
        intro M₂ d₀₂ d₂ hplan₂ hcard₂ hne₂ hother₂ hfw_d₀₂ hfw_d₂ hspur₂
        have hlen₂ : cycleLen M₂.φ d₂ = 2 * W'.length + 2 := by
          have := congrArg List.length hfw_d₂; rw [faceWord_length] at this
          simp only [List.length_cons, List.length_append, FreeGroup.invRev, List.length_reverse,
            List.length_map] at this; omega
        have hhab₂ : d₂ ≠ M₂.φ d₂ := fun h ↦ pow_ne_of_lt_cycleLen M₂.φ d₂ (by omega)
          (show 1 < cycleLen M₂.φ d₂ by omega) (by rw [pow_one]; exact h.symm)
        have h3₂ : M₂.φ (M₂.φ d₂) ≠ d₂ := fun h ↦ pow_ne_of_lt_cycleLen M₂.φ d₂ (by omega)
          (show 2 < cycleLen M₂.φ d₂ by omega) (by rw [pow_two, Equiv.Perm.mul_apply]; exact h)
        have hσ₂ : M₂.σ d₂ ≠ d₂ := fun h ↦ h3₂ (by
          change M₂.σ (M₂.α (M₂.φ d₂)) = d₂; rw [hspur₂, M₂.α_apply_α, h])
        obtain ⟨M₃, eqv₂, hplan₃, hcard₃, hφ₃, hlbl₃, hdir₃⟩ := deleteSpur hplan₂ hspur₂ hσ₂
        let eqv₂' : M₃.D ≃ {d : M₂.D // d ≠ d₂ ∧ d ≠ M₂.φ d₂} :=
          eqv₂.trans (Equiv.subtypeEquivRight fun d ↦ by rw [hspur₂])
        have hφ₃' : ∀ z : M₃.D, eqv₂' (M₃.φ z) =
            firstReturn M₂.φ (fun d ↦ d ≠ d₂ ∧ d ≠ M₂.φ d₂) (eqv₂' z) := fun z ↦ Subtype.ext (by
          have hfr : ∀ (P Q : M₂.D → Prop) (hPQ : P = Q) (w : {d // P d}),
              (firstReturn M₂.φ P w).1 = (firstReturn M₂.φ Q ⟨w.1, hPQ ▸ w.2⟩).1 := by
            rintro P _ rfl _; rfl
          exact (congrArg Subtype.val (hφ₃ z)).trans
            (hfr _ _ (funext fun d ↦ by rw [hspur₂]) (eqv₂ z)))
        have hdrop := faceWord_firstReturn_drop2 (R := R) hhab₂ eqv₂' hφ₃' hlbl₃ hdir₃
        let d₀₃ : M₃.D := eqv₂'.symm ⟨d₀₂, ⟨fun h ↦ hne₂ (h ▸ .rfl),
          fun h ↦ hne₂ (h ▸ ⟨-1, by apply M₂.φ.injective; simp⟩)⟩⟩
        let b₃ : M₃.D :=
          eqv₂'.symm ⟨M₂.φ (M₂.φ d₂), ⟨h3₂, fun h ↦ hhab₂ (M₂.φ.injective h).symm⟩⟩
        let a₃ : M₃.D := (M₃.φ ^ W'.length) b₃
        have hb₃_sc_a₃ : M₃.φ.SameCycle b₃ a₃ := ⟨(W'.length : ℕ), by simp [a₃]⟩
        have hd₂_sc_2 : M₂.φ.SameCycle d₂ (M₂.φ (M₂.φ d₂)) :=
          ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply]⟩
        have hne₃ : ¬ M₃.φ.SameCycle d₀₃ a₃ := fun hs ↦ hne₂ (by
          have := (hdrop.1 d₀₃ b₃).mp (hs.trans hb₃_sc_a₃.symm)
          simp only [d₀₃, b₃, Equiv.apply_symm_apply] at this; exact this.trans hd₂_sc_2.symm)
        have hfw_a₃ : faceWord M₃ a₃ = W' ++ FreeGroup.invRev W' := by
          have hr := faceWord_rotate M₃ b₃ W'.length
          rw [show faceWord M₃ b₃ = FreeGroup.invRev W' ++ W' by rw [hdrop.2.2 h3₂, hfw_d₂]; rfl]
            at hr
          have hr' := List.rotate_append_length_eq (FreeGroup.invRev W') W'
          rw [show (FreeGroup.invRev W').length = W'.length by simp [FreeGroup.invRev]] at hr'
          exact hr.trans hr'
        have hfw_d₀₃ : faceWord M₃ d₀₃ = faceWord M d₀ :=
          (hdrop.2.1 d₀₃ (by
            simp only [d₀₃, Equiv.apply_symm_apply]; exact fun h ↦ hne₂ h.symm)).1
            |>.trans (by simp only [d₀₃, Equiv.apply_symm_apply, hfw_d₀₂])
        obtain ⟨M', d₀', hM', hfw', hlt'⟩ := ih hplan₃ hne₃ (fun z hzd₀ hza₃ ↦ by
          have hnot_d₂ : ¬ M₂.φ.SameCycle d₂ (eqv₂' z).1 := fun hs ↦ hza₃ (hb₃_sc_a₃.symm.trans
            ((hdrop.1 b₃ z).mpr (by simpa [b₃] using hd₂_sc_2.symm.trans hs)))
          exact (hdrop.2.1 z hnot_d₂).2 (hother₂ (eqv₂' z).1
            (fun hs ↦ hzd₀ ((hdrop.1 d₀₃ z).mpr (by simpa [d₀₃] using hs))) hnot_d₂))
          W' hW'_ne hfw_a₃ hlenW'
        exact ⟨M', d₀', hM', hfw'.trans hfw_d₀₃, by omega⟩
      by_cases hspur : M.φ a₁ = M.α a₁
      · exact hspur_step M d₀ a₁ hplan le_rfl (fun h ↦ ha_ne (h.trans ha_sc_a₁.symm))
          (fun z h1 h2 ↦ hother z h1 fun h ↦ h2 (ha_sc_a₁.symm.trans h)) rfl hrot hspur
      · obtain ⟨M₁, eqv₁, hcard₁, hα₁, hφ₁, hlbl₁, hdir₁, hgen₁, _⟩ := foldMidMap hplan hspur
          ((Prod.mk.inj h0).1.trans (Prod.mk.inj h1).1.symm)
          (by rw [(Prod.mk.inj h0).2, (Prod.mk.inj h1).2, Bool.not_not])
        have hother_a₁ :
            ∀ d : M.D, ¬ M.φ.SameCycle d₀ d → ¬ M.φ.SameCycle a₁ d → IsRelFace R M d :=
          fun d h1 h2 ↦ hother d h1 fun h ↦ h2 (ha_sc_a₁.symm.trans h)
        by_cases hmr : MapRel M₁.α M₁.σ (eqv₁.symm d₀) (eqv₁.symm a₁)
        · obtain ⟨M₂, ι, d₀₂, hι_inj, hd₀₂, hplan₂, hcard₂, hια, hιφ, hfw_map, hsc_map, hreach,
            _, hrel_map⟩ := lift_component_avoiding (R := R) (d₀ := d₀) eqv₁ hφ₁ hlbl₁ hdir₁ hgen₁
          obtain ⟨d₂, hd₂⟩ := hreach (eqv₁.symm a₁) hmr
          have hspur₂ : M₂.φ d₂ = M₂.α d₂ := hι_inj (by
            rw [hιφ, hια, hd₂]; apply eqv₁.injective; rw [hφ₁, hα₁, Equiv.apply_symm_apply])
          have hne₂ : ¬ M₂.φ.SameCycle d₀₂ d₂ := fun hs ↦ by
            have h1 := (hsc_map d₀₂ d₂).mp hs
            rw [hd₀₂, hd₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
            exact ha_ne (h1.trans ha_sc_a₁.symm)
          exact hspur_step M₂ d₀₂ d₂ hplan₂ (hcard₂.trans (le_of_eq hcard₁)) hne₂
            (fun z hzd₀ hzd₂ ↦ hrel_map z (hother_a₁ _
              (fun hs ↦ hzd₀ ((hsc_map d₀₂ z).mpr (by rwa [hd₀₂, Equiv.apply_symm_apply])))
              (fun hs ↦ hzd₂ ((hsc_map d₂ z).mpr (by rwa [hd₂, Equiv.apply_symm_apply])))))
            (by rw [hfw_map, hd₀₂, Equiv.apply_symm_apply])
            (by rw [hfw_map, hd₂, Equiv.apply_symm_apply]; exact hrot) hspur₂
        · exact extract_outer_component_avoiding_inner eqv₁ hcard₁ hφ₁ hlbl₁ hdir₁ hgen₁
            hother_a₁ hmr

/-- Deletes a non-self-adjacent edge `e` from a planar map, merging the faces of `e` and `M.α e`
into a single face while preserving all other faces. -/
lemma merge_faces_across_edge {M : CMap X} {e : M.D} (hplan : M.IsPlanar)
    (hns : ¬ M.φ.SameCycle e (M.α e))
    (hlen_e : 2 ≤ cycleLen M.φ e) (hlen_αe : 2 ≤ cycleLen M.φ (M.α e)) :
    ∃ (M₁ : CMap X) (eqv : M₁.D ≃ {d : M.D // d ≠ e ∧ d ≠ M.α e}) (s₁ : M₁.D),
      M₁.IsPlanar ∧ Fintype.card M₁.D + 2 = Fintype.card M.D ∧
      (eqv s₁).1 = M.φ (M.α e) ∧
      faceWord M₁ s₁ = (faceWord M (M.φ (M.α e))).take (cycleLen M.φ (M.α e) - 1) ++
        (faceWord M e).drop 1 ∧
      (∀ z : M₁.D, M₁.φ.SameCycle s₁ z ↔
        M.φ.SameCycle e (eqv z).1 ∨ M.φ.SameCycle (M.α e) (eqv z).1) ∧
      (∀ z : M₁.D, ¬ M₁.φ.SameCycle s₁ z →
        faceWord M₁ z = faceWord M (eqv z).1 ∧
        (∀ w : M₁.D, M₁.φ.SameCycle z w ↔ M.φ.SameCycle (eqv z).1 (eqv w).1) ∧
        (IsRelFace R M (eqv z).1 → IsRelFace R M₁ z)) := by
  classical
  have hσe : M.σ e ≠ e ∧ M.σ e ≠ M.α e :=
    ⟨fun h ↦ hns ⟨-1, M.φ.injective (by simp [φ_α_eq_σ, h])⟩,
     fun h ↦ pow_ne_of_lt_cycleLen M.φ (M.α e) Nat.one_pos (by omega)
       (by rw [pow_one, φ_α_eq_σ]; exact h)⟩
  have hσαe : M.σ (M.α e) ≠ e ∧ M.σ (M.α e) ≠ M.α e :=
    ⟨fun h ↦ pow_ne_of_lt_cycleLen M.φ e Nat.one_pos (by omega) (by rw [pow_one]; exact h),
     fun h ↦ hns ⟨1, h⟩⟩
  obtain ⟨M₁, eqv, hcard₁, hφ₁_e, hφ₁_αe, hφ₁_oth, hlbl₁, hdir₁, hplan₁, _⟩ :=
    deleteEdge (e := e) hplan hσe hσαe
  set sF := M.φ (M.α e)
  have hsc_sF : M.φ.SameCycle (M.α e) sF := ⟨1, rfl⟩
  have hcl_sF : cycleLen M.φ sF = cycleLen M.φ (M.α e) :=
    (cycleLen_eq_of_sameCycle M.φ hsc_sF).symm
  let s₁ : M₁.D := eqv.symm ⟨sF, by
    change M.φ (M.α e) ≠ _ ∧ M.φ (M.α e) ≠ _; rw [φ_α_eq_σ]; exact hσe⟩
  set L_F := cycleLen M.φ (M.α e) - 1; set L_E := cycleLen M.φ e - 1
  have hαe_end : (M.φ ^ L_F) sF = M.α e := by
    have hinv := pow_inv_eq_pow_sub M.φ sF (k := 1) (by omega)
    rw [pow_one, hcl_sF] at hinv; rw [← hinv]; exact M.φ.injective (perm_apply_inv_self M.φ _)
  have hpow_F : ∀ t < L_F, (eqv ((M₁.φ ^ t) s₁)).1 = (M.φ ^ t) sF := fun t ↦ by
    induction t with
    | zero => intro _; simp [s₁]
    | succ t' ih =>
      intro ht; rw [pow_succ', Equiv.Perm.mul_apply]; have hp := ih (by omega)
      have hne1 : M.φ (eqv ((M₁.φ ^ t') s₁)).1 ≠ e := fun h ↦ hns (Equiv.Perm.SameCycle.symm
        (hsc_sF.trans
          ⟨(t' + 1 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, ← hp, h]⟩))
      have hne2 : M.φ (eqv ((M₁.φ ^ t') s₁)).1 ≠ M.α e := fun h ↦ by
        have := congrArg Fin.val (@pow_inj_on_fin_cycleLen _ _ M.φ sF
          ⟨t' + 1, by omega⟩ ⟨L_F, by omega⟩
          (by change (M.φ ^ (t' + 1)) sF = (M.φ ^ L_F) sF
              rw [pow_succ', Equiv.Perm.mul_apply, ← hp, h, hαe_end]))
        dsimp at this; omega
      rw [hφ₁_oth _ hne1 hne2, hp, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hpow_mid : (eqv ((M₁.φ ^ L_F) s₁)).1 = M.φ e := by
    rw [show L_F = (L_F - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    refine hφ₁_αe _ ?_
    rw [hpow_F (L_F - 1) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
      show L_F - 1 + 1 = L_F by omega, hαe_end]
  have hpow_E : ∀ t < L_E, (eqv ((M₁.φ ^ (L_F + t)) s₁)).1 = (M.φ ^ (t + 1)) e := fun t ↦ by
    induction t with
    | zero => intro _; simpa [pow_one] using hpow_mid
    | succ t' ih =>
      intro ht; rw [show L_F + (t' + 1) = (L_F + t') + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
      have hp := ih (by omega)
      have hne1 : M.φ (eqv ((M₁.φ ^ (L_F + t')) s₁)).1 ≠ e := by
        rw [hp, ← Equiv.Perm.mul_apply, ← pow_succ']
        exact pow_ne_of_lt_cycleLen M.φ e (by omega) (by omega)
      have hne2 : M.φ (eqv ((M₁.φ ^ (L_F + t')) s₁)).1 ≠ M.α e := fun h ↦
        hns ⟨(t' + 2 : ℕ), by rw [zpow_natCast, pow_succ', Equiv.Perm.mul_apply, ← hp, h]⟩
      rw [hφ₁_oth _ hne1 hne2, hp, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hcl_s₁ : cycleLen M₁.φ s₁ = L_F + L_E := by
    apply le_antisymm <;> (by_contra hlt; push Not at hlt)
    · refine pow_ne_of_lt_cycleLen M₁.φ s₁ (by omega) hlt (eqv.injective (Subtype.ext ?_))
      rw [show L_F + L_E = (L_F + (L_E - 1)) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        hφ₁_e _ (by rw [hpow_E (L_E - 1) (by omega), ← Equiv.Perm.mul_apply, ← pow_succ',
          show L_E - 1 + 1 + 1 = cycleLen M.φ e by omega, pow_cycleLen])]; simp [s₁, sF]
    · have h1 := congrArg (fun z : M₁.D ↦ (eqv z).1) (pow_cycleLen M₁.φ s₁)
      have hpos := cycleLen_pos M₁.φ s₁
      by_cases hc : cycleLen M₁.φ s₁ < L_F
      · rw [hpow_F _ hc] at h1
        exact pow_ne_of_lt_cycleLen M.φ sF hpos (by omega) (by simpa [s₁] using h1)
      · rw [show cycleLen M₁.φ s₁ = L_F + (cycleLen M₁.φ s₁ - L_F) by omega,
          hpow_E _ (by omega)] at h1
        exact hns (Equiv.Perm.SameCycle.trans ⟨(cycleLen M₁.φ s₁ - L_F + 1 : ℕ),
          by rw [zpow_natCast]; simpa [s₁] using h1⟩ hsc_sF.symm)
  have hsame_s₁ : ∀ z : M₁.D, M₁.φ.SameCycle s₁ z ↔
      M.φ.SameCycle e (eqv z).1 ∨ M.φ.SameCycle (M.α e) (eqv z).1 := fun z ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen M₁.φ s₁ z).mp h
      by_cases hi : i.1 < L_F
      · right; rw [hpow_F i.1 hi]; exact hsc_sF.trans ⟨(i.1 : ℕ), by rw [zpow_natCast]⟩
      · left; rw [show i.1 = L_F + (i.1 - L_F) by omega, hpow_E (i.1 - L_F) (by omega)]
        exact ⟨(i.1 - L_F + 1 : ℕ), by rw [zpow_natCast]⟩
    · rintro (h | h)
      · obtain ⟨i, hi⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ e (eqv z).1).mp h
        have hi0 : i.1 ≠ 0 := fun h0 ↦ (eqv z).2.1 (by rw [← hi, h0]; rfl)
        exact ⟨(L_F + (i.1 - 1) : ℕ), eqv.injective (Subtype.ext (by
          rw [zpow_natCast, hpow_E (i.1 - 1) (by omega), Nat.sub_add_cancel (by omega), hi]))⟩
      · obtain ⟨i, hi⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ sF (eqv z).1).mp
          (hsc_sF.symm.trans h)
        have hi_ne : i.1 ≠ L_F := fun hEq ↦ (eqv z).2.2 (by rw [← hi, hEq, hαe_end])
        exact ⟨(i.1 : ℕ), eqv.injective (Subtype.ext (by
          rw [zpow_natCast, hpow_F i.1 (by omega), hi]))⟩
  refine ⟨M₁, eqv, s₁, hplan₁ hns, hcard₁, by simp [s₁, sF], ?_, hsame_s₁, fun z hz ↦ ?_⟩
  · refine List.ext_getElem (by
      rw [faceWord_length, hcl_s₁, List.length_append, List.length_take, List.length_drop,
        faceWord_length, faceWord_length, hcl_sF]; omega) fun i hi1 _ ↦ ?_
    rw [faceWord_length, hcl_s₁] at hi1; rw [faceWord_getElem, hlbl₁, hdir₁]
    by_cases hi : i < L_F
    · rw [hpow_F i hi, List.getElem_append_left (by
          rw [List.length_take, faceWord_length, hcl_sF]; omega),
        List.getElem_take, faceWord_getElem]
    · have h1 := hpow_E (i - L_F) (by omega)
      rw [show L_F + (i - L_F) = i by omega] at h1
      have htk : ((faceWord M sF).take L_F).length = L_F := by
        rw [List.length_take, faceWord_length, hcl_sF]; omega
      have hexp : i - L_F + 1 = 1 + (i - ((faceWord M sF).take L_F).length) := by rw [htk]; omega
      rw [h1, hexp, List.getElem_append_right (by omega), List.getElem_drop,
        faceWord_getElem M e (1 + (i - ((faceWord M sF).take L_F).length))
          (by rw [faceWord_length, htk]; omega)]
  · have hnot_e : ¬ M.φ.SameCycle e (eqv z).1 := fun h ↦ hz ((hsame_s₁ z).mpr (Or.inl h))
    have hnot_αe : ¬ M.φ.SameCycle (M.α e) (eqv z).1 := fun h ↦ hz ((hsame_s₁ z).mpr (Or.inr h))
    have hstep_φ : ∀ w : M₁.D, M₁.φ.SameCycle z w → (eqv (M₁.φ w)).1 = M.φ (eqv w).1 :=
      fun w hzw ↦ by
        have hne_s : ¬ M₁.φ.SameCycle s₁ w := fun h ↦ hz (h.trans hzw.symm)
        exact hφ₁_oth w
          (fun h ↦ hne_s ((hsame_s₁ w).mpr (Or.inl ⟨-1, M.φ.injective (by simp [h])⟩)))
          (fun h ↦ hne_s ((hsame_s₁ w).mpr (Or.inr ⟨-1, M.φ.injective (by simp [h])⟩)))
    have hinj : Function.Injective (fun w : M₁.D ↦ (eqv w).1) :=
      Subtype.val_injective.comp eqv.injective
    have hpow_z : ∀ n : ℕ, (eqv ((M₁.φ ^ n) z)).1 = (M.φ ^ n) (eqv z).1 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n' ihn =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep_φ _ ⟨(n' : ℕ), by simp⟩, ihn, pow_succ',
          Equiv.Perm.mul_apply]
    have hsc_z : ∀ w : M₁.D, M₁.φ.SameCycle z w ↔ M.φ.SameCycle (eqv z).1 (eqv w).1 := fun w ↦
      ⟨fun h ↦ by
        obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq; exact ⟨(k : ℕ), by rw [zpow_natCast, ← hpow_z]⟩,
       fun h ↦ by
        obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        exact ⟨(k : ℕ), eqv.injective (Subtype.ext (by rw [zpow_natCast, hpow_z, hk]))⟩⟩
    have hfw_z : ∀ w : M₁.D, M₁.φ.SameCycle z w → faceWord M₁ w = faceWord M (eqv w).1 :=
      fun w hzw ↦ (faceWord_eq_of_orbit_map (M₁ := M₁) (M₂ := M) (fun u ↦ (eqv u).1) hinj w
        (fun u hu ↦ hstep_φ u (hzw.trans hu)) (fun u _ ↦ (hlbl₁ u).symm)
        (fun u _ ↦ (hdir₁ u).symm)).symm
    refine ⟨hfw_z z .rfl, hsc_z, fun ⟨s, hzs, p, q, hpq, hfws⟩ ↦ ?_⟩
    have hPs : s ≠ e ∧ s ≠ M.α e :=
      ⟨fun h ↦ hnot_e (h ▸ hzs.symm), fun h ↦ hnot_αe (h ▸ hzs.symm)⟩
    have hsc_s : M₁.φ.SameCycle z (eqv.symm ⟨s, hPs⟩) :=
      (hsc_z (eqv.symm ⟨s, hPs⟩)).mpr (by simpa using hzs)
    exact ⟨eqv.symm ⟨s, hPs⟩, hsc_s, p, q, hpq, (hfw_z _ hsc_s).trans (by simpa using hfws)⟩

/-- Every `R`-relator face in a combinatorial map has cycle length at least `2`. -/
lemma cycleLen_two_le_of_isRelFace {M : CMap X} {d : M.D} (h : IsRelFace R M d) :
    2 ≤ cycleLen M.φ d := by
  obtain ⟨s, hds, p, q, _, hfws⟩ := h
  rw [cycleLen_eq_of_sameCycle M.φ hds, cycleLen_of_pos_neg hfws]
  have := freeSemigroup_length_pos p; have := freeSemigroup_length_pos q; omega

/-- Eliminates an interior dipole edge from a planar `R`-diagram, strictly reducing `Fintype.card D`
while preserving the outer `faceWord`. -/
lemma eliminate_dipole_edge {M : CMap X} {d₀ e : M.D} (hM : IsRelDiagram R M d₀)
    (he_d₀ : ¬ M.φ.SameCycle d₀ e) (hαe_d₀ : ¬ M.φ.SameCycle d₀ (M.α e))
    (hns : ¬ M.φ.SameCycle e (M.α e))
    (hopp : faceWord M (M.φ (M.α e)) = FreeGroup.invRev (faceWord M e)) :
    ∃ (M' : CMap X) (d₀' : M'.D),
      IsRelDiagram R M' d₀' ∧ faceWord M' d₀' = faceWord M d₀ ∧
      Fintype.card M'.D < Fintype.card M.D := by
  classical
  have hlen_e := cycleLen_two_le_of_isRelFace (hM.2 e he_d₀)
  obtain ⟨M₁, eqv, s₁, hplan₁, hcard₁, _, hfw_s₁, hsame_s₁, hother_orb⟩ :=
    merge_faces_across_edge (R := R) hM.1 hns hlen_e
      (cycleLen_two_le_of_isRelFace (hM.2 _ hαe_d₀))
  let d₀₁ : M₁.D := eqv.symm ⟨d₀, fun h ↦ he_d₀ (h ▸ .rfl), fun h ↦ hαe_d₀ (h ▸ .rfl)⟩
  have hd₀₁_ne : ¬ M₁.φ.SameCycle s₁ d₀₁ := fun h ↦
    (hsame_s₁ d₀₁).mp h |>.elim (fun h1 ↦ he_d₀ (by simpa [d₀₁] using h1.symm))
      fun h2 ↦ hαe_d₀ (by simpa [d₀₁] using h2.symm)
  have hL : cycleLen M.φ (M.α e) = cycleLen M.φ e := by
    have h1 := congrArg List.length hopp
    rw [faceWord_length, cycleLen_eq_of_sameCycle M.φ (⟨-1, by simp⟩ : M.φ.SameCycle _ (M.α e)),
      FreeGroup.invRev, List.length_reverse, List.length_map, faceWord_length] at h1; exact h1
  set W := (faceWord M e).drop 1
  have hW_len : W.length = cycleLen M.φ e - 1 := by rw [List.length_drop, faceWord_length]
  have hW_ne : W ≠ [] := fun h ↦ by
    have := congrArg List.length h; rw [hW_len, List.length_nil] at this; omega
  have hfw_e_cons : faceWord M e = (M.lbl e, M.dir e) :: W :=
    (List.cons_head_tail fun h ↦ by
      have := congrArg List.length h; rw [faceWord_length, List.length_nil] at this; omega
    ).symm.trans (by rw [List.head_eq_getElem, faceWord_getElem]; simp [W])
  have htk : (faceWord M (M.φ (M.α e))).take (cycleLen M.φ (M.α e) - 1) = FreeGroup.invRev W := by
    rw [hopp, hfw_e_cons, hL, show (M.lbl e, M.dir e) :: W = [(M.lbl e, M.dir e)] ++ W from rfl,
      FreeGroup.invRev_append]
    change (FreeGroup.invRev W ++ [(M.lbl e, !M.dir e)]).take (cycleLen M.φ e - 1) = _
    rw [List.take_left' (by simp [FreeGroup.invRev, hW_len])]
  let a₁ : M₁.D := (M₁.φ ^ W.length) s₁
  have hs₁_a₁ : M₁.φ.SameCycle s₁ a₁ := ⟨(W.length : ℕ), by simp [a₁]⟩
  have hfw_a₁ : faceWord M₁ a₁ = W ++ FreeGroup.invRev W := by
    have hr := faceWord_rotate M₁ s₁ W.length; rw [hfw_s₁, htk] at hr
    have hr' := List.rotate_append_length_eq (FreeGroup.invRev W) W
    rw [show (FreeGroup.invRev W).length = W.length by simp [FreeGroup.invRev]] at hr'
    exact hr.trans hr'
  have hd₀_orb := hother_orb d₀₁ hd₀₁_ne
  obtain ⟨M', d₀', hM', hfw', hlt'⟩ := zip_trivial_inner_face hplan₁
    (fun h ↦ hd₀₁_ne (hs₁_a₁.trans h.symm))
    (fun z hzd hza ↦ (hother_orb z fun hs ↦ hza (hs₁_a₁.symm.trans hs)).2.2
      (hM.2 (eqv z).1 fun hs ↦ hzd ((hd₀_orb.2.1 z).mpr (by simpa [d₀₁] using hs))))
    W hW_ne hfw_a₁
  exact ⟨M', d₀', hM', hfw'.trans (hd₀_orb.1.trans (by simp [d₀₁])), by omega⟩

/-- At any dart `e` of a pure vertex, `M.φ⁻¹ e` and `e` have opposite orientations. -/
lemma dir_φ_inv_ne_of_isVertexPure {M : CMap X} {v e : M.D}
    (hpure : IsVertexPure M v) (hve : M.σ.SameCycle v e) : M.dir (M.φ⁻¹ e) ≠ M.dir e := by
  have hσ_α : M.σ (M.α (M.φ⁻¹ e)) = e := perm_apply_inv_self M.φ e
  have hα_sc : M.σ.SameCycle v (M.α (M.φ⁻¹ e)) :=
    hve.trans ⟨-1, M.σ.injective (by rw [zpow_neg_one, perm_apply_inv_self, hσ_α])⟩
  have h1 : M.dir (M.α (M.φ⁻¹ e)) = M.dir e := (hpure _ hα_sc).trans (hpure _ hve).symm
  rw [M.hdir] at h1; cases h : M.dir (M.φ⁻¹ e) <;> cases h' : M.dir e <;> simp_all

/-- No planar `R`-diagram over a cycle-free presentation `R` can have a purely positive outer
`faceWord`. -/
lemma no_posWord_relDiagram (hR : SemigroupPresentation.IsCycleFree R)
    {M : CMap X} {d₀ : M.D} {w : FreeSemigroup X}
    (hM : IsRelDiagram R M d₀) (hfw : faceWord M d₀ = posWord w) : False := by
  classical
  suffices h : ∀ (n : ℕ) (M : CMap X) (d : M.D),
      Fintype.card M.D = n → IsRelDiagram R M d → faceWord M d = posWord w → False from
    h (Fintype.card M.D) M d₀ rfl hM hfw
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro M d hcard hM hfw
  obtain ⟨v, hpure⟩ := exists_pure_vertex hM
  have hdir_pos : ∀ e : M.D, M.φ.SameCycle d e → M.dir e = true := fun e he ↦ by
    obtain ⟨i, rfl⟩ := (sameCycle_iff_exists_fin_cycleLen M.φ d e).mp he
    have hd := congrArg Prod.snd ((faceWord_getElem M d i.1
      (by rw [faceWord_length]; exact i.2)).symm.trans (by congr 1 : (faceWord M d)[i.1]'(by
        rw [faceWord_length]; exact i.2) = (posWord w)[i.1]'(by
          rw [← hfw, faceWord_length]; exact i.2)))
    dsimp only at hd; rw [hd, posWord_getElem]
  have hint : ∀ e : M.D, M.σ.SameCycle v e → ¬ M.φ.SameCycle d e := fun e hve hde ↦
    dir_φ_inv_ne_of_isVertexPure hpure hve ((hdir_pos (M.φ⁻¹ e)
      (hde.trans ⟨-1, DFunLike.congr_fun (zpow_neg_one M.φ) e⟩)).trans (hdir_pos e hde).symm)
  obtain ⟨e, he_d, hαe_d, hns, hopp⟩ := pure_interior_vertex_has_dipole hR hM hpure hint
  obtain ⟨M', d', hM', hfw', hlt⟩ := eliminate_dipole_edge hM he_d hαe_d hns hopp
  exact ih (Fintype.card M'.D) (by omega) M' d' rfl hM' (hfw'.trans hfw)

end DipoleCancellation

end PresentedSemigroup.PlanarMap

namespace PresentedSemigroup

open PresentedSemigroup.PlanarMap

/-- **Non-triviality of positive words in cycle-free presented groups**: for any cycle-free
positive semigroup presentation `R`, no element of `PresentedSemigroup R` maps to `1` in
`PresentedGroup (SemigroupPresentation.groupRels R)`. -/
theorem toPresentedGroup_ne_one_of_isCycleFree {X : Type u}
    {R : Set (FreeSemigroup X × FreeSemigroup X)}
    (hR : SemigroupPresentation.IsCycleFree R) (s : PresentedSemigroup R) :
    toPresentedGroup R s ≠ 1 := by
  classical
  induction s using PresentedSemigroup.inductionOn with | h w =>
  intro h1; rw [toPresentedGroup_mk, ← freeGroup_mk_posWord] at h1
  obtain ⟨M₀, d₀, hM₀, hfw₀⟩ := exists_relDiagram_of_mem_normalClosure (posWord_ne_nil w)
    (isReduced_posWord w) ((QuotientGroup.eq_one_iff _).mp h1)
  exact no_posWord_relDiagram hR hM₀ hfw₀

end PresentedSemigroup
