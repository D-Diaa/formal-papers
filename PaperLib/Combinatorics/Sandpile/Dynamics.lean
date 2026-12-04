/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Sandpile.Duality

/-!
# Abelian Sandpile Dynamics, Confluence, and Recurrent-State Group

For a finite multigraph `G : Graph α β` with sink `s : V(G)`, this module formalizes abelian
sandpile dynamics on `NonSink G s → ℕ`: non-loop vertex degrees `nonSinkDegree`, stability
`IsStable`, legal single-vertex toppling `CanTopple` and `topple`, legal toppling sequences
`IsLegalToppleSeq` with odometers `seqOdometer` and terminal configurations `applyToppleSeq`,
termination via the Green potential `relaxWeight`, the least-action principle
`seqOdometer_le_of_isStable`, order-independent relaxation `relax` (`φ°`), recurrent states
`IsRecurrent`, the `AddCommGroup` structure on `RecurrentState G s hG` via `(φ, ψ) ↦ (φ + ψ)°`,
and `RecurrentState G s hG ≃+ SandpileGroup G s` with unique coset decomposition and `C₄` witnesses.

## Main declarations

- `Sandpile.nonSinkDegree`, `Sandpile.natCast_nonSinkDegree_eq_neg_reducedLaplacianMatrix`,
  `Sandpile.nonSinkDegree_pos`: non-loop degree, `-Δ_{v,v}` identity, and positivity.
- `Sandpile.IsStable`, `Sandpile.CanTopple`, `Sandpile.topple`,
  `Sandpile.natCast_topple_of_canTopple`: stability, toppling threshold, and `φ + Δ δ_v` transition.
- `Sandpile.applyToppleSeq`, `Sandpile.IsLegalToppleSeq`, `Sandpile.seqOdometer`,
  `Sandpile.natCast_applyToppleSeq_of_isLegalToppleSeq`: legal toppling sequences and odometers.
- `Sandpile.relaxWeight`, `Sandpile.relaxWeight_pos`, `Sandpile.exists_stabilizing_toppleSeq`,
  `Sandpile.seqOdometer_le_of_isStable`, `Sandpile.relax`, `Sandpile.isStable_relax`,
  `Sandpile.eq_relax_of_isLegalToppleSeq_of_isStable`, `Sandpile.relax_of_isStable`,
  `Sandpile.sub_relax_mem_range_reducedLaplacianHom`, `Sandpile.relax_add_relax_left`,
  `Sandpile.relax_add_relax_right`: termination, least-action, confluence, and abelianness.
- `Sandpile.IsRecurrent`, `Sandpile.RecurrentState`, `Sandpile.recurrentToSandpile`,
  `Sandpile.recurrentEquivSandpileGroup`, `Sandpile.existsUnique_recurrent_decomposition`,
  `Sandpile.existsUnique_recurrent_decomposition_pair`,
  `Sandpile.not_isRecurrent_zero_of_isInterior`: recurrent group, isomorphism with `SandpileGroup`,
  unique `f = φ + Δ H` decomposition, and `cycleFourGraph` witnesses.
-/

@[expose] public section

open Matrix
open scoped Graph

universe u v

namespace Sandpile

private lemma natCast_finsum_ite_one {β : Type*} (s : Set β) (p : β → Prop) :
    ((∑ᶠ e ∈ s, @ite ℕ (p e) (Classical.propDecidable _) 1 0 : ℕ) : ℤ) =
      ∑ᶠ e ∈ s, @ite ℤ (p e) (Classical.propDecidable _) 1 0 := by
  classical
  let fN : β → ℕ := fun e ↦ if e ∈ s ∧ p e then 1 else 0
  let fZ : β → ℤ := fun e ↦ if e ∈ s ∧ p e then 1 else 0
  have hmemN : (∑ᶠ e ∈ s, if p e then (1 : ℕ) else 0) = ∑ᶠ e, fN e :=
    finsum_congr fun e ↦ by by_cases hs : e ∈ s <;> simp [fN, hs]
  have hmemZ : (∑ᶠ e ∈ s, if p e then (1 : ℤ) else 0) = ∑ᶠ e, fZ e :=
    finsum_congr fun e ↦ by by_cases hs : e ∈ s <;> simp [fZ, hs]
  have hcast : ∀ e, (fN e : ℤ) = fZ e := fun e ↦ by by_cases h : e ∈ s ∧ p e <;> simp [fN, fZ, h]
  have hsupp : Function.support fZ = Function.support fN := by
    ext e; by_cases h : e ∈ s ∧ p e <;> simp [fN, fZ, h]
  rw [hmemN, hmemZ]
  by_cases hfin : (Function.support fN).Finite
  · have hfinZ : (Function.support fZ).Finite := hsupp ▸ hfin
    rw [finsum_eq_sum fN hfin, finsum_eq_sum fZ hfinZ, Nat.cast_sum]
    exact Finset.sum_bij (fun e _ ↦ e)
      (fun e he ↦ hfinZ.mem_toFinset.mpr (hsupp ▸ hfin.mem_toFinset.mp he)) (fun _ _ _ _ h ↦ h)
      (fun e he ↦ ⟨e, hfin.mem_toFinset.mpr (hsupp ▸ hfinZ.mem_toFinset.mp he), rfl⟩)
      fun e _ ↦ hcast e
  · rw [finsum_of_infinite_support hfin, finsum_of_infinite_support (hsupp ▸ hfin), Nat.cast_zero]

private lemma exists_nonloop_of_walk_ne {α : Type u} {β : Type v} {G : Graph α β} {x y : α}
    (w : G.Walk x y) (hxy : x ≠ y) : ∃ e ∈ E(G), G.IsNonloopAt e x := by
  induction w with
  | nil => exact (hxy rfl).elim
  | @cons a b _ e he _ ih =>
    by_cases hab : a = b
    · subst hab; exact ih hxy
    · exact ⟨e, he.edge_mem, b, Ne.symm hab, he⟩

/-! ### 1. Non-Sink Degree, Sandpile States, Stability, and Single-Vertex Toppling -/

section Toppling

variable {α : Type u} {β : Type v}

/-- The non-loop degree of a non-sink vertex `v` in `G`, counting non-loop edges incident to `v`. -/
noncomputable def nonSinkDegree (G : Graph α β) (s : V(G)) (v : NonSink G s) : ℕ :=
  ∑ᶠ e ∈ E(G), @ite ℕ (G.IsNonloopAt e v.1.1) (Classical.propDecidable _) 1 0

theorem nonSinkDegree_def (G : Graph α β) (s : V(G)) (v : NonSink G s) :
    nonSinkDegree G s v =
      ∑ᶠ e ∈ E(G), @ite ℕ (G.IsNonloopAt e v.1.1) (Classical.propDecidable _) 1 0 := rfl

/-- Over `ℤ`, `nonSinkDegree G s v` equals `-reducedLaplacianMatrix G s v v`. -/
@[simp, grind =]
theorem natCast_nonSinkDegree_eq_neg_reducedLaplacianMatrix (G : Graph α β) (s : V(G))
    (v : NonSink G s) : (nonSinkDegree G s v : ℤ) = -reducedLaplacianMatrix G s v v := by
  rw [nonSinkDegree_def, reducedLaplacianMatrix_apply_self, neg_neg]
  exact natCast_finsum_ite_one E(G) fun e ↦ G.IsNonloopAt e v.1.1

theorem reducedLaplacianMatrix_apply_self_eq_neg_nonSinkDegree (G : Graph α β) (s : V(G))
    (v : NonSink G s) : reducedLaplacianMatrix G s v v = -(nonSinkDegree G s v : ℤ) := by
  rw [natCast_nonSinkDegree_eq_neg_reducedLaplacianMatrix, neg_neg]

/-- On a finite connected multigraph, every non-sink vertex has positive non-loop degree. -/
theorem nonSinkDegree_pos (G : Graph α β) [Finite E(G)] (s : V(G)) (hG : G.Connected)
    (v : NonSink G s) : 0 < nonSinkDegree G s v := by
  classical
  obtain ⟨_, hreach⟩ := Graph.connected_iff_forall_reachable.mp hG
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp (hreach v.1.2 s.2)
  obtain ⟨e₀, he₀, hnl⟩ := exists_nonloop_of_walk_ne w fun h ↦ v.2 (Subtype.ext h)
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [nonSinkDegree_def, finsum_mem_eq_finite_toFinset_sum _ hEfin]
  exact lt_of_lt_of_le (by simp [hnl])
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hEfin.mem_toFinset.mpr he₀))

/-- A sandpile state `φ : NonSink G s → ℕ` is stable if `φ v < nonSinkDegree G s v` everywhere. -/
def IsStable (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) : Prop :=
  ∀ v : NonSink G s, φ v < nonSinkDegree G s v

theorem isStable_def (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) :
    IsStable G s φ = ∀ v : NonSink G s, φ v < nonSinkDegree G s v := rfl

@[simp, grind =]
theorem isStable_iff (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) :
    IsStable G s φ ↔ ∀ v : NonSink G s, φ v < nonSinkDegree G s v := Iff.rfl

/-- On a finite connected multigraph, the zero configuration is stable. -/
theorem isStable_zero (G : Graph α β) [Finite E(G)] (s : V(G)) (hG : G.Connected) :
    IsStable G s 0 := fun v ↦ nonSinkDegree_pos G s hG v

/-- A non-sink vertex `v` can legally topple in state `φ` if `nonSinkDegree G s v ≤ φ v`. -/
def CanTopple (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v : NonSink G s) : Prop :=
  nonSinkDegree G s v ≤ φ v

theorem canTopple_def (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v : NonSink G s) :
    CanTopple G s φ v = (nonSinkDegree G s v ≤ φ v) := rfl

@[simp, grind =]
theorem canTopple_iff (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v : NonSink G s) :
    CanTopple G s φ v ↔ nonSinkDegree G s v ≤ φ v := Iff.rfl

theorem isStable_iff_forall_not_canTopple (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) :
    IsStable G s φ ↔ ∀ v : NonSink G s, ¬ CanTopple G s φ v := by
  simp only [isStable_iff, canTopple_iff, not_le]

theorem not_isStable_iff_exists_canTopple (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) :
    ¬ IsStable G s φ ↔ ∃ v : NonSink G s, CanTopple G s φ v := by
  simp only [isStable_iff_forall_not_canTopple, not_forall, not_not]

theorem CanTopple.mono {G : Graph α β} {s : V(G)} {φ ψ : NonSink G s → ℕ} {v : NonSink G s}
    (h : CanTopple G s φ v) (hφψ : φ ≤ ψ) : CanTopple G s ψ v := le_trans h (hφψ v)

private noncomputable def nonSinkLinkCount (G : Graph α β) (s : V(G)) (v w : NonSink G s) : ℕ :=
  ∑ᶠ e ∈ E(G), @ite ℕ (G.IsLink e v.1.1 w.1.1) (Classical.propDecidable _) 1 0

private lemma natCast_nonSinkLinkCount_eq_reducedLaplacianMatrix (G : Graph α β) (s : V(G))
    {v w : NonSink G s} (hvw : v ≠ w) :
    (nonSinkLinkCount G s v w : ℤ) = reducedLaplacianMatrix G s v w := by
  rw [nonSinkLinkCount, reducedLaplacianMatrix_apply_of_ne G s hvw]
  exact natCast_finsum_ite_one E(G) fun e ↦ G.IsLink e v.1.1 w.1.1

private lemma pos_nonSinkLinkCount_of_isLink (G : Graph α β) [Finite E(G)] {s : V(G)}
    {v u : NonSink G s} {e : β} (hlk : G.IsLink e v.1.1 u.1.1) : 0 < nonSinkLinkCount G s v u := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [nonSinkLinkCount, finsum_mem_eq_finite_toFinset_sum _ hEfin]
  exact lt_of_lt_of_le (by simp [hlk])
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hEfin.mem_toFinset.mpr hlk.edge_mem))

private noncomputable def sinkLinkCount (G : Graph α β) (s : V(G)) (v : NonSink G s) : ℕ :=
  ∑ᶠ e ∈ E(G), @ite ℕ (G.IsLink e v.1.1 s.1) (Classical.propDecidable _) 1 0

private lemma pos_sinkLinkCount_of_isLink (G : Graph α β) [Finite E(G)] {s : V(G)}
    {v : NonSink G s} {e : β} (hlk : G.IsLink e v.1.1 s.1) : 0 < sinkLinkCount G s v := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [sinkLinkCount, finsum_mem_eq_finite_toFinset_sum _ hEfin]
  exact lt_of_lt_of_le (by simp [hlk])
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (hEfin.mem_toFinset.mpr hlk.edge_mem))

/-- Single-vertex toppling of `v` from state `φ`: removes `nonSinkDegree G s v` grains from `v`
and adds one grain along each edge linking `v` to another non-sink vertex `w`. -/
noncomputable def topple (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v : NonSink G s) :
    NonSink G s → ℕ := fun w ↦
  @ite ℕ (w = v) (Classical.propDecidable _) (φ v - nonSinkDegree G s v)
    (φ w + ∑ᶠ e ∈ E(G), @ite ℕ (G.IsLink e w.1.1 v.1.1) (Classical.propDecidable _) 1 0)

theorem topple_def (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v w : NonSink G s) :
    topple G s φ v w = @ite ℕ (w = v) (Classical.propDecidable _) (φ v - nonSinkDegree G s v)
      (φ w + ∑ᶠ e ∈ E(G), @ite ℕ (G.IsLink e w.1.1 v.1.1) (Classical.propDecidable _) 1 0) := rfl

@[simp, grind =]
theorem topple_apply_self (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v : NonSink G s) :
    topple G s φ v v = φ v - nonSinkDegree G s v := by simp [topple]

theorem topple_apply_self_add_nonSinkDegree {G : Graph α β} {s : V(G)} {φ : NonSink G s → ℕ}
    {v : NonSink G s} (h : CanTopple G s φ v) :
    topple G s φ v v + nonSinkDegree G s v = φ v := by
  rw [topple_apply_self]; exact Nat.sub_add_cancel h

theorem topple_apply_of_ne (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ)
    {v w : NonSink G s} (hwv : w ≠ v) : topple G s φ v w =
      φ w + ∑ᶠ e ∈ E(G), @ite ℕ (G.IsLink e w.1.1 v.1.1) (Classical.propDecidable _) 1 0 := by
  simp [topple, hwv]

theorem le_topple_of_ne (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) {v w : NonSink G s}
    (hwv : w ≠ v) : φ w ≤ topple G s φ v w := by
  rw [topple_apply_of_ne G s φ hwv]; exact Nat.le_add_right _ _

/-- Adding grains commutes with any legal single-vertex toppling. -/
theorem topple_add_right_of_canTopple {G : Graph α β} {s : V(G)} {φ : NonSink G s → ℕ}
    (ψ : NonSink G s → ℕ) {v : NonSink G s} (h : CanTopple G s φ v) :
    topple G s (φ + ψ) v = topple G s φ v + ψ := by
  ext w; by_cases hwv : w = v
  · subst hwv; simp only [topple_def, ↓reduceIte, Pi.add_apply]; exact Nat.sub_add_comm h
  · rw [Pi.add_apply, topple_apply_of_ne G s _ hwv, topple_apply_of_ne G s _ hwv, Pi.add_apply]
    omega

/-- Whenever `v` can legally topple in `φ`, toppling `v` adds `Δ δ_v` over `ℤ`. -/
theorem natCast_topple_of_canTopple [DecidableEq α] (G : Graph α β) [Fintype V(G)] (s : V(G))
    {φ : NonSink G s → ℕ} {v : NonSink G s} (h : CanTopple G s φ v) (w : NonSink G s) :
    (topple G s φ v w : ℤ) = (φ w : ℤ) + reducedLaplacianHom G s ℤ (Pi.single v 1) w := by
  have hsingle : reducedLaplacianHom G s ℤ (Pi.single v 1) w = reducedLaplacianMatrix G s w v := by
    rw [reducedLaplacianHom_apply, Finset.sum_eq_single v]
    · simp
    · intro z _ hzv; simp [Pi.single_eq_of_ne hzv]
    · simp
  rw [hsingle]; by_cases hwv : w = v
  · subst hwv; simp only [topple_def, ↓reduceIte]
    rw [Nat.cast_sub h, reducedLaplacianMatrix_apply_self_eq_neg_nonSinkDegree]; ring
  · rw [topple_apply_of_ne G s φ hwv, Nat.cast_add,
      ← natCast_nonSinkLinkCount_eq_reducedLaplacianMatrix G s hwv]; rfl

end Toppling

/-! ### 2. Legal Toppling Sequences and Odometers -/

section ToppleSeq

variable {α : Type u} {β : Type v}

/-- Terminal state reached by applying a list of vertex topplings `seq` left-to-right from `φ`. -/
noncomputable def applyToppleSeq (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ)
    (seq : List (NonSink G s)) : NonSink G s → ℕ := seq.foldl (topple G s) φ

theorem applyToppleSeq_def (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ)
    (seq : List (NonSink G s)) : applyToppleSeq G s φ seq = seq.foldl (topple G s) φ := rfl

@[simp, grind =]
theorem applyToppleSeq_nil (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) :
    applyToppleSeq G s φ [] = φ := rfl

@[simp, grind =]
theorem applyToppleSeq_cons (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v : NonSink G s)
    (seq : List (NonSink G s)) :
    applyToppleSeq G s φ (v :: seq) = applyToppleSeq G s (topple G s φ v) seq := rfl

@[simp, grind =]
theorem applyToppleSeq_append (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ)
    (seq₁ seq₂ : List (NonSink G s)) : applyToppleSeq G s φ (seq₁ ++ seq₂) =
      applyToppleSeq G s (applyToppleSeq G s φ seq₁) seq₂ := List.foldl_append

/-- A toppling sequence `seq` is legal from `φ` if each vertex in `seq` can topple when fired. -/
def IsLegalToppleSeq (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) :
    List (NonSink G s) → Prop
  | [] => True
  | v :: rest => CanTopple G s φ v ∧ IsLegalToppleSeq G s (topple G s φ v) rest

@[simp]
theorem isLegalToppleSeq_nil (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) :
    IsLegalToppleSeq G s φ [] := trivial

@[simp, grind =]
theorem isLegalToppleSeq_cons (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ) (v : NonSink G s)
    (seq : List (NonSink G s)) : IsLegalToppleSeq G s φ (v :: seq) ↔
      CanTopple G s φ v ∧ IsLegalToppleSeq G s (topple G s φ v) seq := Iff.rfl

@[simp, grind =]
theorem isLegalToppleSeq_append (G : Graph α β) (s : V(G)) (φ : NonSink G s → ℕ)
    (seq₁ seq₂ : List (NonSink G s)) : IsLegalToppleSeq G s φ (seq₁ ++ seq₂) ↔
      IsLegalToppleSeq G s φ seq₁ ∧ IsLegalToppleSeq G s (applyToppleSeq G s φ seq₁) seq₂ := by
  induction seq₁ generalizing φ with
  | nil => simp
  | cons v rest ih =>
    simp only [List.cons_append, isLegalToppleSeq_cons, applyToppleSeq_cons, ih, and_assoc]

/-- Legal toppling sequences remain legal and commute with adding a configuration `ψ`. -/
theorem IsLegalToppleSeq.add_right {G : Graph α β} {s : V(G)} {φ : NonSink G s → ℕ}
    (ψ : NonSink G s → ℕ) {seq : List (NonSink G s)} (hseq : IsLegalToppleSeq G s φ seq) :
    IsLegalToppleSeq G s (φ + ψ) seq ∧
      applyToppleSeq G s (φ + ψ) seq = applyToppleSeq G s φ seq + ψ := by
  induction seq generalizing φ with
  | nil => exact ⟨trivial, rfl⟩
  | cons v rest ih =>
    rcases hseq with ⟨hv, hrest⟩; obtain ⟨hleg, happ⟩ := ih hrest
    rw [isLegalToppleSeq_cons, applyToppleSeq_cons, topple_add_right_of_canTopple ψ hv]
    exact ⟨⟨hv.mono fun u ↦ Nat.le_add_right (φ u) (ψ u), hleg⟩, happ⟩

/-- The odometer of a sequence `seq`, counting how many times each element occurs in `seq`. -/
def seqOdometer {γ : Type*} [DecidableEq γ] (seq : List γ) (v : γ) : ℕ := seq.count v

theorem seqOdometer_def {γ : Type*} [DecidableEq γ] (seq : List γ) (v : γ) :
    seqOdometer seq v = seq.count v := rfl

@[simp, grind =]
theorem seqOdometer_nil {γ : Type*} [DecidableEq γ] :
    seqOdometer ([] : List γ) = 0 := by ext v; simp [seqOdometer]

@[simp, grind =]
theorem seqOdometer_cons {γ : Type*} [DecidableEq γ] (u : γ) (seq : List γ) :
    seqOdometer (u :: seq) = Pi.single u 1 + seqOdometer seq := by
  ext v; simp only [seqOdometer, List.count_cons, Pi.add_apply, Pi.single_apply, beq_iff_eq]
  by_cases huv : u = v <;> simp [huv, eq_comm, Nat.add_comm]

@[simp, grind =]
theorem seqOdometer_append {γ : Type*} [DecidableEq γ] (seq₁ seq₂ : List γ) :
    seqOdometer (seq₁ ++ seq₂) = seqOdometer seq₁ + seqOdometer seq₂ := by
  ext v; simp [seqOdometer, List.count_append]

/-- The sum of the odometer over a finite vertex type equals the length of the sequence. -/
theorem sum_seqOdometer {γ : Type*} [DecidableEq γ] [Fintype γ] (seq : List γ) :
    ∑ v : γ, seqOdometer seq v = seq.length := by
  induction seq with
  | nil => simp
  | cons u rest ih =>
    let s1 : γ → ℕ := Pi.single u 1
    have hs1 : ∑ v : γ, s1 v = 1 := by
      rw [Finset.sum_eq_single u]
      · simp [s1]
      · intro b _ hbu; simp [s1, Pi.single_eq_of_ne hbu]
      · simp
    have hsum : ∑ v : γ, (s1 + seqOdometer rest) v =
        (∑ v : γ, s1 v) + ∑ v : γ, seqOdometer rest v := Finset.sum_add_distrib
    rw [seqOdometer_cons, hsum, hs1, ih, List.length_cons]; omega

/-- Odometer balance formula: `(applyToppleSeq G s φ seq w : ℤ) = φ w + Δ(seqOdometer seq) w`. -/
theorem natCast_applyToppleSeq_of_isLegalToppleSeq [DecidableEq α] (G : Graph α β) [Fintype V(G)]
    (s : V(G)) {φ : NonSink G s → ℕ} {seq : List (NonSink G s)}
    (hseq : IsLegalToppleSeq G s φ seq) (w : NonSink G s) : (applyToppleSeq G s φ seq w : ℤ) =
      (φ w : ℤ) + reducedLaplacianHom G s ℤ (fun z ↦ (seqOdometer seq z : ℤ)) w := by
  induction seq generalizing φ with
  | nil => simp
  | cons v rest ih =>
    rcases hseq with ⟨hv, hrest⟩
    have hsplit : (fun z ↦ (seqOdometer (v :: rest) z : ℤ)) =
        Pi.single v (1 : ℤ) + fun z ↦ (seqOdometer rest z : ℤ) := by
      ext z; simp only [seqOdometer_cons, Pi.add_apply, Nat.cast_add, Pi.single_apply]
      by_cases hzv : z = v <;> simp [hzv]
    rw [applyToppleSeq_cons, ih hrest, natCast_topple_of_canTopple G s hv w, hsplit, map_add,
      Pi.add_apply, add_assoc]

private lemma exists_list_seqOdometer_eq_aux {γ : Type*} [DecidableEq γ] :
    ∀ (t : Finset γ) (w : γ → ℕ), (∀ v ∉ t, w v = 0) → ∃ seq : List γ, seqOdometer seq = w := by
  intro t; induction t using Finset.induction_on with
  | empty => exact fun w hw ↦
      ⟨[], funext fun v ↦ by rw [seqOdometer_nil, Pi.zero_apply, hw v (Finset.notMem_empty v)]⟩
  | @insert a t _ ih =>
    intro w hw; let w' : γ → ℕ := Function.update w a 0
    obtain ⟨seq', hseq'⟩ := ih w' fun v hv ↦ by
      by_cases hva : v = a
      · subst hva; simp [w']
      · simp only [w', Function.update_of_ne hva]
        exact hw v fun hmem ↦ (Finset.mem_insert.mp hmem).elim hva hv
    refine ⟨List.replicate (w a) a ++ seq', funext fun v ↦ ?_⟩
    rw [seqOdometer_append, Pi.add_apply, hseq', seqOdometer_def, List.count_replicate]
    by_cases hva : a = v
    · subst hva; simp [w']
    · simp [hva, w', Function.update_of_ne (Ne.symm hva)]

private lemma isLegalToppleSeq_of_mul_nonSinkDegree_le [DecidableEq α] (G : Graph α β) (s : V(G))
    {seq : List (NonSink G s)} : ∀ {ψ : NonSink G s → ℕ},
      (∀ v : NonSink G s, seqOdometer seq v * nonSinkDegree G s v ≤ ψ v) →
        IsLegalToppleSeq G s ψ seq := by
  induction seq with
  | nil => exact fun _ ↦ trivial
  | cons u rest ih =>
    intro ψ hψ
    have hu_le : (1 + seqOdometer rest u) * nonSinkDegree G s u ≤ ψ u := by
      simpa [seqOdometer_cons] using hψ u
    have hcan : CanTopple G s ψ u := by rw [canTopple_iff]; nlinarith
    refine ⟨hcan, ih fun v ↦ ?_⟩; by_cases hvu : v = u
    · subst hvu; rw [topple_apply_self]
      have : nonSinkDegree G s v + seqOdometer rest v * nonSinkDegree G s v ≤ ψ v := by
        nlinarith [hu_le]
      omega
    · exact le_trans (by simpa [seqOdometer_cons, Pi.single_eq_of_ne hvu] using hψ v)
        (le_topple_of_ne G s ψ hvu)

private lemma exists_stabilizing_toppleSeq_aux (G : Graph α β) (s : V(G)) :
    ∀ (n : ℕ) (φ : NonSink G s → ℕ),
      (∀ seq : List (NonSink G s), IsLegalToppleSeq G s φ seq → seq.length ≤ n) →
        ∃ seq : List (NonSink G s),
          IsLegalToppleSeq G s φ seq ∧ IsStable G s (applyToppleSeq G s φ seq)
  | 0, φ, hbound => ⟨[], trivial, by
      by_contra hnstab; obtain ⟨v, hv⟩ := (not_isStable_iff_exists_canTopple G s φ).mp hnstab
      have h1 := hbound [v] ⟨hv, trivial⟩; simp at h1⟩
  | n + 1, φ, hbound => by
    by_cases hstab : IsStable G s φ
    · exact ⟨[], trivial, hstab⟩
    · obtain ⟨v, hv⟩ := (not_isStable_iff_exists_canTopple G s φ).mp hstab
      obtain ⟨rest, hrest, hstab'⟩ := exists_stabilizing_toppleSeq_aux G s n (topple G s φ v)
        fun rest hleg ↦ Nat.le_of_succ_le_succ (hbound (v :: rest) ⟨hv, hleg⟩)
      exact ⟨v :: rest, ⟨hv, hrest⟩, hstab'⟩

end ToppleSeq

/-! ### 3. Discrete Maximum Principle, Green Potential, and Least-Action Principle -/

section MaximumPrinciple

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)]

private lemma nonSinkDegree_eq_sum_nonSinkLinkCount_add_sinkLinkCount [Finite E(G)] (s : V(G))
    (v : NonSink G s) : nonSinkDegree G s v =
      (∑ u ∈ Finset.univ.erase v, nonSinkLinkCount G s v u) + sinkLinkCount G s v := by
  classical
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [nonSinkDegree_def, finsum_mem_eq_finite_toFinset_sum _ hEfin]
  have hlink : ∀ u ∈ Finset.univ.erase v, nonSinkLinkCount G s v u =
      ∑ e ∈ hEfin.toFinset, if G.IsLink e v.1.1 u.1.1 then 1 else 0 :=
    fun u _ ↦ by rw [nonSinkLinkCount, finsum_mem_eq_finite_toFinset_sum _ hEfin]
  have hsink : sinkLinkCount G s v = ∑ e ∈ hEfin.toFinset, if G.IsLink e v.1.1 s.1 then 1 else 0 :=
    by rw [sinkLinkCount, finsum_mem_eq_finite_toFinset_sum _ hEfin]
  rw [Finset.sum_congr rfl hlink, Finset.sum_comm, hsink, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hnl : G.IsNonloopAt e v.1.1
  · simp only [hnl, ↓reduceIte]; rcases hnl with ⟨w, hwv, hvw⟩
    let wV : V(G) := ⟨w, hvw.right_mem⟩
    by_cases hws : wV = s
    · have hlks : G.IsLink e v.1.1 s.1 := (congrArg Subtype.val hws) ▸ hvw
      have h0 : ∑ x ∈ Finset.univ.erase v, (if G.IsLink e v.1.1 x.1.1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          exact fun hlk ↦ x.2 (Subtype.ext (hlks.right_unique hlk).symm)
      rw [h0]; simp [hlks]
    · let u₀ : NonSink G s := ⟨wV, hws⟩
      have hu₀v : u₀ ≠ v := fun h ↦ hwv (congrArg (fun z : NonSink G s ↦ z.1.1) h)
      have hnls : ¬ G.IsLink e v.1.1 s.1 := fun hlks ↦ hws (Subtype.ext (hvw.right_unique hlks))
      have h1 : ∑ x ∈ Finset.univ.erase v, (if G.IsLink e v.1.1 x.1.1 then 1 else 0) = 1 :=
        (Finset.sum_eq_single u₀
          (fun x _ hxu ↦ by
            simp only [ite_eq_right_iff, one_ne_zero, imp_false]
            exact fun hlk ↦ hxu (Subtype.ext (Subtype.ext (hvw.right_unique hlk).symm)))
          fun hmem ↦ (hmem (Finset.mem_erase.mpr ⟨hu₀v, Finset.mem_univ u₀⟩)).elim).trans
          (by simp [u₀, wV, hvw])
      rw [h1]; simp [hnls]
  · simp only [hnl, ↓reduceIte]
    have hnls : ¬ G.IsLink e v.1.1 s.1 := fun hlks ↦
      hnl ⟨s.1, fun h ↦ v.2 (Subtype.ext h.symm), hlks⟩
    have h0 : ∑ x ∈ Finset.univ.erase v, (if G.IsLink e v.1.1 x.1.1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun hlk ↦ hnl ⟨x.1.1, fun h ↦ (Finset.mem_erase.mp hx).1
          (Subtype.ext (Subtype.ext h)), hlk⟩
    rw [h0]; simp [hnls]

private lemma reducedLaplacianR_apply_diff [Finite E(G)] (s : V(G)) (f : NonSink G s → ℝ)
    (v : NonSink G s) : reducedLaplacianR G s f v =
      (∑ u ∈ Finset.univ.erase v, (nonSinkLinkCount G s v u : ℝ) * (f u - f v)) -
        (sinkLinkCount G s v : ℝ) * f v := by
  rw [reducedLaplacianR_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    reducedLaplacianMatrix_apply_self_eq_neg_nonSinkDegree, Int.cast_neg, Int.cast_natCast,
    nonSinkDegree_eq_sum_nonSinkLinkCount_add_sinkLinkCount G s v, Nat.cast_add, Nat.cast_sum]
  have hoff : ∑ u ∈ Finset.univ.erase v, (reducedLaplacianMatrix G s v u : ℝ) * f u =
      ∑ u ∈ Finset.univ.erase v, (nonSinkLinkCount G s v u : ℝ) * f u :=
    Finset.sum_congr rfl fun u hu ↦ by
      have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
      rw [← natCast_nonSinkLinkCount_eq_reducedLaplacianMatrix G s hvu, Int.cast_natCast]
  have hsub : ∑ u ∈ Finset.univ.erase v, (nonSinkLinkCount G s v u : ℝ) * (f u - f v) =
      (∑ u ∈ Finset.univ.erase v, (nonSinkLinkCount G s v u : ℝ) * f u) -
        (∑ u ∈ Finset.univ.erase v, (nonSinkLinkCount G s v u : ℝ)) * f v := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hoff, hsub]; ring

/-- Discrete maximum principle: if `0 ≤ Δ_ℝ f` everywhere on connected `G`, then `f ≤ 0`. -/
theorem nonpos_of_reducedLaplacianR_nonneg [Finite E(G)] (s : V(G)) (hG : G.Connected)
    {f : NonSink G s → ℝ} (hf : ∀ v : NonSink G s, 0 ≤ reducedLaplacianR G s f v)
    (v : NonSink G s) : f v ≤ 0 := by
  by_contra hvpos; push Not at hvpos
  obtain ⟨m, -, hmmax⟩ := Finset.exists_max_image Finset.univ f ⟨v, Finset.mem_univ v⟩
  have hmpos : 0 < f m := lt_of_lt_of_le hvpos (hmmax v (Finset.mem_univ v))
  have hstep : ∀ z : NonSink G s, f z = f m → sinkLinkCount G s z = 0 ∧
      ∀ u ∈ Finset.univ.erase z, 0 < nonSinkLinkCount G s z u → f u = f m := fun z hzm ↦ by
    have hle : ∀ u ∈ Finset.univ.erase z,
        (nonSinkLinkCount G s z u : ℝ) * (f u - f z) ≤ 0 := fun u _ ↦
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith [hmmax u (Finset.mem_univ u)])
    have hsum_le := Finset.sum_nonpos hle
    have hsink_nonneg : 0 ≤ (sinkLinkCount G s z : ℝ) * f z :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hlap := hf z; rw [reducedLaplacianR_apply_diff G s f z] at hlap
    have hsink_zero : (sinkLinkCount G s z : ℝ) * f z = 0 := by linarith
    have hsum_zero : ∑ u ∈ Finset.univ.erase z,
        (nonSinkLinkCount G s z u : ℝ) * (f u - f z) = 0 := by linarith
    refine ⟨(mul_eq_zero.mp hsink_zero).elim Nat.cast_eq_zero.mp fun _ ↦ by linarith,
      fun u hu hpos ↦ ?_⟩
    have hneg_zero : ∑ w ∈ Finset.univ.erase z,
        -((nonSinkLinkCount G s z w : ℝ) * (f w - f z)) = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦ neg_nonneg.mpr (hle w hw)).mp
      hneg_zero u hu
    exact (mul_eq_zero.mp (neg_eq_zero.mp h0)).elim
      (fun hc ↦ (ne_of_gt (Nat.cast_pos.mpr hpos) hc).elim) fun _ ↦ by linarith
  have hwalk : ∀ {a c : α}, G.Walk a c → c = s.1 → (ha : a ∈ V(G)) →
      (has : (⟨a, ha⟩ : V(G)) ≠ s) → f ⟨⟨a, ha⟩, has⟩ = f m → False := by
    intro a c w; induction w with
    | nil => exact fun hc _ has _ ↦ has (Subtype.ext hc)
    | @cons a b _ e he _ ih =>
      intro hc ha has hfa; let z : NonSink G s := ⟨⟨a, ha⟩, has⟩
      obtain ⟨hz_sink, hz_adj⟩ := hstep z hfa
      by_cases hab : a = b
      · subst hab; exact ih hc ha has hfa
      · let bV : V(G) := ⟨b, he.right_mem⟩
        by_cases hbs : bV = s
        · have hb_eq : b = s.1 := congrArg Subtype.val hbs
          exact absurd hz_sink (ne_of_gt (pos_sinkLinkCount_of_isLink G (s := s)
            (v := z) (hb_eq ▸ he)))
        · let u : NonSink G s := ⟨bV, hbs⟩
          have huz : u ≠ z := fun h ↦ hab (congrArg (fun q : NonSink G s ↦ q.1.1) h).symm
          exact ih hc he.right_mem hbs (hz_adj u (Finset.mem_erase.mpr ⟨huz, Finset.mem_univ u⟩)
            (pos_nonSinkLinkCount_of_isLink G he))
  obtain ⟨_, hreach⟩ := Graph.connected_iff_forall_reachable.mp hG
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hreach m.1.2 s.2)
  exact hwalk p rfl m.1.2 m.2 rfl

/-- Integer discrete maximum principle: if `0 ≤ Δ H` everywhere on connected `G`, then `H ≤ 0`. -/
theorem nonpos_of_reducedLaplacianHom_int_nonneg [Finite E(G)] (s : V(G)) (hG : G.Connected)
    {H : NonSink G s → ℤ} (hH : ∀ v : NonSink G s, 0 ≤ reducedLaplacianHom G s ℤ H v)
    (v : NonSink G s) : H v ≤ 0 := by
  have hR : ∀ u : NonSink G s, 0 ≤ reducedLaplacianR G s (fun w ↦ (H w : ℝ)) u := fun u ↦ by
    rw [reducedLaplacianR_eq_hom]
    have hnat := map_reducedLaplacianHom G s (Int.castAddHom ℝ) H u
    change ((reducedLaplacianHom G s ℤ H u : ℤ) : ℝ) =
      reducedLaplacianHom G s ℝ (fun w ↦ (H w : ℝ)) u at hnat
    rw [← hnat]; exact_mod_cast hH u
  exact_mod_cast nonpos_of_reducedLaplacianR_nonneg G s hG hR v

/-- The strictly positive Green weight `h = Δ_ℝ⁻¹(-1)` whose Laplacian is identically `-1`. -/
noncomputable def relaxWeight [Finite E(G)] (s : V(G)) (hG : G.Connected) : NonSink G s → ℝ :=
  (reducedLaplacianREquiv G s hG).symm (-1)

theorem relaxWeight_def [Finite E(G)] (s : V(G)) (hG : G.Connected) :
    relaxWeight G s hG = (reducedLaplacianREquiv G s hG).symm (-1) := rfl

theorem reducedLaplacianR_relaxWeight [Finite E(G)] (s : V(G)) (hG : G.Connected) :
    reducedLaplacianR G s (relaxWeight G s hG) = -1 :=
  (reducedLaplacianREquiv G s hG).apply_symm_apply (-1)

@[grind =]
theorem reducedLaplacianR_relaxWeight_apply [Finite E(G)] (s : V(G)) (hG : G.Connected)
    (v : NonSink G s) : reducedLaplacianR G s (relaxWeight G s hG) v = -1 :=
  congrFun (reducedLaplacianR_relaxWeight G s hG) v

/-- Every coordinate of `relaxWeight G s hG` is strictly positive. -/
theorem relaxWeight_pos [Finite E(G)] (s : V(G)) (hG : G.Connected) (v : NonSink G s) :
    0 < relaxWeight G s hG v := by
  have hnonneg : ∀ u : NonSink G s, 0 ≤ relaxWeight G s hG u := fun u ↦ by
    have hle : (-relaxWeight G s hG) u ≤ 0 := nonpos_of_reducedLaplacianR_nonneg G s hG
      (fun w ↦ by
        rw [map_neg, Pi.neg_apply, reducedLaplacianR_relaxWeight_apply, neg_neg]; norm_num) u
    rw [Pi.neg_apply] at hle; linarith
  rcases eq_or_lt_of_le (hnonneg v) with hv0 | hvpos
  · exfalso
    have hlap := reducedLaplacianR_relaxWeight_apply G s hG v
    rw [reducedLaplacianR_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), ← hv0, mul_zero,
      zero_add] at hlap
    have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.univ.erase v,
        (reducedLaplacianMatrix G s v u : ℝ) * relaxWeight G s hG u :=
      Finset.sum_nonneg fun u hu ↦ by
        have hvu : v ≠ u := (Finset.mem_erase.mp hu).1.symm
        rw [← natCast_nonSinkLinkCount_eq_reducedLaplacianMatrix G s hvu, Int.cast_natCast]
        exact mul_nonneg (Nat.cast_nonneg _) (hnonneg u)
    linarith
  · exact hvpos

/-- Explicit real upper bound on the length of any legal toppling sequence on connected `G`. -/
theorem length_le_sum_mul_relaxWeight_of_isLegalToppleSeq [Finite E(G)] (s : V(G))
    (hG : G.Connected) {φ : NonSink G s → ℕ} {seq : List (NonSink G s)}
    (hseq : IsLegalToppleSeq G s φ seq) :
    (seq.length : ℝ) ≤ ∑ v : NonSink G s, (φ v : ℝ) * relaxWeight G s hG v := by
  have hbal : ∀ v : NonSink G s, (applyToppleSeq G s φ seq v : ℝ) =
      (φ v : ℝ) + reducedLaplacianR G s (fun z ↦ (seqOdometer seq z : ℝ)) v := fun v ↦ by
    have hZ := congrArg (Int.cast : ℤ → ℝ) (natCast_applyToppleSeq_of_isLegalToppleSeq G s hseq v)
    rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast] at hZ
    have hnat := map_reducedLaplacianHom G s (Int.castAddHom ℝ)
      (fun z ↦ (seqOdometer seq z : ℤ)) v
    change (reducedLaplacianHom G s ℤ (fun z ↦ (seqOdometer seq z : ℤ)) v : ℝ) =
      reducedLaplacianHom G s ℝ (fun z ↦ (seqOdometer seq z : ℝ)) v at hnat
    rw [hZ, hnat, ← reducedLaplacianR_eq_hom]
  have hsymm : ∑ v : NonSink G s,
      reducedLaplacianR G s (fun z ↦ (seqOdometer seq z : ℝ)) v * relaxWeight G s hG v =
      -(seq.length : ℝ) := by
    calc
      ∑ v : NonSink G s,
          reducedLaplacianR G s (fun z ↦ (seqOdometer seq z : ℝ)) v * relaxWeight G s hG v
          = ∑ v : NonSink G s, ∑ z : NonSink G s,
              (reducedLaplacianMatrix G s v z : ℝ) * (seqOdometer seq z : ℝ) *
                relaxWeight G s hG v :=
            Finset.sum_congr rfl fun v _ ↦ by rw [reducedLaplacianR_apply, Finset.sum_mul]
      _ = ∑ z : NonSink G s, (seqOdometer seq z : ℝ) *
            reducedLaplacianR G s (relaxWeight G s hG) z := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [reducedLaplacianR_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hs := congrFun (congrFun (reducedLaplacianMatrix_isSymm G s) v) z
            rw [Matrix.transpose_apply] at hs; rw [← hs]; ring
      _ = ∑ z : NonSink G s, (seqOdometer seq z : ℝ) * (-1) :=
            Finset.sum_congr rfl fun z _ ↦ by rw [reducedLaplacianR_relaxWeight_apply]
      _ = -(seq.length : ℝ) := by
            simp only [mul_neg, mul_one, Finset.sum_neg_distrib, ← Nat.cast_sum, sum_seqOdometer]
  have hnonneg : 0 ≤ ∑ v : NonSink G s,
      (applyToppleSeq G s φ seq v : ℝ) * relaxWeight G s hG v :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) (relaxWeight_pos G s hG v).le
  have hsum_eq : ∑ v : NonSink G s,
      (applyToppleSeq G s φ seq v : ℝ) * relaxWeight G s hG v =
      (∑ v : NonSink G s, (φ v : ℝ) * relaxWeight G s hG v) - (seq.length : ℝ) := by
    simp only [hbal, add_mul, Finset.sum_add_distrib, hsymm, sub_eq_add_neg]
  linarith

/-- **Abelian least-action principle**: if `seq` is legal from `φ` and `φ + Δ w < nonSinkDegree`,
then `seqOdometer seq ≤ w` pointwise. -/
theorem seqOdometer_le_of_isStable (s : V(G)) {φ : NonSink G s → ℕ} {seq : List (NonSink G s)}
    (hseq : IsLegalToppleSeq G s φ seq) {w : NonSink G s → ℕ}
    (hw : ∀ v : NonSink G s,
      (φ v : ℤ) + reducedLaplacianHom G s ℤ (fun z ↦ (w z : ℤ)) v < nonSinkDegree G s v) :
    seqOdometer seq ≤ w := by
  induction seq using List.reverseRecOn with
  | nil => intro v; simp
  | append_singleton init u ih =>
    rw [isLegalToppleSeq_append] at hseq; rcases hseq with ⟨hinit, hu, -⟩
    have hle : seqOdometer init ≤ w := ih hinit
    intro v; rw [seqOdometer_append, seqOdometer_cons, seqOdometer_nil, add_zero, Pi.add_apply]
    by_cases hvu : v = u
    · subst hvu; rw [Pi.single_eq_same]; by_contra hgt; push Not at hgt
      have heq : seqOdometer init v = w v := le_antisymm (hle v) (Nat.le_of_lt_succ hgt)
      have hdiff_nonneg : 0 ≤ reducedLaplacianHom G s ℤ (fun z ↦ (w z : ℤ)) v -
          reducedLaplacianHom G s ℤ (fun z ↦ (seqOdometer init z : ℤ)) v := by
        rw [← Pi.sub_apply, ← map_sub, reducedLaplacianHom_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        simp only [Pi.sub_apply, heq, sub_self, smul_zero, zero_add]
        refine Finset.sum_nonneg fun z hz ↦ ?_
        have hvz : v ≠ z := (Finset.mem_erase.mp hz).1.symm
        rw [← natCast_nonSinkLinkCount_eq_reducedLaplacianMatrix G s hvz, smul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (hle z)))
      have hcan : (nonSinkDegree G s v : ℤ) ≤
          (φ v : ℤ) + reducedLaplacianHom G s ℤ (fun z ↦ (seqOdometer init z : ℤ)) v := by
        rw [← natCast_applyToppleSeq_of_isLegalToppleSeq G s hinit v]; exact Nat.cast_le.mpr hu
      linarith [hw v]
    · rw [Pi.single_eq_of_ne hvu, add_zero]; exact hle v

end MaximumPrinciple

/-! ### 4. Termination, Confluence, and Order-Independent Relaxation -/

section Relaxation

variable {α : Type u} {β : Type v}

/-- Any two stabilizing legal toppling sequences from `φ` have identical odometers and terminal
configurations. -/
theorem applyToppleSeq_eq_of_isLegalToppleSeq_of_isStable [DecidableEq α] (G : Graph α β)
    [Finite V(G)] (s : V(G)) {φ : NonSink G s → ℕ} {seq₁ seq₂ : List (NonSink G s)}
    (hseq₁ : IsLegalToppleSeq G s φ seq₁) (hstab₁ : IsStable G s (applyToppleSeq G s φ seq₁))
    (hseq₂ : IsLegalToppleSeq G s φ seq₂) (hstab₂ : IsStable G s (applyToppleSeq G s φ seq₂)) :
    seqOdometer seq₁ = seqOdometer seq₂ ∧
      applyToppleSeq G s φ seq₁ = applyToppleSeq G s φ seq₂ := by
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hodom : seqOdometer seq₁ = seqOdometer seq₂ := le_antisymm
    (seqOdometer_le_of_isStable G s hseq₁ fun v ↦ by
      rw [← natCast_applyToppleSeq_of_isLegalToppleSeq G s hseq₂ v]
      exact Nat.cast_lt.mpr (hstab₂ v))
    (seqOdometer_le_of_isStable G s hseq₂ fun v ↦ by
      rw [← natCast_applyToppleSeq_of_isLegalToppleSeq G s hseq₁ v]
      exact Nat.cast_lt.mpr (hstab₁ v))
  refine ⟨hodom, funext fun v ↦ Nat.cast_injective (R := ℤ) ?_⟩
  rw [natCast_applyToppleSeq_of_isLegalToppleSeq G s hseq₁ v,
    natCast_applyToppleSeq_of_isLegalToppleSeq G s hseq₂ v, hodom]

variable (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : V(G))

/-- Every sandpile configuration on a finite connected multigraph admits a stabilizing legal
toppling sequence. -/
theorem exists_stabilizing_toppleSeq (hG : G.Connected) (φ : NonSink G s → ℕ) :
    ∃ seq : List (NonSink G s),
      IsLegalToppleSeq G s φ seq ∧ IsStable G s (applyToppleSeq G s φ seq) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  obtain ⟨B, hB⟩ := exists_nat_ge (∑ v : NonSink G s, (φ v : ℝ) * relaxWeight G s hG v)
  exact exists_stabilizing_toppleSeq_aux G s B φ fun seq hseq ↦ Nat.cast_le (α := ℝ).mp
    (le_trans (length_le_sum_mul_relaxWeight_of_isLegalToppleSeq G s hG hseq) hB)

/-- The relaxation `φ°` of `φ`: the unique stable state reached by legal topplings. -/
noncomputable def relax (hG : G.Connected) (φ : NonSink G s → ℕ) : NonSink G s → ℕ :=
  applyToppleSeq G s φ (exists_stabilizing_toppleSeq G s hG φ).choose

theorem relax_def (hG : G.Connected) (φ : NonSink G s → ℕ) :
    relax G s hG φ = applyToppleSeq G s φ (exists_stabilizing_toppleSeq G s hG φ).choose := rfl

/-- The relaxation `relax G s hG φ` is always stable. -/
theorem isStable_relax (hG : G.Connected) (φ : NonSink G s → ℕ) :
    IsStable G s (relax G s hG φ) := (exists_stabilizing_toppleSeq G s hG φ).choose_spec.2

/-- **Confluence and order-independence**: every stabilizing legal toppling sequence from `φ`
terminates at `relax G s hG φ`, independent of the order of topplings. -/
theorem eq_relax_of_isLegalToppleSeq_of_isStable (hG : G.Connected) {φ : NonSink G s → ℕ}
    {seq : List (NonSink G s)} (hseq : IsLegalToppleSeq G s φ seq)
    (hstab : IsStable G s (applyToppleSeq G s φ seq)) : applyToppleSeq G s φ seq = relax G s hG φ :=
  by
  classical
  exact (applyToppleSeq_eq_of_isLegalToppleSeq_of_isStable G s hseq hstab
    (exists_stabilizing_toppleSeq G s hG φ).choose_spec.1
    (exists_stabilizing_toppleSeq G s hG φ).choose_spec.2).2

/-- Relaxing an already-stable configuration leaves it unchanged. -/
theorem relax_of_isStable (hG : G.Connected) {φ : NonSink G s → ℕ} (hφ : IsStable G s φ) :
    relax G s hG φ = φ :=
  (eq_relax_of_isLegalToppleSeq_of_isStable G s hG (seq := []) trivial hφ).symm

@[simp, grind =]
theorem relax_relax (hG : G.Connected) (φ : NonSink G s → ℕ) :
    relax G s hG (relax G s hG φ) = relax G s hG φ :=
  relax_of_isStable G s hG (isStable_relax G s hG φ)

@[simp, grind =]
theorem relax_zero (hG : G.Connected) :
    relax G s hG 0 = 0 := relax_of_isStable G s hG (isStable_zero G s hG)

/-- Relaxation is invariant under any legal toppling sequence. -/
theorem relax_applyToppleSeq_of_isLegalToppleSeq (hG : G.Connected) {φ : NonSink G s → ℕ}
    {seq : List (NonSink G s)} (hseq : IsLegalToppleSeq G s φ seq) :
    relax G s hG (applyToppleSeq G s φ seq) = relax G s hG φ := by
  let rest := (exists_stabilizing_toppleSeq G s hG (applyToppleSeq G s φ seq)).choose
  have hrest := (exists_stabilizing_toppleSeq G s hG (applyToppleSeq G s φ seq)).choose_spec
  have heq := eq_relax_of_isLegalToppleSeq_of_isStable G s hG
    ((isLegalToppleSeq_append G s φ seq rest).mpr ⟨hseq, hrest.1⟩)
    (by rw [applyToppleSeq_append]; exact hrest.2)
  rwa [applyToppleSeq_append] at heq

/-- Relaxation is invariant under a single legal toppling. -/
theorem relax_topple_of_canTopple (hG : G.Connected) {φ : NonSink G s → ℕ} {v : NonSink G s}
    (hv : CanTopple G s φ v) : relax G s hG (topple G s φ v) = relax G s hG φ :=
  relax_applyToppleSeq_of_isLegalToppleSeq G s hG (seq := [v]) ⟨hv, trivial⟩

/-- **Abelian property (left)**: `(φ° + ψ)° = (φ + ψ)°`. -/
theorem relax_add_relax_left (hG : G.Connected) (φ ψ : NonSink G s → ℕ) :
    relax G s hG (relax G s hG φ + ψ) = relax G s hG (φ + ψ) := by
  let seq := (exists_stabilizing_toppleSeq G s hG φ).choose
  obtain ⟨hleg, happ⟩ := (exists_stabilizing_toppleSeq G s hG φ).choose_spec.1.add_right ψ
  change relax G s hG (applyToppleSeq G s φ seq + ψ) = _
  rw [← happ]; exact relax_applyToppleSeq_of_isLegalToppleSeq G s hG hleg

/-- **Abelian property (right)**: `(φ + ψ°)° = (φ + ψ)°`. -/
theorem relax_add_relax_right (hG : G.Connected) (φ ψ : NonSink G s → ℕ) :
    relax G s hG (φ + relax G s hG ψ) = relax G s hG (φ + ψ) := by
  rw [add_comm, relax_add_relax_left, add_comm]

end Relaxation

section RelaxLaplacian

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
  (s : V(G))

/-- Over `ℤ`, `φ - relax G s hG φ` lies in the range of `reducedLaplacianHom G s ℤ`. -/
theorem sub_relax_mem_range_reducedLaplacianHom (hG : G.Connected) (φ : NonSink G s → ℕ) :
    (fun v ↦ (φ v : ℤ) - (relax G s hG φ v : ℤ)) ∈
      LinearMap.range (reducedLaplacianHom G s ℤ) := by
  let seq := (exists_stabilizing_toppleSeq G s hG φ).choose
  refine ⟨fun z ↦ -(seqOdometer seq z : ℤ), funext fun v ↦ ?_⟩
  have hbal := natCast_applyToppleSeq_of_isLegalToppleSeq G s
    (exists_stabilizing_toppleSeq G s hG φ).choose_spec.1 v
  change (reducedLaplacianHom G s ℤ (-(fun z ↦ (seqOdometer seq z : ℤ)))) v =
    (φ v : ℤ) - (applyToppleSeq G s φ seq v : ℤ)
  rw [map_neg, Pi.neg_apply, hbal]; ring

@[simp]
theorem quotientMk_relax_eq (hG : G.Connected) (φ : NonSink G s → ℕ) :
    (Submodule.Quotient.mk (fun v ↦ (relax G s hG φ v : ℤ)) : SandpileGroup G s) =
      Submodule.Quotient.mk (fun v ↦ (φ v : ℤ)) := by
  symm; rw [Submodule.Quotient.eq]; exact sub_relax_mem_range_reducedLaplacianHom G s hG φ

end RelaxLaplacian

/-! ### 5. Recurrent States and Isomorphism with `SandpileGroup` -/

section RecurrentGroup

variable {α : Type u} {β : Type v} (G : Graph α β) [Finite V(G)] [Finite E(G)] (s : V(G))

/-- A sandpile state `φ` is recurrent if it is stable and reachable from every `ψ` via
`(ψ + α)°`. -/
def IsRecurrent (hG : G.Connected) (φ : NonSink G s → ℕ) : Prop :=
  IsStable G s φ ∧ ∀ ψ : NonSink G s → ℕ, ∃ α : NonSink G s → ℕ, relax G s hG (ψ + α) = φ

theorem isRecurrent_def (hG : G.Connected) (φ : NonSink G s → ℕ) :
    IsRecurrent G s hG φ = (IsStable G s φ ∧
      ∀ ψ : NonSink G s → ℕ, ∃ α : NonSink G s → ℕ, relax G s hG (ψ + α) = φ) := rfl

@[simp, grind =]
theorem isRecurrent_iff (hG : G.Connected) (φ : NonSink G s → ℕ) :
    IsRecurrent G s hG φ ↔ IsStable G s φ ∧
      ∀ ψ : NonSink G s → ℕ, ∃ α : NonSink G s → ℕ, relax G s hG (ψ + α) = φ := Iff.rfl

theorem IsRecurrent.isStable {hG : G.Connected} {φ : NonSink G s → ℕ}
    (hφ : IsRecurrent G s hG φ) : IsStable G s φ := hφ.1

/-- Adding any configuration `η` to a recurrent state `φ` and relaxing yields a recurrent state. -/
theorem isRecurrent_relax_add (hG : G.Connected) {φ : NonSink G s → ℕ}
    (hφ : IsRecurrent G s hG φ) (η : NonSink G s → ℕ) :
    IsRecurrent G s hG (relax G s hG (φ + η)) := by
  refine ⟨isStable_relax G s hG (φ + η), fun ψ ↦ ?_⟩; obtain ⟨α, hα⟩ := hφ.2 ψ
  exact ⟨α + η, by rw [← add_assoc, ← relax_add_relax_left G s hG (ψ + α) η, hα]⟩

/-- The subtype of recurrent sandpile configurations on `(G, s)`. -/
abbrev RecurrentState (hG : G.Connected) : Type u :=
  {φ : NonSink G s → ℕ // IsRecurrent G s hG φ}

private abbrev StableState : Type u := {φ : NonSink G s → ℕ // IsStable G s φ}

private noncomputable def stableStateEquivFin :
    StableState G s ≃ ∀ v : NonSink G s, Fin (nonSinkDegree G s v) :=
  ⟨fun φ v ↦ ⟨φ.1 v, φ.2 v⟩, fun f ↦ ⟨fun v ↦ (f v).1, fun v ↦ (f v).2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ funext fun _ ↦ Fin.ext rfl⟩

private instance instFiniteStableState : Finite (StableState G s) :=
  Finite.of_equiv _ (stableStateEquivFin G s).symm

/-- A finite connected multigraph has only finitely many recurrent sandpile states. -/
instance instFiniteRecurrentState (hG : G.Connected) : Finite (RecurrentState G s hG) :=
  Finite.of_injective (fun φ : RecurrentState G s hG ↦ (⟨φ.1, φ.2.1⟩ : StableState G s))
    fun x y (h : (⟨x.1, x.2.1⟩ : StableState G s) = ⟨y.1, y.2.1⟩) ↦
      Subtype.ext (congrArg (Subtype.val : StableState G s → NonSink G s → ℕ) h)

private noncomputable def stableAdd (hG : G.Connected) (x y : StableState G s) : StableState G s :=
  ⟨relax G s hG (x.1 + y.1), isStable_relax G s hG _⟩

private lemma stableAdd_comm (hG : G.Connected) (x y : StableState G s) :
    stableAdd G s hG x y = stableAdd G s hG y x :=
  Subtype.ext (by change relax G s hG (x.1 + y.1) = relax G s hG (y.1 + x.1); rw [add_comm])

private lemma stableAdd_assoc (hG : G.Connected) (x y z : StableState G s) :
    stableAdd G s hG (stableAdd G s hG x y) z = stableAdd G s hG x (stableAdd G s hG y z) :=
  Subtype.ext <| by
    change relax G s hG (relax G s hG (x.1 + y.1) + z.1) =
      relax G s hG (x.1 + relax G s hG (y.1 + z.1))
    rw [relax_add_relax_left, add_assoc, ← relax_add_relax_right]

private noncomputable def stableFold (hG : G.Connected) :
    List (StableState G s) → StableState G s
  | [] => ⟨0, isStable_zero G s hG⟩
  | a :: rest => stableAdd G s hG a (stableFold hG rest)

private lemma exists_stableAdd_eq_stableFold (hG : G.Connected) {x : StableState G s} :
    ∀ {L : List (StableState G s)}, x ∈ L →
      ∃ b : StableState G s, stableAdd G s hG x b = stableFold G s hG L
  | [], hx => nomatch hx
  | a :: rest, hx => (List.mem_cons.mp hx).elim (fun hxa ↦ hxa ▸ ⟨stableFold G s hG rest, rfl⟩)
      fun hmem ↦ let ⟨b, hb⟩ := exists_stableAdd_eq_stableFold hG hmem
        ⟨stableAdd G s hG a b,
          by rw [← stableAdd_assoc, stableAdd_comm G s hG x a, stableAdd_assoc, hb]; rfl⟩

private noncomputable def universalRecurrentState (hG : G.Connected) : RecurrentState G s hG := by
  let _ : Fintype (StableState G s) := Fintype.ofFinite (StableState G s)
  let g : StableState G s := stableFold G s hG (Finset.univ : Finset (StableState G s)).toList
  refine ⟨g.1, g.2, fun ψ ↦ ?_⟩
  obtain ⟨b, hb⟩ := exists_stableAdd_eq_stableFold G s hG
    (Finset.mem_toList.mpr (Finset.mem_univ (⟨relax G s hG ψ, isStable_relax G s hG ψ⟩ :
      StableState G s)))
  exact ⟨b.1, by rw [← relax_add_relax_left G s hG ψ b.1]; exact congrArg Subtype.val hb⟩

/-- Division property: for recurrent `x, y`, there exists recurrent `z` with `(x + z)° = y`. -/
theorem exists_recurrent_relax_add_eq (hG : G.Connected) (x y : RecurrentState G s hG) :
    ∃ z : RecurrentState G s hG, relax G s hG (x.1 + z.1) = y.1 := by
  let g := universalRecurrentState G s hG; obtain ⟨δ, hδ⟩ := y.2.2 (x.1 + g.1)
  exact ⟨⟨relax G s hG (g.1 + δ), isRecurrent_relax_add G s hG g.2 δ⟩,
    by rw [relax_add_relax_right, ← add_assoc, hδ]⟩

/-- Existence of a recurrent identity `e` satisfying `(x + e)° = x` for all recurrent `x`. -/
theorem exists_recurrent_identity (hG : G.Connected) :
    ∃ e : RecurrentState G s hG, ∀ x : RecurrentState G s hG, relax G s hG (x.1 + e.1) = x.1 := by
  let g := universalRecurrentState G s hG
  obtain ⟨e, hg⟩ := exists_recurrent_relax_add_eq G s hG g g
  refine ⟨e, fun x ↦ ?_⟩; obtain ⟨δ, hδ⟩ := x.2.2 g.1
  calc
    relax G s hG (x.1 + e.1) = relax G s hG (relax G s hG (g.1 + δ) + e.1) := by rw [hδ]
    _ = relax G s hG ((g.1 + e.1) + δ) := by
          rw [relax_add_relax_left, add_assoc, add_comm δ _, ← add_assoc]
    _ = relax G s hG (relax G s hG (g.1 + e.1) + δ) := (relax_add_relax_left G s hG _ _).symm
    _ = x.1 := by rw [hg, hδ]

/-- Addition `(φ, ψ) ↦ (φ + ψ)°` on `RecurrentState G s hG`. -/
noncomputable instance instAddRecurrentState (hG : G.Connected) : Add (RecurrentState G s hG) :=
  ⟨fun x y ↦ ⟨relax G s hG (x.1 + y.1), isRecurrent_relax_add G s hG x.2 y.1⟩⟩

/-- Identity element of `RecurrentState G s hG`. -/
noncomputable instance instZeroRecurrentState (hG : G.Connected) : Zero (RecurrentState G s hG) :=
  ⟨(exists_recurrent_identity G s hG).choose⟩

/-- Negation in `RecurrentState G s hG`. -/
noncomputable instance instNegRecurrentState (hG : G.Connected) : Neg (RecurrentState G s hG) :=
  ⟨fun x ↦ (exists_recurrent_relax_add_eq G s hG x 0).choose⟩

/-- Abelian group structure on `RecurrentState G s hG` with group law `(φ, ψ) ↦ (φ + ψ)°`. -/
noncomputable instance instAddCommGroupRecurrentState (hG : G.Connected) :
    AddCommGroup (RecurrentState G s hG) where
  add_assoc x y z := Subtype.ext <| by
    change relax G s hG (relax G s hG (x.1 + y.1) + z.1) =
      relax G s hG (x.1 + relax G s hG (y.1 + z.1))
    rw [relax_add_relax_left, add_assoc, ← relax_add_relax_right]
  zero_add x := Subtype.ext <| by
    change relax G s hG ((exists_recurrent_identity G s hG).choose.1 + x.1) = x.1
    rw [add_comm]; exact (exists_recurrent_identity G s hG).choose_spec x
  add_zero x := Subtype.ext ((exists_recurrent_identity G s hG).choose_spec x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := Subtype.ext <| by
    let e : RecurrentState G s hG := 0
    have hnx : relax G s hG (x.1 + (exists_recurrent_relax_add_eq G s hG x e).choose.1) = e.1 :=
      (exists_recurrent_relax_add_eq G s hG x e).choose_spec
    change relax G s hG ((exists_recurrent_relax_add_eq G s hG x e).choose.1 + x.1) = e.1
    rwa [add_comm]
  add_comm x y := Subtype.ext <| by
    change relax G s hG (x.1 + y.1) = relax G s hG (y.1 + x.1); rw [add_comm]

@[simp, grind =]
theorem coe_add_recurrentState (hG : G.Connected) (φ ψ : RecurrentState G s hG) :
    ((φ + ψ : RecurrentState G s hG) : NonSink G s → ℕ) = relax G s hG (φ.1 + ψ.1) := rfl

/-- Whenever `(G, s)` has an interior vertex `v₀`, the stable state `0` is not recurrent. -/
theorem not_isRecurrent_zero_of_isInterior (hG : G.Connected) {v₀ : NonSink G s}
    (hv₀ : IsInterior G s v₀) : ¬ IsRecurrent G s hG 0 := by
  classical
  obtain ⟨_, hreach⟩ := Graph.connected_iff_forall_reachable.mp hG
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp (hreach v₀.1.2 s.2)
  obtain ⟨e, _, x, hxv₀, hex⟩ := exists_nonloop_of_walk_ne w fun h ↦ v₀.2 (Subtype.ext h)
  let xV : V(G) := ⟨x, hex.right_mem⟩
  have hxs : xV ≠ s := fun h ↦ (isInterior_iff G s v₀).mp hv₀ ⟨e, (congrArg Subtype.val h) ▸ hex⟩
  let u₀ : NonSink G s := ⟨xV, hxs⟩
  have hu₀v₀ : u₀ ≠ v₀ := fun h ↦ hxv₀ (congrArg (fun z : NonSink G s ↦ z.1.1) h)
  have hpos_uv : 0 < nonSinkLinkCount G s u₀ v₀ := pos_nonSinkLinkCount_of_isLink G hex.symm
  have hpos_vu : 0 < nonSinkLinkCount G s v₀ u₀ := pos_nonSinkLinkCount_of_isLink G hex
  have hinv_step : ∀ (θ : NonSink G s → ℕ) (z : NonSink G s),
      (0 < θ v₀ ∨ 0 < θ u₀) → (0 < topple G s θ z v₀ ∨ 0 < topple G s θ z u₀) := fun θ z hθ ↦ by
    by_cases hzv : z = v₀
    · subst hzv; right; rw [topple_apply_of_ne G s θ hu₀v₀]
      exact Nat.lt_of_lt_of_le hpos_uv (Nat.le_add_left _ _)
    · by_cases hzu : z = u₀
      · subst hzu; left; rw [topple_apply_of_ne G s θ (Ne.symm hu₀v₀)]
        exact Nat.lt_of_lt_of_le hpos_vu (Nat.le_add_left _ _)
      · exact hθ.imp (fun hv ↦ lt_of_lt_of_le hv (le_topple_of_ne G s θ (Ne.symm hzv)))
          (fun hu ↦ lt_of_lt_of_le hu (le_topple_of_ne G s θ (Ne.symm hzu)))
  have hinv_seq : ∀ (seq : List (NonSink G s)) (θ : NonSink G s → ℕ), (0 < θ v₀ ∨ 0 < θ u₀) →
      (0 < applyToppleSeq G s θ seq v₀ ∨ 0 < applyToppleSeq G s θ seq u₀) := by
    intro seq; induction seq with
    | nil => exact fun _ h ↦ h
    | cons z _ ih => exact fun θ h ↦ ih (topple G s θ z) (hinv_step θ z h)
  intro hrec; let init : NonSink G s → ℕ := Pi.single v₀ 1; obtain ⟨α, hα⟩ := hrec.2 init
  have hinit : 0 < (init + α) v₀ ∨ 0 < (init + α) u₀ :=
    Or.inl (by simp only [init, Pi.add_apply, Pi.single_eq_same]; omega)
  have hpos := hinv_seq (exists_stabilizing_toppleSeq G s hG (init + α)).choose (init + α) hinit
  change 0 < relax G s hG (init + α) v₀ ∨ 0 < relax G s hG (init + α) u₀ at hpos
  rw [hα] at hpos; simp at hpos

end RecurrentGroup

section RecurrentEquiv

variable {α : Type u} {β : Type v} [DecidableEq α] (G : Graph α β) [Fintype V(G)] [Finite E(G)]
  (s : V(G))

/-- Canonical homomorphism `RecurrentState G s hG →+ SandpileGroup G s` sending `φ` to `[φ]`. -/
noncomputable def recurrentToSandpile (hG : G.Connected) :
    RecurrentState G s hG →+ SandpileGroup G s :=
  AddMonoidHom.mk' (fun φ ↦ Submodule.Quotient.mk (fun v ↦ (φ.1 v : ℤ))) fun φ ψ ↦ by
    change Submodule.Quotient.mk (fun v ↦ (relax G s hG (φ.1 + ψ.1) v : ℤ)) = _
    rw [quotientMk_relax_eq]
    have hadd : (fun v ↦ ((φ.1 + ψ.1) v : ℤ)) =
        (fun v ↦ (φ.1 v : ℤ)) + fun v ↦ (ψ.1 v : ℤ) := funext fun v ↦ Nat.cast_add (φ.1 v) (ψ.1 v)
    rw [hadd, Submodule.Quotient.mk_add]

theorem recurrentToSandpile_def (hG : G.Connected) (φ : RecurrentState G s hG) :
    recurrentToSandpile G s hG φ = Submodule.Quotient.mk (fun v ↦ (φ.1 v : ℤ)) := rfl

@[simp, grind =]
theorem recurrentToSandpile_apply (hG : G.Connected) (φ : RecurrentState G s hG) :
    recurrentToSandpile G s hG φ = Submodule.Quotient.mk (fun v ↦ (φ.1 v : ℤ)) := rfl

/-- `recurrentToSandpile` is injective. -/
theorem recurrentToSandpile_injective (hG : G.Connected) :
    Function.Injective (recurrentToSandpile G s hG) := by
  rw [injective_iff_map_eq_zero]; intro φ hφ
  rw [recurrentToSandpile_apply, Submodule.Quotient.mk_eq_zero] at hφ; rcases hφ with ⟨H, hH⟩
  have hH_le : ∀ v : NonSink G s, H v ≤ 0 := nonpos_of_reducedLaplacianHom_int_nonneg G s hG
    fun v ↦ by rw [congrFun hH v]; exact Nat.cast_nonneg _
  let w : NonSink G s → ℕ := fun v ↦ (-H v).toNat
  have hw_cast : (fun v ↦ (w v : ℤ)) = -H :=
    funext fun v ↦ Int.toNat_of_nonneg (neg_nonneg.mpr (hH_le v))
  have hw_lap : ∀ v : NonSink G s,
      (φ.1 v : ℤ) + reducedLaplacianHom G s ℤ (fun z ↦ (w z : ℤ)) v = 0 := fun v ↦ by
    rw [hw_cast, map_neg, Pi.neg_apply, congrFun hH v, add_neg_cancel]
  obtain ⟨seq, hseq_odom⟩ := exists_list_seqOdometer_eq_aux Finset.univ w
    fun _ h ↦ (h (Finset.mem_univ _)).elim
  let B : NonSink G s → ℕ := fun v ↦ w v * nonSinkDegree G s v
  have hleg : IsLegalToppleSeq G s (B + φ.1) seq :=
    isLegalToppleSeq_of_mul_nonSinkDegree_le G s fun v ↦ by
      rw [hseq_odom, Pi.add_apply]; exact Nat.le_add_right (B v) (φ.1 v)
  have happ : applyToppleSeq G s (B + φ.1) seq = B :=
    funext fun v ↦ Nat.cast_injective (R := ℤ) <| by
      rw [natCast_applyToppleSeq_of_isLegalToppleSeq G s hleg v, hseq_odom, Pi.add_apply,
        Nat.cast_add, add_assoc, hw_lap v, add_zero]
  have hrelaxB : relax G s hG (B + φ.1) = relax G s hG B := by
    have hinv := relax_applyToppleSeq_of_isLegalToppleSeq G s hG hleg
    rw [happ] at hinv; exact hinv.symm
  let e : RecurrentState G s hG := 0; obtain ⟨α, hα⟩ := e.2.2 B
  rw [(add_zero φ).symm]; apply Subtype.ext
  calc
    relax G s hG (φ.1 + e.1) = relax G s hG (φ.1 + relax G s hG (B + α)) := by rw [hα]
    _ = relax G s hG ((B + φ.1) + α) := by
          rw [relax_add_relax_right, add_comm φ.1 _, add_assoc, add_comm α φ.1, ← add_assoc]
    _ = relax G s hG (relax G s hG (B + φ.1) + α) := (relax_add_relax_left G s hG _ _).symm
    _ = e.1 := by rw [hrelaxB, relax_add_relax_left, hα]

/-- `recurrentToSandpile` is surjective. -/
theorem recurrentToSandpile_surjective (hG : G.Connected) :
    Function.Surjective (recurrentToSandpile G s hG) := by
  have : Finite (SandpileGroup G s) := finite_sandpileGroup G s hG
  intro x; induction x using Submodule.Quotient.induction_on with
  | H f =>
    let y : SandpileGroup G s := Submodule.Quotient.mk fun _ ↦ (1 : ℤ)
    obtain ⟨k, hkpos, hky⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite y)
    let M : ℕ := ∑ v : NonSink G s, (f v).natAbs
    have hf_ge : ∀ v : NonSink G s, 0 ≤ f v + ((M * k : ℕ) : ℤ) := fun v ↦ by
      have hv_abs : (f v).natAbs ≤ M := Finset.single_le_sum
        (f := fun u : NonSink G s ↦ (f u).natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
      have hcast : ((f v).natAbs : ℤ) ≤ ((M * k : ℕ) : ℤ) :=
        Nat.cast_le.mpr (le_trans hv_abs (Nat.le_mul_of_pos_right M hkpos))
      omega
    let g : NonSink G s → ℕ := fun v ↦ (f v + ((M * k : ℕ) : ℤ)).toNat
    have hg_cast : (fun v ↦ (g v : ℤ)) = f + (M * k) • fun _ ↦ (1 : ℤ) := funext fun v ↦ by
      rw [Int.toNat_of_nonneg (hf_ge v), Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
    let e : RecurrentState G s hG := 0
    refine ⟨⟨relax G s hG (e.1 + g), isRecurrent_relax_add G s hG e.2 g⟩, ?_⟩
    have he0 : recurrentToSandpile G s hG e = 0 := map_zero (recurrentToSandpile G s hG)
    rw [recurrentToSandpile_apply] at he0 ⊢
    change Submodule.Quotient.mk (fun v ↦ (relax G s hG (e.1 + g) v : ℤ)) = _
    rw [quotientMk_relax_eq]
    have hadd : (fun v ↦ ((e.1 + g) v : ℤ)) =
        (fun v ↦ (e.1 v : ℤ)) + fun v ↦ (g v : ℤ) := funext fun v ↦ Nat.cast_add (e.1 v) (g v)
    rw [hadd, Submodule.Quotient.mk_add, he0, zero_add, hg_cast, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, mul_nsmul', hky, nsmul_zero, add_zero]

/-- Canonical group isomorphism `RecurrentState G s hG ≃+ SandpileGroup G s`. -/
noncomputable def recurrentEquivSandpileGroup (hG : G.Connected) :
    RecurrentState G s hG ≃+ SandpileGroup G s :=
  AddEquiv.ofBijective (recurrentToSandpile G s hG)
    ⟨recurrentToSandpile_injective G s hG, recurrentToSandpile_surjective G s hG⟩

theorem recurrentEquivSandpileGroup_def (hG : G.Connected) :
    recurrentEquivSandpileGroup G s hG = AddEquiv.ofBijective (recurrentToSandpile G s hG)
      ⟨recurrentToSandpile_injective G s hG, recurrentToSandpile_surjective G s hG⟩ := rfl

@[simp, grind =]
theorem recurrentEquivSandpileGroup_apply (hG : G.Connected) (φ : RecurrentState G s hG) :
    recurrentEquivSandpileGroup G s hG φ = Submodule.Quotient.mk (fun v ↦ (φ.1 v : ℤ)) := rfl

/-- Every `f : NonSink G s → ℤ` decomposes as `f = φ + Δ H` for a unique recurrent state `φ`. -/
theorem existsUnique_recurrent_decomposition (hG : G.Connected) (f : NonSink G s → ℤ) :
    ∃! φ : NonSink G s → ℕ, IsRecurrent G s hG φ ∧
      ∃ H : NonSink G s → ℤ, f = (fun v ↦ (φ v : ℤ)) + reducedLaplacianHom G s ℤ H := by
  let φ₀ : RecurrentState G s hG :=
    (recurrentEquivSandpileGroup G s hG).symm (Submodule.Quotient.mk f)
  have hmk : (Submodule.Quotient.mk (fun v ↦ (φ₀.1 v : ℤ)) : SandpileGroup G s) =
      Submodule.Quotient.mk f :=
    (recurrentEquivSandpileGroup G s hG).apply_symm_apply (Submodule.Quotient.mk f)
  obtain ⟨H₀, hH₀⟩ := (Submodule.Quotient.eq _).mp hmk.symm
  refine ⟨φ₀.1, ⟨φ₀.2, H₀, ?_⟩, fun φ' ⟨hφ', H', hH'⟩ ↦ ?_⟩
  · ext v; have hv := congrFun hH₀ v; rw [Pi.add_apply]; rw [Pi.sub_apply] at hv; linarith
  · have hmk' : recurrentEquivSandpileGroup G s hG ⟨φ', hφ'⟩ = Submodule.Quotient.mk f := by
      rw [recurrentEquivSandpileGroup_apply]; symm; rw [Submodule.Quotient.eq]
      refine ⟨H', funext fun v ↦ ?_⟩
      have hv := congrFun hH' v; rw [Pi.add_apply] at hv
      change reducedLaplacianHom G s ℤ H' v = f v - (φ' v : ℤ); linarith
    exact congrArg Subtype.val
      ((recurrentEquivSandpileGroup G s hG).injective (hmk'.trans hmk.symm))

/-- Joint unique decomposition `f = φ + Δ H` into a unique recurrent `φ` and potential `H`. -/
theorem existsUnique_recurrent_decomposition_pair (hG : G.Connected) (f : NonSink G s → ℤ) :
    ∃! p : (NonSink G s → ℕ) × (NonSink G s → ℤ),
      IsRecurrent G s hG p.1 ∧ f = (fun v ↦ (p.1 v : ℤ)) + reducedLaplacianHom G s ℤ p.2 := by
  obtain ⟨φ, ⟨hφ, H, hH⟩, huniq⟩ := existsUnique_recurrent_decomposition G s hG f
  refine ⟨(φ, H), ⟨hφ, hH⟩, fun ⟨φ', H'⟩ ⟨hφ', hH'⟩ ↦ ?_⟩
  have hφeq : φ' = φ := huniq φ' ⟨hφ', H', hH'⟩; subst hφeq
  refine Prod.ext rfl (reducedLaplacianHom_int_injective G s hG ?_)
  ext v; have h1 := congrFun hH v; have h2 := congrFun hH' v
  simp only [Pi.add_apply] at h1 h2; linarith

end RecurrentEquiv

/-- The number of recurrent states on connected `G` equals `G.spanningTreeCount`. -/
theorem natCard_recurrentState_eq_spanningTreeCount {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (s : V(G)) (hG : G.Connected) :
    Nat.card (RecurrentState G s hG) = G.spanningTreeCount := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [Nat.card_congr (recurrentEquivSandpileGroup G s hG).toEquiv,
    natCard_sandpileGroup_eq_spanningTreeCount G s hG]

/-! ### 6. Concrete Nontrivial Witnesses on `cycleFourGraph` -/

section Witnesses

/-- On `cycleFourGraph` with sink `0`, `RecurrentState` is nontrivial (of cardinality `4`). -/
theorem cycleFour_nontrivial_recurrentState :
    Nontrivial (RecurrentState cycleFourGraph cycleFourSink cycleFourGraph_connected) := by
  have : Nontrivial (SandpileGroup cycleFourGraph cycleFourSink) :=
    cycleFour_card_and_nontrivial.2.2.2.1
  exact (recurrentEquivSandpileGroup cycleFourGraph cycleFourSink
    cycleFourGraph_connected).symm.injective.nontrivial

/-- Nontriviality instance for `RecurrentState` on `cycleFourGraph`. -/
instance instNontrivialRecurrentStateCycleFour :
    Nontrivial (RecurrentState cycleFourGraph cycleFourSink cycleFourGraph_connected) :=
  cycleFour_nontrivial_recurrentState

/-- Concrete positive and negative witnesses on `cycleFourGraph` for `RecurrentState`, `IsStable`,
`CanTopple`, and `IsRecurrent`. -/
theorem cycleFour_dynamics_witnesses :
    Nat.card (RecurrentState cycleFourGraph cycleFourSink cycleFourGraph_connected) = 4 ∧
      (∃ φ : NonSink cycleFourGraph cycleFourSink → ℕ,
        IsStable cycleFourGraph cycleFourSink φ ∧
          ¬ IsRecurrent cycleFourGraph cycleFourSink cycleFourGraph_connected φ) ∧
      (∃ φ : NonSink cycleFourGraph cycleFourSink → ℕ,
        ¬ IsStable cycleFourGraph cycleFourSink φ) ∧
      (∃ φ : NonSink cycleFourGraph cycleFourSink → ℕ,
        CanTopple cycleFourGraph cycleFourSink φ cycleFourV1) ∧
      (∃ φ : NonSink cycleFourGraph cycleFourSink → ℕ,
        ¬ CanTopple cycleFourGraph cycleFourSink φ cycleFourV1) :=
  ⟨by rw [natCard_recurrentState_eq_spanningTreeCount, cycleFour_card_and_nontrivial.1],
    ⟨0, isStable_zero cycleFourGraph cycleFourSink cycleFourGraph_connected,
      not_isRecurrent_zero_of_isInterior cycleFourGraph cycleFourSink cycleFourGraph_connected
        cycleFour_isInterior_v2⟩,
    ⟨nonSinkDegree cycleFourGraph cycleFourSink, fun hstab ↦ lt_irrefl _ (hstab cycleFourV1)⟩,
    ⟨nonSinkDegree cycleFourGraph cycleFourSink, le_rfl⟩,
    ⟨0, by
      rw [canTopple_iff, not_le]
      exact nonSinkDegree_pos cycleFourGraph cycleFourSink cycleFourGraph_connected cycleFourV1⟩⟩

end Witnesses

end Sandpile
