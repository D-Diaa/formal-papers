module

public import PaperLib.RingTheory.PowerSeries.SemiringRational
public import Mathlib.Data.Matrix.Basic

/-!
# Weighted `R[X]`-Automata and the Kleene–Schützenberger Theorem over Arbitrary Semirings

This file develops finite weighted `R[X]`-automata, cycle-properness, pigeonhole prefix and suffix
cycle decompositions, the Kleene–Schützenberger theorem over arbitrary (possibly non-commutative)
semirings `R`, and monomial edge-splitting over monoid semirings `MonoidAlgebra ℕ G`.

## Main declarations

* `PowerSeries.WeightedAutomaton`, `PowerSeries.WeightedAutomaton.AutomatonPath`,
  `PowerSeries.WeightedAutomaton.AutomatonPath.exists_prefix_cycle_decomp`,
  `PowerSeries.WeightedAutomaton.AutomatonPath.exists_suffix_cycle_decomp`.
* `PowerSeries.WeightedAutomaton.IsCycleProper`, `PowerSeries.WeightedAutomaton.IsEdgeProper`,
  `PowerSeries.WeightedAutomaton.PathOfLength`, `PowerSeries.WeightedAutomaton.stepMatrix`,
  `PowerSeries.WeightedAutomaton.stepMatrix_pow_eq_sum_pathOfLength`,
  `PowerSeries.WeightedAutomaton.recognizedSeries`,
  `PowerSeries.WeightedAutomaton.IsCycleProper.coeff_recognizedSeries_eq_sum_paths`,
  `PowerSeries.WeightedAutomaton.IsCycleProper.recognizedSeries_eq_delta_add_sum`.
* `PowerSeries.WeightedAutomaton.IsCycleProper.isSemiringRational`,
  `PowerSeries.IsSemiringRational.exists_weightedAutomaton`,
  `PowerSeries.isSemiringRational_iff_exists_weightedAutomaton`.
* `PowerSeries.WeightedAutomaton.splitMonomialEdges`,
  `PowerSeries.WeightedAutomaton.splitMonomialEdges_stepMatrix`,
  `PowerSeries.WeightedAutomaton.IsCycleProper.splitMonomialEdges`,
  `PowerSeries.IsSemiringRational.exists_monomial_weightedAutomaton`.
-/

@[expose] public section

universe u v

namespace PowerSeries

/-- A finite weighted `R[X]`-automaton on vertex set `V` with edge set `Edge` and polynomial edge
labels `weight : Edge → R[X]`. -/
structure WeightedAutomaton (R : Type u) (V : Type v) [Semiring R] [Fintype V] where
  /-- Carrier type of directed edges. -/
  Edge : Type (max u v)
  /-- Finiteness of the edge set. -/
  [fintypeEdge : Fintype Edge]
  /-- Source vertex of an edge. -/
  src : Edge → V
  /-- Target vertex of an edge. -/
  dst : Edge → V
  /-- Polynomial weight in `R[X]` attached to an edge. -/
  weight : Edge → Polynomial R

attribute [instance] WeightedAutomaton.fintypeEdge

namespace WeightedAutomaton

/-- Directed path between vertices in a weighted `R[X]`-automaton. -/
inductive AutomatonPath {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) : V → V → Type (max u v)
  | nil (v : V) : AutomatonPath A v v
  | cons {u v w : V} (e : A.Edge) (hsrc : A.src e = u) (hdst : A.dst e = v)
      (p : AutomatonPath A v w) : AutomatonPath A u w

namespace AutomatonPath

/-- Number of edges in an automaton path. -/
def length {R : Type u} {V : Type v} [Semiring R] [Fintype V] {A : WeightedAutomaton R V}
    {u v : V} : AutomatonPath A u v → ℕ
  | nil _ => 0
  | cons _ _ _ p => p.length + 1

@[simp, grind =] theorem length_nil {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} (v : V) : (AutomatonPath.nil (A := A) v).length = 0 := rfl

@[simp, grind =] theorem length_cons {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u v w : V} (e : A.Edge) (hs : A.src e = u) (hd : A.dst e = v)
    (p : AutomatonPath A v w) : (AutomatonPath.cons e hs hd p).length = p.length + 1 := rfl

/-- Concatenation of compatible automaton paths. -/
def append {R : Type u} {V : Type v} [Semiring R] [Fintype V] {A : WeightedAutomaton R V}
    {u v w : V} : AutomatonPath A u v → AutomatonPath A v w → AutomatonPath A u w
  | nil _, q => q
  | cons e hs hd p, q => cons e hs hd (p.append q)

@[simp] theorem length_append {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u v w : V} (p : AutomatonPath A u v) (q : AutomatonPath A v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | cons _ _ _ _ ih => simp [append, length, ih, Nat.add_assoc, Nat.add_comm]

/-- Path concatenation is associative. -/
theorem append_assoc {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {a b c d : V} (p : AutomatonPath A a b)
    (q : AutomatonPath A b c) (r : AutomatonPath A c d) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with | nil => rfl | cons _ _ _ _ ih => simp [append, ih]

/-- Ordered product in `R[X]` of edge weights along a path. -/
noncomputable def pathWeight {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u v : V} : AutomatonPath A u v → Polynomial R
  | nil _ => 1
  | cons e _ _ p => A.weight e * p.pathWeight

@[simp] theorem pathWeight_append {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u v w : V} (p : AutomatonPath A u v) (q : AutomatonPath A v w) :
    (p.append q).pathWeight = p.pathWeight * q.pathWeight := by
  induction p with
  | nil => simp [append, pathWeight]
  | cons _ _ _ _ ih => simp [append, pathWeight, ih, mul_assoc]

/-- Iterate a closed path `n` times at vertex `v`. -/
def iterate {R : Type u} {V : Type v} [Semiring R] [Fintype V] {A : WeightedAutomaton R V}
    {v : V} (β : AutomatonPath A v v) : ℕ → AutomatonPath A v v
  | 0 => nil v
  | n + 1 => β.append (β.iterate n)

@[simp] theorem length_iterate {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {v : V} (β : AutomatonPath A v v) (n : ℕ) :
    (β.iterate n).length = n * β.length := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => rw [iterate, length_append, ih, Nat.succ_mul, Nat.add_comm]

@[simp] theorem pathWeight_iterate {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {v : V} (β : AutomatonPath A v v) (n : ℕ) :
    (β.iterate n).pathWeight = β.pathWeight ^ n := by
  induction n with
  | zero => simp [iterate, pathWeight]
  | succ n ih => rw [iterate, pathWeight_append, ih, pow_succ']

private def vertexList {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u w : V} : AutomatonPath A u w → List V
  | nil v => [v]
  | cons (u := u) _ _ _ p => u :: p.vertexList

private theorem length_vertexList {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u w : V} (p : AutomatonPath A u w) :
    p.vertexList.length = p.length + 1 := by
  induction p with
  | nil => simp [vertexList, length]
  | cons _ _ _ _ ih => simp [vertexList, length, ih]

private theorem splitAt_vertexList {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u w : V} (p : AutomatonPath A u w) (m : ℕ)
    (hm : m < p.vertexList.length) :
    ∃ (q : AutomatonPath A u p.vertexList[m]) (r : AutomatonPath A p.vertexList[m] w),
      q.length = m ∧ p = q.append r := by
  induction p generalizing m with
  | nil v =>
    have hm0 : m = 0 := by simp [vertexList] at hm; omega
    subst hm0; exact ⟨nil v, nil v, rfl, rfl⟩
  | cons e hs hd p ih =>
    cases m with
    | zero => exact ⟨nil _, cons e hs hd p, rfl, rfl⟩
    | succ m =>
      obtain ⟨q, r, hql, hp⟩ := ih m (by simp only [vertexList, List.length_cons] at hm; omega)
      exact ⟨cons e hs hd q, r, congrArg Nat.succ hql, congrArg (cons e hs hd) hp⟩

private theorem getElem_append_vertexList {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {a b c : V} (x : AutomatonPath A a b) (y : AutomatonPath A b c)
    (k : ℕ) (hkx : k < x.vertexList.length) (hkxy : k < (x.append y).vertexList.length) :
    (x.append y).vertexList[k]'hkxy = x.vertexList[k]'hkx := by
  induction x generalizing k with
  | nil _ =>
    have hk0 : k = 0 := by simp [vertexList] at hkx; omega
    subst hk0; cases y <;> rfl
  | cons _ _ _ _ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      exact ih y k (by simp only [vertexList, List.length_cons] at hkx; omega)
        (by simp only [append, vertexList, List.length_cons] at hkxy; omega)

/-- **Prefix cycle decomposition**: every path `γ` of length `≥ |V|` splits as
`α.append (β.append δ)` around a non-empty cycle `β` with `α.length + β.length ≤ |V|`. -/
theorem exists_prefix_cycle_decomp {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u w : V} (γ : AutomatonPath A u w)
    (hγ : Fintype.card V ≤ γ.length) :
    ∃ (v : V) (α : AutomatonPath A u v) (β : AutomatonPath A v v) (δ : AutomatonPath A v w),
      0 < β.length ∧ α.length + β.length ≤ Fintype.card V ∧ γ = α.append (β.append δ) := by
  have hvlen := γ.length_vertexList
  let vAt : Fin (Fintype.card V + 1) → V := fun i ↦ γ.vertexList[i.1]'(by omega)
  obtain ⟨i₀, j₀, hij₀, hveq₀⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt vAt (by simp : Fintype.card V < Fintype.card _)
  obtain ⟨i, j, hij, hveq⟩ :
      ∃ i j : Fin (Fintype.card V + 1), i.1 < j.1 ∧ vAt i = vAt j := by
    rcases Nat.lt_trichotomy i₀.1 j₀.1 with h | h | h
    · exact ⟨i₀, j₀, h, hveq₀⟩
    · exact (hij₀ (Fin.ext h)).elim
    · exact ⟨j₀, i₀, h, hveq₀.symm⟩
  obtain ⟨qj, rj, hqj_len, hγj⟩ := γ.splitAt_vertexList j.1 (by omega)
  have hiv : i.1 < qj.vertexList.length := by rw [qj.length_vertexList, hqj_len]; omega
  obtain ⟨α, β', hα_len, hqj_eq⟩ := qj.splitAt_vertexList i.1 hiv
  have hvtx : qj.vertexList[i.1]'hiv = γ.vertexList[j.1]'(by omega) := by
    have h1 := getElem_append_vertexList qj rj i.1 hiv (by rw [← hγj]; omega)
    have h2 : γ.vertexList[i.1]'(by omega) =
        (qj.append rj).vertexList[i.1]'(by rw [← hγj]; omega) :=
      List.getElem_of_eq (congrArg vertexList hγj) _
    exact h1.symm.trans (h2.symm.trans hveq)
  have hβ_len : β'.length = j.1 - i.1 := by
    have := congrArg length hqj_eq; rw [length_append, hqj_len, hα_len] at this; omega
  have hcast : ∀ (v₁ v₂ : V) (h : v₁ = v₂) (p₁ : AutomatonPath A u v₁)
      (p₂ : AutomatonPath A v₁ v₂) (p₃ : AutomatonPath A v₂ w),
      0 < p₂.length → p₁.length + p₂.length ≤ Fintype.card V → γ = (p₁.append p₂).append p₃ →
      ∃ (v : V) (α₀ : AutomatonPath A u v) (β₀ : AutomatonPath A v v) (δ₀ : AutomatonPath A v w),
        0 < β₀.length ∧ α₀.length + β₀.length ≤ Fintype.card V ∧ γ = α₀.append (β₀.append δ₀) := by
    rintro v₁ _ rfl p₁ p₂ p₃ hp₂ hle hγ_eq
    exact ⟨v₁, p₁, p₂, p₃, hp₂, hle, by rwa [append_assoc] at hγ_eq⟩
  exact hcast _ _ hvtx α β' rj (by omega) (by omega)
    (hγj.trans (congrArg (fun x ↦ x.append rj) hqj_eq))

/-- **Suffix cycle-pumping decomposition**: every path `γ` of length `≥ |V|` splits as
`α.append (β.append δ)` around a non-empty cycle `β` with `β.length + δ.length ≤ |V|`. -/
theorem exists_suffix_cycle_decomp {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} {u w : V} (γ : AutomatonPath A u w)
    (hγ : Fintype.card V ≤ γ.length) :
    ∃ (v : V) (α : AutomatonPath A u v) (β : AutomatonPath A v v) (δ : AutomatonPath A v w),
      0 < β.length ∧ β.length + δ.length ≤ Fintype.card V ∧ γ = α.append (β.append δ) := by
  induction γ with
  | nil v₀ =>
    exact (Nat.not_lt_zero _ (lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨v₀⟩) hγ)).elim
  | @cons u' _ w' e hs hd tail ih =>
    by_cases htail : Fintype.card V ≤ tail.length
    · obtain ⟨v, α, β, δ, hβ, hle, hdecomp⟩ := ih htail
      exact ⟨v, cons e hs hd α, β, δ, hβ, hle, by rw [hdecomp, append]⟩
    · let γ₀ : AutomatonPath A u' w' := cons e hs hd tail
      have hγ₀ : γ₀.length = Fintype.card V := by simp only [length] at hγ; simp [γ₀, length]; omega
      obtain ⟨v, α, β, δ, hβ, _, hdecomp⟩ := exists_prefix_cycle_decomp γ₀ (by omega)
      have hlen : α.length + (β.length + δ.length) = Fintype.card V := by
        have := congrArg length hdecomp; simpa [hγ₀, length_append] using this.symm
      exact ⟨v, α, β, δ, hβ, by omega, hdecomp⟩

end AutomatonPath

/-- A weighted automaton is *cycle-proper* if every non-empty closed path has zero constant
coefficient, ensuring local finiteness of path sums. -/
def IsCycleProper {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) : Prop :=
  ∀ v : V, ∀ p : A.AutomatonPath v v, 0 < p.length → p.pathWeight.coeff 0 = 0

theorem isCycleProper_def {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) : A.IsCycleProper ↔
      ∀ v : V, ∀ p : A.AutomatonPath v v, 0 < p.length → p.pathWeight.coeff 0 = 0 := Iff.rfl

@[simp, grind =]
theorem isCycleProper_iff {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) : A.IsCycleProper ↔
      ∀ v : V, ∀ p : A.AutomatonPath v v, 0 < p.length → p.pathWeight.coeff 0 = 0 := Iff.rfl

/-- A weighted automaton is *edge-proper* if every edge weight has zero constant coefficient. -/
def IsEdgeProper {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) : Prop := ∀ e : A.Edge, (A.weight e).coeff 0 = 0

theorem isEdgeProper_def {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) :
    A.IsEdgeProper ↔ ∀ e : A.Edge, (A.weight e).coeff 0 = 0 := Iff.rfl

@[simp, grind =]
theorem isEdgeProper_iff {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) :
    A.IsEdgeProper ↔ ∀ e : A.Edge, (A.weight e).coeff 0 = 0 := Iff.rfl

/-- Every edge-proper weighted automaton is cycle-proper. -/
theorem IsEdgeProper.isCycleProper {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} (hA : A.IsEdgeProper) : A.IsCycleProper := fun _ p hp ↦ by
  cases p with
  | nil => simp [AutomatonPath.length] at hp
  | cons e _ _ _ => simp [AutomatonPath.pathWeight, Polynomial.mul_coeff_zero, hA e]

/-- In a cycle-proper automaton, any path of length `≥ (n + 1) * |V|` has zero degree-`n`
coefficient. -/
theorem IsCycleProper.coeff_pathWeight_eq_zero {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    {A : WeightedAutomaton R V} (hA : A.IsCycleProper) (n : ℕ) {u w : V}
    (γ : A.AutomatonPath u w) (hk : (n + 1) * Fintype.card V ≤ γ.length) :
    γ.pathWeight.coeff n = 0 := by
  induction n using Nat.strongRecOn generalizing u w with
  | ind n ih =>
    obtain ⟨v, α, β, δ, hβ, hαβ, rfl⟩ :=
      γ.exists_prefix_cycle_decomp (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)) hk)
    have hlen : α.length + (β.length + δ.length) = (α.append (β.append δ)).length := by
      simp [AutomatonPath.length_append]
    rw [← AutomatonPath.append_assoc, AutomatonPath.pathWeight_append,
      AutomatonPath.pathWeight_append, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos i with rfl | _
    · rw [Polynomial.mul_coeff_zero, hA v β hβ, mul_zero, zero_mul]
    · rw [ih j (by omega) δ (by nlinarith), mul_zero]

/-- The finite type of oriented paths of length `k` from `u` to `v` in `A`. -/
def PathOfLength {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    (A : WeightedAutomaton R V) (k : ℕ) (u v : V) : Type (max u v) :=
  { p : A.AutomatonPath u v // p.length = k }

/-- Paths of fixed length `k` between two vertices form a `Fintype`. -/
noncomputable instance instFintypePathOfLength {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    [DecidableEq V] (A : WeightedAutomaton R V) :
    (k : ℕ) → (u v : V) → Fintype (A.PathOfLength k u v)
  | 0, u, v =>
    if huv : u = v then
      huv ▸ @Fintype.ofSubsingleton (A.PathOfLength 0 u u) ⟨.nil u, rfl⟩
        ⟨fun ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ ↦ Subtype.ext (by
          cases p₁ with
          | nil => cases p₂ with
            | nil => rfl
            | cons _ _ _ _ => simp [AutomatonPath.length] at h₂
          | cons _ _ _ _ => simp [AutomatonPath.length] at h₁)⟩
    else
      have : IsEmpty (A.PathOfLength 0 u v) := ⟨fun ⟨p, hp⟩ ↦ by
        cases p with | nil => exact huv rfl | cons _ _ _ _ => simp [AutomatonPath.length] at hp⟩
      Fintype.ofIsEmpty
  | k + 1, u, v =>
    let _ := fun w ↦ instFintypePathOfLength A k w v
    Fintype.ofEquiv
      (Σ e : { e : A.Edge // A.src e = u }, A.PathOfLength k (A.dst e.1) v)
      { toFun := fun ⟨⟨e, hs⟩, ⟨p, hp⟩⟩ ↦ ⟨.cons e hs rfl p, by simp [AutomatonPath.length, hp]⟩
        invFun := fun ⟨q, hq⟩ ↦ match q, hq with
          | .cons e hs hd p, hq => ⟨⟨e, hs⟩, hd.symm ▸ ⟨p, Nat.succ.inj hq⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨q, hq⟩ ↦ by
          cases q with
          | nil => simp [AutomatonPath.length] at hq
          | cons _ _ hd _ => subst hd; rfl }

/-- Transition matrix of `A` with entries in `R⟦X⟧`. -/
noncomputable def stepMatrix {R : Type u} {V : Type v} [Semiring R] [Fintype V] [DecidableEq V]
    (A : WeightedAutomaton R V) : Matrix V V (PowerSeries R) :=
  Matrix.of fun u v ↦
    ∑ e ∈ Finset.univ.filter (fun e ↦ A.src e = u ∧ A.dst e = v), (A.weight e : PowerSeries R)

theorem stepMatrix_apply {R : Type u} {V : Type v} [Semiring R] [Fintype V] [DecidableEq V]
    (A : WeightedAutomaton R V) (u v : V) :
    A.stepMatrix u v =
      ∑ e ∈ Finset.univ.filter (fun e ↦ A.src e = u ∧ A.dst e = v), (A.weight e : PowerSeries R) :=
  rfl

/-- The `(u, v)`-entry of `A.stepMatrix ^ k` equals the sum of path weights over all length-`k`
paths from `u` to `v`. -/
theorem stepMatrix_pow_eq_sum_pathOfLength {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    [DecidableEq V] (A : WeightedAutomaton R V) (k : ℕ) (u v : V) :
    (A.stepMatrix ^ k) u v = ∑ p : A.PathOfLength k u v, (p.1.pathWeight : PowerSeries R) := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv; rw [Matrix.one_apply_eq]
      let p₀ : A.PathOfLength 0 u u := ⟨.nil u, rfl⟩
      rw [Finset.sum_eq_single p₀]; · simp [p₀, AutomatonPath.pathWeight]
      · intro ⟨p, hp⟩ _ hne; refine (hne (Subtype.ext ?_)).elim
        cases p with | nil => rfl | cons _ _ _ _ => simp [AutomatonPath.length] at hp
      · exact fun h ↦ (h (Finset.mem_univ p₀)).elim
    · rw [Matrix.one_apply_ne huv]; symm; refine Finset.sum_eq_zero fun ⟨p, hp⟩ _ ↦ ?_
      cases p with | nil => exact (huv rfl).elim | cons _ _ _ _ => simp [AutomatonPath.length] at hp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]; simp_rw [stepMatrix_apply, ih, Finset.sum_mul, Finset.mul_sum]
    let eqv : (Σ e : { e : A.Edge // A.src e = u }, A.PathOfLength k (A.dst e.1) v) ≃
        A.PathOfLength (k + 1) u v :=
      { toFun := fun ⟨⟨e, hs⟩, ⟨p, hp⟩⟩ ↦ ⟨.cons e hs rfl p, by simp [AutomatonPath.length, hp]⟩
        invFun := fun ⟨q, hq⟩ ↦ match q, hq with
          | .cons e hs hd p, hq => ⟨⟨e, hs⟩, hd.symm ▸ ⟨p, Nat.succ.inj hq⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨q, hq⟩ ↦ by
          cases q with
          | nil => simp [AutomatonPath.length] at hq
          | cons _ _ hd _ => subst hd; rfl }
    rw [← eqv.sum_comp, Fintype.sum_sigma]
    let f : A.Edge → PowerSeries R := fun e ↦ if A.src e = u then
      ∑ p : A.PathOfLength k (A.dst e) v,
        (A.weight e : PowerSeries R) * (p.1.pathWeight : PowerSeries R) else 0
    have hL : (∑ w : V, ∑ e ∈ Finset.univ.filter (fun e ↦ A.src e = u ∧ A.dst e = w),
        ∑ p : A.PathOfLength k w v,
          (A.weight e : PowerSeries R) * (p.1.pathWeight : PowerSeries R)) =
        ∑ w : V, ∑ e ∈ Finset.univ.filter (fun e ↦ A.dst e = w), f e :=
      Finset.sum_congr rfl fun w _ ↦ by
        rw [Finset.sum_filter, Finset.sum_filter]; refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hd : A.dst e = w
        · subst hd; by_cases hs : A.src e = u <;> simp [f, hs]
        · simp [hd]
    have hM : (∑ w : V, ∑ e ∈ Finset.univ.filter (fun e ↦ A.dst e = w), f e) =
        ∑ e : A.Edge, f e := by
      simpa using Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := A.dst) (fun _ _ ↦ Finset.mem_univ _) f
    have hR : (∑ e : A.Edge, f e) = ∑ e : { e : A.Edge // A.src e = u },
        ∑ p : A.PathOfLength k (A.dst e.1) v,
          (A.weight e.1 : PowerSeries R) * (p.1.pathWeight : PowerSeries R) := by
      dsimp only [f]; rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun e ↦ A.src e = u)
        (Finset.univ.filter fun e ↦ A.src e = u) (by simp) fun e ↦
          ∑ p : A.PathOfLength k (A.dst e) v,
            (A.weight e : PowerSeries R) * (p.1.pathWeight : PowerSeries R)
    rw [hL, hM, hR]
    exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ by
      simp [eqv, AutomatonPath.pathWeight, Polynomial.coe_mul]

/-- Series recognized by a cycle-proper weighted `R[X]`-automaton between `I` and `T`, defined via
finite matrix powers up to `(n + 1) * |V|`. -/
noncomputable def recognizedSeries {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    [DecidableEq V] (A : WeightedAutomaton R V) (I T : V) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range ((n + 1) * Fintype.card V), coeff n ((A.stepMatrix ^ k) I T)

theorem recognizedSeries_def {R : Type u} {V : Type v} [Semiring R] [Fintype V] [DecidableEq V]
    (A : WeightedAutomaton R V) (I T : V) :
    A.recognizedSeries I T = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range ((n + 1) * Fintype.card V), coeff n ((A.stepMatrix ^ k) I T) := rfl

@[simp, grind =]
theorem coeff_recognizedSeries {R : Type u} {V : Type v} [Semiring R] [Fintype V] [DecidableEq V]
    (A : WeightedAutomaton R V) (I T : V) (n : ℕ) :
    coeff n (A.recognizedSeries I T) =
      ∑ k ∈ Finset.range ((n + 1) * Fintype.card V), coeff n ((A.stepMatrix ^ k) I T) :=
  coeff_mk n _

/-- In a cycle-proper automaton, `A.stepMatrix ^ k` has zero degree-`n` coefficient whenever
`(n + 1) * |V| ≤ k`. -/
theorem IsCycleProper.coeff_stepMatrix_pow_eq_zero {R : Type u} {V : Type v} [Semiring R]
    [Fintype V] [DecidableEq V] {A : WeightedAutomaton R V} (hA : A.IsCycleProper) (n k : ℕ)
    (hk : (n + 1) * Fintype.card V ≤ k) (u v : V) :
    coeff n ((A.stepMatrix ^ k) u v) = 0 := by
  rw [stepMatrix_pow_eq_sum_pathOfLength, map_sum]
  exact Finset.sum_eq_zero fun ⟨p, hp⟩ _ ↦ by
    rw [Polynomial.coeff_coe]; exact hA.coeff_pathWeight_eq_zero n p (hp.symm ▸ hk)

/-- Stabilized finite matrix-power truncation for `A.recognizedSeries I T` at any bound
`m ≥ (n + 1) * |V|`. -/
theorem IsCycleProper.coeff_recognizedSeries_eq_sum_of_le {R : Type u} {V : Type v} [Semiring R]
    [Fintype V] [DecidableEq V] {A : WeightedAutomaton R V} (hA : A.IsCycleProper) (I T : V)
    {n m : ℕ} (hm : (n + 1) * Fintype.card V ≤ m) :
    coeff n (A.recognizedSeries I T) =
      ∑ k ∈ Finset.range m, coeff n ((A.stepMatrix ^ k) I T) := by
  rw [coeff_recognizedSeries]
  refine Finset.sum_subset (Finset.range_mono hm) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; exact hA.coeff_stepMatrix_pow_eq_zero n k hk I T

/-- Path-level recognition formula: the degree-`n` coefficient of `A.recognizedSeries I T` equals
the sum of degree-`n` path weights over all paths of length `< m` whenever `(n + 1) * |V| ≤ m`. -/
theorem IsCycleProper.coeff_recognizedSeries_eq_sum_paths {R : Type u} {V : Type v} [Semiring R]
    [Fintype V] [DecidableEq V] {A : WeightedAutomaton R V} (hA : A.IsCycleProper) (I T : V)
    {n m : ℕ} (hm : (n + 1) * Fintype.card V ≤ m) :
    coeff n (A.recognizedSeries I T) =
      ∑ k ∈ Finset.range m, ∑ p : A.PathOfLength k I T, p.1.pathWeight.coeff n := by
  rw [hA.coeff_recognizedSeries_eq_sum_of_le I T hm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [stepMatrix_pow_eq_sum_pathOfLength, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.coeff_coe _ _

/-- Linear recurrence for all pairs of vertices in a cycle-proper weighted automaton:
`S_{u, v} = δ_{u, v} + ∑_w stepMatrix(u, w) · S_{w, v}`. -/
theorem IsCycleProper.recognizedSeries_eq_delta_add_sum {R : Type u} {V : Type v} [Semiring R]
    [Fintype V] [DecidableEq V] {A : WeightedAutomaton R V} (hA : A.IsCycleProper) (u v : V) :
    A.recognizedSeries u v =
      (if u = v then 1 else 0) + ∑ w : V, A.stepMatrix u w * A.recognizedSeries w v := by
  ext n
  rw [hA.coeff_recognizedSeries_eq_sum_of_le u v (Nat.le_succ _), Finset.sum_range_succ',
    pow_zero, map_add]
  have hdelta : coeff n ((1 : Matrix V V (PowerSeries R)) u v) =
      coeff n (if u = v then (1 : PowerSeries R) else 0) := by
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
  rw [hdelta, add_comm]; congr 1
  rw [map_sum, Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ', Matrix.mul_apply, map_sum],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [coeff_mul, Finset.sum_congr rfl fun k _ ↦ coeff_mul n _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp; rw [← Finset.mul_sum]
  exact congrArg (coeff p.1 (A.stepMatrix u w) * ·)
    (hA.coeff_recognizedSeries_eq_sum_of_le w v (Nat.mul_le_mul_right _ (by omega))).symm

private noncomputable def stepConstMatrix {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    [DecidableEq V] (A : WeightedAutomaton R V) : Matrix V V R :=
  Matrix.of fun u v ↦
    ∑ e ∈ Finset.univ.filter (fun e ↦ A.src e = u ∧ A.dst e = v), (A.weight e).coeff 0

private theorem stepConstMatrix_pow_apply {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    [DecidableEq V] (A : WeightedAutomaton R V) (k : ℕ) (u v : V) :
    (stepConstMatrix A ^ k) u v = constantCoeff ((A.stepMatrix ^ k) u v) := by
  induction k generalizing u v with
  | zero => by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_mul, ih u w, stepConstMatrix, Matrix.of_apply, stepMatrix_apply, map_sum]
    exact congrArg ((constantCoeff ((A.stepMatrix ^ k) u w)) * ·)
      (Finset.sum_congr rfl fun _ _ ↦ by
        rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe])

private theorem matrix_map_C_pow {R : Type u} {V : Type v} [Semiring R] [Fintype V] [DecidableEq V]
    (M : Matrix V V R) (m : ℕ) : (M.map C) ^ m = (M ^ m).map C := by
  induction m with
  | zero => refine Matrix.ext fun u v ↦ ?_; by_cases huv : u = v <;> simp [huv]
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]; refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.mul_apply, Matrix.map_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.map_apply, Matrix.map_apply, map_mul]

private theorem matrix_expand_nilpotent {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    [DecidableEq V] (C0 P S : Matrix V V (PowerSeries R)) (hS : S = 1 + (C0 + P) * S) (m : ℕ) :
    S = (∑ r ∈ Finset.range m, C0 ^ r) + C0 ^ m * S + (∑ r ∈ Finset.range m, C0 ^ r) * P * S := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : C0 ^ m * S = C0 ^ m + C0 ^ (m + 1) * S + C0 ^ m * P * S := by
      nth_rw 1 [hS]
      rw [mul_add, mul_one, add_mul, mul_add, ← mul_assoc (C0 ^ m) C0 S, ← pow_succ,
        ← mul_assoc (C0 ^ m) P S, add_assoc]
    calc S = (∑ r ∈ Finset.range m, C0 ^ r) + C0 ^ m * S +
          (∑ r ∈ Finset.range m, C0 ^ r) * P * S := ih
      _ = (∑ r ∈ Finset.range m, C0 ^ r) + (C0 ^ m + C0 ^ (m + 1) * S + C0 ^ m * P * S) +
          (∑ r ∈ Finset.range m, C0 ^ r) * P * S := by rw [hstep]
      _ = _ := by rw [Finset.sum_range_succ, add_mul, add_mul]; abel

/-- Any series recognized by a cycle-proper weighted `R[X]`-automaton is `R`-rational. -/
theorem IsCycleProper.isSemiringRational {R : Type u} {V : Type v} [Semiring R] [Fintype V]
    [DecidableEq V] {A : WeightedAutomaton R V} (hA : A.IsCycleProper) (I T : V) :
    IsSemiringRational (A.recognizedSeries I T) := by
  let N := Fintype.card V
  let C0 : Matrix V V (PowerSeries R) := (stepConstMatrix A).map C
  let P : Matrix V V (PowerSeries R) := Matrix.of fun u v ↦ properPart (A.stepMatrix u v)
  let S : Matrix V V (PowerSeries R) := Matrix.of fun u v ↦ A.recognizedSeries u v
  have hS : S = 1 + (C0 + P) * S := Matrix.ext fun u v ↦ by
    rw [Matrix.add_apply, Matrix.mul_apply]
    have hstep : ∀ w, (C0 + P) u w = A.stepMatrix u w := fun w ↦ by
      have hc : constantCoeff (A.stepMatrix u w) = stepConstMatrix A u w := by
        rw [← coeff_zero_eq_constantCoeff_apply, stepMatrix_apply, stepConstMatrix, Matrix.of_apply,
          map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.coeff_coe _ 0
      change C (stepConstMatrix A u w) + properPart (A.stepMatrix u w) = A.stepMatrix u w
      rw [← hc, C_constantCoeff_add_properPart]
    simp_rw [hstep]
    have h1 : (1 : Matrix V V (PowerSeries R)) u v = if u = v then 1 else 0 := by
      by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    rw [h1]; exact hA.recognizedSeries_eq_delta_add_sum u v
  have hC0N : C0 ^ N = 0 := by
    rw [matrix_map_C_pow]; refine Matrix.ext fun u v ↦ ?_
    rw [Matrix.map_apply, stepConstMatrix_pow_apply, ← coeff_zero_eq_constantCoeff_apply,
      hA.coeff_stepMatrix_pow_eq_zero 0 N (by simp [N]) u v, map_zero, Matrix.zero_apply]
  have hSN := matrix_expand_nilpotent C0 P S hS N
  rw [hC0N, Matrix.zero_mul, add_zero] at hSN
  let Q : Matrix V V R := ∑ r ∈ Finset.range N, stepConstMatrix A ^ r
  have hQ : ∑ r ∈ Finset.range N, C0 ^ r = Q.map C := Matrix.ext fun u v ↦ by
    rw [Matrix.sum_apply, Matrix.map_apply,
      show Q u v = ∑ r ∈ Finset.range N, (stepConstMatrix A ^ r) u v from
        Matrix.sum_apply u v (Finset.range N) _, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [matrix_map_C_pow, Matrix.map_apply]
  have hPrat : ∀ u v, P u v ∈ rationalSubsemiring R := fun u v ↦ by
    let p_uv : Polynomial R :=
      ∑ e ∈ Finset.univ.filter (fun e ↦ A.src e = u ∧ A.dst e = v), (A.weight e).erase 0
    have hPeq : properPart (A.stepMatrix u v) = (p_uv : PowerSeries R) := by
      refine PowerSeries.ext fun d ↦ ?_
      rw [show (p_uv : PowerSeries R) =
          ∑ e ∈ Finset.univ.filter (fun e ↦ A.src e = u ∧ A.dst e = v),
            ((A.weight e).erase 0 : PowerSeries R) from
        map_sum (Polynomial.coeToPowerSeries.ringHom (R := R)) _ _, map_sum]
      cases d with
      | zero =>
        simp only [coeff_properPart, ↓reduceIte]
        exact (Finset.sum_eq_zero fun _ _ ↦ by simp [Polynomial.coeff_coe]).symm
      | succ d =>
        simp only [coeff_properPart, Nat.succ_ne_zero, ↓reduceIte, stepMatrix_apply, map_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by
          simp [Polynomial.coeff_coe]
    change properPart (A.stepMatrix u v) ∈ rationalSubsemiring R
    rw [hPeq, mem_rationalSubsemiring_iff]; exact isSemiringRational_coe_polynomial _
  let eV : V ≃ Fin N := Fintype.equivFin V
  have hmem := mem_subsemiring_of_proper_linear_eqs (rationalSubsemiring R)
    (fun _ hg hgp ↦ hg.quasiInv hgp) N
    (fun i j ↦ (Q.map C * P) (eV.symm i) (eV.symm j))
    (fun i ↦ C (Q (eV.symm i) T))
    (fun i j ↦ by
      rw [Matrix.mul_apply]; exact (rationalSubsemiring R).sum_mem fun w _ ↦
        (rationalSubsemiring R).mul_mem
          (by rw [Matrix.map_apply, mem_rationalSubsemiring_iff]; exact isSemiringRational_C _)
          (hPrat _ _))
    (fun i j ↦ by
      rw [Matrix.mul_apply]
      exact IsProper.sum fun _ _ ↦ IsProper.mul_right _ (isProper_properPart _))
    (fun _ ↦ isSemiringRational_C _)
    (fun i ↦ S (eV.symm i) T)
    (fun i ↦ by
      have hrow := congrFun (congrFun hSN (eV.symm i)) T
      rw [hQ, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, add_comm] at hrow
      rw [hrow]; congr 1
      exact (Fintype.sum_equiv eV.symm _
        (fun w ↦ (Q.map C * P) (eV.symm i) w * S w T) fun _ ↦ rfl).symm)
    (eV I)
  simpa [S, eV.symm_apply_apply] using hmem

end WeightedAutomaton

/-- Converse Kleene–Schützenberger direction: every `R`-rational series is recognized by a
cycle-proper weighted `R[X]`-automaton. -/
theorem IsSemiringRational.exists_weightedAutomaton {R : Type u} [Semiring R] {f : PowerSeries R}
    (hf : IsSemiringRational f) :
    ∃ (n : ℕ) (A : WeightedAutomaton R (Option (Option (Fin n)))),
      A.IsCycleProper ∧ A.recognizedSeries none (some none) = f := by
  classical
  rcases hf.exists_linear_system with ⟨n, _, M, B, Y, hM0, hB0, hYp, hYeq, hY0⟩
  let V := Option (Option (Fin n))
  let wFun : V → V → Polynomial R := fun u v ↦ match u, v with
    | none, some none => Polynomial.C (constantCoeff f)
    | none, some (some j) => if j = 0 then 1 else 0
    | some (some i), some none => B i
    | some (some i), some (some j) => M i j
    | _, _ => 0
  let A : WeightedAutomaton R V :=
    { Edge := ULift.{u} { p : V × V // p.1 ≠ some none ∧ p.2 ≠ none }
      src := fun e ↦ e.down.1.1
      dst := fun e ↦ e.down.1.2
      weight := fun e ↦ wFun e.down.1.1 e.down.1.2 }
  have hstep : ∀ u v : V, A.stepMatrix u v = (wFun u v : PowerSeries R) := fun u v ↦ by
    rw [WeightedAutomaton.stepMatrix_apply]
    by_cases hvalid : u ≠ some none ∧ v ≠ none
    · let e₀ : A.Edge := ULift.up ⟨(u, v), hvalid⟩
      refine Finset.sum_eq_single e₀ ?_ ?_
      · intro e he hne; rw [Finset.mem_filter] at he
        exact (hne (congrArg ULift.up (Subtype.ext (Prod.ext he.2.1 he.2.2)))).elim
      · exact fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩)).elim
    · have hw0 : wFun u v = 0 := by
        cases u with
        | none =>
          cases v with
          | none => rfl
          | some x => cases x <;> exact (hvalid ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩).elim
        | some x =>
          cases x with
          | none => cases v with | none => rfl | some y => cases y <;> rfl
          | some i =>
            cases v with
            | none => rfl
            | some y => cases y <;> exact (hvalid ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩).elim
      rw [hw0, Polynomial.coe_zero]
      exact Finset.sum_eq_zero fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨_, rfl, rfl⟩; exact (hvalid e.down.2).elim
  have hno_path_to_none : ∀ {a b : V} (r : A.AutomatonPath a b), 0 < r.length → b ≠ none := by
    intro a b r hr hb; induction r with
    | nil => simp [WeightedAutomaton.AutomatonPath.length] at hr
    | cons e _ hd r' ihr =>
      cases r' with
      | nil => exact e.down.2.2 (hd.trans hb)
      | cons _ _ _ _ => exact ihr (by simp [WeightedAutomaton.AutomatonPath.length]) hb
  have hA : A.IsCycleProper := fun v p hp ↦ by
    cases p with
    | nil => simp [WeightedAutomaton.AutomatonPath.length] at hp
    | @cons _ w _ e hs hd q =>
      rcases u_eq : e.down.1.1 with _ | (_ | i)
      · exact (hno_path_to_none (.cons e hs hd q) hp (hs.symm.trans u_eq)).elim
      · exact (e.down.2.1 u_eq).elim
      · rcases v_eq : e.down.1.2 with _ | (_ | j)
        · exact (e.down.2.2 v_eq).elim
        · simp [WeightedAutomaton.AutomatonPath.pathWeight, Polynomial.mul_coeff_zero, A, u_eq,
            v_eq, wFun, hB0 i]
        · simp [WeightedAutomaton.AutomatonPath.pathWeight, Polynomial.mul_coeff_zero, A, u_eq,
            v_eq, wFun, hM0 i j]
  refine ⟨n, A, hA, ?_⟩
  have hterm : A.recognizedSeries (some none) (some none) = 1 := by
    rw [hA.recognizedSeries_eq_delta_add_sum, ite_eq_left rfl]; simp [hstep, wFun]
  let S : Fin n → PowerSeries R := fun i ↦ A.recognizedSeries (some (some i)) (some none)
  have hS_eq : ∀ i, S i = (∑ j : Fin n, (M i j : PowerSeries R) * S j) + (B i : PowerSeries R) :=
    fun i ↦ by
      have hrec := hA.recognizedSeries_eq_delta_add_sum (some (some i)) (some none)
      have hne : (some (some i) : V) ≠ some none := by rintro ⟨⟩
      rw [ite_eq_right hne, zero_add, Fintype.sum_option, Fintype.sum_option] at hrec
      simpa [S, hstep, wFun, hterm, add_comm] using hrec
  have hSprop : ∀ i, IsProper (S i) := fun i ↦ by
    rw [hS_eq i]
    exact (IsProper.sum fun j _ ↦
      IsProper.mul_left (by rw [isProper_iff_coeff_zero, Polynomial.coeff_coe, hM0 i j]) _).add
      (by rw [isProper_iff_coeff_zero, Polynomial.coeff_coe, hB0 i])
  have hSY : S = Y := by
    let E := mkLinearProperEquations M B
    have h1 : ∀ i, S i = E.evalRow i S := fun i ↦ by
      rw [evalRow_mkLinearProperEquations M B hM0 hB0 i S, ← hS_eq i]
    have h2 : ∀ i, Y i = E.evalRow i Y := fun i ↦ by
      rw [evalRow_mkLinearProperEquations M B hM0 hB0 i Y, ← hYeq i]
    exact (E.eq_solution_of_isProper hSprop h1).trans (E.eq_solution_of_isProper hYp h2).symm
  have hrec0 := hA.recognizedSeries_eq_delta_add_sum none (some none)
  have hne0 : (none : V) ≠ some none := by rintro ⟨⟩
  rw [ite_eq_right hne0, zero_add, Fintype.sum_option, Fintype.sum_option] at hrec0
  simp only [hstep, wFun, Polynomial.coe_zero, zero_mul, zero_add, Polynomial.coe_C, hterm,
    mul_one] at hrec0
  have hsum0 : ∑ j : Fin n, ((if j = 0 then (1 : Polynomial R) else 0 : Polynomial R) :
      PowerSeries R) * A.recognizedSeries (some (some j)) (some none) = S 0 := by
    rw [Finset.sum_eq_single 0]; · simp [S]
    · intro j _ hj; simp [hj]
    · exact fun h ↦ (h (Finset.mem_univ 0)).elim
  rw [hsum0, hSY, hY0, C_constantCoeff_add_properPart] at hrec0; exact hrec0

/-- **Kleene–Schützenberger theorem**: a formal power series `f ∈ R⟦X⟧` over an arbitrary semiring
`R` is `R`-rational if and only if it is recognized by a cycle-proper finite weighted
`R[X]`-automaton. -/
theorem isSemiringRational_iff_exists_weightedAutomaton {R : Type u} [Semiring R]
    (f : PowerSeries R) :
    IsSemiringRational f ↔
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (A : WeightedAutomaton R V) (I T : V),
        A.IsCycleProper ∧ A.recognizedSeries I T = f := by
  constructor
  · intro hf; obtain ⟨n, A, hA, heq⟩ := hf.exists_weightedAutomaton
    exact ⟨Option (Option (Fin n)), inferInstance, inferInstance, A, none, some none, hA, heq⟩
  · rintro ⟨V, _, _, A, I, T, hA, rfl⟩; exact hA.isSemiringRational I T

section MonomialEdgeSplitting

private theorem monoidAlgebra_coeff_sum {ι : Type*} {G : Type*} (s : Finset ι)
    (f : ι → MonoidAlgebra ℕ G) (a : G) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; rfl

/-- Split every `(MonoidAlgebra ℕ G)[X]` edge of a weighted automaton into atomic monomial edges
`(e, d, g, copy)` of weight `C (single g 1) * X^d`, preserving the step matrix and cycle-properness.
-/
noncomputable def WeightedAutomaton.splitMonomialEdges {G : Type u} {V : Type v} [Monoid G]
    [Fintype V] (A : WeightedAutomaton (MonoidAlgebra ℕ G) V) :
    WeightedAutomaton (MonoidAlgebra ℕ G) V where
  Edge := Σ e : A.Edge, Σ d : (A.weight e).support,
    Σ g : ((A.weight e).coeff d.1).coeff.support, Fin (((A.weight e).coeff d.1).coeff g.1)
  src p := A.src p.1
  dst p := A.dst p.1
  weight p := Polynomial.C (MonoidAlgebra.single p.2.2.1.1 1) * Polynomial.X ^ p.2.1.1

/-- Splitting polynomial edges into atomic monomial edges preserves the transition step matrix. -/
theorem WeightedAutomaton.splitMonomialEdges_stepMatrix {G : Type u} {V : Type v} [Monoid G]
    [Fintype V] [DecidableEq V] (A : WeightedAutomaton (MonoidAlgebra ℕ G) V) :
    A.splitMonomialEdges.stepMatrix = A.stepMatrix := by
  let mono (d : ℕ) (g : G) : PowerSeries (MonoidAlgebra ℕ G) :=
    ((Polynomial.C (MonoidAlgebra.single g (1 : ℕ)) * Polynomial.X ^ d :
      Polynomial (MonoidAlgebra ℕ G)) : PowerSeries (MonoidAlgebra ℕ G))
  have hinner : ∀ p : Polynomial (MonoidAlgebra ℕ G),
      (∑ d : p.support, ∑ g : (p.coeff d.1).coeff.support,
        ∑ _ : Fin ((p.coeff d.1).coeff g.1), mono d.1 g.1) =
        (p : PowerSeries (MonoidAlgebra ℕ G)) := fun p ↦ by
    classical
    rw [Finset.sum_coe_sort p.support (fun d ↦
      ∑ g : (p.coeff d).coeff.support, ∑ _ : Fin ((p.coeff d).coeff g.1), mono d g.1),
      Finset.sum_congr rfl fun d _ ↦ Finset.sum_coe_sort (p.coeff d).coeff.support
        (fun g ↦ ∑ _ : Fin ((p.coeff d).coeff g), mono d g)]
    refine PowerSeries.ext fun k ↦ ?_; apply MonoidAlgebra.ext; ext a
    have hlhs : coeff k (∑ d ∈ p.support, ∑ g ∈ (p.coeff d).coeff.support,
        ∑ _ : Fin ((p.coeff d).coeff g), mono d g) =
        ∑ d ∈ p.support, ∑ g ∈ (p.coeff d).coeff.support,
          ∑ _ : Fin ((p.coeff d).coeff g),
            if k = d then MonoidAlgebra.single g (1 : ℕ) else 0 := by
      rw [map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [mono]; rw [Polynomial.coeff_coe, Polynomial.coeff_C_mul_X_pow]
    rw [hlhs, Polynomial.coeff_coe, monoidAlgebra_coeff_sum]
    by_cases hks : k ∈ p.support
    · rw [Finset.sum_eq_single k]
      · rw [monoidAlgebra_coeff_sum]
        by_cases has : a ∈ (p.coeff k).coeff.support
        · rw [Finset.sum_eq_single a]
          · rw [monoidAlgebra_coeff_sum]; simp [MonoidAlgebra.coeff_single]
          · intro b _ hba; rw [monoidAlgebra_coeff_sum]; simp [MonoidAlgebra.coeff_single, hba.symm]
          · exact fun h ↦ (h has).elim
        · rw [Finsupp.notMem_support_iff.mp has]; refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hba : a ≠ b := fun h ↦ has (h ▸ hb)
          rw [monoidAlgebra_coeff_sum]; simp [MonoidAlgebra.coeff_single, hba]
      · intro d _ hdk; rw [monoidAlgebra_coeff_sum]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [monoidAlgebra_coeff_sum]; simp [hdk.symm]
      · exact fun h ↦ (h hks).elim
    · rw [Polynomial.notMem_support_iff.mp hks]; change _ = (0 : ℕ)
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hkd : k ≠ d := fun h ↦ hks (h ▸ hd)
      rw [monoidAlgebra_coeff_sum]; refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [monoidAlgebra_coeff_sum]; simp [hkd]
  refine Matrix.ext fun u v ↦ ?_
  rw [WeightedAutomaton.stepMatrix_apply, WeightedAutomaton.stepMatrix_apply,
    Finset.sum_filter, Finset.sum_filter]
  change (∑ p : Σ e : A.Edge, Σ d : (A.weight e).support,
      Σ g : ((A.weight e).coeff d.1).coeff.support, Fin (((A.weight e).coeff d.1).coeff g.1),
      if A.src p.1 = u ∧ A.dst p.1 = v then mono p.2.1.1 p.2.2.1.1 else 0) = _
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases huv : A.src e = u ∧ A.dst e = v
  · simp only [huv, and_self, ↓reduceIte]
    rw [Fintype.sum_sigma, Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_sigma _]
    exact hinner (A.weight e)
  · simp [huv]

private def splitEdgeProj {G : Type u} {V : Type v} [Monoid G] [Fintype V]
    {A : WeightedAutomaton (MonoidAlgebra ℕ G) V} :
    ∀ {u w : V}, A.splitMonomialEdges.AutomatonPath u w → A.AutomatonPath u w
  | _, _, .nil u => .nil u
  | _, _, .cons e hs hd q => .cons e.1 hs hd (splitEdgeProj q)

/-- Splitting polynomial edges over `MonoidAlgebra ℕ G` into atomic monomial edges preserves
cycle-properness. -/
theorem WeightedAutomaton.IsCycleProper.splitMonomialEdges {G : Type u} {V : Type v} [Monoid G]
    [Fintype V] {A : WeightedAutomaton (MonoidAlgebra ℕ G) V}
    (hA : A.IsCycleProper) : A.splitMonomialEdges.IsCycleProper := by
  classical
  intro v p hp
  have hlen : ∀ {u w : V} (q : A.splitMonomialEdges.AutomatonPath u w),
      (splitEdgeProj q).length = q.length := by
    intro u w q; induction q with
    | nil => rfl
    | cons _ _ _ _ ih => simp [splitEdgeProj, WeightedAutomaton.AutomatonPath.length, ih]
  have hmono : ∀ (x₁ x₂ y₁ y₂ : MonoidAlgebra ℕ G),
      (∀ a, x₁.coeff a ≤ x₂.coeff a) → (∀ b, y₁.coeff b ≤ y₂.coeff b) →
      ∀ c, (x₁ * y₁).coeff c ≤ (x₂ * y₂).coeff c := fun x₁ x₂ y₁ y₂ hx hy c ↦ by
    rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul, Finsupp.sum, Finsupp.sum]
    have hsx : x₁.coeff.support ⊆ x₂.coeff.support := fun a ha ↦
      Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp
        (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)) (hx a)))
    have hsy : y₁.coeff.support ⊆ y₂.coeff.support := fun b hb ↦
      Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp
        (lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)) (hy b)))
    refine le_trans (Finset.sum_le_sum_of_subset (f := fun a ↦
      y₁.coeff.sum fun b s ↦ if a * b = c then x₁.coeff a * s else 0) hsx)
      (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [Finsupp.sum, Finsupp.sum]
    refine le_trans (Finset.sum_le_sum_of_subset (f := fun b ↦
      if a * b = c then x₁.coeff a * y₁.coeff b else 0) hsy)
      (Finset.sum_le_sum fun b _ ↦ ?_)
    split_ifs <;> [exact Nat.mul_le_mul (hx a) (hy b); exact le_rfl]
  have hle : ∀ {u w : V} (q : A.splitMonomialEdges.AutomatonPath u w) (g : G),
      (q.pathWeight.coeff 0).coeff g ≤ ((splitEdgeProj q).pathWeight.coeff 0).coeff g := by
    intro u w q; induction q with
    | nil _ => intro g; simp [splitEdgeProj, WeightedAutomaton.AutomatonPath.pathWeight]
    | cons e _ _ q ih =>
      intro g
      simp only [splitEdgeProj, WeightedAutomaton.AutomatonPath.pathWeight,
        Polynomial.mul_coeff_zero]
      rcases e with ⟨e₁, ⟨d, hd⟩, ⟨g₀, hg₀⟩, c⟩
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · rw [show (A.splitMonomialEdges.weight ⟨e₁, ⟨0, hd⟩, ⟨g₀, hg₀⟩, c⟩).coeff 0 =
            MonoidAlgebra.single g₀ (1 : ℕ) by simp [WeightedAutomaton.splitMonomialEdges]]
        refine hmono _ _ _ _ (fun x ↦ ?_) ih g
        by_cases hxg : x = g₀
        · subst hxg; simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
          exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hg₀))
        · simp [MonoidAlgebra.coeff_single, hxg]
      · rw [show (A.splitMonomialEdges.weight ⟨e₁, ⟨d, hd⟩, ⟨g₀, hg₀⟩, c⟩).coeff 0 = 0 by
            simp [WeightedAutomaton.splitMonomialEdges, Polynomial.coeff_X_pow, hdpos.ne], zero_mul]
        exact Nat.zero_le _
  have hproj0 := hA v (splitEdgeProj p) (by rw [hlen]; exact hp)
  apply MonoidAlgebra.ext; ext g
  exact Nat.eq_zero_of_le_zero ((hle p g).trans (by simp [hproj0]))

/-- Over `MonoidAlgebra ℕ G`, every rational series is recognized by a cycle-proper automaton whose
edge weights are pure monomials `g · X^d`. -/
theorem IsSemiringRational.exists_monomial_weightedAutomaton {G : Type u} [Monoid G]
    {f : PowerSeries (MonoidAlgebra ℕ G)} (hf : IsSemiringRational f) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (A : WeightedAutomaton (MonoidAlgebra ℕ G) V) (I T : V),
      A.IsCycleProper ∧
      (∀ e : A.Edge, ∃ g : G, ∃ d : ℕ,
        A.weight e = Polynomial.C (MonoidAlgebra.single g 1) * Polynomial.X ^ d) ∧
      A.recognizedSeries I T = f := by
  classical
  obtain ⟨n, A, hA, rfl⟩ := hf.exists_weightedAutomaton
  refine ⟨Option (Option (Fin n)), inferInstance, inferInstance, A.splitMonomialEdges,
    none, some none, hA.splitMonomialEdges, fun ⟨_, d, g, _⟩ ↦ ⟨g.1, d.1, rfl⟩, ?_⟩
  refine PowerSeries.ext fun k ↦ ?_
  rw [WeightedAutomaton.coeff_recognizedSeries, WeightedAutomaton.coeff_recognizedSeries,
    WeightedAutomaton.splitMonomialEdges_stepMatrix]

end MonomialEdgeSplitting

section Witnesses

private noncomputable def shiftAutomaton : WeightedAutomaton ℤ Unit where
  Edge := Unit
  src _ := ()
  dst _ := ()
  weight _ := Polynomial.X

example : shiftAutomaton.IsCycleProper :=
  WeightedAutomaton.IsEdgeProper.isCycleProper fun _ ↦ by simp [shiftAutomaton]

private noncomputable def unitLoopAutomaton : WeightedAutomaton ℤ Unit where
  Edge := Unit
  src _ := ()
  dst _ := ()
  weight _ := 1

example : ¬ unitLoopAutomaton.IsCycleProper := by
  intro h
  have h0 := h () (WeightedAutomaton.AutomatonPath.cons (A := unitLoopAutomaton) () rfl rfl
    (WeightedAutomaton.AutomatonPath.nil ())) (by simp [WeightedAutomaton.AutomatonPath.length])
  simp [WeightedAutomaton.AutomatonPath.pathWeight, unitLoopAutomaton] at h0

end Witnesses

end PowerSeries
