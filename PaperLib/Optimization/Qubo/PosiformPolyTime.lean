module

public import PaperLib.Optimization.Qubo.Posiform
public import PaperLib.Optimization.Qubo.RhysLP
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Computation of Roof-Dual-Optimal Posiforms and Maximal Autarkies

Strongly polynomial-time algorithms for quadratic posiforms and roof duality: implication-graph
maximal autarkies, Edmonds–Karp step bounds on `TauCeti.BoundedFlow`, and Boros–Hammer network-flow
roof-dual-optimal posiforms.

## Main declarations

- `IterStep`, `autarkyAdj`, `autarkyReach`, `isAutarky_iff_autarkyAdj`, `autarkyReachIn`,
  `mem_maxAutarkyDomain_iff_not_autarkyReach`, `autarkyReach_iff_autarkyReachIn_card`,
  `computeMaxAutarkyDomain`, `computeMaxAutarky`, `isAutarky_computeMaxAutarky`,
  `exists_shortestAugmentation_chain_le`, `ImplicationVertex`, `canonicalInitPosiform`,
  `implicationCap`, `IsSymmetricFlow`, `symmetrizeFlow`, `posiformOfSymFlow`,
  `isRoofDualOptimal_posiformOfSymFlow_of_isMaximum`,
  `exists_roofDualOptimal_via_shortestAugmentation`,
  `exists_roofDualOptimal_and_maxAutarky_polySteps`.
-/

@[expose] public section

namespace Optimization.Qubo

/-! ### Finite-step relation iteration -/

section IterStep

/-- `IterStep R k a b` asserts that `b` is reached from `a` in exactly `k` steps of `R`. -/
def IterStep {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | k + 1, a, b => ∃ c, R a c ∧ IterStep R k c b

@[simp, grind =] lemma iterStep_zero {α : Type*} (R : α → α → Prop) (a b : α) :
    IterStep R 0 a b ↔ a = b := Iff.rfl
lemma iterStep_succ {α : Type*} (R : α → α → Prop) (k : ℕ) (a b : α) :
    IterStep R (k + 1) a b ↔ ∃ c, R a c ∧ IterStep R k c b := Iff.rfl

/-- Every finite-step chain witnesses membership in the reflexive transitive closure. -/
theorem IterStep.reflTransGen {α : Type*} {R : α → α → Prop} {k : ℕ} {a b : α}
    (h : IterStep R k a b) : Relation.ReflTransGen R a b := by
  induction k generalizing a with
  | zero => exact h ▸ .refl
  | succ k ih => obtain ⟨c, hac, hcb⟩ := h; exact .head hac (ih hcb)

end IterStep

/-! ### Implication graph and polynomial-time maximal autarky computation -/

section ImplicationAutarky

variable {V : Type*}

/-- Directed implication graph on literals `V × Bool` associated with a quadratic posiform `β`:
`(u, a) → (v, b)` whenever `u = v, b = !a` with `β (single u a) ≠ 0`, or `u ≠ v` with
`β (pair h a (!b)) ≠ 0`. -/
def autarkyAdj [DecidableEq V] (β : PosiformTerm V → ℝ) (ℓ₁ ℓ₂ : V × Bool) : Prop :=
  (ℓ₁.1 = ℓ₂.1 ∧ ℓ₂.2 = !ℓ₁.2 ∧ β (PosiformTerm.single ℓ₁.1 ℓ₁.2) ≠ 0) ∨
    ∃ h : ℓ₁.1 ≠ ℓ₂.1, β (PosiformTerm.pair h ℓ₁.2 (!ℓ₂.2)) ≠ 0

lemma autarkyAdj_def [DecidableEq V] (β : PosiformTerm V → ℝ) (ℓ₁ ℓ₂ : V × Bool) :
    autarkyAdj β ℓ₁ ℓ₂ =
      ((ℓ₁.1 = ℓ₂.1 ∧ ℓ₂.2 = !ℓ₁.2 ∧ β (PosiformTerm.single ℓ₁.1 ℓ₁.2) ≠ 0) ∨
        ∃ h : ℓ₁.1 ≠ ℓ₂.1, β (PosiformTerm.pair h ℓ₁.2 (!ℓ₂.2)) ≠ 0) := rfl
lemma autarkyAdj_iff [DecidableEq V] (β : PosiformTerm V → ℝ) (ℓ₁ ℓ₂ : V × Bool) :
    autarkyAdj β ℓ₁ ℓ₂ ↔
      (ℓ₁.1 = ℓ₂.1 ∧ ℓ₂.2 = !ℓ₁.2 ∧ β (PosiformTerm.single ℓ₁.1 ℓ₁.2) ≠ 0) ∨
        ∃ h : ℓ₁.1 ≠ ℓ₂.1, β (PosiformTerm.pair h ℓ₁.2 (!ℓ₂.2)) ≠ 0 := Iff.rfl

/-- Contrapositive symmetry of the implication graph: `(u, a) → (v, b)` iff `(v, !b) → (u, !a)`. -/
theorem autarkyAdj_contrapositive [DecidableEq V] (β : PosiformTerm V → ℝ)
    (u v : V) (a b : Bool) : autarkyAdj β (u, a) (v, b) ↔ autarkyAdj β (v, !b) (u, !a) := by
  have hmp : ∀ {u v : V} {a b : Bool}, autarkyAdj β (u, a) (v, b) →
      autarkyAdj β (v, !b) (u, !a) := by
    rintro u v a b (⟨rfl, rfl, hβ⟩ | ⟨huv, hβ⟩)
    · exact Or.inl ⟨rfl, by simp, by simpa using hβ⟩
    · exact Or.inr ⟨huv.symm, by simpa [PosiformTerm.pair_comm huv.symm (!b) a] using hβ⟩
  exact ⟨hmp, fun h ↦ by simpa using hmp h⟩

/-- Reachability in the implication graph of a quadratic posiform `β`. -/
abbrev autarkyReach [DecidableEq V] (β : PosiformTerm V → ℝ) :
    (V × Bool) → (V × Bool) → Prop :=
  Relation.ReflTransGen (autarkyAdj β)

/-- Contrapositive symmetry of implication reachability: `(u, a) ↝ (v, b)` iff
`(v, !b) ↝ (u, !a)`. -/
theorem autarkyReach_contrapositive [DecidableEq V] (β : PosiformTerm V → ℝ)
    (u v : V) (a b : Bool) : autarkyReach β (u, a) (v, b) ↔ autarkyReach β (v, !b) (u, !a) := by
  have hmp : ∀ {ℓ₁ ℓ₂ : V × Bool}, autarkyReach β ℓ₁ ℓ₂ →
      autarkyReach β (ℓ₂.1, !ℓ₂.2) (ℓ₁.1, !ℓ₁.2) := fun h ↦ by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact .head ((autarkyAdj_contrapositive β _ _ _ _).mp hstep) ih
  exact ⟨hmp, fun h ↦ by simpa using hmp h⟩

/-- Exact implication-graph characterization of posiform autarkies: `(S, z)` is an autarky of `β`
if and only if the literal set `{(u, z u) | u ∈ S}` is closed under `autarkyAdj β`. -/
theorem isAutarky_iff_autarkyAdj [DecidableEq V] (β : PosiformTerm V → ℝ)
    (S : Finset V) (z : S → Bool) :
    IsAutarky β S z ↔
      ∀ (u : V) (hu : u ∈ S) (v : V) (b : Bool),
        autarkyAdj β (u, z ⟨u, hu⟩) (v, b) → ∃ hv : v ∈ S, z ⟨v, hv⟩ = b := by
  constructor
  · intro hz u hu v b hadj
    rcases hadj with ⟨rfl, rfl, hβ⟩ | ⟨huv, hβ⟩
    · rcases hz (PosiformTerm.single u (z ⟨u, hu⟩)) with h0 | hdisj | ⟨p, hp, hpS, hne⟩
      · exact absurd h0 hβ
      · exact absurd hu (hdisj (u, z ⟨u, hu⟩) (by simp))
      · simp only [PosiformTerm.val_single, Finset.mem_singleton] at hp; subst hp
        exact absurd rfl hne
    · rcases hz (PosiformTerm.pair huv (z ⟨u, hu⟩) (!b)) with h0 | hdisj | ⟨p, hp, hpS, hne⟩
      · exact absurd h0 hβ
      · exact absurd hu (hdisj (u, z ⟨u, hu⟩) (by simp))
      · simp only [PosiformTerm.val_pair, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact absurd rfl hne
        · exact ⟨hpS, by cases hb : z ⟨v, hpS⟩ <;> cases b <;> simp_all⟩
  · intro hclose y
    by_cases hβ : β y = 0
    · exact Or.inl hβ
    · rcases PosiformTerm.eq_empty_or_single_or_pair y with
        rfl | ⟨u, a, rfl⟩ | ⟨u, v, huv, a, b, rfl⟩
      · exact Or.inr (Or.inl fun _ hp ↦ (Finset.notMem_empty _ hp).elim)
      · by_cases hu : u ∈ S
        · refine Or.inr (Or.inr ⟨(u, a), by simp, hu, fun heq ↦ ?_⟩)
          obtain ⟨_, hc⟩ := hclose u hu u (!a)
            (Or.inl ⟨rfl, by simp [heq], by simpa [heq] using hβ⟩)
          cases a <;> simp_all
        · exact Or.inr (Or.inl fun p hp ↦ by
            simp only [PosiformTerm.val_single, Finset.mem_singleton] at hp; subst hp; exact hu)
      · by_cases hu : u ∈ S
        · by_cases hza : z ⟨u, hu⟩ = a
          · obtain ⟨hv, hzb⟩ := hclose u hu v (!b) (Or.inr ⟨huv, by simpa [hza] using hβ⟩)
            exact Or.inr (Or.inr ⟨(v, b), by simp, hv, by cases b <;> simp_all⟩)
          · exact Or.inr (Or.inr ⟨(u, a), by simp, hu, hza⟩)
        · by_cases hv : v ∈ S
          · by_cases hzb : z ⟨v, hv⟩ = b
            · obtain ⟨hu', _⟩ := hclose v hv u (!a)
                (Or.inr ⟨huv.symm, by simpa [hzb, PosiformTerm.pair_comm huv.symm b a] using hβ⟩)
              exact absurd hu' hu
            · exact Or.inr (Or.inr ⟨(v, b), by simp, hv, hzb⟩)
          · exact Or.inr (Or.inl fun p hp ↦ by
              simp only [PosiformTerm.val_pair, Finset.mem_insert, Finset.mem_singleton] at hp
              rcases hp with rfl | rfl <;> assumption)

private lemma isAutarky_autarkyReach [DecidableEq V] {β : PosiformTerm V → ℝ}
    {S : Finset V} {z : S → Bool} (hz : IsAutarky β S z)
    {u : V} (hu : u ∈ S) {v : V} {b : Bool} (h : autarkyReach β (u, z ⟨u, hu⟩) (v, b)) :
    ∃ hv : v ∈ S, z ⟨v, hv⟩ = b := by
  have hclose := (isAutarky_iff_autarkyAdj β S z).mp hz
  suffices ∀ ℓ₂, autarkyReach β (u, z ⟨u, hu⟩) ℓ₂ → ∃ hv : ℓ₂.1 ∈ S, z ⟨ℓ₂.1, hv⟩ = ℓ₂.2 from
    this (v, b) h
  intro ℓ₂ hr; induction hr with
  | refl => exact ⟨hu, rfl⟩
  | @tail p q _ hstep ih =>
    rcases p with ⟨w, bw⟩; obtain ⟨hw, hzw⟩ := ih; dsimp only at hw hzw
    rw [← hzw] at hstep; exact hclose w hw q.1 q.2 hstep

/-- Vertices reachable (under either polarity) from literal `ℓ` in `autarkyAdj β`. -/
noncomputable def reachClosureDomain [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (ℓ : V × Bool) : Finset V :=
  @Finset.filter V (fun w ↦ ∃ c : Bool, autarkyReach β ℓ (w, c)) (Classical.decPred _) Finset.univ

/-- Boolean assignment on `reachClosureDomain β ℓ` setting `w` to `true` iff `ℓ ↝ (w, true)`. -/
noncomputable def reachClosureAssign [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (ℓ : V × Bool) : reachClosureDomain β ℓ → Bool :=
  fun w ↦ @decide (autarkyReach β ℓ (w.1, true)) (Classical.propDecidable _)

private lemma mem_reachClosureDomain [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (ℓ : V × Bool) (w : V) :
    w ∈ reachClosureDomain β ℓ ↔ ∃ c : Bool, autarkyReach β ℓ (w, c) := by simp [reachClosureDomain]
private lemma self_mem_reachClosureDomain [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (v : V) (b : Bool) : v ∈ reachClosureDomain β (v, b) :=
  (mem_reachClosureDomain β (v, b) v).mpr ⟨b, .refl⟩
private lemma isAutarky_reachClosure [Fintype V] [DecidableEq V] {β : PosiformTerm V → ℝ}
    {ℓ : V × Bool} (hgood : ¬ autarkyReach β ℓ (ℓ.1, !ℓ.2)) :
    IsAutarky β (reachClosureDomain β ℓ) (reachClosureAssign β ℓ) := by
  rw [isAutarky_iff_autarkyAdj]; intro u hu v b hadj
  have hu_reach : autarkyReach β ℓ (u, reachClosureAssign β ℓ ⟨u, hu⟩) := by
    obtain ⟨c, hc⟩ := (mem_reachClosureDomain β ℓ u).mp hu; dsimp only [reachClosureAssign]
    by_cases ht : autarkyReach β ℓ (u, true)
    · simp [ht]
    · cases c with | true => exact absurd hc ht | false => simpa [ht] using hc
  have hv_reach : autarkyReach β ℓ (v, b) := hu_reach.tail hadj
  refine ⟨(mem_reachClosureDomain β ℓ v).mpr ⟨b, hv_reach⟩, ?_⟩; dsimp only [reachClosureAssign]
  cases b with
  | true => simp [hv_reach]
  | false =>
    have hnt : ¬ autarkyReach β ℓ (v, true) := fun ht ↦ hgood (ht.trans (by
      simpa using (autarkyReach_contrapositive β ℓ.1 v ℓ.2 false).mp hv_reach))
    simp [hnt]

/-- A vertex `v` belongs to `maxAutarkyDomain β` if and only if at least one of the two literals
`(v, true)` or `(v, false)` cannot reach its complement in the implication graph `autarkyAdj β`. -/
theorem mem_maxAutarkyDomain_iff_not_autarkyReach [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (v : V) :
    v ∈ maxAutarkyDomain β ↔
      ¬ autarkyReach β (v, true) (v, false) ∨ ¬ autarkyReach β (v, false) (v, true) := by
  rw [mem_maxAutarkyDomain_iff]
  refine ⟨fun ⟨S, z, hz, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hzv : z ⟨v, hv⟩ with _ | _
    · exact Or.inr fun hr ↦ by
        rw [← hzv] at hr; obtain ⟨_, hc⟩ := isAutarky_autarkyReach hz hv hr; simp [hzv] at hc
    · exact Or.inl fun hr ↦ by
        rw [← hzv] at hr; obtain ⟨_, hc⟩ := isAutarky_autarkyReach hz hv hr; simp [hzv] at hc
  · rcases h with hgood | hgood
    · exact ⟨_, _, isAutarky_reachClosure hgood, self_mem_reachClosureDomain β v true⟩
    · exact ⟨_, _, isAutarky_reachClosure hgood, self_mem_reachClosureDomain β v false⟩

/-- Bounded-depth implication reachability: `autarkyReachIn β k ℓ₁ ℓ₂` holds when `ℓ₂` is
reachable from `ℓ₁` in at most `k` steps of `autarkyAdj β`. -/
def autarkyReachIn [DecidableEq V] (β : PosiformTerm V → ℝ) :
    ℕ → (V × Bool) → (V × Bool) → Prop
  | 0, ℓ₁, ℓ₂ => ℓ₁ = ℓ₂
  | k + 1, ℓ₁, ℓ₂ =>
      autarkyReachIn β k ℓ₁ ℓ₂ ∨ ∃ ℓ, autarkyReachIn β k ℓ₁ ℓ ∧ autarkyAdj β ℓ ℓ₂

@[simp, grind =] lemma autarkyReachIn_zero [DecidableEq V] (β : PosiformTerm V → ℝ)
    (ℓ₁ ℓ₂ : V × Bool) : autarkyReachIn β 0 ℓ₁ ℓ₂ ↔ ℓ₁ = ℓ₂ := Iff.rfl
lemma autarkyReachIn_succ [DecidableEq V] (β : PosiformTerm V → ℝ) (k : ℕ) (ℓ₁ ℓ₂ : V × Bool) :
    autarkyReachIn β (k + 1) ℓ₁ ℓ₂ ↔
      autarkyReachIn β k ℓ₁ ℓ₂ ∨ ∃ ℓ, autarkyReachIn β k ℓ₁ ℓ ∧ autarkyAdj β ℓ ℓ₂ := Iff.rfl

private lemma autarkyReachIn_mono [DecidableEq V] {β : PosiformTerm V → ℝ}
    {m k : ℕ} (hmk : m ≤ k) {ℓ₁ ℓ₂ : V × Bool} (h : autarkyReachIn β m ℓ₁ ℓ₂) :
    autarkyReachIn β k ℓ₁ ℓ₂ := by
  induction hmk with | refl => exact h | step _ ih => exact Or.inl ih
private lemma autarkyReachIn_to_reach [DecidableEq V] {β : PosiformTerm V → ℝ}
    {k : ℕ} {ℓ₁ ℓ₂ : V × Bool} (h : autarkyReachIn β k ℓ₁ ℓ₂) : autarkyReach β ℓ₁ ℓ₂ := by
  induction k generalizing ℓ₂ with
  | zero => exact h ▸ .refl
  | succ k ih => exact h.elim ih fun ⟨_, hℓ, hadj⟩ ↦ (ih hℓ).tail hadj

/-- **Polynomial-depth completeness of implication reachability**: on a finite vertex set `V`,
reachability in `autarkyAdj β` coincides with `2 * Fintype.card V`-step bounded reachability. -/
theorem autarkyReach_iff_autarkyReachIn_card [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (ℓ₁ ℓ₂ : V × Bool) :
    autarkyReach β ℓ₁ ℓ₂ ↔ autarkyReachIn β (2 * Fintype.card V) ℓ₁ ℓ₂ := by
  refine ⟨fun hr ↦ ?_, autarkyReachIn_to_reach⟩
  let R (k : ℕ) : Finset (V × Bool) :=
    @Finset.filter _ (autarkyReachIn β k ℓ₁) (Classical.decPred _) Finset.univ
  have hmemR : ∀ k ℓ, ℓ ∈ R k ↔ autarkyReachIn β k ℓ₁ ℓ := fun k ℓ ↦ by simp [R]
  have hsub : ∀ k, R k ⊆ R (k + 1) := fun k x hx ↦
    (hmemR (k + 1) x).mpr (Or.inl ((hmemR k x).mp hx))
  have hstab : ∃ k < 2 * Fintype.card V, R k = R (k + 1) := by
    by_contra hne; push Not at hne
    have hcard : ∀ k ≤ 2 * Fintype.card V, k + 1 ≤ (R k).card := by
      intro k; induction k with
      | zero => intro _; exact Finset.card_pos.mpr ⟨ℓ₁, (hmemR 0 ℓ₁).mpr rfl⟩
      | succ k ih =>
        intro hk
        have hlt :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, hne k (by omega)⟩)
        have := ih (by omega); omega
    have hbound : (R (2 * Fintype.card V)).card ≤ 2 * Fintype.card V :=
      (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, mul_comm])
    have := hcard (2 * Fintype.card V) le_rfl; omega
  obtain ⟨k, hk, hReq⟩ := hstab
  have hmem_k : ℓ₂ ∈ R k := by
    induction hr with
    | refl => exact (hmemR k ℓ₁).mpr (autarkyReachIn_mono (Nat.zero_le k) rfl)
    | tail _ hstep ih =>
      rw [hReq]; exact (hmemR (k + 1) _).mpr (Or.inr ⟨_, (hmemR k _).mp ih, hstep⟩)
  exact autarkyReachIn_mono hk.le ((hmemR k ℓ₂).mp hmem_k)

/-- Finite-step computation of the maximal autarky domain via `2 * Fintype.card V` rounds of
implication-graph transitive closure. -/
noncomputable def computeMaxAutarkyDomain [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) : Finset V :=
  @Finset.filter V (fun v ↦
      ¬ autarkyReachIn β (2 * Fintype.card V) (v, true) (v, false) ∨
      ¬ autarkyReachIn β (2 * Fintype.card V) (v, false) (v, true))
    (Classical.decPred _) Finset.univ

lemma computeMaxAutarkyDomain_def [Fintype V] [DecidableEq V] (β : PosiformTerm V → ℝ) :
    computeMaxAutarkyDomain β =
      @Finset.filter V (fun v ↦
          ¬ autarkyReachIn β (2 * Fintype.card V) (v, true) (v, false) ∨
          ¬ autarkyReachIn β (2 * Fintype.card V) (v, false) (v, true))
        (Classical.decPred _) Finset.univ := rfl
lemma mem_computeMaxAutarkyDomain_iff [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (v : V) :
    v ∈ computeMaxAutarkyDomain β ↔
      ¬ autarkyReachIn β (2 * Fintype.card V) (v, true) (v, false) ∨
      ¬ autarkyReachIn β (2 * Fintype.card V) (v, false) (v, true) := by
  simp [computeMaxAutarkyDomain]

/-- `computeMaxAutarkyDomain β` coincides identically with `maxAutarkyDomain β`. -/
theorem computeMaxAutarkyDomain_eq_maxAutarkyDomain [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) : computeMaxAutarkyDomain β = maxAutarkyDomain β := by
  ext v
  simp only [mem_computeMaxAutarkyDomain_iff, mem_maxAutarkyDomain_iff_not_autarkyReach,
    autarkyReach_iff_autarkyReachIn_card]

/-- Single greedy step extending a partial autarky by the reachability closure of a good literal
at `v`, determined via `2 * |V|`-step bounded reachability. -/
noncomputable def greedyAutarkyStep [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (acc : Σ S : Finset V, S → Bool) (v : V) :
    Σ S : Finset V, S → Bool :=
  @ite _ (autarkyReachIn β (2 * Fintype.card V) (v, true) (v, false)) (Classical.propDecidable _)
    (@ite _ (autarkyReachIn β (2 * Fintype.card V) (v, false) (v, true)) (Classical.propDecidable _)
      acc
      ⟨acc.1 ∪ reachClosureDomain β (v, false),
        unionAssign acc.2 (reachClosureAssign β (v, false))⟩)
    ⟨acc.1 ∪ reachClosureDomain β (v, true), unionAssign acc.2 (reachClosureAssign β (v, true))⟩

/-- `|V|`-step greedy fold computing a maximal autarky domain and assignment. -/
noncomputable def greedyAutarkyFold [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) : Σ S : Finset V, S → Bool :=
  (List.ofFn (Fintype.equivFin V).symm).foldl (greedyAutarkyStep β)
    ⟨∅, fun v ↦ False.elim (Finset.notMem_empty v.1 v.2)⟩

private lemma greedyAutarkyFold_spec [Fintype V] [DecidableEq V] (β : PosiformTerm V → ℝ) :
    IsAutarky β (greedyAutarkyFold β).1 (greedyAutarkyFold β).2 ∧
      (greedyAutarkyFold β).1 = maxAutarkyDomain β := by
  have hstep : ∀ (acc : Σ S : Finset V, S → Bool) (v : V), IsAutarky β acc.1 acc.2 →
      IsAutarky β (greedyAutarkyStep β acc v).1 (greedyAutarkyStep β acc v).2 ∧
        acc.1 ⊆ (greedyAutarkyStep β acc v).1 ∧
        (v ∈ computeMaxAutarkyDomain β → v ∈ (greedyAutarkyStep β acc v).1) := fun acc v hacc ↦ by
    have hgood : ∀ b : Bool, ¬ autarkyReachIn β (2 * Fintype.card V) (v, b) (v, !b) →
        let nxt : Σ S : Finset V, S → Bool :=
          ⟨acc.1 ∪ reachClosureDomain β (v, b), unionAssign acc.2 (reachClosureAssign β (v, b))⟩
        IsAutarky β nxt.1 nxt.2 ∧ acc.1 ⊆ nxt.1 ∧ (v ∈ computeMaxAutarkyDomain β → v ∈ nxt.1) :=
      fun b hnb ↦ ⟨hacc.union (isAutarky_reachClosure
          (by rwa [autarkyReach_iff_autarkyReachIn_card])),
        Finset.subset_union_left,
        fun _ ↦ Finset.mem_union_right _ (self_mem_reachClosureDomain _ _ _)⟩
    by_cases ht : autarkyReachIn β (2 * Fintype.card V) (v, true) (v, false)
    · by_cases hf : autarkyReachIn β (2 * Fintype.card V) (v, false) (v, true)
      · rw [show greedyAutarkyStep β acc v = acc by simp [greedyAutarkyStep, ht, hf]]
        refine ⟨hacc, Finset.Subset.rfl, fun hv ↦ ?_⟩
        rw [mem_computeMaxAutarkyDomain_iff] at hv
        exact absurd hv (not_or.mpr ⟨not_not.mpr ht, not_not.mpr hf⟩)
      · rw [show greedyAutarkyStep β acc v = ⟨acc.1 ∪ reachClosureDomain β (v, false),
            unionAssign acc.2 (reachClosureAssign β (v, false))⟩ by
          simp [greedyAutarkyStep, ht, hf]]
        exact hgood false hf
    · rw [show greedyAutarkyStep β acc v = ⟨acc.1 ∪ reachClosureDomain β (v, true),
          unionAssign acc.2 (reachClosureAssign β (v, true))⟩ by simp [greedyAutarkyStep, ht]]
      exact hgood true ht
  have hfold : ∀ (l : List V) (acc : Σ S : Finset V, S → Bool), IsAutarky β acc.1 acc.2 →
      IsAutarky β (l.foldl (greedyAutarkyStep β) acc).1 (l.foldl (greedyAutarkyStep β) acc).2 ∧
        acc.1 ⊆ (l.foldl (greedyAutarkyStep β) acc).1 ∧
        ∀ v ∈ l, v ∈ computeMaxAutarkyDomain β → v ∈ (l.foldl (greedyAutarkyStep β) acc).1 := by
    intro l; induction l with
    | nil => intro acc h; exact ⟨h, Finset.Subset.rfl, fun _ hv ↦ by simp at hv⟩
    | cons u l ih =>
      intro acc h; obtain ⟨hs1, hs2, hs3⟩ := hstep acc u h; obtain ⟨hf1, hf2, hf3⟩ := ih _ hs1
      refine ⟨hf1, hs2.trans hf2, fun v hv hdom ↦
        (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hf2 (hs3 (h ▸ hdom))) fun hv ↦ hf3 v hv hdom⟩
  obtain ⟨ha, _, hmem⟩ := hfold (List.ofFn (Fintype.equivFin V).symm)
    ⟨∅, fun v ↦ False.elim (Finset.notMem_empty v.1 v.2)⟩ (isAutarky_empty β _)
  refine ⟨ha, Finset.Subset.antisymm (subset_maxAutarkyDomain_of_isAutarky ha) fun v hv ↦ ?_⟩
  rw [← computeMaxAutarkyDomain_eq_maxAutarkyDomain] at hv
  exact hmem v (List.mem_ofFn.mpr
    ⟨Fintype.equivFin V v, (Fintype.equivFin V).symm_apply_apply v⟩) hv

/-- The domain computed by `greedyAutarkyFold β` equals `maxAutarkyDomain β`. -/
theorem greedyAutarkyFold_domain_eq [Fintype V] [DecidableEq V] (β : PosiformTerm V → ℝ) :
    (greedyAutarkyFold β).1 = maxAutarkyDomain β := (greedyAutarkyFold_spec β).2

/-- Explicit `|V|`-step greedy construction of a maximal autarky assignment on
`maxAutarkyDomain β`, formed by folding `unionAssign` over reachability closures of good literals
using `2 * |V|`-step bounded reachability. -/
noncomputable def computeMaxAutarky [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) : maxAutarkyDomain β → Bool :=
  fun v ↦ (greedyAutarkyFold β).2 ⟨v.1, (greedyAutarkyFold_domain_eq β).symm ▸ v.2⟩

/-- The assignment constructed by `computeMaxAutarky β` is an autarky of `β` on
`maxAutarkyDomain β`. -/
theorem isAutarky_computeMaxAutarky [Fintype V] [DecidableEq V] (β : PosiformTerm V → ℝ) :
    IsAutarky β (maxAutarkyDomain β) (computeMaxAutarky β) := by
  have h := (greedyAutarkyFold_spec β).1; have hdom := greedyAutarkyFold_domain_eq β
  intro y; rcases h y with h0 | hdisj | ⟨p, hp, hpS, hne⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl fun p hp hm ↦ hdisj p hp (hdom ▸ hm))
  · exact Or.inr (Or.inr ⟨p, hp, hdom ▸ hpS, by simpa [computeMaxAutarky] using hne⟩)

end ImplicationAutarky

/-! ### Strongly-polynomial Edmonds–Karp step bound on `TauCeti.BoundedFlow` -/

section EdmondsKarpBound

variable {V : Type*} {Q : V → V → Type*} {K : Type*}
  [Fintype V] [∀ v w, Fintype (Q v w)] [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

private noncomputable def ekDistPairs {lo hi : TauCeti.Assignment Q K} {s t : V}
    (f : TauCeti.BoundedFlow lo hi s t) : Finset (V × Fin (Fintype.card V)) := by
  classical
  exact Finset.univ.filter fun x ↦
    TauCeti.positiveEDist (TauCeti.residualCapacity lo hi f.toFun) s x.1 ≤ x.2
private noncomputable def ekAdmArrows {lo hi : TauCeti.Assignment Q K} {s t : V}
    (f : TauCeti.BoundedFlow lo hi s t) : Finset (Σ x y, TauCeti.ResidualHom Q x y) := by
  classical
  exact Finset.univ.filter fun a ↦ 0 < TauCeti.residualCapacity lo hi f.toFun a.2.2 ∧
    TauCeti.positiveEDist (TauCeti.residualCapacity lo hi f.toFun) s a.2.1 =
      TauCeti.positiveEDist (TauCeti.residualCapacity lo hi f.toFun) s a.1 + 1
private noncomputable def ekPotential {lo hi : TauCeti.Assignment Q K} {s t : V}
    (f : TauCeti.BoundedFlow lo hi s t) : ℕ :=
  (ekDistPairs f).card * (Fintype.card (Σ x y, TauCeti.ResidualHom Q x y) + 1) +
    (ekAdmArrows f).card

omit [IsOrderedAddMonoid K] in
private lemma ekPotential_le {lo hi : TauCeti.Assignment Q K} {s t : V}
    (f : TauCeti.BoundedFlow lo hi s t) :
    ekPotential f ≤
      (Fintype.card V ^ 2 + 1) * (Fintype.card (Σ x y, TauCeti.ResidualHom Q x y) + 1) := by
  have hd : (ekDistPairs f).card ≤ Fintype.card V ^ 2 :=
    (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, sq])
  have ha : (ekAdmArrows f).card ≤ Fintype.card (Σ x y, TauCeti.ResidualHom Q x y) :=
    Finset.card_le_univ _
  have := Nat.mul_le_mul_right (Fintype.card (Σ x y, TauCeti.ResidualHom Q x y) + 1) hd
  dsimp only [ekPotential]; nlinarith

private lemma ekPotential_lt {lo hi : TauCeti.Assignment Q K} {s t : V}
    {f g : TauCeti.BoundedFlow lo hi s t} (h : f.ShortestAugmentationStep g) :
    ekPotential g < ekPotential f := by
  classical
  set N := Fintype.card (Σ x y, TauCeti.ResidualHom Q x y)
  by_cases heq : TauCeti.positiveEDist (TauCeti.residualCapacity lo hi g.toFun) s =
      TauCeti.positiveEDist (TauCeti.residualCapacity lo hi f.toFun) s
  · have hdist : ekDistPairs g = ekDistPairs f := by simp only [ekDistPairs, heq]
    have hadm : (ekAdmArrows g).card < (ekAdmArrows f).card := by
      obtain ⟨p, hne, hpos, hlen, hg⟩ := TauCeti.BoundedFlow.shortestAugmentationStep_def.mp h
      have hlt {a : Σ x y, TauCeti.ResidualHom Q x y} (ha : a ∈ p.arrows) :=
        TauCeti.positiveEDist_lt_of_mem_arrows hpos hlen ha
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun a ha ↦ ?_).2 ?_)
      · simp only [ekAdmArrows, Finset.mem_filter, Finset.mem_univ, true_and, heq] at ha ⊢
        refine ⟨ha.1.trans_le ?_, ha.2⟩
        have hswap : (⟨a.2.1, a.1, a.2.2.swap⟩ : Σ x y, TauCeti.ResidualHom Q x y) ∉ p.arrows := by
          intro hmem; have hlt' := hlt hmem; rw [ha.2] at hlt'; exact hlt'.not_ge le_self_add
        rw [hg, TauCeti.residualCapacity_residualUpdate,
          TauCeti.walkAssignment_eq_zero_of_notMem p _ hswap, add_zero, sub_le_self_iff]
        exact TauCeti.walkAssignment_nonneg p (TauCeti.ArrowWalk.lt_bottleneck_iff.2 hpos).le _ _ _
      · obtain ⟨a, ha, hδ⟩ := TauCeti.ArrowWalk.exists_mem_bottleneck_eq
          (c := TauCeti.residualCapacity lo hi f.toFun) (hne := hne)
        have hswap : (⟨a.2.1, a.1, a.2.2.swap⟩ : Σ x y, TauCeti.ResidualHom Q x y) ∉ p.arrows :=
          fun hmem ↦ (hlt ha).not_gt (hlt hmem)
        have hp := TauCeti.ArrowWalk.isPath_of_length_eq_positiveEDist hpos hlen
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos a ha,
          TauCeti.positiveEDist_eq_add_one_of_mem_arrows hpos hlen ha⟩, ?_⟩
        simp only [ekAdmArrows, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro hcap
        rw [hg, TauCeti.residualCapacity_residualUpdate,
          TauCeti.walkAssignment_eq_of_mem hp.nodup_arrows _ ha,
          TauCeti.walkAssignment_eq_zero_of_notMem p _ hswap, hδ, sub_self, add_zero] at hcap
        exact absurd hcap (lt_irrefl 0)
    dsimp only [ekPotential]; rw [hdist]; exact Nat.add_lt_add_left hadm _
  · have hsub : ekDistPairs g ⊆ ekDistPairs f := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h.positiveEDist_le x.1).trans
        (Finset.mem_filter.mp hx).2⟩
    obtain ⟨v, hv⟩ := Function.ne_iff.1 heq
    have hlt := (h.positiveEDist_le v).lt_of_ne' hv
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hlt.ne_top
    have hkcard : k < Fintype.card V := by
      exact_mod_cast hk ▸ TauCeti.positiveEDist_lt_card
        (TauCeti.positiveEDist_ne_top_iff.1 hlt.ne_top)
    have hdist_lt : (ekDistPairs g).card < (ekDistPairs f).card :=
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨(v, ⟨k, hkcard⟩),
        by simp [ekDistPairs, hk], by simpa [ekDistPairs, ← hk] using hlt⟩)
    have hag : (ekAdmArrows g).card ≤ N := Finset.card_le_univ _
    have := Nat.mul_le_mul_right (N + 1) hdist_lt
    dsimp only [ekPotential]; nlinarith

/-- **Strongly-polynomial Edmonds–Karp step bound**: starting from any bounded `s`–`t` assignment
`f`, a sequence of at most `(|V|^2 + 1) * (|E_res| + 1)` shortest-path augmentations reaches a
maximum assignment, completely independently of the real- or group-valued capacities. -/
theorem exists_shortestAugmentation_chain_le {lo hi : TauCeti.Assignment Q K} {s t : V}
    (f : TauCeti.BoundedFlow lo hi s t) :
    ∃ (k : ℕ) (g : TauCeti.BoundedFlow lo hi s t),
      IterStep TauCeti.BoundedFlow.ShortestAugmentationStep k f g ∧ g.IsMaximum ∧
      k ≤ (Fintype.card V ^ 2 + 1) * (Fintype.card (Σ x y, TauCeti.ResidualHom Q x y) + 1) := by
  suffices hmain : ∀ n : ℕ, ∀ f : TauCeti.BoundedFlow lo hi s t, ekPotential f ≤ n →
      ∃ (k : ℕ) (g : TauCeti.BoundedFlow lo hi s t),
        IterStep TauCeti.BoundedFlow.ShortestAugmentationStep k f g ∧ g.IsMaximum ∧ k ≤ n by
    obtain ⟨k, g, hchain, hmax, hk⟩ := hmain (ekPotential f) f le_rfl
    exact ⟨k, g, hchain, hmax, hk.trans (ekPotential_le f)⟩
  intro n; induction n with
  | zero =>
    intro f h0; refine ⟨0, f, rfl, ?_, le_rfl⟩
    rw [TauCeti.BoundedFlow.isMaximum_iff_forall_not_shortestAugmentationStep]
    intro g hfg; have := ekPotential_lt hfg; omega
  | succ n ih =>
    intro f hle
    by_cases hmax : f.IsMaximum
    · exact ⟨0, f, rfl, hmax, Nat.zero_le _⟩
    · obtain ⟨g, hfg⟩ := not_forall_not.1 <|
        (TauCeti.BoundedFlow.isMaximum_iff_forall_not_shortestAugmentationStep f).not.1 hmax
      obtain ⟨k, g', hchain, hg'max, hkle⟩ :=
        ih g (Nat.lt_succ_iff.mp ((ekPotential_lt hfg).trans_le hle))
      exact ⟨k + 1, g', ⟨g, hfg, hchain⟩, hg'max, Nat.succ_le_succ hkle⟩

end EdmondsKarpBound

/-! ### Boros–Hammer implication network and roof-dual-optimal posiforms -/

section ImplicationNetwork

variable {V : Type*}

/-- Vertex type of the `(2 |V| + 2)`-vertex Boros–Hammer implication network: source (`inl false`),
sink (`inl true`), and literal nodes (`inr (v, b)`). -/
abbrev ImplicationVertex (V : Type*) := Bool ⊕ (V × Bool)

/-- Source vertex `s` of the implication network. -/
def implSource : ImplicationVertex V := Sum.inl false
/-- Sink vertex `t` of the implication network. -/
def implSink : ImplicationVertex V := Sum.inl true
/-- Literal vertex `(v, b)` of the implication network. -/
def implLit (v : V) (b : Bool) : ImplicationVertex V := Sum.inr (v, b)

/-- Complement involution on vertices of the implication network, swapping source with sink and
each literal `(v, b)` with `(v, !b)`. -/
def implNeg : ImplicationVertex V → ImplicationVertex V
  | Sum.inl b => Sum.inl (!b)
  | Sum.inr (v, b) => Sum.inr (v, !b)

@[simp, grind =] lemma implNeg_source : implNeg (implSource (V := V)) = implSink := rfl
@[simp, grind =] lemma implNeg_sink : implNeg (implSink (V := V)) = implSource := rfl
@[simp, grind =] lemma implNeg_lit (v : V) (b : Bool) :
    implNeg (implLit v b) = implLit v (!b) := rfl

/-- The source and sink of the implication network are distinct. -/
theorem implSource_ne_implSink : (implSource (V := V)) ≠ implSink := by simp [implSource, implSink]

/-- `implNeg` is an involution on `ImplicationVertex V`. -/
theorem implNeg_involutive : Function.Involutive (implNeg (V := V))
  | Sum.inl b => by simp [implNeg]
  | Sum.inr (v, b) => by simp [implNeg]

private def implNegEquiv : ImplicationVertex V ≃ ImplicationVertex V :=
  ⟨implNeg, implNeg, implNeg_involutive, implNeg_involutive⟩
private def boolNotEquiv : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
private lemma sum_unit (g : Unit → ℝ) : ∑ e : Unit, g e = g () := by simp

/-- Adjusted linear coefficient `c {v} + (1 / 2) ∑_{w ≠ v} min (c {v, w}) 0` used in constructing
the canonical symmetric initial posiform of `c`. -/
noncomputable def canonicalInitLinear [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (v : V) : ℝ :=
  c (QuadIndex.single v) +
    (∑ w : V, if h : v = w then (0 : ℝ) else min (c (QuadIndex.pair h)) 0) / 2

lemma canonicalInitLinear_def [Fintype V] [DecidableEq V] (c : QuadIndex V → ℝ) (v : V) :
    canonicalInitLinear c v =
      c (QuadIndex.single v) +
        (∑ w : V, if h : v = w then (0 : ℝ) else min (c (QuadIndex.pair h)) 0) / 2 := rfl

/-- Canonical symmetric initial posiform `β₀ ∈ P_2(c)` built directly from `c`: positive pair
weights `c {u, v} ≥ 0` populate `(u, true), (v, true)` while negative pair weights `c {u, v} < 0`
split symmetrically between `(u, true), (v, false)` and `(u, false), (v, true)`. -/
noncomputable def canonicalInitPosiform [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (y : PosiformTerm V) : ℝ :=
  if y.1.card = 0 then c QuadIndex.empty + ∑ v : V, min (canonicalInitLinear c v) 0
  else if y.1.card = 1 then
    if (y.1.filter fun p ↦ p.2 = true).card = 1 then
      ∑ v ∈ y.1.image Prod.fst, max (canonicalInitLinear c v) 0
    else ∑ v ∈ y.1.image Prod.fst, max (-canonicalInitLinear c v) 0
  else
    let S : QuadIndex V := ⟨y.1.image Prod.fst, Finset.card_image_le.trans y.2.1⟩
    if (y.1.filter fun p ↦ p.2 = true).card = 2 then max (c S) 0
    else if (y.1.filter fun p ↦ p.2 = true).card = 1 then max (-c S) 0 / 2
    else 0

@[simp] lemma canonicalInitPosiform_empty [Fintype V] [DecidableEq V] (c : QuadIndex V → ℝ) :
    canonicalInitPosiform c PosiformTerm.empty =
      c QuadIndex.empty + ∑ v : V, min (canonicalInitLinear c v) 0 := by
  simp [canonicalInitPosiform]
@[simp] lemma canonicalInitPosiform_single_true [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (v : V) :
    canonicalInitPosiform c (PosiformTerm.single v true) = max (canonicalInitLinear c v) 0 := by
  simp [canonicalInitPosiform, Finset.filter_singleton]
@[simp] lemma canonicalInitPosiform_single_false [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (v : V) :
    canonicalInitPosiform c (PosiformTerm.single v false) = max (-canonicalInitLinear c v) 0 := by
  simp [canonicalInitPosiform, Finset.filter_singleton]

private lemma card_pair_lit [DecidableEq V] {u v : V} (h : u ≠ v) (a b : Bool) :
    (PosiformTerm.pair h a b).1.card = 2 := Finset.card_pair fun hp ↦ h (congrArg Prod.fst hp)
private lemma filter_true_card_pair [DecidableEq V] {u v : V} (h : u ≠ v) (a b : Bool) :
    ((PosiformTerm.pair h a b).1.filter fun p ↦ p.2 = true).card =
      (if a then 1 else 0) + (if b then 1 else 0) := by
  have hne : (u, a) ≠ (v, b) := fun hp ↦ h (congrArg Prod.fst hp)
  rw [PosiformTerm.val_pair, Finset.filter_insert, Finset.filter_singleton]
  cases a <;> cases b <;> simp [hne]
private lemma image_fst_pair [DecidableEq V] {u v : V} (h : u ≠ v) (a b : Bool) :
    (⟨(PosiformTerm.pair h a b).1.image Prod.fst,
      Finset.card_image_le.trans (PosiformTerm.pair h a b).2.1⟩ : QuadIndex V) =
      QuadIndex.pair h := Subtype.ext (by simp [Finset.image_insert])

@[simp] lemma canonicalInitPosiform_pair_true_true [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) {u v : V} (h : u ≠ v) :
    canonicalInitPosiform c (PosiformTerm.pair h true true) = max (c (QuadIndex.pair h)) 0 := by
  simp only [canonicalInitPosiform, card_pair_lit h, filter_true_card_pair h, image_fst_pair h,
    ↓reduceIte, Nat.reduceAdd, (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1)]
@[simp] lemma canonicalInitPosiform_pair_false_false [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) {u v : V} (h : u ≠ v) :
    canonicalInitPosiform c (PosiformTerm.pair h false false) = 0 := by
  simp only [canonicalInitPosiform, card_pair_lit h, filter_true_card_pair h,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, (by decide : (2 : ℕ) ≠ 0),
    (by decide : (2 : ℕ) ≠ 1), (by decide : (0 : ℕ) ≠ 2), (by decide : (0 : ℕ) ≠ 1)]
@[simp] lemma canonicalInitPosiform_pair_true_false [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) {u v : V} (h : u ≠ v) :
    canonicalInitPosiform c (PosiformTerm.pair h true false) =
      max (-c (QuadIndex.pair h)) 0 / 2 := by
  simp only [canonicalInitPosiform, card_pair_lit h, filter_true_card_pair h, image_fst_pair h,
    Bool.false_eq_true, ↓reduceIte, Nat.add_zero, (by decide : (2 : ℕ) ≠ 0),
    (by decide : (2 : ℕ) ≠ 1), (by decide : (1 : ℕ) ≠ 2)]
@[simp] lemma canonicalInitPosiform_pair_false_true [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) {u v : V} (h : u ≠ v) :
    canonicalInitPosiform c (PosiformTerm.pair h false true) =
      max (-c (QuadIndex.pair h)) 0 / 2 := by
  rw [PosiformTerm.pair_comm h false true, canonicalInitPosiform_pair_true_false,
    QuadIndex.pair_comm h.symm]

/-- All non-constant coefficients of `canonicalInitPosiform c` are nonnegative. -/
theorem isPosiformNonneg_canonicalInitPosiform [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) : IsPosiformNonneg (canonicalInitPosiform c) := by
  intro y hy
  rcases PosiformTerm.eq_empty_or_single_or_pair y with rfl | ⟨v, b, rfl⟩ | ⟨u, v, huv, a, b, rfl⟩
  · exact absurd rfl hy
  · cases b <;> simp
  · cases a <;> cases b <;> simp [div_nonneg]

private lemma sum_offDiag_eq_two_mul_card_two [Fintype V] [DecidableEq V]
    (g : {S : Finset V // S.card = 2} → ℝ) :
    (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else g ⟨{u, v}, Finset.card_pair h⟩) =
      2 * ∑ S : {S : Finset V // S.card = 2}, g S := by
  let c : QuadIndex V → ℝ := fun S ↦ if h : S.1.card = 2 then g ⟨S.1, h⟩ else 0
  have hq := evalQuadForm_eq_quboObj c (fun _ ↦ 1)
  rw [evalQuadForm_eq_split, quboObj_eq_sum] at hq
  have h0 : c QuadIndex.empty = 0 := by simp [c]
  have h1 : ∑ v : V, c (QuadIndex.single v) * (1 : ℝ) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by simp [c]
  have h2 : ∑ S : {S : Finset V // S.card = 2}, c ⟨S.1, S.2.le⟩ * ∏ _ ∈ S.1, (1 : ℝ) =
      ∑ S, g S := Finset.sum_congr rfl fun S _ ↦ by simp [c, S.2]
  have hmat : (∑ u : V, ∑ v : V, quadToMatrix c u v * (1 : ℝ) * 1) =
      (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else g ⟨{u, v}, Finset.card_pair h⟩) / 2 := by
    simp_rw [Finset.sum_div, quadToMatrix_apply, mul_one]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : u = v <;> simp [h, c]
  rw [h0, h1, h2, hmat] at hq; linarith

/-- `canonicalInitPosiform c` evaluates identically to `evalQuadForm c` on all real vectors `x`. -/
theorem evalPosiform_canonicalInitPosiform [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) (x : V → ℝ) :
    evalPosiform (canonicalInitPosiform c) x = evalQuadForm c x := by
  rw [evalPosiform_eq_split_pair, evalQuadForm_eq_split]
  let M (u v : V) : ℝ := if h : u = v then 0 else min (c (QuadIndex.pair h)) 0
  have h1 : (∑ v : V, min (canonicalInitLinear c v) 0) +
      ∑ v : V, (canonicalInitPosiform c (PosiformTerm.single v false) * (1 - x v) +
        canonicalInitPosiform c (PosiformTerm.single v true) * x v) =
      ∑ v : V, canonicalInitLinear c v * x v := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [canonicalInitPosiform_single_false, canonicalInitPosiform_single_true]
    rcases le_total (canonicalInitLinear c v) 0 with ha | ha
    · rw [min_eq_left ha, max_eq_left (by linarith), max_eq_right ha]; ring
    · rw [min_eq_right ha, max_eq_right (by linarith), max_eq_left ha]; ring
  have h1split : (∑ v : V, canonicalInitLinear c v * x v) =
      (∑ v : V, c (QuadIndex.single v) * x v) + (∑ u, ∑ v, M u v * x u) / 2 := by
    simp only [canonicalInitLinear_def, add_mul, Finset.sum_add_distrib, ← Finset.sum_div,
      div_mul_eq_mul_div, Finset.sum_mul, M]
  have hpair_symm : (∑ u, ∑ v, M u v * x u) = ∑ u, ∑ v, M u v * x v := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : u = v
    · subst h; simp [M]
    · simp only [M, h, Ne.symm h, ↓reduceDIte]; rw [QuadIndex.pair_comm (Ne.symm h)]
  have h2 : (∑ u, ∑ v, M u v * x u) / 2 +
      (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
        canonicalInitPosiform c (PosiformTerm.pair h false false) * (1 - x u) * (1 - x v) +
        canonicalInitPosiform c (PosiformTerm.pair h false true) * (1 - x u) * x v +
        canonicalInitPosiform c (PosiformTerm.pair h true false) * x u * (1 - x v) +
        canonicalInitPosiform c (PosiformTerm.pair h true true) * x u * x v) / 2 =
      (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else c (QuadIndex.pair h) * x u * x v) / 2 := by
    have havg : (∑ u, ∑ v, M u v * x u) = ∑ u, ∑ v, (M u v * x u + M u v * x v) / 2 := by
      have hdup := congrArg (· / 2) (congrArg ((∑ u, ∑ v, M u v * x u) + ·) hpair_symm)
      rw [show ∀ a : ℝ, (a + a) / 2 = a from fun _ ↦ by ring,
        ← Finset.sum_add_distrib, Finset.sum_div] at hdup
      rw [hdup]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_add_distrib, Finset.sum_div]
    rw [havg, ← add_div, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : u = v
    · simp [M, h]
    · simp only [M, h, ↓reduceDIte, canonicalInitPosiform_pair_false_false,
        canonicalInitPosiform_pair_false_true, canonicalInitPosiform_pair_true_false,
        canonicalInitPosiform_pair_true_true]
      rcases le_total (c (QuadIndex.pair h)) 0 with ha | ha
      · rw [min_eq_left ha, max_eq_left (by linarith), max_eq_right ha]; ring
      · rw [min_eq_right ha, max_eq_right (by linarith), max_eq_left ha]; ring
  have h2_eq : (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
      c (QuadIndex.pair h) * x u * x v) =
      2 * ∑ S : {S : Finset V // S.card = 2}, c ⟨S.1, S.2.le⟩ * ∏ v ∈ S.1, x v := by
    rw [← sum_offDiag_eq_two_mul_card_two]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : u = v
      · simp [h]
      · simp only [h, ↓reduceDIte, Finset.prod_pair h]; rw [← mul_assoc]; rfl
  rw [canonicalInitPosiform_empty]; linarith

/-- `canonicalInitPosiform c` is a valid quadratic posiform representation of `c`. -/
theorem isPosiformRep_canonicalInitPosiform [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) : IsPosiformRep c (canonicalInitPosiform c) :=
  ⟨isPosiformNonneg_canonicalInitPosiform c, fun x _ ↦ evalPosiform_canonicalInitPosiform c x⟩

/-- Capacities of the Boros–Hammer implication network on `ImplicationVertex V` induced by a
quadratic posiform `β₀`: source-to-literal arcs carry unary weights, literal-to-sink arcs carry
their complements, and literal-to-literal arcs `(u, a) → (v, b)` carry `β₀ (pair h (!a) b)`. -/
def implicationCap [DecidableEq V] (β₀ : PosiformTerm V → ℝ) :
    TauCeti.Assignment (fun _ _ : ImplicationVertex V ↦ Unit) ℝ :=
  fun p q _ ↦ match p, q with
    | Sum.inl false, Sum.inr (v, b) => β₀ (PosiformTerm.single v b)
    | Sum.inr (v, b), Sum.inl true => β₀ (PosiformTerm.single v (!b))
    | Sum.inr (u, a), Sum.inr (v, b) => if h : u = v then 0 else β₀ (PosiformTerm.pair h (!a) b)
    | _, _ => 0

@[simp] lemma implicationCap_source_lit [DecidableEq V] (β₀ : PosiformTerm V → ℝ)
    (v : V) (b : Bool) :
    implicationCap β₀ (x := implSource) (y := implLit v b) () = β₀ (PosiformTerm.single v b) := rfl
@[simp] lemma implicationCap_lit_sink [DecidableEq V] (β₀ : PosiformTerm V → ℝ) (v : V) (b : Bool) :
    implicationCap β₀ (x := implLit v b) (y := implSink) () = β₀ (PosiformTerm.single v (!b)) := rfl
@[simp] lemma implicationCap_lit_lit [DecidableEq V] (β₀ : PosiformTerm V → ℝ)
    (u v : V) (a b : Bool) :
    implicationCap β₀ (x := implLit u a) (y := implLit v b) () =
      if h : u = v then 0 else β₀ (PosiformTerm.pair h (!a) b) := rfl

/-- When `β₀` has nonnegative non-constant coefficients, `implicationCap β₀` is nonnegative. -/
theorem implicationCap_nonneg [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (hβ₀ : IsPosiformNonneg β₀) : 0 ≤ implicationCap β₀ := by
  intro p q _
  rcases p with (_ | _) | ⟨u, a⟩ <;> rcases q with (_ | _) | ⟨v, b⟩ <;>
    simp only [implicationCap, Pi.zero_apply, le_refl]
  · exact hβ₀ _ (PosiformTerm.single_ne_empty v b)
  · exact hβ₀ _ (PosiformTerm.single_ne_empty u (!a))
  · by_cases h : u = v
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact hβ₀ _ (PosiformTerm.pair_ne_empty h (!a) b)

/-- `implicationCap β₀` is invariant under reversing arcs and negating both endpoints. -/
theorem implicationCap_symm [DecidableEq V] (β₀ : PosiformTerm V → ℝ)
    (p q : ImplicationVertex V) :
    implicationCap β₀ (x := implNeg q) (y := implNeg p) () =
      implicationCap β₀ (x := p) (y := q) () := by
  rcases p with (_ | _) | ⟨u, a⟩ <;> rcases q with (_ | _) | ⟨v, b⟩ <;> try rfl
  · cases b <;> rfl
  · dsimp only [implNeg, implicationCap]
    by_cases h : u = v
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceDIte, Bool.not_not]
      rw [PosiformTerm.pair_comm (Ne.symm h) b (!a)]

/-- Predicate asserting that a flow in the implication network is symmetric under complement
reversal: `f (implNeg q → implNeg p) = f (p → q)` on every arc. -/
def IsSymmetricFlow [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) : Prop :=
  ∀ p q : ImplicationVertex V,
    f.toFun (x := implNeg q) (y := implNeg p) () = f.toFun (x := p) (y := q) ()

lemma isSymmetricFlow_def [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) :
    IsSymmetricFlow f = (∀ p q : ImplicationVertex V,
      f.toFun (x := implNeg q) (y := implNeg p) () = f.toFun (x := p) (y := q) ()) := rfl
lemma isSymmetricFlow_iff [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) :
    IsSymmetricFlow f ↔ ∀ p q : ImplicationVertex V,
      f.toFun (x := implNeg q) (y := implNeg p) () = f.toFun (x := p) (y := q) () := Iff.rfl

private lemma IsSymmetricFlow.lit_neg_left [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : IsSymmetricFlow f)
    (u v : V) (a b : Bool) :
    f.toFun (x := implLit v (!b)) (y := implLit u a) () =
      f.toFun (x := implLit u (!a)) (y := implLit v b) () := by
  cases a with | false => exact hf (implLit u true) (implLit v b)
               | true => exact hf (implLit u false) (implLit v b)
private lemma IsSymmetricFlow.lit_neg_right [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : IsSymmetricFlow f)
    (u v : V) (a b : Bool) :
    f.toFun (x := implLit u a) (y := implLit v (!b)) () =
      f.toFun (x := implLit v b) (y := implLit u (!a)) () := by
  cases a with | false => exact hf (implLit v b) (implLit u true)
               | true => exact hf (implLit v b) (implLit u false)
private lemma excessAt_avg_revFlow [Fintype V]
    (f : TauCeti.Assignment (fun _ _ : ImplicationVertex V ↦ Unit) ℝ) (p : ImplicationVertex V) :
    TauCeti.excessAt (fun x y (_ : Unit) ↦ (f (x := x) (y := y) () +
      f (x := implNeg y) (y := implNeg x) ()) / 2) p =
      (TauCeti.excessAt f p - TauCeti.excessAt f (implNeg p)) / 2 := by
  simp only [TauCeti.excessAt_def, sum_unit, ← Finset.sum_div, Finset.sum_add_distrib]
  have h1 := Equiv.sum_comp implNegEquiv (fun w ↦ f (x := implNeg p) (y := w) ())
  have h2 := Equiv.sum_comp implNegEquiv (fun w ↦ f (x := w) (y := implNeg p) ())
  dsimp only [implNegEquiv, Equiv.coe_fn_mk] at h1 h2; rw [h1, h2]; ring

/-- Symmetrize an ordinary flow `f` in the implication network by averaging `f` with its
complement-reversed flow. -/
noncomputable def symmetrizeFlow [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) :
    TauCeti.Flow (implicationCap β₀) implSource implSink where
  toFun p q _ := (f.toFun (x := p) (y := q) () + f.toFun (x := implNeg q) (y := implNeg p) ()) / 2
  mem_Icc := ⟨fun p q _ ↦ by
      have := f.nonneg (x := p) (y := q) (); have := f.nonneg (x := implNeg q) (y := implNeg p) ()
      simp only [Pi.zero_apply]; linarith,
    fun p q _ ↦ by
      have := f.le_upper (x := p) (y := q) ()
      have h2 := f.le_upper (x := implNeg q) (y := implNeg p) ()
      rw [implicationCap_symm] at h2; linarith⟩
  conserve p hps hpt := by
    rw [excessAt_avg_revFlow, f.conserve p hps hpt, f.conserve (implNeg p)
      (fun h ↦ hpt (by simpa [implNeg_involutive p] using congrArg implNeg h))
      (fun h ↦ hps (by simpa [implNeg_involutive p] using congrArg implNeg h))]; ring
  excessAt_sink_nonneg := by
    rw [excessAt_avg_revFlow, implNeg_sink, f.excessAt_source, ← TauCeti.BoundedFlow.val_def]
    linarith [f.val_nonneg]

/-- Symmetrizing a flow preserves its value. -/
@[simp] theorem val_symmetrizeFlow [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) :
    (symmetrizeFlow f).val = f.val := by
  rw [TauCeti.BoundedFlow.val_def, symmetrizeFlow, excessAt_avg_revFlow, implNeg_sink,
    f.excessAt_source, ← TauCeti.BoundedFlow.val_def]; ring

/-- `symmetrizeFlow f` is always symmetric under complement reversal. -/
theorem isSymmetricFlow_symmetrizeFlow [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) :
    IsSymmetricFlow (symmetrizeFlow f) := fun p q ↦ by
  dsimp only [symmetrizeFlow]; rw [implNeg_involutive p, implNeg_involutive q, add_comm]

/-- Symmetrizing a maximum flow yields a maximum flow. -/
theorem isMaximum_symmetrizeFlow [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : f.IsMaximum) :
    (symmetrizeFlow f).IsMaximum := by
  rw [TauCeti.Flow.isMaximum_iff] at hf ⊢; intro g; rw [val_symmetrizeFlow]; exact hf g

/-- Residual quadratic posiform `β_f` extracted from a flow `f` in the implication network of `β₀`.
When `f` is symmetric, its constant term increases by `f.val / 2`, unary coefficients become
`β₀ (single v b) - f (s → (v, b))`, and pairwise coefficients become
`β₀ (pair h a b) - f ((u, !a) → (v, b)) + f ((v, b) → (u, !a))`. -/
noncomputable def posiformOfSymFlow [Fintype V] [DecidableEq V] (β₀ : PosiformTerm V → ℝ)
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) (y : PosiformTerm V) : ℝ :=
  if y.1.card = 0 then β₀ PosiformTerm.empty + f.val / 2
  else if y.1.card = 1 then
    β₀ y - ∑ p ∈ y.1, f.toFun (x := implSource) (y := implLit p.1 p.2) ()
  else
    β₀ y -
      (∑ p ∈ y.1, ∑ q ∈ y.1, if p = q then (0 : ℝ) else
        f.toFun (x := implLit p.1 (!p.2)) (y := implLit q.1 q.2) ()) / 2 +
      (∑ p ∈ y.1, ∑ q ∈ y.1, if p = q then (0 : ℝ) else
        f.toFun (x := implLit q.1 q.2) (y := implLit p.1 (!p.2)) ()) / 2

@[simp] lemma posiformOfSymFlow_empty [Fintype V] [DecidableEq V] (β₀ : PosiformTerm V → ℝ)
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) :
    posiformOfSymFlow β₀ f PosiformTerm.empty = β₀ PosiformTerm.empty + f.val / 2 := by
  simp [posiformOfSymFlow]
@[simp] lemma posiformOfSymFlow_single [Fintype V] [DecidableEq V] (β₀ : PosiformTerm V → ℝ)
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) (v : V) (b : Bool) :
    posiformOfSymFlow β₀ f (PosiformTerm.single v b) =
      β₀ (PosiformTerm.single v b) - f.toFun (x := implSource) (y := implLit v b) () := by
  simp [posiformOfSymFlow]

/-- Pairwise coefficient of `posiformOfSymFlow β₀ f` for a symmetric flow `f`. -/
theorem posiformOfSymFlow_pair [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : IsSymmetricFlow f)
    {u v : V} (h : u ≠ v) (a b : Bool) :
    posiformOfSymFlow β₀ f (PosiformTerm.pair h a b) =
      β₀ (PosiformTerm.pair h a b) -
        f.toFun (x := implLit u (!a)) (y := implLit v b) () +
        f.toFun (x := implLit v b) (y := implLit u (!a)) () := by
  have hne : (u, a) ≠ (v, b) := fun hp ↦ h (congrArg Prod.fst hp)
  have hcard : ({(u, a), (v, b)} : Finset (V × Bool)).card = 2 := Finset.card_pair hne
  simp only [posiformOfSymFlow, PosiformTerm.val_pair, hcard, (by decide : (2 : ℕ) ≠ 0),
    (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, Finset.sum_pair hne, hne, hne.symm,
    hf.lit_neg_left u v a b, hf.lit_neg_right u v a b]; ring

/-- The residual posiform of a symmetric flow has nonnegative non-constant coefficients. -/
theorem isPosiformNonneg_posiformOfSymFlow [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : IsSymmetricFlow f) :
    IsPosiformNonneg (posiformOfSymFlow β₀ f) := by
  intro y hy
  rcases PosiformTerm.eq_empty_or_single_or_pair y with rfl | ⟨v, b, rfl⟩ | ⟨u, v, huv, a, b, rfl⟩
  · exact absurd rfl hy
  · rw [posiformOfSymFlow_single]
    have hle := f.le_upper (x := implSource) (y := implLit v b) ()
    simp only [implicationCap_source_lit] at hle; linarith
  · rw [posiformOfSymFlow_pair hf huv a b]
    have hle := f.le_upper (x := implLit u (!a)) (y := implLit v b) ()
    have hnn := f.nonneg (x := implLit v b) (y := implLit u (!a)) ()
    simp only [implicationCap_lit_lit, huv, ↓reduceDIte, Bool.not_not] at hle; linarith

private lemma flow_eq_zero_of_cap_zero [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink)
    {p q : ImplicationVertex V} (hcap : implicationCap β₀ (x := p) (y := q) () = 0) :
    f.toFun (x := p) (y := q) () = 0 :=
  le_antisymm (hcap ▸ f.le_upper (x := p) (y := q) ()) (f.nonneg (x := p) (y := q) ())
private lemma flow_sum_source_out [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) :
    ∑ p : V × Bool, f.toFun (x := implSource) (y := implLit p.1 p.2) () = f.val := by
  have hsrc := f.excessAt_source; rw [TauCeti.excessAt_def] at hsrc; simp only [sum_unit] at hsrc
  have hin : ∑ w : ImplicationVertex V, f.toFun (x := w) (y := implSource) () = 0 :=
    Finset.sum_eq_zero fun w _ ↦
      flow_eq_zero_of_cap_zero f (by rcases w with (_ | _) | ⟨_, _⟩ <;> rfl)
  have hout : ∑ w : ImplicationVertex V, f.toFun (x := implSource) (y := w) () =
      ∑ p : V × Bool, f.toFun (x := implSource) (y := implLit p.1 p.2) () := by
    rw [Fintype.sum_sum_type, Fintype.sum_bool,
      flow_eq_zero_of_cap_zero f (p := implSource) (q := Sum.inl false) rfl,
      flow_eq_zero_of_cap_zero f (p := implSource) (q := Sum.inl true) rfl]; simp [implLit]
  rw [hin, hout] at hsrc; linarith
private lemma flow_lit_balance [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    (f : TauCeti.Flow (implicationCap β₀) implSource implSink) (p : V × Bool) :
    (∑ q : V × Bool, f.toFun (x := implLit p.1 p.2) (y := implLit q.1 q.2) ()) -
      (∑ q : V × Bool, f.toFun (x := implLit q.1 q.2) (y := implLit p.1 p.2) ()) =
      f.toFun (x := implSource) (y := implLit p.1 p.2) () -
        f.toFun (x := implLit p.1 p.2) (y := implSink) () := by
  have hcon := f.conserve (implLit p.1 p.2) (by simp [implLit, implSource])
    (by simp [implLit, implSink])
  rw [TauCeti.excessAt_def] at hcon
  simp only [sum_unit, Fintype.sum_sum_type, Fintype.sum_bool] at hcon
  have h1 := flow_eq_zero_of_cap_zero f (p := implSink) (q := implLit p.1 p.2) rfl
  have h2 := flow_eq_zero_of_cap_zero f (p := implLit p.1 p.2) (q := implSource) rfl
  simp only [implSource, implSink, implLit] at hcon h1 h2 ⊢; linarith
private lemma flow_lit_diff_identity [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : IsSymmetricFlow f)
    (x : V → ℝ) :
    (∑ p : V × Bool, ∑ q : V × Bool,
      f.toFun (x := implLit p.1 p.2) (y := implLit q.1 q.2) () *
        (evalLiteral x p - evalLiteral x q)) =
    2 * (∑ p : V × Bool, f.toFun (x := implSource) (y := implLit p.1 p.2) () * evalLiteral x p) -
      f.val := by
  let fL (p q : V × Bool) := f.toFun (x := implLit p.1 p.2) (y := implLit q.1 q.2) ()
  let fS (p : V × Bool) := f.toFun (x := implSource) (y := implLit p.1 p.2) ()
  let fT (p : V × Bool) := f.toFun (x := implLit p.1 p.2) (y := implSink) ()
  have hrearr : (∑ p, ∑ q, fL p q * (evalLiteral x p - evalLiteral x q)) =
      ∑ p, evalLiteral x p * ((∑ q, fL p q) - ∑ q, fL q p) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun p q ↦ fL p q * evalLiteral x q)]
    congr 1 <;> exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hbal : (∑ p, evalLiteral x p * ((∑ q, fL p q) - ∑ q, fL q p)) =
      (∑ p, fS p * evalLiteral x p) - ∑ p, fT p * evalLiteral x p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [flow_lit_balance f p]; ring
  have hsink : (∑ p, fT p * evalLiteral x p) = f.val - ∑ p, fS p * evalLiteral x p := by
    have hflip : (∑ p, fT p * evalLiteral x p) = ∑ p, fS p * (1 - evalLiteral x p) := by
      rw [← Equiv.sum_comp (Equiv.prodCongr (Equiv.refl V) boolNotEquiv)
        (fun p : V × Bool ↦ fT p * evalLiteral x p)]
      refine Finset.sum_congr rfl fun ⟨v, b⟩ _ ↦ ?_
      have hs : f.toFun (x := implLit v (!b)) (y := implSink) () = fS (v, b) :=
        hf implSource (implLit v b)
      change f.toFun (x := implLit v (!b)) (y := implSink) () * evalLiteral x (v, !b) = _
      rw [hs]; cases b <;> simp
    rw [hflip, ← flow_sum_source_out f, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  change (∑ p, ∑ q, fL p q * (evalLiteral x p - evalLiteral x q)) = _
  rw [hrearr, hbal, hsink]; ring

/-- **Flow-reweighting polynomial identity**: for every symmetric flow `f`, the residual posiform
`posiformOfSymFlow β₀ f` evaluates identically to `β₀` on all real vectors `x : V → ℝ`. -/
theorem evalPosiform_posiformOfSymFlow [Fintype V] [DecidableEq V] {β₀ : PosiformTerm V → ℝ}
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : IsSymmetricFlow f)
    (x : V → ℝ) :
    evalPosiform (posiformOfSymFlow β₀ f) x = evalPosiform β₀ x := by
  rw [evalPosiform_eq_split_pair (posiformOfSymFlow β₀ f) x, evalPosiform_eq_split_pair β₀ x]
  let fL (p q : V × Bool) := f.toFun (x := implLit p.1 p.2) (y := implLit q.1 q.2) ()
  let pairSum (γ : PosiformTerm V → ℝ) := ∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
    γ (PosiformTerm.pair h false false) * (1 - x u) * (1 - x v) +
    γ (PosiformTerm.pair h false true) * (1 - x u) * x v +
    γ (PosiformTerm.pair h true false) * x u * (1 - x v) +
    γ (PosiformTerm.pair h true true) * x u * x v
  have hLnot : ∀ p : V × Bool, evalLiteral x (p.1, !p.2) = 1 - evalLiteral x p := by
    rintro ⟨v, _ | _⟩ <;> simp
  have hunary : (∑ v : V, (posiformOfSymFlow β₀ f (PosiformTerm.single v false) * (1 - x v) +
        posiformOfSymFlow β₀ f (PosiformTerm.single v true) * x v)) -
      (∑ v : V, (β₀ (PosiformTerm.single v false) * (1 - x v) +
        β₀ (PosiformTerm.single v true) * x v)) =
      -(∑ p : V × Bool, f.toFun (x := implSource) (y := implLit p.1 p.2) () * evalLiteral x p) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simp only [posiformOfSymFlow_single, Fintype.sum_bool, evalLiteral_false, evalLiteral_true]
      ring
  have hstep1 : pairSum (posiformOfSymFlow β₀ f) - pairSum β₀ =
      ∑ p, ∑ q, (-fL (p.1, !p.2) q + fL q (p.1, !p.2)) * (evalLiteral x p * evalLiteral x q) := by
    dsimp only [pairSum]; rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hprod : (∑ a : Bool, ∑ q : V × Bool,
        (-fL (u, !a) q + fL q (u, !a)) * (evalLiteral x (u, a) * evalLiteral x q)) =
        ∑ v : V, ∑ a : Bool, ∑ b : Bool, (-fL (u, !a) (v, b) + fL (v, b) (u, !a)) *
          (evalLiteral x (u, a) * evalLiteral x (v, b)) := by
      simp_rw [Fintype.sum_prod_type]; exact Finset.sum_comm
    rw [hprod]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : u = v
    · subst h; simp only [↓reduceDIte, sub_self]; symm
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      simp [fL, flow_eq_zero_of_cap_zero f (p := implLit u (!a)) (q := implLit u b) (by simp),
        flow_eq_zero_of_cap_zero f (p := implLit u b) (q := implLit u (!a)) (by simp)]
    · simp only [h, ↓reduceDIte, posiformOfSymFlow_pair hf h, Fintype.sum_bool,
        evalLiteral_false, evalLiteral_true, fL]; ring
  have hflip : ∀ F : (V × Bool) → ℝ, ∑ p : V × Bool, F (p.1, !p.2) = ∑ p : V × Bool, F p :=
    fun F ↦ Equiv.sum_comp (Equiv.prodCongr (Equiv.refl V) boolNotEquiv) F
  have hpair_diff :
      (∑ p, ∑ q, (-fL (p.1, !p.2) q + fL q (p.1, !p.2)) * (evalLiteral x p * evalLiteral x q)) =
      ∑ p, ∑ q, fL p q * (evalLiteral x p - evalLiteral x q) := by
    have hsplit : (∑ p, ∑ q,
          (-fL (p.1, !p.2) q + fL q (p.1, !p.2)) * (evalLiteral x p * evalLiteral x q)) =
        -(∑ p, ∑ q, fL p q * ((1 - evalLiteral x p) * evalLiteral x q)) +
        ∑ p, ∑ q, fL p q * (evalLiteral x p * (1 - evalLiteral x q)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]; congr 1
      · congr 1; rw [← hflip (fun p ↦ ∑ q, fL p q * ((1 - evalLiteral x p) * evalLiteral x q))]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hLnot p]; ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← hflip (fun q ↦ fL p q * (evalLiteral x p * (1 - evalLiteral x q)))]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [hLnot q]; ring
    rw [hsplit, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hflow := flow_lit_diff_identity hf x
  dsimp only [pairSum] at hstep1; rw [posiformOfSymFlow_empty]; linarith

/-- For any symmetric flow `f` in the implication network of `β₀ ∈ P_2(c)`, the residual posiform
`posiformOfSymFlow β₀ f` belongs to `P_2(c)`. -/
theorem isPosiformRep_posiformOfSymFlow [Fintype V] [DecidableEq V] {c : QuadIndex V → ℝ}
    {β₀ : PosiformTerm V → ℝ} (hβ₀ : IsPosiformRep c β₀)
    {f : TauCeti.Flow (implicationCap β₀) implSource implSink} (hf : IsSymmetricFlow f) :
    IsPosiformRep c (posiformOfSymFlow β₀ f) :=
  ⟨isPosiformNonneg_posiformOfSymFlow hf, fun x hx ↦ by
    rw [evalPosiform_posiformOfSymFlow hf x, hβ₀.eval_eq x hx]⟩

/-! #### Roof-dual optimality from a maximum flow via the residual cut Rhys point -/

private noncomputable def evalPosiformRhys [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (x : V → ℝ) (z : {S : Finset V // S.card = 2} → ℝ) : ℝ :=
  β PosiformTerm.empty +
    ∑ v : V, (β (PosiformTerm.single v false) * (1 - x v) +
      β (PosiformTerm.single v true) * x v) +
    (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
      β (PosiformTerm.pair h false false) * (1 - x u - x v + z ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h false true) * (x v - z ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h true false) * (x u - z ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h true true) * z ⟨{u, v}, Finset.card_pair h⟩) / 2

private noncomputable def quadOfPosiform [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (S : QuadIndex V) : ℝ :=
  if S.1.card = 0 then
    β PosiformTerm.empty + ∑ v : V, β (PosiformTerm.single v false) +
      (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else β (PosiformTerm.pair h false false)) / 2
  else if S.1.card = 1 then
    ∑ v ∈ S.1, (β (PosiformTerm.single v true) - β (PosiformTerm.single v false) +
      ∑ w : V, if h : v = w then (0 : ℝ) else
        β (PosiformTerm.pair h true false) - β (PosiformTerm.pair h false false))
  else
    (∑ u ∈ S.1, ∑ v ∈ S.1, if h : u = v then (0 : ℝ) else
      β (PosiformTerm.pair h false false) - β (PosiformTerm.pair h false true) -
      β (PosiformTerm.pair h true false) + β (PosiformTerm.pair h true true)) / 2

private lemma evalPosiformRhys_eq_rhysObj_quadOfPosiform [Fintype V] [DecidableEq V]
    (β : PosiformTerm V → ℝ) (x : V → ℝ) (z : {S : Finset V // S.card = 2} → ℝ) :
    evalPosiformRhys β x z = rhysObj (quadOfPosiform β) x z := by
  rw [evalPosiformRhys, rhysObj_def]
  let P (a b : Bool) (u v : V) : ℝ := if h : u = v then 0 else β (PosiformTerm.pair h a b)
  let Z (u v : V) : ℝ := if h : u = v then 0 else z ⟨{u, v}, Finset.card_pair h⟩
  have h0 : quadOfPosiform β ⟨∅, Nat.zero_le 2⟩ =
      β PosiformTerm.empty + ∑ v : V, β (PosiformTerm.single v false) +
        (∑ u, ∑ v, P false false u v) / 2 := by simp [quadOfPosiform, P]
  have h1 : ∀ v : V, quadOfPosiform β ⟨{v}, by simp⟩ =
      β (PosiformTerm.single v true) - β (PosiformTerm.single v false) +
        ∑ w : V, (P true false v w - P false false v w) := fun v ↦ by
    simp only [quadOfPosiform, Finset.card_singleton, one_ne_zero, ↓reduceIte, Finset.sum_singleton]
    congr 1; exact Finset.sum_congr rfl fun w _ ↦ by by_cases h : v = w <;> simp [P, h]
  have h2_pair : ∀ {u v : V} (h : u ≠ v), quadOfPosiform β ⟨{u, v}, (Finset.card_pair h).le⟩ =
      P false false u v - P false true u v - P true false u v + P true true u v := fun {u v} h ↦ by
    simp only [quadOfPosiform, P, Finset.card_pair h, (by decide : (2 : ℕ) ≠ 0),
      (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, Finset.sum_pair h, ↓reduceDIte, h, h.symm]
    rw [PosiformTerm.pair_comm h.symm false false, PosiformTerm.pair_comm h.symm false true,
      PosiformTerm.pair_comm h.symm true false, PosiformTerm.pair_comm h.symm true true]; ring
  have hsum2 : (∑ u, ∑ v, (P false false u v - P false true u v - P true false u v +
        P true true u v) * Z u v) =
      2 * ∑ S : {S : Finset V // S.card = 2}, quadOfPosiform β ⟨S.1, S.2.le⟩ * z S := by
    rw [← sum_offDiag_eq_two_mul_card_two]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : u = v <;> simp [P, Z, h, h2_pair]
  have hsym_lin : (∑ u, ∑ v, (P false true u v - P false false u v) * x v) =
      ∑ u, ∑ v, (P true false u v - P false false u v) * x u := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : u = v
    · subst h; simp [P]
    · simp only [P, h, Ne.symm h, ↓reduceDIte, PosiformTerm.pair_comm (Ne.symm h)]
  have hpair_exp : (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
        β (PosiformTerm.pair h false false) * (1 - x u - x v + z ⟨{u, v}, Finset.card_pair h⟩) +
        β (PosiformTerm.pair h false true) * (x v - z ⟨{u, v}, Finset.card_pair h⟩) +
        β (PosiformTerm.pair h true false) * (x u - z ⟨{u, v}, Finset.card_pair h⟩) +
        β (PosiformTerm.pair h true true) * z ⟨{u, v}, Finset.card_pair h⟩) =
      (∑ u, ∑ v, P false false u v) + (∑ u, ∑ v, (P true false u v - P false false u v) * x u) +
      (∑ u, ∑ v, (P false true u v - P false false u v) * x v) +
      ∑ u, ∑ v, (P false false u v - P false true u v - P true false u v +
        P true true u v) * Z u v := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : u = v <;> simp [P, Z, h]; ring
  have hlin_sum : (∑ v : V, quadOfPosiform β ⟨{v}, by simp⟩ * x v) =
      (∑ v : V, (β (PosiformTerm.single v true) - β (PosiformTerm.single v false)) * x v) +
      ∑ u, ∑ v, (P true false u v - P false false u v) * x u := by
    simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  have hunary_exp : (∑ v : V, (β (PosiformTerm.single v false) * (1 - x v) +
        β (PosiformTerm.single v true) * x v)) = (∑ v : V, β (PosiformTerm.single v false)) +
      ∑ v : V, (β (PosiformTerm.single v true) - β (PosiformTerm.single v false)) * x v := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h0, hlin_sum, hunary_exp, hpair_exp, hsym_lin, hsum2]; ring

private lemma evalPosiformRhys_eq_rhysObj [Fintype V] [DecidableEq V] {c : QuadIndex V → ℝ}
    {β : PosiformTerm V → ℝ} (hβ : IsPosiformRep c β) (x : V → ℝ)
    (z : {S : Finset V // S.card = 2} → ℝ) : evalPosiformRhys β x z = rhysObj c x z := by
  have hq : quadOfPosiform β = c := by
    rw [← evalQuadForm_eq_on_binary_iff]; intro x' hx'
    have hl : evalQuadForm (quadOfPosiform β) x' =
        rhysObj (quadOfPosiform β) x' (rhysProdLift x') := (rhysObj_rhysProdLift _ x').symm
    have hp : evalPosiformRhys β x' (rhysProdLift x') = evalPosiform β x' := by
      rw [evalPosiformRhys, evalPosiform_eq_split_pair]; congr 2
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        by_cases h : u = v
        · simp [h]
        · simp only [h, ↓reduceDIte, rhysProdLift_apply, Finset.prod_pair h]; ring
    rw [hl, ← evalPosiformRhys_eq_rhysObj_quadOfPosiform, hp, hβ.eval_eq x' hx']
  rw [evalPosiformRhys_eq_rhysObj_quadOfPosiform, hq]

private lemma roofDualBound_le_rhysObj [Fintype V] (c : QuadIndex V → ℝ)
    {x : V → ℝ} {z : {S : Finset V // S.card = 2} → ℝ} (hfeas : IsRhysFeasible x z) :
    roofDualBound c ≤ rhysObj c x z := by
  classical
  obtain ⟨β₀, hβ₀⟩ := exists_isPosiformRep c
  refine csSup_le ⟨β₀ PosiformTerm.empty, β₀, hβ₀, rfl⟩ ?_
  rintro _ ⟨β, hβ, rfl⟩
  rw [← evalPosiformRhys_eq_rhysObj hβ x z, evalPosiformRhys]
  have h1 : 0 ≤ ∑ v : V, (β (PosiformTerm.single v false) * (1 - x v) +
      β (PosiformTerm.single v true) * x v) := Finset.sum_nonneg fun v _ ↦ add_nonneg
    (mul_nonneg (hβ.isPosiformNonneg _ (PosiformTerm.single_ne_empty v false))
      (by linarith [hfeas.le_one_x v]))
    (mul_nonneg (hβ.isPosiformNonneg _ (PosiformTerm.single_ne_empty v true)) (hfeas.nonneg_x v))
  have h2 : 0 ≤ ∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
      β (PosiformTerm.pair h false false) * (1 - x u - x v + z ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h false true) * (x v - z ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h true false) * (x u - z ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h true true) * z ⟨{u, v}, Finset.card_pair h⟩ := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
    by_cases h : u = v
    · simp [h]
    · simp only [h, ↓reduceDIte]
      have hu : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
      have hv : v ∈ ({u, v} : Finset V) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hn := fun a b ↦ hβ.isPosiformNonneg _ (PosiformTerm.pair_ne_empty h a b)
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (hn false false) (hfeas.one_sub_add_nonneg hu hv h))
        (mul_nonneg (hn false true) (hfeas.sub_nonneg hv)))
        (mul_nonneg (hn true false) (hfeas.sub_nonneg hu)))
        (mul_nonneg (hn true true) (hfeas.nonneg_y _))
  linarith

private lemma pair_sign_of_pos [Fintype V] [DecidableEq V] (c : QuadIndex V → ℝ)
    {f : TauCeti.Flow (implicationCap (canonicalInitPosiform c)) implSource implSink}
    (hsym : IsSymmetricFlow f) {u v : V} (huv : u ≠ v) (a b : Bool)
    (hpos : 0 < posiformOfSymFlow (canonicalInitPosiform c) f (PosiformTerm.pair huv a b)) :
    (0 ≤ c (QuadIndex.pair huv) → a = b) ∧ (c (QuadIndex.pair huv) < 0 → a ≠ b) := by
  rw [posiformOfSymFlow_pair hsym huv a b] at hpos
  have hnn := f.nonneg (x := implLit u (!a)) (y := implLit v b) ()
  constructor
  · intro hc; by_contra hne
    have hm : max (-c (QuadIndex.pair huv)) 0 = 0 := max_eq_right (by linarith)
    have h0 : canonicalInitPosiform c (PosiformTerm.pair huv a b) = 0 := by
      cases a <;> cases b <;> first | exact absurd rfl hne | simp [hm]
    have hrev : f.toFun (x := implLit v b) (y := implLit u (!a)) () = 0 :=
      flow_eq_zero_of_cap_zero f (by
        simp only [implicationCap_lit_lit, huv.symm, ↓reduceDIte]
        cases a <;> cases b <;>
          first | exact absurd rfl hne | simp [QuadIndex.pair_comm huv.symm, hm])
    linarith
  · intro hc; by_contra heq; subst heq
    have hm : max (c (QuadIndex.pair huv)) 0 = 0 := max_eq_right hc.le
    have h0 : canonicalInitPosiform c (PosiformTerm.pair huv a a) = 0 := by cases a <;> simp [hm]
    have hrev : f.toFun (x := implLit v a) (y := implLit u (!a)) () = 0 :=
      flow_eq_zero_of_cap_zero f (by
        simp only [implicationCap_lit_lit, huv.symm, ↓reduceDIte]
        cases a <;> simp [QuadIndex.pair_comm huv.symm, hm])
    linarith

private lemma pair_vanish_of_cut [Fintype V] [DecidableEq V] (c : QuadIndex V → ℝ)
    {f : TauCeti.Flow (implicationCap (canonicalInitPosiform c)) implSource implSink}
    (hsym : IsSymmetricFlow f) (U : Finset (ImplicationVertex V))
    (hU_fwd : ∀ p q : ImplicationVertex V, p ∈ U →
      f.toFun (x := p) (y := q) () <
        implicationCap (canonicalInitPosiform c) (x := p) (y := q) () → q ∈ U)
    (hU_rev : ∀ p q : ImplicationVertex V, p ∈ U → 0 < f.toFun (x := q) (y := p) () → q ∈ U)
    {u v : V} (huv : u ≠ v) (a b : Bool)
    (hpos : 0 < posiformOfSymFlow (canonicalInitPosiform c) f (PosiformTerm.pair huv a b)) :
    let xU : V → ℝ := fun w ↦
      ((if implLit w true ∉ U then (1 : ℝ) else 0) +
        (if implLit w false ∈ U then (1 : ℝ) else 0)) / 2
    let yU : ℝ := if ∀ w ∈ ({u, v} : Finset V), xU w = 1 / 2 then
      if 0 ≤ c (QuadIndex.pair huv) then 0 else 1 / 2 else xU u * xU v
    (match a, b with
      | true, true => yU | true, false => xU u - yU
      | false, true => xU v - yU | false, false => 1 - xU u - xU v + yU) = 0 := by
  intro xU yU
  obtain ⟨hsign_eq, hsign_ne⟩ := pair_sign_of_pos c hsym huv a b hpos
  rw [posiformOfSymFlow_pair hsym huv a b] at hpos
  have hstep_uv : implLit u (!a) ∈ U → implLit v b ∈ U := fun huU ↦ by
    by_cases hlt : f.toFun (x := implLit u (!a)) (y := implLit v b) () <
        canonicalInitPosiform c (PosiformTerm.pair huv a b)
    · exact hU_fwd _ _ huU (by
        simp only [implicationCap_lit_lit, huv, ↓reduceDIte, Bool.not_not]; exact hlt)
    · exact hU_rev _ _ huU (by linarith)
  have hstep_vu : implLit v (!b) ∈ U → implLit u a ∈ U := fun hvU ↦ by
    have hs1 := hsym.lit_neg_left u v a b; have hs2 := hsym.lit_neg_right u v a b
    by_cases hlt : f.toFun (x := implLit v (!b)) (y := implLit u a) () <
        canonicalInitPosiform c (PosiformTerm.pair huv a b)
    · exact hU_fwd _ _ hvU (by
        simp only [implicationCap_lit_lit, huv.symm, ↓reduceDIte, Bool.not_not]
        rw [PosiformTerm.pair_comm huv.symm b a]; exact hlt)
    · exact hU_rev _ _ hvU (by linarith)
  by_cases hboth : ∀ w ∈ ({u, v} : Finset V), xU w = 1 / 2
  · have hu : xU u = 1 / 2 := hboth u (Finset.mem_insert_self u {v})
    have hv : xU v = 1 / 2 := hboth v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    by_cases hc : 0 ≤ c (QuadIndex.pair huv)
    · obtain rfl := hsign_eq hc; have hy0 : yU = 0 := by simp [yU, hboth, hc]
      cases a <;> norm_num [hy0, hu, hv]
    · have hab := hsign_ne (lt_of_not_ge hc); have hyh : yU = 1 / 2 := by simp [yU, hboth, hc]
      cases a <;> cases b <;> first | exact absurd rfl hab | norm_num [hyh, hu, hv]
  · have hyprod : yU = xU u * xU v := ite_eq_right hboth
    have hfactor : ∀ a' b' : Bool, (match a', b' with
        | true, true => yU | true, false => xU u - yU
        | false, true => xU v - yU | false, false => 1 - xU u - xU v + yU) =
        evalLiteral xU (u, a') * evalLiteral xU (v, b') := fun a' b' ↦ by
      rw [hyprod]
      cases a' <;> cases b' <;> simp only [evalLiteral_true, evalLiteral_false] <;> ring
    rw [hfactor a b]
    have hnot_half : xU u ≠ 1 / 2 ∨ xU v ≠ 1 / 2 := by
      by_contra h12; push Not at h12
      exact hboth fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact h12.1
        · rw [Finset.mem_singleton.mp hw]; exact h12.2
    have hkill_lit : ∀ w b', implLit w b' ∈ U → implLit w (!b') ∉ U →
        evalLiteral xU (w, b') = 0 := fun w b' hi ho ↦ by
      cases b' <;> simp only [Bool.not_true, Bool.not_false] at ho <;> simp [xU, hi, ho]
    have hkill : ∀ (w₁ w₂ : V) (c₁ c₂ : Bool), xU w₁ ≠ 1 / 2 →
        (implLit w₁ (!c₁) ∈ U → implLit w₂ c₂ ∈ U) → (implLit w₂ (!c₂) ∈ U → implLit w₁ c₁ ∈ U) →
        evalLiteral xU (w₁, c₁) * evalLiteral xU (w₂, c₂) = 0 := fun w₁ w₂ c₁ c₂ hnh h12 h21 ↦ by
      by_cases hw1 : implLit w₁ true ∈ U <;> by_cases hw0 : implLit w₁ false ∈ U
      · exact absurd (by simp [xU, hw1, hw0]) hnh
      · cases c₁
        · exact mul_eq_zero_of_right _ (hkill_lit w₂ c₂ (h12 hw1) fun h ↦ hw0 (h21 h))
        · simp [xU, hw1, hw0]
      · cases c₁
        · simp [xU, hw1, hw0]
        · exact mul_eq_zero_of_right _ (hkill_lit w₂ c₂ (h12 hw0) fun h ↦ hw1 (h21 h))
      · exact absurd (by simp [xU, hw1, hw0]) hnh
    rcases hnot_half with hu_nh | hv_nh
    · exact hkill u v a b hu_nh hstep_uv hstep_vu
    · rw [mul_comm]; exact hkill v u b a hv_nh hstep_vu hstep_uv

/-- **Boros–Hammer Network-Flow Roof-Dual Optimality Theorem**: for any QUBO instance `(V, c)`, if
`f` is a symmetric maximum `s`–`t` flow in the implication network of `canonicalInitPosiform c`,
then its residual posiform `posiformOfSymFlow (canonicalInitPosiform c) f` is roof-dual-optimal. -/
theorem isRoofDualOptimal_posiformOfSymFlow_of_isMaximum [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ)
    {f : TauCeti.Flow (implicationCap (canonicalInitPosiform c)) implSource implSink}
    (hmax : f.IsMaximum) (hsym : IsSymmetricFlow f) :
    IsRoofDualOptimal c (posiformOfSymFlow (canonicalInitPosiform c) f) := by
  classical
  let β := posiformOfSymFlow (canonicalInitPosiform c) f
  have hrep : IsPosiformRep c β :=
    isPosiformRep_posiformOfSymFlow (isPosiformRep_canonicalInitPosiform c) hsym
  refine ⟨hrep, le_antisymm (posiformConst_le_roofDualBound hrep) ?_⟩
  let cap := implicationCap (canonicalInitPosiform c)
  let U : Finset (ImplicationVertex V) := Finset.univ.filter
    (TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) implSource)
  have hsU : implSource ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, TauCeti.PositiveReachable.refl _ _⟩
  have htU : implSink ∉ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (TauCeti.Flow.isMaximum_iff_not_positiveReachable implSource_ne_implSink f).mp hmax
  have hU_fwd : ∀ p q : ImplicationVertex V, p ∈ U →
      f.toFun (x := p) (y := q) () < cap (x := p) (y := q) () → q ∈ U := fun p q hp hlt ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.tail
      (Sum.inl () : TauCeti.ResidualHom (fun _ _ ↦ Unit) p q)
      (by rw [TauCeti.residualCapacity_inl]; exact sub_pos.mpr hlt)⟩
  have hU_rev : ∀ p q : ImplicationVertex V, p ∈ U →
      0 < f.toFun (x := q) (y := p) () → q ∈ U := fun p q hp hpos ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.tail
      (Sum.inr () : TauCeti.ResidualHom (fun _ _ ↦ Unit) p q)
      (by rw [TauCeti.residualCapacity_inr]; simpa using hpos)⟩
  let xU : V → ℝ := fun v ↦
    ((if implLit v true ∉ U then (1 : ℝ) else 0) +
      (if implLit v false ∈ U then (1 : ℝ) else 0)) / 2
  let yU : {S : Finset V // S.card = 2} → ℝ := fun S ↦
    if ∀ w ∈ S.1, xU w = 1 / 2 then if 0 ≤ c ⟨S.1, S.2.le⟩ then 0 else 1 / 2
    else ∏ w ∈ S.1, xU w
  have hxU_bounds : ∀ v : V, 0 ≤ xU v ∧ xU v ≤ 1 := fun v ↦ by
    dsimp only [xU]
    by_cases h1 : implLit v true ∈ U <;> by_cases h0 : implLit v false ∈ U <;>
      simp [h1, h0] <;> norm_num
  have hfeas : IsRhysFeasible xU yU := ⟨hxU_bounds, fun S ↦ by
    obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2
    have hsum : ∑ w ∈ S.1, xU w = xU u + xU v := by rw [hS, Finset.sum_pair huv]
    dsimp only [yU]; by_cases hall : ∀ w ∈ S.1, xU w = 1 / 2
    · have hu := hall u (hS ▸ Finset.mem_insert_self u {v})
      have hv := hall v (hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      rw [ite_eq_left hall]; split_ifs
      · exact ⟨by rw [hsum, hu, hv]; norm_num, fun w hw ↦ by rw [hall w hw]; norm_num, le_rfl⟩
      · exact ⟨by rw [hsum, hu, hv]; norm_num, fun w hw ↦ by rw [hall w hw], by norm_num⟩
    · rw [ite_eq_right hall]; exact (isRhysFeasible_rhysProdLift hxU_bounds).2 S⟩
  have hle := roofDualBound_le_rhysObj c hfeas
  rw [← evalPosiformRhys_eq_rhysObj hrep xU yU, evalPosiformRhys] at hle
  have hlin0 : ∑ v : V, (β (PosiformTerm.single v false) * (1 - xU v) +
      β (PosiformTerm.single v true) * xU v) = 0 := Finset.sum_eq_zero fun v _ ↦ by
    have hterm : ∀ b : Bool, β (PosiformTerm.single v b) * evalLiteral xU (v, b) = 0 := fun b ↦ by
      rcases (hrep.isPosiformNonneg _ (PosiformTerm.single_ne_empty v b)).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · dsimp only [β] at hpos; rw [posiformOfSymFlow_single] at hpos
        have hinU : implLit v b ∈ U := hU_fwd implSource (implLit v b) hsU
          (by simp only [cap, implicationCap_source_lit]; linarith)
        have hnotU : implLit v (!b) ∉ U := fun hmem ↦ htU (hU_fwd (implLit v (!b)) implSink hmem
          (by
            have hs : f.toFun (x := implLit v (!b)) (y := implSink) () =
                f.toFun (x := implSource) (y := implLit v b) () := hsym implSource (implLit v b)
            simp only [cap, implicationCap_lit_sink, Bool.not_not]; linarith))
        cases b <;> simp only [Bool.not_true, Bool.not_false] at hnotU <;> simp [xU, hinU, hnotU]
    have hF := hterm false; have hT := hterm true
    simp only [evalLiteral_false, evalLiteral_true] at hF hT; linarith
  have hpair0 : (∑ u : V, ∑ v : V, if h : u = v then (0 : ℝ) else
      β (PosiformTerm.pair h false false) * (1 - xU u - xU v + yU ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h false true) * (xU v - yU ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h true false) * (xU u - yU ⟨{u, v}, Finset.card_pair h⟩) +
      β (PosiformTerm.pair h true true) * yU ⟨{u, v}, Finset.card_pair h⟩) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      by_cases h : u = v
      · simp [h]
      · simp only [h, ↓reduceDIte]
        let yV : ℝ := if ∀ w ∈ ({u, v} : Finset V), xU w = 1 / 2 then
          if 0 ≤ c (QuadIndex.pair h) then 0 else 1 / 2 else xU u * xU v
        rw [show yU ⟨{u, v}, Finset.card_pair h⟩ = yV by
          dsimp only [yU, yV]; rw [Finset.prod_pair h]; rfl]
        have hterm : ∀ a b : Bool, β (PosiformTerm.pair h a b) * (match a, b with
            | true, true => yV | true, false => xU u - yV
            | false, true => xU v - yV | false, false => 1 - xU u - xU v + yV) = 0 := fun a b ↦ by
          rcases (hrep.isPosiformNonneg _ (PosiformTerm.pair_ne_empty h a b)).eq_or_lt with h0 | hp
          · rw [← h0, zero_mul]
          · rw [pair_vanish_of_cut c hsym U hU_fwd hU_rev h a b hp, mul_zero]
        have := hterm false false; have := hterm false true
        have := hterm true false; have := hterm true true; linarith
  rw [hlin0, hpair0] at hle; linarith

/-- **Strongly-polynomial computation of a roof-dual-optimal posiform**: for any finite QUBO
instance `(V, c)`, starting from `Flow.zero` in the implication network of
`canonicalInitPosiform c`, at most `((2 |V| + 2)^2 + 1) * (2 * (2 |V| + 2)^2 + 1)` shortest-path
augmentations reach a maximum flow whose symmetrized residual posiform is roof-dual-optimal. -/
theorem exists_roofDualOptimal_via_shortestAugmentation [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) :
    let hcap := implicationCap_nonneg (isPosiformNonneg_canonicalInitPosiform c)
    ∃ (k : ℕ) (f : TauCeti.Flow (implicationCap (canonicalInitPosiform c)) implSource implSink),
      IterStep TauCeti.BoundedFlow.ShortestAugmentationStep k
        (TauCeti.Flow.zero hcap :
          TauCeti.Flow (implicationCap (canonicalInitPosiform c))
            implSource implSink).toBoundedFlow f.toBoundedFlow ∧
      k ≤ ((2 * Fintype.card V + 2) ^ 2 + 1) * (2 * (2 * Fintype.card V + 2) ^ 2 + 1) ∧
      IsRoofDualOptimal c (posiformOfSymFlow (canonicalInitPosiform c) (symmetrizeFlow f)) := by
  intro hcap
  let f0 : TauCeti.Flow (implicationCap (canonicalInitPosiform c)) implSource implSink :=
    TauCeti.Flow.zero hcap
  obtain ⟨k, g, hchain, hgmax, hk⟩ := exists_shortestAugmentation_chain_le f0.toBoundedFlow
  have hval : 0 ≤ TauCeti.excessAt g.toFun implSink := by
    rw [← TauCeti.BoundedFlow.val_def]
    simpa [f0] using TauCeti.BoundedFlow.isMaximum_iff.1 hgmax f0.toBoundedFlow
  let f : TauCeti.Flow (implicationCap (canonicalInitPosiform c)) implSource implSink := ⟨g, hval⟩
  have hcardV : Fintype.card (ImplicationVertex V) = 2 * Fintype.card V + 2 := by
    simp [ImplicationVertex, Fintype.card_sum, Fintype.card_prod]; ring
  have hcardE : Fintype.card (Σ x y : ImplicationVertex V,
      TauCeti.ResidualHom (fun _ _ ↦ Unit) x y) = 2 * (2 * Fintype.card V + 2) ^ 2 := by
    simp [TauCeti.ResidualHom, Fintype.card_sigma, hcardV]; ring
  rw [hcardV, hcardE] at hk
  exact ⟨k, f, hchain, hk, isRoofDualOptimal_posiformOfSymFlow_of_isMaximum c
    (isMaximum_symmetrizeFlow ((TauCeti.Flow.isMaximum_toBoundedFlow f).1 hgmax))
    (isSymmetricFlow_symmetrizeFlow f)⟩

/-- **Combined strongly-polynomial theorem**: for any finite QUBO instance `(V, c)`, a chain of at
most `((2 |V| + 2)^2 + 1) * (2 * (2 |V| + 2)^2 + 1)` shortest-path augmentations reaches a maximum
flow whose symmetrized residual posiform `β` is roof-dual-optimal, and `2 * |V|` rounds of
implication-graph reachability compute `maxAutarkyDomain β` together with a partially optimal
maximal autarky `computeMaxAutarky β`. -/
theorem exists_roofDualOptimal_and_maxAutarky_polySteps [Fintype V] [DecidableEq V]
    (c : QuadIndex V → ℝ) :
    let hcap := implicationCap_nonneg (isPosiformNonneg_canonicalInitPosiform c)
    ∃ (k : ℕ) (f : TauCeti.Flow (implicationCap (canonicalInitPosiform c)) implSource implSink),
      let β := posiformOfSymFlow (canonicalInitPosiform c) (symmetrizeFlow f)
      IterStep TauCeti.BoundedFlow.ShortestAugmentationStep k
        (TauCeti.Flow.zero hcap :
          TauCeti.Flow (implicationCap (canonicalInitPosiform c))
            implSource implSink).toBoundedFlow f.toBoundedFlow ∧
      k ≤ ((2 * Fintype.card V + 2) ^ 2 + 1) * (2 * (2 * Fintype.card V + 2) ^ 2 + 1) ∧
      IsRoofDualOptimal c β ∧
      computeMaxAutarkyDomain β = maxAutarkyDomain β ∧
      IsAutarky β (maxAutarkyDomain β) (computeMaxAutarky β) ∧
      IsPartiallyOptimal c (maxAutarkyDomain β) (computeMaxAutarky β) := by
  intro hcap
  obtain ⟨k, f, hchain, hk, hopt⟩ := exists_roofDualOptimal_via_shortestAugmentation c
  exact ⟨k, f, hchain, hk, hopt, computeMaxAutarkyDomain_eq_maxAutarkyDomain _,
    isAutarky_computeMaxAutarky _, (isAutarky_computeMaxAutarky _).isPartiallyOptimal hopt.1⟩

end ImplicationNetwork

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private def polyWitnessQuad : QuadIndex (Fin 2) → ℝ := fun S ↦
  if S = QuadIndex.single 0 then -1 else if S = QuadIndex.single 1 then 1 else 0
private def polyWitnessPosiform : PosiformTerm (Fin 2) → ℝ := fun y ↦
  if y = PosiformTerm.empty then -1 else if y = PosiformTerm.single 0 false then 1
  else if y = PosiformTerm.single 1 true then 1 else 0

/-- Positive and negative `Fin 2` witnesses for `autarkyAdj` and `autarkyReach`: there exists a
quadratic posiform on `Fin 2` for which `(0, false) → (0, true)` holds while `(0, true)` does not
reach `(0, false)`. -/
theorem exists_autarkyAdj_and_reach_fin_two_witness :
    ∃ β : PosiformTerm (Fin 2) → ℝ,
      autarkyAdj β (0, false) (0, true) ∧ ¬ autarkyAdj β (0, true) (0, false) ∧
      autarkyReach β (0, false) (0, true) ∧ ¬ autarkyReach β (0, true) (0, false) := by
  refine ⟨polyWitnessPosiform, ?_⟩
  have hne00 : PosiformTerm.single (0 : Fin 2) true ≠ PosiformTerm.single 0 false :=
    (@PosiformTerm.single_injective (Fin 2)).ne (by decide : ((0 : Fin 2), true) ≠ (0, false))
  have hne0t1t : PosiformTerm.single (0 : Fin 2) true ≠ PosiformTerm.single 1 true :=
    (@PosiformTerm.single_injective (Fin 2)).ne (by decide : ((0 : Fin 2), true) ≠ (1, true))
  have hadj_pos : autarkyAdj polyWitnessPosiform (0, false) (0, true) :=
    Or.inl ⟨rfl, rfl, by simp [polyWitnessPosiform, PosiformTerm.single_ne_empty]⟩
  have hno_out : ∀ ℓ : Fin 2 × Bool, ¬ autarkyAdj polyWitnessPosiform (0, true) ℓ := by
    rintro ⟨v, b⟩ (⟨rfl, rfl, hβ⟩ | ⟨huv, hβ⟩)
    · simp [polyWitnessPosiform, PosiformTerm.single_ne_empty, hne00, hne0t1t] at hβ
    · simp [polyWitnessPosiform, PosiformTerm.pair_ne_empty,
        (PosiformTerm.single_ne_pair _ _ huv _ _).symm] at hβ
  refine ⟨hadj_pos, hno_out (0, false), .single hadj_pos, fun hr ↦ ?_⟩
  rcases Relation.ReflTransGen.cases_head hr with heq | ⟨_, hstep, _⟩
  · simp at heq
  · exact hno_out _ hstep

/-- Nontrivial `Fin 2` witness for `canonicalInitPosiform` and `computeMaxAutarkyDomain`:
there exists a quadratic form `c` on `Fin 2` whose canonical initial posiform attains constant
`-1` and whose computed maximal autarky domain is `Finset.univ`. -/
theorem exists_canonicalInitPosiform_and_domain_fin_two_witness :
    ∃ c : QuadIndex (Fin 2) → ℝ,
      IsPosiformRep c (canonicalInitPosiform c) ∧
      canonicalInitPosiform c PosiformTerm.empty = -1 ∧
      computeMaxAutarkyDomain (canonicalInitPosiform c) = Finset.univ := by
  have hlin0 : canonicalInitLinear polyWitnessQuad 0 = -1 := by
    rw [canonicalInitLinear_def, Fin.sum_univ_two]
    simp [polyWitnessQuad, (QuadIndex.single_ne_pair _ _).symm]
  have hlin1 : canonicalInitLinear polyWitnessQuad 1 = 1 := by
    rw [canonicalInitLinear_def, Fin.sum_univ_two]
    simp [polyWitnessQuad, (QuadIndex.single_ne_pair _ _).symm,
      QuadIndex.single_injective.ne (by decide : (1 : Fin 2) ≠ 0)]
  refine ⟨polyWitnessQuad, isPosiformRep_canonicalInitPosiform polyWitnessQuad, ?_, ?_⟩
  · rw [canonicalInitPosiform_empty, Fin.sum_univ_two, hlin0, hlin1]
    simp only [polyWitnessQuad, (QuadIndex.single_ne_empty _).symm, ↓reduceIte]; norm_num
  · ext v
    rw [computeMaxAutarkyDomain_eq_maxAutarkyDomain, mem_maxAutarkyDomain_iff_not_autarkyReach]
    simp only [Finset.mem_univ, iff_true]
    have hno : ∀ (u : Fin 2) (b : Bool),
        canonicalInitPosiform polyWitnessQuad (PosiformTerm.single u b) = 0 →
        ¬ autarkyReach (canonicalInitPosiform polyWitnessQuad) (u, b) (u, !b) := fun u b hs hr ↦ by
      rcases Relation.ReflTransGen.cases_head hr with heq | ⟨⟨w, bw⟩, hstep, _⟩
      · cases b <;> simp at heq
      · rcases hstep with ⟨_, _, hβ⟩ | ⟨huv, hβ⟩
        · exact hβ hs
        · have hc0 : polyWitnessQuad (QuadIndex.pair huv) = 0 := by
            simp [polyWitnessQuad, (QuadIndex.single_ne_pair _ _).symm]
          cases b <;> cases bw <;> simp [hc0] at hβ
    fin_cases v
    · exact Or.inl (hno 0 true (by simp [hlin0]))
    · exact Or.inr (hno 1 false (by simp [hlin1]))

end Witnesses

end Optimization.Qubo
