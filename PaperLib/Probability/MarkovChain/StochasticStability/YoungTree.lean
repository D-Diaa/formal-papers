module

public import PaperLib.Probability.MarkovChain.StochasticStability.RegularPerturbation

import Mathlib.Data.Nat.Find

/-!
# Recurrent Classes, Transition Costs, and Young's Tree Theorem

Unperturbed reachability (`PaperLib.ProbabilityTheory.PosReaches`), recurrent classes
(`PaperLib.ProbabilityTheory.IsRecurrentClass`, `PaperLib.ProbabilityTheory.RecurrentClass`),
simple-path transition costs (`PaperLib.ProbabilityTheory.transCost`), class-level $\Omega$-trees,
stochastic potential (`PaperLib.ProbabilityTheory.RegularPerturbation.stochasticPotential`), and
**Young's Tree Compression Theorem** for regular perturbations of finite-state Markov chains.

Compressing state-level rooted in-arborescences to class-level $\Omega$-trees shows that
$\gamma(\Omega) = \rho(x)$ for every $x \in \Omega$, while $\gamma(\Omega) < \rho(x)$ for some
reachable class $\Omega$ whenever $x$ is transient. Hence stochastically stable states are
recurrent, and a recurrent class is stochastically stable iff it minimizes $\gamma$.

## Main declarations (in `namespace PaperLib.ProbabilityTheory`)

* `PosReaches`, `posReaches_iff_exists_list`, `posReaches_iff_cost_zero`.
* `IsRecurrentClass`, `RecurrentClass`, `IsRecurrentState`,
  `isRecurrentClass_iff_closed_communicating`, `IsRecurrentClass.disjoint_of_ne`,
  `exists_recurrentClass_reaches`, `isRecurrentClass_iff_minimal_posInvariant`.
* `IsSimplePath`, `pathCost`, `exists_isSimplePath_le_pathCost`, `transCost`,
  `transCost_le_of_walk`, `transCost_triangle`, `transCost_eq_zero_of_posReaches`,
  `transCost_ne_top_of_nonempty`, `exists_isSimplePath_eq_transCost`,
  `transCost_singleton_left_eq_of_mem_set`,
  `transCost_eq_transCost_of_mem_recurrentClass`.
* `RegularPerturbation.classTreeCost`, `RegularPerturbation.stochasticPotential`,
  `RegularPerturbation.stochasticPotential_ne_top`,
  `RegularPerturbation.exists_classTree_eq_stochasticPotential`.
* `RegularPerturbation.minStateTreeCost_le_stochasticPotential`,
  `RegularPerturbation.stochasticPotential_le_minStateTreeCost`,
  `RegularPerturbation.minStateTreeCost_eq_stochasticPotential`,
  `RegularPerturbation.stochasticPotential_lt_minStateTreeCost_of_not_recurrent`,
  `RegularPerturbation.limitDist_eq_zero_of_not_isRecurrentState`,
  `RegularPerturbation.isRecurrentState_of_isStochasticallyStable`,
  `RegularPerturbation.globalMinTreeCost_eq_iInf_stochasticPotential`,
  `RegularPerturbation.isStochasticallyStable_iff_mem_of_isRecurrentClass`,
  `RegularPerturbation.isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential`,
  `RegularPerturbation.sum_limitDist_recurrentClass_pos_iff`,
  `RegularPerturbation.maxStochasticallyStableSet_eq_biUnion_min_recurrentClasses`.

## References

* H. P. Young, *The Evolution of Conventions*, Econometrica 61 (1993), 57–84,
  doi:10.2307/2951778.
* M. Kandori, G. J. Mailath, and R. Rob, *Learning, Mutation, and Long Run Equilibria in Games*,
  Econometrica 61 (1993), 29–56, doi:10.2307/2951777.
* M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, Springer, 1984,
  doi:10.1007/978-1-4684-0176-9.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511810633.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, AMS, 2008,
  doi:10.1090/mbk/058.
-/

public section

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Unperturbed reachability and recurrent classes -/

section ReachabilityAndClasses

variable {S : Type*}

/-- Positive-probability reachability $x \rightsquigarrow y$ under a matrix
$P : \mathrm{Matrix}\,S\,S\,\mathbb{R}$, defined as the reflexive transitive closure of
$u \mapsto v$ with $0 < P_{uv}$. -/
def PosReaches (P : Matrix S S ℝ) (x y : S) : Prop :=
  Relation.ReflTransGen (fun u v ↦ 0 < P u v) x y
lemma posReaches_def (P : Matrix S S ℝ) (x y : S) :
    PosReaches P x y = Relation.ReflTransGen (fun u v ↦ 0 < P u v) x y := by rfl

@[simp, refl]
lemma PosReaches.refl (P : Matrix S S ℝ) (x : S) : PosReaches P x x :=
  Relation.ReflTransGen.refl

lemma PosReaches.single {P : Matrix S S ℝ} {x y : S} (h : 0 < P x y) : PosReaches P x y :=
  Relation.ReflTransGen.single h

lemma PosReaches.trans {P : Matrix S S ℝ} {x y z : S}
    (hxy : PosReaches P x y) (hyz : PosReaches P y z) : PosReaches P x z :=
  Relation.ReflTransGen.trans hxy hyz

/-- Positive reachability $x \rightsquigarrow y$ holds if and only if there is a nonempty list of
states starting at $x$, ending at $y$, with strictly positive consecutive $P$-entries. -/
theorem posReaches_iff_exists_list (P : Matrix S S ℝ) (x y : S) :
    PosReaches P x y ↔
      ∃ (l : List S) (hl : l ≠ []),
        l.head hl = x ∧ l.getLast hl = y ∧ l.IsChain (fun u v ↦ 0 < P u v) :=
  ⟨fun h ↦ let ⟨l, hl, hch, hh, hlt⟩ := List.exists_isChain_ne_nil_of_relationReflTransGen h
    ⟨l, hl, hh, hlt, hch⟩,
    fun ⟨l, hl, hh, hlt, hch⟩ ↦ hh ▸ hlt ▸ List.relationReflTransGen_of_exists_isChain l hch hl⟩

/-- A finite subset $\Omega \subseteq S$ is a **recurrent class** (closed communicating class) of
$P$ if it is nonempty, closed under strictly positive $P$-transitions, and every pair of states in
$\Omega$ positively reaches each other. -/
def IsRecurrentClass (P : Matrix S S ℝ) (Ω : Finset S) : Prop :=
  Ω.Nonempty ∧ (∀ x ∈ Ω, ∀ y, 0 < P x y → y ∈ Ω) ∧ (∀ x ∈ Ω, ∀ y ∈ Ω, PosReaches P x y)
lemma isRecurrentClass_def (P : Matrix S S ℝ) (Ω : Finset S) :
    IsRecurrentClass P Ω = (Ω.Nonempty ∧ (∀ x ∈ Ω, ∀ y, 0 < P x y → y ∈ Ω) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, PosReaches P x y)) := by rfl
lemma IsRecurrentClass.nonempty {P : Matrix S S ℝ} {Ω : Finset S} (hΩ : IsRecurrentClass P Ω) :
    Ω.Nonempty := hΩ.1
lemma IsRecurrentClass.mem_of_pos {P : Matrix S S ℝ} {Ω : Finset S} (hΩ : IsRecurrentClass P Ω)
    {x y : S} (hx : x ∈ Ω) (hxy : 0 < P x y) : y ∈ Ω := hΩ.2.1 x hx y hxy
lemma IsRecurrentClass.posReaches {P : Matrix S S ℝ} {Ω : Finset S} (hΩ : IsRecurrentClass P Ω)
    {x y : S} (hx : x ∈ Ω) (hy : y ∈ Ω) : PosReaches P x y := hΩ.2.2 x hx y hy

lemma IsRecurrentClass.mem_of_posReaches {P : Matrix S S ℝ} {Ω : Finset S}
    (hΩ : IsRecurrentClass P Ω) {x y : S} (hx : x ∈ Ω) (hxy : PosReaches P x y) : y ∈ Ω := by
  rw [posReaches_def] at hxy
  induction hxy with
  | refl => exact hx
  | tail _ hstep ih => exact hΩ.mem_of_pos ih hstep

/-- A finite subset $\Omega$ is a recurrent class of $P$ if and only if it is nonempty, closed
under positive reachability, and mutually communicating. -/
theorem isRecurrentClass_iff_closed_communicating (P : Matrix S S ℝ) (Ω : Finset S) :
    IsRecurrentClass P Ω ↔
      Ω.Nonempty ∧ (∀ x ∈ Ω, ∀ y, PosReaches P x y → y ∈ Ω) ∧
        (∀ x ∈ Ω, ∀ y ∈ Ω, PosReaches P x y) :=
  ⟨fun h ↦ ⟨h.1, fun _ hx _ hxy ↦ h.mem_of_posReaches hx hxy, h.2.2⟩,
    fun ⟨hne, hcl, hcm⟩ ↦ ⟨hne, fun x hx y hxy ↦ hcl x hx y (PosReaches.single hxy), hcm⟩⟩

/-- Distinct recurrent classes of $P$ are disjoint. -/
theorem IsRecurrentClass.disjoint_of_ne {P : Matrix S S ℝ} {Ω₁ Ω₂ : Finset S}
    (h₁ : IsRecurrentClass P Ω₁) (h₂ : IsRecurrentClass P Ω₂) (hne : Ω₁ ≠ Ω₂) :
    Disjoint Ω₁ Ω₂ := by
  rw [Finset.disjoint_left]
  exact fun z hz₁ hz₂ ↦ hne (Finset.Subset.antisymm
    (fun _ hw ↦ h₂.mem_of_posReaches hz₂ (h₁.posReaches hz₁ hw))
    (fun _ hw ↦ h₁.mem_of_posReaches hz₁ (h₂.posReaches hz₂ hw)))

/-- Two recurrent classes sharing a common state must be equal. -/
theorem IsRecurrentClass.eq_of_mem {P : Matrix S S ℝ} {Ω₁ Ω₂ : Finset S}
    (h₁ : IsRecurrentClass P Ω₁) (h₂ : IsRecurrentClass P Ω₂) {x : S}
    (hx₁ : x ∈ Ω₁) (hx₂ : x ∈ Ω₂) : Ω₁ = Ω₂ := by
  by_contra hne
  exact (Finset.disjoint_left.mp (h₁.disjoint_of_ne h₂ hne)) hx₁ hx₂

/-- A finite subset $\Omega \subseteq S$ is a recurrent class of $P$ if and only if it is minimal
among nonempty finite subsets closed under positive $P$-transitions. -/
theorem isRecurrentClass_iff_minimal_posInvariant (P : Matrix S S ℝ) (Ω : Finset S) :
    IsRecurrentClass P Ω ↔
      Ω.Nonempty ∧ (∀ x ∈ Ω, ∀ y, 0 < P x y → y ∈ Ω) ∧
        ∀ Ω' : Finset S, Ω'.Nonempty → (∀ x ∈ Ω', ∀ y, 0 < P x y → y ∈ Ω') → Ω' ⊆ Ω → Ω' = Ω := by
  classical
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun Ω' hne hcl hsub ↦ Finset.Subset.antisymm hsub fun y hy ↦ ?_⟩,
    fun ⟨hne, hcl, hmin⟩ ↦ ⟨hne, hcl, fun x hx y hy ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := hne
    have hreach : ∀ z, PosReaches P x z → z ∈ Ω' := fun z hxz ↦ by
      rw [posReaches_def] at hxz
      induction hxz with
      | refl => exact hx
      | tail _ hstep ih => exact hcl _ ih _ hstep
    exact hreach y (h.posReaches (hsub hx) hy)
  · let Ω' : Finset S := Ω.filter (fun z ↦ PosReaches P x z)
    have hΩ'cl : ∀ u ∈ Ω', ∀ v, 0 < P u v → v ∈ Ω' := fun u hu v huv ↦
      mem_filter.mpr ⟨hcl u (mem_filter.mp hu).1 v huv,
        (mem_filter.mp hu).2.trans (PosReaches.single huv)⟩
    exact (mem_filter.mp (hmin Ω' ⟨x, mem_filter.mpr ⟨hx, PosReaches.refl P x⟩⟩ hΩ'cl
      (filter_subset _ _) ▸ hy)).2

/-- On a finite state space $S$, every state $x \in S$ positively reaches at least one recurrent
class of $P$. -/
theorem exists_recurrentClass_reaches [Finite S] (P : Matrix S S ℝ) (x : S) :
    ∃ Ω : Finset S, IsRecurrentClass P Ω ∧ ∃ y ∈ Ω, PosReaches P x y := by
  classical
  cases nonempty_fintype S
  let reachSet : S → Finset S := fun z ↦ univ.filter (fun w ↦ PosReaches P z w)
  obtain ⟨y, hy_mem, hy_min⟩ := exists_min_image (reachSet x) (fun z ↦ (reachSet z).card)
    ⟨x, mem_filter.mpr ⟨mem_univ x, PosReaches.refl P x⟩⟩
  have hxy : PosReaches P x y := (mem_filter.mp hy_mem).2
  have hyy : y ∈ reachSet y := mem_filter.mpr ⟨mem_univ y, PosReaches.refl P y⟩
  refine ⟨reachSet y, ⟨⟨y, hyy⟩, fun u hu v huv ↦
    mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hu).2.trans (PosReaches.single huv)⟩, ?_⟩,
    y, hyy, hxy⟩
  intro u hu v hv
  have hyu : PosReaches P y u := (mem_filter.mp hu).2
  have heq : reachSet u = reachSet y := eq_of_subset_of_card_le
    (fun w hw ↦ mem_filter.mpr ⟨mem_univ w, hyu.trans (mem_filter.mp hw).2⟩)
    (hy_min u (mem_filter.mpr ⟨mem_univ u, hxy.trans hyu⟩))
  exact (mem_filter.mp (heq ▸ hyy)).2.trans (mem_filter.mp hv).2

/-- The subtype of recurrent classes of a matrix $P : \mathrm{Matrix}\,S\,S\,\mathbb{R}$. -/
abbrev RecurrentClass (P : Matrix S S ℝ) := {Ω : Finset S // IsRecurrentClass P Ω}

lemma eq_of_mem_recurrentClass {P : Matrix S S ℝ} {Ω₁ Ω₂ : RecurrentClass P} {x : S}
    (hx₁ : x ∈ Ω₁.1) (hx₂ : x ∈ Ω₂.1) : Ω₁ = Ω₂ :=
  Subtype.ext (Ω₁.2.eq_of_mem Ω₂.2 hx₁ hx₂)

lemma recurrentClass_disjoint_of_ne {P : Matrix S S ℝ} {Ω₁ Ω₂ : RecurrentClass P}
    (hne : Ω₁ ≠ Ω₂) : Disjoint Ω₁.1 Ω₂.1 :=
  Ω₁.2.disjoint_of_ne Ω₂.2 (mt Subtype.ext hne)

/-- On a nonempty finite state space, `RecurrentClass P` is nonempty. -/
instance instNonemptyRecurrentClass [Finite S] [Nonempty S] (P : Matrix S S ℝ) :
    Nonempty (RecurrentClass P) :=
  let ⟨Ω, hΩ, _⟩ := exists_recurrentClass_reaches P (Classical.arbitrary S)
  ⟨⟨Ω, hΩ⟩⟩

/-- A state $x \in S$ is **recurrent** for $P$ if it belongs to some recurrent class of $P$. -/
def IsRecurrentState (P : Matrix S S ℝ) (x : S) : Prop :=
  ∃ Ω : RecurrentClass P, x ∈ Ω.1
lemma isRecurrentState_def (P : Matrix S S ℝ) (x : S) :
    IsRecurrentState P x = ∃ Ω : RecurrentClass P, x ∈ Ω.1 := by rfl
@[grind =] lemma isRecurrentState_iff (P : Matrix S S ℝ) (x : S) :
    IsRecurrentState P x ↔ ∃ Ω : RecurrentClass P, x ∈ Ω.1 := by rfl
lemma isRecurrentState_of_mem {P : Matrix S S ℝ} {Ω : RecurrentClass P} {x : S} (hx : x ∈ Ω.1) :
    IsRecurrentState P x := ⟨Ω, hx⟩
lemma IsRecurrentState.exists {P : Matrix S S ℝ} {x : S} (hx : IsRecurrentState P x) :
    ∃ Ω : RecurrentClass P, x ∈ Ω.1 := hx
lemma IsRecurrentState.existsUnique_recurrentClass {P : Matrix S S ℝ} {x : S}
    (hx : IsRecurrentState P x) : ∃! Ω : RecurrentClass P, x ∈ Ω.1 :=
  let ⟨Ω, hΩ⟩ := hx; ⟨Ω, hΩ, fun _ hΩ' ↦ eq_of_mem_recurrentClass hΩ' hΩ⟩

/-- Under a regular perturbation `rp` of $P$, positive reachability $x \rightsquigarrow y$ holds
if and only if $y$ is reachable from $x$ along zero-resistance edges. -/
theorem posReaches_iff_cost_zero [Fintype S] {P : Matrix S S ℝ} (rp : RegularPerturbation P)
    (x y : S) :
    PosReaches P x y ↔ Relation.ReflTransGen (fun u v ↦ rp.cost u v = 0) x y := by
  rw [posReaches_def]
  exact ⟨Relation.ReflTransGen.mono (fun u v ↦ (rp.cost_eq_zero_iff_base_pos u v).mpr) _ _,
    Relation.ReflTransGen.mono (fun u v ↦ (rp.cost_eq_zero_iff_base_pos u v).mp) _ _⟩

end ReachabilityAndClasses

/-! ### 2. Simple paths, path costs, and transition costs -/

section PathsAndCosts

variable {S : Type*}

/-- A list $p : \mathrm{List}\,S$ is a **simple path** from $U$ to $V$ if it is nonempty,
duplicate-free, starts in $U$, ends in $V$, and avoids $V$ at all strictly intermediate indices. -/
def IsSimplePath (U V : Set S) (p : List S) : Prop :=
  ∃ hne : p ≠ [], p.Nodup ∧ p.head hne ∈ U ∧ p.getLast hne ∈ V ∧
    ∀ k (hk : k < p.length), 0 < k → k + 1 < p.length → p[k] ∉ V
lemma isSimplePath_def (U V : Set S) (p : List S) :
    IsSimplePath U V p = (∃ hne : p ≠ [], p.Nodup ∧ p.head hne ∈ U ∧ p.getLast hne ∈ V ∧
      ∀ k (hk : k < p.length), 0 < k → k + 1 < p.length → p[k] ∉ V) := by rfl
lemma IsSimplePath.ne_nil {U V : Set S} {p : List S} (hp : IsSimplePath U V p) : p ≠ [] := hp.1
lemma IsSimplePath.nodup {U V : Set S} {p : List S} (hp : IsSimplePath U V p) : p.Nodup := hp.2.1
lemma IsSimplePath.head_mem {U V : Set S} {p : List S} (hp : IsSimplePath U V p) :
    p.head hp.ne_nil ∈ U := hp.2.2.1
lemma IsSimplePath.getLast_mem {U V : Set S} {p : List S} (hp : IsSimplePath U V p) :
    p.getLast hp.ne_nil ∈ V := hp.2.2.2.1

/-- Sum of resistance costs along consecutive vertices of a list. -/
def pathCost (c : S → S → ℝ≥0∞) : List S → ℝ≥0∞
  | [] | [_] => 0
  | x :: y :: rest => c x y + pathCost c (y :: rest)
@[simp] lemma pathCost_nil (c : S → S → ℝ≥0∞) : pathCost c [] = 0 := by rfl
@[simp] lemma pathCost_singleton (c : S → S → ℝ≥0∞) (x : S) : pathCost c [x] = 0 := by rfl
@[simp] lemma pathCost_cons_cons (c : S → S → ℝ≥0∞) (x y : S) (rest : List S) :
    pathCost c (x :: y :: rest) = c x y + pathCost c (y :: rest) := by rfl

lemma pathCost_append_cons (c : S → S → ℝ≥0∞) :
    ∀ (l₁ : List S) (a : S) (l₂ : List S),
      pathCost c (l₁ ++ a :: l₂) = pathCost c (l₁ ++ [a]) + pathCost c (a :: l₂)
  | [], _, _ | [_], _, _ => by simp
  | x :: y :: ys, a, l₂ => by
    have ih := pathCost_append_cons c (y :: ys) a l₂
    simp only [List.cons_append, pathCost_cons_cons] at ih ⊢
    rw [ih, add_assoc]

lemma pathCost_append (c : S → S → ℝ≥0∞) {l₁ l₂ : List S} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    pathCost c (l₁ ++ l₂) = pathCost c l₁ + c (l₁.getLast h₁) (l₂.head h₂) + pathCost c l₂ := by
  obtain ⟨l₁', a, rfl⟩ : ∃ l₁' a, l₁ = l₁' ++ [a] :=
    ⟨l₁.dropLast, l₁.getLast h₁, (List.dropLast_append_getLast h₁).symm⟩
  obtain ⟨b, l₂', rfl⟩ : ∃ b l₂', l₂ = b :: l₂' := List.exists_cons_of_ne_nil h₂
  rw [List.append_assoc, List.singleton_append, pathCost_append_cons, List.getLast_concat,
    List.head_cons, pathCost_cons_cons, add_assoc]

@[simp]
lemma pathCost_eq_zero_iff (c : S → S → ℝ≥0∞) :
    ∀ l : List S, pathCost c l = 0 ↔ l.IsChain (fun u v ↦ c u v = 0)
  | [] | [_] => by simp
  | x :: y :: rest => by
    rw [pathCost_cons_cons, add_eq_zero, pathCost_eq_zero_iff c (y :: rest),
      List.isChain_cons_cons]

private lemma exists_append_of_not_nodup {l : List S} (h : ¬ l.Nodup) :
    ∃ a l₁ l₂ l₃, l = l₁ ++ a :: l₂ ++ a :: l₃ := by
  induction l with
  | nil => exact (h List.nodup_nil).elim
  | cons x xs ih =>
    rw [List.nodup_cons, not_and] at h
    by_cases hmem : x ∈ xs
    · obtain ⟨l₂, l₃, rfl⟩ := List.mem_iff_append.mp hmem
      exact ⟨x, [], l₂, l₃, rfl⟩
    · obtain ⟨a, l₁, l₂, l₃, hxs⟩ := ih (h hmem)
      exact ⟨a, x :: l₁, l₂, l₃, by rw [hxs]; simp⟩

private lemma head_eq_of_eq {l₁ l₂ : List S} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.head h₁ = l₂.head h₂ := by subst h; rfl

private lemma getLast_eq_of_eq {l₁ l₂ : List S} (h : l₁ = l₂) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₁.getLast h₁ = l₂.getLast h₂ := by subst h; rfl

private lemma pathCost_le_of_erase_cycle (c : S → S → ℝ≥0∞) (l₁ : List S) (a : S)
    (l₂ l₃ : List S) :
    pathCost c (l₁ ++ a :: l₃) ≤ pathCost c (l₁ ++ a :: l₂ ++ a :: l₃) := by
  have heq1 := pathCost_append_cons c (l₁ ++ a :: l₂) a l₃
  have hassoc : (l₁ ++ a :: l₂) ++ [a] = l₁ ++ a :: (l₂ ++ [a]) := by simp
  have heq2 := pathCost_append_cons c l₁ a (l₂ ++ [a])
  rw [pathCost_append_cons c l₁ a l₃, heq1, hassoc, heq2, add_assoc]
  exact add_le_add_right le_add_self _

private lemma truncate_at_mid (c : S → S → ℝ≥0∞) {U V : Set S} {w : List S}
    (hne : w ≠ []) (hU : w.head hne ∈ U) {k : ℕ} (hk : k < w.length) (hk0 : 0 < k)
    (hk1 : k + 1 < w.length) (hkV : w[k] ∈ V) :
    ∃ (w' : List S) (hw'_ne : w' ≠ []),
      w'.length < w.length ∧ w'.head hw'_ne ∈ U ∧ w'.getLast hw'_ne ∈ V ∧
        pathCost c w' ≤ pathCost c w := by
  let w' : List S := w.take k ++ [w[k]]
  have hw'_ne : w' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have htk_len : (w.take k).length = k := List.length_take_of_le hk.le
  have hw'_len : w'.length < w.length := by
    have h1 : w'.length = (w.take k).length + 1 := by
      change (w.take k ++ [w[k]]).length = (w.take k).length + 1
      rw [List.length_append, List.length_singleton]
    omega
  have hw_split : w = w.take k ++ w[k] :: w.drop (k + 1) := by
    have h1 : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
    have h2 : w.drop k = w[k] :: w.drop (k + 1) := (List.cons_getElem_drop_succ (h := hk)).symm
    rwa [h2] at h1
  have htk_ne : w.take k ≠ [] := fun hnil ↦ by
    have hlen : (w.take k).length = 0 := by rw [hnil]; rfl
    omega
  have hw'_head : w'.head hw'_ne ∈ U := by
    have h1 : w'.head hw'_ne = (w.take k).head htk_ne := List.head_append_of_ne_nil htk_ne
    have h2 : w.head hne = (w.take k).head htk_ne := by
      rw [head_eq_of_eq hw_split hne (List.append_ne_nil_of_left_ne_nil htk_ne _)]
      exact List.head_append_of_ne_nil htk_ne
    rwa [h1, ← h2]
  have hw'_last : w'.getLast hw'_ne ∈ V := List.getLast_concat (a := w[k]) ▸ hkV
  have hcost : pathCost c w' ≤ pathCost c w := by
    have h1 : pathCost c w = pathCost c w' + pathCost c (w[k] :: w.drop (k + 1)) := by
      conv_lhs => rw [hw_split]
      exact pathCost_append_cons c (w.take k) w[k] (w.drop (k + 1))
    exact h1 ▸ le_self_add
  exact ⟨w', hw'_ne, hw'_len, hw'_head, hw'_last, hcost⟩

/-- **Cycle erasure and first-visit truncation**: every nonempty walk from $U$ to $V$ contains a
simple path from $U$ to $V$ of no greater cost. -/
theorem exists_isSimplePath_le_pathCost (c : S → S → ℝ≥0∞) {U V : Set S} {w : List S}
    (hne : w ≠ []) (hU : w.head hne ∈ U) (hV : w.getLast hne ∈ V) :
    ∃ p : List S, IsSimplePath U V p ∧ pathCost c p ≤ pathCost c w := by
  classical
  suffices h : ∀ n : ℕ, ∀ w : List S, w.length ≤ n →
      ∀ hne : w ≠ [], w.head hne ∈ U → w.getLast hne ∈ V →
      ∃ p : List S, IsSimplePath U V p ∧ pathCost c p ≤ pathCost c w from
    h w.length w le_rfl hne hU hV
  intro n
  induction n with
  | zero =>
    intro w hw hne
    exact (hne (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw))).elim
  | succ n ih =>
    intro w hw hne hU hV
    by_cases hnodup : w.Nodup
    · by_cases hex : ∃ k : ℕ, ∃ hk : k < w.length, 0 < k ∧ k + 1 < w.length ∧ w[k] ∈ V
      · obtain ⟨k, hk, hk0, hk1, hkV⟩ := hex
        obtain ⟨w', hw'_ne, hw'_lt, hw'_head, hw'_last, hcost⟩ :=
          truncate_at_mid c hne hU hk hk0 hk1 hkV
        obtain ⟨p, hp, hpcost⟩ := ih w' (by omega) hw'_ne hw'_head hw'_last
        exact ⟨p, hp, hpcost.trans hcost⟩
      · push Not at hex
        exact ⟨w, ⟨hne, hnodup, hU, hV, hex⟩, le_rfl⟩
    · obtain ⟨a, l₁, l₂, l₃, hw_eq⟩ := exists_append_of_not_nodup hnodup
      let w' : List S := l₁ ++ a :: l₃
      have hw'_ne : w' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil a l₃)
      have hw'_len : w'.length ≤ n := by
        have hlt : w'.length < w.length := by rw [hw_eq]; simp [w']
        omega
      have hw'_head : w'.head hw'_ne ∈ U := by
        have hEq : w'.head hw'_ne = w.head hne := by
          cases l₁ with
          | nil =>
            rw [head_eq_of_eq (by simp [w'] : w' = a :: l₃) hw'_ne (List.cons_ne_nil a l₃),
              head_eq_of_eq (by simpa using hw_eq : w = a :: (l₂ ++ a :: l₃)) hne
                (List.cons_ne_nil a _)]
            rfl
          | cons b bs =>
            rw [head_eq_of_eq (by simp [w'] : w' = b :: (bs ++ a :: l₃)) hw'_ne
                (List.cons_ne_nil b _),
              head_eq_of_eq (by simpa [List.append_assoc] using hw_eq :
                w = b :: (bs ++ a :: (l₂ ++ a :: l₃))) hne (List.cons_ne_nil b _)]
            rfl
        exact hEq ▸ hU
      have hw'_last : w'.getLast hw'_ne ∈ V := by
        have hEq : w'.getLast hw'_ne = w.getLast hne := by
          cases l₃ with
          | nil =>
            have hne1 := List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil a [])
            have hne2 := List.append_ne_nil_of_right_ne_nil (l₁ ++ a :: l₂) (List.cons_ne_nil a [])
            rw [getLast_eq_of_eq (rfl : w' = l₁ ++ [a]) hw'_ne hne1,
              getLast_eq_of_eq hw_eq hne hne2, List.getLast_concat, List.getLast_concat]
          | cons d ds =>
            have hne1 := List.append_ne_nil_of_right_ne_nil l₁ (List.cons_ne_nil a (d :: ds))
            have hne2 :=
              List.append_ne_nil_of_right_ne_nil (l₁ ++ a :: l₂) (List.cons_ne_nil a (d :: ds))
            rw [getLast_eq_of_eq (rfl : w' = l₁ ++ a :: d :: ds) hw'_ne hne1,
              getLast_eq_of_eq hw_eq hne hne2,
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil a (d :: ds)),
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil a (d :: ds))]
        exact hEq ▸ hV
      have hcost : pathCost c w' ≤ pathCost c w := hw_eq ▸ pathCost_le_of_erase_cycle c l₁ a l₂ l₃
      obtain ⟨p, hp, hpcost⟩ := ih w' hw'_len hw'_ne hw'_head hw'_last
      exact ⟨p, hp, hpcost.trans hcost⟩

/-- Minimum transition resistance from $U \subseteq S$ to $V \subseteq S$, defined as the infimum
of `pathCost c` over simple paths from $U$ to $V$. -/
noncomputable def transCost (c : S → S → ℝ≥0∞) (U V : Set S) : ℝ≥0∞ :=
  ⨅ p : {p : List S // IsSimplePath U V p}, pathCost c p.1
lemma transCost_def (c : S → S → ℝ≥0∞) (U V : Set S) :
    transCost c U V = ⨅ p : {p : List S // IsSimplePath U V p}, pathCost c p.1 := by rfl
lemma transCost_le_of_isSimplePath (c : S → S → ℝ≥0∞) {U V : Set S} {p : List S}
    (hp : IsSimplePath U V p) : transCost c U V ≤ pathCost c p :=
  iInf_le (fun q : {q : List S // IsSimplePath U V q} ↦ pathCost c q.1) ⟨p, hp⟩

/-- Any nonempty walk from $U$ to $V$ upper-bounds `transCost c U V` via cycle erasure. -/
theorem transCost_le_of_walk (c : S → S → ℝ≥0∞) {U V : Set S} {w : List S} (hne : w ≠ [])
    (hU : w.head hne ∈ U) (hV : w.getLast hne ∈ V) : transCost c U V ≤ pathCost c w :=
  let ⟨_, hp, hcost⟩ := exists_isSimplePath_le_pathCost c hne hU hV
  (transCost_le_of_isSimplePath c hp).trans hcost

lemma transCost_le_of_subset (c : S → S → ℝ≥0∞) {U₁ U₂ V₁ V₂ : Set S}
    (hU : U₁ ⊆ U₂) (hV : V₁ ⊆ V₂) : transCost c U₂ V₂ ≤ transCost c U₁ V₁ := by
  rw [transCost_def]
  exact le_iInf fun p ↦ transCost_le_of_walk c p.2.ne_nil (hU p.2.head_mem) (hV p.2.getLast_mem)
lemma transCost_le_cost_of_mem (c : S → S → ℝ≥0∞) {U V : Set S} {u v : S}
    (hu : u ∈ U) (hv : v ∈ V) : transCost c U V ≤ c u v := by
  simpa using transCost_le_of_walk c (U := U) (V := V) (w := [u, v]) (by simp) hu hv
lemma transCost_singleton_le_cost (c : S → S → ℝ≥0∞) (u v : S) :
    transCost c {u} {v} ≤ c u v := transCost_le_cost_of_mem c rfl rfl
lemma transCost_eq_zero_of_mem_inter (c : S → S → ℝ≥0∞) {U V : Set S} {x : S}
    (hxU : x ∈ U) (hxV : x ∈ V) : transCost c U V = 0 := by
  have h := transCost_le_of_walk c (U := U) (V := V) (w := [x]) (by simp) hxU hxV
  rw [pathCost_singleton] at h; exact nonpos_iff_eq_zero.mp h

lemma transCost_le_add_singleton (c : S → S → ℝ≥0∞) (U V : Set S) (y : S) :
    transCost c U V ≤ transCost c U {y} + transCost c {y} V := by
  rw [transCost_def, transCost_def]
  refine ENNReal.le_iInf_add_iInf fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ ?_
  have hlast₁ : p₁.getLast hp₁.ne_nil = y := hp₁.getLast_mem
  have hhead₂ : p₂.head hp₂.ne_nil = y := hp₂.head_mem
  let w : List S := p₁.dropLast ++ y :: p₂.tail
  have hw_ne : w ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil y _)
  have hp₁_eq : p₁ = p₁.dropLast ++ [y] :=
    hlast₁ ▸ (List.dropLast_append_getLast hp₁.ne_nil).symm
  have hp₂_eq : p₂ = y :: p₂.tail := hhead₂ ▸ (List.cons_head_tail hp₂.ne_nil).symm
  have hw_head : w.head hw_ne ∈ U := by
    have hEq : w.head hw_ne = p₁.head hp₁.ne_nil := by
      cases hdl : p₁.dropLast with
      | nil =>
        have hp₁' : p₁ = [y] := by simpa [hdl] using hp₁_eq
        rw [head_eq_of_eq (by simp [w, hdl] : w = y :: p₂.tail) hw_ne (List.cons_ne_nil y _),
          head_eq_of_eq hp₁' hp₁.ne_nil (List.cons_ne_nil y [])]
        rfl
      | cons a as =>
        have hp₁' : p₁ = a :: (as ++ [y]) := by simpa [hdl] using hp₁_eq
        rw [head_eq_of_eq (by simp [w, hdl] : w = a :: (as ++ y :: p₂.tail)) hw_ne
            (List.cons_ne_nil a _),
          head_eq_of_eq hp₁' hp₁.ne_nil (List.cons_ne_nil a _)]
        rfl
    exact hEq ▸ hp₁.head_mem
  have hw_last : w.getLast hw_ne ∈ V := by
    have hEq : w.getLast hw_ne = p₂.getLast hp₂.ne_nil := by
      cases htl : p₂.tail with
      | nil =>
        have hp₂' : p₂ = [y] := by simpa [htl] using hp₂_eq
        have hne1 := List.append_ne_nil_of_right_ne_nil p₁.dropLast (List.cons_ne_nil y [])
        rw [getLast_eq_of_eq (by simp [w, htl] : w = p₁.dropLast ++ [y]) hw_ne hne1,
          getLast_eq_of_eq hp₂' hp₂.ne_nil (List.cons_ne_nil y []), List.getLast_concat]
        rfl
      | cons b bs =>
        have hp₂' : p₂ = y :: b :: bs := by simpa [htl] using hp₂_eq
        have hne1 := List.append_ne_nil_of_right_ne_nil p₁.dropLast (List.cons_ne_nil y (b :: bs))
        rw [getLast_eq_of_eq (by simp [w, htl] : w = p₁.dropLast ++ y :: b :: bs) hw_ne hne1,
          getLast_eq_of_eq hp₂' hp₂.ne_nil (List.cons_ne_nil y (b :: bs)),
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil y (b :: bs))]
    exact hEq ▸ hp₂.getLast_mem
  have hcost : pathCost c w = pathCost c p₁ + pathCost c p₂ := by
    rw [show w = p₁.dropLast ++ y :: p₂.tail from rfl, pathCost_append_cons, ← hp₁_eq, ← hp₂_eq]
  exact hcost ▸ transCost_le_of_walk c hw_ne hw_head hw_last

/-- **Triangle inequality** for singleton transition costs. -/
theorem transCost_triangle (c : S → S → ℝ≥0∞) (x y z : S) :
    transCost c {x} {z} ≤ transCost c {x} {y} + transCost c {y} {z} :=
  transCost_le_add_singleton c {x} {z} y

/-- On a finite state space, whenever $U$ and $V$ are nonempty, the infimum defining
`transCost c U V` is attained by some simple path from $U$ to $V$. -/
theorem exists_isSimplePath_eq_transCost [Finite S] (c : S → S → ℝ≥0∞) {U V : Set S}
    (hU : U.Nonempty) (hV : V.Nonempty) :
    ∃ p : List S, IsSimplePath U V p ∧ pathCost c p = transCost c U V := by
  classical
  cases nonempty_fintype S
  let Simple := {p : List S // IsSimplePath U V p}
  let encode : Simple → (Fin (Fintype.card S) → Option S) := fun p i ↦ p.1[i.1]?
  have hencode_inj : Function.Injective encode := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    refine Subtype.ext (List.ext_getElem? fun i ↦ ?_)
    by_cases hi : i < Fintype.card S
    · exact congrFun heq ⟨i, hi⟩
    · rw [List.getElem?_eq_none (hp₁.nodup.length_le_card.trans (Nat.le_of_not_lt hi)),
        List.getElem?_eq_none (hp₂.nodup.length_le_card.trans (Nat.le_of_not_lt hi))]
  have hfin : Finite Simple := Finite.of_injective encode hencode_inj
  cases nonempty_fintype Simple
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  have hne : Simple := by
    by_cases huv : u ∈ V
    · exact ⟨[u], ⟨by simp, List.nodup_singleton u, hu, huv, fun _ _ _ hk1 ↦ by
        simp only [List.length_singleton] at hk1; omega⟩⟩
    · exact ⟨[u, v], ⟨by simp, by simp [show u ≠ v from fun h ↦ huv (h ▸ hv)], hu, hv,
        fun _ _ _ hk1 ↦ by simp only [List.length_cons, List.length_nil] at hk1; omega⟩⟩
  obtain ⟨⟨p, hp⟩, _, hmin⟩ :=
    exists_min_image (univ : Finset Simple) (fun q : Simple ↦ pathCost c q.1) ⟨hne, mem_univ hne⟩
  exact ⟨p, hp, le_antisymm (by rw [transCost_def]; exact le_iInf fun q ↦ hmin q (mem_univ q))
    (transCost_le_of_isSimplePath c hp)⟩

/-- Under a regular perturbation `rp` of $P$, positive reachability $x \rightsquigarrow y$ implies
zero transition cost `transCost rp.cost {x} {y} = 0`. -/
theorem transCost_eq_zero_of_posReaches [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) {x y : S} (hxy : PosReaches P x y) :
    transCost rp.cost {x} {y} = 0 := by
  obtain ⟨l, hl, hhead, hlast, hch⟩ := (posReaches_iff_exists_list P x y).mp hxy
  have hcost0 : pathCost rp.cost l = 0 :=
    (pathCost_eq_zero_iff rp.cost l).mpr
      (hch.imp fun u v huv ↦ (rp.cost_eq_zero_iff_base_pos u v).mpr huv)
  exact nonpos_iff_eq_zero.mp
    (hcost0 ▸ transCost_le_of_walk rp.cost (U := {x}) (V := {y}) hl hhead hlast)

/-- Under a regular perturbation `rp` of $P$, `transCost rp.cost {x} {y} = 0` if and only if
$x \rightsquigarrow y$ under $P$. -/
theorem transCost_eq_zero_iff_posReaches [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) (x y : S) :
    transCost rp.cost {x} {y} = 0 ↔ PosReaches P x y := by
  refine ⟨fun h0 ↦ ?_, transCost_eq_zero_of_posReaches rp⟩
  obtain ⟨p, hp, hcost⟩ :=
    exists_isSimplePath_eq_transCost rp.cost (Set.singleton_nonempty x) (Set.singleton_nonempty y)
  have hch : p.IsChain (fun u v ↦ 0 < P u v) :=
    ((pathCost_eq_zero_iff rp.cost p).mp (hcost.trans h0)).imp fun u v huv ↦
      (rp.cost_eq_zero_iff_base_pos u v).mp huv
  exact (posReaches_iff_exists_list P x y).mpr ⟨p, hp.ne_nil, hp.head_mem, hp.getLast_mem, hch⟩

private lemma transCost_singleton_lt_top [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) (u w : S) :
    transCost rp.cost {u} {w} < ⊤ := by
  have hall : ∀ᶠ ε in 𝓝[>] 0, ∀ e : S × S, rp.cost e.1 e.2 = ⊤ → rp.Pε ε e.1 e.2 = 0 :=
    Filter.eventually_all.mpr fun e ↦ by
      by_cases htop : rp.cost e.1 e.2 = ⊤
      · filter_upwards [rp.cost_top e.1 e.2 htop] with ε hε _ using hε
      · exact Eventually.of_forall fun _ h ↦ absurd h htop
  obtain ⟨ε, hε, hzero⟩ := (rp.eventually_mem_Ioo.and hall).exists
  let : Quiver S := Matrix.toQuiver (rp.Pε ε)
  have hpath : ∀ {w : S} (_ : Quiver.Path u w), transCost rp.cost {u} {w} < ⊤ := by
    intro w q
    induction q with
    | nil =>
      rw [transCost_eq_zero_of_posReaches rp (PosReaches.refl P u)]
      exact ENNReal.zero_lt_top
    | @cons b c _ e ih =>
      have hbc_ne : rp.cost b c ≠ ⊤ := fun htop ↦ e.down.ne' (hzero (b, c) htop)
      have hbc_lt : transCost rp.cost {b} {c} < ⊤ :=
        (transCost_singleton_le_cost rp.cost b c).trans_lt (lt_top_iff_ne_top.mpr hbc_ne)
      exact (transCost_triangle rp.cost u b c).trans_lt (ENNReal.add_lt_top.mpr ⟨ih, hbc_lt⟩)
  obtain ⟨q, _⟩ := (rp.irreducible ε hε).connected u w
  exact hpath q

/-- Under a regular perturbation `rp`, the transition cost between any two nonempty subsets
$U, V \subseteq S$ is finite. -/
theorem transCost_ne_top_of_nonempty [Fintype S] {P : Matrix S S ℝ} (rp : RegularPerturbation P)
    {U V : Set S} (hU : U.Nonempty) (hV : V.Nonempty) :
    transCost rp.cost U V ≠ ⊤ := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  exact ((transCost_le_of_subset rp.cost (Set.singleton_subset_iff.mpr hu)
    (Set.singleton_subset_iff.mpr hv)).trans_lt (transCost_singleton_lt_top rp u v)).ne

private lemma exists_exit_pos_cost_of_mem_not_mem [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) {Ω : Finset S} (hΩ : IsRecurrentClass P Ω) :
    ∀ l : List S, ∀ hl : l ≠ [], l.head hl ∈ Ω → l.getLast hl ∉ Ω → 0 < pathCost rp.cost l
  | [], hl, _, _ => absurd rfl hl
  | [a], _, ha, hna => absurd ha hna
  | a :: b :: rest, _, ha, hlast => by
    by_cases hb : b ∈ Ω
    · have hpos := exists_exit_pos_cost_of_mem_not_mem rp hΩ (b :: rest) (List.cons_ne_nil b rest)
        hb (by simpa using hlast)
      rw [pathCost_cons_cons]; exact lt_of_lt_of_le hpos le_add_self
    · have hcpos : 0 < rp.cost a b := pos_iff_ne_zero.mpr
        (mt (rp.cost_eq_zero_iff_base_pos a b).mp (fun hP ↦ hb (hΩ.mem_of_pos ha hP)))
      rw [pathCost_cons_cons]; exact lt_of_lt_of_le hcpos le_self_add

/-- Leaving a recurrent class $\Omega$ to a disjoint target $V$ has strictly positive transition
cost. -/
theorem transCost_pos_of_disjoint_recurrentClass [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) {Ω : Finset S} (hΩ : IsRecurrentClass P Ω)
    {V : Set S} (hdisj : Disjoint (Ω : Set S) V) :
    0 < transCost rp.cost (Ω : Set S) V := by
  by_cases hV : V.Nonempty
  · obtain ⟨p, hp, hcost⟩ := exists_isSimplePath_eq_transCost rp.cost hΩ.nonempty hV
    rw [← hcost]
    exact exists_exit_pos_cost_of_mem_not_mem rp hΩ p hp.ne_nil hp.head_mem
      (fun hmem ↦ Set.disjoint_left.mp hdisj hmem hp.getLast_mem)
  · rw [Set.not_nonempty_iff_eq_empty] at hV
    subst hV
    have : IsEmpty {p : List S // IsSimplePath (Ω : Set S) ∅ p} := ⟨fun p ↦ p.2.getLast_mem⟩
    rw [transCost_def, iInf_of_empty]
    exact ENNReal.zero_lt_top

/-- Transition cost from any member $x \in \Omega$ to an arbitrary target $V \subseteq S$ equals
the class transition cost from $\Omega$ to $V$. -/
theorem transCost_singleton_left_eq_of_mem_set [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) {Ω : RecurrentClass P} {x : S} (hx : x ∈ Ω.1) (V : Set S) :
    transCost rp.cost {x} V = transCost rp.cost (Ω.1 : Set S) V := by
  refine le_antisymm ?_ (transCost_le_of_subset rp.cost (Set.singleton_subset_iff.mpr hx) .rfl)
  rw [transCost_def]; refine le_iInf fun ⟨p, hp⟩ ↦ ?_
  have h1 := transCost_eq_zero_of_posReaches rp (Ω.2.posReaches hx hp.head_mem)
  exact (transCost_le_add_singleton rp.cost {x} V (p.head hp.ne_nil)).trans (by
    rw [h1, zero_add]
    exact (transCost_le_of_subset rp.cost .rfl (Set.singleton_subset_iff.mpr
      hp.getLast_mem)).trans (transCost_le_of_walk rp.cost hp.ne_nil rfl rfl))

/-- Transition cost between two recurrent classes coincides with the point-to-point transition cost
between any pair of their members. -/
theorem transCost_eq_transCost_of_mem_recurrentClass [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) {Ω₁ Ω₂ : RecurrentClass P} {x y : S}
    (hx : x ∈ Ω₁.1) (hy : y ∈ Ω₂.1) :
    transCost rp.cost (Ω₁.1 : Set S) (Ω₂.1 : Set S) = transCost rp.cost {x} {y} := by
  refine le_antisymm
    (transCost_le_of_subset rp.cost (Set.singleton_subset_iff.mpr hx)
      (Set.singleton_subset_iff.mpr hy)) ?_
  rw [transCost_def]
  refine le_iInf fun ⟨p, hp⟩ ↦ ?_
  have h1 := transCost_eq_zero_of_posReaches rp (Ω₁.2.posReaches hx hp.head_mem)
  have h2 := transCost_eq_zero_of_posReaches rp (Ω₂.2.posReaches hp.getLast_mem hy)
  calc transCost rp.cost {x} {y}
      ≤ transCost rp.cost {x} {p.head hp.ne_nil} +
          transCost rp.cost {p.head hp.ne_nil} {y} :=
        transCost_triangle rp.cost x (p.head hp.ne_nil) y
    _ = transCost rp.cost {p.head hp.ne_nil} {y} := by rw [h1, zero_add]
    _ ≤ transCost rp.cost {p.head hp.ne_nil} {p.getLast hp.ne_nil} +
          transCost rp.cost {p.getLast hp.ne_nil} {y} :=
        transCost_triangle rp.cost (p.head hp.ne_nil) (p.getLast hp.ne_nil) y
    _ = transCost rp.cost {p.head hp.ne_nil} {p.getLast hp.ne_nil} := by rw [h2, add_zero]
    _ ≤ pathCost rp.cost p := transCost_le_of_walk rp.cost hp.ne_nil rfl rfl

/-- Transition cost from any member $x \in \Omega_1$ to a recurrent class $\Omega_2$ equals the
class-to-class transition cost from $\Omega_1$ to $\Omega_2$. -/
theorem transCost_singleton_left_eq_of_mem_recurrentClass [Fintype S] {P : Matrix S S ℝ}
    (rp : RegularPerturbation P) {Ω₁ Ω₂ : RecurrentClass P} {x : S} (hx : x ∈ Ω₁.1) :
    transCost rp.cost {x} (Ω₂.1 : Set S) = transCost rp.cost (Ω₁.1 : Set S) (Ω₂.1 : Set S) :=
  transCost_singleton_left_eq_of_mem_set rp hx (Ω₂.1 : Set S)

end PathsAndCosts

/-! ### 3. Class-level $\Omega$-trees and stochastic potential -/

namespace RegularPerturbation

section ClassTrees

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- Resistance cost of a class-level functional map $f : \mathrm{RecurrentClass}\,P \to
\mathrm{RecurrentClass}\,P$ rooted at $\Omega$: the sum of class-to-class transition costs
$\sum_{\Omega' \ne \Omega} c(\Omega', f(\Omega'))$. -/
noncomputable def classTreeCost (rp : RegularPerturbation P) (Ω : RecurrentClass P)
    (f : RecurrentClass P → RecurrentClass P) : ℝ≥0∞ := by
  classical
  exact arborescenceCost
    (fun Ω₁ Ω₂ : RecurrentClass P ↦ transCost rp.cost (Ω₁.1 : Set S) (Ω₂.1 : Set S)) Ω f

lemma classTreeCost_def (rp : RegularPerturbation P) (Ω : RecurrentClass P)
    (f : RecurrentClass P → RecurrentClass P) :
    rp.classTreeCost Ω f = by
      classical
      exact arborescenceCost
        (fun Ω₁ Ω₂ : RecurrentClass P ↦ transCost rp.cost (Ω₁.1 : Set S) (Ω₂.1 : Set S)) Ω f := by
  rfl

lemma classTreeCost_eq_sum (rp : RegularPerturbation P) (Ω : RecurrentClass P)
    (f : RecurrentClass P → RecurrentClass P)
    [instF : Fintype (RecurrentClass P)] [instD : DecidableEq (RecurrentClass P)] :
    rp.classTreeCost Ω f =
      ∑ Ω' ∈ univ.erase Ω, transCost rp.cost (Ω'.1 : Set S) ((f Ω').1 : Set S) := by
  have hsum : ∀ (iF₁ iF₂ : Fintype (RecurrentClass P))
      (iD₁ iD₂ : DecidableEq (RecurrentClass P)),
      @arborescenceCost (RecurrentClass P) iF₁ iD₁
        (fun Ω₁ Ω₂ ↦ transCost rp.cost (Ω₁.1 : Set S) (Ω₂.1 : Set S)) Ω f =
      @Finset.sum (RecurrentClass P) ℝ≥0∞ _ (@Finset.erase _ iD₂ (@Finset.univ _ iF₂) Ω)
        (fun Ω' ↦ transCost rp.cost (Ω'.1 : Set S) ((f Ω').1 : Set S)) := by
    intro iF₁ iF₂ iD₁ iD₂
    rw [@arborescenceCost_def _ iF₁ iD₁]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Ω'
    simp [@Finset.mem_erase _ iD₁, @Finset.mem_erase _ iD₂,
      @Finset.mem_univ _ iF₁, @Finset.mem_univ _ iF₂]
  unfold classTreeCost
  exact hsum _ instF _ instD

/-- **Stochastic potential** $\gamma(\Omega)$ of a recurrent class $\Omega$: minimum resistance
cost among all class-level $\Omega$-arborescences on `RecurrentClass P`. -/
noncomputable def stochasticPotential (rp : RegularPerturbation P) (Ω : RecurrentClass P) :
    ℝ≥0∞ :=
  ⨅ f : {f : RecurrentClass P → RecurrentClass P // Matrix.IsInArborescence Ω f},
    rp.classTreeCost Ω f.1
lemma stochasticPotential_def (rp : RegularPerturbation P) (Ω : RecurrentClass P) :
    rp.stochasticPotential Ω =
      ⨅ f : {f : RecurrentClass P → RecurrentClass P // Matrix.IsInArborescence Ω f},
        rp.classTreeCost Ω f.1 := by rfl
lemma stochasticPotential_le (rp : RegularPerturbation P) {Ω : RecurrentClass P}
    {f : RecurrentClass P → RecurrentClass P} (hf : Matrix.IsInArborescence Ω f) :
    rp.stochasticPotential Ω ≤ rp.classTreeCost Ω f :=
  iInf_le (fun g : {g // Matrix.IsInArborescence Ω g} ↦ rp.classTreeCost Ω g.1) ⟨f, hf⟩

/-- The stochastic potential of every recurrent class is finite. -/
theorem stochasticPotential_ne_top (rp : RegularPerturbation P) (Ω : RecurrentClass P) :
    rp.stochasticPotential Ω ≠ ⊤ := by
  classical
  let f₀ : RecurrentClass P → RecurrentClass P := fun _ ↦ Ω
  have hf₀ : Matrix.IsInArborescence Ω f₀ :=
    (Matrix.isInArborescence_iff Ω f₀).mpr ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩
  have hfin : rp.classTreeCost Ω f₀ ≠ ⊤ := by
    rw [rp.classTreeCost_eq_sum, ENNReal.sum_ne_top]
    exact fun Ω' _ ↦ transCost_ne_top_of_nonempty rp Ω'.2.nonempty Ω.2.nonempty
  exact ne_top_of_le_ne_top hfin (rp.stochasticPotential_le hf₀)

/-- Every recurrent class $\Omega$ admits a class-level $\Omega$-arborescence attaining its
stochastic potential $\gamma(\Omega)$. -/
theorem exists_classTree_eq_stochasticPotential (rp : RegularPerturbation P)
    (Ω : RecurrentClass P) :
    ∃ f : RecurrentClass P → RecurrentClass P,
      Matrix.IsInArborescence Ω f ∧ rp.classTreeCost Ω f = rp.stochasticPotential Ω := by
  classical
  let Arb := {f : RecurrentClass P → RecurrentClass P // Matrix.IsInArborescence Ω f}
  let f₀ : Arb :=
    ⟨fun _ ↦ Ω, (Matrix.isInArborescence_iff Ω (fun _ ↦ Ω)).mpr ⟨rfl, fun _ ↦ ⟨1, rfl⟩⟩⟩
  obtain ⟨⟨f, hf⟩, _, hmin⟩ :=
    exists_min_image (univ : Finset Arb) (fun g : Arb ↦ rp.classTreeCost Ω g.1) ⟨f₀, mem_univ f₀⟩
  exact ⟨f, hf, le_antisymm
    (by rw [stochasticPotential_def]; exact le_iInf fun g ↦ hmin g (mem_univ g))
    (rp.stochasticPotential_le hf)⟩

end ClassTrees

/-! ### 4. Young's Tree Compression Theorem -/

section GraphHelpers

private lemma sum_union_le_ennreal {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ≥0∞) : ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [insert_union, sum_insert ha]
    by_cases hat : a ∈ s ∪ t
    · rw [insert_eq_of_mem hat]; exact ih.trans (by rw [add_assoc]; exact le_add_self)
    · rw [sum_insert hat, add_assoc]; exact add_le_add_right ih (f a)

private lemma sum_biUnion_le_ennreal {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ≥0∞) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (sum_union_le_ennreal (t i) (s.biUnion t) f).trans (add_le_add_right ih _)

private def pathEdges {S : Type*} [DecidableEq S] : List S → Finset (S × S)
  | [] | [_] => ∅
  | x :: y :: rest => insert (x, y) (pathEdges (y :: rest))
private lemma sum_pathEdges_le_pathCost {S : Type*} [DecidableEq S] (c : S → S → ℝ≥0∞) :
    ∀ l : List S, ∑ e ∈ pathEdges l, c e.1 e.2 ≤ pathCost c l
  | [] | [_] => by simp [pathEdges]
  | x :: y :: rest => by
    rw [pathEdges, pathCost_cons_cons]
    have ih := sum_pathEdges_le_pathCost c (y :: rest)
    by_cases hmem : (x, y) ∈ pathEdges (y :: rest)
    · rw [insert_eq_of_mem hmem]; exact ih.trans le_add_self
    · rw [sum_insert hmem]; exact add_le_add_right ih (c x y)
private lemma reflTransGen_pathEdges {S : Type*} [DecidableEq S] :
    ∀ (l : List S) (hl : l ≠ []),
      Relation.ReflTransGen (fun u v ↦ (u, v) ∈ pathEdges l) (l.head hl) (l.getLast hl)
  | [], hl => absurd rfl hl
  | [_], _ => Relation.ReflTransGen.refl
  | x :: y :: rest, _ => by
    have hsub : ∀ u v, (u, v) ∈ pathEdges (y :: rest) → (u, v) ∈ pathEdges (x :: y :: rest) :=
      fun _ _ huv ↦ mem_insert_of_mem huv
    exact Relation.ReflTransGen.head (by simp [pathEdges])
      (Relation.ReflTransGen.mono hsub _ _
        (reflTransGen_pathEdges (y :: rest) (List.cons_ne_nil y rest)))
private def reachIn {S : Type*} (E : Finset (S × S)) (r : S) : ℕ → S → Prop
  | 0, z => z = r
  | k + 1, z => ∃ w, (z, w) ∈ E ∧ reachIn E r k w
private lemma exists_isInArborescence_subset_edges {S : Type*} (r : S) (E : Finset (S × S))
    (hreach : ∀ z : S, Relation.ReflTransGen (fun u v ↦ (u, v) ∈ E) z r) :
    ∃ g : S → S, Matrix.IsInArborescence r g ∧ ∀ z ≠ r, (z, g z) ∈ E := by
  classical
  have hreachN : ∀ z : S, ∃ k : ℕ, reachIn E r k z := fun z ↦ by
    induction hreach z using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | @head a b hab _ ih => obtain ⟨k, hk⟩ := ih; exact ⟨k + 1, b, hab, hk⟩
  let dist : S → ℕ := fun z ↦ Nat.find (hreachN z)
  have hstep : ∀ z : S, z ≠ r → ∃ w : S, (z, w) ∈ E ∧ dist w < dist z := fun z hzr ↦ by
    have hspec : reachIn E r (dist z) z := Nat.find_spec (hreachN z)
    have hdpos : 0 < dist z := by
      by_contra h0; have hd0 : dist z = 0 := by omega
      rw [hd0, reachIn] at hspec; exact hzr hspec
    rw [show dist z = (dist z - 1) + 1 by omega, reachIn] at hspec
    obtain ⟨w, hzw, hw⟩ := hspec
    exact ⟨w, hzw, Nat.lt_of_le_of_lt (Nat.find_min' (hreachN w) hw) (Nat.sub_lt hdpos Nat.one_pos)⟩
  let g : S → S := fun z ↦ if h : z = r then r else (hstep z h).choose
  have hg_edge : ∀ z ≠ r, (z, g z) ∈ E ∧ dist (g z) < dist z := fun z hzr ↦ by
    simpa [g, hzr] using (hstep z hzr).choose_spec
  have hg_reach : ∀ n : ℕ, ∀ z : S, dist z ≤ n → ∃ k : ℕ, g^[k] z = r := fun n ↦ by
    induction n with
    | zero => intro z hz; have hs : reachIn E r (dist z) z := Nat.find_spec (hreachN z)
              rw [Nat.eq_zero_of_le_zero hz, reachIn] at hs; exact ⟨0, hs⟩
    | succ n ih => intro z hz; by_cases hzr : z = r
                   · exact ⟨0, hzr⟩
                   · obtain ⟨k, hk⟩ := ih (g z) (by have := (hg_edge z hzr).2; omega)
                     exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
  exact ⟨g, (Matrix.isInArborescence_iff r g).mpr ⟨by simp [g], fun z ↦ hg_reach _ z le_rfl⟩,
    fun z hzr ↦ (hg_edge z hzr).1⟩
private lemma arborescenceCost_le_sum_edges {S : Type*} [Fintype S] [DecidableEq S]
    (c : S → S → ℝ≥0∞) {r : S} {g : S → S} {E : Finset (S × S)}
    (hsub : ∀ z ≠ r, (z, g z) ∈ E) : arborescenceCost c r g ≤ ∑ e ∈ E, c e.1 e.2 := by
  rw [arborescenceCost_def]
  have himg : (univ.erase r).image (fun z ↦ (z, g z)) ⊆ E := fun e he ↦ by
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he; exact hsub z (ne_of_mem_erase hz)
  have hsum_eq : ∑ e ∈ (univ.erase r).image (fun z ↦ (z, g z)), c e.1 e.2 =
      ∑ z ∈ univ.erase r, c z (g z) := sum_image fun _ _ _ _ h ↦ congrArg Prod.fst h
  exact hsum_eq ▸ sum_le_sum_of_subset himg
private lemma isInArborescence_iterate_ne_self {S : Type*} {r z : S} {g : S → S}
    (hg : Matrix.IsInArborescence r g) (hz : z ≠ r) {k : ℕ} (hk : 1 ≤ k) : g^[k] z ≠ z := by
  intro hfix
  have hmult : ∀ m : ℕ, g^[m * k] z = z := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hfix]
  obtain ⟨t, ht⟩ := ((Matrix.isInArborescence_iff r g).mp hg).2 z
  have hstay : ∀ s : ℕ, t ≤ s → g^[s] z = r := fun s hs ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs; rw [add_comm, Function.iterate_add_apply, ht]
    clear ht hs
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih, ((Matrix.isInArborescence_iff r g).mp hg).1]
  exact hz ((hmult (t + 1)).symm.trans
    (hstay ((t + 1) * k) (le_trans (Nat.le_succ t) (Nat.le_mul_of_pos_right _ hk))))

end GraphHelpers

section TreeCompression

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

/-- **Upper bound of Young's tree compression theorem**: for any recurrent class $\Omega$ and
state $x \in \Omega$, `rp.minStateTreeCost x ≤ rp.stochasticPotential Ω`. -/
theorem minStateTreeCost_le_stochasticPotential (rp : RegularPerturbation P) (Ω : RecurrentClass P)
    {x : S} (hx : x ∈ Ω.1) :
    rp.minStateTreeCost x ≤ rp.stochasticPotential Ω := by
  classical
  obtain ⟨f, hf, hfcost⟩ := rp.exists_classTree_eq_stochasticPotential Ω
  choose p hp_simple hp_cost using fun Ω' : RecurrentClass P ↦
    exists_isSimplePath_eq_transCost rp.cost Ω'.2.nonempty (f Ω').2.nonempty
  let E₀ : Finset (S × S) := univ.filter (fun e ↦ rp.cost e.1 e.2 = 0)
  let nonRoot : Finset (RecurrentClass P) := univ.erase Ω
  let E : Finset (S × S) := E₀ ∪ nonRoot.biUnion (fun Ω' ↦ pathEdges (p Ω'))
  have hcost_E : ∑ e ∈ E, rp.cost e.1 e.2 ≤ rp.stochasticPotential Ω := by
    have hE₀ : ∑ e ∈ E₀, rp.cost e.1 e.2 = 0 := sum_eq_zero fun _ he ↦ (mem_filter.mp he).2
    have hbi : ∑ e ∈ nonRoot.biUnion (fun Ω' ↦ pathEdges (p Ω')), rp.cost e.1 e.2 ≤
        rp.stochasticPotential Ω := calc
      _ ≤ ∑ Ω' ∈ nonRoot, ∑ e ∈ pathEdges (p Ω'), rp.cost e.1 e.2 := sum_biUnion_le_ennreal _ _ _
      _ ≤ ∑ Ω' ∈ nonRoot, pathCost rp.cost (p Ω') :=
          sum_le_sum fun Ω' _ ↦ sum_pathEdges_le_pathCost rp.cost (p Ω')
      _ = ∑ Ω' ∈ nonRoot, transCost rp.cost (Ω'.1 : Set S) ((f Ω').1 : Set S) :=
          sum_congr rfl fun Ω' _ ↦ hp_cost Ω'
      _ = rp.stochasticPotential Ω := (rp.classTreeCost_eq_sum Ω f).symm.trans hfcost
    exact (sum_union_le_ennreal _ _ _).trans ((add_le_add (le_of_eq hE₀) hbi).trans_eq (zero_add _))
  have hreach_pos : ∀ {u v : S}, PosReaches P u v →
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) u v := fun {u v} huv ↦
    Relation.ReflTransGen.mono
      (fun (a b : S) (hab : rp.cost a b = 0) ↦
        (mem_union_left _ (mem_filter.mpr ⟨mem_univ (a, b), hab⟩) : (a, b) ∈ E))
      u v ((posReaches_iff_cost_zero rp u v).mp huv)
  have hreach_class : ∀ k : ℕ, ∀ Ω' : RecurrentClass P, f^[k] Ω' = Ω →
      ∀ u ∈ Ω'.1, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) u x := by
    intro k
    induction k with
    | zero => intro Ω' hΩ' u hu; exact hreach_pos (Ω.2.posReaches ((hΩ' : Ω' = Ω) ▸ hu) hx)
    | succ k ih =>
      intro Ω' hΩ' u hu
      by_cases hEq : Ω' = Ω
      · exact hreach_pos (Ω.2.posReaches (hEq ▸ hu) hx)
      · have h1 := hreach_pos (Ω'.2.posReaches hu (hp_simple Ω').head_mem)
        have hsub : ∀ a b : S, (a, b) ∈ pathEdges (p Ω') → (a, b) ∈ E := fun _ _ hab ↦
          mem_union_right _ (mem_biUnion.mpr ⟨Ω', mem_erase.mpr ⟨hEq, mem_univ Ω'⟩, hab⟩)
        have h2 := Relation.ReflTransGen.mono hsub _ _
          (reflTransGen_pathEdges (p Ω') (hp_simple Ω').ne_nil)
        have h3 := ih (f Ω') (by simpa [Function.iterate_succ_apply] using hΩ')
          _ (hp_simple Ω').getLast_mem
        exact (h1.trans h2).trans h3
  have hreach_all : ∀ z : S, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) z x := fun z ↦ by
    obtain ⟨Ωz, hΩz, w, hw, hzw⟩ := exists_recurrentClass_reaches P z
    obtain ⟨k, hk⟩ := ((Matrix.isInArborescence_iff Ω f).mp hf).2 ⟨Ωz, hΩz⟩
    exact (hreach_pos hzw).trans (hreach_class k ⟨Ωz, hΩz⟩ hk w hw)
  obtain ⟨g, hg_arb, hg_sub⟩ := exists_isInArborescence_subset_edges x E hreach_all
  exact (rp.minStateTreeCost_le hg_arb).trans
    ((arborescenceCost_le_sum_edges rp.cost hg_sub).trans hcost_E)

private noncomputable def transientTargetSet (P : Matrix S S ℝ) (x : S) (g : S → S) : Finset S := by
  classical exact (univ.erase x).filter (fun u ↦ ¬ IsRecurrentState P (g u))
private lemma mem_transientTargetSet_iff {x : S} {g : S → S} {u : S} :
    u ∈ transientTargetSet P x g ↔ u ∈ univ.erase x ∧ ¬ IsRecurrentState P (g u) := by
  classical unfold transientTargetSet; exact mem_filter

private lemma rewire_reach_of_update {S : Type*} {x z w : S} {g g' : S → S}
    (hg : Matrix.IsInArborescence x g) (hw_reach : ∃ k : ℕ, g'^[k] w = x)
    (hother : ∀ u : S, (u = z ∨ g u = z) → g' u = w)
    (hsame : ∀ u : S, ¬ (u = z ∨ g u = z) → g' u = g u) :
    ∀ u : S, ∃ k : ℕ, g'^[k] u = x := fun u ↦ by
  obtain ⟨k, hk⟩ := ((Matrix.isInArborescence_iff x g).mp hg).2 u
  induction k generalizing u with
  | zero => exact ⟨0, hk⟩
  | succ k ih_k =>
    by_cases hcond : u = z ∨ g u = z
    · obtain ⟨kw, hkw⟩ := hw_reach
      exact ⟨kw + 1, by rw [Function.iterate_succ_apply, hother u hcond, hkw]⟩
    · obtain ⟨k', hk'⟩ := ih_k (g u) (by rwa [← Function.iterate_succ_apply])
      exact ⟨k' + 1, by rw [Function.iterate_succ_apply, hsame u hcond, hk']⟩

private lemma rewire_step_hits (rp : RegularPerturbation P) {x z w : S} {g : S → S}
    (hg : Matrix.IsInArborescence x g) (hz_not : ¬ IsRecurrentState P z)
    (hzx : z ≠ x) (hw_rec : IsRecurrentState P w)
    (hdzw : transCost rp.cost {z} {w} = 0) (hw_hits : ∃ m : ℕ, g^[m] w = z) :
    ∃ g' : S → S, Matrix.IsInArborescence x g' ∧
      arborescenceCost (fun u v ↦ transCost rp.cost {u} {v}) x g' ≤
        arborescenceCost (fun u v ↦ transCost rp.cost {u} {v}) x g ∧
      (transientTargetSet P x g').card < (transientTargetSet P x g).card := by
  classical
  let d : S → S → ℝ≥0∞ := fun u v ↦ transCost rp.cost {u} {v}
  have hdzw' : d z w = 0 := hdzw
  let m := Nat.find hw_hits
  have hm_spec : g^[m] w = z := Nat.find_spec hw_hits
  have hm_min : ∀ t < m, g^[t] w ≠ z := fun t ht ↦ Nat.find_min hw_hits ht
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Function.iterate_zero_apply] at hm_spec
    exact hz_not (hm_spec ▸ hw_rec)
  let y₁ : S := g^[m - 1] w
  have hy₁_eq : g y₁ = z := by
    have hstep := Function.iterate_succ_apply' g (m - 1) w
    have hm1 : (m - 1).succ = m := by omega
    rw [hm1, hm_spec] at hstep; exact hstep.symm
  have hy₁_ne_x : y₁ ≠ x := fun h ↦
    hzx (((Matrix.isInArborescence_iff x g).mp hg).1 ▸ h ▸ hy₁_eq).symm
  have hy₁_ne_z : y₁ ≠ z := fun h ↦ hg.ne_self_of_ne hzx (h ▸ hy₁_eq)
  let g' : S → S := fun u ↦ if u = y₁ then g z else if u = z ∨ g u = z then w else g u
  have hg'x : g' x = x := by
    simp [g', hy₁_ne_x.symm, hzx.symm, ((Matrix.isInArborescence_iff x g).mp hg).1]
  have hgz_nohit : ∀ t : ℕ, g'^[t] (g z) = g^[t] (g z) := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih_t =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih_t]
      have h1 : g^[t] (g z) ≠ y₁ := fun h ↦
        isInArborescence_iterate_ne_self hg hzx (Nat.succ_le_succ (Nat.zero_le _))
          (by rw [Function.iterate_succ_apply' g (t + 1) z, Function.iterate_succ_apply g t z, h,
            hy₁_eq])
      have h2 : g^[t] (g z) ≠ z := fun h ↦
        isInArborescence_iterate_ne_self hg hzx (Nat.succ_le_succ (Nat.zero_le _))
          (by rw [Function.iterate_succ_apply g t z, h])
      have h3 : g (g^[t] (g z)) ≠ z := fun h ↦
        isInArborescence_iterate_ne_self hg hzx (Nat.succ_le_succ (Nat.zero_le _))
          (by rw [Function.iterate_succ_apply' g (t + 1) z, Function.iterate_succ_apply g t z, h])
      simp [g', h1, h2, h3]
  have hy₁_reach : ∃ k : ℕ, g'^[k] y₁ = x :=
    let ⟨k, hk⟩ := ((Matrix.isInArborescence_iff x g).mp hg).2 (g z)
    ⟨k + 1, by rw [Function.iterate_succ_apply, show g' y₁ = g z by simp [g'], hgz_nohit k, hk]⟩
  have hw_reach_y₁ : g'^[m - 1] w = y₁ := by
    suffices hs : ∀ t : ℕ, t ≤ m - 1 → g'^[t] w = g^[t] w from hs (m - 1) le_rfl
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih_t =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih_t (Nat.le_of_succ_le ht)]
      have hne_gz : g (g^[t] w) ≠ z := fun h ↦
        hm_min (t + 1) (by omega) (by rw [Function.iterate_succ_apply', h])
      have hne_y₁ : g^[t] w ≠ y₁ := fun h ↦
        hm_min (t + 1) (by omega) (by rw [Function.iterate_succ_apply', h, hy₁_eq])
      simp [g', hne_y₁, hm_min t (by omega), hne_gz]
  have hw_reach : ∃ k : ℕ, g'^[k] w = x :=
    let ⟨k, hk⟩ := hy₁_reach; ⟨k + (m - 1), by rw [Function.iterate_add_apply, hw_reach_y₁, hk]⟩
  have hg'_reach : ∀ u : S, ∃ k : ℕ, g'^[k] u = x := fun u ↦ by
    by_cases huy₁ : u = y₁
    · exact huy₁ ▸ hy₁_reach
    · have hrest : ∀ v : S, v ≠ y₁ → (v = z ∨ g v = z → g' v = w) →
          (¬ (v = z ∨ g v = z) → g' v = g v) → ∃ k : ℕ, g'^[k] v = x := by
        intro v hv h1 h2
        obtain ⟨k, hk⟩ := ((Matrix.isInArborescence_iff x g).mp hg).2 v
        induction k generalizing v with
        | zero => exact ⟨0, hk⟩
        | succ k ih_k =>
          by_cases hcond : v = z ∨ g v = z
          · obtain ⟨kw, hkw⟩ := hw_reach
            exact ⟨kw + 1, by rw [Function.iterate_succ_apply, h1 hcond, hkw]⟩
          · by_cases hgvy₁ : g v = y₁
            · obtain ⟨ky, hky⟩ := hy₁_reach
              exact ⟨ky + 1, by rw [Function.iterate_succ_apply, h2 hcond, hgvy₁, hky]⟩
            · obtain ⟨k', hk'⟩ := ih_k (g v) hgvy₁
                (fun h ↦ by simp [g', hgvy₁, h]) (fun h ↦ by simp [g', hgvy₁, h])
                (by rwa [← Function.iterate_succ_apply])
              exact ⟨k' + 1, by rw [Function.iterate_succ_apply, h2 hcond, hk']⟩
      exact hrest u huy₁ (fun h ↦ by simp [g', huy₁, h]) (fun h ↦ by simp [g', huy₁, h])
  have hg'_cost : arborescenceCost d x g' ≤ arborescenceCost d x g := by
    rw [arborescenceCost_def, arborescenceCost_def]
    have hy₁_mem : y₁ ∈ univ.erase x := mem_erase.mpr ⟨hy₁_ne_x, mem_univ y₁⟩
    have hz_mem : z ∈ (univ.erase x).erase y₁ :=
      mem_erase.mpr ⟨hy₁_ne_z.symm, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩
    rw [← add_sum_erase _ _ hy₁_mem, ← add_sum_erase _ _ hz_mem,
      ← add_sum_erase (univ.erase x) (fun u ↦ d u (g u)) hy₁_mem,
      ← add_sum_erase ((univ.erase x).erase y₁) (fun u ↦ d u (g u)) hz_mem]
    have hpair : d y₁ (g' y₁) + d z (g' z) ≤ d y₁ (g y₁) + d z (g z) := by
      rw [show g' y₁ = g z by simp [g'], show g' z = w by simp [g', hy₁_ne_z.symm],
        hdzw', add_zero, hy₁_eq]
      exact transCost_triangle rp.cost y₁ z (g z)
    have hrest : ∑ u ∈ ((univ.erase x).erase y₁).erase z, d u (g' u) ≤
        ∑ u ∈ ((univ.erase x).erase y₁).erase z, d u (g u) :=
      sum_le_sum fun u hu ↦ by
        have huz : u ≠ z := ne_of_mem_erase hu
        have huy₁ : u ≠ y₁ := ne_of_mem_erase (mem_of_mem_erase hu)
        by_cases hgu : g u = z
        · rw [show g' u = w by simp [g', huy₁, hgu], hgu]
          exact (transCost_triangle rp.cost u z w).trans_eq (by rw [hdzw, add_zero])
        · rw [show g' u = g u by simp [g', huy₁, huz, hgu]]
    rw [← add_assoc, ← add_assoc]
    exact add_le_add hpair hrest
  have hlt : (transientTargetSet P x g').card < (transientTargetSet P x g).card := by
    let φ : S → S := fun u ↦ if u = y₁ then z else u
    have huz_ne : ∀ u ∈ transientTargetSet P x g', u ≠ z := fun u hu h ↦
      (mem_transientTargetSet_iff.mp hu).2
        (h ▸ (show g' z = w by simp [g', hy₁_ne_z.symm]) ▸ hw_rec)
    have hsub : (transientTargetSet P x g').image φ ⊂ transientTargetSet P x g := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        obtain ⟨hu_erase, hu_not⟩ := mem_transientTargetSet_iff.mp hu
        by_cases huy₁ : u = y₁
        · rw [show φ u = z by simp [φ, huy₁]]
          exact mem_transientTargetSet_iff.mpr
            ⟨mem_erase.mpr ⟨hzx, mem_univ z⟩, (show g' u = g z by simp [g', huy₁]) ▸ hu_not⟩
        · have hgu : g u ≠ z := fun h ↦
            hu_not ((show g' u = w by simp [g', huy₁, h]) ▸ hw_rec)
          rw [show φ u = u by simp [φ, huy₁]]
          exact mem_transientTargetSet_iff.mpr
            ⟨hu_erase, (show g' u = g u by simp [g', huy₁, huz_ne u hu, hgu]) ▸ hu_not⟩
      · have hy₁T : y₁ ∈ transientTargetSet P x g := mem_transientTargetSet_iff.mpr
          ⟨mem_erase.mpr ⟨hy₁_ne_x, mem_univ y₁⟩, hy₁_eq.symm ▸ hz_not⟩
        rw [← heq] at hy₁T
        obtain ⟨u, _, huφ⟩ := mem_image.mp hy₁T
        by_cases huy₁ : u = y₁
        · have hzy₁ : z = y₁ := by simpa [φ, huy₁] using huφ
          exact hy₁_ne_z hzy₁.symm
        · simp [φ, huy₁] at huφ
    have hinj : Set.InjOn φ (transientTargetSet P x g') := fun u hu v hv huv ↦ by
      by_cases huy₁ : u = y₁ <;> by_cases hvy₁ : v = y₁
      · exact huy₁.trans hvy₁.symm
      · simp only [φ, huy₁, ↓reduceIte, hvy₁] at huv; exact absurd huv.symm (huz_ne v hv)
      · simp only [φ, huy₁, ↓reduceIte, hvy₁] at huv; exact absurd huv (huz_ne u hu)
      · simpa [φ, huy₁, hvy₁] using huv
    exact card_image_of_injOn hinj ▸ card_lt_card hsub
  exact ⟨g', (Matrix.isInArborescence_iff x g').mpr ⟨hg'x, hg'_reach⟩, hg'_cost, hlt⟩

private lemma rewire_no_transient_targets (rp : RegularPerturbation P) (x : S)
    (hx_rec : IsRecurrentState P x) :
    ∀ N : ℕ, ∀ g : S → S, Matrix.IsInArborescence x g →
      (transientTargetSet P x g).card ≤ N →
      ∃ g₀ : S → S, Matrix.IsInArborescence x g₀ ∧
        arborescenceCost (fun u v ↦ transCost rp.cost {u} {v}) x g₀ ≤
          arborescenceCost (fun u v ↦ transCost rp.cost {u} {v}) x g ∧
        (transientTargetSet P x g₀).card = 0 := by
  classical
  let d : S → S → ℝ≥0∞ := fun u v ↦ transCost rp.cost {u} {v}
  intro N
  induction N with
  | zero => intro g hg hN; exact ⟨g, hg, le_rfl, Nat.eq_zero_of_le_zero hN⟩
  | succ N ih =>
    intro g hg hN
    by_cases hT0 : (transientTargetSet P x g).card = 0
    · exact ⟨g, hg, le_rfl, hT0⟩
    · obtain ⟨y₀, hy₀⟩ := card_pos.mp (Nat.pos_of_ne_zero hT0)
      obtain ⟨_, hz_not⟩ := mem_transientTargetSet_iff.mp hy₀
      set z := g y₀
      have hzx : z ≠ x := fun h ↦ hz_not (h ▸ hx_rec)
      obtain ⟨Ωw, hΩw, w, hw_mem, hzw_reach⟩ := exists_recurrentClass_reaches P z
      have hw_rec : IsRecurrentState P w := ⟨⟨Ωw, hΩw⟩, hw_mem⟩
      have hdzw : transCost rp.cost {z} {w} = 0 := transCost_eq_zero_of_posReaches rp hzw_reach
      by_cases hw_hits : ∃ m : ℕ, g^[m] w = z
      · obtain ⟨g', hg'_arb, hg'_cost, _⟩ :=
          rewire_step_hits rp hg hz_not hzx hw_rec hdzw hw_hits
        obtain ⟨g₀, hg₀_arb, hg₀_cost, hg₀_0⟩ := ih g' hg'_arb (by omega)
        exact ⟨g₀, hg₀_arb, hg₀_cost.trans hg'_cost, hg₀_0⟩
      · push Not at hw_hits
        let g' : S → S := fun u ↦ if u = z ∨ g u = z then w else g u
        have hg'x : g' x = x := by
          simp [g', hzx.symm, ((Matrix.isInArborescence_iff x g).mp hg).1]
        have hw_nohit : ∀ t : ℕ, g'^[t] w = g^[t] w := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t ih_t =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih_t]
            simp [g', hw_hits t, Function.iterate_succ_apply' g t w ▸ hw_hits (t + 1)]
        have hw_reach : ∃ k : ℕ, g'^[k] w = x :=
          let ⟨k, hk⟩ := ((Matrix.isInArborescence_iff x g).mp hg).2 w
          ⟨k, by rw [hw_nohit k, hk]⟩
        have hg'_reach := rewire_reach_of_update (z := z) hg hw_reach
          (fun u h ↦ by simp [g', h]) (fun u h ↦ by simp [g', h])
        have hg'_arb : Matrix.IsInArborescence x g' :=
          (Matrix.isInArborescence_iff x g').mpr ⟨hg'x, hg'_reach⟩
        have hg'_cost : arborescenceCost d x g' ≤ arborescenceCost d x g := by
          rw [arborescenceCost_def, arborescenceCost_def]
          refine sum_le_sum fun u _ ↦ ?_
          by_cases huz : u = z
          · subst huz; simp [g', d, hdzw]
          · by_cases hgu : g u = z
            · rw [show g' u = w by simp [g', huz, hgu], hgu]
              exact (transCost_triangle rp.cost u z w).trans_eq (by rw [hdzw, add_zero])
            · simp [g', huz, hgu]
        have hlt : (transientTargetSet P x g').card < (transientTargetSet P x g).card := by
          refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩)
          · obtain ⟨hu_erase, hu_not⟩ := mem_transientTargetSet_iff.mp hu
            have hcond : ¬ (u = z ∨ g u = z) := fun h ↦
              hu_not ((show g' u = w by simp [g', h]) ▸ hw_rec)
            exact mem_transientTargetSet_iff.mpr
              ⟨hu_erase, (show g' u = g u by simp [g', hcond]) ▸ hu_not⟩
          · rw [← heq] at hy₀
            exact (mem_transientTargetSet_iff.mp hy₀).2 ((show g' y₀ = w by simp [g', z]) ▸ hw_rec)
        obtain ⟨g₀, hg₀_arb, hg₀_cost, hg₀_0⟩ := ih g' hg'_arb (by omega)
        exact ⟨g₀, hg₀_arb, hg₀_cost.trans hg'_cost, hg₀_0⟩

/-- **Lower bound of Young's tree compression theorem**: for any recurrent class $\Omega$ and
state $x \in \Omega$, `rp.stochasticPotential Ω ≤ rp.minStateTreeCost x`. -/
theorem stochasticPotential_le_minStateTreeCost (rp : RegularPerturbation P) (Ω : RecurrentClass P)
    {x : S} (hx : x ∈ Ω.1) :
    rp.stochasticPotential Ω ≤ rp.minStateTreeCost x := by
  classical
  let d : S → S → ℝ≥0∞ := fun u v ↦ transCost rp.cost {u} {v}
  obtain ⟨g, hg_arb, hg_min⟩ := rp.exists_isInArborescence_eq_minStateTreeCost x
  obtain ⟨g₀, hg₀_arb, hg₀_cost, hg₀_0⟩ :=
    rewire_no_transient_targets rp x ⟨Ω, hx⟩ _ g hg_arb le_rfl
  have hg₀_rec : ∀ u : S, IsRecurrentState P (g₀ u) := fun u ↦ by
    by_cases hux : u = x
    · rw [hux, ((Matrix.isInArborescence_iff x g₀).mp hg₀_arb).1]; exact ⟨Ω, hx⟩
    · by_contra hnot
      have hmem := mem_transientTargetSet_iff.mpr ⟨mem_erase.mpr ⟨hux, mem_univ u⟩, hnot⟩
      exact absurd hg₀_0 (card_pos.mpr ⟨u, hmem⟩).ne'
  have hclass_hit : ∀ Ω' : RecurrentClass P, ∃ k : ℕ, ∃ u ∈ Ω'.1, g₀^[k] u = x := fun Ω' ↦
    let ⟨u, hu⟩ := Ω'.2.nonempty
    let ⟨k, hk⟩ := ((Matrix.isInArborescence_iff x g₀).mp hg₀_arb).2 u
    ⟨k, u, hu, hk⟩
  let classHit : RecurrentClass P → ℕ := fun Ω' ↦ Nat.find (hclass_hit Ω')
  let exitPt : RecurrentClass P → S := fun Ω' ↦ (Nat.find_spec (hclass_hit Ω')).choose
  have hexitPt_mem : ∀ Ω', exitPt Ω' ∈ Ω'.1 :=
    fun Ω' ↦ (Nat.find_spec (hclass_hit Ω')).choose_spec.1
  have hexitPt_hit : ∀ Ω', g₀^[classHit Ω'] (exitPt Ω') = x :=
    fun Ω' ↦ (Nat.find_spec (hclass_hit Ω')).choose_spec.2
  let f : RecurrentClass P → RecurrentClass P := fun Ω' ↦
    if Ω' = Ω then Ω else (hg₀_rec (exitPt Ω')).choose
  have hf_step_mem : ∀ {Ω' : RecurrentClass P}, Ω' ≠ Ω → g₀ (exitPt Ω') ∈ (f Ω').1 :=
    fun {Ω'} hne ↦ by simpa [f, hne] using (hg₀_rec (exitPt Ω')).choose_spec
  have hf_dec : ∀ {Ω' : RecurrentClass P}, Ω' ≠ Ω → classHit (f Ω') < classHit Ω' := by
    intro Ω' hne
    have hne_x : exitPt Ω' ≠ x := fun heq ↦
      hne (eq_of_mem_recurrentClass (hexitPt_mem Ω') (heq ▸ hx))
    have hpos : 0 < classHit Ω' := by
      by_contra h0; have hc0 : classHit Ω' = 0 := by omega
      have hhit := hexitPt_hit Ω'; rw [hc0, Function.iterate_zero_apply] at hhit; exact hne_x hhit
    set k := classHit Ω' - 1
    have hhit : g₀^[k] (g₀ (exitPt Ω')) = x := by
      have hstep := Function.iterate_succ_apply g₀ k (exitPt Ω')
      rw [show k.succ = classHit Ω' by omega, hexitPt_hit Ω'] at hstep; exact hstep.symm
    have hk_le : classHit (f Ω') ≤ k :=
      Nat.find_min' (hclass_hit (f Ω')) ⟨g₀ (exitPt Ω'), hf_step_mem hne, hhit⟩
    omega
  have hf_reach : ∀ n : ℕ, ∀ Ω' : RecurrentClass P, classHit Ω' ≤ n →
      ∃ m : ℕ, f^[m] Ω' = Ω := by
    intro n
    induction n with
    | zero =>
      intro Ω' hle
      by_cases hEq : Ω' = Ω
      · exact ⟨0, hEq⟩
      · have := hf_dec hEq; omega
    | succ n ih =>
      intro Ω' hle
      by_cases hEq : Ω' = Ω
      · exact ⟨0, hEq⟩
      · obtain ⟨m, hm⟩ := ih (f Ω') (by have := hf_dec hEq; omega)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply, hm]⟩
  have hf_arb : Matrix.IsInArborescence Ω f :=
    (Matrix.isInArborescence_iff Ω f).mpr ⟨by simp [f], fun Ω' ↦ hf_reach _ Ω' le_rfl⟩
  let nonRoot : Finset (RecurrentClass P) := univ.erase Ω
  have hinj : ∀ Ω₁ ∈ nonRoot, ∀ Ω₂ ∈ nonRoot, exitPt Ω₁ = exitPt Ω₂ → Ω₁ = Ω₂ :=
    fun Ω₁ _ Ω₂ _ heq ↦ eq_of_mem_recurrentClass (hexitPt_mem Ω₁) (heq ▸ hexitPt_mem Ω₂)
  have himg : nonRoot.image exitPt ⊆ univ.erase x := fun u hu ↦ by
    obtain ⟨Ω', hΩ', rfl⟩ := mem_image.mp hu
    exact mem_erase.mpr
      ⟨fun heq ↦ ne_of_mem_erase hΩ' (eq_of_mem_recurrentClass (hexitPt_mem Ω') (heq ▸ hx)),
        mem_univ _⟩
  have hsum_img := sum_image (f := fun u ↦ d u (g₀ u)) hinj
  calc rp.stochasticPotential Ω
      ≤ rp.classTreeCost Ω f := rp.stochasticPotential_le hf_arb
    _ = ∑ Ω' ∈ nonRoot, transCost rp.cost (Ω'.1 : Set S) ((f Ω').1 : Set S) :=
        rp.classTreeCost_eq_sum Ω f
    _ = ∑ Ω' ∈ nonRoot, d (exitPt Ω') (g₀ (exitPt Ω')) :=
        sum_congr rfl fun Ω' hΩ' ↦ transCost_eq_transCost_of_mem_recurrentClass rp
          (hexitPt_mem Ω') (hf_step_mem (ne_of_mem_erase hΩ'))
    _ = ∑ u ∈ nonRoot.image exitPt, d u (g₀ u) := hsum_img.symm
    _ ≤ arborescenceCost d x g₀ := by rw [arborescenceCost_def]; exact sum_le_sum_of_subset himg
    _ ≤ arborescenceCost d x g := hg₀_cost
    _ ≤ rp.minStateTreeCost x := by
        rw [← hg_min, arborescenceCost_def, arborescenceCost_def]
        exact sum_le_sum fun u _ ↦ transCost_singleton_le_cost rp.cost u (g u)

/-- **Young's tree compression theorem**: for every recurrent class $\Omega$ and every state
$x \in \Omega$, the minimum state-level in-arborescence cost at $x$ equals the stochastic potential
$\gamma(\Omega)$. -/
theorem minStateTreeCost_eq_stochasticPotential (rp : RegularPerturbation P) (Ω : RecurrentClass P)
    {x : S} (hx : x ∈ Ω.1) :
    rp.minStateTreeCost x = rp.stochasticPotential Ω :=
  le_antisymm (rp.minStateTreeCost_le_stochasticPotential Ω hx)
    (rp.stochasticPotential_le_minStateTreeCost Ω hx)

/-- Every transient state $x$ has minimum state-level arborescence cost strictly larger than the
stochastic potential of some recurrent class reachable from $x$. -/
theorem stochasticPotential_lt_minStateTreeCost_of_not_recurrent (rp : RegularPerturbation P)
    {x : S} (hx : ¬ IsRecurrentState P x) :
    ∃ Ω : RecurrentClass P, rp.stochasticPotential Ω < rp.minStateTreeCost x := by
  classical
  obtain ⟨Ωraw, hΩraw, y₀, hy₀, hxy₀⟩ := exists_recurrentClass_reaches P x
  let Ω : RecurrentClass P := ⟨Ωraw, hΩraw⟩
  have hx_not : x ∉ Ω.1 := fun hmem ↦ hx ⟨Ω, hmem⟩
  obtain ⟨g, hg_arb, hg_min⟩ := rp.exists_isInArborescence_eq_minStateTreeCost x
  have hfin : arborescenceCost rp.cost x g ≠ ⊤ := hg_min.symm ▸ rp.minStateTreeCost_ne_top x
  have hexit : ∀ k : ℕ, ∀ y : S, y ∈ Ω.1 → g^[k] y = x → ∃ u ∈ Ω.1, g u ∉ Ω.1 := fun k ↦ by
    induction k with
    | zero => exact fun y hy hk ↦ absurd (hk ▸ hy) hx_not
    | succ k ih =>
      intro y hy hk
      by_cases hgy : g y ∈ Ω.1
      · exact ih (g y) hgy (by simpa [Function.iterate_succ_apply] using hk)
      · exact ⟨y, hy, hgy⟩
  obtain ⟨ky, hky⟩ := ((Matrix.isInArborescence_iff x g).mp hg_arb).2 y₀
  obtain ⟨u, hu_mem, hgu_not⟩ := hexit ky y₀ hy₀ hky
  have hu_pos : 0 < rp.cost u (g u) := pos_iff_ne_zero.mpr
    (mt (rp.cost_eq_zero_iff_base_pos u (g u)).mp (fun hP ↦ hgu_not (Ω.2.mem_of_pos hu_mem hP)))
  let E₀ : Finset (S × S) := univ.filter (fun e ↦ rp.cost e.1 e.2 = 0)
  let E : Finset (S × S) := ((univ.erase x).erase u).image (fun z ↦ (z, g z)) ∪ E₀
  have hxu_reach : Relation.ReflTransGen (fun s t ↦ (s, t) ∈ E) x u :=
    Relation.ReflTransGen.mono
      (fun (s t : S) (hst : rp.cost s t = 0) ↦
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ (s, t), hst⟩) : (s, t) ∈ E))
      x u ((posReaches_iff_cost_zero rp x u).mp (hxy₀.trans (Ω.2.posReaches hy₀ hu_mem)))
  have hreach_all : ∀ z : S, Relation.ReflTransGen (fun s t ↦ (s, t) ∈ E) z u := fun z ↦ by
    obtain ⟨k, hk⟩ := ((Matrix.isInArborescence_iff x g).mp hg_arb).2 z
    induction k generalizing z with
    | zero => rw [Function.iterate_zero_apply] at hk; rwa [hk]
    | succ k ih =>
      by_cases hzu : z = u; · rw [hzu]
      · by_cases hzx : z = x; · rwa [hzx]
        · exact Relation.ReflTransGen.head
            (mem_union_left _ (mem_image.mpr
              ⟨z, mem_erase.mpr ⟨hzu, mem_erase.mpr ⟨hzx, mem_univ z⟩⟩, rfl⟩))
            (ih (g z) (by simpa [Function.iterate_succ_apply] using hk))
  obtain ⟨g', hg'_arb, hg'_sub⟩ := exists_isInArborescence_subset_edges u E hreach_all
  have hE₀ : ∑ e ∈ E₀, rp.cost e.1 e.2 = 0 := sum_eq_zero fun _ he ↦ (mem_filter.mp he).2
  have hE_cost : ∑ e ∈ E, rp.cost e.1 e.2 ≤ ∑ z ∈ (univ.erase x).erase u, rp.cost z (g z) := by
    calc ∑ e ∈ E, rp.cost e.1 e.2
        ≤ ∑ e ∈ ((univ.erase x).erase u).image (fun z ↦ (z, g z)), rp.cost e.1 e.2 +
            ∑ e ∈ E₀, rp.cost e.1 e.2 := sum_union_le_ennreal _ _ _
      _ = ∑ z ∈ (univ.erase x).erase u, rp.cost z (g z) := by
          rw [sum_image (f := fun e : S × S ↦ rp.cost e.1 e.2)
            (fun _ _ _ _ h ↦ congrArg Prod.fst h), hE₀, add_zero]
  have hu_erase : u ∈ univ.erase x := mem_erase.mpr ⟨fun h ↦ hx_not (h ▸ hu_mem), mem_univ u⟩
  have hsum_split : rp.cost u (g u) + ∑ z ∈ (univ.erase x).erase u, rp.cost z (g z) =
      arborescenceCost rp.cost x g := by
    rw [arborescenceCost_def, add_sum_erase (univ.erase x) (fun z ↦ rp.cost z (g z)) hu_erase]
  have hrem_lt : ∑ z ∈ (univ.erase x).erase u, rp.cost z (g z) < arborescenceCost rp.cost x g := by
    rw [← hsum_split, add_comm]
    exact ENNReal.lt_add_right (ENNReal.add_ne_top.mp (hsum_split.trans_ne hfin)).2 hu_pos.ne'
  refine ⟨Ω, ?_⟩
  calc rp.stochasticPotential Ω
      = rp.minStateTreeCost u := (rp.minStateTreeCost_eq_stochasticPotential Ω hu_mem).symm
    _ ≤ arborescenceCost rp.cost u g' := rp.minStateTreeCost_le hg'_arb
    _ ≤ ∑ e ∈ E, rp.cost e.1 e.2 := arborescenceCost_le_sum_edges rp.cost hg'_sub
    _ ≤ ∑ z ∈ (univ.erase x).erase u, rp.cost z (g z) := hE_cost
    _ < arborescenceCost rp.cost x g := hrem_lt
    _ = rp.minStateTreeCost x := hg_min

/-- Every transient state receives limiting stationary probability $0$. -/
theorem limitDist_eq_zero_of_not_isRecurrentState [Nonempty S] (rp : RegularPerturbation P)
    {x : S} (hx : ¬ IsRecurrentState P x) : rp.limitDist x = 0 := by
  obtain ⟨Ω, hlt⟩ := rp.stochasticPotential_lt_minStateTreeCost_of_not_recurrent hx
  obtain ⟨y, hy⟩ := Ω.2.nonempty
  exact (rp.limitDist_eq_zero_iff_globalMinTreeCost_lt x).mpr
    ((rp.globalMinTreeCost_le y).trans_lt (rp.minStateTreeCost_eq_stochasticPotential Ω hy ▸ hlt))
/-- Every stochastically stable state is recurrent. -/
theorem isRecurrentState_of_isStochasticallyStable [Nonempty S] (rp : RegularPerturbation P)
    {x : S} (hx : rp.IsStochasticallyStable x) : IsRecurrentState P x := by
  by_contra hnot
  have h0 := rp.limitDist_eq_zero_of_not_isRecurrentState hnot
  rw [rp.isStochasticallyStable_iff, h0] at hx; exact lt_irrefl 0 hx
/-- The global minimum state-level arborescence cost equals the global minimum stochastic potential
across all recurrent classes. -/
theorem globalMinTreeCost_eq_iInf_stochasticPotential [Nonempty S] (rp : RegularPerturbation P) :
    rp.globalMinTreeCost = ⨅ Ω : RecurrentClass P, rp.stochasticPotential Ω := by
  refine le_antisymm (le_iInf fun Ω ↦ ?_) ?_
  · obtain ⟨y, hy⟩ := Ω.2.nonempty
    exact (rp.globalMinTreeCost_le y).trans_eq (rp.minStateTreeCost_eq_stochasticPotential Ω hy)
  · obtain ⟨x, hx⟩ := rp.exists_eq_globalMinTreeCost
    obtain ⟨Ω, hmem⟩ := rp.isRecurrentState_of_isStochasticallyStable
      ((rp.isStochasticallyStable_iff_minStateTreeCost_eq_min x).mpr hx)
    exact (iInf_le _ Ω).trans_eq ((rp.minStateTreeCost_eq_stochasticPotential Ω hmem).symm.trans hx)
lemma isStochasticallyStable_iff_of_mem_recurrentClass [Nonempty S] (rp : RegularPerturbation P)
    (Ω : RecurrentClass P) {x y : S} (hx : x ∈ Ω.1) (hy : y ∈ Ω.1) :
    rp.IsStochasticallyStable x ↔ rp.IsStochasticallyStable y := by
  rw [rp.isStochasticallyStable_iff_minStateTreeCost_eq_min,
    rp.isStochasticallyStable_iff_minStateTreeCost_eq_min,
    rp.minStateTreeCost_eq_stochasticPotential Ω hx,
    rp.minStateTreeCost_eq_stochasticPotential Ω hy]
/-- A recurrent class $\Omega$ is a stochastically stable set if and only if at least one of its
states is stochastically stable. -/
theorem isStochasticallyStable_iff_mem_of_isRecurrentClass [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) :
    rp.IsStochasticallyStableSet (Ω.1 : Set S) ↔ ∃ x ∈ Ω.1, rp.IsStochasticallyStable x := by
  rw [rp.isStochasticallyStableSet_iff]
  exact ⟨fun ⟨⟨x, hx⟩, hall⟩ ↦ ⟨x, hx, hall x hx⟩, fun ⟨x, hx, hst⟩ ↦
    ⟨Ω.2.nonempty, fun y hy ↦
      (rp.isStochasticallyStable_iff_of_mem_recurrentClass Ω hy hx).mpr hst⟩⟩
/-- A state $x$ in a recurrent class $\Omega$ is stochastically stable if and only if $\Omega$
minimizes `rp.stochasticPotential` over all recurrent classes. -/
theorem isStochasticallyStable_of_mem_recurrentClass_iff_min_stochasticPotential [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) {x : S} (hx : x ∈ Ω.1) :
    rp.IsStochasticallyStable x ↔
      ∀ Ω' : RecurrentClass P, rp.stochasticPotential Ω ≤ rp.stochasticPotential Ω' := by
  rw [rp.isStochasticallyStable_iff_minStateTreeCost_eq_min,
    rp.minStateTreeCost_eq_stochasticPotential Ω hx,
    rp.globalMinTreeCost_eq_iInf_stochasticPotential]
  exact ⟨fun heq Ω' ↦ heq ▸ iInf_le _ Ω', fun hmin ↦ le_antisymm (le_iInf hmin) (iInf_le _ Ω)⟩
/-- **Young's theorem on stochastically stable recurrent classes**: a recurrent class $\Omega$ is a
stochastically stable set if and only if it minimizes `rp.stochasticPotential` among all recurrent
classes. -/
theorem isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential [Nonempty S]
    (rp : RegularPerturbation P) (Ω : RecurrentClass P) :
    rp.IsStochasticallyStableSet (Ω.1 : Set S) ↔
      ∀ Ω' : RecurrentClass P, rp.stochasticPotential Ω ≤ rp.stochasticPotential Ω' := by
  rw [rp.isStochasticallyStable_iff_mem_of_isRecurrentClass]
  obtain ⟨x, hx⟩ := Ω.2.nonempty
  exact ⟨fun ⟨_, hy, hst⟩ ↦
    (rp.isStochasticallyStable_of_mem_recurrentClass_iff_min_stochasticPotential Ω hy).mp hst,
    fun hmin ↦ ⟨x, hx,
      (rp.isStochasticallyStable_of_mem_recurrentClass_iff_min_stochasticPotential Ω hx).mpr hmin⟩⟩
/-- A recurrent class $\Omega$ receives strictly positive total limiting probability
$\sum_{x \in \Omega} \mu^*(x) > 0$ if and only if it minimizes `rp.stochasticPotential`. -/
theorem sum_limitDist_recurrentClass_pos_iff [Nonempty S] (rp : RegularPerturbation P)
    (Ω : RecurrentClass P) :
    0 < ∑ x ∈ Ω.1, rp.limitDist x ↔
      ∀ Ω' : RecurrentClass P, rp.stochasticPotential Ω ≤ rp.stochasticPotential Ω' := by
  rw [← rp.isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential Ω,
    rp.isStochasticallyStable_iff_mem_of_isRecurrentClass,
    sum_pos_iff_of_nonneg fun x _ ↦ rp.isProbDist_limitDist.nonneg x]
  simp only [rp.isStochasticallyStable_iff]
/-- The maximal stochastically stable set equals the nonempty union of all recurrent classes
minimizing `rp.stochasticPotential`. -/
theorem maxStochasticallyStableSet_eq_biUnion_min_recurrentClasses [Nonempty S]
    (rp : RegularPerturbation P) :
    rp.maxStochasticallyStableSet =
      ⋃ (Ω : RecurrentClass P)
        (_ : ∀ Ω' : RecurrentClass P, rp.stochasticPotential Ω ≤ rp.stochasticPotential Ω'),
        (Ω.1 : Set S) := by
  ext x
  rw [rp.mem_maxStochasticallyStableSet_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨Ω, hmem⟩ := rp.isRecurrentState_of_isStochasticallyStable hx
    exact Set.mem_iUnion₂.mpr ⟨Ω,
      (rp.isStochasticallyStable_of_mem_recurrentClass_iff_min_stochasticPotential Ω hmem).mp hx,
      hmem⟩
  · obtain ⟨Ω, hmin, hmem⟩ := Set.mem_iUnion₂.mp hx
    exact (rp.isStochasticallyStable_of_mem_recurrentClass_iff_min_stochasticPotential Ω hmem).mpr
      hmin

end TreeCompression

end RegularPerturbation

/-! ### 5. Concrete witnesses on `Fin 2` -/

section Witnesses

lemma isRecurrentClass_one_singleton_fin_two (i : Fin 2) :
    IsRecurrentClass (1 : Matrix (Fin 2) (Fin 2) ℝ) {i} := by
  refine ⟨⟨i, mem_singleton_self i⟩, fun x hx y hpos ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [mem_singleton] at hx; subst hx
    by_cases hxy : x = y
    · exact mem_singleton.mpr hxy.symm
    · simp [hxy] at hpos
  · rw [mem_singleton] at hx hy; subst hx hy; exact PosReaches.refl _ _

/-- Positive witness on `Fin 2`: in `finTwoRegularPerturbation`, the recurrent class `{0}` is a
stochastically stable set, `{1}` is not, and $\gamma(\{0\}) < \gamma(\{1\})$. -/
private theorem finTwoRegularPerturbation_recurrentClass_witness :
    let Ω₀ : RecurrentClass (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨{0}, isRecurrentClass_one_singleton_fin_two 0⟩
    let Ω₁ : RecurrentClass (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨{1}, isRecurrentClass_one_singleton_fin_two 1⟩
    finTwoRegularPerturbation.IsStochasticallyStableSet (Ω₀.1 : Set (Fin 2)) ∧
      ¬ finTwoRegularPerturbation.IsStochasticallyStableSet (Ω₁.1 : Set (Fin 2)) ∧
      finTwoRegularPerturbation.stochasticPotential Ω₀ <
        finTwoRegularPerturbation.stochasticPotential Ω₁ := by
  intro Ω₀ Ω₁
  have h0 : finTwoRegularPerturbation.IsStochasticallyStableSet (Ω₀.1 : Set (Fin 2)) :=
    (finTwoRegularPerturbation.isStochasticallyStable_iff_mem_of_isRecurrentClass Ω₀).mpr
      ⟨0, mem_singleton_self 0, isStochasticallyStable_finTwoRegularPerturbation_zero⟩
  have h1 : ¬ finTwoRegularPerturbation.IsStochasticallyStableSet (Ω₁.1 : Set (Fin 2)) := by
    rw [finTwoRegularPerturbation.isStochasticallyStable_iff_mem_of_isRecurrentClass Ω₁]
    rintro ⟨x, hx, hst⟩; rw [mem_singleton] at hx; subst hx
    exact not_isStochasticallyStable_finTwoRegularPerturbation_one hst
  have hnot1 := mt
    (finTwoRegularPerturbation.isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential
      Ω₁).mpr h1
  push Not at hnot1
  obtain ⟨Ω', hΩ'⟩ := hnot1
  exact ⟨h0, h1, lt_of_le_of_lt
    ((finTwoRegularPerturbation.isStochasticallyStableSet_recurrentClass_iff_min_stochasticPotential
      Ω₀).mp h0 Ω') hΩ'⟩

/-- Transient-state witness on `Fin 2`: for the absorbing transition matrix sending every state to
`1`, state `0` is transient while `{1}` is a recurrent class. -/
theorem exists_transient_state_fin_two :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
    IsRecurrentClass P {1} ∧ ¬ IsRecurrentState P 0 := by
  intro P
  have hΩ : IsRecurrentClass P {1} := by
    refine ⟨⟨1, mem_singleton_self 1⟩, fun _ _ y hpos ↦ ?_, fun x hx y hy ↦ ?_⟩
    · fin_cases y <;> [simp [P] at hpos; exact mem_singleton_self 1]
    · rw [mem_singleton] at hx hy; subst hx hy; exact PosReaches.refl P 1
  refine ⟨hΩ, fun ⟨Ω, h0⟩ ↦ ?_⟩
  have hEq : Ω.1 = {1} := Ω.2.eq_of_mem hΩ (Ω.2.mem_of_pos h0 (by simp [P])) (mem_singleton_self 1)
  have h0' : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := hEq ▸ h0
  simp at h0'

end Witnesses

end PaperLib.ProbabilityTheory
