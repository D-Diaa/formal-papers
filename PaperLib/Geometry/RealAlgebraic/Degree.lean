module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Set.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Degree-Bounded Closed Semi-Algebraic Sets in Euclidean Space

Develops the theory of closed degree-bounded semi-algebraic subsets $S \subseteq \mathbb{R}^b$
(`Fin b → ℝ`) and their minimal semi-algebraic degree under standard Lean axioms, following
Chapter 9 of Bourgain (2005), *Green's Function Estimates for Lattice Schrödinger Operators and
Applications*. A set $S \subseteq \mathbb{R}^b$ has semi-algebraic degree at most $B$ if it admits
a finite Boolean presentation
$$S = \bigcup_{j=1}^m \bigcap_{\ell \in L_j}
  \{x \in \mathbb{R}^b : P_\ell(x) \,\varsigma_{j\ell}\, 0\}$$
with $\varsigma_{j\ell} \in \{\ge, \le, =\}$, polynomials $P_1, \dots, P_s \in
\mathbb{R}[X_1, \dots, X_b]$ of total degree at most $d$, and $s d \le B$.

## Main declarations

* `PaperLib.Semialgebraic.PolySignRel`, `PaperLib.Semialgebraic.PolySignRel.eval`:
  closed polynomial sign comparison relations $\{\ge, \le, =\}$ against $0 \in \mathbb{R}$.
* `PaperLib.Semialgebraic.IsWithDegree`, `PaperLib.Semialgebraic.degree`:
  closed semi-algebraic representations of degree bound $B$ in $\mathbb{R}^b$ and the minimal
  semi-algebraic degree
  $\mathrm{deg}(S) = \inf\{B \in \mathbb{N} : \mathrm{IsWithDegree}\, b\, B\, S\}$.
* `PaperLib.Semialgebraic.IsWithDegree.isSemialgebraic`,
  `PaperLib.Semialgebraic.IsWithDegree.isClosed`, `PaperLib.Semialgebraic.IsWithDegree.union`,
  `PaperLib.Semialgebraic.IsWithDegree.inter`:
  compatibility with `TauCeti.IsSemialgebraic`, topological closedness, and finite union and
  intersection closure with explicit degree bounds.
* `PaperLib.Semialgebraic.eq_empty_or_eq_univ_of_isWithDegree_zero`,
  `PaperLib.Semialgebraic.eq_empty_of_subset_Icc_of_isWithDegree_zero`,
  `PaperLib.Semialgebraic.subsingleton_of_subset_Icc_of_isWithDegree_one_dim_one`,
  `PaperLib.Semialgebraic.eq_empty_of_subset_Icc_of_isWithDegree_one_of_two_le`,
  `PaperLib.Semialgebraic.two_le_of_subset_Icc_of_nonempty_of_two_le`:
  complete low-degree ($B \le 1$) classification of semi-algebraic subsets of $[0, 1]^b$, showing
  in particular that every nonempty subset of $[0, 1]^b$ in dimension $b \ge 2$ has degree at
  least $2$.
* `PaperLib.Semialgebraic.isWithDegree_singleton`, `PaperLib.Semialgebraic.isWithDegree_unitCube`,
  `PaperLib.Semialgebraic.isWithDegree_unitCube_inter_hyperplane`:
  explicit degree bounds $b$, $2b$, and $2b + 1$ for singletons, the unit cube $[0, 1]^b$, and
  hyperplane slices of $[0, 1]^b$.

## References

* J. Bourgain (2005), *Green's Function Estimates for Lattice Schrödinger Operators and
  Applications*, Annals of Mathematics Studies, vol. 158, Princeton Univ. Press, Chapter 9,
  DOI `10.1515/9781400837144`.
* S. Basu, R. Pollack, and M.-F. Roy (2006), *Algorithms in Real Algebraic Geometry*, Springer,
  DOI `10.1007/3-540-33099-2`.
-/

public section

open scoped BigOperators

namespace PaperLib.Semialgebraic

/-! ### 1. Closed Polynomial Sign Relations and Semi-Algebraic Degree -/

/-- Closed sign comparison relations $\{\ge, \le, =\}$ appearing in degree-bounded semi-algebraic
presentations. -/
inductive PolySignRel : Type
  | ge
  | le
  | eq
  deriving DecidableEq, Repr

/-- Evaluates a closed sign relation `PolySignRel` on a real value `v : ℝ` against `0`. -/
def PolySignRel.eval : PolySignRel → ℝ → Prop
  | .ge, v => 0 ≤ v
  | .le, v => v ≤ 0
  | .eq, v => v = 0

@[simp, grind =]
theorem PolySignRel.eval_ge (v : ℝ) : PolySignRel.ge.eval v ↔ 0 ≤ v := Iff.rfl

@[simp, grind =]
theorem PolySignRel.eval_le (v : ℝ) : PolySignRel.le.eval v ↔ v ≤ 0 := Iff.rfl

@[simp, grind =]
theorem PolySignRel.eval_eq (v : ℝ) : PolySignRel.eq.eval v ↔ v = 0 := Iff.rfl

/-- A subset $S \subseteq \mathbb{R}^b$ has *semi-algebraic degree at most $B$* if there exist
$s, d, m \in \mathbb{N}$ with $s d \le B$, polynomials $P_1, \dots, P_s \in
\mathbb{R}[X_1, \dots, X_b]$ of total degree at most $d$, index subsets $L_j \subseteq
\{1, \dots, s\}$, and closed sign relations $\varsigma_{j\ell} \in \{\ge, \le, =\}$ such that
$S = \bigcup_{j=1}^m \bigcap_{\ell \in L_j} \{x \in \mathbb{R}^b : P_\ell(x) \,\varsigma_{j\ell}\,
0\}$. -/
def IsWithDegree (b B : ℕ) (S : Set (Fin b → ℝ)) : Prop :=
  ∃ (s d m : ℕ) (P : Fin s → MvPolynomial (Fin b) ℝ)
    (L : Fin m → Finset (Fin s)) (rel : Fin m → Fin s → PolySignRel),
    s * d ≤ B ∧
    (∀ i : Fin s, (P i).totalDegree ≤ d) ∧
    S = ⋃ j : Fin m, ⋂ l ∈ L j,
      {x : Fin b → ℝ | (rel j l).eval (MvPolynomial.eval x (P l))}

theorem isWithDegree_def (b B : ℕ) (S : Set (Fin b → ℝ)) :
    IsWithDegree b B S ↔
      ∃ (s d m : ℕ) (P : Fin s → MvPolynomial (Fin b) ℝ)
        (L : Fin m → Finset (Fin s)) (rel : Fin m → Fin s → PolySignRel),
        s * d ≤ B ∧
        (∀ i : Fin s, (P i).totalDegree ≤ d) ∧
        S = ⋃ j : Fin m, ⋂ l ∈ L j,
          {x : Fin b → ℝ | (rel j l).eval (MvPolynomial.eval x (P l))} :=
  Iff.rfl

/-- The minimal semi-algebraic degree $\mathrm{deg}(S)$ of a subset $S \subseteq \mathbb{R}^b$,
defined as the greatest lower bound of all valid degree bounds $B \in \mathbb{N}$. -/
noncomputable def degree {b : ℕ} (S : Set (Fin b → ℝ)) : ℕ :=
  sInf {B : ℕ | IsWithDegree b B S}

theorem degree_def {b : ℕ} (S : Set (Fin b → ℝ)) :
    degree S = sInf {B : ℕ | IsWithDegree b B S} := by
  rfl

/-! ### 2. Structural Properties and Boolean Closure -/

/-- Monotonicity of `IsWithDegree` in the degree bound $B$. -/
theorem IsWithDegree.mono {b B₁ B₂ : ℕ} {S : Set (Fin b → ℝ)}
    (hB : B₁ ≤ B₂) (hS : IsWithDegree b B₁ S) :
    IsWithDegree b B₂ S := by
  rcases hS with ⟨s, d, m, P, L, rel, hsd, hdeg, hEq⟩
  exact ⟨s, d, m, P, L, rel, hsd.trans hB, hdeg, hEq⟩

/-- Every degree-bounded closed semi-algebraic set in $\mathbb{R}^b$ is semi-algebraic in the
sense of `TauCeti.IsSemialgebraic`. -/
theorem IsWithDegree.isSemialgebraic {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsWithDegree b B S) : TauCeti.IsSemialgebraic S := by
  rcases hS with ⟨s, d, m, P, L, rel, -, -, rfl⟩
  refine TauCeti.IsSemialgebraic.iUnion fun j ↦ ?_
  refine TauCeti.IsSemialgebraic.biInter (L j).finite_toSet fun l _ ↦ ?_
  cases rel j l with
  | ge =>
    simpa only [PolySignRel.eval_ge] using TauCeti.isSemialgebraic_eval_nonneg (P l)
  | le =>
    simpa only [PolySignRel.eval_le] using TauCeti.isSemialgebraic_eval_nonpos (P l)
  | eq =>
    simpa only [PolySignRel.eval_eq] using TauCeti.isSemialgebraic_eval_eq_zero (P l)

/-- Every set admitting an `IsWithDegree` representation is closed in the Euclidean topology on
`Fin b → ℝ`. -/
theorem IsWithDegree.isClosed {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsWithDegree b B S) : IsClosed S := by
  rcases hS with ⟨s, d, m, P, L, rel, -, -, rfl⟩
  refine isClosed_iUnion_of_finite fun j ↦ ?_
  refine isClosed_biInter fun l _ ↦ ?_
  have hcont : Continuous fun x : Fin b → ℝ ↦ MvPolynomial.eval x (P l) :=
    MvPolynomial.continuous_eval (P l)
  cases rel j l with
  | ge => exact isClosed_Ici.preimage hcont
  | le => exact isClosed_Iic.preimage hcont
  | eq => exact isClosed_singleton.preimage hcont

/-- Any valid degree bound $B$ upper-bounds the minimal semi-algebraic degree `degree S`. -/
theorem degree_le_of_isWithDegree {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsWithDegree b B S) : degree S ≤ B :=
  Nat.sInf_le hS

/-- Every subset admitting at least one finite-degree semi-algebraic presentation achieves its
minimal degree `degree S`. -/
theorem isWithDegree_degree {b : ℕ} {S : Set (Fin b → ℝ)}
    (hS : ∃ B : ℕ, IsWithDegree b B S) :
    IsWithDegree b (degree S) S := by
  have hne : {B : ℕ | IsWithDegree b B S}.Nonempty := hS
  exact Nat.sInf_mem hne

/-- The empty set in $\mathbb{R}^b$ has semi-algebraic degree $0$. -/
theorem isWithDegree_empty (b : ℕ) : IsWithDegree b 0 (∅ : Set (Fin b → ℝ)) :=
  ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, le_rfl, fun i ↦ Fin.elim0 i, by simp⟩

@[simp]
theorem degree_empty (b : ℕ) : degree (∅ : Set (Fin b → ℝ)) = 0 :=
  Nat.eq_zero_of_le_zero (degree_le_of_isWithDegree (isWithDegree_empty b))

/-- The ambient space $\mathbb{R}^b$ has semi-algebraic degree $0$. -/
theorem isWithDegree_univ (b : ℕ) : IsWithDegree b 0 (Set.univ : Set (Fin b → ℝ)) :=
  ⟨0, 0, 1, Fin.elim0, fun _ ↦ ∅, fun _ ↦ Fin.elim0, le_rfl, fun i ↦ Fin.elim0 i, by ext; simp⟩

@[simp]
theorem degree_univ (b : ℕ) : degree (Set.univ : Set (Fin b → ℝ)) = 0 :=
  Nat.eq_zero_of_le_zero (degree_le_of_isWithDegree (isWithDegree_univ b))

/-- Every subset of $\mathbb{R}^b$ of semi-algebraic degree $0$ is either empty or all of
$\mathbb{R}^b$. -/
theorem eq_empty_or_eq_univ_of_isWithDegree_zero {b : ℕ} {S : Set (Fin b → ℝ)}
    (hS : IsWithDegree b 0 S) : S = ∅ ∨ S = Set.univ := by
  rcases hS with ⟨s, d, m, P, L, rel, hsd, hdeg, rfl⟩
  have heval_const : ∀ (l : Fin s) (x : Fin b → ℝ),
      MvPolynomial.eval x (P l) = MvPolynomial.eval 0 (P l) := by
    intro l x
    have hsd0 : s * d = 0 := Nat.eq_zero_of_le_zero hsd
    rcases mul_eq_zero.mp hsd0 with rfl | rfl
    · exact Fin.elim0 l
    · have hd0 : (P l).totalDegree = 0 := Nat.eq_zero_of_le_zero (hdeg l)
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0]
      simp
  let U : Set (Fin b → ℝ) :=
    ⋃ j : Fin m, ⋂ l ∈ L j, {x : Fin b → ℝ | (rel j l).eval (MvPolynomial.eval x (P l))}
  have hiff : ∀ x : Fin b → ℝ, x ∈ U ↔ (0 : Fin b → ℝ) ∈ U := by
    intro x
    simp only [U, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    refine exists_congr fun j ↦ forall_congr' fun l ↦ forall_congr' fun _ ↦ ?_
    rw [heval_const l x]
  by_cases h0 : (0 : Fin b → ℝ) ∈ U
  · exact Or.inr (Set.eq_univ_of_forall fun x ↦ (hiff x).mpr h0)
  · exact Or.inl (Set.eq_empty_of_forall_notMem fun x hx ↦ h0 ((hiff x).mp hx))

private lemma degree_bound_combine {s₁ d₁ B₁ s₂ d₂ B₂ : ℕ}
    (h₁ : s₁ * d₁ ≤ B₁) (h₂ : s₂ * d₂ ≤ B₂) (hs₁ : 1 ≤ s₁) (hd₁ : 1 ≤ d₁)
    (hs₂ : 1 ≤ s₂) (hd₂ : 1 ≤ d₂) :
    (s₁ + s₂) * max d₁ d₂ ≤ B₁ * B₂ + max B₁ B₂ := by
  have hs₁B : s₁ ≤ B₁ := (Nat.le_mul_of_pos_right s₁ hd₁).trans h₁
  have hd₁B : d₁ ≤ B₁ := (Nat.le_mul_of_pos_left d₁ hs₁).trans h₁
  have hs₂B : s₂ ≤ B₂ := (Nat.le_mul_of_pos_right s₂ hd₂).trans h₂
  have hd₂B : d₂ ≤ B₂ := (Nat.le_mul_of_pos_left d₂ hs₂).trans h₂
  rcases le_total d₁ d₂ with hle | hle
  · rw [max_eq_right hle, add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul hs₁B hd₂B) (h₂.trans (le_max_right B₁ B₂))
  · rw [max_eq_left hle, add_mul]
    rw [add_comm (s₁ * d₁) (s₂ * d₁), mul_comm B₁ B₂]
    exact Nat.add_le_add (Nat.mul_le_mul hs₂B hd₁B) (h₁.trans (le_max_left B₁ B₂))

/-- Finite union closure of degree-bounded closed semi-algebraic sets in $\mathbb{R}^b$. -/
theorem IsWithDegree.union {b B₁ B₂ : ℕ} {S₁ S₂ : Set (Fin b → ℝ)}
    (h₁ : IsWithDegree b B₁ S₁) (h₂ : IsWithDegree b B₂ S₂) :
    IsWithDegree b (B₁ * B₂ + max B₁ B₂) (S₁ ∪ S₂) := by
  have h₁' := h₁
  rcases h₁' with ⟨s₁, d₁, m₁, P₁, L₁, rel₁, hsd₁, hdeg₁, hEq₁⟩
  by_cases hz₁ : s₁ * d₁ = 0
  · have h0 : IsWithDegree b 0 S₁ := ⟨s₁, d₁, m₁, P₁, L₁, rel₁, hz₁.le, hdeg₁, hEq₁⟩
    rcases eq_empty_or_eq_univ_of_isWithDegree_zero h0 with rfl | rfl
    · rw [Set.empty_union]
      exact h₂.mono ((le_max_right B₁ B₂).trans (Nat.le_add_left _ _))
    · rw [Set.univ_union]
      exact (isWithDegree_univ b).mono (Nat.zero_le _)
  rcases h₂ with ⟨s₂, d₂, m₂, P₂, L₂, rel₂, hsd₂, hdeg₂, hEq₂⟩
  by_cases hz₂ : s₂ * d₂ = 0
  · have h0 : IsWithDegree b 0 S₂ := ⟨s₂, d₂, m₂, P₂, L₂, rel₂, hz₂.le, hdeg₂, hEq₂⟩
    rcases eq_empty_or_eq_univ_of_isWithDegree_zero h0 with rfl | rfl
    · rw [Set.union_empty]
      exact h₁.mono ((le_max_left B₁ B₂).trans (Nat.le_add_left _ _))
    · rw [Set.union_univ]
      exact (isWithDegree_univ b).mono (Nat.zero_le _)
  have hs₁ : 1 ≤ s₁ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₁ (by simp [h])
  have hd₁ : 1 ≤ d₁ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₁ (by simp [h])
  have hs₂ : 1 ≤ s₂ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₂ (by simp [h])
  have hd₂ : 1 ≤ d₂ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₂ (by simp [h])
  let eS : Fin s₁ ⊕ Fin s₂ ≃ Fin (s₁ + s₂) := finSumFinEquiv
  let eM : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let P : Fin (s₁ + s₂) → MvPolynomial (Fin b) ℝ := fun i ↦ Sum.elim P₁ P₂ (eS.symm i)
  let inlEmb : Fin s₁ ↪ Fin (s₁ + s₂) :=
    ⟨fun l ↦ eS (.inl l), fun _ _ h ↦ Sum.inl.inj (eS.injective h)⟩
  let inrEmb : Fin s₂ ↪ Fin (s₁ + s₂) :=
    ⟨fun l ↦ eS (.inr l), fun _ _ h ↦ Sum.inr.inj (eS.injective h)⟩
  have hinl (l : Fin s₁) : eS.symm (inlEmb l) = .inl l := eS.symm_apply_apply (.inl l)
  have hinr (l : Fin s₂) : eS.symm (inrEmb l) = .inr l := eS.symm_apply_apply (.inr l)
  let L : Fin (m₁ + m₂) → Finset (Fin (s₁ + s₂)) := fun j ↦
    match eM.symm j with
    | .inl j₁ => (L₁ j₁).map inlEmb
    | .inr j₂ => (L₂ j₂).map inrEmb
  let rel : Fin (m₁ + m₂) → Fin (s₁ + s₂) → PolySignRel := fun j i ↦
    match eM.symm j, eS.symm i with
    | .inl j₁, .inl l₁ => rel₁ j₁ l₁
    | .inr j₂, .inr l₂ => rel₂ j₂ l₂
    | _, _ => .eq
  refine ⟨s₁ + s₂, max d₁ d₂, m₁ + m₂, P, L, rel,
    degree_bound_combine hsd₁ hsd₂ hs₁ hd₁ hs₂ hd₂, ?_, ?_⟩
  · intro i
    dsimp only [P]
    rcases eS.symm i with i₁ | i₂
    · exact (hdeg₁ i₁).trans (le_max_left d₁ d₂)
    · exact (hdeg₂ i₂).trans (le_max_right d₁ d₂)
  · subst hEq₁ hEq₂
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩)
      · refine ⟨eM (.inl j₁), fun i hi ↦ ?_⟩
        dsimp only [L] at hi
        rw [Equiv.symm_apply_apply] at hi
        rcases Finset.mem_map.mp hi with ⟨l₁, hl₁, rfl⟩
        dsimp only [P, rel]
        rw [Equiv.symm_apply_apply, hinl]
        exact hj₁ l₁ hl₁
      · refine ⟨eM (.inr j₂), fun i hi ↦ ?_⟩
        dsimp only [L] at hi
        rw [Equiv.symm_apply_apply] at hi
        rcases Finset.mem_map.mp hi with ⟨l₂, hl₂, rfl⟩
        dsimp only [P, rel]
        rw [Equiv.symm_apply_apply, hinr]
        exact hj₂ l₂ hl₂
    · rintro ⟨j, hj⟩
      rcases hjm : eM.symm j with j₁ | j₂
      · left
        refine ⟨j₁, fun l₁ hl₁ ↦ ?_⟩
        have hi : inlEmb l₁ ∈ L j := by
          dsimp only [L]
          rw [hjm]
          exact Finset.mem_map_of_mem inlEmb hl₁
        have hval := hj (inlEmb l₁) hi
        dsimp only [P, rel] at hval
        rw [hjm, hinl] at hval
        exact hval
      · right
        refine ⟨j₂, fun l₂ hl₂ ↦ ?_⟩
        have hi : inrEmb l₂ ∈ L j := by
          dsimp only [L]
          rw [hjm]
          exact Finset.mem_map_of_mem inrEmb hl₂
        have hval := hj (inrEmb l₂) hi
        dsimp only [P, rel] at hval
        rw [hjm, hinr] at hval
        exact hval

/-- Finite intersection closure of degree-bounded closed semi-algebraic sets in $\mathbb{R}^b$. -/
theorem IsWithDegree.inter {b B₁ B₂ : ℕ} {S₁ S₂ : Set (Fin b → ℝ)}
    (h₁ : IsWithDegree b B₁ S₁) (h₂ : IsWithDegree b B₂ S₂) :
    IsWithDegree b (B₁ * B₂ + max B₁ B₂) (S₁ ∩ S₂) := by
  classical
  have h₁' := h₁
  rcases h₁' with ⟨s₁, d₁, m₁, P₁, L₁, rel₁, hsd₁, hdeg₁, hEq₁⟩
  by_cases hz₁ : s₁ * d₁ = 0
  · have h0 : IsWithDegree b 0 S₁ := ⟨s₁, d₁, m₁, P₁, L₁, rel₁, hz₁.le, hdeg₁, hEq₁⟩
    rcases eq_empty_or_eq_univ_of_isWithDegree_zero h0 with rfl | rfl
    · rw [Set.empty_inter]
      exact (isWithDegree_empty b).mono (Nat.zero_le _)
    · rw [Set.univ_inter]
      exact h₂.mono ((le_max_right B₁ B₂).trans (Nat.le_add_left _ _))
  rcases h₂ with ⟨s₂, d₂, m₂, P₂, L₂, rel₂, hsd₂, hdeg₂, hEq₂⟩
  by_cases hz₂ : s₂ * d₂ = 0
  · have h0 : IsWithDegree b 0 S₂ := ⟨s₂, d₂, m₂, P₂, L₂, rel₂, hz₂.le, hdeg₂, hEq₂⟩
    rcases eq_empty_or_eq_univ_of_isWithDegree_zero h0 with rfl | rfl
    · rw [Set.inter_empty]
      exact (isWithDegree_empty b).mono (Nat.zero_le _)
    · rw [Set.inter_univ]
      exact h₁.mono ((le_max_left B₁ B₂).trans (Nat.le_add_left _ _))
  have hs₁ : 1 ≤ s₁ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₁ (by simp [h])
  have hd₁ : 1 ≤ d₁ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₁ (by simp [h])
  have hs₂ : 1 ≤ s₂ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₂ (by simp [h])
  have hd₂ : 1 ≤ d₂ := Nat.one_le_iff_ne_zero.mpr fun h ↦ hz₂ (by simp [h])
  let eS : Fin s₁ ⊕ Fin s₂ ≃ Fin (s₁ + s₂) := finSumFinEquiv
  let eM : Fin m₁ × Fin m₂ ≃ Fin (m₁ * m₂) := finProdFinEquiv
  let P : Fin (s₁ + s₂) → MvPolynomial (Fin b) ℝ := fun i ↦ Sum.elim P₁ P₂ (eS.symm i)
  let inlEmb : Fin s₁ ↪ Fin (s₁ + s₂) :=
    ⟨fun l ↦ eS (.inl l), fun _ _ h ↦ Sum.inl.inj (eS.injective h)⟩
  let inrEmb : Fin s₂ ↪ Fin (s₁ + s₂) :=
    ⟨fun l ↦ eS (.inr l), fun _ _ h ↦ Sum.inr.inj (eS.injective h)⟩
  have hinl (l : Fin s₁) : eS.symm (inlEmb l) = .inl l := eS.symm_apply_apply (.inl l)
  have hinr (l : Fin s₂) : eS.symm (inrEmb l) = .inr l := eS.symm_apply_apply (.inr l)
  let L : Fin (m₁ * m₂) → Finset (Fin (s₁ + s₂)) := fun k ↦
    (L₁ (eM.symm k).1).map inlEmb ∪ (L₂ (eM.symm k).2).map inrEmb
  let rel : Fin (m₁ * m₂) → Fin (s₁ + s₂) → PolySignRel := fun k i ↦
    Sum.elim (rel₁ (eM.symm k).1) (rel₂ (eM.symm k).2) (eS.symm i)
  refine ⟨s₁ + s₂, max d₁ d₂, m₁ * m₂, P, L, rel,
    degree_bound_combine hsd₁ hsd₂ hs₁ hd₁ hs₂ hd₂, ?_, ?_⟩
  · intro i
    dsimp only [P]
    rcases eS.symm i with i₁ | i₂
    · exact (hdeg₁ i₁).trans (le_max_left d₁ d₂)
    · exact (hdeg₂ i₂).trans (le_max_right d₁ d₂)
  · subst hEq₁ hEq₂
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
      refine ⟨eM (j₁, j₂), fun i hi ↦ ?_⟩
      dsimp only [L] at hi
      rw [Equiv.symm_apply_apply] at hi
      rcases Finset.mem_union.mp hi with hi₁ | hi₂
      · rcases Finset.mem_map.mp hi₁ with ⟨l₁, hl₁, rfl⟩
        dsimp only [P, rel]
        rw [Equiv.symm_apply_apply, hinl]
        exact hj₁ l₁ hl₁
      · rcases Finset.mem_map.mp hi₂ with ⟨l₂, hl₂, rfl⟩
        dsimp only [P, rel]
        rw [Equiv.symm_apply_apply, hinr]
        exact hj₂ l₂ hl₂
    · rintro ⟨k, hk⟩
      refine ⟨⟨(eM.symm k).1, fun l₁ hl₁ ↦ ?_⟩, ⟨(eM.symm k).2, fun l₂ hl₂ ↦ ?_⟩⟩
      · have hi : inlEmb l₁ ∈ L k := Finset.mem_union_left _ (Finset.mem_map_of_mem inlEmb hl₁)
        have hval := hk (inlEmb l₁) hi
        dsimp only [P, rel] at hval
        rw [hinl] at hval
        exact hval
      · have hi : inrEmb l₂ ∈ L k := Finset.mem_union_right _ (Finset.mem_map_of_mem inrEmb hl₂)
        have hval := hk (inrEmb l₂) hi
        dsimp only [P, rel] at hval
        rw [hinr] at hval
        exact hval

/-! ### 3. Low-Degree Classification on the Unit Cube -/

/-- No nonempty subset of $[0, 1]^b$ ($b \ge 1$) has semi-algebraic degree $0$. -/
theorem eq_empty_of_subset_Icc_of_isWithDegree_zero {b : ℕ} {S : Set (Fin b → ℝ)}
    (hb : 1 ≤ b) (hsub : S ⊆ Set.Icc 0 1) (hS : IsWithDegree b 0 S) : S = ∅ := by
  rcases eq_empty_or_eq_univ_of_isWithDegree_zero hS with h | rfl
  · exact h
  · exfalso
    have hmem : (fun _ : Fin b ↦ (2 : ℝ)) ∈ Set.Icc (0 : Fin b → ℝ) 1 :=
      hsub (Set.mem_univ _)
    have hle : (2 : ℝ) ≤ 1 := hmem.2 ⟨0, hb⟩
    linarith

private lemma eval_eq_linear_of_totalDegree_le_one {b : ℕ} (q : MvPolynomial (Fin b) ℝ)
    (hq : q.totalDegree ≤ 1) :
    ∃ (a : Fin b → ℝ) (c : ℝ),
      ∀ x : Fin b → ℝ, MvPolynomial.eval x q = (∑ i : Fin b, a i * x i) + c := by
  classical
  refine ⟨fun i ↦ q.coeff (Finsupp.single i 1), q.coeff 0, fun x ↦ ?_⟩
  have hq_eq : q = (∑ i : Fin b, MvPolynomial.C (q.coeff (Finsupp.single i 1)) *
      MvPolynomial.X i) + MvPolynomial.C (q.coeff 0) := by
    ext m
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum]
    by_cases hm0 : m = 0
    · subst hm0
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · by_cases hm1 : ∃ j : Fin b, m = Finsupp.single j 1
      · rcases hm1 with ⟨j, rfl⟩
        have h0ne : (0 : Fin b →₀ ℕ) ≠ Finsupp.single j 1 := Ne.symm hm0
        rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h h0ne, add_zero]
        rw [Finset.sum_eq_single j]
        · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        · intro i _ hij
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun heq ↦
            hij (by simpa using Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) heq)
          simp [hne]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      · push Not at hm1
        have hsum_ge_two : 2 ≤ m.sum fun _ k ↦ k := by
          obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin b, m j₀ ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hm0 (Finsupp.ext hall)
          by_cases hm_two : 2 ≤ m j₀
          · exact hm_two.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr hj₀))
          · have hmj₀ : m j₀ = 1 := by omega
            obtain ⟨j₁, hj₁ne, hj₁⟩ : ∃ j₁ : Fin b, j₁ ≠ j₀ ∧ m j₁ ≠ 0 := by
              by_contra honly
              push Not at honly
              apply hm1 j₀
              ext i
              by_cases hi : i = j₀
              · subst hi; simp [hmj₀]
              · simp [hi, honly i hi]
            have hmem₀ : j₀ ∈ m.support := Finsupp.mem_support_iff.mpr hj₀
            have hmem₁ : j₁ ∈ m.support := Finsupp.mem_support_iff.mpr hj₁
            have hpair : {j₀, j₁} ⊆ m.support := by
              intro i hi
              rcases Finset.mem_insert.mp hi with rfl | hi'
              · exact hmem₀
              · rw [Finset.mem_singleton.mp hi']; exact hmem₁
            calc 2 = 1 + 1 := rfl
              _ ≤ m j₀ + m j₁ := Nat.add_le_add (by omega) (Nat.one_le_iff_ne_zero.mpr hj₁)
              _ = ∑ i ∈ ({j₀, j₁} : Finset (Fin b)), m i :=
                  (Finset.sum_pair hj₁ne.symm).symm
              _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum_of_subset hpair
              _ = m.sum fun _ k ↦ k := rfl
        have hq_coeff : q.coeff m = 0 := by
          by_contra hne
          have hle := (MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr hne)).trans hq
          omega
        rw [hq_coeff, MvPolynomial.coeff_C,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hm0), add_zero]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm (hm1 i)), mul_zero]
  conv_lhs => rw [hq_eq]
  simp [map_add, map_sum, map_mul]

/-- Every subset $S \subseteq [0, 1]^1$ of semi-algebraic degree at most $1$ in dimension $1$ has
at most one element (`S.Subsingleton`). -/
theorem subsingleton_of_subset_Icc_of_isWithDegree_one_dim_one {S : Set (Fin 1 → ℝ)}
    (hsub : S ⊆ Set.Icc 0 1) (hS : IsWithDegree 1 1 S) : S.Subsingleton := by
  rcases hS with ⟨s, d, m, P, L, rel, hsd, hdeg, hEq⟩
  by_cases hz : s * d = 0
  · rw [eq_empty_of_subset_Icc_of_isWithDegree_zero (by decide) hsub
      ⟨s, d, m, P, L, rel, hz.le, hdeg, hEq⟩]
    exact Set.subsingleton_empty
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h ↦ hz (by simp [h])
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ hz (by simp [h])
  have hs_le : s ≤ 1 := (Nat.le_mul_of_pos_right s hd_pos).trans hsd
  have hd_le : d ≤ 1 := (Nat.le_mul_of_pos_left d hs_pos).trans hsd
  have hs1 : s = 1 := by omega
  have hd1 : d = 1 := by omega
  subst hs1 hd1
  obtain ⟨a, c, heval⟩ := eval_eq_linear_of_totalDegree_le_one (P 0) (hdeg 0)
  by_cases ha0 : a 0 = 0
  · have hconst : ∀ x : Fin 1 → ℝ, MvPolynomial.eval x (P 0) = c := by
      intro x
      rw [heval x, Fin.sum_univ_one, ha0, zero_mul, zero_add]
    have hiff : ∀ x : Fin 1 → ℝ, x ∈ S ↔ (0 : Fin 1 → ℝ) ∈ S := by
      intro x
      rw [hEq]
      simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
      refine exists_congr fun j ↦ forall_congr' fun l ↦ forall_congr' fun _ ↦ ?_
      rw [Fin.eq_zero l, hconst x, hconst 0]
    by_cases h0 : (0 : Fin 1 → ℝ) ∈ S
    · exfalso
      have hmem : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ Set.Icc (0 : Fin 1 → ℝ) 1 :=
        hsub ((hiff _).mpr h0)
      have hle : (2 : ℝ) ≤ 1 := hmem.2 0
      linarith
    · intro x hx
      exact False.elim (h0 ((hiff x).mp hx))
  · let x₀ : Fin 1 → ℝ := fun _ ↦ -c / a 0
    have hsub_singleton : S ⊆ {x₀} := by
      intro x hx
      rw [hEq] at hx
      simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hx
      rcases hx with ⟨j, hj⟩
      have h0mem : (0 : Fin 1) ∈ L j := by
        by_contra hnot
        have huniv : ∀ y : Fin 1 → ℝ, y ∈ S := by
          intro y
          rw [hEq]
          simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
          exact ⟨j, fun l hl ↦ False.elim (hnot (Fin.eq_zero l ▸ hl))⟩
        have hmem : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := hsub (huniv _)
        have hle : (2 : ℝ) ≤ 1 := hmem.2 0
        linarith
      have hClause : ∀ y : Fin 1 → ℝ,
          (rel j 0).eval (a 0 * y 0 + c) → y ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := by
        intro y hy
        apply hsub
        rw [hEq]
        simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
        refine ⟨j, fun l _ ↦ ?_⟩
        rw [Fin.eq_zero l, heval y, Fin.sum_univ_one]
        exact hy
      have hx_rel : (rel j 0).eval (a 0 * x 0 + c) := by
        have h0 := hj 0 h0mem
        rwa [heval x, Fin.sum_univ_one] at h0
      cases hrel : rel j 0 with
      | eq =>
        rw [hrel, PolySignRel.eval_eq] at hx_rel
        rw [Set.mem_singleton_iff]
        ext i
        rw [Fin.eq_zero i]
        dsimp only [x₀]
        field_simp [ha0]
        linarith
      | ge =>
        exfalso
        have hx₀_mem : x₀ ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := by
          apply hClause x₀
          rw [hrel, PolySignRel.eval_ge]
          have : a 0 * x₀ 0 + c = 0 := by dsimp only [x₀]; field_simp [ha0]; ring
          linarith
        let δ : ℝ := if 0 < a 0 then 2 else -2
        let x₁ : Fin 1 → ℝ := fun _ ↦ x₀ 0 + δ
        have hx₁_mem : x₁ ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := by
          apply hClause x₁
          rw [hrel, PolySignRel.eval_ge]
          have hbase : a 0 * x₀ 0 + c = 0 := by dsimp only [x₀]; field_simp [ha0]; ring
          have hpos : 0 ≤ a 0 * δ := by
            dsimp only [δ]
            split_ifs with hpos
            · linarith
            · have hneg : a 0 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha0
              linarith
          dsimp only [x₁]
          linarith
        have h00 : 0 ≤ x₀ 0 := hx₀_mem.1 0
        have h01 : x₀ 0 ≤ 1 := hx₀_mem.2 0
        have h10 : 0 ≤ x₁ 0 := hx₁_mem.1 0
        have h11 : x₁ 0 ≤ 1 := hx₁_mem.2 0
        dsimp only [x₁, δ] at h10 h11
        split_ifs at h10 h11 <;> linarith
      | le =>
        exfalso
        have hx₀_mem : x₀ ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := by
          apply hClause x₀
          rw [hrel, PolySignRel.eval_le]
          have : a 0 * x₀ 0 + c = 0 := by dsimp only [x₀]; field_simp [ha0]; ring
          linarith
        let δ : ℝ := if 0 < a 0 then -2 else 2
        let x₁ : Fin 1 → ℝ := fun _ ↦ x₀ 0 + δ
        have hx₁_mem : x₁ ∈ Set.Icc (0 : Fin 1 → ℝ) 1 := by
          apply hClause x₁
          rw [hrel, PolySignRel.eval_le]
          have hbase : a 0 * x₀ 0 + c = 0 := by dsimp only [x₀]; field_simp [ha0]; ring
          have hnonpos : a 0 * δ ≤ 0 := by
            dsimp only [δ]
            split_ifs with hpos
            · linarith
            · have hneg : a 0 < 0 := lt_of_le_of_ne (le_of_not_gt hpos) ha0
              linarith
          dsimp only [x₁]
          linarith
        have h00 : 0 ≤ x₀ 0 := hx₀_mem.1 0
        have h01 : x₀ 0 ≤ 1 := hx₀_mem.2 0
        have h10 : 0 ≤ x₁ 0 := hx₁_mem.1 0
        have h11 : x₁ 0 ≤ 1 := hx₁_mem.2 0
        dsimp only [x₁, δ] at h10 h11
        split_ifs at h10 h11 <;> linarith
    exact Set.subsingleton_singleton.anti hsub_singleton

/-- In dimension $b \ge 2$, every subset $S \subseteq [0, 1]^b$ of semi-algebraic degree at most
$1$ is empty: a single affine linear form on $\mathbb{R}^b$ ($b \ge 2$) has a nontrivial null
direction along which membership in $S$ is translation-invariant, violating boundedness of
$[0, 1]^b$. -/
theorem eq_empty_of_subset_Icc_of_isWithDegree_one_of_two_le {b : ℕ} {S : Set (Fin b → ℝ)}
    (hb : 2 ≤ b) (hsub : S ⊆ Set.Icc 0 1) (hS : IsWithDegree b 1 S) : S = ∅ := by
  rcases hS with ⟨s, d, m, P, L, rel, hsd, hdeg, hEq⟩
  by_cases hz : s * d = 0
  · exact eq_empty_of_subset_Icc_of_isWithDegree_zero (by omega) hsub
      ⟨s, d, m, P, L, rel, hz.le, hdeg, hEq⟩
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h ↦ hz (by simp [h])
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h ↦ hz (by simp [h])
  have hs_le : s ≤ 1 := (Nat.le_mul_of_pos_right s hd_pos).trans hsd
  have hd_le : d ≤ 1 := (Nat.le_mul_of_pos_left d hs_pos).trans hsd
  have hs1 : s = 1 := by omega
  have hd1 : d = 1 := by omega
  subst hs1 hd1
  obtain ⟨a, c, heval⟩ := eval_eq_linear_of_totalDegree_le_one (P 0) (hdeg 0)
  let i₀ : Fin b := ⟨0, by omega⟩
  let i₁ : Fin b := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have hv : i₀.val = i₁.val := congrArg Fin.val h
    dsimp only [i₀, i₁] at hv
    omega
  obtain ⟨v, k, hvk, hsum0⟩ : ∃ (v : Fin b → ℝ) (k : Fin b),
      v k ≠ 0 ∧ ∑ i : Fin b, a i * v i = 0 := by
    by_cases ha0 : a i₀ = 0
    · refine ⟨Pi.single i₀ 1, i₀, by simp, ?_⟩
      rw [Finset.sum_eq_single i₀]
      · simp [ha0]
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    · refine ⟨fun i ↦ if i = i₀ then a i₁ else if i = i₁ then -a i₀ else 0, i₁, ?_, ?_⟩
      · simp [hi₀₁.symm, ha0]
      · have hsub_pair : ∀ i ∈ (Finset.univ : Finset (Fin b)),
            i ∉ ({i₀, i₁} : Finset (Fin b)) →
            a i * (if i = i₀ then a i₁ else if i = i₁ then -a i₀ else 0) = 0 := by
          intro i _ hi
          have h0 : i ≠ i₀ := fun h ↦ hi (by simp [h])
          have h1 : i ≠ i₁ := fun h ↦ hi (by simp [h])
          simp [h0, h1]
        rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}) hsub_pair,
          Finset.sum_pair hi₀₁]
        simp [hi₀₁.symm]
        ring
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  let t : ℝ := (2 - x k) / v k
  let y : Fin b → ℝ := fun i ↦ x i + t * v i
  have heval_eq : MvPolynomial.eval y (P 0) = MvPolynomial.eval x (P 0) := by
    rw [heval y, heval x]
    have hlin : (∑ i : Fin b, a i * (x i + t * v i)) =
        (∑ i : Fin b, a i * x i) + t * (∑ i : Fin b, a i * v i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    dsimp only [y]
    rw [hlin, hsum0, mul_zero, add_zero]
  have hyS : y ∈ S := by
    rw [hEq] at hx ⊢
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with ⟨j, hj⟩
    refine ⟨j, fun l hl ↦ ?_⟩
    rw [Fin.eq_zero l] at hl ⊢
    rw [heval_eq]
    exact hj 0 hl
  have hyIcc : y ∈ Set.Icc (0 : Fin b → ℝ) 1 := hsub hyS
  have hyk_le : y k ≤ 1 := hyIcc.2 k
  have hyk_eq : y k = 2 := by
    dsimp only [y, t]
    field_simp [hvk]
    ring
  linarith

/-- Every nonempty semi-algebraic subset $S \subseteq [0, 1]^b$ in dimension $b \ge 2$ has
semi-algebraic degree at least $2$. -/
theorem two_le_of_subset_Icc_of_nonempty_of_two_le {b B : ℕ} {S : Set (Fin b → ℝ)}
    (hb : 2 ≤ b) (hsub : S ⊆ Set.Icc 0 1) (hne : S.Nonempty) (hS : IsWithDegree b B S) :
    2 ≤ B := by
  by_contra hlt
  have hB1 : B ≤ 1 := by omega
  have hempty := eq_empty_of_subset_Icc_of_isWithDegree_one_of_two_le hb hsub (hS.mono hB1)
  exact hne.ne_empty hempty

/-! ### 4. Geometric Examples: Singletons, Unit Cubes, and Hyperplane Slices -/

private lemma totalDegree_sum_le {b : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin b) ℝ) (d : ℕ) (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hg i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

private lemma totalDegree_X_sub_C_le_one {b : ℕ} (i : Fin b) (c : ℝ) :
    (MvPolynomial.X i - MvPolynomial.C c).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_sub_C_le _ c).trans (by rw [MvPolynomial.totalDegree_X])

/-- Every singleton $\{x_0\} \subseteq \mathbb{R}^b$ has semi-algebraic degree at most $b$, cut
out by the $b$ coordinate equations $X_i - (x_0)_i = 0$. -/
theorem isWithDegree_singleton {b : ℕ} (x₀ : Fin b → ℝ) :
    IsWithDegree b b ({x₀} : Set (Fin b → ℝ)) := by
  refine ⟨b, 1, 1, fun i ↦ MvPolynomial.X i - MvPolynomial.C (x₀ i),
    fun _ ↦ Finset.univ, fun _ _ ↦ .eq, by omega,
    fun i ↦ totalDegree_X_sub_C_le_one i (x₀ i), ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter, Finset.mem_univ,
    true_implies, Set.mem_ofPred_eq, PolySignRel.eval_eq, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_C, sub_eq_zero]
  exact ⟨fun h ↦ ⟨0, fun i ↦ by rw [h]⟩, fun ⟨_, h⟩ ↦ funext h⟩

/-- The minimal semi-algebraic degree of any singleton $\{x_0\} \subseteq \mathbb{R}^b$ is at most
$b$. -/
theorem degree_singleton_le {b : ℕ} (x₀ : Fin b → ℝ) :
    degree ({x₀} : Set (Fin b → ℝ)) ≤ b :=
  degree_le_of_isWithDegree (isWithDegree_singleton x₀)

/-- The closed unit cube $[0, 1]^b \subseteq \mathbb{R}^b$ has semi-algebraic degree at most $2b$,
cut out by the $2b$ linear inequalities $X_i \ge 0$ and $X_i - 1 \le 0$. -/
theorem isWithDegree_unitCube (b : ℕ) :
    IsWithDegree b (2 * b) (Set.Icc (0 : Fin b → ℝ) 1) := by
  let P : Fin (2 * b) → MvPolynomial (Fin b) ℝ := fun i ↦
    if h1 : i.val < b then MvPolynomial.X ⟨i.val, h1⟩
    else MvPolynomial.X ⟨i.val - b, by omega⟩ - MvPolynomial.C 1
  let rel : Fin 1 → Fin (2 * b) → PolySignRel := fun _ i ↦
    if i.val < b then .ge else .le
  refine ⟨2 * b, 1, 1, P, fun _ ↦ Finset.univ, rel, by omega, ?_, ?_⟩
  · intro i
    dsimp only [P]
    split_ifs with h1
    · rw [MvPolynomial.totalDegree_X]
    · exact totalDegree_X_sub_C_le_one ⟨i.val - b, by omega⟩ 1
  · ext x
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, Set.mem_iUnion,
      Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨0, fun i ↦ ?_⟩
      dsimp only [P, rel]
      split_ifs with h1
      · simpa only [PolySignRel.eval_ge, MvPolynomial.eval_X] using hx0 ⟨i.val, h1⟩
      · simpa only [PolySignRel.eval_le, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_nonpos] using hx1 ⟨i.val - b, by omega⟩
    · rintro ⟨_, hall⟩
      refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
      · have h := hall ⟨j.val, by omega⟩
        dsimp only [P, rel] at h
        rw [dite_eq_left j.isLt, ite_eq_left j.isLt] at h
        simpa only [PolySignRel.eval_ge, MvPolynomial.eval_X] using h
      · have h := hall ⟨b + j.val, by omega⟩
        have hnot : ¬ (b + j.val < b) := by omega
        dsimp only [P, rel] at h
        rw [dite_eq_right hnot, ite_eq_right hnot] at h
        simpa only [PolySignRel.eval_le, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_nonpos, Nat.add_sub_cancel_left] using h

/-- The minimal semi-algebraic degree of the closed unit cube $[0, 1]^b$ is at most $2b$. -/
theorem degree_unitCube_le (b : ℕ) :
    degree (Set.Icc (0 : Fin b → ℝ) 1) ≤ 2 * b :=
  degree_le_of_isWithDegree (isWithDegree_unitCube b)

/-- Every affine hyperplane slice
$[0, 1]^b \cap \{x \in \mathbb{R}^b : \sum_{i=1}^b a_i x_i = c\}$ has semi-algebraic degree at
most $2b + 1$. -/
theorem isWithDegree_unitCube_inter_hyperplane {b : ℕ} (a : Fin b → ℝ) (c : ℝ) :
    IsWithDegree b (2 * b + 1)
      (Set.Icc (0 : Fin b → ℝ) 1 ∩ {x : Fin b → ℝ | ∑ i : Fin b, a i * x i = c}) := by
  let P : Fin (2 * b + 1) → MvPolynomial (Fin b) ℝ := fun i ↦
    if h1 : i.val < b then MvPolynomial.X ⟨i.val, h1⟩
    else if h2 : i.val < 2 * b then MvPolynomial.X ⟨i.val - b, by omega⟩ - MvPolynomial.C 1
    else (∑ j : Fin b, MvPolynomial.C (a j) * MvPolynomial.X j) - MvPolynomial.C c
  let rel : Fin 1 → Fin (2 * b + 1) → PolySignRel := fun _ i ↦
    if i.val < b then .ge else if i.val < 2 * b then .le else .eq
  refine ⟨2 * b + 1, 1, 1, P, fun _ ↦ Finset.univ, rel, by omega, ?_, ?_⟩
  · intro i
    dsimp only [P]
    split_ifs with h1 h2
    · rw [MvPolynomial.totalDegree_X]
    · exact totalDegree_X_sub_C_le_one ⟨i.val - b, by omega⟩ 1
    · refine (MvPolynomial.totalDegree_sub_C_le _ c).trans ?_
      refine totalDegree_sum_le _ _ 1 fun j _ ↦ ?_
      calc (MvPolynomial.C (a j) * MvPolynomial.X j).totalDegree
          ≤ (MvPolynomial.C (a j)).totalDegree + (MvPolynomial.X j).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := Nat.add_le_add (by simp) (by rw [MvPolynomial.totalDegree_X])
        _ = 1 := zero_add 1
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply,
      Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_univ, true_implies]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hxH⟩
      refine ⟨0, fun i ↦ ?_⟩
      dsimp only [P, rel]
      split_ifs with h1 h2
      · simpa only [PolySignRel.eval_ge, MvPolynomial.eval_X] using hx0 ⟨i.val, h1⟩
      · simpa only [PolySignRel.eval_le, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_nonpos] using hx1 ⟨i.val - b, by omega⟩
      · simpa only [PolySignRel.eval_eq, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, sub_eq_zero] using hxH
    · rintro ⟨_, hall⟩
      refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · have h := hall ⟨j.val, by omega⟩
        dsimp only [P, rel] at h
        rw [dite_eq_left j.isLt, ite_eq_left j.isLt] at h
        simpa only [PolySignRel.eval_ge, MvPolynomial.eval_X] using h
      · have h := hall ⟨b + j.val, by omega⟩
        have hnot : ¬ (b + j.val < b) := by omega
        have hlt2 : b + j.val < 2 * b := by omega
        dsimp only [P, rel] at h
        rw [dite_eq_right hnot, dite_eq_left hlt2, ite_eq_right hnot, ite_eq_left hlt2] at h
        simpa only [PolySignRel.eval_le, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          sub_nonpos, Nat.add_sub_cancel_left] using h
      · have h := hall ⟨2 * b, by omega⟩
        have hnot1 : ¬ (2 * b < b) := by omega
        have hnot2 : ¬ (2 * b < 2 * b) := by omega
        dsimp only [P, rel] at h
        rw [dite_eq_right hnot1, dite_eq_right hnot2, ite_eq_right hnot1,
          ite_eq_right hnot2] at h
        simpa only [PolySignRel.eval_eq, map_sub, map_sum, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, sub_eq_zero] using h

/-- The minimal semi-algebraic degree of any affine hyperplane slice of $[0, 1]^b$ is at most
$2b + 1$. -/
theorem degree_unitCube_inter_hyperplane_le {b : ℕ} (a : Fin b → ℝ) (c : ℝ) :
    degree (Set.Icc (0 : Fin b → ℝ) 1 ∩ {x : Fin b → ℝ | ∑ i : Fin b, a i * x i = c}) ≤
      2 * b + 1 :=
  degree_le_of_isWithDegree (isWithDegree_unitCube_inter_hyperplane a c)

end PaperLib.Semialgebraic
