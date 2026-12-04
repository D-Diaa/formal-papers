module

public import PaperLib.Optimization.IntegerProgramming.UnitCommitment.MatrixSum
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rhys LP (McCormick) Relaxation of Quadratic Unconstrained Binary Optimization

General optimization infrastructure for the Rhys LP (McCormick linearization)
relaxation of Quadratic Unconstrained Binary Optimization (QUBO), built directly on canonical
`Mathlib` types (`Finset V`, `{S : Finset V // S.card ≤ 2}`, `{S : Finset V // S.card = 2}`,
`Convex`, `IsClosed`, `IsCompact`, `Continuous`, `sInf`) and
`PaperLib.UnitCommitment.IsBinaryVec`.

## Main declarations

- **Rhys / McCormick feasible set ($\Lambda_V$)**: `IsRhysFeasible`, `isRhysFeasible_iff`,
  projection lemmas (`nonneg_x`, `le_one_x`, `ge_sum_sub_one`, `le_of_mem`, `nonneg_y`,
  `le_one_y`), pairwise specializations (`ge_add_sub_one`, `one_sub_add_nonneg`, `sub_nonneg`),
  pairwise characterization `isRhysFeasible_iff_pair`, and the integral-endpoint identity
  `IsRhysFeasible.pair_eq_mul_of_binary`.
- **Product lift**: `rhysProdLift`, `isRhysFeasible_rhysProdLift`, `isRhysFeasible_zero`,
  `isRhysFeasible_of_isBinaryVec`, and `IsRhysFeasible.eq_rhysProdLift_of_isBinaryVec`.
- **Rhys LP objective, polytope geometry, and optimality**: `rhysObj`, `rhysObj_rhysProdLift`,
  `rhysObj_eq_of_isBinaryVec`, `continuous_rhysObj`, `rhysPolytope`, `rhysPolytope_nonempty`,
  `convex_rhysPolytope`, `isClosed_rhysPolytope`, `isCompact_rhysPolytope`, `IsRhysOptimal`,
  `exists_isRhysOptimal`, `rhysOptVal`, `rhysOptVal_le_of_isRhysFeasible`,
  `IsRhysOptimal.rhysObj_eq_rhysOptVal`, and `isRhysOptimal_iff_rhysObj_eq_rhysOptVal`.
- **Integral domain and induced Boolean assignment**: `integralDomain`, `mem_integralDomain_iff`,
  `integralDomain_eq_univ_iff`, `integralAssign`, `integralAssign_eq_true_iff`,
  `integralAssign_eq_false_iff`, and `ite_integralAssign_eq`.
- **Nontrivial `Fin 2` witnesses**: fractional feasibility, infeasibility, quadratic optimality
  and non-optimality, and partial integral-domain witnesses on `Fin 2`.
-/

@[expose] public section

namespace Optimization.Qubo

/-! ### Private `Finset` helpers for unordered pairs -/

section PairHelpers

variable {V : Type*}

private lemma finset_eq_pair_of_card_two [DecidableEq V] {S : Finset V} (hcard : S.card = 2)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) : S = {u, v} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · rw [Finset.card_pair huv, hcard]

private lemma sum_eq_add_of_card_two {S : Finset V} (hcard : S.card = 2)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (f : V → ℝ) :
    ∑ w ∈ S, f w = f u + f v := by
  classical
  rw [finset_eq_pair_of_card_two hcard hu hv huv, Finset.sum_pair huv]

private lemma prod_eq_mul_of_card_two {S : Finset V} (hcard : S.card = 2)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (f : V → ℝ) :
    ∏ w ∈ S, f w = f u * f v := by
  classical
  rw [finset_eq_pair_of_card_two hcard hu hv huv, Finset.prod_pair huv]

end PairHelpers

/-! ### Rhys LP / McCormick feasible set ($\Lambda_V$) and product lift -/

section FeasibleSet

variable {V : Type*}

/-- Predicate asserting that `(x, y)` lies in the Rhys LP (McCormick relaxation) feasible polytope
$\Lambda_V$: every $x_v \in [0, 1]$, and every unordered pair $S \in \binom{V}{2}$ satisfies
$(\sum_{v \in S} x_v) - 1 \le y_S$, $y_S \le x_v$ for all $v \in S$, and $0 \le y_S$. -/
def IsRhysFeasible (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
    ∀ S : {S : Finset V // S.card = 2},
      (∑ v ∈ S.1, x v) - 1 ≤ y S ∧ (∀ v ∈ S.1, y S ≤ x v) ∧ 0 ≤ y S

lemma isRhysFeasible_def (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    IsRhysFeasible x y = ((∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
      ∀ S : {S : Finset V // S.card = 2},
        (∑ v ∈ S.1, x v) - 1 ≤ y S ∧ (∀ v ∈ S.1, y S ≤ x v) ∧ 0 ≤ y S) := rfl

@[simp, grind =]
lemma isRhysFeasible_iff (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    IsRhysFeasible x y ↔ (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
      ∀ S : {S : Finset V // S.card = 2},
        (∑ v ∈ S.1, x v) - 1 ≤ y S ∧ (∀ v ∈ S.1, y S ≤ x v) ∧ 0 ≤ y S := Iff.rfl

/-- Every vertex coordinate of a Rhys-feasible pair is nonnegative. -/
theorem IsRhysFeasible.nonneg_x {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (v : V) : 0 ≤ x v := (h.1 v).1

/-- Every vertex coordinate of a Rhys-feasible pair is at most `1`. -/
theorem IsRhysFeasible.le_one_x {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (v : V) : x v ≤ 1 := (h.1 v).2

/-- McCormick lower bound: `(∑ v ∈ S.1, x v) - 1 ≤ y S` for every unordered pair `S`. -/
theorem IsRhysFeasible.ge_sum_sub_one {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (S : {S : Finset V // S.card = 2}) :
    (∑ v ∈ S.1, x v) - 1 ≤ y S := (h.2 S).1

/-- McCormick upper bound: `y S ≤ x v` for every vertex `v ∈ S.1`. -/
theorem IsRhysFeasible.le_of_mem {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) {S : {S : Finset V // S.card = 2}} {v : V} (hv : v ∈ S.1) :
    y S ≤ x v := (h.2 S).2.1 v hv

/-- Every pair coordinate of a Rhys-feasible pair is nonnegative. -/
theorem IsRhysFeasible.nonneg_y {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (S : {S : Finset V // S.card = 2}) : 0 ≤ y S := (h.2 S).2.2

/-- Every pair coordinate of a Rhys-feasible pair is at most `1`. -/
theorem IsRhysFeasible.le_one_y {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (S : {S : Finset V // S.card = 2}) : y S ≤ 1 := by
  have hne : S.1.Nonempty := Finset.card_pos.mp (by omega : 0 < S.1.card)
  obtain ⟨v, hv⟩ := hne
  exact (h.le_of_mem hv).trans (h.le_one_x v)

/-- Pairwise McCormick lower bound `x u + x v - 1 ≤ y S` for distinct `u, v ∈ S.1`. -/
theorem IsRhysFeasible.ge_add_sub_one {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) {S : {S : Finset V // S.card = 2}} {u v : V}
    (hu : u ∈ S.1) (hv : v ∈ S.1) (huv : u ≠ v) :
    x u + x v - 1 ≤ y S := by
  have hsum : ∑ w ∈ S.1, x w = x u + x v := sum_eq_add_of_card_two S.2 hu hv huv x
  linarith [h.ge_sum_sub_one S]

/-- Nonnegativity of the McCormick slack `1 - x u - x v + y S` for distinct `u, v ∈ S.1`. -/
theorem IsRhysFeasible.one_sub_add_nonneg {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) {S : {S : Finset V // S.card = 2}} {u v : V}
    (hu : u ∈ S.1) (hv : v ∈ S.1) (huv : u ≠ v) :
    0 ≤ 1 - x u - x v + y S := by
  linarith [h.ge_add_sub_one hu hv huv]

/-- Nonnegativity of the upper-bound McCormick slack `x u - y S` for `u ∈ S.1`. -/
theorem IsRhysFeasible.sub_nonneg {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) {S : {S : Finset V // S.card = 2}} {u : V} (hu : u ∈ S.1) :
    0 ≤ x u - y S :=
  _root_.sub_nonneg.mpr (h.le_of_mem hu)

/-- Explicit pairwise characterization of `IsRhysFeasible`: `(x, y)` is Rhys-feasible iff
`0 ≤ x v ≤ 1` for all `v` and every ordered pair of distinct vertices `u ≠ v` satisfies all four
McCormick inequalities on `{u, v}`. -/
theorem isRhysFeasible_iff_pair [DecidableEq V]
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    IsRhysFeasible x y ↔
      (∀ v : V, 0 ≤ x v ∧ x v ≤ 1) ∧
      ∀ (u v : V) (huv : u ≠ v),
        x u + x v - 1 ≤ y ⟨{u, v}, Finset.card_pair huv⟩ ∧
        y ⟨{u, v}, Finset.card_pair huv⟩ ≤ x u ∧
        y ⟨{u, v}, Finset.card_pair huv⟩ ≤ x v ∧
        0 ≤ y ⟨{u, v}, Finset.card_pair huv⟩ := by
  constructor
  · intro h
    refine ⟨h.1, fun u v huv ↦ ?_⟩
    have hu : u ∈ ({u, v} : Finset V) := Finset.mem_insert_self u {v}
    have hv : v ∈ ({u, v} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    exact ⟨h.ge_add_sub_one hu hv huv, h.le_of_mem hu, h.le_of_mem hv, h.nonneg_y _⟩
  · rintro ⟨hx, hpair⟩
    refine ⟨hx, fun S ↦ ?_⟩
    obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2
    have hSeq : S = ⟨{u, v}, Finset.card_pair huv⟩ := Subtype.ext hS
    obtain ⟨hlb, hubu, hubv, hnn⟩ := hpair u v huv
    rw [hSeq]
    refine ⟨?_, ?_, hnn⟩
    · rw [Finset.sum_pair huv]; exact hlb
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hubu
      · exact hubv

/-- **Integral-endpoint identity**: in any Rhys-feasible pair `(x, y)`, if one endpoint `u` of an
unordered pair `S = {u, v}` is integral (`x u = 0` or `x u = 1`), then `y S = x u * x v`. -/
theorem IsRhysFeasible.pair_eq_mul_of_binary {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) {S : {S : Finset V // S.card = 2}} {u v : V}
    (hu : u ∈ S.1) (hv : v ∈ S.1) (huv : u ≠ v) (hbin : x u = 0 ∨ x u = 1) :
    y S = x u * x v := by
  rcases hbin with h0 | h1
  · have hle : y S ≤ 0 := by simpa [h0] using h.le_of_mem hu
    have hge : 0 ≤ y S := h.nonneg_y S
    rw [h0, zero_mul]
    exact le_antisymm hle hge
  · have hge : x v ≤ y S := by linarith [h.ge_add_sub_one hu hv huv]
    have hle : y S ≤ x v := h.le_of_mem hv
    rw [h1, one_mul]
    exact le_antisymm hle hge

/-- Canonical quadratic product lift sending `x : V → ℝ` to `S ↦ ∏ v ∈ S.1, x v` on unordered
pairs `S : {S : Finset V // S.card = 2}`. -/
def rhysProdLift (x : V → ℝ) : {S : Finset V // S.card = 2} → ℝ :=
  fun S ↦ ∏ v ∈ S.1, x v

lemma rhysProdLift_def (x : V → ℝ) :
    rhysProdLift x = fun S ↦ ∏ v ∈ S.1, x v := rfl

@[simp, grind =]
lemma rhysProdLift_apply (x : V → ℝ) (S : {S : Finset V // S.card = 2}) :
    rhysProdLift x S = ∏ v ∈ S.1, x v := rfl

/-- On an unordered pair `S` containing distinct `u, v`, `rhysProdLift x S = x u * x v`. -/
theorem rhysProdLift_eq_mul (x : V → ℝ) {S : {S : Finset V // S.card = 2}} {u v : V}
    (hu : u ∈ S.1) (hv : v ∈ S.1) (huv : u ≠ v) :
    rhysProdLift x S = x u * x v :=
  prod_eq_mul_of_card_two S.2 hu hv huv x

/-- Every point `x ∈ [0, 1]^V` lifts via `rhysProdLift` to a Rhys-feasible pair `(x, x ⊗ x)`. -/
theorem isRhysFeasible_rhysProdLift {x : V → ℝ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) :
    IsRhysFeasible x (rhysProdLift x) := by
  classical
  refine ⟨hx, fun S ↦ ?_⟩
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2
  have hsum : ∑ w ∈ S.1, x w = x u + x v := by rw [hS, Finset.sum_pair huv]
  have hprod : rhysProdLift x S = x u * x v := by rw [rhysProdLift_apply, hS, Finset.prod_pair huv]
  obtain ⟨hu0, hu1⟩ := hx u
  obtain ⟨hv0, hv1⟩ := hx v
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum, hprod]
    nlinarith
  · intro w hw
    rw [hS] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [hprod]
    rcases hw with rfl | rfl <;> nlinarith
  · rw [hprod]
    exact mul_nonneg hu0 hv0

/-- The origin `(0, 0)` is Rhys-feasible. -/
theorem isRhysFeasible_zero : IsRhysFeasible (0 : V → ℝ) 0 := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun S ↦ ?_⟩
  simp only [Pi.zero_apply, Finset.sum_const_zero, zero_sub, le_refl, implies_true, and_true]
  linarith

/-- Every binary vector `x ∈ {0, 1}^V` lifts via `rhysProdLift` to a Rhys-feasible pair. -/
theorem isRhysFeasible_of_isBinaryVec {x : V → ℝ} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    IsRhysFeasible x (rhysProdLift x) :=
  isRhysFeasible_rhysProdLift ((PaperLib.UnitCommitment.isUnitBoxVec_iff x).mp hx.isUnitBoxVec)

/-- Over a binary vector `x ∈ {0, 1}^V`, the unique Rhys-feasible pair variable is
`y = rhysProdLift x`. -/
theorem IsRhysFeasible.eq_rhysProdLift_of_isBinaryVec {x : V → ℝ}
    {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    y = rhysProdLift x := by
  classical
  ext S
  obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2
  have hu : u ∈ S.1 := by rw [hS]; exact Finset.mem_insert_self u {v}
  have hv : v ∈ S.1 := by rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  rw [h.pair_eq_mul_of_binary hu hv huv ((PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx u),
    rhysProdLift_eq_mul x hu hv huv]

end FeasibleSet

/-! ### Rhys LP objective, polytope compactness, and optimal solutions -/

section PolytopeAndOptimality

variable {V : Type*}

/-- The Rhys LP polytope $\Lambda_V \subseteq \mathbb{R}^V \times \mathbb{R}^{\binom{V}{2}}$. -/
def rhysPolytope (V : Type*) : Set ((V → ℝ) × ({S : Finset V // S.card = 2} → ℝ)) :=
  {p | IsRhysFeasible p.1 p.2}

lemma rhysPolytope_def (V : Type*) :
    rhysPolytope V = {p | IsRhysFeasible p.1 p.2} := rfl

@[simp, grind =]
lemma mem_rhysPolytope_iff (p : (V → ℝ) × ({S : Finset V // S.card = 2} → ℝ)) :
    p ∈ rhysPolytope V ↔ IsRhysFeasible p.1 p.2 := Iff.rfl

/-- The Rhys LP polytope is always nonempty (containing `(0, 0)`). -/
theorem rhysPolytope_nonempty (V : Type*) : (rhysPolytope V).Nonempty :=
  ⟨(0, 0), isRhysFeasible_zero⟩

/-- The Rhys LP polytope is convex over `ℝ`. -/
theorem convex_rhysPolytope (V : Type*) : Convex ℝ (rhysPolytope V) := by
  intro p hp q hq a b ha hb hab
  rw [mem_rhysPolytope_iff] at hp hq ⊢
  refine ⟨fun v ↦ ?_, fun S ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [hp.nonneg_x v, hq.nonneg_x v]
    · nlinarith [hp.le_one_x v, hq.le_one_x v]
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [hp.ge_sum_sub_one S, hq.ge_sum_sub_one S]
    · intro v hv
      nlinarith [hp.le_of_mem hv, hq.le_of_mem hv]
    · nlinarith [hp.nonneg_y S, hq.nonneg_y S]

/-- The Rhys LP polytope is closed in the product topology on
`(V → ℝ) × ({S : Finset V // S.card = 2} → ℝ)`. -/
theorem isClosed_rhysPolytope (V : Type*) : IsClosed (rhysPolytope V) := by
  have hEq : rhysPolytope V =
      (⋂ v : V, {p : (V → ℝ) × ({S : Finset V // S.card = 2} → ℝ) | 0 ≤ p.1 v} ∩
        {p | p.1 v ≤ 1}) ∩
      (⋂ S : {S : Finset V // S.card = 2},
        {p | (∑ v ∈ S.1, p.1 v) - 1 ≤ p.2 S} ∩
        ((⋂ v ∈ S.1, {p | p.2 S ≤ p.1 v}) ∩
        {p | 0 ≤ p.2 S})) := by
    ext p
    simp only [mem_rhysPolytope_iff, isRhysFeasible_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun v ↦ IsClosed.inter ?_ ?_)
    (isClosed_iInter fun S ↦ IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_le continuous_const ((continuous_apply v).comp continuous_fst)
  · exact isClosed_le ((continuous_apply v).comp continuous_fst) continuous_const
  · exact isClosed_le
      ((continuous_finsetSum S.1 fun v _ ↦ (continuous_apply v).comp continuous_fst).sub
        continuous_const)
      ((continuous_apply S).comp continuous_snd)
  · exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_apply S).comp continuous_snd)
        ((continuous_apply v).comp continuous_fst)
  · exact isClosed_le continuous_const ((continuous_apply S).comp continuous_snd)

/-- The Rhys LP polytope is compact in the product topology (for any vertex type `V`, by
Tychonoff's theorem on the unit box `[0, 1]^V × [0, 1]^{\binom{V}{2}}`). -/
theorem isCompact_rhysPolytope (V : Type*) : IsCompact (rhysPolytope V) := by
  have hbox : IsCompact
      ((Set.pi Set.univ fun _ : V ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        (Set.pi Set.univ fun _ : {S : Finset V // S.card = 2} ↦ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine hbox.of_isClosed_subset (isClosed_rhysPolytope V) fun p hp ↦ ?_
  rw [mem_rhysPolytope_iff] at hp
  exact ⟨fun v _ ↦ ⟨hp.nonneg_x v, hp.le_one_x v⟩, fun S _ ↦ ⟨hp.nonneg_y S, hp.le_one_y S⟩⟩

section FintypeObjective

variable [Fintype V]

/-- The Rhys LP linear objective function $F_c(x, y) = c_\emptyset + \sum_{v \in V} c_{\{v\}} x_v
+ \sum_{S \in \binom{V}{2}} c_S y_S$ extending the quadratic multilinear polynomial $f_c$. -/
def rhysObj (c : {S : Finset V // S.card ≤ 2} → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) : ℝ :=
  c ⟨∅, Nat.zero_le 2⟩ + (∑ v : V, c ⟨{v}, by simp⟩ * x v) +
    ∑ S : {S : Finset V // S.card = 2}, c ⟨S.1, S.2.le⟩ * y S

lemma rhysObj_def (c : {S : Finset V // S.card ≤ 2} → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    rhysObj c x y = c ⟨∅, Nat.zero_le 2⟩ + (∑ v : V, c ⟨{v}, by simp⟩ * x v) +
      ∑ S : {S : Finset V // S.card = 2}, c ⟨S.1, S.2.le⟩ * y S := rfl

@[simp, grind =]
lemma rhysObj_apply (c : {S : Finset V // S.card ≤ 2} → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    rhysObj c x y = c ⟨∅, Nat.zero_le 2⟩ + (∑ v : V, c ⟨{v}, by simp⟩ * x v) +
      ∑ S : {S : Finset V // S.card = 2}, c ⟨S.1, S.2.le⟩ * y S := rfl

/-- Evaluating `rhysObj` on the product lift `(x, rhysProdLift x)` recovers the full quadratic
multilinear polynomial $\sum_{|S| \le 2} c_S \prod_{v \in S} x_v$. -/
theorem rhysObj_rhysProdLift (c : {S : Finset V // S.card ≤ 2} → ℝ) (x : V → ℝ) :
    rhysObj c x (rhysProdLift x) =
      ∑ S : {S : Finset V // S.card ≤ 2}, c S * ∏ v ∈ S.1, x v := by
  classical
  let f : {S : Finset V // S.card ≤ 2} → ℝ := fun S ↦ c S * ∏ v ∈ S.1, x v
  have hsplit : ∑ S : {S : Finset V // S.card ≤ 2}, f S =
      (∑ S ∈ Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ S.1.card = 0, f S) +
      (∑ S ∈ Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ S.1.card = 1, f S) +
      (∑ S ∈ Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ S.1.card = 2, f S) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : {S : Finset V // S.card ≤ 2} ↦
      S.1.card = 2) f]
    rw [add_comm]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ ¬ S.1.card = 2)
      (fun S ↦ S.1.card = 0) f]
    congr 1
    · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := S.2; omega
  have h0 : (∑ S ∈ Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ S.1.card = 0, f S) =
      c ⟨∅, Nat.zero_le 2⟩ := by
    have hset : (Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ S.1.card = 0) =
        {⟨∅, Nat.zero_le 2⟩} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.card_eq_zero, Subtype.ext_iff]
    rw [hset, Finset.sum_singleton]
    simp [f]
  have h1 : (∑ S ∈ Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ S.1.card = 1, f S) =
      ∑ v : V, c ⟨{v}, by simp⟩ * x v := by
    symm
    refine Finset.sum_bij (fun (v : V) _ ↦ ⟨{v}, by simp⟩) ?_ ?_ ?_ ?_
    · intro v _; simp
    · intro u _ v _ h
      have : ({u} : Finset V) = {v} := congrArg Subtype.val h
      exact Finset.singleton_injective this
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hS
      exact ⟨v, Finset.mem_univ v, Subtype.ext hv.symm⟩
    · intro v _; simp [f]
  have h2 : (∑ S ∈ Finset.univ.filter fun S : {S : Finset V // S.card ≤ 2} ↦ S.1.card = 2, f S) =
      ∑ S : {S : Finset V // S.card = 2}, c ⟨S.1, S.2.le⟩ * rhysProdLift x S := by
    symm
    refine Finset.sum_bij (fun (S : {S : Finset V // S.card = 2}) _ ↦ ⟨S.1, S.2.le⟩) ?_ ?_ ?_ ?_
    · intro S _; simp [S.2]
    · intro S₁ _ S₂ _ h
      exact Subtype.ext (congrArg (fun T : {S : Finset V // S.card ≤ 2} ↦ T.1) h)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact ⟨⟨S.1, hS⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro S _; simp [f, rhysProdLift_apply]
  rw [hsplit, h0, h1, h2, rhysObj_def]

/-- On any Rhys-feasible pair `(x, y)` with binary `x`, `rhysObj c x y` equals the quadratic
multilinear polynomial $\sum_{|S| \le 2} c_S \prod_{v \in S} x_v$. -/
theorem rhysObj_eq_of_isBinaryVec (c : {S : Finset V // S.card ≤ 2} → ℝ)
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysFeasible x y) (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    rhysObj c x y = ∑ S : {S : Finset V // S.card ≤ 2}, c S * ∏ v ∈ S.1, x v := by
  rw [h.eq_rhysProdLift_of_isBinaryVec hx, rhysObj_rhysProdLift]

/-- The Rhys LP objective is continuous on `(V → ℝ) × ({S : Finset V // S.card = 2} → ℝ)`. -/
theorem continuous_rhysObj (c : {S : Finset V // S.card ≤ 2} → ℝ) :
    Continuous (fun p : (V → ℝ) × ({S : Finset V // S.card = 2} → ℝ) ↦ rhysObj c p.1 p.2) := by
  simp only [rhysObj_def]
  refine Continuous.add (Continuous.add continuous_const ?_) ?_
  · exact continuous_finsetSum _ fun v _ ↦
      continuous_const.mul ((continuous_apply v).comp continuous_fst)
  · exact continuous_finsetSum _ fun S _ ↦
      continuous_const.mul ((continuous_apply S).comp continuous_snd)

/-- Predicate asserting that `(x, y)` is an optimal solution to the Rhys LP for `c`. -/
def IsRhysOptimal (c : {S : Finset V // S.card ≤ 2} → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) : Prop :=
  IsRhysFeasible x y ∧ ∀ x' y', IsRhysFeasible x' y' → rhysObj c x y ≤ rhysObj c x' y'

lemma isRhysOptimal_def (c : {S : Finset V // S.card ≤ 2} → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    IsRhysOptimal c x y =
      (IsRhysFeasible x y ∧ ∀ x' y', IsRhysFeasible x' y' → rhysObj c x y ≤ rhysObj c x' y') :=
  rfl

@[simp, grind =]
lemma isRhysOptimal_iff (c : {S : Finset V // S.card ≤ 2} → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    IsRhysOptimal c x y ↔
      IsRhysFeasible x y ∧ ∀ x' y', IsRhysFeasible x' y' → rhysObj c x y ≤ rhysObj c x' y' :=
  Iff.rfl

/-- Every Rhys LP optimal solution is Rhys-feasible. -/
theorem IsRhysOptimal.isRhysFeasible {c : {S : Finset V // S.card ≤ 2} → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} (h : IsRhysOptimal c x y) :
    IsRhysFeasible x y := h.1

/-- Every Rhys LP optimal solution achieves objective value at most that of any feasible pair. -/
theorem IsRhysOptimal.le_of_isRhysFeasible {c : {S : Finset V // S.card ≤ 2} → ℝ}
    {x x' : V → ℝ} {y y' : {S : Finset V // S.card = 2} → ℝ}
    (h : IsRhysOptimal c x y) (h' : IsRhysFeasible x' y') :
    rhysObj c x y ≤ rhysObj c x' y' := h.2 x' y' h'

/-- **Unconditional Rhys LP Attainment Theorem**: for every finite vertex set `V` and every
quadratic coefficient vector `c`, the Rhys LP admits an optimal solution `(x, y)`. -/
theorem exists_isRhysOptimal (c : {S : Finset V // S.card ≤ 2} → ℝ) :
    ∃ x y, IsRhysOptimal c x y := by
  obtain ⟨⟨x, y⟩, hmem, hmin⟩ :=
    (isCompact_rhysPolytope V).exists_isMinOn (rhysPolytope_nonempty V)
      (continuous_rhysObj c).continuousOn
  exact ⟨x, y, hmem, fun x' y' h' ↦ hmin (a := (x', y')) h'⟩

/-- The optimal value $\min \{ F_c(x, y) \mid (x, y) \in \Lambda_V \}$ of the Rhys LP. -/
noncomputable def rhysOptVal (c : {S : Finset V // S.card ≤ 2} → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x y, IsRhysFeasible x y ∧ rhysObj c x y = r}

lemma rhysOptVal_def (c : {S : Finset V // S.card ≤ 2} → ℝ) :
    rhysOptVal c = sInf {r : ℝ | ∃ x y, IsRhysFeasible x y ∧ rhysObj c x y = r} := rfl

private lemma bddBelow_rhysObj_values (c : {S : Finset V // S.card ≤ 2} → ℝ) :
    BddBelow {r : ℝ | ∃ x y, IsRhysFeasible x y ∧ rhysObj c x y = r} := by
  obtain ⟨x₀, y₀, hopt⟩ := exists_isRhysOptimal c
  refine ⟨rhysObj c x₀ y₀, ?_⟩
  rintro r ⟨x, y, hfeas, rfl⟩
  exact hopt.le_of_isRhysFeasible hfeas

/-- Every Rhys-feasible pair has objective value at least `rhysOptVal c`. -/
theorem rhysOptVal_le_of_isRhysFeasible (c : {S : Finset V // S.card ≤ 2} → ℝ)
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} (h : IsRhysFeasible x y) :
    rhysOptVal c ≤ rhysObj c x y :=
  csInf_le (bddBelow_rhysObj_values c) ⟨x, y, h, rfl⟩

/-- Every Rhys LP optimal solution attains `rhysOptVal c`. -/
theorem IsRhysOptimal.rhysObj_eq_rhysOptVal {c : {S : Finset V // S.card ≤ 2} → ℝ}
    {x : V → ℝ} {y : {S : Finset V // S.card = 2} → ℝ} (h : IsRhysOptimal c x y) :
    rhysObj c x y = rhysOptVal c := by
  refine le_antisymm ?_ (rhysOptVal_le_of_isRhysFeasible c h.isRhysFeasible)
  refine le_csInf ⟨rhysObj c x y, x, y, h.isRhysFeasible, rfl⟩ ?_
  rintro r ⟨x', y', hfeas, rfl⟩
  exact h.le_of_isRhysFeasible hfeas

/-- A pair `(x, y)` is optimal for the Rhys LP iff it is feasible and achieves `rhysOptVal c`. -/
theorem isRhysOptimal_iff_rhysObj_eq_rhysOptVal (c : {S : Finset V // S.card ≤ 2} → ℝ)
    (x : V → ℝ) (y : {S : Finset V // S.card = 2} → ℝ) :
    IsRhysOptimal c x y ↔ IsRhysFeasible x y ∧ rhysObj c x y = rhysOptVal c := by
  constructor
  · intro h
    exact ⟨h.isRhysFeasible, h.rhysObj_eq_rhysOptVal⟩
  · rintro ⟨hfeas, heq⟩
    refine ⟨hfeas, fun x' y' h' ↦ ?_⟩
    rw [heq]
    exact rhysOptVal_le_of_isRhysFeasible c h'

end FintypeObjective

end PolytopeAndOptimality

/-! ### Integral domain $S(x)$ and induced Boolean assignment -/

section IntegralDomain

variable {V : Type*} [Fintype V]

/-- The integral domain $S(x) := \{v \in V \mid x_v \in \{0, 1\}\}$ of a real vector `x : V → ℝ`. -/
noncomputable def integralDomain (x : V → ℝ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ x v = 0 ∨ x v = 1

lemma integralDomain_def (x : V → ℝ) :
    integralDomain x = (by classical exact Finset.univ.filter fun v ↦ x v = 0 ∨ x v = 1) := rfl

@[simp, grind =]
lemma mem_integralDomain_iff (x : V → ℝ) (v : V) :
    v ∈ integralDomain x ↔ x v = 0 ∨ x v = 1 := by
  classical simp [integralDomain]

/-- The integral domain of `x` is the entire vertex set `Finset.univ` iff `x` is binary. -/
theorem integralDomain_eq_univ_iff (x : V → ℝ) :
    integralDomain x = Finset.univ ↔ PaperLib.UnitCommitment.IsBinaryVec x := by
  rw [Finset.eq_univ_iff_forall, PaperLib.UnitCommitment.isBinaryVec_iff]
  simp only [mem_integralDomain_iff]

/-- The partial Boolean assignment on `integralDomain x` induced by `x` (`true` iff `x v = 1`). -/
noncomputable def integralAssign (x : V → ℝ) : integralDomain x → Bool :=
  fun v ↦ by classical exact decide (x v.1 = 1)

lemma integralAssign_def (x : V → ℝ) :
    integralAssign x = fun v ↦ by classical exact decide (x v.1 = 1) := rfl

@[simp, grind =]
lemma integralAssign_eq_true_iff (x : V → ℝ) (v : integralDomain x) :
    integralAssign x v = true ↔ x v.1 = 1 := by
  classical simp [integralAssign]

@[simp, grind =]
lemma integralAssign_eq_false_iff (x : V → ℝ) (v : integralDomain x) :
    integralAssign x v = false ↔ x v.1 = 0 := by
  classical
  have hv : x v.1 = 0 ∨ x v.1 = 1 := (mem_integralDomain_iff x v.1).mp v.2
  simp only [integralAssign, decide_eq_false_iff_not]
  constructor
  · intro hne
    rcases hv with h0 | h1
    · exact h0
    · exact absurd h1 hne
  · intro h0 h1
    linarith

/-- Decoding `integralAssign x v` as `1` for `true` and `0` for `false` recovers `x v.1`. -/
theorem ite_integralAssign_eq (x : V → ℝ) (v : integralDomain x) :
    (if integralAssign x v then (1 : ℝ) else 0) = x v.1 := by
  by_cases h : integralAssign x v = true
  · simp [h, (integralAssign_eq_true_iff x v).mp h]
  · have hf : integralAssign x v = false := Bool.eq_false_iff.mpr h
    simp [hf, (integralAssign_eq_false_iff x v).mp hf]

end IntegralDomain

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private def finTwoPair : {S : Finset (Fin 2) // S.card = 2} :=
  ⟨Finset.univ, by decide⟩

private lemma eq_finTwoPair (S : {S : Finset (Fin 2) // S.card = 2}) : S = finTwoPair := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card S.1 (by simpa using S.2)

/-- Positive fractional `Fin 2` witness: `(1/2, 1/2)` with `y = 0` is Rhys-feasible. -/
theorem isRhysFeasible_half_fin_two_witness :
    IsRhysFeasible (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 0 := by
  refine ⟨fun _ ↦ by norm_num, fun S ↦ ?_⟩
  rw [eq_finTwoPair S]
  simp only [finTwoPair, Fin.sum_univ_two, Pi.zero_apply]
  refine ⟨by norm_num, fun _ _ ↦ by norm_num, le_rfl⟩

/-- Negative `Fin 2` witness: `(1, 1)` with `y = 0` violates the McCormick lower bound and is not
Rhys-feasible. -/
theorem not_isRhysFeasible_one_zero_fin_two_witness :
    ¬ IsRhysFeasible (1 : Fin 2 → ℝ) 0 := by
  intro h
  have hlb := h.ge_sum_sub_one finTwoPair
  simp only [finTwoPair, Fin.sum_univ_two, Pi.one_apply, Pi.zero_apply] at hlb
  norm_num at hlb

private lemma rhysObj_finTwoQuad (x : Fin 2 → ℝ)
    (y : {S : Finset (Fin 2) // S.card = 2} → ℝ) :
    rhysObj (fun S : {S : Finset (Fin 2) // S.card ≤ 2} ↦
      if S.1.card = 1 then (-1 : ℝ) else if S.1.card = 2 then 2 else 0) x y =
      -x 0 - x 1 + 2 * y finTwoPair := by
  rw [rhysObj_def]
  have hsum2 : (∑ S : {S : Finset (Fin 2) // S.card = 2},
      (if S.1.card = 1 then (-1 : ℝ) else if S.1.card = 2 then 2 else 0) * y S) =
      2 * y finTwoPair := by
    have huniv : (Finset.univ : Finset {S : Finset (Fin 2) // S.card = 2}) = {finTwoPair} := by
      ext S; simp [eq_finTwoPair S]
    rw [huniv, Finset.sum_singleton]
    simp [finTwoPair]
  rw [hsum2, Fin.sum_univ_two]
  simp only [Finset.card_empty, Finset.card_singleton]
  norm_num
  ring

/-- Positive fractional `Fin 2` witness for `IsRhysOptimal`: `(1/2, 1/2)` with `y = 0` attains the
Rhys LP minimum `-1` for `-x 0 - x 1 + 2 * y {0, 1}`. -/
theorem isRhysOptimal_fin_two_witness :
    IsRhysOptimal (fun S : {S : Finset (Fin 2) // S.card ≤ 2} ↦
      if S.1.card = 1 then (-1 : ℝ) else if S.1.card = 2 then 2 else 0)
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) 0 := by
  refine ⟨isRhysFeasible_half_fin_two_witness, fun x' y' h' ↦ ?_⟩
  rw [rhysObj_finTwoQuad, rhysObj_finTwoQuad]
  have hlb := h'.ge_sum_sub_one finTwoPair
  have hnn := h'.nonneg_y finTwoPair
  simp only [finTwoPair, Fin.sum_univ_two, Pi.zero_apply] at hlb hnn ⊢
  linarith

/-- Negative `Fin 2` witness for `IsRhysOptimal`: `(0, 0)` is Rhys-feasible but not optimal for
`-x 0 - x 1 + 2 * y {0, 1}`. -/
theorem not_isRhysOptimal_fin_two_witness :
    ¬ IsRhysOptimal (fun S : {S : Finset (Fin 2) // S.card ≤ 2} ↦
      if S.1.card = 1 then (-1 : ℝ) else if S.1.card = 2 then 2 else 0)
      (0 : Fin 2 → ℝ) 0 := by
  intro h
  have hle := h.le_of_isRhysFeasible isRhysFeasible_half_fin_two_witness
  rw [rhysObj_finTwoQuad, rhysObj_finTwoQuad] at hle
  simp only [Pi.zero_apply] at hle
  norm_num at hle

/-- Nontrivial `Fin 2` witnesses for `integralDomain` and `integralAssign`: the mixed point
`![1, 1/2]` has integral domain `{0}` (positive at `0`, negative at `1`) with induced value
`true` at `0`, while the fractional point `(1/2, 1/2)` has empty integral domain. -/
theorem integralDomain_fin_two_witness :
    (0 : Fin 2) ∈ integralDomain (![(1 : ℝ), 1 / 2]) ∧
      (1 : Fin 2) ∉ integralDomain (![(1 : ℝ), 1 / 2]) ∧
      integralAssign (![(1 : ℝ), 1 / 2])
        ⟨0, (mem_integralDomain_iff _ 0).mpr (Or.inr rfl)⟩ = true ∧
      integralDomain (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mem_integralDomain_iff _ 0).mpr (Or.inr rfl)
  · intro h
    rcases (mem_integralDomain_iff _ 1).mp h with h0 | h1
    · norm_num at h0
    · norm_num at h1
  · exact (integralAssign_eq_true_iff _ _).mpr rfl
  · ext v
    simp only [mem_integralDomain_iff, Finset.notMem_empty, iff_false]
    rintro (h0 | h1)
    · norm_num at h0
    · norm_num at h1

end Witnesses

end Optimization.Qubo
