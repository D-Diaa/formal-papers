module

public import PaperLib.Statistics.GraphicalModel.Core.DAGDSeparationFactorization

/-!
# Causal Identification, Pearl's do-Calculus, and Back-Door / Front-Door Adjustment

This module formalizes interventional distributions and causal effect identification on finite
directed acyclic graphical models (`Digraph V`) over finite state spaces:

1. Coordinate patching (`patchOn`), discrete conditional cylinder probabilities (`condProb`), and
   truncated interventional `do(X = x₀)` factorizations (`doCPT`, `doDist`, `doDist_apply`,
   `isProbDist_doDist`, `isDirectedGlobalMarkov_doDist`, `doDist_union`).
2. Pearl's three rules of `do`-calculus (`doCalculus_rule1`, `doCalculus_rule2`, `doCalculus_rule3`)
   on finite strictly positive Bayesian networks via an augmented DAG with intervention indicators.
3. Pearl's back-door and front-door identification criteria and adjustment formulas
   (`IsBackDoorAdmissible`, `pearlBackdoor_doIntervention_adjustment`, `IsFrontDoorAdmissible`,
   `pearlFrontdoor_identification_formula`).
4. Concrete non-vacuity and confounding-bias witnesses on `Fin 3` (`confounderDigraphFinThree`) and
   `Fin 4` (`frontdoorDigraphFinFour`), culminating in
   `exists_nontrivial_backdoor_frontdoor_witnesses`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Function MeasureTheory Relation ProbabilityTheory PaperLib.Statistics.GraphicalModel.Core
open scoped BigOperators

namespace Statistics.Causal.BackdoorIdentification

/-! ### 1. Coordinate Patching, Conditional Probabilities, and `do(X = x₀)` Factorizations -/

section CoordinatePatching
variable {V : Type*} {α : V → Type*}

/-- Override a configuration `x : ∀ v, α v` on coordinates in `S : Set V` with `s`. -/
@[expose] noncomputable def patchOn (S : Set V) (s : ∀ v : S, α v.1) (x : ∀ v, α v) :
    ∀ v, α v := by
  classical exact fun v ↦ if hv : v ∈ S then s ⟨v, hv⟩ else x v

/-- Definitional equality for `patchOn`. -/
lemma patchOn_def (S : Set V) (s : ∀ v : S, α v.1) (x : ∀ v, α v) :
    patchOn S s x = fun v ↦ by classical exact if hv : v ∈ S then s ⟨v, hv⟩ else x v := rfl

/-- On coordinates `v ∈ S`, `patchOn S s x v` equals `s ⟨v, hv⟩`. -/
@[simp, grind =] theorem patchOn_of_mem {S : Set V} (s : ∀ v : S, α v.1) (x : ∀ v, α v)
    {v : V} (hv : v ∈ S) : patchOn S s x v = s ⟨v, hv⟩ := by
  classical dsimp only [patchOn]; exact dite_eq_left hv

/-- On coordinates `v ∉ S`, `patchOn S s x v` equals `x v`. -/
@[simp, grind =] theorem patchOn_of_notMem {S : Set V} (s : ∀ v : S, α v.1) (x : ∀ v, α v)
    {v : V} (hv : v ∉ S) : patchOn S s x v = x v := by
  classical dsimp only [patchOn]; exact dite_eq_right hv

/-- `patchOn S s x` agrees with `x` on the complement of `S`. -/
theorem patchOn_eq_on_compl (S : Set V) (s : ∀ v : S, α v.1) (x : ∀ v, α v) :
    ∀ ⦃v : V⦄, v ∉ S → patchOn S s x v = x v := fun _ hv ↦ patchOn_of_notMem s x hv

/-- Patching on disjoint coordinate sets `S` and `T` commutes. -/
theorem patchOn_comm {S T : Set V} (hST : Disjoint S T) (s : ∀ v : S, α v.1)
    (t : ∀ v : T, α v.1) (x : ∀ v, α v) :
    patchOn S s (patchOn T t x) = patchOn T t (patchOn S s x) := by
  funext v; by_cases hvS : v ∈ S
  · rw [patchOn_of_mem s _ hvS, patchOn_of_notMem t _ (Set.disjoint_left.mp hST hvS),
      patchOn_of_mem s _ hvS]
  · by_cases hvT : v ∈ T
    · rw [patchOn_of_notMem s _ hvS, patchOn_of_mem t _ hvT, patchOn_of_mem t _ hvT]
    · rw [patchOn_of_notMem s _ hvS, patchOn_of_notMem t _ hvT,
        patchOn_of_notMem t _ hvT, patchOn_of_notMem s _ hvS]

/-- Patching `x` with its own restriction to `S` leaves `x` unchanged. -/
@[simp] theorem patchOn_self (S : Set V) (x : ∀ v, α v) : patchOn S (fun v ↦ x v.1) x = x :=
  funext fun v ↦ by by_cases hv : v ∈ S <;> simp [hv]

/-- Patching on `∅` leaves `x` unchanged. -/
@[simp] theorem patchOn_empty (s : ∀ v : (∅ : Set V), α v.1) (x : ∀ v, α v) :
    patchOn ∅ s x = x := funext fun v ↦ patchOn_of_notMem s x (Set.notMem_empty v)

end CoordinatePatching

section ConditionalCylinderProb
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]

/-- Discrete conditional cylinder probability `P(Y = x_Y | W = x_W)`. -/
@[expose] noncomputable def condProb (p : (∀ v, α v) → ℝ) (Y W : Set V) (x : ∀ v, α v) : ℝ :=
  cylinderMarginal p (Y ∪ W) x / cylinderMarginal p W x

/-- Definitional equality for `condProb`. -/
lemma condProb_def (p : (∀ v, α v) → ℝ) (Y W : Set V) (x : ∀ v, α v) :
    condProb p Y W x = cylinderMarginal p (Y ∪ W) x / cylinderMarginal p W x := rfl

/-- `condProb p Y W` depends only on the coordinates in `Y ∪ W`. -/
theorem dependsOn_condProb (p : (∀ v, α v) → ℝ) (Y W : Set V) :
    DependsOn (condProb p Y W) (Y ∪ W) := fun _ _ hxy ↦ by
  dsimp only [condProb]
  rw [dependsOn_cylinderMarginal p (Y ∪ W) hxy,
    dependsOn_cylinderMarginal p W (fun v hvW ↦ hxy v (Or.inr hvW))]

/-- Conditioning on `∅` reduces `condProb p Y ∅ x` to `cylinderMarginal p Y x`. -/
theorem condProb_empty_right [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    (Y : Set V) (x : ∀ v, α v) : condProb p Y ∅ x = cylinderMarginal p Y x := by
  dsimp only [condProb]; rw [Set.union_empty, cylinderMarginal_empty, hp.sum_eq_one, div_one]

/-- For pointwise nonnegative `p`, `condProb p Y W x` is nonnegative. -/
theorem condProb_nonneg {p : (∀ v, α v) → ℝ} (hp : ∀ y, 0 ≤ p y) (Y W : Set V) (x : ∀ v, α v) :
    0 ≤ condProb p Y W x :=
  div_nonneg (cylinderMarginal_nonneg hp _ x) (cylinderMarginal_nonneg hp _ x)

/-- Conditional independence `configCondIndep hp Y Z W` implies invariance of `condProb p Y`
when dropping `Z` from `Z ∪ W` at any configuration `x` with positive `Z ∪ W`-marginal. -/
theorem condProb_eq_of_configCondIndep [Fintype (∀ v, α v)] {p : (∀ v, α v) → ℝ} (hp : IsProbDist p)
    {Y Z W : Set V} (hCI : configCondIndep hp Y Z W) (hdisj : Disjoint (Y \ W) (Z \ W))
    {x : ∀ v, α v} (hpos : 0 < cylinderMarginal p (Z ∪ W) x) :
    condProb p Y (Z ∪ W) x = condProb p Y W x := by
  dsimp only [condProb]
  have hW_pos : 0 < cylinderMarginal p W x :=
    hpos.trans_le (cylinderMarginal_mono_subset hp.nonneg Set.subset_union_right x)
  have hmarg := (configCondIndep_iff_cylinderMarginal hp hdisj).mp hCI x
  have h1 : (Y \ W) ∪ (Z \ W) ∪ W = Y ∪ (Z ∪ W) := by
    ext v; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  rw [h1, Set.sdiff_union_self, Set.sdiff_union_self] at hmarg
  rw [div_eq_div_iff hpos.ne' hW_pos.ne', hmarg]

/-- **Cylinder marginalization over a disjoint block**: summing `cylinderMarginal p (S ∪ Z)` over
all assignments `z` to `Z` yields `cylinderMarginal p S x` whenever `Disjoint Z S`. -/
theorem sum_cylinderMarginal_patchOn (p : (∀ v, α v) → ℝ) {Z S : Set V}
    [Fintype (∀ v : Z, α v.1)] (hZS : Disjoint Z S) (x : ∀ v, α v) :
    ∑ z : (∀ v : Z, α v.1), cylinderMarginal p (S ∪ Z) (patchOn Z z x) =
      cylinderMarginal p S x := by
  classical
  simp_rw [cylinderMarginal_eq_sum]
  refine (congrArg (fun i : Fintype (∀ v : Z, α v.1) ↦
    @Finset.sum _ ℝ _ (@Finset.univ _ i) _) (Subsingleton.elim _ Pi.instFintype)).trans ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyS : ∀ v ∈ S, y v = x v
  · rw [ite_eq_left hyS, Finset.sum_eq_single (fun v : Z ↦ y v.1)]
    · refine ite_eq_left fun v hv ↦ hv.elim
        (fun hvS ↦ by rw [patchOn_of_notMem _ _ (Set.disjoint_right.mp hZS hvS), hyS v hvS])
        (fun hvZ ↦ by rw [patchOn_of_mem _ _ hvZ])
    · intro z _ hne; refine ite_eq_right fun hall ↦ hne (funext fun v ↦ ?_)
      have hv := hall v.1 (Or.inr v.2); rw [patchOn_of_mem _ _ v.2] at hv; exact hv.symm
    · exact fun hmem ↦ (hmem (@Finset.mem_univ _ Pi.instFintype _)).elim
  · rw [ite_eq_right hyS]
    refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right fun hall ↦ hyS fun v hvS ↦ ?_
    have hv := hall v (Or.inl hvS)
    rwa [patchOn_of_notMem _ _ (Set.disjoint_right.mp hZS hvS)] at hv

/-- **Law of total probability for conditional cylinder probabilities**: for `Disjoint Z (Y ∪ W)`
and positive marginals on `Z ∪ W`, `condProb p Y W x` expands by conditioning on `Z`. -/
theorem condProb_eq_sum_mul (p : (∀ v, α v) → ℝ) {Z Y W : Set V} [Fintype (∀ v : Z, α v.1)]
    (hdisj : Disjoint Z (Y ∪ W)) (x : ∀ v, α v)
    (hpos : ∀ z : (∀ v : Z, α v.1), 0 < cylinderMarginal p (Z ∪ W) (patchOn Z z x)) :
    condProb p Y W x =
      ∑ z : (∀ v : Z, α v.1),
        condProb p Y (Z ∪ W) (patchOn Z z x) * condProb p Z W (patchOn Z z x) := by
  have hZW : Disjoint Z W := hdisj.mono_right Set.subset_union_right
  have hterm : ∀ z : (∀ v : Z, α v.1),
      condProb p Y (Z ∪ W) (patchOn Z z x) * condProb p Z W (patchOn Z z x) =
        cylinderMarginal p ((Y ∪ W) ∪ Z) (patchOn Z z x) / cylinderMarginal p W x := fun z ↦ by
    dsimp only [condProb]
    have hW_eq : cylinderMarginal p W (patchOn Z z x) = cylinderMarginal p W x :=
      dependsOn_cylinderMarginal p W fun v hvW ↦
        patchOn_of_notMem z x (Set.disjoint_right.mp hZW hvW)
    have hunion : Y ∪ (Z ∪ W) = (Y ∪ W) ∪ Z := by ext v; simp only [Set.mem_union]; tauto
    rw [hW_eq, hunion]; exact div_mul_div_cancel₀ (hpos z).ne'
  simp_rw [hterm, ← Finset.sum_div, sum_cylinderMarginal_patchOn p hdisj x]; rfl

end ConditionalCylinderProb

section TruncatedDoFactorization
variable {V : Type*} {α : V → Type*}

section ExplicitCPT
variable (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)

/-- Interventional CPT family on `D.deleteInEdges X`: vertices `v ∈ X` receive a deterministic
point mass at `x₀ v`, while vertices `v ∉ X` retain `K v`. -/
@[expose] noncomputable def doCPT (X : Set V) (x₀ : ∀ v, α v) :
    ∀ v : V, (∀ w : (D.deleteInEdges X).inNeighborSet v, α w.1) → α v → ℝ := by
  classical
  exact fun v u a ↦
    if hvX : v ∈ X then (if a = x₀ v then 1 else 0)
    else K v (fun w ↦ u ⟨w.1, ⟨hvX, w.2⟩⟩) a

/-- Definitional equality for `doCPT`. -/
lemma doCPT_def (X : Set V) (x₀ : ∀ v, α v) :
    doCPT D K X x₀ = (by
      classical
      exact fun v u a ↦
        if hvX : v ∈ X then (if a = x₀ v then 1 else 0)
        else K v (fun w ↦ u ⟨w.1, ⟨hvX, w.2⟩⟩) a) := rfl

/-- Evaluation of `doCPT D K X x₀` at an intervened vertex `v ∈ X`. -/
@[simp, grind =] theorem doCPT_of_mem {X : Set V} (x₀ : ∀ v, α v) {v : V} (hv : v ∈ X)
    (u : ∀ w : (D.deleteInEdges X).inNeighborSet v, α w.1) (a : α v) :
    doCPT D K X x₀ v u a = by classical exact if a = x₀ v then 1 else 0 := by
  classical dsimp only [doCPT]; exact dite_eq_left hv

/-- Evaluation of `doCPT D K X x₀` at a non-intervened vertex `v ∉ X`. -/
@[simp, grind =] theorem doCPT_of_notMem {X : Set V} (x₀ : ∀ v, α v) {v : V} (hv : v ∉ X)
    (u : ∀ w : (D.deleteInEdges X).inNeighborSet v, α w.1) (a : α v) :
    doCPT D K X x₀ v u a = K v (fun w ↦ u ⟨w.1, ⟨hv, w.2⟩⟩) a := by
  classical dsimp only [doCPT]; exact dite_eq_right hv

variable [Fintype V]

/-- The interventional distribution `P(· | do(X = x₀))` over `D` with structural CPT family `K`. -/
@[expose] noncomputable def doDist (X : Set V) (x₀ : ∀ v, α v) : (∀ v, α v) → ℝ :=
  bayesianJointDist (D.deleteInEdges X) (doCPT D K X x₀)

/-- Definitional equality for `doDist`. -/
lemma doDist_def (X : Set V) (x₀ : ∀ v, α v) :
    doDist D K X x₀ = bayesianJointDist (D.deleteInEdges X) (doCPT D K X x₀) := rfl

/-- **Truncated factorization formula** for `doDist D K X x₀`. -/
theorem doDist_apply (X : Set V) (x₀ x : ∀ v, α v) :
    doDist D K X x₀ x = by
      classical exact if ∀ v ∈ X, x v = x₀ v then
        ∏ v ∈ Finset.univ.filter (· ∉ X), K v (fun w ↦ x w.1) (x v)
      else 0 := by
  classical
  rw [doDist_def, bayesianJointDist_apply]; by_cases hx : ∀ v ∈ X, x v = x₀ v
  · rw [ite_eq_left hx, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∉ X)
      (fun v ↦ doCPT D K X x₀ v (fun w ↦ x w.1) (x v))]
    have h1 : (∏ v ∈ Finset.univ.filter (· ∉ X),
        doCPT D K X x₀ v (fun w ↦ x w.1) (x v)) =
        ∏ v ∈ Finset.univ.filter (· ∉ X), K v (fun w ↦ x w.1) (x v) :=
      Finset.prod_congr rfl fun v hv ↦ doCPT_of_notMem D K x₀ (Finset.mem_filter.mp hv).2 _ (x v)
    have h2 : (∏ v ∈ Finset.univ.filter (fun v ↦ ¬ (v ∉ X)),
        doCPT D K X x₀ v (fun w ↦ x w.1) (x v)) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by
        have hvX : v ∈ X := not_not.mp (Finset.mem_filter.mp hv).2
        rw [doCPT_of_mem D K x₀ hvX, ite_eq_left (hx v hvX)]
    rw [h1, h2, mul_one]
  · rw [ite_eq_right hx]; push Not at hx; obtain ⟨v₀, hv₀X, hv₀_ne⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ v₀) ?_
    rw [doCPT_of_mem D K x₀ hv₀X, ite_eq_right hv₀_ne]

/-- Truncated product evaluation of `doDist D K X x₀ x` when `∀ v ∈ X, x v = x₀ v`. -/
theorem doDist_apply_of_eq_on {X : Set V} {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) :
    doDist D K X x₀ x = by
      classical exact ∏ v : V, if v ∈ X then (1 : ℝ) else K v (fun w ↦ x w.1) (x v) := by
  classical
  rw [doDist_def, bayesianJointDist_apply]
  refine Finset.prod_congr rfl fun v _ ↦ ?_; by_cases hv : v ∈ X
  · rw [ite_eq_left hv, doCPT_of_mem D K x₀ hv, ite_eq_left (hx v hv)]
  · rw [ite_eq_right hv, doCPT_of_notMem D K x₀ hv]

/-- Vanishing of `doDist D K X x₀ x` when `x` disagrees with `x₀` on some vertex in `X`. -/
theorem doDist_eq_zero_of_exists_ne {X : Set V} {x₀ x : ∀ v, α v} (hx : ∃ v ∈ X, x v ≠ x₀ v) :
    doDist D K X x₀ x = 0 := by
  classical
  rw [doDist_apply]; exact ite_eq_right fun hall ↦ let ⟨v, hvX, h⟩ := hx; h (hall v hvX)

/-- `doDist D K X x₀` depends on `x₀` only through its restriction to `X`. -/
theorem doDist_congr_target (X : Set V) {x₀ x₁ : ∀ v, α v} (h : ∀ v ∈ X, x₀ v = x₁ v) :
    doDist D K X x₀ = doDist D K X x₁ := by
  funext x; by_cases hx : ∀ v ∈ X, x v = x₀ v
  · rw [doDist_apply_of_eq_on D K hx,
      doDist_apply_of_eq_on D K (fun v hv ↦ (hx v hv).trans (h v hv))]
  · push Not at hx; obtain ⟨v, hv, hne⟩ := hx
    rw [doDist_eq_zero_of_exists_ne D K ⟨v, hv, hne⟩,
      doDist_eq_zero_of_exists_ne D K ⟨v, hv, fun e ↦ hne (e.trans (h v hv).symm)⟩]

/-- Intervening on the empty set recovers the observational joint `bayesianJointDist D K`. -/
@[simp] theorem doDist_empty (x₀ : ∀ v, α v) : doDist D K ∅ x₀ = bayesianJointDist D K := by
  funext x; rw [doDist_apply_of_eq_on D K (fun _ hv ↦ (Set.notMem_empty _ hv).elim),
    bayesianJointDist_apply]; simp

/-- Adding any subset `A ⊆ X` to the conditioning coordinates preserves `cylinderMarginal` of
`doDist D K X x₀` when `x` agrees with `x₀` on `X`. -/
theorem cylinderMarginal_doDist_union_subset [∀ v, Fintype (α v)]
    {A X : Set V} (hAX : A ⊆ X) {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) (S : Set V) :
    cylinderMarginal (doDist D K X x₀) (S ∪ A) x = cylinderMarginal (doDist D K X x₀) S x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; by_cases hyX : ∀ v ∈ X, y v = x v
  · have heq : (∀ v ∈ S ∪ A, y v = x v) ↔ (∀ v ∈ S, y v = x v) :=
      ⟨fun h v hv ↦ h v (Or.inl hv), fun h v hv ↦ hv.elim (h v) fun hvA ↦ hyX v (hAX hvA)⟩
    simp_rw [heq]
  · have hne : ∃ v ∈ X, y v ≠ x₀ v := by
      push Not at hyX; obtain ⟨v, hvX, hvy⟩ := hyX
      exact ⟨v, hvX, fun heq ↦ hvy (heq.trans (hx v hvX).symm)⟩
    rw [doDist_eq_zero_of_exists_ne D K hne, ite_self, ite_self]

/-- Adding an intervened set `X` to the conditioning coordinates preserves `cylinderMarginal` of
`doDist D K X x₀` when `x` agrees with `x₀` on `X`. -/
theorem cylinderMarginal_doDist_union_right [∀ v, Fintype (α v)]
    {X : Set V} {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) (S : Set V) :
    cylinderMarginal (doDist D K X x₀) (S ∪ X) x = cylinderMarginal (doDist D K X x₀) S x :=
  cylinderMarginal_doDist_union_subset D K Set.Subset.rfl hx S

/-- Sequential interventions `do(X = x₀)` followed by `do(Z = x₀)` coincide with
`do(X ∪ Z = x₀)`. -/
theorem doDist_union (X Z : Set V) (x₀ : ∀ v, α v) :
    doDist D K (X ∪ Z) x₀ = doDist (D.deleteInEdges X) (doCPT D K X x₀) Z x₀ := by
  classical
  funext x; rw [doDist_def, doDist_def, bayesianJointDist_apply, bayesianJointDist_apply]
  refine Finset.prod_congr rfl fun v _ ↦ ?_; by_cases hvZ : v ∈ Z
  · rw [doCPT_of_mem D K x₀ (Or.inr hvZ),
      doCPT_of_mem (D.deleteInEdges X) (doCPT D K X x₀) x₀ hvZ]
  · rw [doCPT_of_notMem (D.deleteInEdges X) (doCPT D K X x₀) x₀ hvZ]; by_cases hvX : v ∈ X
    · rw [doCPT_of_mem D K x₀ (Or.inl hvX), doCPT_of_mem D K x₀ hvX]
    · rw [doCPT_of_notMem D K x₀ (fun h : v ∈ X ∪ Z ↦ h.elim hvX hvZ), doCPT_of_notMem D K x₀ hvX]

/-- Removing any subset `A ⊆ X` from the conditioning set preserves `condProb` of `doDist`. -/
theorem condProb_doDist_union_subset [∀ v, Fintype (α v)]
    {A X : Set V} (hAX : A ⊆ X) {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) (Y W : Set V) :
    condProb (doDist D K X x₀) Y (A ∪ W) x = condProb (doDist D K X x₀) Y W x := by
  dsimp only [condProb]
  have hunion : Y ∪ (A ∪ W) = (Y ∪ W) ∪ A := by ext v; simp only [Set.mem_union]; tauto
  rw [hunion, Set.union_comm A W, cylinderMarginal_doDist_union_subset D K hAX hx (Y ∪ W),
    cylinderMarginal_doDist_union_subset D K hAX hx W]

/-- Removing an intervened set `X` from the left of the conditioning set preserves `condProb`. -/
theorem condProb_doDist_union_left [∀ v, Fintype (α v)]
    {X : Set V} {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) (Y W : Set V) :
    condProb (doDist D K X x₀) Y (X ∪ W) x = condProb (doDist D K X x₀) Y W x :=
  condProb_doDist_union_subset D K Set.Subset.rfl hx Y W

/-- Removing an intervened set `X` from the right of the conditioning set preserves `condProb`. -/
theorem condProb_doDist_union_right [∀ v, Fintype (α v)]
    {X : Set V} {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) (Y W : Set V) :
    condProb (doDist D K X x₀) Y (W ∪ X) x = condProb (doDist D K X x₀) Y W x := by
  rw [Set.union_comm W X, condProb_doDist_union_left D K hx Y W]

end ExplicitCPT

section ImplicitCPT
variable {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}

/-- Interventional surgery preserves validity of conditional probability table families. -/
theorem isCondProbTableFamily_doCPT [∀ v, Fintype (α v)] (hK : IsCondProbTableFamily D K)
    (X : Set V) (x₀ : ∀ v, α v) : IsCondProbTableFamily (D.deleteInEdges X) (doCPT D K X x₀) := by
  classical
  intro v u; rw [isProbDist_iff]; by_cases hv : v ∈ X
  · simp_rw [doCPT_of_mem D K x₀ hv]
    refine ⟨fun a ↦ by split_ifs; exacts [zero_le_one, le_rfl], ?_⟩
    rw [Finset.sum_ite_eq' Finset.univ (x₀ v)]; simp
  · simp_rw [doCPT_of_notMem D K x₀ hv]; exact ⟨hK.nonneg v _, hK.sum_eq_one v _⟩

variable [Fintype V] [∀ v, Fintype (α v)]

/-- `doDist D K X x₀` is a valid probability distribution on finite acyclic digraphs. -/
theorem isProbDist_doDist [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) (X : Set V) (x₀ : ∀ v, α v) :
    IsProbDist (doDist D K X x₀) :=
  isProbDist_bayesianJointDist (hD.deleteInEdges X) (isCondProbTableFamily_doCPT hK X x₀)

/-- `doDist D K X x₀` admits a Bayesian network factorization over `D.deleteInEdges X`. -/
theorem hasBayesianFactorization_doDist (hK : IsCondProbTableFamily D K)
    (X : Set V) (x₀ : ∀ v, α v) : HasBayesianFactorization (D.deleteInEdges X) (doDist D K X x₀) :=
  ⟨doCPT D K X x₀, isCondProbTableFamily_doCPT hK X x₀, rfl⟩

/-- `doDist D K X x₀` satisfies the directed global Markov property over `D.deleteInEdges X`. -/
theorem isDirectedGlobalMarkov_doDist [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) (X : Set V) (x₀ : ∀ v, α v) :
    IsDirectedGlobalMarkov (D.deleteInEdges X) (configCondIndep (isProbDist_doDist hD hK X x₀)) :=
  dagFactorizes_implies_globalMarkov (isProbDist_doDist hD hK X x₀) (hD.deleteInEdges X)
    (hasBayesianFactorization_doDist hK X x₀)

/-- Strict positivity of `bayesianJointDist D K` implies positivity of `doDist D K X x₀ x`
whenever `x` agrees with `x₀` on `X`. -/
theorem doDist_pos_of_eq_on (hK : IsCondProbTableFamily D K)
    (hpos : ∀ y, 0 < bayesianJointDist D K y) {X : Set V} {x₀ x : ∀ v, α v}
    (hx : ∀ v ∈ X, x v = x₀ v) : 0 < doDist D K X x₀ x := by
  classical
  rw [doDist_apply_of_eq_on D K hx]
  refine Finset.prod_pos fun v _ ↦ ?_; by_cases hv : v ∈ X
  · rw [ite_eq_left hv]; exact zero_lt_one
  · rw [ite_eq_right hv]; by_contra! hle
    exact (hpos x).ne' (Finset.prod_eq_zero (Finset.mem_univ v)
      (le_antisymm hle (hK.nonneg v _ (x v))))

/-- Conditioning `doDist D K X x₀` on `X` at any `x` agreeing with `x₀` on `X` yields `1`. -/
theorem cylinderMarginal_doDist_self [∀ v, Nonempty (α v)]
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K)
    {X : Set V} {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) :
    cylinderMarginal (doDist D K X x₀) X x = 1 := by
  classical
  have h := cylinderMarginal_doDist_union_right D K hx ∅
  rwa [Set.empty_union, cylinderMarginal_empty, (isProbDist_doDist hD hK X x₀).sum_eq_one] at h

/-- For pointwise nonnegative `p`, `p x ≤ cylinderMarginal p S x` for every set `S`. -/
theorem le_cylinderMarginal_self {p : (∀ v, α v) → ℝ} (hp : ∀ y, 0 ≤ p y)
    (S : Set V) (x : ∀ v, α v) : p x ≤ cylinderMarginal p S x := by
  classical
  rw [cylinderMarginal_eq_sum,
    ← (ite_eq_left (fun _ (_ : _ ∈ S) ↦ rfl) : (if ∀ v ∈ S, x v = x v then p x else 0) = p x)]
  exact Finset.single_le_sum (f := fun y ↦ if ∀ v ∈ S, y v = x v then p y else 0)
    (fun y _ ↦ by split_ifs; exacts [hp y, le_rfl]) (Finset.mem_univ x)

end ImplicitCPT

end TruncatedDoFactorization

/-! ### 2. Pearl's Three Rules of `do`-Calculus on Finite Positive DAGs -/

section DoCalculus
variable {V : Type*} {α : V → Type*}

private abbrev AugVert (V : Type*) (Z : Set V) := V ⊕ {z : V // z ∈ Z}
private abbrev AugState (α : V → Type*) (Z : Set V) : AugVert V Z → Type _
  | .inl v => α v | .inr _ => ULift Bool
private def augDigraph (D : Digraph V) (Z : Set V) : Digraph (AugVert V Z) where
  Adj u v := match u, v with
    | .inl a, .inl b => D.Adj a b | .inr z, .inl b => z.1 = b | _, .inr _ => False
private lemma not_transGen_augDigraph_inr {D : Digraph V} {Z : Set V}
    (u : AugVert V Z) (z : {z : V // z ∈ Z}) :
    ¬ TransGen (augDigraph D Z).Adj u (.inr z) := fun h ↦ by
  cases h with
  | single hadj => cases u <;> exact hadj
  | tail _ hadj => cases ‹AugVert V Z› <;> exact hadj
private lemma transGen_augDigraph_inl_aux {D : Digraph V} {Z : Set V} :
    ∀ {u y : AugVert V Z}, TransGen (augDigraph D Z).Adj u y → ∀ b : V, y = .inl b →
      (∃ a : V, u = .inl a ∧ TransGen D.Adj a b) ∨
        (∃ z : {z : V // z ∈ Z}, u = .inr z ∧ ReflTransGen D.Adj z.1 b) := by
  intro u y h; induction h with
  | single hxy =>
    rintro b rfl; cases u with
    | inl a => exact .inl ⟨a, rfl, .single hxy⟩ | inr z => exact .inr ⟨z, rfl, hxy ▸ .refl⟩
  | @tail m _ h₁ hmy ih =>
    rintro b rfl; cases m with
    | inl c =>
      rcases ih c rfl with ⟨a, rfl, hac⟩ | ⟨z, rfl, hzc⟩
      · exact .inl ⟨a, rfl, hac.tail hmy⟩
      · exact .inr ⟨z, rfl, hzc.tail hmy⟩
    | inr z => exact (not_transGen_augDigraph_inr _ z h₁).elim
private lemma isAcyclic_augDigraph {D : Digraph V} (hD : D.IsAcyclic) (Z : Set V) :
    (augDigraph D Z).IsAcyclic := by
  rw [Digraph.isAcyclic_iff]; intro u hu; cases u with
  | inl a =>
    rcases transGen_augDigraph_inl_aux hu a rfl with ⟨_, ha', haa'⟩ | ⟨_, h0, _⟩
    · cases ha'; exact hD.not_transGen_self a haa'
    · cases h0
  | inr z => exact not_transGen_augDigraph_inr (.inr z) z hu
private lemma reflTransGen_augDigraph_inl_iff {D : Digraph V} {Z : Set V} (a b : V) :
    ReflTransGen (augDigraph D Z).Adj (.inl a) (.inl b) ↔ ReflTransGen D.Adj a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · cases h with
    | refl => exact .refl
    | tail h1 h2 =>
      rcases transGen_augDigraph_inl_aux (TransGen.tail' h1 h2) b rfl with
        ⟨_, ha', haa'⟩ | ⟨_, h0, _⟩
      · cases ha'; exact haa'.to_reflTransGen
      · cases h0
  · induction h with | refl => exact .refl | tail _ hadj ih => exact ih.tail hadj
private lemma mem_ancestralClosure_augDigraph_inl (D : Digraph V) (Z S : Set V) (a : V) :
    (.inl a : AugVert V Z) ∈ (augDigraph D Z).ancestralClosure (Sum.inl '' S) ↔
      a ∈ D.ancestralClosure S := by
  simp only [Digraph.mem_ancestralClosure_iff, Set.mem_image]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, has⟩ ↦ ⟨s, hs, (reflTransGen_augDigraph_inl_iff a s).mp has⟩,
    fun ⟨s, hs, has⟩ ↦ ⟨.inl s, ⟨s, hs, rfl⟩, (reflTransGen_augDigraph_inl_iff a s).mpr has⟩⟩
private noncomputable def augCPT (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ) (Z : Set V) (x₀ : ∀ v, α v) :
    ∀ u : AugVert V Z,
      (∀ w : (augDigraph D Z).inNeighborSet u, AugState α Z w.1) → AugState α Z u → ℝ := by
  classical
  intro u pa a; cases u with
  | inr _ => exact (1 : ℝ) / 2
  | inl v =>
    by_cases hv : v ∈ Z
    · exact if (pa ⟨.inr ⟨v, hv⟩, rfl⟩).down then (if a = x₀ v then 1 else 0)
        else K v (fun w ↦ pa ⟨.inl w.1, w.2⟩) a
    · exact K v (fun w ↦ pa ⟨.inl w.1, w.2⟩) a
private lemma isCondProbTableFamily_augCPT [∀ v, Fintype (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (Z : Set V)
    [instF : ∀ u : AugVert V Z, Fintype (AugState α Z u)] (x₀ : ∀ v, α v) :
    IsCondProbTableFamily (augDigraph D Z) (augCPT D K Z x₀) := by
  classical
  intro u pa; rw [isProbDist_iff]; cases u with
  | inr z =>
    have hval : ∀ a : AugState α Z (.inr z), augCPT D K Z x₀ (.inr z) pa a = 1 / 2 := fun _ ↦ rfl
    simp_rw [hval]; refine ⟨fun _ ↦ by norm_num, ?_⟩
    rw [Finset.sum_const, Finset.card_univ,
      (@Fintype.card_congr _ _ (instF (.inr z)) Bool.fintype Equiv.ulift).trans Fintype.card_bool]
    norm_num
  | inl v =>
    have sum_eq : ∀ f : α v → ℝ, (∑ a : AugState α Z (.inl v), f a) = ∑ a : α v, f a := fun f ↦
      congrArg (fun i ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) f) (Subsingleton.elim _ _)
    dsimp only [augCPT]; split_ifs with hv hsw
    · refine ⟨fun a ↦ by split_ifs; exacts [zero_le_one, le_rfl], ?_⟩
      rw [sum_eq, Finset.sum_ite_eq' Finset.univ (x₀ v)]; simp
    · exact ⟨hK.nonneg v _, (sum_eq _).trans (hK.sum_eq_one v _)⟩
    · exact ⟨hK.nonneg v _, (sum_eq _).trans (hK.sum_eq_one v _)⟩

private def augConfig (Z : Set V) (y : ∀ v, α v) (b : Bool) : ∀ u : AugVert V Z, AugState α Z u
  | .inl v => y v | .inr _ => ⟨b⟩
private def augConfigEquiv (Z : Set V) :
    (∀ v, α v) × (∀ _ : {z : V // z ∈ Z}, ULift Bool) ≃ (∀ u : AugVert V Z, AugState α Z u) where
  toFun q u := match u with | .inl v => q.1 v | .inr z => q.2 z
  invFun y := (fun v ↦ y (.inl v), fun z ↦ y (.inr z))
  left_inv _ := rfl
  right_inv _ := funext fun u ↦ match u with | .inl _ => rfl | .inr _ => rfl
private lemma bayesianJointDist_augConfig [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (Z : Set V) [Fintype {z : V // z ∈ Z}] (x₀ y : ∀ v, α v) (b : Bool) :
    bayesianJointDist (augDigraph D Z) (augCPT D K Z x₀) (augConfig Z y b) =
      ((1 : ℝ) / 2) ^ Fintype.card {z : V // z ∈ Z} *
        (if b then doDist D K Z x₀ y else bayesianJointDist D K y) := by
  classical
  rw [bayesianJointDist_apply, Fintype.prod_sum_type]
  have h2 : (∏ z : {z : V // z ∈ Z}, augCPT D K Z x₀ (.inr z)
      (fun _ ↦ augConfig Z y b _) (augConfig Z y b (.inr z))) =
      ((1 : ℝ) / 2) ^ Fintype.card {z : V // z ∈ Z} := by simp [augCPT]
  rw [h2, mul_comm]; congr 1; cases b
  · rw [ite_eq_right Bool.false_ne_true, bayesianJointDist_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_; dsimp only [augCPT, augConfig]
    by_cases hv : v ∈ Z
    · rw [dite_eq_left hv]; rfl
    · exact dite_eq_right hv
  · rw [ite_eq_left rfl, doDist_def, bayesianJointDist_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_; by_cases hv : v ∈ Z
    · rw [doCPT_of_mem D K x₀ hv]; dsimp only [augCPT, augConfig]; rw [dite_eq_left hv]; rfl
    · rw [doCPT_of_notMem D K x₀ hv]; dsimp only [augCPT, augConfig]; exact dite_eq_right hv
private lemma cylinderMarginal_augConfig [Fintype V] [∀ v, Fintype (α v)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (Z : Set V) [Fintype {z : V // z ∈ Z}] [∀ u : AugVert V Z, Fintype (AugState α Z u)]
    (x₀ x : ∀ v, α v) (S : Set V) (b : Bool) :
    cylinderMarginal (bayesianJointDist (augDigraph D Z) (augCPT D K Z x₀))
      (Sum.inl '' S ∪ Set.range Sum.inr) (augConfig Z x b) =
      ((1 : ℝ) / 2) ^ Fintype.card {z : V // z ∈ Z} *
        (if b then cylinderMarginal (doDist D K Z x₀) S x
         else cylinderMarginal (bayesianJointDist D K) S x) := by
  classical
  rw [cylinderMarginal_eq_sum]
  let pAug := bayesianJointDist (augDigraph D Z) (augCPT D K Z x₀)
  have hsum1 : (∑ y : ∀ u : AugVert V Z, AugState α Z u,
      if ∀ u ∈ Sum.inl '' S ∪ Set.range Sum.inr, y u = augConfig Z x b u then pAug y else 0) =
      ∑ q : (∀ v, α v) × (∀ _ : {z : V // z ∈ Z}, ULift Bool),
        if (∀ v ∈ S, q.1 v = x v) ∧ q.2 = (fun _ ↦ ⟨b⟩) then
          pAug (augConfigEquiv Z q) else 0 := by
    refine (congrArg (fun i ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ Pi.instFintype)).trans ?_
    rw [← (augConfigEquiv Z).sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    simp only [Set.mem_union, Set.mem_image, Set.mem_range, funext_iff]
    exact ⟨fun h ↦ ⟨fun v hv ↦ h (.inl v) (.inl ⟨v, hv, rfl⟩), fun z ↦ h (.inr z) (.inr ⟨z, rfl⟩)⟩,
      fun ⟨hS, hZ⟩ u h ↦ h.elim (fun ⟨v, hv, e⟩ ↦ e ▸ hS v hv) (fun ⟨z, e⟩ ↦ e ▸ hZ z)⟩
  rw [hsum1, Fintype.sum_prod_type]
  have hsum2 : (∑ y : ∀ v, α v, ∑ g : ∀ _ : {z : V // z ∈ Z}, ULift Bool,
      if (∀ v ∈ S, y v = x v) ∧ g = (fun _ ↦ ⟨b⟩) then
        pAug (augConfigEquiv Z (y, g)) else 0) =
      ∑ y : ∀ v, α v, if ∀ v ∈ S, y v = x v then pAug (augConfig Z y b) else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_eq_single (fun _ ↦ ⟨b⟩)]
    · rw [show augConfigEquiv Z (y, fun _ ↦ ⟨b⟩) = augConfig Z y b by ext u; cases u <;> rfl]
      simp only [and_true]
    · exact fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.2
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  rw [hsum2]
  have hterm : ∀ y : ∀ v, α v, (if ∀ v ∈ S, y v = x v then pAug (augConfig Z y b) else 0) =
      ((1 : ℝ) / 2) ^ Fintype.card {z : V // z ∈ Z} *
        (if ∀ v ∈ S, y v = x v then
          (if b then doDist D K Z x₀ y else bayesianJointDist D K y) else 0) := fun y ↦ by
    by_cases hy : ∀ v ∈ S, y v = x v
    · rw [ite_eq_left hy, ite_eq_left hy]; exact bayesianJointDist_augConfig D K Z x₀ y b
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
  simp_rw [hterm, ← Finset.mul_sum]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, cylinderMarginal_eq_sum]
private lemma condProb_augConfig [Fintype V] [∀ v, Fintype (α v)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ)
    (Z : Set V) [Fintype {z : V // z ∈ Z}] [∀ u : AugVert V Z, Fintype (AugState α Z u)]
    (x₀ x : ∀ v, α v) (Y W : Set V) (b : Bool) :
    condProb (bayesianJointDist (augDigraph D Z) (augCPT D K Z x₀))
      (Sum.inl '' Y) (Set.range Sum.inr ∪ Sum.inl '' W) (augConfig Z x b) =
      if b then condProb (doDist D K Z x₀) Y W x
      else condProb (bayesianJointDist D K) Y W x := by
  dsimp only [condProb]
  have hu1 : (Sum.inl '' Y ∪ (Set.range Sum.inr ∪ Sum.inl '' W) : Set (AugVert V Z)) =
      Sum.inl '' (Y ∪ W) ∪ Set.range Sum.inr := by rw [Set.image_union]; ac_rfl
  rw [hu1, Set.union_comm (Set.range Sum.inr) (Sum.inl '' W),
    cylinderMarginal_augConfig, cylinderMarginal_augConfig]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact mul_div_mul_left _ _ (by positivity)
private lemma condProb_doDist_eq_of_augDSeparated [Fintype V] [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) {Y Z S : Set V}
    (hdsep : IsDSeparated (augDigraph D Z) (Sum.inl '' Y) (Set.range Sum.inr) (Sum.inl '' S))
    {x₀ x : ∀ v, α v} (hpos_f : 0 < bayesianJointDist D K x) (hpos_t : 0 < doDist D K Z x₀ x) :
    condProb (doDist D K Z x₀) Y S x = condProb (bayesianJointDist D K) Y S x := by
  classical
  have _ : Fintype {z : V // z ∈ Z} := Subtype.fintype (· ∈ Z)
  have _ : ∀ u : AugVert V Z, Fintype (AugState α Z u) := fun u ↦ match u with
    | .inl _ => inferInstance | .inr _ => inferInstance
  have _ : ∀ u : AugVert V Z, Nonempty (AugState α Z u) := fun u ↦ match u with
    | .inl _ => inferInstance | .inr _ => ⟨⟨false⟩⟩
  let pAug := bayesianJointDist (augDigraph D Z) (augCPT D K Z x₀)
  have hpAug : IsProbDist pAug :=
    isProbDist_bayesianJointDist (isAcyclic_augDigraph hD Z) (isCondProbTableFamily_augCPT hK Z x₀)
  have hCI : configCondIndep hpAug (Sum.inl '' Y) (Set.range Sum.inr) (Sum.inl '' S) :=
    dSeparated_soundness hpAug (isAcyclic_augDigraph hD Z)
      ⟨augCPT D K Z x₀, isCondProbTableFamily_augCPT hK Z x₀, rfl⟩ hdsep
  have hdisj : Disjoint (Sum.inl '' Y \ Sum.inl '' S)
      ((Set.range (Sum.inr : {z : V // z ∈ Z} → AugVert V Z)) \ Sum.inl '' S) := by
    rw [Set.disjoint_left]; rintro u ⟨⟨_, _, rfl⟩, _⟩ ⟨⟨_, hz⟩, _⟩; cases hz
  have hpow_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ Fintype.card {z : V // z ∈ Z} := by positivity
  have hmarg : ∀ b : Bool,
      0 < cylinderMarginal pAug (Set.range Sum.inr ∪ Sum.inl '' S) (augConfig Z x b) := by
    intro b; rw [Set.union_comm, cylinderMarginal_augConfig]; cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · exact mul_pos hpow_pos
        (hpos_f.trans_le (le_cylinderMarginal_self (bayesianJointDist_nonneg hK) S x))
    · exact mul_pos hpow_pos (hpos_t.trans_le (le_cylinderMarginal_self
        (bayesianJointDist_nonneg (isCondProbTableFamily_doCPT hK Z x₀)) S x))
  have ht := condProb_eq_of_configCondIndep hpAug hCI hdisj (hmarg true)
  have hf := condProb_eq_of_configCondIndep hpAug hCI hdisj (hmarg false)
  have hdep : condProb pAug (Sum.inl '' Y) (Sum.inl '' S) (augConfig Z x true) =
      condProb pAug (Sum.inl '' Y) (Sum.inl '' S) (augConfig Z x false) :=
    dependsOn_condProb pAug (Sum.inl '' Y) (Sum.inl '' S) fun u hu ↦ by
      rcases hu with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ <;> rfl
  have ht' := condProb_augConfig D K Z x₀ x Y S true
  have hf' := condProb_augConfig D K Z x₀ x Y S false
  simp only [↓reduceIte] at ht'; simp only [Bool.false_eq_true, ↓reduceIte] at hf'
  rw [← ht', ht, hdep, ← hf, hf']
/-- **Pearl's Rule 1 of `do`-calculus (Insertion/deletion of observations)**:
if `Y` and `Z` are `d`-separated given `X ∪ W` in `D.deleteInEdges X`, then conditioning on `Z`
leaves the interventional conditional distribution `P(Y | do(X = x₀), Z, W)` unchanged. -/
theorem doCalculus_rule1 [Fintype V] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) (hpos : ∀ y, 0 < bayesianJointDist D K y)
    {X Y Z W : Set V} (hYZ : Disjoint Y Z) (hdsep : IsDSeparated (D.deleteInEdges X) Y Z (X ∪ W))
    {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) :
    condProb (doDist D K X x₀) Y (Z ∪ W) x = condProb (doDist D K X x₀) Y W x := by
  classical
  have hpX : IsProbDist (doDist D K X x₀) := isProbDist_doDist hD hK X x₀
  have h1 := condProb_eq_of_configCondIndep hpX
    (dSeparated_soundness hpX (hD.deleteInEdges X) (hasBayesianFactorization_doDist hK X x₀) hdsep)
    (hYZ.mono Set.sdiff_subset Set.sdiff_subset)
    ((doDist_pos_of_eq_on hK hpos hx).trans_le
      (le_cylinderMarginal_self hpX.nonneg (Z ∪ (X ∪ W)) x))
  have hunion : Z ∪ (X ∪ W) = X ∪ (Z ∪ W) := by ext v; simp only [Set.mem_union]; tauto
  rwa [hunion, condProb_doDist_union_left D K hx Y (Z ∪ W),
    condProb_doDist_union_left D K hx Y W] at h1
private lemma getVert_cons_succ {G : SimpleGraph V} {u v w : V} (h : G.Adj u v) (p : G.Walk v w)
    (k : ℕ) : (SimpleGraph.Walk.cons h p).getVert (k + 1) = p.getVert k := by
  rw [SimpleGraph.Walk.getVert_cons _ _ (Nat.succ_ne_zero k), Nat.succ_sub_one]
private def walkOfStepAdj {G₁ G₂ : SimpleGraph V} :
    ∀ {a b : V} (p : G₁.Walk a b),
      (∀ k < p.length, G₂.Adj (p.getVert k) (p.getVert (k + 1))) → G₂.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := m) hadj rest, h =>
    .cons (by have h0 := h 0 (Nat.zero_lt_succ _); rwa [SimpleGraph.Walk.getVert_zero,
        getVert_cons_succ hadj rest 0, SimpleGraph.Walk.getVert_zero] at h0)
      (walkOfStepAdj (a := m) rest fun k hk ↦ by
        have hk1 := h (k + 1) (Nat.succ_lt_succ hk)
        rwa [getVert_cons_succ hadj rest k, getVert_cons_succ hadj rest (k + 1)] at hk1)
private lemma walkOfStepAdj_length {G₁ G₂ : SimpleGraph V} :
    ∀ {a b : V} (p : G₁.Walk a b) (h : ∀ k < p.length, G₂.Adj (p.getVert k) (p.getVert (k + 1))),
      (walkOfStepAdj p h).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons (v := m) _ rest, _ => congrArg Nat.succ (walkOfStepAdj_length (a := m) rest _)
private lemma walkOfStepAdj_getVert {G₁ G₂ : SimpleGraph V} :
    ∀ {a b : V} (p : G₁.Walk a b) (h : ∀ k < p.length, G₂.Adj (p.getVert k) (p.getVert (k + 1)))
      (k : ℕ), (walkOfStepAdj p h).getVert k = p.getVert k
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ _, _, 0 => rfl
  | _, _, .cons (v := m) hadj rest, h, k + 1 => by
    rw [walkOfStepAdj, getVert_cons_succ _ _ k, getVert_cons_succ hadj rest k]
    exact walkOfStepAdj_getVert (a := m) rest _ k
private lemma exists_fwdWalk_of_reflTransGen {D : Digraph V} (hD : D.IsLoopless)
    {u v : V} (h : ReflTransGen D.Adj u v) :
    ∃ δ : D.toSimpleGraphInclusive.Walk u v,
      ∀ k < δ.length, D.Adj (δ.getVert k) (δ.getVert (k + 1)) := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨.nil, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | @head a c hac _ ih =>
    obtain ⟨δ, hδ⟩ := ih
    have hadj : D.toSimpleGraphInclusive.Adj a c := ⟨hD.ne_of_adj hac, .inl hac⟩
    refine ⟨.cons hadj δ, fun k hk ↦ ?_⟩; cases k with
    | zero => simpa [getVert_cons_succ] using hac
    | succ k' =>
      rw [getVert_cons_succ hadj δ k', getVert_cons_succ hadj δ (k' + 1)]
      exact hδ k' (Nat.succ_lt_succ_iff.mp hk)
private lemma exists_first_le (P : ℕ → Prop) (n : ℕ) (h : ∃ j ≤ n, P j) :
    ∃ i ≤ n, P i ∧ ∀ j < i, ¬ P j := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun j hj hP ↦ Nat.find_min h hj ⟨hj.le.trans (Nat.find_spec h).1, hP⟩⟩
private lemma exists_inlWalk_of_augWalk {D : Digraph V} {Z : Set V}
    {u b : AugVert V Z} (p : (augDigraph D Z).toSimpleGraphInclusive.Walk u b) :
    ∀ {y : V} {z₀ : {z : V // z ∈ Z}}, u = .inl y → b = .inr z₀ →
      ∃ (z : {z : V // z ∈ Z}) (q : D.toSimpleGraphInclusive.Walk y z.1),
        q.length + 1 ≤ p.length ∧ (∀ k ≤ q.length, p.getVert k = .inl (q.getVert k)) ∧
        p.getVert (q.length + 1) = .inr z := by
  induction p with
  | nil => intro y z₀ hu hb; cases hu.symm.trans hb
  | @cons u v b hadj rest ih =>
    intro y z₀ hu hb; subst hu hb; cases v with
    | inr z =>
      have hz : z.1 = y := by
        simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, augDigraph] using hadj
      refine ⟨z, SimpleGraph.Walk.copy .nil rfl hz.symm, by simp, fun k hk ↦ ?_, by simp⟩
      simp only [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at hk
      obtain rfl := Nat.le_zero.mp hk; simp only [SimpleGraph.Walk.getVert_zero]
    | inl m =>
      have hm : D.toSimpleGraphInclusive.Adj y m := by
        simpa [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, augDigraph] using hadj
      obtain ⟨z, q, hlen, hget, hsucc⟩ := ih rfl rfl
      refine ⟨z, .cons hm q, Nat.succ_le_succ hlen, fun k hk ↦ ?_, ?_⟩
      · cases k with
        | zero => rfl
        | succ k' =>
          rw [getVert_cons_succ hadj rest k', getVert_cons_succ _ q k']
          exact hget k' (Nat.succ_le_succ_iff.mp hk)
      · rw [SimpleGraph.Walk.length_cons, getVert_cons_succ hadj rest (q.length + 1)]; exact hsucc
private lemma extractInlWalk_active_props {D : Digraph V} {Z S : Set V}
    {y : V} {z₀ : {z : V // z ∈ Z}}
    {p : (augDigraph D Z).toSimpleGraphInclusive.Walk (.inl y) (.inr z₀)}
    (hp : (augDigraph D Z).IsActiveWalk (Sum.inl '' S) p) :
    ∃ (z : {z : V // z ∈ Z}) (q : D.toSimpleGraphInclusive.Walk y z.1), y ∉ S ∧
      (∀ k : ℕ, k + 1 < q.length →
        (D.Adj (q.getVert k) (q.getVert (k + 1)) ∧
          D.Adj (q.getVert (k + 2)) (q.getVert (k + 1)) →
            q.getVert (k + 1) ∈ D.ancestralClosure S) ∧
        (¬ (D.Adj (q.getVert k) (q.getVert (k + 1)) ∧
            D.Adj (q.getVert (k + 2)) (q.getVert (k + 1))) → q.getVert (k + 1) ∉ S)) ∧
      (0 < q.length →
        (D.Adj (q.getVert (q.length - 1)) z.1 → z.1 ∈ D.ancestralClosure S) ∧
        (¬ D.Adj (q.getVert (q.length - 1)) z.1 → z.1 ∉ S)) := by
  obtain ⟨z, q, hlen, hget, hsucc⟩ := exists_inlWalk_of_augWalk p rfl rfl
  refine ⟨z, q, fun hyS ↦ hp.1 ⟨y, hyS, rfl⟩, fun k hk ↦ ?_, fun hpos ↦ ?_⟩
  · have hact := hp.2.2 k (by omega)
    rw [hget k (by omega), hget (k + 1) (by omega), hget (k + 2) (by omega),
      mem_ancestralClosure_augDigraph_inl] at hact
    simpa only [augDigraph, Set.mem_image, Sum.inl.injEq, exists_eq_right] using hact
  · have hact := hp.2.2 (q.length - 1) (by omega)
    rw [show q.length - 1 + 1 = q.length by omega, show q.length - 1 + 2 = q.length + 1 by omega,
      hget (q.length - 1) (by omega), hget q.length le_rfl, hsucc,
      SimpleGraph.Walk.getVert_length q, mem_ancestralClosure_augDigraph_inl] at hact
    simpa only [augDigraph, and_true, Set.mem_image, Sum.inl.injEq, exists_eq_right] using hact
private lemma ancestralClosure_deleteOutEdges_of_not_bad (D : Digraph V) (Z C : Set V)
    {u : V} (hanc : u ∈ D.ancestralClosure (C ∪ Z))
    (hnot : u ∉ (D.deleteOutEdges Z).ancestralClosure Z \
      (D.deleteOutEdges Z).ancestralClosure C) :
    u ∈ (D.deleteOutEdges Z).ancestralClosure C := by
  rcases hanc with ⟨s, hs, hus⟩; induction hus using ReflTransGen.head_induction_on with
  | refl =>
    exact hs.elim (fun h ↦ (D.deleteOutEdges Z).subset_ancestralClosure C h)
      (fun h ↦ by_contra fun hn ↦ hnot ⟨(D.deleteOutEdges Z).subset_ancestralClosure Z h, hn⟩)
  | @head a b hab _ ih =>
    by_cases haZ : a ∈ Z
    · exact by_contra fun hn ↦ hnot ⟨(D.deleteOutEdges Z).subset_ancestralClosure Z haZ, hn⟩
    · have hab' : (D.deleteOutEdges Z).Adj a b := ⟨haZ, hab⟩
      by_cases hb : b ∈ (D.deleteOutEdges Z).ancestralClosure Z \
          (D.deleteOutEdges Z).ancestralClosure C
      · exact by_contra fun hn ↦
          hnot ⟨(D.deleteOutEdges Z).isAncestral_ancestralClosure Z hab' hb.1, hn⟩
      · exact (D.deleteOutEdges Z).isAncestral_ancestralClosure C hab' (ih hb)
private lemma augDSeparated_of_deleteOutEdges {D : Digraph V} (hD : D.IsAcyclic)
    {X Y Z W : Set V} (hYZ : Disjoint Y Z) (hZW : Disjoint Z (X ∪ W))
    (hdsep : IsDSeparated (D.deleteOutEdges Z) Y Z (X ∪ W)) :
    IsDSeparated (augDigraph D Z)
      (Sum.inl '' Y) (Set.range Sum.inr) (Sum.inl '' (X ∪ Z ∪ W)) := by
  rw [isDSeparated_def, (isAcyclic_augDigraph hD Z).dSeparated_iff_forall_not_isActiveWalk]
  rintro _ ⟨y, hyY, rfl⟩ _ ⟨z₀, rfl⟩ p hp
  obtain ⟨z, q, hyS, hq_int, hq_end⟩ := extractInlWalk_active_props hp
  change y ∉ X ∪ Z ∪ W at hyS
  have hq_pos : 0 < q.length := by
    by_contra! h0
    exact Set.disjoint_left.mp hYZ hyY (((SimpleGraph.Walk.getVert_zero q).symm.trans
      ((congrArg q.getVert (Nat.le_zero.mp h0)).symm.trans (SimpleGraph.Walk.getVert_length q))) ▸
        z.2)
  have hlast_adj : D.Adj (q.getVert (q.length - 1)) z.1 :=
    by_contra fun hn ↦ (hq_end hq_pos).2 hn (Or.inl (Or.inr z.2))
  have no_fwd_tail : ∀ m < q.length,
      D.Adj (q.getVert m) (q.getVert (m + 1)) → q.getVert m ∉ Z := fun m hm hfwd hmZ ↦ by
    cases m with
    | zero => exact Set.disjoint_left.mp hYZ hyY (SimpleGraph.Walk.getVert_zero q ▸ hmZ)
    | succ j =>
      exact hD.isOriented.not_adj_symm hfwd
        (by_contra fun hn ↦ (hq_int j hm).2 hn (Or.inl (Or.inr hmZ))).2
  have no_bwd_tail : ∀ m < q.length,
      D.Adj (q.getVert (m + 1)) (q.getVert m) → q.getVert (m + 1) ∉ Z := fun m hm hbwd hm1Z ↦ by
    rcases eq_or_lt_of_le (by omega : m + 1 ≤ q.length) with heq | hlt
    · exact hD.isOriented.not_adj_symm ((congrArg₂ D.Adj (congrArg q.getVert (by omega))
        ((congrArg q.getVert heq).trans (SimpleGraph.Walk.getVert_length q))).mpr hlast_adj) hbwd
    · exact hD.isOriented.not_adj_symm
        (by_contra fun hn ↦ (hq_int m hlt).2 hn (Or.inl (Or.inr hm1Z))).1 hbwd
  have hstep_out : ∀ k < q.length,
      (D.deleteOutEdges Z).toSimpleGraphInclusive.Adj (q.getVert k) (q.getVert (k + 1)) := by
    intro k hk; have hadj := q.adj_getVert_succ hk
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj ⊢
    exact ⟨hadj.1, hadj.2.elim (fun h ↦ .inl ⟨no_fwd_tail k hk h, h⟩)
      (fun h ↦ .inr ⟨no_bwd_tail k hk h, h⟩)⟩
  let D' := D.deleteOutEdges Z; have hD' : D'.IsAcyclic := hD.deleteOutEdges Z
  let q₁ := walkOfStepAdj q hstep_out
  have hq_len : q₁.length = q.length := walkOfStepAdj_length q hstep_out
  let Bad : Set V := D'.ancestralClosure Z \ D'.ancestralClosure (X ∪ W)
  have hz_bad : z.1 ∈ Bad := ⟨D'.subset_ancestralClosure Z z.2, fun ⟨s, hsXW, hzs⟩ ↦ by
    cases hzs using ReflTransGen.head_induction_on with
    | refl => exact Set.disjoint_left.mp hZW z.2 hsXW | @head _ _ h _ => exact h.1 z.2⟩
  have hq₁_end_bad : q₁.getVert q₁.length ∈ Bad := by
    rw [walkOfStepAdj_length, walkOfStepAdj_getVert _ _ q.length, SimpleGraph.Walk.getVert_length]
    exact hz_bad
  obtain ⟨i, hi_le, hi_bad, hi_min⟩ :=
    exists_first_le (fun k ↦ q₁.getVert k ∈ Bad) q₁.length ⟨q₁.length, le_rfl, hq₁_end_bad⟩
  let u := q₁.getVert i
  have hu_not_XW : u ∉ X ∪ W := fun huXW ↦ hi_bad.2 (D'.subset_ancestralClosure (X ∪ W) huXW)
  obtain ⟨z₁, hz₁Z, huz₁⟩ := hi_bad.1
  obtain ⟨δ, hδ_fwd⟩ := exists_fwdWalk_of_reflTransGen hD'.isLoopless huz₁
  have hδ_not_XW : ∀ j ≤ δ.length, δ.getVert j ∉ X ∪ W := fun j hj hjXW ↦ by
    have hur : ReflTransGen D'.Adj u (δ.getVert j) := by
      clear hjXW; induction j with
      | zero => simpa only [SimpleGraph.Walk.getVert_zero] using ReflTransGen.refl
      | succ j' ih => exact (ih (Nat.le_of_succ_le hj)).tail (hδ_fwd j' (Nat.lt_of_succ_le hj))
    exact hi_bad.2 ((D'.isAncestral_ancestralClosure (X ∪ W)).mem_of_reflTransGen hur
      (D'.subset_ancestralClosure (X ∪ W) hjXW))
  let p_pre := q₁.take i; let w_full := p_pre.append δ
  have hpre_len : p_pre.length = i := by rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hi_le]
  have hv_le : ∀ m ≤ i, w_full.getVert m = q.getVert m := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hm_lt
    · simp [w_full, SimpleGraph.Walk.getVert_append, hpre_len, q₁, walkOfStepAdj_getVert]
    · simp [w_full, SimpleGraph.Walk.getVert_append, hpre_len, hm_lt, p_pre,
        SimpleGraph.Walk.take_getVert, Nat.min_eq_right hm, q₁, walkOfStepAdj_getVert]
  have hact_full : D'.IsActiveWalk (X ∪ W) w_full := by
    refine ⟨fun hyXW ↦ hyS (hyXW.elim (fun h ↦ .inl (.inl h)) .inr),
      SimpleGraph.Walk.getVert_length δ ▸ hδ_not_XW δ.length le_rfl, fun k hk ↦ ?_⟩
    rw [SimpleGraph.Walk.length_append, hpre_len] at hk
    rcases lt_trichotomy (k + 1) i with hlt | heq | hgt
    · rw [hv_le k (by omega), hv_le (k + 1) (by omega), hv_le (k + 2) (by omega)]
      have hkq : k + 1 < q.length := hq_len ▸ Nat.lt_of_lt_of_le hlt hi_le
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hnot hXW ↦ (hq_int k hkq).2 (fun ⟨h1, h2⟩ ↦ hnot
          ⟨⟨no_fwd_tail k (Nat.lt_of_succ_lt hkq) h1, h1⟩, ⟨no_bwd_tail (k + 1) hkq h2, h2⟩⟩)
          (hXW.elim (fun h ↦ .inl (.inl h)) .inr)⟩
      have hanc_eq : D.ancestralClosure (X ∪ Z ∪ W) = D.ancestralClosure ((X ∪ W) ∪ Z) := by
        congr 1; ext v; simp only [Set.mem_union]; tauto
      have hnot_bad : q.getVert (k + 1) ∉ Bad := by
        have h := hi_min (k + 1) hlt; rwa [walkOfStepAdj_getVert] at h
      exact ancestralClosure_deleteOutEdges_of_not_bad D Z (X ∪ W)
        (hanc_eq ▸ (hq_int k hkq).1 ⟨h1.2, h2.2⟩) hnot_bad
    · simp only [w_full, SimpleGraph.Walk.getVert_append, hpre_len, show k < i by omega,
        show ¬ (k + 1 < i) by omega, show ¬ (k + 2 < i) by omega, ↓reduceIte,
        show k + 1 - i = 0 by omega, show k + 2 - i = 1 by omega, SimpleGraph.Walk.getVert_zero]
      have hfwd_δ : D'.Adj u (δ.getVert 1) := by
        simpa only [SimpleGraph.Walk.getVert_zero] using hδ_fwd 0 (by omega)
      exact ⟨fun ⟨_, h21⟩ ↦ (hD'.isOriented.not_adj_symm hfwd_δ h21).elim, fun _ ↦ hu_not_XW⟩
    · simp only [w_full, SimpleGraph.Walk.getVert_append, hpre_len, show ¬ (k < i) by omega,
        show ¬ (k + 1 < i) by omega, show ¬ (k + 2 < i) by omega, ↓reduceIte,
        show k + 2 - i = k + 1 - i + 1 by omega]
      exact ⟨fun ⟨_, h21⟩ ↦ (hD'.isOriented.not_adj_symm (hδ_fwd (k + 1 - i) (by omega)) h21).elim,
        fun _ ↦ hδ_not_XW (k + 1 - i) (by omega)⟩
  exact (hD'.dSeparated_iff_forall_not_isActiveWalk.mp hdsep) hyY hz₁Z w_full hact_full
/-- **Pearl's Rule 2 of `do`-calculus (Action/observation exchange)**:
if `Y` and `Z` are `d`-separated given `X ∪ W` in `(D.deleteInEdges X).deleteOutEdges Z`, then
intervening on `Z` yields the same conditional distribution of `Y` given `W` as conditioning on
`Z ∪ W` under `do(X = x₀)`. -/
theorem doCalculus_rule2 [Fintype V] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) (hpos : ∀ y, 0 < bayesianJointDist D K y)
    {X Y Z W : Set V} (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hZW : Disjoint Z W)
    (hdsep : IsDSeparated ((D.deleteInEdges X).deleteOutEdges Z) Y Z (X ∪ W))
    {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X ∪ Z, x v = x₀ v) :
    condProb (doDist D K (X ∪ Z) x₀) Y W x = condProb (doDist D K X x₀) Y (Z ∪ W) x := by
  classical
  have hxX : ∀ v ∈ X, x v = x₀ v := fun v hv ↦ hx v (Or.inl hv)
  have hbridge := condProb_doDist_eq_of_augDSeparated (hD.deleteInEdges X)
    (isCondProbTableFamily_doCPT hK X x₀)
    (augDSeparated_of_deleteOutEdges (hD.deleteInEdges X) hYZ
      (Disjoint.union_right hXZ.symm hZW) hdsep)
    (doDist_pos_of_eq_on hK hpos hxX)
    (by rw [← doDist_union]; exact doDist_pos_of_eq_on hK hpos hx)
  rwa [← doDist_union, ← doDist_def, condProb_doDist_union_left D K hx Y W,
    Set.union_assoc X Z W, condProb_doDist_union_left D K hxX Y (Z ∪ W)] at hbridge
private lemma mem_ancestralClosure_of_adj_getVert {D : Digraph V} {S : Set V}
    {y z : V} (q : D.toSimpleGraphInclusive.Walk y z)
    (hq_int : ∀ k : ℕ, k + 1 < q.length →
      (D.Adj (q.getVert k) (q.getVert (k + 1)) ∧ D.Adj (q.getVert (k + 2)) (q.getVert (k + 1)) →
          q.getVert (k + 1) ∈ D.ancestralClosure S) ∧
      (¬ (D.Adj (q.getVert k) (q.getVert (k + 1)) ∧
          D.Adj (q.getVert (k + 2)) (q.getVert (k + 1))) → q.getVert (k + 1) ∉ S))
    (hq_end : 0 < q.length → D.Adj (q.getVert (q.length - 1)) z → z ∈ D.ancestralClosure S) :
    ∀ d k : ℕ, q.length - 1 - k = d → k < q.length →
      D.Adj (q.getVert k) (q.getVert (k + 1)) → q.getVert (k + 1) ∈ D.ancestralClosure S := by
  intro d; induction d with
  | zero =>
    intro k hd hk hadj; have hkeq : k = q.length - 1 := by omega
    have hk1 : k + 1 = q.length := by omega
    rw [hk1, SimpleGraph.Walk.getVert_length]
    exact hq_end (by omega) ((congrArg₂ D.Adj (congrArg q.getVert hkeq.symm)
      ((SimpleGraph.Walk.getVert_length q).symm.trans (congrArg q.getVert hk1.symm))).mpr hadj)
  | succ d' ih =>
    intro k hd hk hadj; have hk1_lt : k + 1 < q.length := by omega
    have hadj_next := q.adj_getVert_succ hk1_lt
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj_next
    exact hadj_next.2.elim
      (fun hfwd ↦ D.isAncestral_ancestralClosure S hfwd (ih (k + 1) (by omega) hk1_lt hfwd))
      (fun hbwd ↦ (hq_int k hk1_lt).1 ⟨hadj, hbwd⟩)
private lemma augDSeparated_of_deleteInEdges {D : Digraph V} (hD : D.IsAcyclic)
    {X Y Z W : Set V} (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hZW : Disjoint Z W)
    (hno_in_X : ∀ u : V, ∀ v ∈ X, ¬ D.Adj u v)
    (hdsep : IsDSeparated (D.deleteInEdges (Z \ D.ancestralClosure W)) Y Z (X ∪ W)) :
    IsDSeparated (augDigraph D Z) (Sum.inl '' Y) (Set.range Sum.inr) (Sum.inl '' (X ∪ W)) := by
  rw [isDSeparated_def, (isAcyclic_augDigraph hD Z).dSeparated_iff_forall_not_isActiveWalk]
  rintro _ ⟨y, hyY, rfl⟩ _ ⟨z₀, rfl⟩ p hp
  obtain ⟨z, q, hyS, hq_int, hq_end⟩ := extractInlWalk_active_props hp
  change y ∉ X ∪ W at hyS
  let Z_W : Set V := Z \ D.ancestralClosure W
  let D' := D.deleteInEdges Z_W; have hD' : D'.IsAcyclic := hD.deleteInEdges Z_W
  have hno_reach_X : ∀ {a b : V}, ReflTransGen D.Adj a b → b ∈ X → a ∈ X := fun hab ↦ by
    induction hab using ReflTransGen.head_induction_on with
    | refl => exact id | @head _ _ hab' _ ih => exact fun hbX ↦ (hno_in_X _ _ (ih hbX) hab').elim
  have hdisj_ZW : Disjoint Z_W (D.ancestralClosure (X ∪ W)) := Set.disjoint_left.mpr fun v
    ⟨hvZ, hvW⟩ ⟨s, hsXW, hvs⟩ ↦ hsXW.elim
      (fun hsX ↦ Set.disjoint_left.mp hXZ (hno_reach_X hvs hsX) hvZ) (fun hsW ↦ hvW ⟨s, hsW, hvs⟩)
  have hanc_lift : ∀ c ∈ D.ancestralClosure (X ∪ W), c ∈ D'.ancestralClosure (X ∪ W) := by
    rintro c ⟨s, hsXW, hcs⟩; refine ⟨s, hsXW, ?_⟩
    induction hcs using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head _ _ hab hbs ih => exact .head ⟨Set.disjoint_right.mp hdisj_ZW ⟨s, hsXW, hbs⟩, hab⟩ ih
  have hfwd_not_ZW : ∀ k < q.length,
      D.Adj (q.getVert k) (q.getVert (k + 1)) → q.getVert (k + 1) ∉ Z_W := fun k hk hadj ↦
    Set.disjoint_right.mp hdisj_ZW (mem_ancestralClosure_of_adj_getVert q hq_int
      (fun hpos ↦ (hq_end hpos).1) (q.length - 1 - k) k rfl hk hadj)
  have hex_prefix : ∃ i ≤ q.length, q.getVert i ∈ Z ∧ (∀ j < i, q.getVert j ∉ Z_W) ∧
      (q.getVert i ∉ Z_W ∨ (0 < i ∧ ¬ D.Adj (q.getVert (i - 1)) (q.getVert i))) := by
    by_cases hex : ∃ k ≤ q.length, q.getVert k ∈ Z_W
    · obtain ⟨i, hi_le, hi_ZW, hi_min⟩ := exists_first_le (fun j ↦ q.getVert j ∈ Z_W) q.length hex
      have hi_pos : 0 < i := by
        by_contra! h0; have hi0 : i = 0 := Nat.le_zero.mp h0
        exact Set.disjoint_left.mp hYZ hyY ((SimpleGraph.Walk.getVert_zero q) ▸ (hi0 ▸ hi_ZW.1))
      refine ⟨i, hi_le, hi_ZW.1, hi_min, .inr ⟨hi_pos, fun hadj ↦ ?_⟩⟩
      have h := hfwd_not_ZW (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at h; exact h hadj hi_ZW
    · push Not at hex
      exact ⟨q.length, le_rfl, (SimpleGraph.Walk.getVert_length q).symm ▸ z.2,
        fun j hj ↦ hex j (by omega), .inl (hex q.length le_rfl)⟩
  obtain ⟨i, hi_q, hi_Z, hi_min, hnot_fwd⟩ := hex_prefix
  let q_sub := q.take i
  have hsub_len : q_sub.length = i := by rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hi_q]
  have hstep_sub : ∀ j < q_sub.length,
      D'.toSimpleGraphInclusive.Adj (q_sub.getVert j) (q_sub.getVert (j + 1)) := by
    intro j hj; rw [hsub_len] at hj; have hjq : j < q.length := by omega
    simp only [q_sub, SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : j ≤ i),
      Nat.min_eq_right (by omega : j + 1 ≤ i)]
    have hadj := q.adj_getVert_succ hjq
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj ⊢
    refine ⟨hadj.1, ?_⟩; rcases eq_or_lt_of_le (by omega : j + 1 ≤ i) with heq | hlt
    · have hjeq : j = i - 1 := by omega
      rcases hnot_fwd with hi_not_ZW | ⟨_, hnot_adj⟩
      · exact hadj.2.elim (fun h ↦ .inl ⟨heq ▸ hi_not_ZW, h⟩)
          (fun h ↦ .inr ⟨hi_min j (by omega), h⟩)
      · exact hadj.2.elim (fun h ↦ (hnot_adj (hjeq ▸ heq ▸ h)).elim)
          (fun h ↦ .inr ⟨hi_min j (by omega), h⟩)
    · exact hadj.2.elim (fun h ↦ .inl ⟨hi_min (j + 1) hlt, h⟩)
        (fun h ↦ .inr ⟨hi_min j (by omega), h⟩)
  let w₁ := walkOfStepAdj q_sub hstep_sub
  have hact1 : D'.IsActiveWalk (X ∪ W) w₁ := by
    refine ⟨hyS, fun hiXW ↦ hiXW.elim (fun h ↦ Set.disjoint_left.mp hXZ h hi_Z)
      (fun h ↦ Set.disjoint_left.mp hZW hi_Z h), fun j hj ↦ ?_⟩
    rw [walkOfStepAdj_length, hsub_len] at hj; have hjq : j + 1 < q.length := by omega
    simp only [w₁, walkOfStepAdj_getVert, q_sub, SimpleGraph.Walk.take_getVert,
      Nat.min_eq_right (by omega : j ≤ i), Nat.min_eq_right (by omega : j + 1 ≤ i),
      Nat.min_eq_right (by omega : j + 2 ≤ i)]
    exact ⟨fun ⟨h1, h2⟩ ↦ hanc_lift _ ((hq_int j hjq).1 ⟨h1.2, h2.2⟩),
      fun hnot ↦ (hq_int j hjq).2 fun ⟨h1, h2⟩ ↦
        hnot ⟨⟨hi_min (j + 1) (by omega), h1⟩, ⟨hi_min (j + 1) (by omega), h2⟩⟩⟩
  exact (hD'.dSeparated_iff_forall_not_isActiveWalk.mp hdsep) hyY hi_Z w₁ hact1
/-- **Pearl's Rule 3 of `do`-calculus (Insertion/deletion of actions)**:
let `Z_W := Z \ (D.deleteInEdges X).ancestralClosure W`. If `Y` and `Z` are `d`-separated given
`X ∪ W` in `(D.deleteInEdges X).deleteInEdges Z_W`, then the action `do(Z = x₀)` can be added or
removed without altering `P(Y | do(X = x₀), W)`. -/
theorem doCalculus_rule3 [Fintype V] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) (hpos : ∀ y, 0 < bayesianJointDist D K y)
    {X Y Z W : Set V} (hXZ : Disjoint X Z) (hYZ : Disjoint Y Z) (hZW : Disjoint Z W)
    (hdsep : IsDSeparated
      ((D.deleteInEdges X).deleteInEdges (Z \ (D.deleteInEdges X).ancestralClosure W))
      Y Z (X ∪ W))
    {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) :
    condProb (doDist D K (X ∪ Z) x₀) Y W x = condProb (doDist D K X x₀) Y W x := by
  classical
  let x_Z : ∀ v, α v := patchOn Z (fun z ↦ x₀ z.1) x
  have hx_Z_X : ∀ v ∈ X, x_Z v = x₀ v := fun v hv ↦ by
    dsimp only [x_Z]; rw [patchOn_of_notMem _ _ (Set.disjoint_left.mp hXZ hv)]; exact hx v hv
  have hx_Z_XZ : ∀ v ∈ X ∪ Z, x_Z v = x₀ v := fun v hv ↦ hv.elim (hx_Z_X v) (patchOn_of_mem _ _)
  have hbridge := condProb_doDist_eq_of_augDSeparated (hD.deleteInEdges X)
    (isCondProbTableFamily_doCPT hK X x₀)
    (augDSeparated_of_deleteInEdges (hD.deleteInEdges X) hXZ hYZ hZW
      (fun _ _ hv h ↦ h.1 hv) hdsep)
    (doDist_pos_of_eq_on hK hpos hx_Z_X)
    (by rw [← doDist_union]; exact doDist_pos_of_eq_on hK hpos hx_Z_XZ)
  rw [← doDist_union, ← doDist_def] at hbridge
  have hnotZ : ∀ v ∈ Y ∪ W, x_Z v = x v := fun v hv ↦
    patchOn_of_notMem _ _ (hv.elim (fun h ↦ Set.disjoint_left.mp hYZ h)
      (fun h ↦ Set.disjoint_right.mp hZW h))
  rwa [condProb_doDist_union_subset D K Set.subset_union_left hx_Z_XZ Y W,
    dependsOn_condProb (doDist D K (X ∪ Z) x₀) Y W hnotZ,
    condProb_doDist_union_left D K hx_Z_X Y W,
    dependsOn_condProb (doDist D K X x₀) Y W hnotZ] at hbridge
end DoCalculus

/-! ### 3. Pearl's Back-Door and Front-Door Identification Criteria and Adjustment Formulas -/

section BackdoorFrontdoorIdentification
variable {V : Type*}

/-- Equivalence between `PaperLib.Statistics.GraphicalModel.Core.IsDSeparated` and
`Digraph.IsDSeparated` on acyclic digraphs via ancestral moral graph separation. -/
theorem coreDSeparated_iff_digraphDSeparated {D : Digraph V} (hD : D.IsAcyclic) (A B S : Set V) :
    IsDSeparated D A B S ↔ D.IsDSeparated A B S :=
  (dSeparated_iff_ancestralMoralSeparated hD A B S).trans
    ((isMoralGraphSeparated_iff_isMoralSeparated D A B S).trans
      (D.isDSeparated_iff_isMoralSeparated A B S).symm)

/-- A set `Z` satisfies Pearl's **back-door criterion** relative to `(X, Y)` in `D`. -/
@[expose] def IsBackDoorAdmissible (D : Digraph V) (X Y Z : Set V) : Prop :=
  Disjoint Z (D.descendantSet X) ∧ IsDSeparated (D.deleteOutEdges X) X Y Z
/-- Definitional equality for `IsBackDoorAdmissible`. -/
theorem isBackDoorAdmissible_def :
    IsBackDoorAdmissible (V := V) = fun D X Y Z ↦
      Disjoint Z (D.descendantSet X) ∧ IsDSeparated (D.deleteOutEdges X) X Y Z := rfl
/-- Characterization of `IsBackDoorAdmissible D X Y Z`. -/
@[simp] theorem isBackDoorAdmissible_iff (D : Digraph V) (X Y Z : Set V) :
    IsBackDoorAdmissible D X Y Z ↔
      Disjoint Z (D.descendantSet X) ∧ IsDSeparated (D.deleteOutEdges X) X Y Z := Iff.rfl
/-- On any acyclic digraph `D`, `IsBackDoorAdmissible D X Y Z ↔ D.IsBackDoorSet X Y Z`. -/
theorem isBackDoorAdmissible_iff_isBackDoorSet {D : Digraph V} (hD : D.IsAcyclic) (X Y Z : Set V) :
    IsBackDoorAdmissible D X Y Z ↔ D.IsBackDoorSet X Y Z :=
  and_congr_right fun _ ↦ coreDSeparated_iff_digraphDSeparated (hD.deleteOutEdges X) X Y Z
/-- **Pearl's Back-Door Adjustment Formula**: if `Z` satisfies the back-door criterion relative to
`(X, Y)` in a finite acyclic digraph `D` with strictly positive CPT family `K`, then
`P(Y = x_Y | do(X = x₀)) = ∑ z, P(Y = x_Y | X = x₀, Z = z) * P(Z = z)`. -/
theorem pearlBackdoor_doIntervention_adjustment [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) (hpos : ∀ y, 0 < bayesianJointDist D K y)
    {X Y Z : Set V} [Fintype (∀ v : Z, α v.1)] (hXY : Disjoint X Y) (hYZ : Disjoint Y Z)
    (hbd : IsBackDoorAdmissible D X Y Z) {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) :
    cylinderMarginal (doDist D K X x₀) Y x =
      ∑ z : (∀ v : Z, α v.1),
        condProb (bayesianJointDist D K) Y (X ∪ Z) (patchOn Z z x) *
          cylinderMarginal (bayesianJointDist D K) Z (patchOn Z z x) := by
  have hXZ : Disjoint X Z := hbd.1.symm.mono_left (D.subset_descendantSet X)
  let _ : Fintype (∀ v, α v) := Fintype.ofFinite _
  have hp_do := isProbDist_doDist hD hK X x₀
  rw [← condProb_empty_right hp_do Y x,
    condProb_eq_sum_mul (doDist D K X x₀) (by simpa using hYZ.symm) x fun z ↦
      (doDist_pos_of_eq_on hK hpos fun v hvX ↦ by
        rw [patchOn_of_notMem z x (Set.disjoint_left.mp hXZ hvX)]; exact hx v hvX).trans_le
        (le_cylinderMarginal_self hp_do.nonneg (Z ∪ ∅) (patchOn Z z x))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Set.union_empty]; let x_z := patchOn Z z x
  have hx_z : ∀ v ∈ ∅ ∪ X, x_z v = x₀ v := fun v hv ↦ hv.elim False.elim fun hvX ↦ by
    dsimp only [x_z]; rw [patchOn_of_notMem z x (Set.disjoint_left.mp hXZ hvX)]; exact hx v hvX
  have hdsep1 : IsDSeparated ((D.deleteInEdges ∅).deleteOutEdges X) Y X (∅ ∪ Z) := by
    rw [Digraph.deleteInEdges_empty, Set.empty_union]; exact hbd.2.symm
  have hfac1 := doCalculus_rule2 hD hK hpos (by simp) hXY.symm hXZ hdsep1 hx_z
  rw [Set.empty_union, doDist_empty] at hfac1
  have hdsep2 : IsDSeparated
      ((D.deleteInEdges ∅).deleteInEdges (X \ (D.deleteInEdges ∅).ancestralClosure ∅))
      Z X (∅ ∪ ∅) := by
    have hanc : (D.deleteInEdges ∅).ancestralClosure ∅ = ∅ := by ext v; simp
    rw [hanc, Set.sdiff_empty, Digraph.deleteInEdges_empty, Set.union_empty]
    exact ((coreDSeparated_iff_digraphDSeparated (hD.deleteInEdges X) X Z ∅).mpr
      (Digraph.isDSeparated_deleteInEdges_empty hbd.1)).symm
  have hfac2 := doCalculus_rule3 hD hK hpos (by simp) hXZ.symm (by simp) hdsep2
    (x₀ := x₀) (x := x_z) (fun _ h ↦ False.elim h)
  rw [Set.empty_union, doDist_empty,
    condProb_empty_right (isProbDist_bayesianJointDist hD hK) Z x_z] at hfac2
  change condProb (doDist D K X x₀) Y Z x_z * condProb (doDist D K X x₀) Z ∅ x_z = _
  rw [hfac1, hfac2]

/-- A set `Z` satisfies Pearl's **front-door criterion** relative to `(X, Y)` in `D`. -/
@[expose] def IsFrontDoorAdmissible (D : Digraph V) (X Y Z : Set V) : Prop :=
  (∀ x ∈ X, ∀ y ∈ Y, ¬ ReflTransGen (D.deleteOutEdges Z).Adj x y) ∧
    IsDSeparated (D.deleteOutEdges X) X Z ∅ ∧ IsDSeparated (D.deleteOutEdges Z) Z Y X
/-- Definitional equality for `IsFrontDoorAdmissible`. -/
theorem isFrontDoorAdmissible_def :
    IsFrontDoorAdmissible (V := V) = fun D X Y Z ↦
      (∀ x ∈ X, ∀ y ∈ Y, ¬ ReflTransGen (D.deleteOutEdges Z).Adj x y) ∧
        IsDSeparated (D.deleteOutEdges X) X Z ∅ ∧ IsDSeparated (D.deleteOutEdges Z) Z Y X := rfl
/-- Characterization of `IsFrontDoorAdmissible D X Y Z`. -/
@[simp] theorem isFrontDoorAdmissible_iff (D : Digraph V) (X Y Z : Set V) :
    IsFrontDoorAdmissible D X Y Z ↔
      (∀ x ∈ X, ∀ y ∈ Y, ¬ ReflTransGen (D.deleteOutEdges Z).Adj x y) ∧
        IsDSeparated (D.deleteOutEdges X) X Z ∅ ∧ IsDSeparated (D.deleteOutEdges Z) Z Y X := Iff.rfl
/-- Under front-door admissibility in an acyclic digraph `D`, `Disjoint X (D.descendantSet Z)`. -/
theorem IsFrontDoorAdmissible.disjoint_descendants {D : Digraph V} (hD : D.IsAcyclic)
    {X Y Z : Set V} (hfd : IsFrontDoorAdmissible D X Y Z) : Disjoint X (D.descendantSet Z) := by
  rw [Set.disjoint_left]; rintro v hvX ⟨z, hzZ, hzv⟩
  have hex : ∀ {a b : V}, ReflTransGen D.Adj a b → b ∈ X →
      ∃ x' ∈ X, ReflTransGen (D.deleteOutEdges X).Adj a x' := fun hab ↦ by
    induction hab using ReflTransGen.head_induction_on with
    | refl => exact fun hbX ↦ ⟨_, hbX, .refl⟩
    | @head c _ hcd _ ih =>
      intro hbX; by_cases hcX : c ∈ X
      · exact ⟨c, hcX, .refl⟩
      · obtain ⟨x', hx'X, hdx'⟩ := ih hbX; exact ⟨x', hx'X, .head ⟨hcX, hcd⟩ hdx'⟩
  obtain ⟨x', hx'X, hzx'⟩ := hex hzv hvX
  obtain ⟨δ, hδ⟩ := exists_fwdWalk_of_reflTransGen (hD.deleteOutEdges X).isLoopless hzx'
  exact ((hD.deleteOutEdges X).dSeparated_iff_forall_not_isActiveWalk.mp hfd.2.1.symm)
    hzZ hx'X δ ⟨Set.notMem_empty z, Set.notMem_empty x', fun k hk ↦
      ⟨fun ⟨_, h2⟩ ↦ ((hD.deleteOutEdges X).isOriented.not_adj_symm (hδ (k + 1) hk) h2).elim,
        fun _ ↦ Set.notMem_empty _⟩⟩

/-- Under front-door admissibility for `(X, Y, Z)`, `X` is back-door admissible for `(Z, Y)`. -/
theorem IsFrontDoorAdmissible.isBackDoorAdmissible_mediator {D : Digraph V} (hD : D.IsAcyclic)
    {X Y Z : Set V} (hfd : IsFrontDoorAdmissible D X Y Z) : IsBackDoorAdmissible D Z Y X :=
  ⟨hfd.disjoint_descendants hD, hfd.2.2⟩

private lemma dSeparated_deleteInEdges_union {D : Digraph V} (hD : D.IsAcyclic)
    {X Y Z : Set V} (hXZ : Disjoint X Z)
    (hintercept : ∀ x ∈ X, ∀ y ∈ Y, ¬ ReflTransGen (D.deleteOutEdges Z).Adj x y) :
    IsDSeparated ((D.deleteInEdges Z).deleteInEdges (X \ (D.deleteInEdges Z).ancestralClosure ∅))
      Y X (Z ∪ ∅) := by
  have hanc0 : (D.deleteInEdges Z).ancestralClosure ∅ = ∅ := by ext v; simp
  rw [hanc0, Set.sdiff_empty, Set.union_empty]
  let D'' := (D.deleteInEdges Z).deleteInEdges X
  have hD'' : D''.IsAcyclic := (hD.deleteInEdges Z).deleteInEdges X
  refine IsDSeparated.symm ?_
  rw [isDSeparated_def, hD''.dSeparated_iff_forall_not_isActiveWalk]; intro x hxX y hyY q hq
  have hno_Z : ∀ u : V, ∀ v ∈ Z, ¬ D''.Adj u v := fun _ _ hv h ↦ h.2.1 hv
  have hanc_Z : ∀ {w : V}, w ∈ D''.ancestralClosure Z → w ∈ Z := by
    rintro w ⟨z, hzZ, hwz⟩; induction hwz with
    | refl => exact hzZ | tail _ hbc _ => exact (hno_Z _ _ hzZ hbc).elim
  have hfwd : ∀ k < q.length, D''.Adj (q.getVert k) (q.getVert (k + 1)) := by
    intro k; induction k with
    | zero =>
      intro hk; have hadj := q.adj_getVert_succ hk
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
      exact hadj.2.elim id fun hbwd ↦ ((SimpleGraph.Walk.getVert_zero q ▸ hbwd).1 hxX).elim
    | succ k' ih =>
      intro hk1; have hprev := ih (Nat.lt_of_succ_lt hk1); have hadj := q.adj_getVert_succ hk1
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
      exact hadj.2.elim id fun hbwd ↦
        (hno_Z _ _ (hanc_Z ((hq.2.2 k' hk1).1 ⟨hprev, hbwd⟩)) hprev).elim
  have hreach : ∀ k ≤ q.length, ReflTransGen (D.deleteOutEdges Z).Adj x (q.getVert k) := by
    intro k; induction k with
    | zero => intro _; rw [SimpleGraph.Walk.getVert_zero]
    | succ k' ih =>
      intro hk1; have hk' : k' < q.length := by omega
      have hk'_not_Z : q.getVert k' ∉ Z := by
        cases k' with
        | zero => rw [SimpleGraph.Walk.getVert_zero]; exact Set.disjoint_left.mp hXZ hxX
        | succ m => exact fun hmZ ↦ hno_Z _ _ hmZ (hfwd m (by omega))
      exact (ih (by omega)).tail ⟨hk'_not_Z, (hfwd k' hk').2.2⟩
  exact hintercept x hxX y hyY (SimpleGraph.Walk.getVert_length q ▸ hreach q.length le_rfl)

/-- **Pearl's Front-Door Identification Formula**: if `Z` satisfies the front-door criterion
relative to `(X, Y)` in a finite acyclic digraph `D` with strictly positive CPT family `K`, then
`P(Y = x_Y | do(X = x₀)) = ∑ z, P(Z = z | X = x₀) * ∑ x', P(Y = x_Y | X = x', Z = z) * P(X = x')`.
-/
theorem pearlFrontdoor_identification_formula [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.1) → α v → ℝ}
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) (hpos : ∀ y, 0 < bayesianJointDist D K y)
    {X Y Z : Set V} [Fintype (∀ v : Z, α v.1)] [Fintype (∀ v : X, α v.1)]
    (hfd : IsFrontDoorAdmissible D X Y Z) {x₀ x : ∀ v, α v} (hx : ∀ v ∈ X, x v = x₀ v) :
    cylinderMarginal (doDist D K X x₀) Y x =
      ∑ z : (∀ v : Z, α v.1),
        condProb (bayesianJointDist D K) Z X (patchOn Z z x) *
          ∑ x' : (∀ v : X, α v.1),
            condProb (bayesianJointDist D K) Y (X ∪ Z) (patchOn X x' (patchOn Z z x)) *
              cylinderMarginal (bayesianJointDist D K) X (patchOn X x' (patchOn Z z x)) := by
  have hbd_med : IsBackDoorAdmissible D Z Y X := hfd.isBackDoorAdmissible_mediator hD
  have hXZ : Disjoint X Z := hbd_med.1.mono_right (D.subset_descendantSet Z)
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun v hvX hvY ↦ hfd.1 v hvX v hvY .refl
  have hYZ : Disjoint Y Z := Set.disjoint_left.mpr fun v hvY hvZ ↦
    ((hD.deleteOutEdges Z).dSeparated_iff_forall_not_isActiveWalk.mp hfd.2.2) hvZ hvY .nil
      ⟨Set.disjoint_right.mp hXZ hvZ, Set.disjoint_right.mp hXZ hvZ,
        fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  let _ : Fintype (∀ v, α v) := Fintype.ofFinite _
  have hp_do := isProbDist_doDist hD hK X x₀
  rw [← condProb_empty_right hp_do Y x,
    condProb_eq_sum_mul (doDist D K X x₀) (by simpa using hYZ.symm) x fun z ↦
      (doDist_pos_of_eq_on hK hpos fun v hvX ↦ by
        rw [patchOn_of_notMem z x (Set.disjoint_left.mp hXZ hvX)]; exact hx v hvX).trans_le
        (le_cylinderMarginal_self hp_do.nonneg (Z ∪ ∅) (patchOn Z z x))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Set.union_empty, mul_comm]; let x_z := patchOn Z z x
  have hx_z_X : ∀ v ∈ ∅ ∪ X, x_z v = x₀ v := fun v hv ↦ hv.elim False.elim fun hvX ↦ by
    dsimp only [x_z]; rw [patchOn_of_notMem z x (Set.disjoint_left.mp hXZ hvX)]; exact hx v hvX
  have hdsepB : IsDSeparated ((D.deleteInEdges ∅).deleteOutEdges X) Z X (∅ ∪ ∅) := by
    rw [Digraph.deleteInEdges_empty, Set.union_empty]; exact hfd.2.1.symm
  have hfacB := doCalculus_rule2 hD hK hpos (by simp) hXZ.symm (by simp) hdsepB hx_z_X
  rw [Set.empty_union, Set.union_empty, doDist_empty] at hfacB
  let x₀' := patchOn X (fun v ↦ x₀ v.1) x_z
  have hx₀'_eq_xz : ∀ v ∈ Y ∪ Z, x₀' v = x_z v := fun v hv ↦
    patchOn_of_notMem _ _ (hv.elim (fun h ↦ Set.disjoint_right.mp hXY h)
      (fun h ↦ Set.disjoint_right.mp hXZ h))
  have hstep1 : condProb (doDist D K X x₀) Y Z x_z =
      condProb (doDist D K X x₀') Y (Z ∪ ∅) x₀' := by
    rw [Set.union_empty, ← dependsOn_condProb (doDist D K X x₀) Y Z hx₀'_eq_xz,
      doDist_congr_target D K X fun v hv ↦ (patchOn_of_mem (s := fun v : X ↦ x₀ v.1) x_z hv).symm]
  have hdsep2 : IsDSeparated ((D.deleteInEdges X).deleteOutEdges Z) Y Z (X ∪ ∅) := by
    rw [Set.union_empty]
    have hle : (D.deleteInEdges X).deleteOutEdges Z ≤ D.deleteOutEdges Z := fun _ _ h ↦ ⟨h.1, h.2.2⟩
    exact (IsDSeparated.anti_digraph hle (hD.deleteOutEdges Z) hfd.2.2).symm
  have hstep2 := doCalculus_rule2 hD hK hpos hXZ hYZ (by simp) hdsep2
    (x₀ := x₀') (x := x₀') (fun _ _ ↦ rfl)
  have hstep3 := doCalculus_rule3 hD hK hpos hXZ.symm hXY.symm (by simp)
    (dSeparated_deleteInEdges_union hD hXZ hfd.1) (x₀ := x₀') (x := x₀') (fun _ _ ↦ rfl)
  rw [Set.union_comm Z X, hstep2, ← hstep1] at hstep3
  have hstep4 :
      condProb (doDist D K Z x₀') Y ∅ x₀' = cylinderMarginal (doDist D K Z x_z) Y x_z := by
    have hz_eq : ∀ v ∈ Z, x₀' v = x_z v := fun v hv ↦
      patchOn_of_notMem _ _ (Set.disjoint_right.mp hXZ hv)
    have hy_eq : ∀ v ∈ Y ∪ ∅, x₀' v = x_z v := fun v hv ↦
      patchOn_of_notMem _ _ (hv.elim (fun h ↦ Set.disjoint_right.mp hXY h) False.elim)
    rw [doDist_congr_target D K Z hz_eq, dependsOn_condProb (doDist D K Z x_z) Y ∅ hy_eq,
      condProb_empty_right (isProbDist_doDist hD hK Z x_z) Y x_z]
  have hbd_apply := pearlBackdoor_doIntervention_adjustment hD hK hpos hYZ.symm hXY.symm
    hbd_med (x₀ := x_z) (x := x_z) (fun _ _ ↦ rfl)
  rw [Set.union_comm Z X] at hbd_apply
  dsimp only [x_z] at hfacB hstep3 hstep4 hbd_apply
  rw [hfacB, hstep3, hstep4]; exact congrArg _ hbd_apply

end BackdoorFrontdoorIdentification

/-! ### 4. Concrete Non-Vacuity and Confounding-Bias Witnesses -/

section CausalIdentificationWitnesses

/-- Canonical 3-vertex confounding DAG on `Fin 3` (`0 → 1`, `0 → 2`, `1 → 2`). -/
@[expose] def confounderDigraphFinThree : Digraph (Fin 3) where Adj i j := i.1 < j.1
/-- Definitional equality for `confounderDigraphFinThree`. -/
theorem confounderDigraphFinThree_def :
    confounderDigraphFinThree = { Adj := fun i j : Fin 3 ↦ i.1 < j.1 } := rfl
/-- Adjacency characterization for `confounderDigraphFinThree`. -/
@[simp] theorem confounderDigraphFinThree_adj (i j : Fin 3) :
    confounderDigraphFinThree.Adj i j ↔ i.1 < j.1 := Iff.rfl
/-- `confounderDigraphFinThree` is acyclic. -/
theorem isAcyclic_confounderDigraphFinThree : confounderDigraphFinThree.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have hlt : ∀ {a b : Fin 3}, TransGen confounderDigraphFinThree.Adj a b → a.1 < b.1 := fun h ↦ by
    induction h using TransGen.head_induction_on with
    | single h => exact h | head h _ ih => exact lt_trans h ih
  exact fun v h ↦ lt_irrefl v.1 (hlt h)
/-- `{0}` satisfies the back-door criterion for `({1}, {2})` in `confounderDigraphFinThree`. -/
theorem isBackDoorAdmissible_confounderDigraphFinThree :
    IsBackDoorAdmissible confounderDigraphFinThree {1} {2} {0} := by
  refine ⟨?_, (coreDSeparated_iff_digraphDSeparated
      (isAcyclic_confounderDigraphFinThree.deleteOutEdges {1}) _ _ _).mpr ?_⟩
  · rw [Set.disjoint_left]; rintro v rfl ⟨w, rfl, hw⟩
    have hle : ∀ {a b : Fin 3}, ReflTransGen confounderDigraphFinThree.Adj a b → a.1 ≤ b.1 :=
      fun h ↦ by induction h using ReflTransGen.head_induction_on with
      | refl => exact le_rfl | head h _ ih => exact le_trans (Nat.le_of_lt h) ih
    exact absurd (hle hw) (by decide)
  · rw [Digraph.isDSeparated_iff]; rintro ⟨_, rfl, _, rfl, w, hw⟩; cases w with
    | consFwd h _ => exact h.1 rfl
    | consBwd h rest => exact hw.2.start_notMem (Fin.ext (Nat.lt_one_iff.mp h.2) : _ = (0 : Fin 3))
/-- `∅` fails the back-door criterion for `({1}, {2})` in `confounderDigraphFinThree`. -/
theorem not_isBackDoorAdmissible_confounderDigraphFinThree_empty :
    ¬ IsBackDoorAdmissible confounderDigraphFinThree {1} {2} ∅ := fun h ↦ by
  have hd := (coreDSeparated_iff_digraphDSeparated
    (isAcyclic_confounderDigraphFinThree.deleteOutEdges {1}) _ _ _).mp h.2
  have h01 : (confounderDigraphFinThree.deleteOutEdges {1}).Adj 0 1 :=
    (Digraph.deleteOutEdges_adj _ _ _ _).mpr
      ⟨by decide, (confounderDigraphFinThree_adj 0 1).mpr (by decide)⟩
  have h02 : (confounderDigraphFinThree.deleteOutEdges {1}).Adj 0 2 :=
    (Digraph.deleteOutEdges_adj _ _ _ _).mpr
      ⟨by decide, (confounderDigraphFinThree_adj 0 2).mpr (by decide)⟩
  refine (Digraph.isDSeparated_iff.mp hd) ⟨1, rfl, 2, rfl, .consBwd h01 (.consFwd h02 .nil), ?_⟩
  simp [Digraph.SignedWalk.isActive_consBwd, Digraph.SignedWalk.isActive_consFwd_nil]
/-- Strictly positive Boolean CPT family on `confounderDigraphFinThree`. -/
@[expose] noncomputable def confounderCPTFinThree :
    ∀ v : Fin 3, (↑(confounderDigraphFinThree.inNeighborSet v) → Bool) → Bool → ℝ
  | ⟨0, _⟩, _, _ => 1 / 2
  | ⟨1, _⟩, u, b =>
    if b = u ⟨0, (confounderDigraphFinThree_adj 0 1).mpr Nat.zero_lt_one⟩ then 3 / 4 else 1 / 4
  | ⟨2, _⟩, u, b =>
    if b = u ⟨0, (confounderDigraphFinThree_adj 0 2).mpr (by decide)⟩ then 3 / 4 else 1 / 4

private lemma sum_bool_bernoulli (c : Bool) :
    (∑ b : Bool, if b = c then (3 / 4 : ℝ) else 1 / 4) = 1 := by cases c <;> simp <;> norm_num
/-- `confounderCPTFinThree` is a valid conditional probability table family. -/
theorem isCondProbTableFamily_confounderCPTFinThree :
    IsCondProbTableFamily (α := fun _ : Fin 3 ↦ Bool)
      confounderDigraphFinThree confounderCPTFinThree := by
  intro v u; rw [isProbDist_iff]
  refine ⟨fun b ↦ by fin_cases v <;> dsimp only [confounderCPTFinThree] <;>
      (try split_ifs) <;> norm_num, by
    fin_cases v
    · simp [confounderCPTFinThree]
    · exact sum_bool_bernoulli _
    · exact sum_bool_bernoulli _⟩
/-- Every configuration has strictly positive joint probability under `confounderCPTFinThree`. -/
theorem bayesianJointDist_confounderCPTFinThree_pos (y : Fin 3 → Bool) :
    0 < bayesianJointDist confounderDigraphFinThree confounderCPTFinThree y := by
  rw [bayesianJointDist_apply, Fin.prod_univ_three]; dsimp only [confounderCPTFinThree]
  split_ifs <;> norm_num
/-- Concrete confounding-bias witness:
`P(Y = true | do(X = true)) = 1/2 ≠ 5/8 = P(Y = true | X = true)`. -/
theorem confounder_doDist_ne_condProb :
    cylinderMarginal (doDist confounderDigraphFinThree confounderCPTFinThree {1} (fun _ ↦ true))
        {2} (fun _ ↦ true) ≠
      condProb (bayesianJointDist confounderDigraphFinThree confounderCPTFinThree)
        {2} {1} (fun _ ↦ true) := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1, f 2), invFun := fun t ↦ ![t.1, t.2.1, t.2.2],
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hsum : ∀ g : (Fin 3 → Bool) → ℝ, (∑ y : Fin 3 → Bool, g y) =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, g ![a, b, c] := fun g ↦ by
    rw [← e.symm.sum_comp]; simp_rw [Fintype.sum_prod_type]; rfl
  have hdo : cylinderMarginal
      (doDist confounderDigraphFinThree confounderCPTFinThree {1} (fun _ ↦ true))
      {2} (fun _ ↦ true) = 1 / 2 := by
    rw [cylinderMarginal_eq_sum, hsum]
    simp only [Fintype.sum_bool, doDist_def, bayesianJointDist_apply, Fin.prod_univ_three,
      Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [doCPT_of_notMem _ _ _ (by decide), doCPT_of_mem _ _ _ (by decide),
      doCPT_of_notMem _ _ _ (by decide)]
    simp [confounderCPTFinThree]; norm_num
  have hobs : condProb (bayesianJointDist confounderDigraphFinThree confounderCPTFinThree)
      {2} {1} (fun _ ↦ true) = 5 / 8 := by
    rw [condProb_def, cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, hsum, hsum]
    simp only [Fintype.sum_bool, bayesianJointDist_apply, Fin.prod_univ_three,
      Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp [confounderCPTFinThree]; norm_num
  rw [hdo, hobs]; norm_num
/-- Canonical 4-vertex front-door DAG on `Fin 4` (`0 → 1`, `0 → 3`, `1 → 2`, `2 → 3`). -/
@[expose] def frontdoorDigraphFinFour : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3)
/-- Definitional equality for `frontdoorDigraphFinFour`. -/
theorem frontdoorDigraphFinFour_def :
    frontdoorDigraphFinFour = { Adj := fun i j : Fin 4 ↦
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) } := rfl
/-- Adjacency characterization for `frontdoorDigraphFinFour`. -/
@[simp] theorem frontdoorDigraphFinFour_adj (i j : Fin 4) :
    frontdoorDigraphFinFour.Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) := Iff.rfl
/-- `frontdoorDigraphFinFour` is acyclic. -/
theorem isAcyclic_frontdoorDigraphFinFour : frontdoorDigraphFinFour.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have hstep : ∀ {a b : Fin 4}, frontdoorDigraphFinFour.Adj a b → a.1 < b.1 := by
    rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hlt : ∀ {a b : Fin 4}, TransGen frontdoorDigraphFinFour.Adj a b → a.1 < b.1 := fun h ↦ by
    induction h using TransGen.head_induction_on with
    | single h => exact hstep h | head h _ ih => exact lt_trans (hstep h) ih
  exact fun v h ↦ lt_irrefl v.1 (hlt h)
/-- `{2}` satisfies the front-door criterion for `({1}, {3})` in `frontdoorDigraphFinFour`. -/
theorem isFrontDoorAdmissible_frontdoorDigraphFinFour :
    IsFrontDoorAdmissible frontdoorDigraphFinFour {1} {3} {2} := by
  refine ⟨?_, (coreDSeparated_iff_digraphDSeparated
      (isAcyclic_frontdoorDigraphFinFour.deleteOutEdges {1}) _ _ _).mpr ?_,
    (coreDSeparated_iff_digraphDSeparated
      (isAcyclic_frontdoorDigraphFinFour.deleteOutEdges {2}) _ _ _).mpr ?_⟩
  · rintro _ rfl _ rfl h
    have hreach : ∀ {a b : Fin 4},
        ReflTransGen (frontdoorDigraphFinFour.deleteOutEdges {2}).Adj a b →
        a = 1 → b = 1 ∨ b = 2 := fun hab ↦ by
      induction hab with
      | refl => exact .inl
      | tail _ huv ih =>
        intro h1; rcases ih h1 with rfl | rfl
        · rcases huv.2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact absurd h (by decide)
          · exact .inr rfl
          · exact absurd h (by decide)
        · exact absurd rfl huv.1
    rcases hreach h rfl with h31 | h32 <;> exact absurd ‹_› (by decide)
  · rw [Digraph.isDSeparated_iff]; rintro ⟨_, rfl, _, rfl, w, hw⟩
    have hno : ∀ {u t : Fin 4} (w : (frontdoorDigraphFinFour.deleteOutEdges {1}).SignedWalk u t),
        t = 2 → w.IsActive ∅ → u ≠ 0 ∧ u ≠ 1 := by
      intro u t w; induction w with
      | nil => rintro rfl _; exact ⟨by decide, by decide⟩
      | @consFwd u v _ h rest ih =>
        rintro rfl hw'; refine ⟨fun hu0 ↦ ?_, fun hu1 ↦ h.1 hu1⟩; subst hu0
        rcases h.2 with ⟨_, rfl | rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact (ih rfl (by cases rest <;> simp_all [Digraph.SignedWalk.isActive_consFwd_consFwd,
            Digraph.SignedWalk.isActive_consFwd_consBwd])).2 rfl
        · cases rest with
          | consFwd h2 _ =>
            rcases h2.2 with ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ <;> exact absurd h3 (by decide)
          | consBwd h2 _ =>
            rw [Digraph.SignedWalk.isActive_consFwd_consBwd, Digraph.ancestorSet_empty] at hw'
            exact hw'.2.1
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
      | @consBwd u v _ h rest ih =>
        rintro rfl hw'; rw [Digraph.SignedWalk.isActive_consBwd] at hw'
        refine ⟨fun hu0 ↦ ?_, fun hu1 ↦ ?_⟩
        · subst hu0
          rcases h.2 with ⟨_, h0 | h0⟩ | ⟨_, h0⟩ | ⟨_, h0⟩ <;> exact absurd h0 (by decide)
        · subst hu1; rcases h.2 with ⟨rfl, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
          · exact (ih rfl hw'.2).1 rfl
          · exact absurd h1 (by decide)
          · exact absurd h1 (by decide)
    exact (hno w rfl hw).2 rfl
  · rw [Digraph.isDSeparated_iff]; rintro ⟨_, rfl, _, rfl, w, hw⟩; cases w with
    | consFwd h _ => exact h.1 rfl
    | consBwd h rest =>
      rcases h.2 with ⟨_, h2 | h2⟩ | ⟨rfl, _⟩ | ⟨_, h2⟩
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact hw.2.start_notMem rfl
      · exact absurd h2 (by decide)
/-- `∅` fails the back-door criterion for `({1}, {3})` in `frontdoorDigraphFinFour`. -/
theorem not_isBackDoorAdmissible_frontdoorDigraphFinFour_empty :
    ¬ IsBackDoorAdmissible frontdoorDigraphFinFour {1} {3} ∅ := fun h ↦ by
  have hd := (coreDSeparated_iff_digraphDSeparated
    (isAcyclic_frontdoorDigraphFinFour.deleteOutEdges {1}) _ _ _).mp h.2
  have h01 : (frontdoorDigraphFinFour.deleteOutEdges {1}).Adj 0 1 :=
    (Digraph.deleteOutEdges_adj _ _ _ _).mpr
      ⟨by decide, (frontdoorDigraphFinFour_adj 0 1).mpr (.inl ⟨rfl, .inl rfl⟩)⟩
  have h03 : (frontdoorDigraphFinFour.deleteOutEdges {1}).Adj 0 3 :=
    (Digraph.deleteOutEdges_adj _ _ _ _).mpr
      ⟨by decide, (frontdoorDigraphFinFour_adj 0 3).mpr (.inl ⟨rfl, .inr rfl⟩)⟩
  refine (Digraph.isDSeparated_iff.mp hd) ⟨1, rfl, 3, rfl, .consBwd h01 (.consFwd h03 .nil), ?_⟩
  simp [Digraph.SignedWalk.isActive_consBwd, Digraph.SignedWalk.isActive_consFwd_nil]
/-- Mediator `{2}` fails the back-door criterion for `({1}, {3})` in `frontdoorDigraphFinFour`. -/
theorem not_isBackDoorAdmissible_frontdoorDigraphFinFour_mediator :
    ¬ IsBackDoorAdmissible frontdoorDigraphFinFour {1} {3} {2} := fun h ↦
  Set.disjoint_left.mp h.1 rfl ⟨1, rfl, .single (.inr (.inl ⟨rfl, rfl⟩))⟩
/-- Strictly positive Boolean CPT family on `frontdoorDigraphFinFour`. -/
@[expose] noncomputable def frontdoorCPTFinFour :
    ∀ v : Fin 4, (↑(frontdoorDigraphFinFour.inNeighborSet v) → Bool) → Bool → ℝ
  | ⟨0, _⟩, _, _ => 1 / 2
  | ⟨1, _⟩, u, b =>
    if b = u ⟨0, (frontdoorDigraphFinFour_adj 0 1).mpr (.inl ⟨rfl, .inl rfl⟩)⟩ then 3 / 4 else 1 / 4
  | ⟨2, _⟩, u, b =>
    if b = u ⟨1, (frontdoorDigraphFinFour_adj 1 2).mpr (.inr (.inl ⟨rfl, rfl⟩))⟩
    then 3 / 4 else 1 / 4
  | ⟨3, _⟩, u, b =>
    if b = (u ⟨0, (frontdoorDigraphFinFour_adj 0 3).mpr (.inl ⟨rfl, .inr rfl⟩)⟩ &&
        u ⟨2, (frontdoorDigraphFinFour_adj 2 3).mpr (.inr (.inr ⟨rfl, rfl⟩))⟩)
    then 3 / 4 else 1 / 4
/-- `frontdoorCPTFinFour` is a valid conditional probability table family. -/
theorem isCondProbTableFamily_frontdoorCPTFinFour :
    IsCondProbTableFamily (α := fun _ : Fin 4 ↦ Bool)
      frontdoorDigraphFinFour frontdoorCPTFinFour := by
  intro v u; rw [isProbDist_iff]
  refine ⟨fun b ↦ by fin_cases v <;> dsimp only [frontdoorCPTFinFour] <;>
      (try split_ifs) <;> norm_num, by
    fin_cases v
    · simp [frontdoorCPTFinFour]
    · exact sum_bool_bernoulli _
    · exact sum_bool_bernoulli _
    · exact sum_bool_bernoulli _⟩
/-- Every configuration has strictly positive joint probability under `frontdoorCPTFinFour`. -/
theorem bayesianJointDist_frontdoorCPTFinFour_pos (y : Fin 4 → Bool) :
    0 < bayesianJointDist frontdoorDigraphFinFour frontdoorCPTFinFour y := by
  rw [bayesianJointDist_apply, Fin.prod_univ_four]; dsimp only [frontdoorCPTFinFour]
  split_ifs <;> norm_num

/-- **Combined non-vacuity and separation witness**: back-door admissibility with strict
confounding bias on `Fin 3`, and front-door identification on `Fin 4`. -/
theorem exists_nontrivial_backdoor_frontdoor_witnesses :
    (IsBackDoorAdmissible confounderDigraphFinThree {1} {2} {0} ∧
      ¬ IsBackDoorAdmissible confounderDigraphFinThree {1} {2} ∅ ∧
      cylinderMarginal (doDist confounderDigraphFinThree confounderCPTFinThree {1} (fun _ ↦ true))
          {2} (fun _ ↦ true) ≠
        condProb (bayesianJointDist confounderDigraphFinThree confounderCPTFinThree)
          {2} {1} (fun _ ↦ true)) ∧
    (IsFrontDoorAdmissible frontdoorDigraphFinFour {1} {3} {2} ∧
      ¬ IsBackDoorAdmissible frontdoorDigraphFinFour {1} {3} ∅ ∧
      ¬ IsBackDoorAdmissible frontdoorDigraphFinFour {1} {3} {2} ∧
      IsBackDoorAdmissible frontdoorDigraphFinFour {2} {3} {1} ∧
      cylinderMarginal (doDist frontdoorDigraphFinFour frontdoorCPTFinFour {1} (fun _ ↦ true))
          {3} (fun _ ↦ true) =
        ∑ z : (↑({2} : Set (Fin 4)) → Bool),
          condProb (bayesianJointDist frontdoorDigraphFinFour frontdoorCPTFinFour)
            {2} {1} (patchOn {2} z (fun _ ↦ true)) *
            ∑ x' : (↑({1} : Set (Fin 4)) → Bool),
              condProb (bayesianJointDist frontdoorDigraphFinFour frontdoorCPTFinFour)
                {3} ({1} ∪ {2}) (patchOn {1} x' (patchOn {2} z (fun _ ↦ true))) *
                cylinderMarginal (bayesianJointDist frontdoorDigraphFinFour frontdoorCPTFinFour)
                  {1} (patchOn {1} x' (patchOn {2} z (fun _ ↦ true)))) := by
  classical
  exact ⟨⟨isBackDoorAdmissible_confounderDigraphFinThree,
      not_isBackDoorAdmissible_confounderDigraphFinThree_empty, confounder_doDist_ne_condProb⟩,
    ⟨isFrontDoorAdmissible_frontdoorDigraphFinFour,
      not_isBackDoorAdmissible_frontdoorDigraphFinFour_empty,
      not_isBackDoorAdmissible_frontdoorDigraphFinFour_mediator,
      isFrontDoorAdmissible_frontdoorDigraphFinFour.isBackDoorAdmissible_mediator
        isAcyclic_frontdoorDigraphFinFour,
      pearlFrontdoor_identification_formula isAcyclic_frontdoorDigraphFinFour
        isCondProbTableFamily_frontdoorCPTFinFour bayesianJointDist_frontdoorCPTFinFour_pos
        isFrontDoorAdmissible_frontdoorDigraphFinFour (fun _ _ ↦ rfl)⟩⟩

end CausalIdentificationWitnesses

end Statistics.Causal.BackdoorIdentification
