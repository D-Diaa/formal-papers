module

public import PaperLib.Statistics.Causal.DSeparation
public import PaperLib.Statistics.Causal.PotentialOutcome

import Mathlib.Probability.Independence.Kernel.IndepFun

/-!
# Structural Causal Models, Interventions, and Counterfactual Exogeneity

This module formalizes Pearl's Structural Causal Models (SCMs) $\langle U, V, \mathcal{F}, P
\rangle$ on finite endogenous vertex types `V : Type*` over arbitrary universe levels:

- `ProbabilityTheory.StructuralSCM`: acyclic causal digraph `graph : Digraph V`, acyclicity
  certificate `acyclic`, and structural mechanisms `mech` indexed by `graph.inNeighborSet`.
- `ProbabilityTheory.StructuralSCM.eval`: unique endogenous evaluation solved recursively along
  `graph.Adj`, with recursion equation `eval_eq`, source reduction `eval_source`, and ancestral
  locality `eval_eq_of_eqOn_ancestorSet`.
- `ProbabilityTheory.StructuralSCM.intervene`, `ProbabilityTheory.StructuralSCM.doVertex`,
  `ProbabilityTheory.StructuralSCM.potentialResponse`, and
  `ProbabilityTheory.StructuralSCM.doVertexResponse`: mutilated submodels $\mathcal{M}_S$ and
  $\mathcal{M}_{x := a}$ via `Digraph.deleteInEdges`, effectiveness, non-descendant invariance,
  Pearl's consistency axiom (`potentialResponse_eq_eval_of_eq`, `doVertexResponse_eq_eval_of_eq`),
  and connection to `ProbabilityTheory.realizedOutcome`.
- `ProbabilityTheory.StructuralSCM.indepFun_ancestral_potentialResponse` and
  `ProbabilityTheory.StructuralSCM.indepFun_source_doVertexResponse`: exogeneity of
  counterfactual responses with respect to ancestral sets and source interventions under mutual
  exogenous independence (`iIndepFun`).
- `ProbabilityTheory.StructuralSCM.exists_nontrivial_colliderSCM`: non-degenerate three-vertex
  collider SCM witness on `Digraph.colliderDigraphFinThree` with independent `Bool` noise.

## Main declarations

- `ProbabilityTheory.StructuralSCM`, `ProbabilityTheory.StructuralSCM.eval`
- `ProbabilityTheory.StructuralSCM.intervene`, `ProbabilityTheory.StructuralSCM.doVertex`
- `ProbabilityTheory.StructuralSCM.potentialResponse`,
  `ProbabilityTheory.StructuralSCM.doVertexResponse`
- `ProbabilityTheory.StructuralSCM.potentialResponse_eq_eval_of_eq`,
  `ProbabilityTheory.StructuralSCM.eval_eq_realizedOutcome`
- `ProbabilityTheory.StructuralSCM.indepFun_ancestral_potentialResponse`,
  `ProbabilityTheory.StructuralSCM.indepFun_source_doVertexResponse`
- `ProbabilityTheory.StructuralSCM.exists_nontrivial_colliderSCM`
-/

open MeasureTheory Relation
open scoped ENNReal

namespace ProbabilityTheory

public section

/-- A Structural Causal Model (SCM) $\langle \mathbf{U}, \mathbf{V}, \mathcal{F}, \mathbb{P}
\rangle$ specified by its endogenous causal digraph `graph`, directed acyclicity `acyclic`, and
structural mechanisms `mech` assigning each node `v : V` a value in `α v` from its parents and
exogenous noise `𝒰 v`. -/
structure StructuralSCM {V : Type*} (α : V → Type*) (𝒰 : V → Type*) where
  /-- The causal directed graph on the endogenous vertex set `V`. -/
  graph : Digraph V
  /-- Acyclicity of the causal graph `graph`. -/
  acyclic : graph.IsAcyclic
  /-- Structural equations $f_v(\mathrm{pa}_v, u_v)$ determining each endogenous variable. -/
  mech : ∀ v : V, (∀ w : graph.inNeighborSet v, α w.1) → 𝒰 v → α v

namespace StructuralSCM

section Core

variable {V : Type*} {α : V → Type*} {𝒰 : V → Type*}

private lemma wellFounded_adj [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    WellFounded D.Adj := by
  have hirr : Std.Irrefl (TransGen D.Adj) := ⟨hD.not_transGen_self⟩
  have htr : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj))

/-- Unique endogenous evaluation $\mathbf{V}(u)$ satisfying `M.mech` for exogenous input `u`. -/
noncomputable def eval [Finite V] (M : StructuralSCM α 𝒰) (u : ∀ v, 𝒰 v) : ∀ v, α v :=
  (wellFounded_adj M.acyclic).fix fun v ih ↦ M.mech v (fun w ↦ ih w.1 w.2) (u v)

/-- Recursive structural equation satisfied by `M.eval u v`. -/
theorem eval_eq [Finite V] (M : StructuralSCM α 𝒰) (u : ∀ v, 𝒰 v) (v : V) :
    M.eval u v = M.mech v (fun w ↦ M.eval u w.1) (u v) :=
  WellFounded.fix_eq (wellFounded_adj M.acyclic)
    (fun w ih ↦ M.mech w (fun p ↦ ih p.1 p.2) (u w)) v

/-- At a source vertex `v`, `M.eval u v` depends solely on `u v`. -/
theorem eval_source [Finite V] (M : StructuralSCM α 𝒰) (u : ∀ v, 𝒰 v) {v : V}
    (hv : M.graph.IsSource v) :
    M.eval u v = M.mech v (fun w ↦ False.elim (hv w.1 w.2)) (u v) := by
  rw [eval_eq]
  congr 1
  funext w
  exact False.elim (hv w.1 w.2)

/-- Ancestral locality: `M.eval u v` depends only on `u` restricted to `M.graph.ancestorSet {v}`.
-/
theorem eval_eq_of_eqOn_ancestorSet [Finite V] (M : StructuralSCM α 𝒰) {u u' : ∀ v, 𝒰 v}
    {v : V} (h : ∀ w ∈ M.graph.ancestorSet {v}, u w = u' w) :
    M.eval u v = M.eval u' v := by
  induction v using (wellFounded_adj M.acyclic).induction with
  | h v ih =>
    rw [eval_eq, eval_eq, h v (M.graph.subset_ancestorSet {v} rfl)]
    congr 1
    funext w
    refine ih w.1 w.2 fun z hz ↦ h z ?_
    rcases (M.graph.mem_ancestorSet_iff.mp hz) with ⟨t, ht, hzt⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact M.graph.mem_ancestorSet_iff.mpr ⟨v, rfl, hzt.tail w.2⟩

/-- Surgical submodel $\mathcal{M}_{S := \mathrm{val}}$ replacing mechanisms on `S` by constants
and deleting all incoming edges to `S`. -/
@[expose] noncomputable def intervene (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) : StructuralSCM α 𝒰 where
  graph := M.graph.deleteInEdges S
  acyclic := M.acyclic.deleteInEdges S
  mech v p u_v := by
    classical
    exact dite (v ∈ S) (fun h ↦ val ⟨v, h⟩) fun h ↦ M.mech v (fun w ↦ p ⟨w.1, h, w.2⟩) u_v

/-- The causal graph of `M.intervene S val` is `M.graph.deleteInEdges S`. -/
@[simp, grind =] theorem intervene_graph (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) :
    (M.intervene S val).graph = M.graph.deleteInEdges S := rfl

private lemma intervene_mech_mem (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) {v : V} (hv : v ∈ S)
    (p : ∀ w : (M.intervene S val).graph.inNeighborSet v, α w.1) (u_v : 𝒰 v) :
    (M.intervene S val).mech v p u_v = val ⟨v, hv⟩ := by
  classical
  dsimp only [intervene]
  split_ifs
  rfl

private lemma intervene_mech_notMem (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) {v : V} (hv : v ∉ S)
    (p : ∀ w : (M.intervene S val).graph.inNeighborSet v, α w.1) (u_v : 𝒰 v) :
    (M.intervene S val).mech v p u_v = M.mech v (fun w ↦ p ⟨w.1, hv, w.2⟩) u_v := by
  classical
  dsimp only [intervene]
  split_ifs
  rfl

/-- Single-variable surgical submodel $\mathcal{M}_{x := a}$ for `do(x = a)`. -/
@[expose] noncomputable def doVertex (M : StructuralSCM α 𝒰) (x : V) (a : α x) :
    StructuralSCM α 𝒰 :=
  M.intervene {x} (fun w ↦ Eq.ndrec a w.2.symm)

/-- The causal graph of `M.doVertex x a` is `M.graph.deleteInEdges {x}`. -/
@[simp, grind =] theorem doVertex_graph (M : StructuralSCM α 𝒰) (x : V) (a : α x) :
    (M.doVertex x a).graph = M.graph.deleteInEdges {x} := rfl

/-- Potential response $\mathbf{V}_{S := \mathrm{val}}(u)$ evaluated in `M.intervene S val`. -/
@[expose] noncomputable def potentialResponse [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) (u : ∀ v, 𝒰 v) : ∀ v, α v :=
  (M.intervene S val).eval u

/-- Definitional equation for `StructuralSCM.potentialResponse`. -/
theorem potentialResponse_def [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) :
    M.potentialResponse S val = fun u ↦ (M.intervene S val).eval u := rfl

/-- Pointwise evaluation of `StructuralSCM.potentialResponse`. -/
@[grind =] theorem potentialResponse_apply [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) (u : ∀ v, 𝒰 v) (v : V) :
    M.potentialResponse S val u v = (M.intervene S val).eval u v := rfl

/-- Single-variable potential response $V_{x := a}(u)$ evaluated in `M.doVertex x a`. -/
@[expose] noncomputable def doVertexResponse [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x)
    (u : ∀ v, 𝒰 v) : ∀ v, α v :=
  (M.doVertex x a).eval u

/-- Definitional equation for `StructuralSCM.doVertexResponse`. -/
theorem doVertexResponse_def [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x) :
    M.doVertexResponse x a = fun u ↦ (M.doVertex x a).eval u := rfl

/-- Pointwise evaluation of `StructuralSCM.doVertexResponse`. -/
@[grind =] theorem doVertexResponse_apply [Finite V] (M : StructuralSCM α 𝒰) (x : V)
    (a : α x) (u : ∀ v, 𝒰 v) (v : V) :
    M.doVertexResponse x a u v = (M.doVertex x a).eval u v := rfl

/-- Bridge expressing `M.doVertexResponse` as a singleton `M.potentialResponse`. -/
theorem doVertexResponse_eq_potentialResponse [Finite V] (M : StructuralSCM α 𝒰) (x : V)
    (a : α x) (u : ∀ v, 𝒰 v) (v : V) :
    M.doVertexResponse x a u v =
      M.potentialResponse {x} (fun w ↦ Eq.ndrec a w.2.symm) u v := rfl

/-- Effectiveness of set interventions: intervened variables attain their assigned values. -/
@[simp] theorem potentialResponse_mem [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) (u : ∀ v, 𝒰 v) {v : V} (hv : v ∈ S) :
    M.potentialResponse S val u v = val ⟨v, hv⟩ := by
  rw [potentialResponse_apply, eval_eq, intervene_mech_mem]

/-- Effectiveness of single-variable interventions: `M.doVertexResponse x a u x = a`. -/
@[simp] theorem doVertexResponse_self [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x)
    (u : ∀ v, 𝒰 v) :
    M.doVertexResponse x a u x = a := by
  rw [doVertexResponse_eq_potentialResponse,
    potentialResponse_mem M {x} _ u (Set.mem_singleton x)]

/-- **Consistency (Pearl's Axiom 1, Composition)** for subset interventions: if `M.eval u`
already agrees with `val` on `S`, then intervening on `S := val` leaves every variable unchanged.
-/
theorem potentialResponse_eq_eval_of_eq [Finite V] (M : StructuralSCM α 𝒰) (S : Set V)
    (val : ∀ v : S, α v.1) (u : ∀ v, 𝒰 v) (h : ∀ v : S, M.eval u v.1 = val v) (v : V) :
    M.potentialResponse S val u v = M.eval u v := by
  induction v using (wellFounded_adj (M.intervene S val).acyclic).induction with
  | h v ih =>
    by_cases hv : v ∈ S
    · rw [potentialResponse_mem M S val u hv, (h ⟨v, hv⟩).symm]
    · rw [potentialResponse_apply, eval_eq, intervene_mech_notMem M S val hv, M.eval_eq u v]
      congr 1
      funext w
      exact ih w.1 ⟨hv, w.2⟩

/-- **Consistency** for single-variable interventions: if `M.eval u x = a`, then
`M.doVertexResponse x a u v = M.eval u v` for every `v : V`. -/
theorem doVertexResponse_eq_eval_of_eq [Finite V] (M : StructuralSCM α 𝒰) (x : V) (a : α x)
    (u : ∀ v, 𝒰 v) (h : M.eval u x = a) (v : V) :
    M.doVertexResponse x a u v = M.eval u v := by
  refine M.potentialResponse_eq_eval_of_eq {x} (fun w ↦ Eq.ndrec a w.2.symm) u ?_ v
  rintro ⟨w, hw⟩
  rw [Set.mem_singleton_iff] at hw
  subst hw
  exact h

/-- Compatibility of Pearl's SCM intervention semantics with Neyman–Rubin `realizedOutcome` for
binary treatments encoded by `e : α x ≃ Bool`. -/
theorem eval_eq_realizedOutcome [Finite V] (M : StructuralSCM α 𝒰) (x : V) (e : α x ≃ Bool)
    (u : ∀ v, 𝒰 v) (v : V) :
    M.eval u v = realizedOutcome (fun u' ↦ e (M.eval u' x))
      (fun b u' ↦ M.doVertexResponse x (e.symm b) u' v) u := by
  rw [realizedOutcome_apply, e.symm_apply_apply]
  exact (M.doVertexResponse_eq_eval_of_eq x (M.eval u x) u rfl v).symm

/-- Non-descendant invariance: intervening on `S` leaves every variable `v` whose ancestral hull is
disjoint from `S` invariant. -/
theorem potentialResponse_eq_eval_of_disjoint_ancestorSet [Finite V] (M : StructuralSCM α 𝒰)
    (S : Set V) (val : ∀ v : S, α v.1) (u : ∀ v, 𝒰 v) {v : V}
    (hdisj : Disjoint S (M.graph.ancestorSet {v})) :
    M.potentialResponse S val u v = M.eval u v := by
  induction v using (wellFounded_adj (M.intervene S val).acyclic).induction with
  | h v ih =>
    have hv : v ∉ S := Set.disjoint_right.mp hdisj (M.graph.subset_ancestorSet {v} rfl)
    rw [potentialResponse_apply, eval_eq, intervene_mech_notMem M S val hv, M.eval_eq u v]
    congr 1
    funext w
    refine ih w.1 ⟨hv, w.2⟩ (hdisj.mono_right fun z hz ↦ ?_)
    rcases M.graph.mem_ancestorSet_iff.mp hz with ⟨t, ht, hzt⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact M.graph.mem_ancestorSet_iff.mpr ⟨v, rfl, hzt.tail w.2⟩

/-- Non-descendant invariance for single-variable interventions. -/
theorem doVertexResponse_eq_eval_of_notMem_ancestorSet [Finite V] (M : StructuralSCM α 𝒰)
    (x : V) (a : α x) (u : ∀ v, 𝒰 v) {v : V} (hx : x ∉ M.graph.ancestorSet {v}) :
    M.doVertexResponse x a u v = M.eval u v :=
  M.potentialResponse_eq_eval_of_disjoint_ancestorSet {x} (fun w ↦ Eq.ndrec a w.2.symm) u
    (Set.disjoint_singleton_left.mpr hx)

end Core

section Stochastic

private lemma potentialResponse_eq_of_eqOn_compl {V : Type*} {α : V → Type*} {𝒰 : V → Type*}
    [Finite V] (M : StructuralSCM α 𝒰) (S : Set V) (val : ∀ v : S, α v.1)
    {u u' : ∀ v, 𝒰 v} (h : ∀ w : (Sᶜ : Set V), u w.1 = u' w.1) (v : V) :
    M.potentialResponse S val u v = M.potentialResponse S val u' v := by
  induction v using (wellFounded_adj (M.intervene S val).acyclic).induction with
  | h v ih =>
    by_cases hv : v ∈ S
    · rw [potentialResponse_mem M S val u hv, potentialResponse_mem M S val u' hv]
    · rw [potentialResponse_apply, eval_eq, intervene_mech_notMem M S val hv,
        potentialResponse_apply, eval_eq, intervene_mech_notMem M S val hv, h ⟨v, hv⟩]
      congr 1
      funext w
      exact ih w.1 ⟨hv, w.2⟩

private noncomputable def patchExogenous {V : Type*} {𝒰 : V → Type*} (S : Set V)
    (u₀ : ∀ v, 𝒰 v) (uCompl : ∀ w : (Sᶜ : Set V), 𝒰 w.1) (v : V) : 𝒰 v := by
  classical
  exact dite (v ∈ S) (fun _ ↦ u₀ v) (fun hv ↦ uCompl ⟨v, hv⟩)

private lemma patchExogenous_eqOn_compl {V : Type*} {𝒰 : V → Type*} (S : Set V)
    (u₀ u : ∀ v, 𝒰 v) (w : (Sᶜ : Set V)) :
    patchExogenous S u₀ (fun z : (Sᶜ : Set V) ↦ u z.1) w.1 = u w.1 := by
  classical
  dsimp only [patchExogenous]
  split_ifs with h
  · exact (w.2 h).elim
  · rfl

private noncomputable def extendAncestral {V : Type*} {𝒰 : V → Type*} (A : Set V)
    (u₀ : ∀ v, 𝒰 v) (uA : ∀ w : A, 𝒰 w.1) (v : V) : 𝒰 v := by
  classical
  exact dite (v ∈ A) (fun hv ↦ uA ⟨v, hv⟩) (fun _ ↦ u₀ v)

private lemma extendAncestral_eqOn {V : Type*} {𝒰 : V → Type*} (A : Set V)
    (u₀ u : ∀ v, 𝒰 v) (w : A) :
    extendAncestral A u₀ (fun z : A ↦ u z.1) w.1 = u w.1 := by
  classical
  dsimp only [extendAncestral]
  split_ifs with h
  · rfl
  · exact (h w.2).elim

private lemma isAncestralSet_singleton_of_isSource {V : Type*} {D : Digraph V} {x : V}
    (hx : D.IsSource x) : D.IsAncestralSet {x} := by
  intro u v huv hv
  rw [Set.mem_singleton_iff] at hv
  subst hv
  exact False.elim (hx u huv)

/-- **Causal exogeneity of counterfactuals relative to an ancestral intervention set**: if
`A : Set V` is `M.graph`-ancestral, exogenous random variables `U : ∀ v, Ω → 𝒰 v` are mutually
independent (`iIndepFun U P`), and structural mechanisms are measurable, then the realized
ancestral block `ω ↦ (M.eval (fun v ↦ U v ω) a.1)_{a ∈ A}` is jointly independent of the family
of intervened potential responses `ω ↦ (M.potentialResponse A (vals i) (fun v ↦ U v ω))_i`. -/
theorem indepFun_ancestral_potentialResponse {V Ω ι : Type*} [Finite V]
    {α : V → Type*} {𝒰 : V → Type*} [MeasurableSpace Ω] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSpace (𝒰 v)] (M : StructuralSCM α 𝒰) (A : Set V)
    (hA : M.graph.IsAncestralSet A) (vals : ι → ∀ a : A, α a.1)
    (P : Measure Ω) (U : ∀ v, Ω → 𝒰 v) (hU_meas : ∀ v, Measurable (U v))
    (hU_indep : iIndepFun U P)
    (hmech_meas : ∀ v : V, Measurable
      (fun p : (∀ w : M.graph.inNeighborSet v, α w.1) × 𝒰 v ↦ M.mech v p.1 p.2))
    (u₀ : ∀ v, 𝒰 v) :
    let _ : MeasurableSpace (∀ a : A, α a.1) := MeasurableSpace.pi
    let _ : MeasurableSpace (ι → ∀ v, α v) := MeasurableSpace.pi
    IndepFun (fun ω (a : A) ↦ M.eval (fun v ↦ U v ω) a.1)
      (fun ω i v ↦ M.potentialResponse A (vals i) (fun w ↦ U w ω) v) P := by
  have hindep := hU_indep.indepFun_set A Aᶜ disjoint_compl_right hU_meas
  let φ : (∀ a : A, 𝒰 a.1) → (∀ a : A, α a.1) :=
    fun uA a ↦ M.eval (extendAncestral A u₀ uA) a.1
  let ψ : (∀ w : (Aᶜ : Set V), 𝒰 w.1) → (ι → ∀ v, α v) :=
    fun uC i v ↦ M.potentialResponse A (vals i) (patchExogenous A u₀ uC) v
  have hφ_meas : Measurable φ := by
    refine measurable_pi_iff.mpr fun a ↦ ?_
    have hex_meas : ∀ v, Measurable (fun uA : ∀ w : A, 𝒰 w.1 ↦ extendAncestral A u₀ uA v) := by
      intro v
      classical
      by_cases hv : v ∈ A
      · have heq : (fun uA : ∀ w : A, 𝒰 w.1 ↦ extendAncestral A u₀ uA v) =
            fun uA ↦ uA ⟨v, hv⟩ := by
          funext uA
          dsimp only [extendAncestral]
          split_ifs
          rfl
        rw [heq]
        exact measurable_pi_apply (⟨v, hv⟩ : A)
      · have heq : (fun uA : ∀ w : A, 𝒰 w.1 ↦ extendAncestral A u₀ uA v) = fun _ ↦ u₀ v := by
          funext uA
          dsimp only [extendAncestral]
          split_ifs
          rfl
        rw [heq]
        exact measurable_const
    have heval_meas : ∀ v, Measurable (fun uA : ∀ w : A, 𝒰 w.1 ↦
        M.eval (extendAncestral A u₀ uA) v) := by
      intro v
      induction v using (wellFounded_adj M.acyclic).induction with
      | h v ih =>
        have hfun : (fun uA ↦ M.eval (extendAncestral A u₀ uA) v) =
            fun uA ↦ M.mech v (fun w ↦ M.eval (extendAncestral A u₀ uA) w.1)
              (extendAncestral A u₀ uA v) := by
          funext uA; exact M.eval_eq _ v
        rw [hfun]
        exact (hmech_meas v).comp
          ((measurable_pi_iff.mpr fun w ↦ ih w.1 w.2).prodMk (hex_meas v))
    exact heval_meas a.1
  have hψ_meas : Measurable ψ := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun v ↦ ?_
    have hpc_meas : ∀ w, Measurable (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.1 ↦
        patchExogenous A u₀ uC w) := by
      intro w
      classical
      by_cases hw : w ∈ A
      · have heq : (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.1 ↦ patchExogenous A u₀ uC w) =
            fun _ ↦ u₀ w := by
          funext uC
          dsimp only [patchExogenous]
          split_ifs
          rfl
        rw [heq]
        exact measurable_const
      · have heq : (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.1 ↦ patchExogenous A u₀ uC w) =
            fun uC ↦ uC ⟨w, hw⟩ := by
          funext uC
          dsimp only [patchExogenous]
          split_ifs
          rfl
        rw [heq]
        exact measurable_pi_apply (⟨w, hw⟩ : (Aᶜ : Set V))
    induction v using (wellFounded_adj (M.intervene A (vals i)).acyclic).induction with
    | h v ih =>
      by_cases hv : v ∈ A
      · have hconst : (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.1 ↦
            M.potentialResponse A (vals i) (patchExogenous A u₀ uC) v) =
            fun _ ↦ vals i ⟨v, hv⟩ := by
          funext uC; exact potentialResponse_mem M A (vals i) _ hv
        rw [hconst]
        exact measurable_const
      · have hfun : (fun uC : ∀ z : (Aᶜ : Set V), 𝒰 z.1 ↦
            M.potentialResponse A (vals i) (patchExogenous A u₀ uC) v) =
            fun uC ↦ M.mech v
              (fun w ↦ M.potentialResponse A (vals i) (patchExogenous A u₀ uC) w.1)
              (patchExogenous A u₀ uC v) := by
          funext uC
          rw [potentialResponse_apply, eval_eq, intervene_mech_notMem M A (vals i) hv]
          rfl
        rw [hfun]
        exact (hmech_meas v).comp
          ((measurable_pi_iff.mpr fun w ↦ ih w.1 ⟨hv, w.2⟩).prodMk (hpc_meas v))
  have hcomp := hindep.comp hφ_meas hψ_meas
  have heqL : (fun ω (a : A) ↦ M.eval (fun v ↦ U v ω) a.1) =
      φ ∘ fun ω (a : A) ↦ U a.1 ω := by
    funext ω a
    refine (eval_eq_of_eqOn_ancestorSet (M := M) (v := a.1) fun w hw ↦ ?_)
    have hsub : ∀ z : A, extendAncestral A u₀ (fun z' : A ↦ U z'.1 ω) z.1 = U z.1 ω :=
      extendAncestral_eqOn A u₀ (fun v ↦ U v ω)
    rcases M.graph.mem_ancestorSet_iff.mp hw with ⟨t, ht, hwt⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact (hsub ⟨w, hA.mem_of_reflTransGen hwt a.2⟩).symm
  have heqR : (fun ω i v ↦ M.potentialResponse A (vals i) (fun w ↦ U w ω) v) =
      ψ ∘ fun ω (z : (Aᶜ : Set V)) ↦ U z.1 ω := by
    funext ω i v
    exact potentialResponse_eq_of_eqOn_compl M A (vals i) (fun z ↦
      (patchExogenous_eqOn_compl A u₀ (fun w ↦ U w ω) z).symm) v
  rw [heqL, heqR]
  exact hcomp

/-- **Source exogeneity** in an SCM: if `x : V` is a source in `M.graph` and exogenous variables
`U` are mutually independent (`iIndepFun U P`), then the realized treatment `M.eval U x` is
independent of any indexed tuple of intervened counterfactual responses `M.doVertexResponse x
(as i) U (vs i)`. -/
theorem indepFun_source_doVertexResponse {V Ω ι : Type*} [Finite V]
    {α : V → Type*} {𝒰 : V → Type*} [MeasurableSpace Ω] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSpace (𝒰 v)] (M : StructuralSCM α 𝒰) (x : V) (hx : M.graph.IsSource x)
    (as : ι → α x) (vs : ι → V) (P : Measure Ω) (U : ∀ v, Ω → 𝒰 v)
    (hU_meas : ∀ v, Measurable (U v)) (hU_indep : iIndepFun U P)
    (hmech_meas : ∀ v : V, Measurable
      (fun p : (∀ w : M.graph.inNeighborSet v, α w.1) × 𝒰 v ↦ M.mech v p.1 p.2))
    (u₀ : ∀ v, 𝒰 v) :
    let _ : MeasurableSpace (∀ i : ι, α (vs i)) := MeasurableSpace.pi
    IndepFun (fun ω ↦ M.eval (fun v ↦ U v ω) x)
      (fun ω i ↦ M.doVertexResponse x (as i) (fun w ↦ U w ω) (vs i)) P := by
  have hanc := M.indepFun_ancestral_potentialResponse {x}
    (isAncestralSet_singleton_of_isSource hx)
    (fun i (w : ({x} : Set V)) ↦ Eq.ndrec (as i) w.2.symm) P U hU_meas hU_indep hmech_meas u₀
  have hf_meas : Measurable (fun f : (∀ a : ({x} : Set V), α a.1) ↦ f ⟨x, Set.mem_singleton x⟩) :=
    measurable_pi_apply (⟨x, Set.mem_singleton x⟩ : ({x} : Set V))
  have hg_meas : Measurable (fun (g : ι → ∀ v, α v) (i : ι) ↦ g i (vs i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (vs i)).comp (measurable_pi_apply i)
  exact hanc.comp hf_meas hg_meas

end Stochastic

section Witness

private def colliderSCM : StructuralSCM (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 3 ↦ Bool) where
  graph := Digraph.colliderDigraphFinThree
  acyclic := Digraph.isAcyclic_colliderDigraphFinThree
  mech v p u :=
    if h : v = 1 then
      xor (p ⟨0, (Digraph.mem_inNeighborSet_iff.trans
          (Digraph.colliderDigraphFinThree_adj 0 v)).mpr (Or.inl ⟨rfl, h⟩)⟩)
        (xor (p ⟨2, (Digraph.mem_inNeighborSet_iff.trans
          (Digraph.colliderDigraphFinThree_adj 2 v)).mpr (Or.inr ⟨rfl, h⟩)⟩) u)
    else u

private lemma colliderSCM_eval_zero (u : Fin 3 → Bool) :
    colliderSCM.eval u 0 = u 0 := by
  rw [StructuralSCM.eval_eq]; simp [colliderSCM]

private lemma colliderSCM_eval_two (u : Fin 3 → Bool) :
    colliderSCM.eval u 2 = u 2 := by
  rw [StructuralSCM.eval_eq]; simp [colliderSCM]

private lemma colliderSCM_doVertexResponse_one (b : Bool) (u : Fin 3 → Bool) :
    colliderSCM.doVertexResponse 0 b u 1 = xor b (xor (u 2) (u 1)) := by
  have h2 : colliderSCM.doVertexResponse 0 b u 2 = u 2 := by
    refine (StructuralSCM.doVertexResponse_eq_eval_of_notMem_ancestorSet colliderSCM 0 b u
      (v := 2) ?_).trans (colliderSCM_eval_two u)
    intro hmem
    rcases Digraph.colliderDigraphFinThree.mem_ancestorSet_iff.mp hmem with ⟨t, ht, h0t⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    cases h0t with
    | tail _ hadj => simp at hadj
  rw [StructuralSCM.doVertexResponse_apply, StructuralSCM.eval_eq]
  dsimp only [StructuralSCM.doVertex]
  rw [StructuralSCM.intervene_mech_notMem _ _ _ (by simp)]
  change (if h : (1 : Fin 3) = 1 then
      xor (colliderSCM.doVertexResponse 0 b u 0)
        (xor (colliderSCM.doVertexResponse 0 b u 2) (u 1))
    else u 1) = _
  split_ifs with h1
  · rw [StructuralSCM.doVertexResponse_self, h2]
  · exact (h1 rfl).elim

/-- Non-degenerate three-vertex collider SCM witness on `Digraph.colliderDigraphFinThree`
(`0 → 1 ← 2`) with independent `Bool` noise: `0` and `2` are sources, consistency holds with
`realizedOutcome`, the potential outcome depends nontrivially on both `0` and `2`, and source
exogeneity yields `IndepFun X (fun ω b ↦ Z_b ω)`. -/
theorem exists_nontrivial_colliderSCM :
    ∃ (M : StructuralSCM (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 3 ↦ Bool))
      (P : Measure (Fin 3 → Bool)),
      IsProbabilityMeasure P ∧ M.graph = Digraph.colliderDigraphFinThree ∧
      M.graph.IsSource 0 ∧ M.graph.IsSource 2 ∧ ¬ M.graph.IsSource 1 ∧
      (∀ u, M.eval u 1 = realizedOutcome (fun u' ↦ M.eval u' 0)
        (fun b u' ↦ M.doVertexResponse 0 b u' 1) u) ∧
      (∃ u, M.doVertexResponse 0 false u 1 ≠ M.doVertexResponse 0 true u 1) ∧
      IndepFun (fun u ↦ M.eval u 0)
        (fun u (b : Bool) ↦ M.doVertexResponse 0 b u 1) P := by
  let μ0 : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure μ0 := ⟨by
    simp only [μ0, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  let P : Measure (Fin 3 → Bool) := Measure.pi (fun _ ↦ μ0)
  have hU_indep : iIndepFun (fun i (u : Fin 3 → Bool) ↦ u i) P :=
    iIndepFun_pi (μ := fun _ ↦ μ0) (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hind := colliderSCM.indepFun_source_doVertexResponse (0 : Fin 3)
    (fun u hu ↦ by simp [colliderSCM] at hu)
    (fun b : Bool ↦ b) (fun _ : Bool ↦ (1 : Fin 3)) P
    (fun i u ↦ u i) (fun i ↦ measurable_pi_apply i) hU_indep
    (fun v ↦ Measurable.of_discrete) (fun _ ↦ false)
  refine ⟨colliderSCM, P, inferInstance, rfl,
    fun u hu ↦ by simp [colliderSCM] at hu,
    fun u hu ↦ by simp [colliderSCM] at hu,
    fun h1 ↦ by simpa [colliderSCM] using h1 0,
    fun u ↦ colliderSCM.eval_eq_realizedOutcome 0 (Equiv.refl Bool) u 1,
    ⟨fun _ ↦ false, by
      rw [colliderSCM_doVertexResponse_one false, colliderSCM_doVertexResponse_one true]
      decide⟩,
    hind⟩

end Witness

end StructuralSCM

end

end ProbabilityTheory
