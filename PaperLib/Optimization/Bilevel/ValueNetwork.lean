module

public import PaperLib.Optimization.Bilevel.Hypograph
public import PaperLib.Optimization.Bilevel.LayeredDAG
public import TauCeti.Analysis.Convex.Recession.Basic

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Layered Value-Function Networks, Flow-Polytope Duality, and Network Tilting

Theory of layered value-function networks (`ValueNetwork`) encoding the
graph of a real-valued function over a binary domain $D \subseteq \mathbb{R}^\iota$: flow-polytope
characterizations of $\mathrm{conv}(\mathrm{gph}_D(f))$ and $\mathrm{conv}(\mathrm{hyp}_D(f))$,
LP-duality optimality-cut polyhedron $P(\mathcal{D})$, Farkas feasibility-cut dual cone
$Q(\mathcal{D})$, positive-slice and recession-cone duality (`Set.recessionCone`), and
longest-path formulas for slice maxima and tilting quantities.

## Main declarations

- `ValueNetwork`, `flowLeaderVec`, `flowValue`, `pathLeaderVec`, `pathValue`, `EncodesGraph`,
  `HasUniqueCoordArc`, `mem_convexHull_binaryGraph_iff_exists_unitFlow`,
  `mem_convexHull_binaryHypograph_iff_exists_unitFlow`.
- `IsOptDual`, `exists_isOptDual`, `optDual_weak_duality`, `IsFeasDual`, `feasDual_weak_duality`,
  `isFeasDual_pos_iff_isOptDual`, `isFeasDual_zero_iff_mem_recessionCone`,
  `exists_unitFlow_iff_forall_isFeasDual`, `exists_unitFlow_iff_forall_isOptDual`,
  `mem_convexHull_binaryHypograph_iff_forall_isOptDual`,
  `mem_convexHull_binaryHypograph_iff_forall_isFeasDual`, `isOptDual_isHypographCut`,
  `isFeasDual_isHypographCut`.
- `paramArcLen`, `walkLength_paramArcLen_eq`, `sSup_slice_eq_sSup_arcMaxPathLength`,
  `sSup_slice_eq_add_sSup_potentials`, `exists_fin1_valueNetwork_witness`.
-/

@[expose] public section

namespace Optimization.Bilevel

open Matrix

/-! ### Layered Value-Function Network Structure and Evaluation Maps -/

/-- A layered value-function network on `dag` with leader/follower arc partition `isLeader`,
binary coordinate labels `arcVal`, coordinate indices `arcIdx`, and arc lengths `arcLen`
supported on follower arcs. -/
@[ext]
structure ValueNetwork {V : Type*} (Hom : V → V → Type*) (ι : Type*) where
  /-- The underlying layered directed acyclic multigraph. -/
  dag : LayeredDAG Hom
  /-- Partition indicator: `true` on leader arcs $A_L$, `false` on follower arcs $A_F$. -/
  isLeader : Arc Hom → Bool
  /-- Binary coordinate value $\nu_a \in \{0, 1\}$ carried by each leader arc. -/
  arcVal : Arc Hom → ℝ
  /-- Coordinate index $\mathrm{idx}(a) \in \iota$ associated with each leader arc. -/
  arcIdx : Arc Hom → ι
  /-- Arc length $l_a \in \mathbb{R}$, vanishing on all leader arcs. -/
  arcLen : Arc Hom → ℝ
  /-- Every leader arc has zero arc length. -/
  leaderLen_zero : ∀ a, isLeader a = true → arcLen a = 0
  /-- Every leader arc carries a binary coordinate label in `{0, 1}`. -/
  leaderVal_isBinary : ∀ a, isLeader a = true → Optimization.IsBinary (arcVal a)

namespace ValueNetwork

section BasicEval
variable {V : Type*} {Hom : V → V → Type*} {ι : Type*}
/-- Value of a `root`–`sink` walk `p` measured by `N.arcLen`. -/
def pathValue (N : ValueNetwork Hom ι) (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) : ℝ :=
  walkLength N.arcLen p

lemma pathValue_def (N : ValueNetwork Hom ι) (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) :
    N.pathValue p = walkLength N.arcLen p := rfl

@[simp, grind =] lemma pathValue_eq_walkLength (N : ValueNetwork Hom ι)
    (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) : N.pathValue p = walkLength N.arcLen p := rfl

/-- Predicate asserting that every `root`–`sink` walk traverses a unique leader arc per `j : ι`. -/
def HasUniqueCoordArc (N : ValueNetwork Hom ι) : Prop :=
  ∀ (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) (j : ι),
    ∃! a : Arc Hom, a ∈ p.arrows ∧ N.isLeader a = true ∧ N.arcIdx a = j

lemma hasUniqueCoordArc_def (N : ValueNetwork Hom ι) :
    N.HasUniqueCoordArc = (∀ (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) (j : ι),
      ∃! a : Arc Hom, a ∈ p.arrows ∧ N.isLeader a = true ∧ N.arcIdx a = j) := rfl

@[simp, grind =] lemma hasUniqueCoordArc_iff (N : ValueNetwork Hom ι) :
    N.HasUniqueCoordArc ↔ ∀ (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) (j : ι),
      ∃! a : Arc Hom, a ∈ p.arrows ∧ N.isLeader a = true ∧ N.arcIdx a = j := Iff.rfl
end BasicEval

section FlowEval
variable {V : Type*} {Hom : V → V → Type*} {ι : Type*} [Fintype V] [∀ u v, Fintype (Hom u v)]
/-- Scalar value `N.arcLen ⬝ᵥ w` evaluated by an arc flow `w`. -/
def flowValue (N : ValueNetwork Hom ι) (w : Arc Hom → ℝ) : ℝ := N.arcLen ⬝ᵥ w

lemma flowValue_def (N : ValueNetwork Hom ι) (w : Arc Hom → ℝ) :
    N.flowValue w = N.arcLen ⬝ᵥ w := rfl

@[simp, grind =] lemma flowValue_apply (N : ValueNetwork Hom ι) (w : Arc Hom → ℝ) :
    N.flowValue w = N.arcLen ⬝ᵥ w := rfl

/-- Evaluating `flowValue` on the indicator of a `root`–`sink` walk recovers `pathValue`. -/
theorem flowValue_walkIndicator [DecidableEq V] [∀ u v, DecidableEq (Hom u v)]
    (N : ValueNetwork Hom ι) (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) :
    N.flowValue (walkIndicator p) = N.pathValue p :=
  dotProduct_walkIndicator_eq_walkLength N.arcLen (N.dag.nodup_arrows_of_arrowWalk p)
section LeaderEval
variable [DecidableEq ι]
/-- Leader vector encoded by an arc flow `w` via weighted summation over leader arcs. -/
def flowLeaderVec (N : ValueNetwork Hom ι) (w : Arc Hom → ℝ) (j : ι) : ℝ :=
  ∑ a : Arc Hom, if N.isLeader a = true ∧ N.arcIdx a = j then N.arcVal a * w a else 0

lemma flowLeaderVec_def (N : ValueNetwork Hom ι) (w : Arc Hom → ℝ) (j : ι) :
    N.flowLeaderVec w j =
      ∑ a : Arc Hom, if N.isLeader a = true ∧ N.arcIdx a = j then N.arcVal a * w a else 0 := rfl

@[simp, grind =] lemma flowLeaderVec_apply (N : ValueNetwork Hom ι) (w : Arc Hom → ℝ) (j : ι) :
    N.flowLeaderVec w j =
      ∑ a : Arc Hom, if N.isLeader a = true ∧ N.arcIdx a = j then N.arcVal a * w a else 0 := rfl

@[simp] lemma flowLeaderVec_zero (N : ValueNetwork Hom ι) : N.flowLeaderVec 0 = 0 := by ext j; simp

@[simp] lemma flowLeaderVec_add (N : ValueNetwork Hom ι) (w₁ w₂ : Arc Hom → ℝ) :
    N.flowLeaderVec (w₁ + w₂) = N.flowLeaderVec w₁ + N.flowLeaderVec w₂ := by
  ext j; simp only [flowLeaderVec_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring

@[simp] lemma flowLeaderVec_smul (N : ValueNetwork Hom ι) (c : ℝ) (w : Arc Hom → ℝ) :
    N.flowLeaderVec (c • w) = c • N.flowLeaderVec w := by
  ext j; simp only [flowLeaderVec_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
end LeaderEval
section PathEval
variable [DecidableEq V] [∀ u v, DecidableEq (Hom u v)] [DecidableEq ι]
/-- Leader vector encoded by a `root`–`sink` walk `p`. -/
def pathLeaderVec (N : ValueNetwork Hom ι)
    (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) : ι → ℝ := N.flowLeaderVec (walkIndicator p)

lemma pathLeaderVec_def (N : ValueNetwork Hom ι)
    (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) :
    N.pathLeaderVec p = N.flowLeaderVec (walkIndicator p) := rfl

@[simp, grind =] lemma pathLeaderVec_apply (N : ValueNetwork Hom ι)
    (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) (j : ι) :
    N.pathLeaderVec p j = N.flowLeaderVec (walkIndicator p) j := rfl

/-- Predicate asserting that the `root`–`sink` paths of `N` encode the exact graph of `f` on `D`. -/
def EncodesGraph (N : ValueNetwork Hom ι) (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) : Prop :=
  (∀ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
      N.pathLeaderVec p ∈ D ∧ N.pathValue p = f (N.pathLeaderVec p)) ∧
    (∀ x ∈ D, ∃ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
      N.pathLeaderVec p = x ∧ N.pathValue p = f x)

lemma encodesGraph_def (N : ValueNetwork Hom ι) (D : Set (ι → ℝ)) (f : (ι → ℝ) → ℝ) :
    N.EncodesGraph D f = ((∀ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
        N.pathLeaderVec p ∈ D ∧ N.pathValue p = f (N.pathLeaderVec p)) ∧
      (∀ x ∈ D, ∃ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
        N.pathLeaderVec p = x ∧ N.pathValue p = f x)) := rfl

@[simp, grind =] lemma encodesGraph_iff (N : ValueNetwork Hom ι) (D : Set (ι → ℝ))
    (f : (ι → ℝ) → ℝ) :
    N.EncodesGraph D f ↔ (∀ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
        N.pathLeaderVec p ∈ D ∧ N.pathValue p = f (N.pathLeaderVec p)) ∧
      (∀ x ∈ D, ∃ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
        N.pathLeaderVec p = x ∧ N.pathValue p = f x) := Iff.rfl

/-- Under `HasUniqueCoordArc`, the `j`-th entry of `N.pathLeaderVec p` equals `N.arcVal a` for
any leader arc `a` on `p` with coordinate `j`. -/
theorem pathLeaderVec_eq_arcVal_of_mem (N : ValueNetwork Hom ι) (huniq : N.HasUniqueCoordArc)
    {p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink} {j : ι} {a : Arc Hom}
    (ha : a ∈ p.arrows) (hL : N.isLeader a = true) (hidx : N.arcIdx a = j) :
    N.pathLeaderVec p j = N.arcVal a := by
  obtain ⟨a₀, _, hsole⟩ := huniq p j
  have ha_eq : a = a₀ := hsole a ⟨ha, hL, hidx⟩
  rw [pathLeaderVec_apply, flowLeaderVec_def, Finset.sum_eq_single a]
  · simp [hL, hidx, ha]
  · intro b _ hba
    by_cases hb : b ∈ p.arrows
    · by_cases hcond : N.isLeader b = true ∧ N.arcIdx b = j
      · exact absurd ((hsole b ⟨hb, hcond.1, hcond.2⟩).trans ha_eq.symm) hba
      · simp [hcond]
    · simp [walkIndicator_apply, hb]
  · intro hnot; exact absurd (Finset.mem_univ a) hnot

/-- Under `HasUniqueCoordArc`, `N.pathLeaderVec p j = θ` iff `p` traverses a leader arc with
coordinate `j` and value `θ`. -/
theorem pathLeaderVec_eq_iff_exists_arc (N : ValueNetwork Hom ι) (huniq : N.HasUniqueCoordArc)
    {p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink} {j : ι} {θ : ℝ} :
    N.pathLeaderVec p j = θ ↔
      ∃ a : Arc Hom, a ∈ p.arrows ∧ N.isLeader a = true ∧ N.arcIdx a = j ∧ N.arcVal a = θ := by
  refine ⟨fun hpj ↦ ?_, fun ⟨a, ha, hL, hidx, hval⟩ ↦
    (N.pathLeaderVec_eq_arcVal_of_mem huniq ha hL hidx).trans hval⟩
  obtain ⟨a, ⟨ha, hL, hidx⟩, _⟩ := huniq p j
  exact ⟨a, ha, hL, hidx, (N.pathLeaderVec_eq_arcVal_of_mem huniq ha hL hidx).symm.trans hpj⟩

/-! ### Flow-Polytope Characterization of the Graph and Hypograph Convex Hulls -/

private def evalLinear (N : ValueNetwork Hom ι) : (Arc Hom → ℝ) →ₗ[ℝ] (ι → ℝ) × ℝ where
  toFun w := (N.flowLeaderVec w, N.flowValue w)
  map_add' w₁ w₂ := Prod.ext (N.flowLeaderVec_add w₁ w₂) (by simp [dotProduct_add])
  map_smul' c w := Prod.ext (N.flowLeaderVec_smul c w) (by simp [dotProduct_smul])

/-- **Flow-polytope characterization of `conv(gph_D(f))`**: `(x, z)` lies in the convex hull of
the graph of `f` on `D` iff it is `(flowLeaderVec w, flowValue w)` for a unit `root`–`sink` flow. -/
theorem mem_convexHull_binaryGraph_iff_exists_unitFlow
    (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hEnc : N.EncodesGraph D f) {x : ι → ℝ} {z : ℝ} :
    (x, z) ∈ convexHull ℝ (binaryGraph D (fun u ↦ (f u : EReal))) ↔
      ∃ w : Arc Hom → ℝ, N.dag.IsUnitFlow w ∧ N.flowLeaderVec w = x ∧ N.flowValue w = z := by
  let S : Set (Arc Hom → ℝ) :=
    {v | ∃ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink, v = walkIndicator p}
  have himg : N.evalLinear '' S = binaryGraph D (fun u ↦ (f u : EReal)) := by
    ext ⟨u, r⟩
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, mem_binaryGraph_iff, EReal.coe_eq_coe_iff]
    constructor
    · rintro ⟨w, ⟨p, rfl⟩, hT⟩
      have hu : N.pathLeaderVec p = u := congrArg Prod.fst hT
      have hr : N.pathValue p = r := (N.flowValue_walkIndicator p).symm.trans (congrArg Prod.snd hT)
      obtain ⟨hpD, hpf⟩ := hEnc.1 p
      exact ⟨hu ▸ hpD, by rw [← hr, hpf, hu]⟩
    · rintro ⟨huD, rfl⟩
      obtain ⟨p, hp1, hp2⟩ := hEnc.2 u huD
      exact ⟨walkIndicator p, ⟨p, rfl⟩, Prod.ext hp1 ((N.flowValue_walkIndicator p).trans hp2)⟩
  rw [← himg, ← N.evalLinear.image_convexHull S,
    ← N.dag.setOf_isUnitFlow_eq_convexHull_walkIndicator]
  simp only [Set.mem_image, Set.mem_ofPred_eq, evalLinear, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk.injEq]

/-- **Flow-polytope characterization of `conv(hyp_D(f))`**: `(x, z)` lies in the convex hull of
the hypograph of `f` on `D` iff some unit `root`–`sink` flow `w` has `flowLeaderVec w = x` and
`z ≤ flowValue w`. -/
theorem mem_convexHull_binaryHypograph_iff_exists_unitFlow
    (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hEnc : N.EncodesGraph D f) {x : ι → ℝ} {z : ℝ} :
    (x, z) ∈ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) ↔
      ∃ w : Arc Hom → ℝ, N.dag.IsUnitFlow w ∧ N.flowLeaderVec w = x ∧ z ≤ N.flowValue w := by
  rw [convexHull_binaryHypograph_eq_graph_sub_nonneg]
  refine ⟨fun ⟨z₀, hz₀, hle⟩ ↦ ?_, fun ⟨w, hw, hx, hle⟩ ↦ ⟨N.flowValue w,
    (N.mem_convexHull_binaryGraph_iff_exists_unitFlow hEnc).mpr ⟨w, hw, hx, rfl⟩, hle⟩⟩
  obtain ⟨w, hw, hx, hz⟩ := (N.mem_convexHull_binaryGraph_iff_exists_unitFlow hEnc).mp hz₀
  exact ⟨w, hw, hx, hz ▸ hle⟩
end PathEval
end FlowEval

/-! ### Optimality-Cut Dual Polyhedron, Feasibility-Cut Dual Cone, and Recession Duality -/

section DualDefinitions
variable {V : Type*} {Hom : V → V → Type*} {ι : Type*}
/-- Membership in the optimality-cut dual polyhedron $P(\mathcal{D})$. -/
def IsOptDual (N : ValueNetwork Hom ι) (π : V → ℝ) (lam : ι → ℝ) : Prop :=
  π N.dag.sink = 0 ∧ ∀ a : Arc Hom, N.arcLen a ≤
    π a.1 - π a.2.1 + (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0)

lemma isOptDual_def (N : ValueNetwork Hom ι) (π : V → ℝ) (lam : ι → ℝ) :
    N.IsOptDual π lam = (π N.dag.sink = 0 ∧ ∀ a : Arc Hom, N.arcLen a ≤
      π a.1 - π a.2.1 + (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0)) := rfl

@[simp, grind =] lemma isOptDual_iff (N : ValueNetwork Hom ι) (π : V → ℝ) (lam : ι → ℝ) :
    N.IsOptDual π lam ↔ π N.dag.sink = 0 ∧ ∀ a : Arc Hom, N.arcLen a ≤
      π a.1 - π a.2.1 + (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) :=
  Iff.rfl

/-- Membership in the feasibility-cut dual cone $Q(\mathcal{D})$. -/
def IsFeasDual (N : ValueNetwork Hom ι) (π : V → ℝ) (lam : ι → ℝ) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ π N.dag.sink = 0 ∧ ∀ a : Arc Hom,
    π a.1 - π a.2.1 + (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) +
      γ * N.arcLen a ≤ 0

lemma isFeasDual_def (N : ValueNetwork Hom ι) (π : V → ℝ) (lam : ι → ℝ) (γ : ℝ) :
    N.IsFeasDual π lam γ = (0 ≤ γ ∧ π N.dag.sink = 0 ∧ ∀ a : Arc Hom,
      π a.1 - π a.2.1 + (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) +
        γ * N.arcLen a ≤ 0) := rfl

@[simp, grind =] lemma isFeasDual_iff (N : ValueNetwork Hom ι) (π : V → ℝ) (lam : ι → ℝ) (γ : ℝ) :
    N.IsFeasDual π lam γ ↔ 0 ≤ γ ∧ π N.dag.sink = 0 ∧ ∀ a : Arc Hom,
      π a.1 - π a.2.1 + (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) +
        γ * N.arcLen a ≤ 0 := Iff.rfl

/-- The optimality-cut dual polyhedron $P(\mathcal{D})$ is always nonempty on a finite layered
value-function network. -/
theorem exists_isOptDual [Finite V] [∀ u v, Finite (Hom u v)] (N : ValueNetwork Hom ι) :
    ∃ (π : V → ℝ) (lam : ι → ℝ), N.IsOptDual π lam := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ u v, Fintype (Hom u v) := fun u v ↦ Fintype.ofFinite (Hom u v)
  let M : ℝ := ∑ a : Arc Hom, |N.arcLen a|
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  refine ⟨fun u ↦ ((N.dag.layer N.dag.sink : ℝ) - (N.dag.layer u : ℝ)) * M, 0, by simp, fun a ↦ ?_⟩
  rcases a with ⟨u, v, e⟩
  have hcast : (N.dag.layer u : ℝ) + 1 ≤ (N.dag.layer v : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (N.dag.layer_lt e)
  have hlen : N.arcLen ⟨u, v, e⟩ ≤ M := (le_abs_self _).trans
    (Finset.single_le_sum (fun b _ ↦ abs_nonneg (N.arcLen b))
      (Finset.mem_univ (⟨u, v, e⟩ : Arc Hom)))
  simp only [Pi.zero_apply, mul_zero, ite_self, add_zero]; nlinarith

/-- Positive-`γ` slice correspondence between $Q(\mathcal{D})$ and $-P(\mathcal{D})$. -/
theorem isFeasDual_pos_iff_isOptDual (N : ValueNetwork Hom ι)
    (π : V → ℝ) (lam : ι → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    N.IsFeasDual π lam γ ↔ N.IsOptDual (-(γ⁻¹ • π)) (-(γ⁻¹ • lam)) := by
  have hγinv : 0 < γ⁻¹ := inv_pos.mpr hγ
  simp only [isFeasDual_iff, isOptDual_iff, hγ.le, true_and, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, neg_eq_zero, mul_eq_zero, hγinv.ne', false_or]
  refine and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  have hrhs : (-(γ⁻¹ * π a.1) - -(γ⁻¹ * π a.2.1) +
        if N.isLeader a = true then N.arcVal a * -(γ⁻¹ * lam (N.arcIdx a)) else 0) * γ =
      -(π a.1 - π a.2.1 + if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) := by
    by_cases hL : N.isLeader a = true <;>
      simp only [hL, ↓reduceIte, Bool.false_eq_true] <;> field_simp [hγ.ne'] <;> ring
  rw [← mul_le_mul_iff_left₀ (b := N.arcLen a) hγ, hrhs, mul_comm (N.arcLen a) γ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Zero-`γ` slice correspondence: `(π, lam, 0) ∈ Q(D)` iff `(-π, -lam)` belongs to
`Set.recessionCone ℝ` of `P(D)`. -/
theorem isFeasDual_zero_iff_mem_recessionCone [Finite V] [∀ u v, Finite (Hom u v)]
    (N : ValueNetwork Hom ι) (π : V → ℝ) (lam : ι → ℝ) :
    N.IsFeasDual π lam 0 ↔
      (-π, -lam) ∈ Set.recessionCone ℝ {p : (V → ℝ) × (ι → ℝ) | N.IsOptDual p.1 p.2} := by
  rw [isFeasDual_iff, Set.mem_recessionCone]
  refine ⟨fun ⟨_, hsink, harc⟩ ⟨π₀, lam₀⟩ h₀ t ht ↦ ?_, fun hrec ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, isOptDual_iff] at h₀ ⊢
    refine ⟨by simpa [hsink] using h₀.1, fun a ↦ ?_⟩
    have h0a := h₀.2 a; have ha := harc a; simp only [zero_mul, add_zero] at ha
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    by_cases hL : N.isLeader a = true <;>
      simp only [hL, ↓reduceIte, Bool.false_eq_true] at h0a ha ⊢ <;> nlinarith
  · obtain ⟨π₀, lam₀, h₀⟩ := N.exists_isOptDual
    refine ⟨le_rfl, by simpa [h₀.1] using (hrec (π₀, lam₀) h₀ 1 zero_le_one).1, fun a ↦ ?_⟩
    simp only [zero_mul, add_zero]
    set c : ℝ := π a.1 - π a.2.1 +
      if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0
    by_contra hlt; push Not at hlt
    set c₀ : ℝ := π₀ a.1 - π₀ a.2.1 +
      if N.isLeader a = true then N.arcVal a * lam₀ (N.arcIdx a) else 0
    let t : ℝ := max 0 ((c₀ - N.arcLen a + 1) / c)
    have hmemt := (hrec (π₀, lam₀) h₀ t (le_max_left _ _)).2 a
    have htc : c₀ - N.arcLen a + 1 ≤ t * c := by
      simpa [div_mul_cancel₀ _ hlt.ne'] using
        mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) ((c₀ - N.arcLen a + 1) / c)) hlt.le
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hmemt
    by_cases hL : N.isLeader a = true <;>
      simp only [c, c₀, hL, ↓reduceIte, Bool.false_eq_true] at hmemt htc ⊢ <;> linarith
end DualDefinitions

/-! ### Weak Duality, Strong Farkas Duality, and Hypograph Cut Characterizations -/

section Duality
variable {V : Type*} {Hom : V → V → Type*} {ι : Type*} [Fintype V] [∀ u v, Fintype (Hom u v)]
private theorem sum_incidence_eq_neg_excessAt [DecidableEq V] (w : Arc Hom → ℝ) (u : V) :
    (∑ a : Arc Hom, ((if a.1 = u then (1 : ℝ) else 0) - if a.2.1 = u then 1 else 0) * w a) =
      -TauCeti.excessAt (toAssignment w) u := by
  have h1 : (∑ a : Arc Hom, (if a.1 = u then (1 : ℝ) else 0) * w a) =
      ∑ v : V, ∑ e : Hom u v, w ⟨u, v, e⟩ := by
    rw [Fintype.sum_sigma]; simp only [Fintype.sum_sigma, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single u (fun x _ hxu ↦ Finset.sum_eq_zero fun y _ ↦
      Finset.sum_eq_zero fun e _ ↦ by simp [hxu]) (fun h ↦ absurd (Finset.mem_univ u) h)]; simp
  have h2 : (∑ a : Arc Hom, (if a.2.1 = u then (1 : ℝ) else 0) * w a) =
      ∑ v : V, ∑ e : Hom v u, w ⟨v, u, e⟩ := by
    rw [Fintype.sum_sigma]; simp only [Fintype.sum_sigma, ite_mul, one_mul, zero_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single u (fun y _ hyu ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hyu])
      (fun h ↦ absurd (Finset.mem_univ u) h)]; simp
  simp only [sub_mul, Finset.sum_sub_distrib, h1, h2, TauCeti.excessAt_def]; simp

private theorem sum_potential_diff_mul_eq [DecidableEq V] (G : LayeredDAG Hom) (π : V → ℝ)
    {w : Arc Hom → ℝ} (hw : G.IsUnitFlow w) :
    (∑ a : Arc Hom, (π a.1 - π a.2.1) * w a) = π G.root - π G.sink := by
  calc (∑ a : Arc Hom, (π a.1 - π a.2.1) * w a)
      = ∑ a : Arc Hom, ∑ u : V, π u * (((if a.1 = u then (1 : ℝ) else 0) -
          if a.2.1 = u then 1 else 0) * w a) := Finset.sum_congr rfl fun a _ ↦ by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ u : V, π u * ∑ a : Arc Hom, ((if a.1 = u then (1 : ℝ) else 0) -
          if a.2.1 = u then 1 else 0) * w a := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ u : V, π u * ((if u = G.root then (1 : ℝ) else 0) - if u = G.sink then 1 else 0) :=
        Finset.sum_congr rfl fun u _ ↦ by rw [sum_incidence_eq_neg_excessAt w u, hw.2 u]; ring
    _ = π G.root - π G.sink := by
        simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem sum_leader_mul_eq_dotProduct [Fintype ι] [DecidableEq ι]
    (N : ValueNetwork Hom ι) (lam : ι → ℝ) (w : Arc Hom → ℝ) :
    (∑ a : Arc Hom, (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) * w a) =
      lam ⬝ᵥ N.flowLeaderVec w := by
  rw [dotProduct]
  calc (∑ a : Arc Hom, (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) * w a)
      = ∑ a : Arc Hom, ∑ j : ι,
          lam j * (if N.isLeader a = true ∧ N.arcIdx a = j then N.arcVal a * w a else 0) :=
        Finset.sum_congr rfl fun a _ ↦ by
          by_cases hL : N.isLeader a = true
          · simp only [hL, true_and, ↓reduceIte]
            rw [Finset.sum_eq_single (N.arcIdx a) (fun j _ hj ↦ by simp [hj.symm])
              (fun h ↦ absurd (Finset.mem_univ _) h)]; simp; ring
          · simp [hL]
    _ = ∑ j : ι, lam j * N.flowLeaderVec w j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [flowLeaderVec_def, Finset.mul_sum]

section StrongDuality
variable [DecidableEq V] [Fintype ι] [DecidableEq ι]
/-- Weak duality for the optimality-cut dual polyhedron $P(\mathcal{D})$. -/
theorem optDual_weak_duality (N : ValueNetwork Hom ι) {w : Arc Hom → ℝ} {x : ι → ℝ} {z : ℝ}
    (hw : N.dag.IsUnitFlow w) (hx : N.flowLeaderVec w = x) (hz : z ≤ N.flowValue w)
    {π : V → ℝ} {lam : ι → ℝ} (hdual : N.IsOptDual π lam) :
    z ≤ π N.dag.root + lam ⬝ᵥ x := by
  calc z ≤ N.flowValue w := hz
    _ ≤ ∑ a : Arc Hom, (π a.1 - π a.2.1 +
          if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) * w a :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hdual.2 a) (hw.1 a)
    _ = (∑ a : Arc Hom, (π a.1 - π a.2.1) * w a) +
          ∑ a : Arc Hom, (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) * w a :=
        by simp only [add_mul, Finset.sum_add_distrib]
    _ = π N.dag.root + lam ⬝ᵥ x := by
        rw [sum_potential_diff_mul_eq N.dag π hw, sum_leader_mul_eq_dotProduct N lam w,
          hdual.1, sub_zero, hx]

/-- Weak duality for the feasibility-cut dual cone $Q(\mathcal{D})$. -/
theorem feasDual_weak_duality (N : ValueNetwork Hom ι) {w : Arc Hom → ℝ} {x : ι → ℝ} {z : ℝ}
    (hw : N.dag.IsUnitFlow w) (hx : N.flowLeaderVec w = x) (hz : z ≤ N.flowValue w)
    {π : V → ℝ} {lam : ι → ℝ} {γ : ℝ} (hdual : N.IsFeasDual π lam γ) :
    π N.dag.root + lam ⬝ᵥ x + γ * z ≤ 0 := by
  have hlen : γ * (N.arcLen ⬝ᵥ w) = ∑ a : Arc Hom, (γ * N.arcLen a) * w a := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
  calc π N.dag.root + lam ⬝ᵥ x + γ * z ≤ π N.dag.root + lam ⬝ᵥ x + γ * N.flowValue w := by
          linarith [mul_le_mul_of_nonneg_left hz hdual.1]
    _ = (π N.dag.root - π N.dag.sink) + lam ⬝ᵥ N.flowLeaderVec w + γ * (N.arcLen ⬝ᵥ w) := by
          rw [hdual.2.1, sub_zero, hx, flowValue_def]
    _ = ∑ a : Arc Hom, (π a.1 - π a.2.1 +
          (if N.isLeader a = true then N.arcVal a * lam (N.arcIdx a) else 0) +
          γ * N.arcLen a) * w a := by
          rw [← sum_potential_diff_mul_eq N.dag π hw, ← sum_leader_mul_eq_dotProduct N lam w, hlen]
          simp only [add_mul, Finset.sum_add_distrib]
    _ ≤ 0 := by
          simpa using Finset.sum_le_sum fun a _ ↦
            mul_nonpos_of_nonpos_of_nonneg (hdual.2.2 a) (hw.1 a)

/-- Strong Farkas duality for unit-flow feasibility via the feasibility-cut dual cone
$Q(\mathcal{D})$. -/
theorem exists_unitFlow_iff_forall_isFeasDual (N : ValueNetwork Hom ι) (x : ι → ℝ) (z : ℝ) :
    (∃ w : Arc Hom → ℝ, N.dag.IsUnitFlow w ∧ N.flowLeaderVec w = x ∧ z ≤ N.flowValue w) ↔
      ∀ (π : V → ℝ) (lam : ι → ℝ) (γ : ℝ),
        N.IsFeasDual π lam γ → π N.dag.root + lam ⬝ᵥ x + γ * z ≤ 0 := by
  let A : Matrix Unit (Arc Hom) ℝ := Matrix.of fun _ a ↦ -N.arcLen a
  let b : Unit → ℝ := fun _ ↦ -z
  let E : Matrix (V ⊕ ι) (Arc Hom) ℝ := Matrix.of fun r a ↦
    Sum.elim (fun u ↦ (if a.1 = u then (1 : ℝ) else 0) - if a.2.1 = u then 1 else 0)
      (fun j ↦ if N.isLeader a = true ∧ N.arcIdx a = j then N.arcVal a else 0) r
  let d : V ⊕ ι → ℝ := Sum.elim
    (fun u ↦ (if u = N.dag.root then (1 : ℝ) else 0) - if u = N.dag.sink then 1 else 0) x
  have hprimal :
      (∃ w : Arc Hom → ℝ, N.dag.IsUnitFlow w ∧ N.flowLeaderVec w = x ∧ z ≤ N.flowValue w) ↔
        ∃ w : Arc Hom → ℝ, 0 ≤ w ∧ A *ᵥ w ≤ b ∧ E *ᵥ w = d := by
    refine exists_congr fun w ↦ ⟨fun ⟨hw, hx, hz⟩ ↦ ⟨hw.1, fun _ ↦
      by simpa [A, b, mulVec, dotProduct, Finset.sum_neg_distrib] using hz, funext fun r ↦ ?_⟩,
      fun ⟨hw0, hAw, hEw⟩ ↦ ⟨⟨hw0, fun u ↦ ?_⟩, funext fun j ↦ ?_,
        by simpa [A, b, mulVec, dotProduct, Finset.sum_neg_distrib] using hAw ()⟩⟩
    · cases r with
      | inl u =>
        simp only [E, d, mulVec, dotProduct, of_apply, Sum.elim_inl]
        rw [sum_incidence_eq_neg_excessAt w u, hw.2 u]; ring
      | inr j =>
        simp only [E, d, mulVec, dotProduct, of_apply, Sum.elim_inr]
        rw [← hx, flowLeaderVec_def]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    · have hu := congrFun hEw (Sum.inl u)
      simp only [E, d, mulVec, dotProduct, of_apply, Sum.elim_inl] at hu
      rw [sum_incidence_eq_neg_excessAt w u] at hu; linarith
    · have hj := congrFun hEw (Sum.inr j)
      simp only [E, d, mulVec, dotProduct, of_apply, Sum.elim_inr] at hj
      rw [flowLeaderVec_def, ← hj]; exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  have hAtu (u : Unit → ℝ) (a : Arc Hom) : (Aᵀ *ᵥ u) a = -(u () * N.arcLen a) := by
    simp [A, mulVec, dotProduct, mul_comm]
  have hEtv (v : V ⊕ ι → ℝ) (a : Arc Hom) :
      (Eᵀ *ᵥ v) a = (v (Sum.inl a.1) - v (Sum.inl a.2.1)) +
        if N.isLeader a = true then N.arcVal a * v (Sum.inr (N.arcIdx a)) else 0 := by
    simp only [E, mulVec, dotProduct, transpose_apply, of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr]; congr 1
    · simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · by_cases hL : N.isLeader a = true
      · simp only [hL, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (N.arcIdx a) (fun j _ hj ↦ by simp [hj.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      · simp [hL]
  have hbu (u : Unit → ℝ) : b ⬝ᵥ u = -(u () * z) := by simp [b, dotProduct, mul_comm]
  have hdv (v : V ⊕ ι → ℝ) : d ⬝ᵥ v =
      (v (Sum.inl N.dag.root) - v (Sum.inl N.dag.sink)) + (fun j ↦ v (Sum.inr j)) ⬝ᵥ x := by
    rw [dotProduct, Fintype.sum_sum_type]; congr 1
    · simp only [d, Sum.elim_inl, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ by simp [d, mul_comm]
  rw [hprimal, A.exists_nonneg_mulVec_le_and_eq_iff b E d]
  refine ⟨fun h π lam γ hdual ↦ ?_, fun h u v hu0 huv ↦ ?_⟩
  · let u : Unit → ℝ := fun _ ↦ γ; let v : V ⊕ ι → ℝ := Sum.elim (-π) (-lam)
    have hobj := h u v (fun _ ↦ hdual.1) fun a ↦ by
      have ha := hdual.2.2 a
      simp only [Pi.zero_apply, Pi.add_apply, hAtu, hEtv, u, v, Sum.elim_inl, Sum.elim_inr,
        Pi.neg_apply]
      by_cases hL : N.isLeader a = true <;>
        simp only [hL, ↓reduceIte, Bool.false_eq_true] at ha ⊢ <;> linarith
    have hv : (fun j ↦ v (Sum.inr j)) ⬝ᵥ x = -(lam ⬝ᵥ x) := by
      simp [v, dotProduct, Finset.sum_neg_distrib]
    rw [hbu, hdv, hv] at hobj
    simp only [u, v, Sum.elim_inl, Pi.neg_apply, hdual.2.1, neg_zero, sub_zero] at hobj; linarith
  · let γ : ℝ := u (); let lam : ι → ℝ := fun j ↦ -v (Sum.inr j)
    let π : V → ℝ := fun y ↦ -v (Sum.inl y) + v (Sum.inl N.dag.sink)
    have hineq := h π lam γ ⟨hu0 (), by simp [π], fun a ↦ by
      have ha := huv a; simp only [Pi.zero_apply, Pi.add_apply, hAtu, hEtv] at ha
      by_cases hL : N.isLeader a = true <;>
        simp only [π, lam, γ, hL, ↓reduceIte, Bool.false_eq_true] at ha ⊢ <;> linarith⟩
    have hv : (fun j ↦ v (Sum.inr j)) ⬝ᵥ x = -(lam ⬝ᵥ x) := by
      simp [lam, dotProduct, Finset.sum_neg_distrib]
    rw [hbu, hdv, hv]; simp only [π, γ] at hineq; linarith

/-- Strong LP duality for unit-flow feasibility via the optimality-cut dual polyhedron
$P(\mathcal{D})$. -/
theorem exists_unitFlow_iff_forall_isOptDual (N : ValueNetwork Hom ι) (x : ι → ℝ) (z : ℝ) :
    (∃ w : Arc Hom → ℝ, N.dag.IsUnitFlow w ∧ N.flowLeaderVec w = x ∧ z ≤ N.flowValue w) ↔
      ∀ (π : V → ℝ) (lam : ι → ℝ), N.IsOptDual π lam → z ≤ π N.dag.root + lam ⬝ᵥ x := by
  refine ⟨fun ⟨w, hw, hx, hz⟩ π lam hdual ↦ N.optDual_weak_duality hw hx hz hdual, fun hopt ↦ ?_⟩
  rw [N.exists_unitFlow_iff_forall_isFeasDual x z]
  intro π lam γ hfeas
  rcases lt_or_eq_of_le hfeas.1 with hγpos | hγzero
  · have hmul := mul_le_mul_of_nonneg_left
      (hopt _ _ ((N.isFeasDual_pos_iff_isOptDual π lam hγpos).mp hfeas)) hγpos.le
    have hrhs : γ * ((-(γ⁻¹ • π)) N.dag.root + (-(γ⁻¹ • lam)) ⬝ᵥ x) =
        -(π N.dag.root + lam ⬝ᵥ x) := by
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_dotProduct, smul_dotProduct]
      field_simp [hγpos.ne']; ring
    linarith
  · subst hγzero; simp only [zero_mul, add_zero]
    have hrec := (N.isFeasDual_zero_iff_mem_recessionCone π lam).mp hfeas
    obtain ⟨π₀, lam₀, h₀⟩ := N.exists_isOptDual
    by_contra hlt; push Not at hlt
    set s : ℝ := π N.dag.root + lam ⬝ᵥ x; let s₀ : ℝ := π₀ N.dag.root + lam₀ ⬝ᵥ x
    let t : ℝ := max 0 ((s₀ - z + 1) / s)
    have hle := hopt _ _ ((Set.mem_recessionCone.mp hrec) (π₀, lam₀) h₀ t (le_max_left _ _))
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hle
    have hts : s₀ - z + 1 ≤ t * s := by
      simpa [div_mul_cancel₀ _ hlt.ne'] using
        mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) ((s₀ - z + 1) / s)) hlt.le
    have heval : (π₀ + t • (-π)) N.dag.root + (lam₀ + t • (-lam)) ⬝ᵥ x = s₀ - t * s := by
      simp only [s, s₀, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        add_dotProduct, smul_dotProduct, neg_dotProduct]; ring
    linarith

/-- **Optimality-cut characterization of `conv(hyp_D(f))`**: `(x, z)` lies in the convex hull of
the hypograph of `f` on `D` iff `z ≤ π root + lam ⬝ᵥ x` for all `(π, lam) ∈ P(D)`. -/
theorem mem_convexHull_binaryHypograph_iff_forall_isOptDual [∀ u v, DecidableEq (Hom u v)]
    (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hEnc : N.EncodesGraph D f) {x : ι → ℝ} {z : ℝ} :
    (x, z) ∈ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) ↔
      ∀ (π : V → ℝ) (lam : ι → ℝ), N.IsOptDual π lam → z ≤ π N.dag.root + lam ⬝ᵥ x := by
  rw [N.mem_convexHull_binaryHypograph_iff_exists_unitFlow hEnc,
    N.exists_unitFlow_iff_forall_isOptDual]

/-- **Feasibility-cut characterization of `conv(hyp_D(f))`**: `(x, z)` lies in the convex hull of
the hypograph of `f` on `D` iff `π root + lam ⬝ᵥ x + γ * z ≤ 0` for all `(π, lam, γ) ∈ Q(D)`. -/
theorem mem_convexHull_binaryHypograph_iff_forall_isFeasDual [∀ u v, DecidableEq (Hom u v)]
    (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hEnc : N.EncodesGraph D f) {x : ι → ℝ} {z : ℝ} :
    (x, z) ∈ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) ↔
      ∀ (π : V → ℝ) (lam : ι → ℝ) (γ : ℝ),
        N.IsFeasDual π lam γ → π N.dag.root + lam ⬝ᵥ x + γ * z ≤ 0 := by
  rw [N.mem_convexHull_binaryHypograph_iff_exists_unitFlow hEnc,
    N.exists_unitFlow_iff_forall_isFeasDual]

/-- Every `(π, lam) ∈ P(D)` defines a valid hypograph cut `(-lam) ⬝ᵥ x + z ≤ π root`. -/
theorem isOptDual_isHypographCut [∀ u v, DecidableEq (Hom u v)]
    (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hEnc : N.EncodesGraph D f) {π : V → ℝ} {lam : ι → ℝ} (hdual : N.IsOptDual π lam) :
    IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
      (-lam) 1 (π N.dag.root) := fun ⟨x, z⟩ hmem ↦ by
  have hle := (N.mem_convexHull_binaryHypograph_iff_forall_isOptDual hEnc).mp hmem π lam hdual
  simp only [neg_dotProduct, one_mul]; linarith

/-- Every `(π, lam, γ) ∈ Q(D)` defines a valid hypograph cut `lam ⬝ᵥ x + γ * z ≤ -π root`. -/
theorem isFeasDual_isHypographCut [∀ u v, DecidableEq (Hom u v)]
    (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hEnc : N.EncodesGraph D f) {π : V → ℝ} {lam : ι → ℝ} {γ : ℝ}
    (hdual : N.IsFeasDual π lam γ) :
    IsHypographCut (convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))))
      lam γ (-π N.dag.root) := fun ⟨x, z⟩ hmem ↦ by
  linarith [(N.mem_convexHull_binaryHypograph_iff_forall_isFeasDual hEnc).mp hmem π lam γ hdual]
end StrongDuality
end Duality

/-! ### Parametrized Arc Lengths and Longest-Path Tilting Formula -/

section NetworkTilting
variable {V : Type*} {Hom : V → V → Type*} {ι : Type*}
/-- Parametrized arc lengths $\ell_a(\alpha, \gamma)$ assigning $\nu_a \alpha_{\mathrm{idx}(a)}$
on leader arcs and $\gamma l_a$ on follower arcs. -/
def paramArcLen (N : ValueNetwork Hom ι) (α : ι → ℝ) (γ : ℝ) (a : Arc Hom) : ℝ :=
  if N.isLeader a = true then N.arcVal a * α (N.arcIdx a) else N.arcLen a * γ

lemma paramArcLen_def (N : ValueNetwork Hom ι) (α : ι → ℝ) (γ : ℝ) (a : Arc Hom) :
    N.paramArcLen α γ a =
      if N.isLeader a = true then N.arcVal a * α (N.arcIdx a) else N.arcLen a * γ := rfl

@[simp, grind =] lemma paramArcLen_leader (N : ValueNetwork Hom ι) (α : ι → ℝ) (γ : ℝ)
    {a : Arc Hom} (ha : N.isLeader a = true) :
    N.paramArcLen α γ a = N.arcVal a * α (N.arcIdx a) := by simp [paramArcLen_def, ha]

@[simp, grind =] lemma paramArcLen_follower (N : ValueNetwork Hom ι) (α : ι → ℝ) (γ : ℝ)
    {a : Arc Hom} (ha : N.isLeader a = false) :
    N.paramArcLen α γ a = N.arcLen a * γ := by simp [paramArcLen_def, ha]
section TiltingTheorems
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Hom u v)] [∀ u v, DecidableEq (Hom u v)]
  [Fintype ι] [DecidableEq ι]
/-- Under `N.paramArcLen α γ`, the length of any `root`–`sink` walk `p` equals
`α ⬝ᵥ N.pathLeaderVec p + γ * N.pathValue p`. -/
theorem walkLength_paramArcLen_eq (N : ValueNetwork Hom ι) (α : ι → ℝ) (γ : ℝ)
    (p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink) :
    walkLength (N.paramArcLen α γ) p = α ⬝ᵥ N.pathLeaderVec p + γ * N.pathValue p := by
  rw [← dotProduct_walkIndicator_eq_walkLength _ (N.dag.nodup_arrows_of_arrowWalk p),
    ← N.flowValue_walkIndicator p, pathLeaderVec_def, flowValue_def,
    ← sum_leader_mul_eq_dotProduct N α (walkIndicator p), dotProduct, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  cases hL : N.isLeader a
  · simp only [paramArcLen_def, hL, Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]; ring
  · simp only [paramArcLen_def, hL, ↓reduceIte, N.leaderLen_zero a hL, zero_mul, mul_zero, add_zero]

/-- **Longest-path network tilting formula (arc-max form)**: on a nonempty slice `x j = θ`, the
maximum of `α ⬝ᵥ x + γ * f x` over `x ∈ D` with `x j = θ` equals the supremum of
`arcMaxPathLength (N.paramArcLen α γ) a` over all leader arcs with `arcIdx a = j, arcVal a = θ`. -/
theorem sSup_slice_eq_sSup_arcMaxPathLength (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (hEnc : N.EncodesGraph D f) (huniq : N.HasUniqueCoordArc)
    (α : ι → ℝ) (γ : ℝ) {j : ι} {θ : ℝ}
    (hreach : ∀ a : Arc Hom, N.isLeader a = true → N.arcIdx a = j → N.arcVal a = θ →
      Nonempty (TauCeti.ArrowWalk Hom N.dag.root a.1) ∧
      Nonempty (TauCeti.ArrowWalk Hom a.2.1 N.dag.sink))
    (hne : ({x ∈ D | x j = θ}).Nonempty) :
    sSup {r : ℝ | ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = r} =
      sSup {r : ℝ | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = j ∧ N.arcVal a = θ ∧
        N.dag.arcMaxPathLength (N.paramArcLen α γ) a = r} := by
  let ℓ := N.paramArcLen α γ
  let Spath : Set ℝ := {r | ∃ p : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
      N.pathLeaderVec p j = θ ∧ walkLength ℓ p = r}
  let Sarc : Set ℝ := {r | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = j ∧ N.arcVal a = θ ∧
      N.dag.arcMaxPathLength ℓ a = r}
  have hS_eq : {r : ℝ | ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = r} = Spath := Set.ext fun r ↦
    ⟨fun ⟨x, hxD, hxj, hr⟩ ↦ let ⟨p, hp1, hp2⟩ := hEnc.2 x hxD
      ⟨p, hp1.symm ▸ hxj, by rw [N.walkLength_paramArcLen_eq, hp1, hp2, hr]⟩,
     fun ⟨p, hpj, hr⟩ ↦ let ⟨hpD, hpf⟩ := hEnc.1 p
      ⟨N.pathLeaderVec p, hpD, hpj, by rw [← hr, N.walkLength_paramArcLen_eq, hpf]⟩⟩
  rw [hS_eq]
  obtain ⟨x₀, hx₀D, hx₀j⟩ := hne; obtain ⟨p₀, hp₀1, _⟩ := hEnc.2 x₀ hx₀D
  obtain ⟨a₀, _, hL₀, hidx₀, hval₀⟩ :=
    (N.pathLeaderVec_eq_iff_exists_arc huniq).mp (hp₀1.symm ▸ hx₀j)
  have hSpath_bdd : BddAbove Spath := ((N.dag.finite_walkLength_set ℓ N.dag.root N.dag.sink).subset
    (by rintro r ⟨p, _, hr⟩; exact ⟨p, hr⟩)).bddAbove
  have hSarc_bdd : BddAbove Sarc := ((Set.finite_range (N.dag.arcMaxPathLength ℓ)).subset
    (by rintro r ⟨a, _, _, _, hr⟩; exact ⟨a, hr⟩)).bddAbove
  refine le_antisymm (csSup_le ⟨_, p₀, hp₀1.symm ▸ hx₀j, rfl⟩ fun r ⟨p, hpj, hr⟩ ↦ ?_)
    (csSup_le ⟨_, a₀, hL₀, hidx₀, hval₀, rfl⟩ fun r ⟨a, hL, hidx, hval, hr⟩ ↦ ?_)
  · obtain ⟨a, ha, hL, hidx, hval⟩ := (N.pathLeaderVec_eq_iff_exists_arc huniq).mp hpj
    have hPa_bdd : BddAbove {s | ∃ q : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink,
        a ∈ q.arrows ∧ walkLength ℓ q = s} := ((N.dag.finite_walkLength_set ℓ N.dag.root
      N.dag.sink).subset (by rintro s ⟨q, _, hs⟩; exact ⟨q, hs⟩)).bddAbove
    exact hr ▸ (le_csSup hPa_bdd ⟨p, ha, rfl⟩).trans (le_csSup hSarc_bdd ⟨a, hL, hidx, hval, rfl⟩)
  · obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ := hreach a hL hidx hval
    let q₀ : TauCeti.ArrowWalk Hom N.dag.root N.dag.sink :=
      p₁.comp (((TauCeti.ArrowWalk.nil a.1).cons a.2.2).comp p₂)
    have hq₀_mem : a ∈ q₀.arrows := by rcases a with ⟨u, v, e⟩; simp [q₀]
    exact hr ▸ csSup_le ⟨_, q₀, hq₀_mem, rfl⟩ fun s ⟨p, ha, hs⟩ ↦ hs ▸ le_csSup hSpath_bdd
      ⟨p, (N.pathLeaderVec_eq_iff_exists_arc huniq).mpr ⟨a, ha, hL, hidx, hval⟩, rfl⟩

/-- **Longest-path network tilting formula (potential form)**: on a nonempty slice `x j = θ`, the
maximum of `α ⬝ᵥ x + γ * f x` over `x ∈ D` with `x j = θ` equals
`θ * α j + sSup {downPotential a.1 + upPotential a.2.1}` over leader arcs with
`arcIdx a = j, arcVal a = θ`. -/
theorem sSup_slice_eq_add_sSup_potentials (N : ValueNetwork Hom ι) {D : Set (ι → ℝ)}
    {f : (ι → ℝ) → ℝ} (hEnc : N.EncodesGraph D f) (huniq : N.HasUniqueCoordArc)
    (α : ι → ℝ) (γ : ℝ) {j : ι} {θ : ℝ}
    (hreach : ∀ a : Arc Hom, N.isLeader a = true → N.arcIdx a = j → N.arcVal a = θ →
      Nonempty (TauCeti.ArrowWalk Hom N.dag.root a.1) ∧
      Nonempty (TauCeti.ArrowWalk Hom a.2.1 N.dag.sink))
    (hne : ({x ∈ D | x j = θ}).Nonempty) :
    sSup {r : ℝ | ∃ x ∈ D, x j = θ ∧ α ⬝ᵥ x + γ * f x = r} =
      θ * α j + sSup {r : ℝ | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = j ∧
        N.arcVal a = θ ∧ N.dag.downPotential (N.paramArcLen α γ) a.1 +
          N.dag.upPotential (N.paramArcLen α γ) a.2.1 = r} := by
  rw [N.sSup_slice_eq_sSup_arcMaxPathLength hEnc huniq α γ hreach hne]
  let ℓ := N.paramArcLen α γ
  obtain ⟨x₀, hx₀D, hx₀j⟩ := hne; obtain ⟨p₀, hp₀1, _⟩ := hEnc.2 x₀ hx₀D
  obtain ⟨a₀, _, hL₀, hidx₀, hval₀⟩ :=
    (N.pathLeaderVec_eq_iff_exists_arc huniq).mp (hp₀1.symm ▸ hx₀j)
  have hSarc_bdd : BddAbove {r | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = j ∧
      N.arcVal a = θ ∧ N.dag.arcMaxPathLength ℓ a = r} :=
    ((Set.finite_range (N.dag.arcMaxPathLength ℓ)).subset
      (by rintro r ⟨a, _, _, _, hr⟩; exact ⟨a, hr⟩)).bddAbove
  have hSpot_bdd : BddAbove {r | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = j ∧
      N.arcVal a = θ ∧ N.dag.downPotential ℓ a.1 + N.dag.upPotential ℓ a.2.1 = r} :=
    ((Set.finite_range fun a : Arc Hom ↦ N.dag.downPotential ℓ a.1 + N.dag.upPotential ℓ a.2.1
      ).subset (by rintro r ⟨a, _, _, _, hr⟩; exact ⟨a, hr⟩)).bddAbove
  have hshift (a : Arc Hom) (hL : N.isLeader a = true) (hidx : N.arcIdx a = j)
      (hval : N.arcVal a = θ) : N.dag.arcMaxPathLength ℓ a =
        θ * α j + (N.dag.downPotential ℓ a.1 + N.dag.upPotential ℓ a.2.1) := by
    obtain ⟨h1, h2⟩ := hreach a hL hidx hval
    rw [N.dag.arcMaxPathLength_eq_downPotential_add_upPotential_add ℓ a h1 h2]
    simp only [ℓ, N.paramArcLen_leader α γ hL, hidx, hval]; ring
  refine le_antisymm (csSup_le ⟨_, a₀, hL₀, hidx₀, hval₀, rfl⟩ fun r ⟨a, hL, hidx, hval, hr⟩ ↦ by
    rw [← hr, hshift a hL hidx hval]; linarith [le_csSup hSpot_bdd ⟨a, hL, hidx, hval, rfl⟩]) ?_
  have hle : sSup {r | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = j ∧ N.arcVal a = θ ∧
      N.dag.downPotential ℓ a.1 + N.dag.upPotential ℓ a.2.1 = r} ≤
      sSup {r | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = j ∧ N.arcVal a = θ ∧
        N.dag.arcMaxPathLength ℓ a = r} - θ * α j :=
    csSup_le ⟨_, a₀, hL₀, hidx₀, hval₀, rfl⟩ fun r ⟨a, hL, hidx, hval, hr⟩ ↦ by
      have hmem := le_csSup hSarc_bdd ⟨a, hL, hidx, hval, rfl⟩
      rw [hshift a hL hidx hval, hr] at hmem; linarith
  linarith
end TiltingTheorems
end NetworkTilting
end ValueNetwork

export ValueNetwork (flowLeaderVec flowLeaderVec_def flowLeaderVec_apply flowLeaderVec_zero
  flowLeaderVec_add flowLeaderVec_smul flowValue flowValue_def flowValue_apply pathLeaderVec
  pathLeaderVec_def pathLeaderVec_apply pathValue pathValue_def pathValue_eq_walkLength
  flowValue_walkIndicator EncodesGraph encodesGraph_def encodesGraph_iff HasUniqueCoordArc
  hasUniqueCoordArc_def hasUniqueCoordArc_iff pathLeaderVec_eq_arcVal_of_mem
  pathLeaderVec_eq_iff_exists_arc mem_convexHull_binaryGraph_iff_exists_unitFlow
  mem_convexHull_binaryHypograph_iff_exists_unitFlow IsOptDual isOptDual_def isOptDual_iff
  IsFeasDual isFeasDual_def isFeasDual_iff exists_isOptDual isFeasDual_pos_iff_isOptDual
  isFeasDual_zero_iff_mem_recessionCone optDual_weak_duality feasDual_weak_duality
  exists_unitFlow_iff_forall_isFeasDual exists_unitFlow_iff_forall_isOptDual
  mem_convexHull_binaryHypograph_iff_forall_isOptDual
  mem_convexHull_binaryHypograph_iff_forall_isFeasDual isOptDual_isHypographCut
  isFeasDual_isHypographCut paramArcLen paramArcLen_def paramArcLen_leader paramArcLen_follower
  walkLength_paramArcLen_eq sSup_slice_eq_sSup_arcMaxPathLength
  sSup_slice_eq_add_sSup_potentials)

/-! ### Nontrivial `Fin 1` / `Fin 4` Value-Network Witness -/

section Witness
private abbrev ValNetHom (u v : Fin 4) : Type :=
  Fin (if (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3) then 1 else 0)

private abbrev valNetDAG : LayeredDAG ValNetHom where
  root := 0; sink := 3; layer | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  layer_lt {u v} e := by fin_cases u <;> fin_cases v <;> first | exact Fin.elim0 e | decide
  root_lt_sink := by decide

private abbrev valNet : ValueNetwork ValNetHom (Fin 1) where
  dag := valNetDAG; isLeader a := decide (a.1 = 0)
  arcVal a := if a.1 = 0 ∧ a.2.1 = 2 then 1 else 0; arcIdx _ := 0
  arcLen a := if a.1 = 1 ∧ a.2.1 = 3 then 1 else if a.1 = 2 ∧ a.2.1 = 3 then 3 else 0
  leaderLen_zero a ha := by
    rcases a with ⟨u, v, e⟩; simp only [decide_eq_true_eq] at ha; subst ha; simp
  leaderVal_isBinary a _ := by split_ifs <;> simp

private abbrev valNetE01 : ValNetHom 0 1 := ⟨0, by decide⟩

private abbrev valNetE02 : ValNetHom 0 2 := ⟨0, by decide⟩

private abbrev valNetE13 : ValNetHom 1 3 := ⟨0, by decide⟩

private abbrev valNetE23 : ValNetHom 2 3 := ⟨0, by decide⟩

private abbrev valNetP0 : TauCeti.ArrowWalk ValNetHom 0 3 :=
  ((TauCeti.ArrowWalk.nil 0).cons valNetE01).cons valNetE13

private abbrev valNetP1 : TauCeti.ArrowWalk ValNetHom 0 3 :=
  ((TauCeti.ArrowWalk.nil 0).cons valNetE02).cons valNetE23

private theorem valNetHom_eq_zero {u v : Fin 4} (e : ValNetHom u v) : e.1 = 0 := by
  have hlt := e.2; split_ifs at hlt <;> omega

private theorem valNet_walk_cases (p : TauCeti.ArrowWalk ValNetHom 0 3) :
    p = valNetP0 ∨ p = valNetP1 := by
  cases p with
  | @cons w _ q e =>
    change ValNetHom w 3 at e
    fin_cases w <;> first | exact Fin.elim0 e | cases q with
      | @cons u _ q₀ e₀ =>
        fin_cases u <;> first | exact Fin.elim0 e₀ | (
          have hq₀ := valNetDAG.arrowWalk_self_eq_nil q₀
          first
            | (left; have he : e = valNetE13 := Fin.ext (valNetHom_eq_zero e)
               have he₀ : e₀ = valNetE01 := Fin.ext (valNetHom_eq_zero e₀); subst hq₀ he he₀; rfl)
            | (right; have he : e = valNetE23 := Fin.ext (valNetHom_eq_zero e)
               have he₀ : e₀ = valNetE02 := Fin.ext (valNetHom_eq_zero e₀); subst hq₀ he he₀; rfl))

private theorem valNet_p0_leader : valNet.pathLeaderVec valNetP0 = ![0] := by
  ext j; fin_cases j; rw [pathLeaderVec_apply, flowLeaderVec_def]
  refine Finset.sum_eq_zero fun ⟨u, v, e⟩ _ ↦ ?_
  fin_cases u <;> fin_cases v <;> first | exact Fin.elim0 e | simp [walkIndicator_apply]

private theorem valNet_p1_leader : valNet.pathLeaderVec valNetP1 = ![1] := by
  ext j; fin_cases j; let a₀₂ : Arc ValNetHom := ⟨0, 2, valNetE02⟩
  rw [pathLeaderVec_apply, flowLeaderVec_def, Finset.sum_eq_single a₀₂]
  · simp [a₀₂, walkIndicator_apply]
  · rintro ⟨u, v, e⟩ _ hne; fin_cases u <;> fin_cases v <;> first
      | exact Fin.elim0 e
      | (have he : e = valNetE02 := Fin.ext (valNetHom_eq_zero e); subst he; exact absurd rfl hne)
      | simp [walkIndicator_apply]
  · intro h; exact absurd (Finset.mem_univ a₀₂) h

/-- Nontrivial 4-node, 1-variable value-function network encoding $D = \{0, 1\}$ with
$f(0) = 1$, $f(1) = 3$: certifies `EncodesGraph`, `HasUniqueCoordArc`, explicit `IsOptDual` and
`IsFeasDual` certificates separating $(1/2, 3) \notin \mathrm{conv}(\mathrm{hyp}_D(f))$, and the
longest-path tilting formula on the $x_0 = 1$ slice. -/
theorem exists_fin1_valueNetwork_witness :
    ∃ (Hom : Fin 4 → Fin 4 → Type) (_ : ∀ u v, Fintype (Hom u v))
      (_ : ∀ u v, DecidableEq (Hom u v)) (N : ValueNetwork Hom (Fin 1))
      (D : Set (Fin 1 → ℝ)) (f : (Fin 1 → ℝ) → ℝ)
      (π : Fin 4 → ℝ) (lam : Fin 1 → ℝ) (π' : Fin 4 → ℝ) (lam' : Fin 1 → ℝ),
      N.EncodesGraph D f ∧ N.HasUniqueCoordArc ∧ N.IsOptDual π lam ∧ N.IsFeasDual π' lam' 1 ∧
      (![(1 / 2 : ℝ)], (3 : ℝ)) ∉ convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) ∧
      π N.dag.root + lam ⬝ᵥ ![(1 / 2 : ℝ)] < 3 ∧
      0 < π' N.dag.root + lam' ⬝ᵥ ![(1 / 2 : ℝ)] + 1 * 3 ∧
      sSup {r : ℝ | ∃ x ∈ D, x 0 = 1 ∧ ![-2] ⬝ᵥ x + 1 * f x = r} =
        1 * (-2) + sSup {r : ℝ | ∃ a : Arc Hom, N.isLeader a = true ∧ N.arcIdx a = 0 ∧
          N.arcVal a = 1 ∧ N.dag.downPotential (N.paramArcLen ![-2] 1) a.1 +
            N.dag.upPotential (N.paramArcLen ![-2] 1) a.2.1 = r} := by
  let D : Set (Fin 1 → ℝ) := {![0], ![1]}; let f : (Fin 1 → ℝ) → ℝ := fun x ↦ 1 + 2 * x 0
  have hp₀ : valNet.pathValue valNetP0 = 1 := by simp
  have hp₁ : valNet.pathValue valNetP1 = 3 := by simp
  have hEnc : valNet.EncodesGraph D f := by
    refine ⟨fun p ↦ ?_, fun x hx ↦ ?_⟩
    · rcases valNet_walk_cases p with rfl | rfl
      · exact ⟨Or.inl valNet_p0_leader, by rw [hp₀, valNet_p0_leader]; norm_num [f]⟩
      · exact ⟨Or.inr valNet_p1_leader, by rw [hp₁, valNet_p1_leader]; norm_num [f]⟩
    · rcases hx with rfl | rfl
      · exact ⟨valNetP0, valNet_p0_leader, by rw [hp₀]; norm_num [f]⟩
      · exact ⟨valNetP1, valNet_p1_leader, by rw [hp₁]; norm_num [f]⟩
  have huniq : valNet.HasUniqueCoordArc := fun p j ↦ by
    fin_cases j; rcases valNet_walk_cases p with rfl | rfl
    · refine ⟨⟨0, 1, valNetE01⟩, by simp, fun ⟨u, v, e⟩ ⟨ha, hL, _⟩ ↦ ?_⟩
      fin_cases u <;> fin_cases v <;> first
        | exact Fin.elim0 e
        | (have he : e = valNetE01 := Fin.ext (valNetHom_eq_zero e); subst he; rfl)
        | simp at ha hL
    · refine ⟨⟨0, 2, valNetE02⟩, by simp, fun ⟨u, v, e⟩ ⟨ha, hL, _⟩ ↦ ?_⟩
      fin_cases u <;> fin_cases v <;> first
        | exact Fin.elim0 e
        | (have he : e = valNetE02 := Fin.ext (valNetHom_eq_zero e); subst he; rfl)
        | simp at ha hL
  let π : Fin 4 → ℝ := ![1, 1, 3, 0]; let lam : Fin 1 → ℝ := ![2]
  have hOpt : valNet.IsOptDual π lam := ⟨by simp [π], fun ⟨u, v, e⟩ ↦ by
    fin_cases u <;> fin_cases v <;>
      first | exact Fin.elim0 e | (simp [π, lam]; done) | (simp [π, lam]; norm_num)⟩
  let π' : Fin 4 → ℝ := -π; let lam' : Fin 1 → ℝ := -lam
  have hFeas : valNet.IsFeasDual π' lam' 1 :=
    (valNet.isFeasDual_pos_iff_isOptDual π' lam' zero_lt_one).mpr (by simpa [π', lam'] using hOpt)
  have hsep_opt : π valNet.dag.root + lam ⬝ᵥ ![(1 / 2 : ℝ)] < 3 := by
    simp [π, lam, dotProduct]; norm_num
  have hsep_feas : 0 < π' valNet.dag.root + lam' ⬝ᵥ ![(1 / 2 : ℝ)] + 1 * 3 := by
    simp [π', lam', π, lam, dotProduct]; norm_num
  have hnotmem : (![(1 / 2 : ℝ)], (3 : ℝ)) ∉
      convexHull ℝ (binaryHypograph D (fun u ↦ (f u : EReal))) := fun hmem ↦ by
    linarith [(valNet.mem_convexHull_binaryHypograph_iff_forall_isOptDual hEnc).mp hmem π lam hOpt]
  have hreach : ∀ a : Arc ValNetHom, valNet.isLeader a = true → valNet.arcIdx a = 0 →
      valNet.arcVal a = 1 → Nonempty (TauCeti.ArrowWalk ValNetHom valNet.dag.root a.1) ∧
        Nonempty (TauCeti.ArrowWalk ValNetHom a.2.1 valNet.dag.sink) := fun ⟨u, v, e⟩ hL _ hval ↦ by
    fin_cases u <;> fin_cases v <;> first
      | exact Fin.elim0 e
      | exact ⟨⟨TauCeti.ArrowWalk.nil 0⟩, ⟨(TauCeti.ArrowWalk.nil 2).cons valNetE23⟩⟩
      | simp at hL hval
  have htilt := valNet.sSup_slice_eq_add_sSup_potentials hEnc huniq ![-2] 1 hreach
    ⟨![1], Or.inr rfl, by simp⟩
  exact ⟨ValNetHom, inferInstance, inferInstance, valNet, D, f, π, lam, π', lam',
    hEnc, huniq, hOpt, hFeas, hnotmem, hsep_opt, hsep_feas, by
      simpa only [Matrix.cons_val_zero] using htilt⟩
end Witness
end Optimization.Bilevel
