module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

/-!
# Abelian Sandpile Graphs, Reduced Laplacians, and the Least Action Principle

Combinatorial, linear-algebraic, and variational foundations of the Abelian sandpile model on
finite loopless multigraphs with a distinguished sink vertex (`none : Option V`), including
positive definiteness and the discrete minimum principle for `reducedLapMatrix`, Abelian toppling
commutativity, unique odometer and stabilization via the Least Action Principle, and Abelian
addition commutation `(σ° + τ)° = (σ + τ)°`.

## Main declarations

- `PaperLib.ProbabilityTheory.SandpileGraph`,
  `PaperLib.ProbabilityTheory.SandpileGraph.supportGraph`,
  `PaperLib.ProbabilityTheory.SandpileGraph.ofSimpleGraph`,
  `PaperLib.SimpleGraph.wiredSandpileGraph`.
- `PaperLib.ProbabilityTheory.SandpileGraph.deg`,
  `PaperLib.ProbabilityTheory.SandpileGraph.deg_some_pos`,
  `PaperLib.ProbabilityTheory.SandpileGraph.lapMatrix`,
  `PaperLib.ProbabilityTheory.SandpileGraph.reducedLapMatrix`,
  `PaperLib.ProbabilityTheory.SandpileGraph.reducedLapMatrix_isSymm`,
  `PaperLib.ProbabilityTheory.SandpileGraph.reducedLapMatrix_mulVec_one`,
  `PaperLib.ProbabilityTheory.SandpileGraph.reducedLapMatrix_posDef`,
  `PaperLib.ProbabilityTheory.SandpileGraph.reducedLapMatrix_det_pos`,
  `PaperLib.ProbabilityTheory.SandpileGraph.reducedLapMatrix_mulVec_injective`,
  `PaperLib.ProbabilityTheory.SandpileGraph.nonneg_of_reducedLapMatrix_mulVec_nonneg`,
  `PaperLib.ProbabilityTheory.SandpileGraph.exists_pos_reducedLapMatrix_mulVec`.
- `PaperLib.ProbabilityTheory.SandpileGraph.topple`,
  `PaperLib.ProbabilityTheory.SandpileGraph.topple_comm`,
  `PaperLib.ProbabilityTheory.SandpileGraph.IsStable`,
  `PaperLib.ProbabilityTheory.SandpileGraph.StableConfig`,
  `PaperLib.ProbabilityTheory.SandpileGraph.maxConfig`,
  `PaperLib.ProbabilityTheory.SandpileGraph.natTopple`,
  `PaperLib.ProbabilityTheory.SandpileGraph.applySeq`,
  `PaperLib.ProbabilityTheory.SandpileGraph.IsLegalTopplingSeq`,
  `PaperLib.ProbabilityTheory.SandpileGraph.IsStabilizing`,
  `PaperLib.ProbabilityTheory.SandpileGraph.exists_isStabilizing`,
  `PaperLib.ProbabilityTheory.SandpileGraph.count_le_of_isLegalTopplingSeq_of_isStabilizing`,
  `PaperLib.ProbabilityTheory.SandpileGraph.exists_complete_legalTopplingSeq`,
  `PaperLib.ProbabilityTheory.SandpileGraph.odometer`,
  `PaperLib.ProbabilityTheory.SandpileGraph.stabilize`,
  `PaperLib.ProbabilityTheory.SandpileGraph.odometer_isStabilizing`,
  `PaperLib.ProbabilityTheory.SandpileGraph.odometer_le_of_isStabilizing`,
  `PaperLib.ProbabilityTheory.SandpileGraph.avalanche`,
  `PaperLib.ProbabilityTheory.SandpileGraph.stabilize_add_left`,
  `PaperLib.ProbabilityTheory.SandpileGraph.odometer_add_left`,
  `PaperLib.ProbabilityTheory.triangleSandpileGraph`.
-/

public section

open scoped BigOperators
open Finset Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Sandpile Multigraphs and Support Simple Graphs -/

/-- A loopless undirected multigraph on `Option V` with distinguished sink `none` and interior
vertices `some v` (`v : V`), whose underlying support simple graph is connected. -/
@[ext]
structure SandpileGraph (V : Type*) where
  /-- Edge multiplicity between vertices in `Option V`, where `none` is the sink. -/
  mult : Option V → Option V → ℕ
  /-- Edge multiplicity is symmetric. -/
  symm : ∀ u w, mult u w = mult w u
  /-- Every vertex has zero self-loop multiplicity. -/
  loopless : ∀ u, mult u u = 0
  /-- The underlying support simple graph `{u, w | 0 < mult u w}` on `Option V` is connected. -/
  connected :
    ({ Adj := fun u w ↦ 0 < mult u w, symm := ⟨fun u w h ↦ symm u w ▸ h⟩,
       loopless := ⟨fun u h ↦ by simp [loopless u] at h⟩ } :
      _root_.SimpleGraph (Option V)).Connected

namespace SandpileGraph
section Basic
variable {V : Type*}

@[simp, grind =] theorem mult_self (G : SandpileGraph V) (u : Option V) : G.mult u u = 0 :=
  G.loopless u

theorem mult_comm (G : SandpileGraph V) (u w : Option V) : G.mult u w = G.mult w u := G.symm u w

/-- The support simple graph on `Option V`, with `u` and `w` adjacent iff `0 < G.mult u w`. -/
@[expose] def supportGraph (G : SandpileGraph V) : _root_.SimpleGraph (Option V) where
  Adj u w := 0 < G.mult u w
  symm := ⟨fun u w h ↦ G.symm u w ▸ h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

theorem supportGraph_def (G : SandpileGraph V) :
    G.supportGraph =
      { Adj := fun u w ↦ 0 < G.mult u w, symm := ⟨fun u w h ↦ G.symm u w ▸ h⟩,
        loopless := ⟨fun _ h ↦ by simp at h⟩ } := rfl

@[simp, grind =] theorem supportGraph_adj (G : SandpileGraph V) (u w : Option V) :
    G.supportGraph.Adj u w ↔ 0 < G.mult u w := Iff.rfl

/-- Decidability of adjacency in `G.supportGraph` from natural-number multiplicity positivity. -/
instance instDecidableRelSupportGraphAdj (G : SandpileGraph V) :
    DecidableRel G.supportGraph.Adj := fun u w ↦ inferInstanceAs (Decidable (0 < G.mult u w))

/-- The support simple graph of a sandpile graph is connected. -/
theorem supportGraph_connected (G : SandpileGraph V) : G.supportGraph.Connected := G.connected

private lemma const_along_walk {G : SandpileGraph V} {f : Option V → ℝ}
    (hf : ∀ u w : Option V, G.supportGraph.Adj u w → f u = f w) :
    ∀ {u w : Option V}, G.supportGraph.Walk u w → f u = f w
  | _, _, .nil => rfl
  | u, _, .cons (v := v) hadj p => (hf u v hadj).trans (const_along_walk hf p)

private lemma walk_no_sink_of_closed_min {G : SandpileGraph V} {S : Set V}
    (hno_sink : ∀ v ∈ S, ¬ G.supportGraph.Adj (some v) none)
    (hclosed : ∀ v ∈ S, ∀ w : V, G.supportGraph.Adj (some v) (some w) → w ∈ S)
    {u w : Option V} (q : G.supportGraph.Walk u w) :
    (∃ v : V, v ∈ S ∧ u = some v) → w ≠ none := by
  induction q with
  | nil => rintro ⟨v, _, rfl⟩; exact Option.some_ne_none v
  | @cons _ y _ hadj _ ih =>
    rintro ⟨v, hvS, rfl⟩; cases y with
    | none => exact (hno_sink v hvS hadj).elim
    | some y' => exact ih ⟨y', ⟨hclosed v hvS y' hadj, rfl⟩⟩

/-- Construct a unit-multiplicity `SandpileGraph V` from a connected `SimpleGraph (Option V)`. -/
@[expose] def ofSimpleGraph (H : _root_.SimpleGraph (Option V)) [DecidableRel H.Adj]
    (hH : H.Connected) : SandpileGraph V where
  mult u w := if H.Adj u w then 1 else 0
  symm u w := by simp [H.adj_comm]
  loopless u := by simp
  connected := by convert hH using 1; ext u w; by_cases h : H.Adj u w <;> simp [h]

theorem ofSimpleGraph_def (H : _root_.SimpleGraph (Option V)) [DecidableRel H.Adj]
    (hH : H.Connected) :
    ofSimpleGraph H hH =
      { mult := fun u w ↦ if H.Adj u w then 1 else 0, symm := fun u w ↦ by simp [H.adj_comm],
        loopless := fun u ↦ by simp, connected := (ofSimpleGraph H hH).connected } := rfl

@[simp, grind =] theorem ofSimpleGraph_mult (H : _root_.SimpleGraph (Option V))
    [DecidableRel H.Adj] (hH : H.Connected) (u w : Option V) :
    (ofSimpleGraph H hH).mult u w = if H.Adj u w then 1 else 0 := rfl

@[simp, grind =] theorem ofSimpleGraph_supportGraph (H : _root_.SimpleGraph (Option V))
    [DecidableRel H.Adj] (hH : H.Connected) : (ofSimpleGraph H hH).supportGraph = H := by
  ext u w; by_cases h : H.Adj u w <;> simp [h]

end Basic

/-! ### Degrees, Stable Configurations, and Maximal Configuration -/

section DegreeAndStability
variable {V : Type*} [Fintype V]

/-- Total degree of a vertex `u : Option V` in `G`, summing edge multiplicities over `Option V`. -/
@[expose] def deg (G : SandpileGraph V) (u : Option V) : ℕ := ∑ w : Option V, G.mult u w

theorem deg_def (G : SandpileGraph V) (u : Option V) : G.deg u = ∑ w : Option V, G.mult u w := rfl

/-- Decomposition of `G.deg (some v)` into sink multiplicity plus interior multiplicities. -/
theorem deg_some_eq_add_sum (G : SandpileGraph V) (v : V) :
    G.deg (some v) = G.mult (some v) none + ∑ w : V, G.mult (some v) (some w) := by
  rw [deg_def, Fintype.sum_option]

/-- Every interior vertex `v : V` has strictly positive degree in `G`. -/
theorem deg_some_pos (G : SandpileGraph V) (v : V) : 0 < G.deg (some v) := by
  obtain ⟨p⟩ := G.supportGraph_connected.preconnected (some v) none
  cases p with | @cons _ w _ hadj _ =>
    exact lt_of_lt_of_le hadj (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w))

@[simp, grind =] theorem ofSimpleGraph_deg (H : _root_.SimpleGraph (Option V)) [DecidableRel H.Adj]
    (hH : H.Connected) (u : Option V) : (ofSimpleGraph H hH).deg u = H.degree u := by
  classical
  rw [deg_def, ← H.card_neighborFinset_eq_degree]; simp only [ofSimpleGraph_mult]
  have hsub : (∑ w ∈ H.neighborFinset u, (if H.Adj u w then 1 else 0)) =
      ∑ w : Option V, (if H.Adj u w then 1 else 0) :=
    Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by
      rw [H.mem_neighborFinset] at hw; simp [hw]
  have hones : (∑ w ∈ H.neighborFinset u, (if H.Adj u w then 1 else 0)) =
      ∑ _w ∈ H.neighborFinset u, 1 :=
    Finset.sum_congr rfl fun w hw ↦ by rw [H.mem_neighborFinset] at hw; simp [hw]
  rw [← hsub, hones, Finset.sum_const, smul_eq_mul, mul_one]

/-- A configuration `σ : V → ℕ` is stable if `σ v < G.deg (some v)` for all `v : V`. -/
@[expose] def IsStable (G : SandpileGraph V) (σ : V → ℕ) : Prop := ∀ v : V, σ v < G.deg (some v)

theorem isStable_def (G : SandpileGraph V) (σ : V → ℕ) :
    G.IsStable σ = (∀ v : V, σ v < G.deg (some v)) := rfl

theorem isStable_iff (G : SandpileGraph V) (σ : V → ℕ) :
    G.IsStable σ ↔ ∀ v : V, σ v < G.deg (some v) := Iff.rfl

/-- Decidability of `G.IsStable σ` on a finite vertex type. -/
instance instDecidablePredIsStable (G : SandpileGraph V) : DecidablePred G.IsStable :=
  fun σ ↦ inferInstanceAs (Decidable (∀ v : V, σ v < G.deg (some v)))

/-- The type of stable sandpile configurations on `G`. -/
abbrev StableConfig (G : SandpileGraph V) : Type _ := {σ : V → ℕ // G.IsStable σ}

/-- Explicit equivalence between `G.StableConfig` and `∀ v : V, Fin (G.deg (some v))`. -/
def stableConfigEquivPiFin (G : SandpileGraph V) :
    G.StableConfig ≃ ∀ v : V, Fin (G.deg (some v)) where
  toFun σ v := ⟨σ.1 v, σ.2 v⟩
  invFun f := ⟨fun v ↦ (f v).1, fun v ↦ (f v).2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Fin.ext rfl

@[simp, grind =] theorem stableConfigEquivPiFin_apply (G : SandpileGraph V) (σ : G.StableConfig)
    (v : V) : (G.stableConfigEquivPiFin σ v).1 = σ.1 v := by rfl

@[simp, grind =] theorem stableConfigEquivPiFin_symm_apply (G : SandpileGraph V)
    (f : ∀ v : V, Fin (G.deg (some v))) (v : V) :
    (G.stableConfigEquivPiFin.symm f).1 v = (f v).1 := by rfl

/-- Decidable equality on `G.StableConfig`. -/
instance instDecidableEqStableConfig (G : SandpileGraph V) :
    DecidableEq G.StableConfig :=
  G.stableConfigEquivPiFin.decidableEq

/-- The maximal (saturated) stable sandpile configuration `v ↦ G.deg (some v) - 1`. -/
@[expose] def maxConfig (G : SandpileGraph V) : G.StableConfig :=
  ⟨fun v ↦ G.deg (some v) - 1, fun v ↦ Nat.sub_lt (G.deg_some_pos v) Nat.one_pos⟩

theorem maxConfig_def (G : SandpileGraph V) :
    G.maxConfig =
      ⟨fun v ↦ G.deg (some v) - 1, fun v ↦ Nat.sub_lt (G.deg_some_pos v) Nat.one_pos⟩ := rfl

@[simp, grind =] theorem maxConfig_val_apply (G : SandpileGraph V) (v : V) :
    G.maxConfig.1 v = G.deg (some v) - 1 := rfl

/-- `G.StableConfig` is inhabited by `G.maxConfig`. -/
instance instInhabitedStableConfig (G : SandpileGraph V) :
    Inhabited G.StableConfig := ⟨G.maxConfig⟩

end DegreeAndStability
end SandpileGraph
end PaperLib.ProbabilityTheory

/-! ### Wired Sandpile Graph of a Locally Finite Simple Graph -/

namespace PaperLib.SimpleGraph
open PaperLib.ProbabilityTheory
section Wired
variable {W : Type*}

private lemma ite_adj_symm (H : _root_.SimpleGraph W) (x y : W) :
    @ite _ (H.Adj x y) (Classical.propDecidable _) 1 0 =
      @ite _ (H.Adj y x) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases h : H.Adj x y
  · simp [h, h.symm]
  · have h' : ¬ H.Adj y x := fun hyx ↦ h hyx.symm; simp [h, h']

private lemma wired_walk_reaches_sink {H : _root_.SimpleGraph W} [H.LocallyFinite] {S : Finset W}
    {m : Option S → Option S → ℕ} (hsym : ∀ a b, m a b = m b a) (hloop : ∀ a, m a a = 0)
    (hss : ∀ x y : S, H.Adj x.1 y.1 → 0 < m (some x) (some y))
    (hsn : ∀ x : S, (∃ w ∈ H.neighborFinset x.1, w ∉ S) → 0 < m (some x) none) :
    ∀ {u z : W}, H.Walk u z → (hu : u ∈ S) → z ∉ S →
      ({ Adj := fun a b ↦ 0 < m a b, symm := ⟨fun a b h ↦ hsym a b ▸ h⟩,
         loopless := ⟨fun a h ↦ by simp [hloop a] at h⟩ } :
        _root_.SimpleGraph (Option S)).Reachable (some ⟨u, hu⟩) none
  | _, _, .nil, hu, hz => (hz hu).elim
  | u, _, .cons (v := w) hadj q, hu, hz => by
    by_cases hw : w ∈ S
    · exact (_root_.SimpleGraph.Adj.reachable (hss ⟨u, hu⟩ ⟨w, hw⟩ hadj)).trans
        (wired_walk_reaches_sink hsym hloop hss hsn q hw hz)
    · exact _root_.SimpleGraph.Adj.reachable
        (hsn ⟨u, hu⟩ ⟨w, (H.mem_neighborFinset u w).mpr hadj, hw⟩)

/-- The wired sandpile multigraph on a finite subset `S : Finset W` of a connected locally finite
simple graph `H : SimpleGraph W` with nonempty complement, collapsing `W \ S` into `none`. -/
noncomputable def wiredSandpileGraph (H : _root_.SimpleGraph W) [H.LocallyFinite]
    (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty) :
    PaperLib.ProbabilityTheory.SandpileGraph S where
  mult u w := match u, w with
    | some x, some y => @ite _ (H.Adj x.1 y.1) (Classical.propDecidable _) 1 0
    | some x, none => (@Finset.filter W (· ∉ S) (Classical.decPred _) (H.neighborFinset x.1)).card
    | none, some x => (@Finset.filter W (· ∉ S) (Classical.decPred _) (H.neighborFinset x.1)).card
    | none, none => 0
  symm u w := by
    cases u with
    | none => cases w <;> rfl
    | some x => cases w with | none => rfl | some y => exact ite_adj_symm H x.1 y.1
  loopless u := by cases u <;> simp
  connected := by
    classical
    let m : Option S → Option S → ℕ := fun u w ↦ match u, w with
      | some x, some y => @ite _ (H.Adj x.1 y.1) (Classical.propDecidable _) 1 0
      | some x, none => (@Finset.filter W (· ∉ S) (Classical.decPred _) (H.neighborFinset x.1)).card
      | none, some x => (@Finset.filter W (· ∉ S) (Classical.decPred _) (H.neighborFinset x.1)).card
      | none, none => 0
    have hsym : ∀ a b, m a b = m b a := fun a b ↦ by
      cases a with
      | none => cases b <;> rfl
      | some x => cases b with | none => rfl | some y => exact ite_adj_symm H x.1 y.1
    have hloop : ∀ a, m a a = 0 := fun a ↦ by cases a <;> simp [m]
    refine ⟨fun u w ↦ ?_⟩
    obtain ⟨z, hz⟩ := hcompl
    have hzS : z ∉ S := by simpa using hz
    have hreach : ∀ a : Option S,
        ({ Adj := fun a b ↦ 0 < m a b, symm := ⟨fun a b h ↦ hsym a b ▸ h⟩,
           loopless := ⟨fun a h ↦ by simp [hloop a] at h⟩ } :
          _root_.SimpleGraph (Option S)).Reachable a none := fun a ↦ by
      cases a with
      | none => exact _root_.SimpleGraph.Reachable.refl none
      | some x =>
        obtain ⟨p⟩ := hconn.preconnected x.1 z
        exact wired_walk_reaches_sink hsym hloop (fun a b hab ↦ by simp [m, hab])
          (fun a ⟨y, hy1, hy2⟩ ↦ Finset.card_pos.mpr
            ⟨y, (@Finset.mem_filter W (· ∉ S) (Classical.decPred _) _ y).mpr ⟨hy1, hy2⟩⟩) p x.2 hzS
    exact (hreach u).trans (hreach w).symm

@[simp, grind =] theorem wiredSandpileGraph_mult_some_some (H : _root_.SimpleGraph W)
    [H.LocallyFinite] (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty)
    (x y : S) [Decidable (H.Adj x.1 y.1)] :
    (wiredSandpileGraph H hconn S hcompl).mult (some x) (some y) =
      if H.Adj x.1 y.1 then 1 else 0 := by dsimp [wiredSandpileGraph]; congr 1

theorem wiredSandpileGraph_mult_some_some_of_adj (H : _root_.SimpleGraph W) [H.LocallyFinite]
    (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty)
    {x y : S} (h : H.Adj x.1 y.1) :
    (wiredSandpileGraph H hconn S hcompl).mult (some x) (some y) = 1 := by classical simp [h]

theorem wiredSandpileGraph_mult_some_some_of_not_adj (H : _root_.SimpleGraph W) [H.LocallyFinite]
    (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty)
    {x y : S} (h : ¬ H.Adj x.1 y.1) :
    (wiredSandpileGraph H hconn S hcompl).mult (some x) (some y) = 0 := by classical simp [h]

@[simp, grind =] theorem wiredSandpileGraph_mult_some_none (H : _root_.SimpleGraph W)
    [H.LocallyFinite] (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty)
    (x : S) [DecidablePred (· ∉ S)] :
    (wiredSandpileGraph H hconn S hcompl).mult (some x) none =
      ((H.neighborFinset x.1).filter (· ∉ S)).card := by dsimp [wiredSandpileGraph]; congr 2

@[simp, grind =] theorem wiredSandpileGraph_mult_none_some (H : _root_.SimpleGraph W)
    [H.LocallyFinite] (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty)
    (x : S) [DecidablePred (· ∉ S)] :
    (wiredSandpileGraph H hconn S hcompl).mult none (some x) =
      ((H.neighborFinset x.1).filter (· ∉ S)).card := by dsimp [wiredSandpileGraph]; congr 2

@[grind =] theorem wiredSandpileGraph_mult_none_none (H : _root_.SimpleGraph W)
    [H.LocallyFinite] (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty) :
    (wiredSandpileGraph H hconn S hcompl).mult none none = 0 := by rfl

/-- Collapsing `W \ S` into the sink preserves the degree of every interior vertex `x : S`. -/
@[simp, grind =] theorem wiredSandpileGraph_deg_some (H : _root_.SimpleGraph W) [H.LocallyFinite]
    (hconn : H.Connected) (S : Finset W) (hcompl : ((S : Set W)ᶜ).Nonempty) (x : S) :
    (wiredSandpileGraph H hconn S hcompl).deg (some x) = H.degree x.1 := by
  classical
  rw [SandpileGraph.deg_some_eq_add_sum, wiredSandpileGraph_mult_some_none]
  have hsum : (∑ y : S, (wiredSandpileGraph H hconn S hcompl).mult (some x) (some y)) =
      ((H.neighborFinset x.1).filter (· ∈ S)).card := by
    simp only [wiredSandpileGraph_mult_some_some]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun y ↦ if H.Adj x.1 y then 1 else 0),
      ← Finset.card_filter]
    congr 1; ext y; simp [H.mem_neighborFinset, and_comm]
  rw [hsum, add_comm, Finset.card_filter_add_card_filter_not, H.card_neighborFinset_eq_degree]

end Wired
end PaperLib.SimpleGraph

namespace PaperLib.ProbabilityTheory
namespace SandpileGraph

/-! ### Full and Reduced Graph Laplacians -/

section Laplacian
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite-type instance on `G.StableConfig` via `stableConfigEquivPiFin`. -/
instance instFintypeStableConfig (G : SandpileGraph V) : Fintype G.StableConfig :=
  Fintype.ofEquiv (∀ v : V, Fin (G.deg (some v))) G.stableConfigEquivPiFin.symm

/-- The cardinality of `G.StableConfig` equals the product of interior vertex degrees. -/
theorem card_stableConfig (G : SandpileGraph V) :
    Fintype.card G.StableConfig = ∏ v : V, G.deg (some v) := by
  rw [Fintype.card_congr G.stableConfigEquivPiFin, Fintype.card_pi]; simp

/-- Full integer graph Laplacian of `G` on `Option V`. -/
def lapMatrix (G : SandpileGraph V) : Matrix (Option V) (Option V) ℤ :=
  Matrix.of fun u w ↦ if u = w then (G.deg u : ℤ) else -(G.mult u w : ℤ)

theorem lapMatrix_def (G : SandpileGraph V) :
    G.lapMatrix = Matrix.of fun u w ↦ if u = w then (G.deg u : ℤ) else -(G.mult u w : ℤ) := by rfl

theorem lapMatrix_apply (G : SandpileGraph V) (u w : Option V) :
    G.lapMatrix u w = if u = w then (G.deg u : ℤ) else -(G.mult u w : ℤ) := by rfl

@[simp, grind =] theorem lapMatrix_apply_self (G : SandpileGraph V) (u : Option V) :
    G.lapMatrix u u = (G.deg u : ℤ) := by simp [lapMatrix_apply]

@[simp, grind =] theorem lapMatrix_apply_of_ne (G : SandpileGraph V) {u w : Option V} (h : u ≠ w) :
    G.lapMatrix u w = -(G.mult u w : ℤ) := by simp [lapMatrix_apply, h]

/-- Uniform loopless formula for `G.lapMatrix u w` without case splitting on `u = w`. -/
theorem lapMatrix_apply_eq_sub (G : SandpileGraph V) (u w : Option V) :
    G.lapMatrix u w = (if u = w then (G.deg u : ℤ) else 0) - (G.mult u w : ℤ) := by
  by_cases h : u = w <;> simp [h]

/-- The full integer Laplacian `G.lapMatrix` is symmetric. -/
theorem lapMatrix_isSymm (G : SandpileGraph V) : G.lapMatrix.IsSymm := by
  ext u w; by_cases h : u = w
  · subst h; rfl
  · simp [Matrix.transpose_apply, h, Ne.symm h, G.mult_comm]

/-- Reduced integer graph Laplacian of `G` on `V`, deleting row and column `none`. -/
def reducedLapMatrix (G : SandpileGraph V) : Matrix V V ℤ := G.lapMatrix.submatrix some some

theorem reducedLapMatrix_def (G : SandpileGraph V) :
    G.reducedLapMatrix = G.lapMatrix.submatrix some some := by rfl

theorem reducedLapMatrix_apply (G : SandpileGraph V) (u w : V) :
    G.reducedLapMatrix u w =
      if u = w then (G.deg (some u) : ℤ) else -(G.mult (some u) (some w) : ℤ) := by
  simp [reducedLapMatrix_def, lapMatrix_apply]

@[simp, grind =] theorem reducedLapMatrix_apply_self (G : SandpileGraph V) (v : V) :
    G.reducedLapMatrix v v = (G.deg (some v) : ℤ) := by simp [reducedLapMatrix_apply]

@[simp, grind =] theorem reducedLapMatrix_apply_of_ne (G : SandpileGraph V) {u w : V} (h : u ≠ w) :
    G.reducedLapMatrix u w = -(G.mult (some u) (some w) : ℤ) := by
  simp [reducedLapMatrix_apply, h]

/-- Uniform loopless formula for `G.reducedLapMatrix u w`. -/
theorem reducedLapMatrix_apply_eq_sub (G : SandpileGraph V) (u w : V) :
    G.reducedLapMatrix u w =
      (if u = w then (G.deg (some u) : ℤ) else 0) - (G.mult (some u) (some w) : ℤ) := by
  by_cases h : u = w <;> simp [h]

/-- Explicit expansion of `(G.reducedLapMatrix *ᵥ z) v` for any `z : V → ℤ`. -/
theorem reducedLapMatrix_mulVec_apply (G : SandpileGraph V) (z : V → ℤ) (v : V) :
    (G.reducedLapMatrix *ᵥ z) v =
      (G.deg (some v) : ℤ) * z v - ∑ w : V, (G.mult (some v) (some w) : ℤ) * z w := by
  simp only [Matrix.mulVec, dotProduct, reducedLapMatrix_apply_eq_sub, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

@[simp] theorem ofSimpleGraph_lapMatrix (H : _root_.SimpleGraph (Option V)) [DecidableRel H.Adj]
    (hH : H.Connected) : (ofSimpleGraph H hH).lapMatrix = H.lapMatrix ℤ := by
  ext u w; by_cases h : u = w
  · subst h
    simp [_root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix,
      _root_.SimpleGraph.adjMatrix_apply]
  · simp [_root_.SimpleGraph.lapMatrix, _root_.SimpleGraph.degMatrix,
      _root_.SimpleGraph.adjMatrix_apply, h]

@[simp] theorem ofSimpleGraph_reducedLapMatrix (H : _root_.SimpleGraph (Option V))
    [DecidableRel H.Adj] (hH : H.Connected) :
    (ofSimpleGraph H hH).reducedLapMatrix = (H.lapMatrix ℤ).submatrix some some := by
  rw [reducedLapMatrix_def, ofSimpleGraph_lapMatrix]

/-- The reduced Laplacian matrix `G.reducedLapMatrix` is symmetric. -/
theorem reducedLapMatrix_isSymm (G : SandpileGraph V) : G.reducedLapMatrix.IsSymm := by
  ext u w; exact congrFun (congrFun G.lapMatrix_isSymm (some u)) (some w)

/-- Applying `G.reducedLapMatrix` to `1` yields the sink-multiplicity vector. -/
@[simp, grind =] theorem reducedLapMatrix_mulVec_one (G : SandpileGraph V) (v : V) :
    (G.reducedLapMatrix *ᵥ 1) v = (G.mult (some v) none : ℤ) := by
  rw [reducedLapMatrix_mulVec_apply, G.deg_some_eq_add_sum v]
  simp only [Pi.one_apply, mul_one]; push_cast; ring

/-- Dirichlet energy identity for the real-cast reduced Laplacian of `G`, extending `x : V → ℝ`
by `0` at the sink `none`. -/
theorem two_mul_dotProduct_reducedLapMatrix_mulVec (G : SandpileGraph V) (x : V → ℝ) :
    2 * (x ⬝ᵥ (G.reducedLapMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x)) =
      ∑ u : Option V, ∑ w : Option V,
        (G.mult u w : ℝ) * (Option.elim' 0 x u - Option.elim' 0 x w) ^ 2 := by
  set xOpt : Option V → ℝ := Option.elim' 0 x
  have hsq : ∀ u w : Option V, (G.mult u w : ℝ) * (xOpt u - xOpt w) ^ 2 =
      (G.mult u w : ℝ) * xOpt u ^ 2 + (G.mult u w : ℝ) * xOpt w ^ 2 -
        2 * ((G.mult u w : ℝ) * xOpt u * xOpt w) := fun _ _ ↦ by ring
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ u : Option V, ∑ w : Option V, (G.mult u w : ℝ) * xOpt u ^ 2) =
      ∑ v : V, (G.deg (some v) : ℝ) * x v ^ 2 := by
    have hinner : ∀ u : Option V,
        (∑ w : Option V, (G.mult u w : ℝ) * xOpt u ^ 2) = (G.deg u : ℝ) * xOpt u ^ 2 := fun u ↦ by
      rw [← Finset.sum_mul, deg_def]; push_cast; rfl
    simp_rw [hinner]; simp [Fintype.sum_option, xOpt]
  have h2 : (∑ u : Option V, ∑ w : Option V, (G.mult u w : ℝ) * xOpt w ^ 2) =
      ∑ v : V, (G.deg (some v) : ℝ) * x v ^ 2 := by
    rw [Finset.sum_comm]; simp_rw [G.mult_comm _ _]; exact h1
  have h3 : (∑ u : Option V, ∑ w : Option V, 2 * ((G.mult u w : ℝ) * xOpt u * xOpt w)) =
      2 * ∑ v : V, ∑ w : V, (G.mult (some v) (some w) : ℝ) * x v * x w := by
    simp_rw [← Finset.mul_sum]; simp [Fintype.sum_option, xOpt]
  rw [h1, h2, h3]
  have hmul : ∀ v : V, (G.reducedLapMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x) v =
      (G.deg (some v) : ℝ) * x v - ∑ w : V, (G.mult (some v) (some w) : ℝ) * x w := fun v ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, reducedLapMatrix_apply_eq_sub,
      Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib]
    congr 1; simp [apply_ite (Int.cast : ℤ → ℝ), ite_mul]
  simp only [dotProduct, hmul, mul_sub, Finset.sum_sub_distrib]
  have hdiag : ∀ v : V, x v * ((G.deg (some v) : ℝ) * x v) = (G.deg (some v) : ℝ) * x v ^ 2 :=
    fun _ ↦ by ring
  have hoff : ∀ v : V, x v * ∑ w : V, (G.mult (some v) (some w) : ℝ) * x w =
      ∑ w : V, (G.mult (some v) (some w) : ℝ) * x v * x w := fun v ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hdiag, hoff]; ring

/-- Over `ℝ`, the reduced Laplacian `G.reducedLapMatrix` is symmetric positive definite. -/
theorem reducedLapMatrix_posDef (G : SandpileGraph V) :
    (G.reducedLapMatrix.map (Int.cast : ℤ → ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext u w
    simpa using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun G.reducedLapMatrix_isSymm u) w)
  · rw [star_trivial]
    have hdir := G.two_mul_dotProduct_reducedLapMatrix_mulVec x
    have hnn_term : ∀ u w : Option V,
        0 ≤ (G.mult u w : ℝ) * (Option.elim' 0 x u - Option.elim' 0 x w) ^ 2 :=
      fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have hnn_sum := Finset.sum_nonneg fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦ hnn_term u w
    refine lt_of_le_of_ne (by linarith) fun heq ↦ hx <| funext fun v ↦ ?_
    have hall1 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun w _ ↦ hnn_term u w).mp (by linarith)
    have hadj_eq : ∀ u w : Option V, G.supportGraph.Adj u w →
        Option.elim' 0 x u = Option.elim' 0 x w := fun u w hadj ↦ by
      have hall2 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hnn_term u z).mp
        (hall1 u (Finset.mem_univ u)) w (Finset.mem_univ w)
      have hmpos : (G.mult u w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hadj)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hall2).resolve_left hmpos))
    obtain ⟨p⟩ := G.supportGraph_connected.preconnected (some v) none
    simpa using const_along_walk hadj_eq p

/-- The integer reduced Laplacian `G.reducedLapMatrix` has strictly positive determinant. -/
theorem reducedLapMatrix_det_pos (G : SandpileGraph V) : 0 < G.reducedLapMatrix.det := by
  have hpos := G.reducedLapMatrix_posDef.det_pos
  rw [show (G.reducedLapMatrix.map (Int.cast : ℤ → ℝ)).det = (G.reducedLapMatrix.det : ℝ) from by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) G.reducedLapMatrix).symm] at hpos
  exact_mod_cast hpos

/-- Matrix-vector multiplication by `G.reducedLapMatrix` on `V → ℤ` is injective. -/
theorem reducedLapMatrix_mulVec_injective (G : SandpileGraph V) :
    Function.Injective G.reducedLapMatrix.mulVec := fun x y hxy ↦ by
  have hdet : G.reducedLapMatrix.det ≠ 0 := G.reducedLapMatrix_det_pos.ne'
  have hmul : G.reducedLapMatrix.det • (x - y) = 0 := by
    rw [← Matrix.one_mulVec (x - y), ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, sub_eq_zero.mpr hxy, Matrix.mulVec_zero]
  exact sub_eq_zero.mp <| funext fun v ↦ by
    have hv := congrFun hmul v
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hv
    exact hv.resolve_left hdet

/-- Discrete minimum principle for `G.reducedLapMatrix`: if `0 ≤ (G.reducedLapMatrix *ᵥ z) v` for
all `v : V`, then `0 ≤ z v` for all `v : V`. -/
theorem nonneg_of_reducedLapMatrix_mulVec_nonneg (G : SandpileGraph V) {z : V → ℤ}
    (hz : ∀ v : V, 0 ≤ (G.reducedLapMatrix *ᵥ z) v) (v : V) : 0 ≤ z v := by
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_min_image Finset.univ z ⟨v, Finset.mem_univ v⟩
  set m := z v₀
  suffices hm : 0 ≤ m from le_trans hm (hv₀ v (Finset.mem_univ v))
  by_contra hneg; push Not at hneg
  let S : Set V := { u : V | z u = m }
  have hv₀S : v₀ ∈ S := rfl
  have hstep : ∀ u ∈ S, G.mult (some u) none = 0 ∧
      ∀ w : V, 0 < G.mult (some u) (some w) → w ∈ S := fun u huS ↦ by
    have hu_eq : z u = m := huS
    have hlap := hz u
    rw [G.reducedLapMatrix_mulVec_apply, hu_eq, G.deg_some_eq_add_sum] at hlap; push_cast at hlap
    have hrew : (G.mult (some u) none : ℤ) * m -
        ∑ w : V, (G.mult (some u) (some w) : ℤ) * (z w - m) =
        ((G.mult (some u) none : ℤ) + ∑ w : V, (G.mult (some u) (some w) : ℤ)) * m -
          ∑ w : V, (G.mult (some u) (some w) : ℤ) * z w := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [← hrew] at hlap
    have hterm_nn : ∀ w : V, 0 ≤ (G.mult (some u) (some w) : ℤ) * (z w - m) := fun w ↦
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hv₀ w (Finset.mem_univ w)))
    have hsum_nn := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦ hterm_nn w
    have h1_le := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (G.mult (some u) none)) hneg.le
    have h1_zero : (G.mult (some u) none : ℤ) * m = 0 := by linarith
    have hmult_none : G.mult (some u) none = 0 := by
      rcases mul_eq_zero.mp h1_zero with hc | hm0
      · exact Nat.cast_injective hc
      · omega
    refine ⟨hmult_none, fun w hw ↦ ?_⟩
    have hw0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hterm_nn x).mp (by linarith) w
      (Finset.mem_univ w)
    have hzm := (mul_eq_zero.mp hw0).resolve_left (by exact_mod_cast hw.ne')
    change z w = m; linarith
  obtain ⟨p⟩ := G.supportGraph_connected.preconnected (some v₀) none
  exact walk_no_sink_of_closed_min
    (fun u hu hadj ↦ by simp [(hstep u hu).1] at hadj)
    (fun u hu w hadj ↦ (hstep u hu).2 w hadj) p ⟨v₀, hv₀S, rfl⟩ rfl

/-- Existence of `u₀ : V → ℕ` whose reduced Laplacian is strictly positive everywhere on `V`. -/
theorem exists_pos_reducedLapMatrix_mulVec (G : SandpileGraph V) :
    ∃ u₀ : V → ℕ, ∀ v : V, 0 < (G.reducedLapMatrix *ᵥ (fun w ↦ (u₀ w : ℤ))) v := by
  let z : V → ℤ := G.reducedLapMatrix.adjugate *ᵥ 1
  have hz_pos : ∀ v : V, 0 < (G.reducedLapMatrix *ᵥ z) v := fun v ↦ by
    change 0 < (G.reducedLapMatrix *ᵥ (G.reducedLapMatrix.adjugate *ᵥ 1)) v
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    simpa using G.reducedLapMatrix_det_pos
  have hz_nn : ∀ w : V, 0 ≤ z w :=
    G.nonneg_of_reducedLapMatrix_mulVec_nonneg fun v ↦ (hz_pos v).le
  refine ⟨fun w ↦ (z w).toNat, fun v ↦ ?_⟩
  rw [show (fun w ↦ (((z w).toNat : ℕ) : ℤ)) = z from
    funext fun w ↦ Int.toNat_of_nonneg (hz_nn w)]
  exact hz_pos v

end Laplacian

/-! ### Toppling Operators, Legal Sequences, and the Least Action Principle -/

section Stabilization
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integer toppling operator at vertex `v : V` on `σ : V → ℤ`. -/
def topple (G : SandpileGraph V) (v : V) (σ : V → ℤ) : V → ℤ :=
  fun u ↦ σ u - (G.reducedLapMatrix *ᵥ Pi.single v 1) u

theorem topple_def (G : SandpileGraph V) (v : V) (σ : V → ℤ) :
    G.topple v σ = fun u ↦ σ u - (G.reducedLapMatrix *ᵥ Pi.single v 1) u := by rfl

theorem topple_apply (G : SandpileGraph V) (v : V) (σ : V → ℤ) (u : V) :
    G.topple v σ u = σ u - G.reducedLapMatrix u v := by simp [topple_def, Matrix.mulVec_single]

@[simp, grind =] theorem topple_self (G : SandpileGraph V) (v : V) (σ : V → ℤ) :
    G.topple v σ v = σ v - (G.deg (some v) : ℤ) := by rw [topple_apply, reducedLapMatrix_apply_self]

@[simp, grind =] theorem topple_of_ne (G : SandpileGraph V) {v u : V} (h : u ≠ v) (σ : V → ℤ) :
    G.topple v σ u = σ u + (G.mult (some u) (some v) : ℤ) := by
  rw [topple_apply, G.reducedLapMatrix_apply_of_ne h, sub_neg_eq_add]

/-- Abelian property of toppling: any two vertex toppling operators commute. -/
theorem topple_comm (G : SandpileGraph V) (v u : V) (σ : V → ℤ) :
    G.topple v (G.topple u σ) = G.topple u (G.topple v σ) := by
  ext w; simp only [topple_apply]; ring

/-- Natural-valued toppling of vertex `v : V` on `σ : V → ℕ`. -/
def natTopple (G : SandpileGraph V) (v : V) (σ : V → ℕ) : V → ℕ :=
  fun u ↦ if u = v then σ v - G.deg (some v) else σ u + G.mult (some u) (some v)

theorem natTopple_def (G : SandpileGraph V) (v : V) (σ : V → ℕ) :
    G.natTopple v σ =
      fun u ↦ if u = v then σ v - G.deg (some v) else σ u + G.mult (some u) (some v) := by rfl

@[simp, grind =] theorem natTopple_self (G : SandpileGraph V) (v : V) (σ : V → ℕ) :
    G.natTopple v σ v = σ v - G.deg (some v) := by simp [natTopple_def]

@[simp, grind =] theorem natTopple_of_ne (G : SandpileGraph V) {v u : V} (h : u ≠ v) (σ : V → ℕ) :
    G.natTopple v σ u = σ u + G.mult (some u) (some v) := by simp [natTopple_def, h]

/-- When `G.deg (some v) ≤ σ v`, `G.natTopple v σ` casts to `G.topple v (fun w ↦ (σ w : ℤ))`. -/
theorem natTopple_cast_eq_topple (G : SandpileGraph V) {v : V} {σ : V → ℕ}
    (hv : G.deg (some v) ≤ σ v) (u : V) :
    (G.natTopple v σ u : ℤ) = G.topple v (fun w ↦ (σ w : ℤ)) u := by
  by_cases h : u = v
  · subst h; simp [Nat.cast_sub hv]
  · simp [h]

/-- Sequential application of a list of natural topplings from left to right starting at `σ`. -/
def applySeq (G : SandpileGraph V) (σ : V → ℕ) : List V → (V → ℕ)
  | [] => σ
  | v :: l => G.applySeq (G.natTopple v σ) l

@[simp, grind =] theorem applySeq_nil (G : SandpileGraph V) (σ : V → ℕ) :
    G.applySeq σ [] = σ := by rfl

@[simp, grind =] theorem applySeq_cons (G : SandpileGraph V) (σ : V → ℕ) (v : V) (l : List V) :
    G.applySeq σ (v :: l) = G.applySeq (G.natTopple v σ) l := by rfl

@[simp, grind =] theorem applySeq_append (G : SandpileGraph V) (σ : V → ℕ) (l₁ l₂ : List V) :
    G.applySeq σ (l₁ ++ l₂) = G.applySeq (G.applySeq σ l₁) l₂ := by
  induction l₁ generalizing σ with
  | nil => rfl
  | cons v _l₁ ih => exact ih (G.natTopple v σ)

/-- Predicate asserting that `l : List V` is a sequence of legal topplings starting from `σ`. -/
def IsLegalTopplingSeq (G : SandpileGraph V) (σ : V → ℕ) : List V → Prop
  | [] => True
  | v :: l => G.deg (some v) ≤ σ v ∧ G.IsLegalTopplingSeq (G.natTopple v σ) l

@[simp] theorem isLegalTopplingSeq_nil (G : SandpileGraph V) (σ : V → ℕ) :
    G.IsLegalTopplingSeq σ [] := trivial

@[simp, grind =] theorem isLegalTopplingSeq_cons (G : SandpileGraph V) (σ : V → ℕ) (v : V)
    (l : List V) : G.IsLegalTopplingSeq σ (v :: l) ↔
      G.deg (some v) ≤ σ v ∧ G.IsLegalTopplingSeq (G.natTopple v σ) l := Iff.rfl

@[simp, grind =] theorem isLegalTopplingSeq_append (G : SandpileGraph V) (σ : V → ℕ)
    (l₁ l₂ : List V) : G.IsLegalTopplingSeq σ (l₁ ++ l₂) ↔
      G.IsLegalTopplingSeq σ l₁ ∧ G.IsLegalTopplingSeq (G.applySeq σ l₁) l₂ := by
  induction l₁ generalizing σ with
  | nil => simp
  | cons v l₁ ih =>
    rw [List.cons_append, isLegalTopplingSeq_cons, isLegalTopplingSeq_cons, applySeq_cons,
      ih (G.natTopple v σ), and_assoc]

/-- Decidability of `G.IsLegalTopplingSeq σ l`. -/
instance instDecidableIsLegalTopplingSeq (G : SandpileGraph V) :
    ∀ (σ : V → ℕ) (l : List V), Decidable (G.IsLegalTopplingSeq σ l)
  | σ, [] => isTrue (G.isLegalTopplingSeq_nil σ)
  | σ, v :: l =>
    have := G.instDecidableIsLegalTopplingSeq (G.natTopple v σ) l
    decidable_of_iff (G.deg (some v) ≤ σ v ∧ G.IsLegalTopplingSeq (G.natTopple v σ) l)
      (G.isLegalTopplingSeq_cons σ v l).symm

/-- For any legal toppling sequence `l` from `σ`, `G.applySeq σ l` casts to `σ - Δ̃ (count l)`. -/
theorem applySeq_cast_of_isLegalTopplingSeq (G : SandpileGraph V) {σ : V → ℕ} {l : List V}
    (hl : G.IsLegalTopplingSeq σ l) (u : V) :
    (G.applySeq σ l u : ℤ) =
      (σ u : ℤ) - (G.reducedLapMatrix *ᵥ (fun w ↦ (l.count w : ℤ))) u := by
  induction l generalizing σ with
  | nil =>
    rw [applySeq_nil, show (fun w : V ↦ (([].count w : ℕ) : ℤ)) = 0 from funext fun _ ↦ rfl,
      Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
  | cons v l ih =>
    rcases hl with ⟨hv, hl'⟩
    rw [applySeq_cons, ih hl', G.natTopple_cast_eq_topple hv, topple_def]
    have hcnt : (fun w ↦ ((v :: l).count w : ℤ)) = Pi.single v 1 + fun w ↦ (l.count w : ℤ) := by
      ext w; by_cases hw : w = v
      · subst hw; simp [List.count_cons_self, add_comm]
      · simp [List.count_cons_of_ne (Ne.symm hw), Pi.single_eq_of_ne hw]
    rw [hcnt, Matrix.mulVec_add, Pi.add_apply]; ring

/-- A function `u : V → ℕ` is stabilizing for `σ : V → ℕ` if `σ - Δ̃ u < deg` pointwise on `V`. -/
def IsStabilizing (G : SandpileGraph V) (σ u : V → ℕ) : Prop :=
  ∀ v : V, (σ v : ℤ) - (G.reducedLapMatrix *ᵥ (fun w ↦ (u w : ℤ))) v < G.deg (some v)

theorem isStabilizing_def (G : SandpileGraph V) (σ u : V → ℕ) :
    G.IsStabilizing σ u =
      (∀ v : V, (σ v : ℤ) - (G.reducedLapMatrix *ᵥ (fun w ↦ (u w : ℤ))) v < G.deg (some v)) := by
  rfl

theorem isStabilizing_iff (G : SandpileGraph V) (σ u : V → ℕ) :
    G.IsStabilizing σ u ↔
      ∀ v : V, (σ v : ℤ) - (G.reducedLapMatrix *ᵥ (fun w ↦ (u w : ℤ))) v < G.deg (some v) :=
  Iff.rfl

/-- Every sandpile configuration `σ : V → ℕ` admits a stabilizing potential `u : V → ℕ`. -/
theorem exists_isStabilizing (G : SandpileGraph V) (σ : V → ℕ) :
    ∃ u : V → ℕ, G.IsStabilizing σ u := by
  obtain ⟨u₀, hu₀⟩ := G.exists_pos_reducedLapMatrix_mulVec
  let M : ℕ := ∑ w : V, σ w
  refine ⟨fun w ↦ M * u₀ w, fun v ↦ ?_⟩
  rw [show (fun w ↦ ((M * u₀ w : ℕ) : ℤ)) = (M : ℤ) • fun w ↦ (u₀ w : ℤ) from
    funext fun _ ↦ by simp, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hMv : σ v ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have h1 : 1 ≤ (G.reducedLapMatrix *ᵥ (fun w ↦ (u₀ w : ℤ))) v := hu₀ v
  have hMle : (σ v : ℤ) ≤ (M : ℤ) * (G.reducedLapMatrix *ᵥ (fun w ↦ (u₀ w : ℤ))) v := by
    calc (σ v : ℤ) ≤ (M : ℤ) * 1 := by exact_mod_cast (by omega : σ v ≤ M * 1)
      _ ≤ (M : ℤ) * (G.reducedLapMatrix *ᵥ (fun w ↦ (u₀ w : ℤ))) v :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  have hdeg : (0 : ℤ) < G.deg (some v) := by exact_mod_cast G.deg_some_pos v
  linarith

/-- Least Action bound: vertex counts of any legal toppling sequence `l` from `σ` are pointwise
bounded above by every stabilizing potential `u` for `σ`. -/
theorem count_le_of_isLegalTopplingSeq_of_isStabilizing (G : SandpileGraph V) {σ u : V → ℕ}
    {l : List V} (hl : G.IsLegalTopplingSeq σ l) (hu : G.IsStabilizing σ u) (v : V) :
    l.count v ≤ u v := by
  induction l using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton l x ih =>
    rw [isLegalTopplingSeq_append, isLegalTopplingSeq_cons] at hl
    rcases hl with ⟨hl₁, hx_deg, _⟩
    rw [List.count_append]
    by_cases hvx : v = x
    · subst hvx; rw [List.count_cons_self, List.count_nil]
      have hle := ih hl₁ v
      suffices hne : l.count v ≠ u v by omega
      intro heq
      have happ := G.applySeq_cast_of_isLegalTopplingSeq hl₁ v
      rw [G.reducedLapMatrix_mulVec_apply, heq] at happ
      have hsum_le : (∑ w : V, (G.mult (some v) (some w) : ℤ) * (l.count w : ℤ)) ≤
          ∑ w : V, (G.mult (some v) (some w) : ℤ) * (u w : ℤ) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (by exact_mod_cast ih hl₁ w) (Nat.cast_nonneg _)
      have huz := hu v; rw [G.reducedLapMatrix_mulVec_apply] at huz
      have hdeg_le : (G.deg (some v) : ℤ) ≤ (G.applySeq σ l v : ℤ) := by exact_mod_cast hx_deg
      linarith [hdeg_le]
    · rw [List.count_cons_of_ne (Ne.symm hvx), List.count_nil, add_zero]; exact ih hl₁ v

private lemma list_length_eq_sum_count (l : List V) : l.length = ∑ v : V, l.count v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hcnt : ∀ v : V, (x :: l).count v = l.count v + if v = x then 1 else 0 := fun v ↦ by
      by_cases h : v = x
      · subst h; simp [List.count_cons_self]
      · simp [List.count_cons_of_ne (Ne.symm h), h]
    simp_rw [List.length_cons, ih, hcnt, Finset.sum_add_distrib]; simp

private lemma legal_snoc_of_not_isStable (G : SandpileGraph V) {σ u : V → ℕ}
    (hu : G.IsStabilizing σ u) {l : List V} (hl : G.IsLegalTopplingSeq σ l)
    (hs : ¬ G.IsStable (G.applySeq σ l)) :
    ∃ v : V, G.IsLegalTopplingSeq σ (l ++ [v]) ∧ l.length + 1 ≤ ∑ w : V, u w := by
  rw [isStable_iff] at hs; push Not at hs; obtain ⟨v, hv⟩ := hs
  have hl' : G.IsLegalTopplingSeq σ (l ++ [v]) := by
    rw [isLegalTopplingSeq_append]; exact ⟨hl, hv, trivial⟩
  have hlen : (l ++ [v]).length ≤ ∑ w : V, u w := by
    rw [list_length_eq_sum_count]
    exact Finset.sum_le_sum fun w _ ↦ G.count_le_of_isLegalTopplingSeq_of_isStabilizing hl' hu w
  rw [List.length_append, List.length_singleton] at hlen; exact ⟨v, hl', hlen⟩

private lemma exists_complete_aux (G : SandpileGraph V) {σ u : V → ℕ} (hu : G.IsStabilizing σ u) :
    ∀ (n : ℕ) (l : List V), G.IsLegalTopplingSeq σ l → (∑ v : V, u v) - l.length ≤ n →
      ∃ l' : List V, G.IsLegalTopplingSeq σ l' ∧ G.IsStable (G.applySeq σ l')
  | 0, l, hl, hrem => by
    by_cases hs : G.IsStable (G.applySeq σ l)
    · exact ⟨l, hl, hs⟩
    · obtain ⟨_, _, hlen⟩ := G.legal_snoc_of_not_isStable hu hl hs; omega
  | n + 1, l, hl, hrem => by
    by_cases hs : G.IsStable (G.applySeq σ l)
    · exact ⟨l, hl, hs⟩
    · obtain ⟨v, hl', hlen⟩ := G.legal_snoc_of_not_isStable hu hl hs
      exact exists_complete_aux G hu n (l ++ [v]) hl' (by
        rw [List.length_append, List.length_singleton]; omega)

/-- Every sandpile configuration `σ : V → ℕ` admits a complete legal toppling sequence. -/
theorem exists_complete_legalTopplingSeq (G : SandpileGraph V) (σ : V → ℕ) :
    ∃ l : List V, G.IsLegalTopplingSeq σ l ∧ G.IsStable (G.applySeq σ l) := by
  obtain ⟨u, hu⟩ := G.exists_isStabilizing σ
  exact exists_complete_aux G hu (∑ v : V, u v) [] trivial (by simp)

/-- For any complete legal toppling sequence `l` from `σ`, `v ↦ l.count v` stabilizes `σ`. -/
theorem isStabilizing_count_of_complete (G : SandpileGraph V) {σ : V → ℕ} {l : List V}
    (hl : G.IsLegalTopplingSeq σ l) (hs : G.IsStable (G.applySeq σ l)) :
    G.IsStabilizing σ (fun v ↦ l.count v) := fun v ↦ by
  rw [← G.applySeq_cast_of_isLegalTopplingSeq hl v]; exact_mod_cast hs v

/-- The canonical odometer of `σ : V → ℕ`, counting topplings at each vertex in stabilization. -/
noncomputable def odometer (G : SandpileGraph V) (σ : V → ℕ) : V → ℕ :=
  fun v ↦ (Classical.choose (G.exists_complete_legalTopplingSeq σ)).count v

/-- The canonical stabilization of `σ : V → ℕ` in `G.StableConfig`. -/
noncomputable def stabilize (G : SandpileGraph V) (σ : V → ℕ) : G.StableConfig :=
  ⟨G.applySeq σ (Classical.choose (G.exists_complete_legalTopplingSeq σ)),
    (Classical.choose_spec (G.exists_complete_legalTopplingSeq σ)).2⟩

theorem odometer_def (G : SandpileGraph V) (σ : V → ℕ) :
    G.odometer σ = fun v ↦ (Classical.choose (G.exists_complete_legalTopplingSeq σ)).count v := by
  rfl

theorem stabilize_def (G : SandpileGraph V) (σ : V → ℕ) :
    G.stabilize σ = ⟨G.applySeq σ (Classical.choose (G.exists_complete_legalTopplingSeq σ)),
      (Classical.choose_spec (G.exists_complete_legalTopplingSeq σ)).2⟩ := by rfl

/-- Every complete legal toppling sequence `l` from `σ` has vertex counts `G.odometer σ`. -/
theorem count_eq_odometer_of_complete (G : SandpileGraph V) {σ : V → ℕ} {l : List V}
    (hl : G.IsLegalTopplingSeq σ l) (hs : G.IsStable (G.applySeq σ l)) (v : V) :
    l.count v = G.odometer σ v := by
  have hl₀ := Classical.choose_spec (G.exists_complete_legalTopplingSeq σ)
  exact le_antisymm
    (G.count_le_of_isLegalTopplingSeq_of_isStabilizing hl
      (G.isStabilizing_count_of_complete hl₀.1 hl₀.2) v)
    (G.count_le_of_isLegalTopplingSeq_of_isStabilizing hl₀.1
      (G.isStabilizing_count_of_complete hl hs) v)

/-- Every complete legal toppling sequence `l` from `σ` terminates at `(G.stabilize σ).1`. -/
theorem applySeq_eq_stabilize_of_complete (G : SandpileGraph V) {σ : V → ℕ} {l : List V}
    (hl : G.IsLegalTopplingSeq σ l) (hs : G.IsStable (G.applySeq σ l)) :
    G.applySeq σ l = (G.stabilize σ).1 := by
  let l₀ := Classical.choose (G.exists_complete_legalTopplingSeq σ)
  have hl₀ := Classical.choose_spec (G.exists_complete_legalTopplingSeq σ); ext u
  have h1 := G.applySeq_cast_of_isLegalTopplingSeq hl u
  have h2 := G.applySeq_cast_of_isLegalTopplingSeq hl₀.1 u
  rw [show (fun w ↦ (l.count w : ℤ)) = fun w ↦ (l₀.count w : ℤ) from
    funext fun w ↦ congrArg Nat.cast (G.count_eq_odometer_of_complete hl hs w)] at h1
  exact Nat.cast_injective (h1.trans h2.symm)

/-- Conservation relation between `G.stabilize σ`, `σ`, and `G.odometer σ` in `ℤ`. -/
theorem stabilize_cast_eq (G : SandpileGraph V) (σ : V → ℕ) (v : V) :
    ((G.stabilize σ).1 v : ℤ) =
      (σ v : ℤ) - (G.reducedLapMatrix *ᵥ (fun w ↦ (G.odometer σ w : ℤ))) v :=
  G.applySeq_cast_of_isLegalTopplingSeq
    (Classical.choose_spec (G.exists_complete_legalTopplingSeq σ)).1 v

/-- The odometer `G.odometer σ` is a stabilizing potential for `σ`. -/
theorem odometer_isStabilizing (G : SandpileGraph V) (σ : V → ℕ) :
    G.IsStabilizing σ (G.odometer σ) := by
  have hl₀ := Classical.choose_spec (G.exists_complete_legalTopplingSeq σ)
  exact G.isStabilizing_count_of_complete hl₀.1 hl₀.2

/-- Least Action Principle: `G.odometer σ` is the pointwise minimal stabilizing `ℕ`-potential. -/
theorem odometer_le_of_isStabilizing (G : SandpileGraph V) {σ u : V → ℕ}
    (hu : G.IsStabilizing σ u) (v : V) : G.odometer σ v ≤ u v :=
  G.count_le_of_isLegalTopplingSeq_of_isStabilizing
    (Classical.choose_spec (G.exists_complete_legalTopplingSeq σ)).1 hu v

/-- Monotonicity of the odometer with respect to the initial particle configuration. -/
theorem odometer_mono (G : SandpileGraph V) {σ₁ σ₂ : V → ℕ} (h : ∀ v, σ₁ v ≤ σ₂ v) (v : V) :
    G.odometer σ₁ v ≤ G.odometer σ₂ v :=
  G.odometer_le_of_isStabilizing (fun w ↦ by
    linarith [G.odometer_isStabilizing σ₂ w, (by exact_mod_cast h w : (σ₁ w : ℤ) ≤ σ₂ w)]) v

/-- If `σ` is already stable, its odometer is identically `0`. -/
theorem odometer_eq_zero_of_isStable (G : SandpileGraph V) {σ : V → ℕ} (hσ : G.IsStable σ) :
    G.odometer σ = 0 :=
  funext fun v ↦ (G.count_eq_odometer_of_complete (l := []) trivial hσ v).symm

@[simp, grind =] theorem odometer_coe (G : SandpileGraph V) (η : G.StableConfig) :
    G.odometer η.1 = 0 := G.odometer_eq_zero_of_isStable η.2

/-- If `σ` is already stable, `G.stabilize σ` equals `⟨σ, hσ⟩`. -/
theorem stabilize_eq_of_isStable (G : SandpileGraph V) {σ : V → ℕ} (hσ : G.IsStable σ) :
    G.stabilize σ = ⟨σ, hσ⟩ :=
  Subtype.ext (G.applySeq_eq_stabilize_of_complete (l := []) trivial hσ).symm

@[simp, grind =] theorem stabilize_coe (G : SandpileGraph V) (η : G.StableConfig) :
    G.stabilize η.1 = η := G.stabilize_eq_of_isStable η.2

/-- The avalanche finset of `σ : V → ℕ`: interior vertices with positive odometer. -/
noncomputable def avalanche (G : SandpileGraph V) (σ : V → ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦ 0 < G.odometer σ v)

theorem avalanche_def (G : SandpileGraph V) (σ : V → ℕ) :
    G.avalanche σ = Finset.univ.filter (fun v ↦ 0 < G.odometer σ v) := by rfl

@[simp, grind =] theorem mem_avalanche (G : SandpileGraph V) (σ : V → ℕ) (v : V) :
    v ∈ G.avalanche σ ↔ 0 < G.odometer σ v := by simp [avalanche_def]

/-- For every complete legal toppling sequence `l` from `σ`, `l.toFinset = G.avalanche σ`. -/
theorem toFinset_eq_avalanche_of_complete (G : SandpileGraph V) {σ : V → ℕ} {l : List V}
    (hl : G.IsLegalTopplingSeq σ l) (hs : G.IsStable (G.applySeq σ l)) :
    l.toFinset = G.avalanche σ := by
  ext v
  rw [List.mem_toFinset, mem_avalanche, ← G.count_eq_odometer_of_complete hl hs v,
    List.count_pos_iff]

/-- If `σ` is already stable, its avalanche is empty. -/
theorem avalanche_eq_empty_of_isStable (G : SandpileGraph V) {σ : V → ℕ} (hσ : G.IsStable σ) :
    G.avalanche σ = ∅ := by ext v; simp [G.odometer_eq_zero_of_isStable hσ]

@[simp, grind =] theorem avalanche_coe (G : SandpileGraph V) (η : G.StableConfig) :
    G.avalanche η.1 = ∅ := G.avalanche_eq_empty_of_isStable η.2

/-- Monotonicity of the avalanche finset with respect to initial particle counts. -/
theorem avalanche_mono (G : SandpileGraph V) {σ₁ σ₂ : V → ℕ} (h : ∀ v, σ₁ v ≤ σ₂ v) :
    G.avalanche σ₁ ⊆ G.avalanche σ₂ := fun v hv ↦ by
  rw [mem_avalanche] at hv ⊢; exact lt_of_lt_of_le hv (G.odometer_mono h v)

private lemma natTopple_add_right (G : SandpileGraph V) {v : V} {σ : V → ℕ} (τ : V → ℕ)
    (hv : G.deg (some v) ≤ σ v) :
    G.natTopple v (fun u ↦ σ u + τ u) = fun u ↦ G.natTopple v σ u + τ u := by
  ext u; by_cases h : u = v
  · subst h; simp [Nat.sub_add_comm hv]
  · simp [h, Nat.add_right_comm]

private lemma isLegalTopplingSeq_add_right (G : SandpileGraph V) {σ : V → ℕ} (τ : V → ℕ)
    {l : List V} (hl : G.IsLegalTopplingSeq σ l) :
    G.IsLegalTopplingSeq (fun u ↦ σ u + τ u) l ∧
      G.applySeq (fun u ↦ σ u + τ u) l = fun u ↦ G.applySeq σ l u + τ u := by
  induction l generalizing σ with
  | nil => exact ⟨trivial, rfl⟩
  | cons v l ih =>
    rcases hl with ⟨hv, hl'⟩
    rw [isLegalTopplingSeq_cons, applySeq_cons, G.natTopple_add_right τ hv]
    exact ⟨⟨Nat.le_add_right_of_le hv, (ih hl').1⟩, (ih hl').2⟩

private lemma exists_concat_complete_add (G : SandpileGraph V) (σ τ : V → ℕ) :
    let l₁ := Classical.choose (G.exists_complete_legalTopplingSeq σ)
    let l₂ := Classical.choose
      (G.exists_complete_legalTopplingSeq (fun w ↦ (G.stabilize σ).1 w + τ w))
    G.IsLegalTopplingSeq (fun w ↦ σ w + τ w) (l₁ ++ l₂) ∧
      G.applySeq (fun w ↦ σ w + τ w) (l₁ ++ l₂) =
        (G.stabilize (fun w ↦ (G.stabilize σ).1 w + τ w)).1 ∧
      G.IsStable (G.applySeq (fun w ↦ σ w + τ w) (l₁ ++ l₂)) := by
  dsimp only
  have hl₁ := Classical.choose_spec (G.exists_complete_legalTopplingSeq σ)
  have hl₂ := Classical.choose_spec
    (G.exists_complete_legalTopplingSeq (fun w ↦ (G.stabilize σ).1 w + τ w))
  obtain ⟨hl₁_add, happ₁⟩ := G.isLegalTopplingSeq_add_right τ hl₁.1
  refine ⟨?_, ?_, ?_⟩
  · rw [isLegalTopplingSeq_append, happ₁]; exact ⟨hl₁_add, hl₂.1⟩
  · rw [applySeq_append, happ₁]; rfl
  · rw [applySeq_append, happ₁]; exact hl₂.2

/-- Abelian addition commutation: stabilizing `σ` before adding `τ` and re-stabilizing equals
stabilizing `σ + τ` directly. -/
theorem stabilize_add_left (G : SandpileGraph V) (σ τ : V → ℕ) :
    G.stabilize (fun v ↦ (G.stabilize σ).1 v + τ v) = G.stabilize (fun v ↦ σ v + τ v) := by
  obtain ⟨hl_tot, happ_tot, hs_tot⟩ := G.exists_concat_complete_add σ τ
  exact Subtype.ext (happ_tot.symm.trans (G.applySeq_eq_stabilize_of_complete hl_tot hs_tot))

/-- Symmetric Abelian addition commutation on the right summand. -/
theorem stabilize_add_right (G : SandpileGraph V) (σ τ : V → ℕ) :
    G.stabilize (fun v ↦ σ v + (G.stabilize τ).1 v) = G.stabilize (fun v ↦ σ v + τ v) := by
  rw [show (fun v ↦ σ v + (G.stabilize τ).1 v) = fun v ↦ (G.stabilize τ).1 v + σ v from
      funext fun _ ↦ Nat.add_comm _ _,
    show (fun v ↦ σ v + τ v) = fun v ↦ τ v + σ v from funext fun _ ↦ Nat.add_comm _ _,
    G.stabilize_add_left]

/-- Additivity of the odometer under two-stage stabilization of `σ + τ`. -/
theorem odometer_add_left (G : SandpileGraph V) (σ τ : V → ℕ) (v : V) :
    G.odometer (fun w ↦ σ w + τ w) v =
      G.odometer σ v + G.odometer (fun w ↦ (G.stabilize σ).1 w + τ w) v := by
  obtain ⟨hl_tot, _, hs_tot⟩ := G.exists_concat_complete_add σ τ
  rw [← G.count_eq_odometer_of_complete hl_tot hs_tot v, List.count_append]; rfl

end Stabilization
end SandpileGraph

/-! ### Concrete Two-Vertex Benchmark Witnesses on `Fin 2` -/

section Fin2Benchmark

/-- Concrete two-vertex sandpile graph on `Fin 2` from `(⊤ : SimpleGraph (Option (Fin 2)))`. -/
@[expose] def triangleSandpileGraph : SandpileGraph (Fin 2) :=
  SandpileGraph.ofSimpleGraph (⊤ : _root_.SimpleGraph (Option (Fin 2)))
    _root_.SimpleGraph.connected_top

theorem triangleSandpileGraph_def :
    triangleSandpileGraph =
      SandpileGraph.ofSimpleGraph (⊤ : _root_.SimpleGraph (Option (Fin 2)))
        _root_.SimpleGraph.connected_top :=
  rfl

@[simp, grind =] theorem triangleSandpileGraph_deg_some (i : Fin 2) :
    triangleSandpileGraph.deg (some i) = 2 := by fin_cases i <;> decide

/-- `triangleSandpileGraph.StableConfig` is nontrivial (has `4` distinct stable states). -/
instance instNontrivialTriangleStableConfig : Nontrivial triangleSandpileGraph.StableConfig := by
  refine ⟨⟨fun _ ↦ 0, fun i ↦ by simp⟩, triangleSandpileGraph.maxConfig, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg Subtype.val h) 0; simp at h0

/-- Empty-avalanche witness on `Fin 2`: `maxConfig` has empty avalanche. -/
theorem triangleSandpileGraph_avalanche_maxConfig :
    triangleSandpileGraph.avalanche triangleSandpileGraph.maxConfig.1 = ∅ :=
  triangleSandpileGraph.avalanche_coe triangleSandpileGraph.maxConfig

/-- Positive cascading-avalanche witness on `Fin 2`: `![2, 1]` stabilizes via `[0, 1]` to `![1, 0]`
with odometer `![1, 1]` and full avalanche `Finset.univ`. -/
theorem triangleSandpileGraph_avalanche_cascade :
    triangleSandpileGraph.odometer ![2, 1] = ![1, 1] ∧
      (triangleSandpileGraph.stabilize ![2, 1]).1 = ![1, 0] ∧
      triangleSandpileGraph.avalanche ![2, 1] = Finset.univ := by
  have hl : triangleSandpileGraph.IsLegalTopplingSeq ![2, 1] [0, 1] := by
    simp only [SandpileGraph.isLegalTopplingSeq_cons, SandpileGraph.isLegalTopplingSeq_nil,
      triangleSandpileGraph_deg_some, and_true]
    refine ⟨by norm_num, ?_⟩
    have hstep : triangleSandpileGraph.natTopple 0 ![2, 1] 1 = 2 := by
      rw [triangleSandpileGraph.natTopple_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      simp [triangleSandpileGraph_def]
    omega
  have happ : triangleSandpileGraph.applySeq ![2, 1] [0, 1] = ![1, 0] := by
    ext i; fin_cases i <;>
      simp [SandpileGraph.applySeq, SandpileGraph.natTopple_def, triangleSandpileGraph_def]
  have hs : triangleSandpileGraph.IsStable (triangleSandpileGraph.applySeq ![2, 1] [0, 1]) := by
    rw [happ]; intro i; fin_cases i <;> simp
  have hodom : triangleSandpileGraph.odometer ![2, 1] = ![1, 1] := by
    ext i; rw [← triangleSandpileGraph.count_eq_odometer_of_complete hl hs i]
    fin_cases i <;> decide
  refine ⟨hodom, ?_, ?_⟩
  · rw [← triangleSandpileGraph.applySeq_eq_stabilize_of_complete hl hs, happ]
  · rw [← triangleSandpileGraph.toFinset_eq_avalanche_of_complete hl hs]
    ext i; fin_cases i <;> simp

/-- Concrete wired sandpile benchmark on `(⊤ : SimpleGraph (Fin 3))` restricted to `{0, 1}`. -/
theorem wiredCompleteFin3_deg_some (x : ({0, 1} : Finset (Fin 3))) :
    (PaperLib.SimpleGraph.wiredSandpileGraph (⊤ : _root_.SimpleGraph (Fin 3))
      _root_.SimpleGraph.connected_top {0, 1}
      (Set.nonempty_of_mem (x := (2 : Fin 3)) (by simp))).deg (some x) = 2 := by
  rw [PaperLib.SimpleGraph.wiredSandpileGraph_deg_some]
  have hdeg : ∀ i : Fin 3, (⊤ : _root_.SimpleGraph (Fin 3)).degree i = 2 := by decide
  exact hdeg x.1

end Fin2Benchmark
end PaperLib.ProbabilityTheory
