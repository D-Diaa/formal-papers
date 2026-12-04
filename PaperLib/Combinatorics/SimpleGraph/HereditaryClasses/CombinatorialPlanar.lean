module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces
import PaperLib.Combinatorics.RibbonGraph.RotationMap.Surgeries
import PaperLib.Combinatorics.RibbonGraph.RotationMap.TriangleFreeGenus
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Combinatorial Planar Graphs via Genus-Zero Rotation Systems

This module develops a self-contained combinatorial interface for finite planar simple graphs
based on genus-zero rotation systems (`SimpleGraph.GenusZeroSystem` and
`SimpleGraph.IsCombPlanar`), proves its equivalence with orientable combinatorial genus zero
(`SimpleGraph.graphGenus`), establishes full minor and structural closure, derives the sharp
Euler edge bounds `|E| ≤ 3|V| - 6` and `|E| ≤ 2|V| - 4` (for triangle-free graphs), proves
non-planarity of $K_5$ and $K_{3,3}$, establishes minimum degree at most $5$, $5$-degeneracy,
and $6$-colorability, provides a general Kempe-chain switching API, and proves Heawood's
$5$-color theorem for all combinatorially planar graphs under standard Lean axioms.

## Main declarations

* `SimpleGraph.GenusZeroSystem`, `SimpleGraph.GenusZeroSystem.edgeInv`,
  `SimpleGraph.GenusZeroSystem.facePerm`, `SimpleGraph.GenusZeroSystem.Face`,
  `SimpleGraph.GenusZeroSystem.faceOf`, `SimpleGraph.GenusZeroSystem.faceDarts`,
  `SimpleGraph.GenusZeroSystem.faceLen`, `SimpleGraph.GenusZeroSystem.faceCount`,
  `SimpleGraph.GenusZeroSystem.euler_formula`,
  `SimpleGraph.GenusZeroSystem.sum_faceLen_eq_two_mul_card_edgeFinset`,
  `SimpleGraph.GenusZeroSystem.rotationGenus_eq_zero`,
  `SimpleGraph.GenusZeroSystem.ofRotationGenusZero`.
* `SimpleGraph.IsCombPlanar`, `SimpleGraph.isCombPlanar_iff_graphGenus_eq_zero`.
* Closure: `SimpleGraph.Iso.isCombPlanar_iff`, `SimpleGraph.IsMinor.isCombPlanar`,
  `SimpleGraph.IsCombPlanar.mono`, `SimpleGraph.IsCombPlanar.deleteEdges`,
  `SimpleGraph.IsCombPlanar.induce`, `SimpleGraph.Embedding.isCombPlanar`,
  `SimpleGraph.IsCombPlanar.contractEdge`, `SimpleGraph.IsCombPlanar.sum`.
* Euler edge bounds and Kuratowski obstructions:
  `SimpleGraph.IsCombPlanar.card_edgeFinset_add_six_le`,
  `SimpleGraph.IsCombPlanar.card_edgeFinset_le`,
  `SimpleGraph.IsCombPlanar.card_edgeFinset_add_four_le_of_triangleFree`,
  `SimpleGraph.IsCombPlanar.card_edgeFinset_le_of_triangleFree`,
  `SimpleGraph.not_isCombPlanar_complete_five`,
  `SimpleGraph.not_isCombPlanar_completeBipartite_three_three`.
* Minimum degree, $5$-degeneracy, Kempe switching, and Heawood's $5$-color theorem:
  `SimpleGraph.IsCombPlanar.exists_degree_le_five`,
  `SimpleGraph.IsCombPlanar.isSubgraphDegenerate_five`,
  `SimpleGraph.IsCombPlanar.isDegenerate_five`,
  `SimpleGraph.IsCombPlanar.degeneracy_le_five`,
  `SimpleGraph.IsCombPlanar.colorable_six`,
  `SimpleGraph.kempeSubgraph`, `SimpleGraph.Coloring.kempeSwitch`,
  `SimpleGraph.IsCombPlanar.colorable_five`.
* Non-vacuity and sharpness witnesses:
  `SimpleGraph.isCombPlanar_bot`, `SimpleGraph.isCombPlanar_cycleGraph`,
  `SimpleGraph.isCombPlanar_complete_four`, `SimpleGraph.isCombPlanar_cycleGraph_four`,
  `SimpleGraph.GenusZeroSystem.completeFour`.
-/

public section

universe u v

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

/-! ### 1. Isolated Vertices, Component Counting, and Rotation-Genus Euler Identity -/

section IsolatedVertexBijections

private lemma orbitCount_add_card_isolated_eq_card {V : Type u} [Finite V] {G : SimpleGraph V}
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    orbitCount ρ + Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} = Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let φ : Quotient (SameCycle.setoid ρ) → {v : V // ∃ w : V, G.Adj v w} :=
    Quotient.lift (fun d : G.Dart ↦ ⟨d.fst, d.snd, d.adj⟩)
      fun d₁ d₂ h ↦ Subtype.ext ((hρ d₁ d₂).mp h)
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun d₁ d₂ h ↦
      Quotient.sound ((hρ d₁ d₂).mpr (congrArg Subtype.val h))) h, ?_⟩
    rintro ⟨v, w, hvw⟩
    exact ⟨Quotient.mk _ ⟨(v, w), hvw⟩, rfl⟩
  have hnoniso : orbitCount ρ = Nat.card {v : V // ∃ w : V, G.Adj v w} := by
    rw [orbitCount_def, Nat.card_congr (Equiv.ofBijective φ hbij)]
  have hpart : ({v : V // ∃ w : V, G.Adj v w} ⊕ {v : V // ∀ w : V, ¬ G.Adj v w}) ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if h : ∃ w : V, G.Adj v w then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, by push Not at h; exact h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨v, h⟩ | ⟨v, h⟩
        · simp [h]
        · have hn : ¬ ∃ w : V, G.Adj v w := by push Not; exact h
          simp [hn]
      right_inv := fun v ↦ by by_cases h : ∃ w : V, G.Adj v w <;> simp [h] }
  rw [hnoniso, ← Nat.card_congr hpart, Nat.card_sum]

private lemma involutionEdgeCount_dartSymmPerm {V : Type u} [Finite V] (G : SimpleGraph V)
    [Fintype G.Dart] :
    involutionEdgeCount G.dartSymmPerm = G.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm G)
  have h2 : Fintype.card G.Dart = 2 * G.edgeFinset.card := by
    convert G.dart_card_eq_twice_card_edges
  have h3 : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  omega

private lemma reachable_eq_of_isolated {V : Type u} {G : SimpleGraph V} {v u : V}
    (hv : ∀ w : V, ¬ G.Adj v w) (h : G.Reachable v u) : v = u := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | @cons _ w _ hvw _ => exact (hv w hvw).elim

private lemma monodromy_orbitRel_of_walk {V : Type u} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) :
    ∀ {u v : V}, G.Walk u v → ∀ d₁ d₂ : G.Dart, d₁.fst = u → d₂.fst = v →
      orbitRel (Subgroup.closure ({ρ, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart d₁ d₂ := by
  let M := Subgroup.closure ({ρ, G.dartSymmPerm} : Set (Perm G.Dart))
  have hρ_mem : ρ ∈ M := Subgroup.subset_closure (Set.mem_insert _ _)
  have hα_mem : G.dartSymmPerm ∈ M := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hsame : ∀ x y : G.Dart, x.fst = y.fst → orbitRel M G.Dart x y := fun x y hfst ↦ by
    obtain ⟨k, hk⟩ := (hρ x y).mpr hfst
    refine ⟨⟨ρ ^ (-k), zpow_mem hρ_mem (-k)⟩, ?_⟩
    change (ρ ^ (-k)) y = x
    have hk' : (ρ ^ k) x = y := hk
    rw [← hk', ← mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, one_apply]
  intro u v p
  induction p with
  | nil => intro d₁ d₂ h₁ h₂; exact hsame d₁ d₂ (h₁.trans h₂.symm)
  | @cons a b c hab p' ih =>
    intro d₁ d₂ h₁ h₂
    let d : G.Dart := ⟨(a, b), hab⟩
    have h1 : orbitRel M G.Dart d₁ d := hsame d₁ d h₁
    have h2 : orbitRel M G.Dart d d.symm :=
      ⟨⟨G.dartSymmPerm, hα_mem⟩, by change G.dartSymmPerm d.symm = d; simp⟩
    have h3 : orbitRel M G.Dart d.symm d₂ := ih d.symm d₂ rfl h₂
    exact (orbitRel M G.Dart).trans h1 ((orbitRel M G.Dart).trans h2 h3)

private lemma monodromy_connectedComponent_eq {V : Type u} {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) {g : Perm G.Dart}
    (hg : g ∈ Subgroup.closure ({ρ, G.dartSymmPerm} : Set (Perm G.Dart))) (d : G.Dart) :
    G.connectedComponentMk (g d).fst = G.connectedComponentMk d.fst := by
  refine Subgroup.closure_induction (p := fun g _ ↦ ∀ x : G.Dart,
      G.connectedComponentMk (g x).fst = G.connectedComponentMk x.fst)
    ?_ (fun _ ↦ rfl) (fun a b _ _ ha hb x ↦ (ha (b x)).trans (hb x))
    (fun a _ ha x ↦ by
      have h := ha (a⁻¹ x)
      simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h
      exact h.symm) hg d
  rintro t (rfl | ht) x
  · rw [hρ.fst_apply]
  · rw [Set.mem_singleton_iff.mp ht]
    exact (ConnectedComponent.eq.mpr x.adj.reachable).symm

private lemma card_monodromy_add_card_isolated_eq_card_components {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    Nat.card (orbitRel.Quotient
      (Subgroup.closure ({ρ, G.dartSymmPerm} : Set (Perm G.Dart))) G.Dart) +
        Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} =
      Nat.card G.ConnectedComponent := by
  classical
  let M := Subgroup.closure ({ρ, G.dartSymmPerm} : Set (Perm G.Dart))
  let NonIsoC := {c : G.ConnectedComponent // ∃ d : G.Dart, G.connectedComponentMk d.fst = c}
  let IsoC := {c : G.ConnectedComponent // ∀ d : G.Dart, G.connectedComponentMk d.fst ≠ c}
  let φ₁ : orbitRel.Quotient M G.Dart → NonIsoC :=
    Quotient.lift (fun d : G.Dart ↦ ⟨G.connectedComponentMk d.fst, d, rfl⟩)
      fun d₁ d₂ ⟨⟨g, hg⟩, h⟩ ↦ Subtype.ext (by
        have h' : g d₂ = d₁ := h
        rw [← h']
        exact monodromy_connectedComponent_eq hρ hg d₂)
  have hbij₁ : Function.Bijective φ₁ := by
    constructor
    · intro q₁ q₂ h
      refine Quotient.inductionOn₂' q₁ q₂ (fun d₁ d₂ h ↦ ?_) h
      have hreach : G.Reachable d₁.fst d₂.fst :=
        ConnectedComponent.eq.mp (congrArg Subtype.val h)
      obtain ⟨p⟩ := hreach
      exact Quotient.sound' (monodromy_orbitRel_of_walk hρ p d₁ d₂ rfl rfl)
    · rintro ⟨c, d, rfl⟩
      exact ⟨Quotient.mk'' d, rfl⟩
  let φ₂ : {v : V // ∀ w : V, ¬ G.Adj v w} → IsoC :=
    fun ⟨v, hv⟩ ↦ ⟨G.connectedComponentMk v, fun d hd ↦ by
      have hreach : G.Reachable v d.fst := ConnectedComponent.eq.mp hd.symm
      have heq : v = d.fst := reachable_eq_of_isolated hv hreach
      exact hv d.snd (heq ▸ d.adj)⟩
  have hbij₂ : Function.Bijective φ₂ := by
    refine ⟨fun ⟨v₁, hv₁⟩ ⟨v₂, _⟩ h ↦ Subtype.ext
      (reachable_eq_of_isolated hv₁ (ConnectedComponent.eq.mp (congrArg Subtype.val h))), ?_⟩
    rintro ⟨c, hc⟩
    obtain ⟨v, rfl⟩ := c.exists_rep
    refine ⟨⟨v, fun w hvw ↦ hc ⟨(v, w), hvw⟩ rfl⟩, rfl⟩
  have hpart : (NonIsoC ⊕ IsoC) ≃ G.ConnectedComponent :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun c ↦ if h : ∃ d : G.Dart, G.connectedComponentMk d.fst = c then Sum.inl ⟨c, h⟩
        else Sum.inr ⟨c, by push Not at h; exact h⟩
      left_inv := fun s ↦ by
        rcases s with ⟨c, h⟩ | ⟨c, h⟩
        · simp [h]
        · have hn : ¬ ∃ d : G.Dart, G.connectedComponentMk d.fst = c := by push Not; exact h
          simp [hn]
      right_inv := fun c ↦ by
        by_cases h : ∃ d : G.Dart, G.connectedComponentMk d.fst = c <;> simp [h] }
  rw [Nat.card_congr (Equiv.ofBijective φ₁ hbij₁),
    Nat.card_congr (Equiv.ofBijective φ₂ hbij₂),
    ← Nat.card_sum, Nat.card_congr hpart]

private lemma two_mul_rotationGenus_eq_euler_defect {V : Type u} [Finite V] {G : SimpleGraph V}
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    2 * (rotationGenus G ρ : ℤ) =
      2 * (Nat.card G.ConnectedComponent : ℤ) -
        ((Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) +
          ((orbitCount (G.dartSymmPerm * ρ) : ℤ) +
            (Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} : ℤ))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  have htwo := two_mul_rotationGenus G ρ
  rw [dartEulerChar_def] at htwo
  have hV := orbitCount_add_card_isolated_eq_card hρ
  have hE := involutionEdgeCount_dartSymmPerm G
  have hC := card_monodromy_add_card_isolated_eq_card_components hρ
  omega

end IsolatedVertexBijections

/-! ### 2. Genus-Zero Rotation Systems and Combinatorial Planarity -/

section GenusZeroSystem

/-- A **genus-zero rotation system** (`SimpleGraph.GenusZeroSystem G`) on a simple graph `G`
consists of finiteness of `V` together with a graph rotation system `rot` on `G.Dart` satisfying
the combinatorial genus-zero Euler identity `|V| - |E| + (|F_dart| + |Iso(G)|) = 2 |π₀(G)|`. -/
@[expose] def GenusZeroSystem {V : Type u} (G : SimpleGraph V) : Type u :=
  { rot : Equiv.Perm G.Dart //
      Finite V ∧ IsGraphRotation G rot ∧
        (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) +
            ((TauCeti.orbitCount (G.dartSymmPerm * rot) : ℤ) +
              (Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} : ℤ)) =
          2 * (Nat.card G.ConnectedComponent : ℤ) }

namespace GenusZeroSystem

section BasicAPI

variable {V : Type u} {G : SimpleGraph V}

/-- Constructs a `GenusZeroSystem G` on a finite simple graph from a dart rotation satisfying
`IsGraphRotation` and the genus-zero Euler identity. -/
def mk [Finite V] (rot : Equiv.Perm G.Dart) (isGraphRotation : IsGraphRotation G rot)
    (euler_zero :
      (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) +
          ((TauCeti.orbitCount (G.dartSymmPerm * rot) : ℤ) +
            (Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} : ℤ)) =
        2 * (Nat.card G.ConnectedComponent : ℤ)) :
    GenusZeroSystem G :=
  ⟨rot, ‹Finite V›, isGraphRotation, euler_zero⟩

/-- Cyclic permutation of outgoing darts around every non-isolated vertex. -/
def rot (S : GenusZeroSystem G) : Equiv.Perm G.Dart := S.1

/-- The underlying vertex type of a `GenusZeroSystem` is finite. -/
theorem finite_verts (S : GenusZeroSystem G) : Finite V := S.2.1

/-- The cycles of `S.rot` are precisely the outgoing dart stars at vertices. -/
theorem isGraphRotation (S : GenusZeroSystem G) : IsGraphRotation G S.rot := S.2.2.1

/-- Combinatorial Euler formula with genus zero, accounting for isolated vertices. -/
theorem euler_zero (S : GenusZeroSystem G) :
    (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) +
        ((TauCeti.orbitCount (G.dartSymmPerm * S.rot) : ℤ) +
          (Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} : ℤ)) =
      2 * (Nat.card G.ConnectedComponent : ℤ) :=
  S.2.2.2

/-- Extracting `rot` from `GenusZeroSystem.mk` recovers the underlying permutation. -/
@[simp, grind =] theorem mk_rot [Finite V] (rot : Equiv.Perm G.Dart) (hrot : IsGraphRotation G rot)
    (heuler :
      (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) +
          ((TauCeti.orbitCount (G.dartSymmPerm * rot) : ℤ) +
            (Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} : ℤ)) =
        2 * (Nat.card G.ConnectedComponent : ℤ)) :
    (mk rot hrot heuler).rot = rot := by rfl

/-- Two genus-zero rotation systems on `G` are equal if their underlying dart rotations agree. -/
@[ext] theorem ext {S₁ S₂ : GenusZeroSystem G} (h : S₁.rot = S₂.rot) : S₁ = S₂ :=
  Subtype.ext h

/-- The fixed-point-free edge-reversal involution on `G.Dart`. -/
def edgeInv (_S : GenusZeroSystem G) : Equiv.Perm G.Dart := G.dartSymmPerm

/-- Definitional expansion of `GenusZeroSystem.edgeInv`. -/
theorem edgeInv_def (S : GenusZeroSystem G) : S.edgeInv = G.dartSymmPerm := by rfl

/-- Applying `edgeInv` reverses a dart. -/
@[simp, grind =] theorem edgeInv_apply (S : GenusZeroSystem G) (d : G.Dart) :
    S.edgeInv d = d.symm := by rfl

/-- `edgeInv` is an involution on `G.Dart`. -/
theorem edgeInv_involutive (S : GenusZeroSystem G) : Function.Involutive S.edgeInv :=
  G.involutive_dartSymmPerm

/-- The face permutation `edgeInv * rot` of a genus-zero rotation system. -/
def facePerm (S : GenusZeroSystem G) : Equiv.Perm G.Dart := S.edgeInv * S.rot

/-- Definitional expansion of `GenusZeroSystem.facePerm`. -/
theorem facePerm_def (S : GenusZeroSystem G) : S.facePerm = S.edgeInv * S.rot := by rfl

/-- Pointwise action of `facePerm`: apply `rot`, then reverse the dart. -/
@[simp, grind =] theorem facePerm_apply (S : GenusZeroSystem G) (d : G.Dart) :
    S.facePerm d = (S.rot d).symm := by rfl

/-- The dart-bounded **faces** of a genus-zero rotation system `S`: cycles of `S.facePerm`. -/
@[expose] def Face (S : GenusZeroSystem G) : Type u :=
  Quotient (Equiv.Perm.SameCycle.setoid S.facePerm)

/-- Computable `DecidableEq` on `GenusZeroSystem.Face`. -/
instance instDecidableEqFace [Fintype G.Dart] [DecidableEq G.Dart] (S : GenusZeroSystem G) :
    DecidableEq S.Face :=
  @Quotient.decidableEq _ _ (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle S.facePerm)))

/-- Computable `Fintype` on `GenusZeroSystem.Face`. -/
instance instFintypeFace [Fintype G.Dart] [DecidableEq G.Dart] (S : GenusZeroSystem G) :
    Fintype S.Face :=
  @Quotient.fintype _ _ (Equiv.Perm.SameCycle.setoid S.facePerm)
    (inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle S.facePerm)))

/-- The face incident to a dart `d` in `S`. -/
def faceOf (S : GenusZeroSystem G) (d : G.Dart) : S.Face :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid S.facePerm) d

/-- Definitional expansion of `GenusZeroSystem.faceOf`. -/
theorem faceOf_def (S : GenusZeroSystem G) (d : G.Dart) :
    S.faceOf d = Quotient.mk (Equiv.Perm.SameCycle.setoid S.facePerm) d := by rfl

/-- Every face of `S` is represented by at least one dart. -/
theorem faceOf_surjective (S : GenusZeroSystem G) : Function.Surjective S.faceOf :=
  Quotient.mk_surjective

/-- Two darts lie on the same face if and only if they lie in the same cycle of `S.facePerm`. -/
theorem faceOf_eq_iff (S : GenusZeroSystem G) {d₁ d₂ : G.Dart} :
    S.faceOf d₁ = S.faceOf d₂ ↔ S.facePerm.SameCycle d₁ d₂ :=
  ⟨Quotient.exact, @Quotient.sound _ (Equiv.Perm.SameCycle.setoid S.facePerm) d₁ d₂⟩

/-- Applying `S.facePerm` preserves the incident face of a dart. -/
@[grind =] theorem faceOf_facePerm (S : GenusZeroSystem G) (d : G.Dart) :
    S.faceOf (S.facePerm d) = S.faceOf d :=
  Quotient.sound (sameCycle_apply_left.mpr (SameCycle.refl S.facePerm d))

/-- Applying `rot` followed by dart reversal stays on the same face. -/
@[simp] theorem faceOf_rot_symm (S : GenusZeroSystem G) (d : G.Dart) :
    S.faceOf (S.rot d).symm = S.faceOf d :=
  S.faceOf_facePerm d

/-- The finset of darts bounding a face `f` of `S`. -/
def faceDarts [Fintype G.Dart] [DecidableEq G.Dart] (S : GenusZeroSystem G) (f : S.Face) :
    Finset G.Dart :=
  Finset.univ.filter (fun d ↦ S.faceOf d = f)

/-- Definitional expansion of `GenusZeroSystem.faceDarts`. -/
theorem faceDarts_def [Fintype G.Dart] [DecidableEq G.Dart] (S : GenusZeroSystem G) (f : S.Face) :
    S.faceDarts f = Finset.univ.filter (fun d ↦ S.faceOf d = f) := by rfl

/-- Membership characterization for `GenusZeroSystem.faceDarts`. -/
@[simp, grind =] theorem mem_faceDarts_iff [Fintype G.Dart] [DecidableEq G.Dart]
    (S : GenusZeroSystem G) {f : S.Face} {d : G.Dart} :
    d ∈ S.faceDarts f ↔ S.faceOf d = f := by
  simp [faceDarts_def]

/-- The boundary length (degree) of a face `f` of `S`. -/
def faceLen [Fintype G.Dart] [DecidableEq G.Dart] (S : GenusZeroSystem G) (f : S.Face) : ℕ :=
  (S.faceDarts f).card

/-- Definitional expansion of `GenusZeroSystem.faceLen`. -/
theorem faceLen_def [Fintype G.Dart] [DecidableEq G.Dart] (S : GenusZeroSystem G) (f : S.Face) :
    S.faceLen f = (S.faceDarts f).card := by rfl

/-- Every dart-bounded face has strictly positive boundary length. -/
theorem faceLen_pos [Fintype G.Dart] [DecidableEq G.Dart] (S : GenusZeroSystem G) (f : S.Face) :
    0 < S.faceLen f := by
  obtain ⟨d, hd⟩ := S.faceOf_surjective f
  exact Finset.card_pos.mpr ⟨d, S.mem_faceDarts_iff.mpr hd⟩

/-- Total number of faces of `S`, counting both dart-bounded faces and the outer face of each
isolated vertex. -/
noncomputable def faceCount (S : GenusZeroSystem G) : ℕ :=
  Nat.card S.Face + Nat.card {v : V // ∀ w : V, ¬ G.Adj v w}

/-- Definitional expansion of `GenusZeroSystem.faceCount`. -/
theorem faceCount_def (S : GenusZeroSystem G) :
    S.faceCount = Nat.card S.Face + Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} := by rfl

/-- The number of dart-bounded faces equals `orbitCount (G.dartSymmPerm * S.rot)`. -/
theorem card_face_eq_orbitCount (S : GenusZeroSystem G) :
    Nat.card S.Face = TauCeti.orbitCount (G.dartSymmPerm * S.rot) := by
  rw [orbitCount_def]; rfl

/-- Euler's formula for a genus-zero rotation system in terms of `S.faceCount`. -/
theorem euler_formula (S : GenusZeroSystem G) :
    (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (S.faceCount : ℤ) =
      2 * (Nat.card G.ConnectedComponent : ℤ) := by
  rw [faceCount_def, Nat.cast_add, card_face_eq_orbitCount]
  exact S.euler_zero

/-- Every `GenusZeroSystem` has combinatorial rotation genus `0`. -/
theorem rotationGenus_eq_zero [Finite V] (S : GenusZeroSystem G) : rotationGenus G S.rot = 0 := by
  have h := two_mul_rotationGenus_eq_euler_defect S.isGraphRotation
  have he := S.euler_zero
  omega

/-- Constructs a `GenusZeroSystem G` from any graph rotation system of rotation genus `0`. -/
def ofRotationGenusZero [Finite V] {ρ : Equiv.Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (h0 : rotationGenus G ρ = 0) : GenusZeroSystem G :=
  mk ρ hρ (by
    have h := two_mul_rotationGenus_eq_euler_defect hρ
    rw [h0] at h
    omega)

/-- The underlying rotation permutation of `ofRotationGenusZero` is `ρ`. -/
@[simp, grind =] theorem ofRotationGenusZero_rot [Finite V] {ρ : Equiv.Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (h0 : rotationGenus G ρ = 0) :
    (ofRotationGenusZero hρ h0).rot = ρ := by rfl

end BasicAPI

section FintypeAPI

/-- Face-degree handshaking identity: the sum of face lengths equals `2 |E(G)|`. -/
theorem sum_faceLen_eq_two_mul_card_edgeFinset {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : GenusZeroSystem G) :
    ∑ f : S.Face, S.faceLen f = 2 * G.edgeFinset.card := by
  have h1 : ∑ f : S.Face, S.faceLen f = Fintype.card G.Dart := by
    simpa [faceLen_def, faceDarts_def] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset G.Dart)
        (Finset.univ : Finset S.Face) S.faceOf
  rw [h1, G.dart_card_eq_twice_card_edges]

end FintypeAPI

end GenusZeroSystem

/-- A simple graph `G` is **combinatorially planar** (`SimpleGraph.IsCombPlanar G`) if it admits a
genus-zero rotation system (which in particular requires `V` to be finite). -/
def IsCombPlanar {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (GenusZeroSystem G)

/-- Definitional expansion of `SimpleGraph.IsCombPlanar`. -/
theorem isCombPlanar_def {V : Type u} (G : SimpleGraph V) :
    G.IsCombPlanar = Nonempty (GenusZeroSystem G) := by rfl

/-- Characterization of `SimpleGraph.IsCombPlanar` as nonemptiness of `GenusZeroSystem G`. -/
@[simp, grind =] theorem isCombPlanar_iff {V : Type u} (G : SimpleGraph V) :
    G.IsCombPlanar ↔ Nonempty (GenusZeroSystem G) := by rfl

/-- Every combinatorially planar graph has a finite vertex type. -/
theorem IsCombPlanar.finite {V : Type u} {G : SimpleGraph V} (hG : G.IsCombPlanar) : Finite V :=
  hG.elim GenusZeroSystem.finite_verts

/-- Combinatorial planarity on a finite graph is equivalent to having orientable combinatorial
genus `0`. -/
theorem isCombPlanar_iff_graphGenus_eq_zero {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.IsCombPlanar ↔ G.graphGenus = 0 := by
  constructor
  · rintro ⟨S⟩
    have hle := graphGenus_le_rotationGenus S.isGraphRotation
    rw [S.rotationGenus_eq_zero] at hle
    exact Nat.eq_zero_of_le_zero hle
  · intro hg
    obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
    exact ⟨GenusZeroSystem.ofRotationGenusZero hρ (hgen.trans hg)⟩

end GenusZeroSystem

/-! ### 3. Structural and Minor Closure -/

section Closure

/-- Combinatorial planarity is invariant under graph isomorphism. -/
theorem Iso.isCombPlanar_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCombPlanar ↔ H.IsCombPlanar := by
  constructor
  · intro hG
    have : Finite V := hG.finite
    have : Finite W := Finite.of_equiv V e.toEquiv
    rw [isCombPlanar_iff_graphGenus_eq_zero] at hG ⊢
    rw [← e.graphGenus_eq, hG]
  · intro hH
    have : Finite W := hH.finite
    have : Finite V := Finite.of_equiv W e.symm.toEquiv
    rw [isCombPlanar_iff_graphGenus_eq_zero] at hH ⊢
    rw [e.graphGenus_eq, hH]

/-- Combinatorial planarity is closed under taking graph minors. -/
theorem IsMinor.isCombPlanar {W : Type u} {V : Type v}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G) (hG : G.IsCombPlanar) :
    H.IsCombPlanar := by
  have : Finite V := hG.finite
  obtain ⟨B, hB⟩ := h
  have : Finite W := by
    have hinj : Function.Injective (fun w : W ↦ (hB.nonempty w).choose) := by
      intro w₁ w₂ heq
      dsimp only at heq
      by_contra hne
      exact Set.disjoint_left.mp (hB.disjoint hne)
        (hB.nonempty w₁).choose_spec (heq ▸ (hB.nonempty w₂).choose_spec)
    exact Finite.of_injective _ hinj
  rw [isCombPlanar_iff_graphGenus_eq_zero] at hG ⊢
  exact Nat.eq_zero_of_le_zero (IsMinor.graphGenus_le ⟨B, hB⟩ |>.trans (le_of_eq hG))

/-- Combinatorial planarity is monotone downward under spanning subgraphs. -/
theorem IsCombPlanar.mono {V : Type u} {H G : SimpleGraph V}
    (hG : G.IsCombPlanar) (hHG : H ≤ G) : H.IsCombPlanar := by
  have : Finite V := hG.finite
  rw [isCombPlanar_iff_graphGenus_eq_zero] at hG ⊢
  exact Nat.eq_zero_of_le_zero ((graphGenus_le_of_le hHG).trans (le_of_eq hG))

/-- Deleting edges preserves combinatorial planarity. -/
theorem IsCombPlanar.deleteEdges {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) (s : Set (Sym2 V)) : (G.deleteEdges s).IsCombPlanar :=
  hG.mono (G.deleteEdges_le s)

/-- Induced subgraphs of combinatorially planar graphs are combinatorially planar. -/
theorem IsCombPlanar.induce {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) (s : Set V) : (G.induce s).IsCombPlanar := by
  have : Finite V := hG.finite
  rw [isCombPlanar_iff_graphGenus_eq_zero] at hG ⊢
  exact Nat.eq_zero_of_le_zero ((graphGenus_induce_le G s).trans (le_of_eq hG))

/-- Combinatorial planarity pulls back along graph embeddings. -/
theorem Embedding.isCombPlanar {W : Type u} {V : Type v}
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) (hG : G.IsCombPlanar) :
    H.IsCombPlanar :=
  f.isMinor.isCombPlanar hG

/-- Contracting an edge of a combinatorially planar graph yields a combinatorially planar graph. -/
theorem IsCombPlanar.contractEdge {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) {u v : V} (huv : G.Adj u v) :
    (G.contractEdge s(u, v)).IsCombPlanar :=
  huv.isMinor_contractEdge.isCombPlanar hG

/-- The disjoint union of two combinatorially planar graphs is combinatorially planar. -/
theorem IsCombPlanar.sum {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.IsCombPlanar) (hH : H.IsCombPlanar) :
    (G ⊕g H).IsCombPlanar := by
  have : Finite V := hG.finite
  have : Finite W := hH.finite
  rw [isCombPlanar_iff_graphGenus_eq_zero] at hG hH ⊢
  rw [graphGenus_sum, hG, hH]

/-- A disjoint union is combinatorially planar if and only if both summands are. -/
theorem isCombPlanar_sum_iff {V : Type u} {W : Type v}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).IsCombPlanar ↔ G.IsCombPlanar ∧ H.IsCombPlanar := by
  constructor
  · intro hGH
    have : Finite (V ⊕ W) := hGH.finite
    have : Finite V := Finite.of_injective (Sum.inl : V → V ⊕ W) Sum.inl_injective
    have : Finite W := Finite.of_injective (Sum.inr : W → V ⊕ W) Sum.inr_injective
    rw [isCombPlanar_iff_graphGenus_eq_zero, graphGenus_sum, Nat.add_eq_zero_iff] at hGH
    exact ⟨(isCombPlanar_iff_graphGenus_eq_zero G).mpr hGH.1,
      (isCombPlanar_iff_graphGenus_eq_zero H).mpr hGH.2⟩
  · rintro ⟨hG, hH⟩
    exact hG.sum hH

end Closure

/-! ### 4. Sharp Euler Edge Bounds and Non-Planarity of $K_5$ and $K_{3,3}$ -/

section EdgeBounds

private lemma sameCycle_inv_iff {X : Type*} {σ : Perm X} {x y : X} :
    σ⁻¹.SameCycle x y ↔ σ.SameCycle x y :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩

private lemma faceLen_eq_rotationFaceDegree {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : GenusZeroSystem G) (d : G.Dart) :
    S.faceLen (S.faceOf d) = rotationFaceDegree G S.rot (rotationFaceOf G S.rot d) := by
  rw [GenusZeroSystem.faceLen_def, rotationFaceDegree_def]
  congr 1
  ext x
  rw [GenusZeroSystem.mem_faceDarts_iff, mem_rotationFaceDarts_iff,
    GenusZeroSystem.faceOf_eq_iff, rotationFaceOf_eq_iff]
  have hinv : (rotationFacePerm G S.rot)⁻¹ = S.facePerm := by
    rw [rotationFacePerm_def, GenusZeroSystem.facePerm_def, GenusZeroSystem.edgeInv_def,
      mul_inv_rev, inv_inv,
      show G.dartSymmPerm⁻¹ = G.dartSymmPerm from
        inv_eq_iff_mul_eq_one.mpr (Equiv.ext fun d' ↦ by simp)]
  rw [← hinv, sameCycle_inv_iff]

private lemma card_edgeFinset_le_induce_compl_add_degree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card ≤ (G.induce {x : V | x ≠ v}).edgeFinset.card + G.degree v := by
  let S₁ : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ v ∉ e)
  let S₂ : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ v ∈ e)
  have hsub_union : G.edgeFinset ⊆ S₁ ∪ S₂ := by
    intro e he
    by_cases hv : v ∈ e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hv⟩)
  have hsplit : G.edgeFinset.card ≤ S₁.card + S₂.card :=
    (Finset.card_le_card hsub_union).trans (Finset.card_union_le S₁ S₂)
  have hS₁_sub : S₁ ⊆ (G.induce {x : V | x ≠ v}).edgeFinset.image (Sym2.map Subtype.val) := by
    intro e he
    have hm := Finset.mem_filter.mp he
    rcases e with ⟨a, b⟩
    have ha : a ≠ v := fun hav ↦ hm.2 (hav ▸ Sym2.mem_mk_left a b)
    have hb : b ≠ v := fun hbv ↦ hm.2 (hbv ▸ Sym2.mem_mk_right a b)
    have hadj : (G.induce {x : V | x ≠ v}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := mem_edgeFinset.mp hm.1
    exact Finset.mem_image.mpr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr hadj, rfl⟩
  have hS₁ : S₁.card ≤ (G.induce {x : V | x ≠ v}).edgeFinset.card :=
    (Finset.card_le_card hS₁_sub).trans Finset.card_image_le
  have hS₂ : S₂.card ≤ G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v]
    refine Finset.card_le_card fun e he ↦ ?_
    have hm := Finset.mem_filter.mp he
    exact G.mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp hm.1, hm.2⟩
  omega

private lemma card_edgeFinset_add_six_le_of_two_le_degree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCombPlanar)
    (hV : 1 ≤ Fintype.card V) (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by
  classical
  obtain ⟨S⟩ := hG
  have hiso_empty : IsEmpty {v : V // ∀ w : V, ¬ G.Adj v w} := by
    refine ⟨fun ⟨v, hv⟩ ↦ ?_⟩
    have hd : G.degree v = 0 := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      exact hv w ((G.mem_neighborFinset v w).mp hw)
    have := hdeg v
    omega
  have hiso_card : Nat.card {v : V // ∀ w : V, ¬ G.Adj v w} = 0 :=
    Nat.card_eq_fintype_card.trans Fintype.card_eq_zero
  have hcomp_pos : 1 ≤ Nat.card G.ConnectedComponent := by
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    exact Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨⟨G.connectedComponentMk v₀⟩, inferInstance⟩)
  have h3F : 3 * Fintype.card S.Face ≤ 2 * G.edgeFinset.card := by
    have hsum := S.sum_faceLen_eq_two_mul_card_edgeFinset
    have h3 : ∑ _ : S.Face, (3 : ℕ) ≤ ∑ f : S.Face, S.faceLen f := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      obtain ⟨d, rfl⟩ := S.faceOf_surjective f
      rw [faceLen_eq_rotationFaceDegree S d]
      exact three_le_rotationFaceDegree S.isGraphRotation hdeg (rotationFaceOf G S.rot d)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h3
    omega
  have heuler := S.euler_zero
  have hVcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hEcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hFcard : orbitCount (G.dartSymmPerm * S.rot) = Fintype.card S.Face := by
    rw [← S.card_face_eq_orbitCount, Nat.card_eq_fintype_card]
  rw [hVcard, hEcard, hFcard, hiso_card] at heuler
  omega

private lemma card_edgeFinset_add_six_le_aux :
    ∀ n : ℕ, 3 ≤ n → ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj],
      G.IsCombPlanar → Fintype.card V = n →
      G.edgeFinset.card + 6 ≤ 3 * Fintype.card V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn V _ G _ hG hcard
    classical
    by_cases h3 : n = 3
    · have hle : G.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
        Finset.card_le_card (edgeFinset_mono le_top)
      rw [card_edgeFinset_top_eq_card_choose_two, hcard, h3] at hle
      have hchoose : Nat.choose 3 2 = 3 := by decide
      omega
    · by_cases hdeg : ∀ v : V, 2 ≤ G.degree v
      · exact card_edgeFinset_add_six_le_of_two_le_degree hG (by omega) hdeg
      · push Not at hdeg
        obtain ⟨v, hv⟩ := hdeg
        have hcard' : Fintype.card {x : V | x ≠ v} = n - 1 := by
          change Fintype.card {x : V // x ≠ v} = n - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        have hih := ih (n - 1) (by omega) (by omega) (hG.induce {x : V | x ≠ v}) hcard'
        have hedge := card_edgeFinset_le_induce_compl_add_degree G v
        omega

/-- **Euler planar edge bound (cleared subtraction)**: every combinatorially planar graph on at
least `3` vertices satisfies `|E(G)| + 6 ≤ 3 |V|`. -/
theorem IsCombPlanar.card_edgeFinset_add_six_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsCombPlanar) (hV : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card V :=
  card_edgeFinset_add_six_le_aux (Fintype.card V) hV hG rfl

/-- **Euler planar edge bound**: every combinatorially planar graph on at least `3` vertices
satisfies `|E(G)| ≤ 3 |V| - 6`. -/
theorem IsCombPlanar.card_edgeFinset_le {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsCombPlanar) (hV : 3 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  have h := hG.card_edgeFinset_add_six_le hV
  omega

/-- **Triangle-free planar edge bound (cleared subtraction)**: every triangle-free combinatorially
planar graph on at least `3` vertices satisfies `|E(G)| + 4 ≤ 2 |V|`. -/
theorem IsCombPlanar.card_edgeFinset_add_four_le_of_triangleFree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCombPlanar) (hcf : G.CliqueFree 3)
    (hV : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V := by
  have hg := (isCombPlanar_iff_graphGenus_eq_zero G).mp hG
  have h := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree G hcf hV
  rw [hg] at h
  omega

/-- **Triangle-free planar edge bound**: every triangle-free combinatorially planar graph on at
least `3` vertices satisfies `|E(G)| ≤ 2 |V| - 4`. -/
theorem IsCombPlanar.card_edgeFinset_le_of_triangleFree {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCombPlanar) (hcf : G.CliqueFree 3)
    (hV : 3 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 2 * Fintype.card V - 4 := by
  have h := hG.card_edgeFinset_add_four_le_of_triangleFree hcf hV
  omega

/-- The complete graph $K_5$ is not combinatorially planar. -/
theorem not_isCombPlanar_complete_five : ¬ (completeGraph (Fin 5)).IsCombPlanar := by
  intro h
  have hle := h.card_edgeFinset_add_six_le (by simp)
  have hcard : (completeGraph (Fin 5)).edgeFinset.card = 10 := by
    change (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  simp only [Fintype.card_fin] at hle
  omega

/-- The complete bipartite graph $K_{3,3}$ is not combinatorially planar. -/
theorem not_isCombPlanar_completeBipartite_three_three :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsCombPlanar := by
  rw [isCombPlanar_iff_graphGenus_eq_zero, graphGenus_completeBipartiteGraph_fin_three]
  decide

end EdgeBounds

/-! ### 5. Minimum Degree at Most Five, $5$-Degeneracy, and $6$-Colorability -/

section DegeneracyAndSixColor

/-- Every nonempty finite combinatorially planar graph has a vertex of degree at most `5`. -/
theorem IsCombPlanar.exists_degree_le_five {V : Type u} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCombPlanar) :
    ∃ v : V, G.degree v ≤ 5 := by
  by_cases hV : Fintype.card V < 3
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hlt := G.degree_lt_card_verts v
    exact ⟨v, by omega⟩
  · by_contra h
    push Not at h
    have hsum : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
      have h6 : ∑ _ : V, (6 : ℕ) ≤ ∑ v : V, G.degree v :=
        Finset.sum_le_sum fun v _ ↦ h v
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h6
      omega
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    have hedge := hG.card_edgeFinset_add_six_le (by omega)
    omega

/-- Every combinatorially planar graph is $5$-subgraph-degenerate. -/
theorem IsCombPlanar.isSubgraphDegenerate_five {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) : G.IsSubgraphDegenerate 5 := by
  classical
  have : Finite V := hG.finite
  rw [isSubgraphDegenerate_iff_forall_induce]
  intro S hS
  have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  exact (hG.induce (S : Set V)).exists_degree_le_five

/-- Every combinatorially planar graph is $5$-degenerate. -/
theorem IsCombPlanar.isDegenerate_five {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) : G.IsDegenerate 5 := by
  have : Finite V := hG.finite
  exact hG.isSubgraphDegenerate_five.isDegenerate

/-- Every combinatorially planar graph has degeneracy at most `5`. -/
theorem IsCombPlanar.degeneracy_le_five {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) : G.degeneracy ≤ 5 :=
  hG.isSubgraphDegenerate_five.degeneracy_le

/-- Every combinatorially planar graph is $6$-colorable. -/
theorem IsCombPlanar.colorable_six {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) : G.Colorable 6 :=
  hG.isDegenerate_five.colorable_of_finite

end DegeneracyAndSixColor

/-! ### 6. Kempe-Chain Switching and Heawood's Five-Color Theorem -/

section KempeAndFiveColor

/-- The **Kempe `(a, b)`-subgraph** of a proper coloring `c : G.Coloring α`, containing precisely
those edges of `G` whose endpoints both receive colors in `{a, b}`. -/
def kempeSubgraph {V : Type u} {α : Type v} (G : SimpleGraph V) (c : G.Coloring α)
    (a b : α) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (c u = a ∨ c u = b) ∧ (c v = a ∨ c v = b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `SimpleGraph.kempeSubgraph`. -/
theorem kempeSubgraph_def {V : Type u} {α : Type v} (G : SimpleGraph V) (c : G.Coloring α)
    (a b : α) :
    G.kempeSubgraph c a b =
      { Adj := fun u v ↦ G.Adj u v ∧ (c u = a ∨ c u = b) ∧ (c v = a ∨ c v = b)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := by rfl

/-- Adjacency characterization for `SimpleGraph.kempeSubgraph`. -/
@[simp, grind =] theorem kempeSubgraph_adj {V : Type u} {α : Type v} (G : SimpleGraph V)
    (c : G.Coloring α) (a b : α) {u v : V} :
    (G.kempeSubgraph c a b).Adj u v ↔
      G.Adj u v ∧ (c u = a ∨ c u = b) ∧ (c v = a ∨ c v = b) := by rfl

/-- The Kempe subgraph is a spanning subgraph of `G`. -/
theorem kempeSubgraph_le {V : Type u} {α : Type v} (G : SimpleGraph V) (c : G.Coloring α)
    (a b : α) : G.kempeSubgraph c a b ≤ G :=
  fun _ _ h ↦ h.1

/-- The **Kempe-chain switch** of a proper coloring `c : G.Coloring α` on the `(a, b)`-component
of `u`: swaps colors `a` and `b` on every vertex reachable from `u` in `G.kempeSubgraph c a b`
and leaves all other vertices unchanged. -/
noncomputable def Coloring.kempeSwitch {V : Type u} {α : Type v} {G : SimpleGraph V}
    (c : G.Coloring α) (a b : α) (u : V) : G.Coloring α := by
  classical
  refine Coloring.mk
    (fun x ↦ if (G.kempeSubgraph c a b).Reachable u x then Equiv.swap a b (c x) else c x) ?_
  intro x y hxy
  have hne : c x ≠ c y := c.valid hxy
  split_ifs with hx hy hy
  · exact fun h ↦ hne ((Equiv.swap a b).injective h)
  · intro heq
    by_cases hcab : c x = a ∨ c x = b
    · have hyab : c y = a ∨ c y = b := by
        rw [← heq]
        rcases hcab with hca | hcb
        · right; rw [hca, Equiv.swap_apply_left]
        · left; rw [hcb, Equiv.swap_apply_right]
      exact hy (hx.trans (SimpleGraph.Adj.reachable ⟨hxy, hcab, hyab⟩))
    · push Not at hcab
      rw [Equiv.swap_apply_of_ne_of_ne hcab.1 hcab.2] at heq
      exact hne heq
  · intro heq
    by_cases hcab : c y = a ∨ c y = b
    · have hxab : c x = a ∨ c x = b := by
        rw [heq]
        rcases hcab with hca | hcb
        · right; rw [hca, Equiv.swap_apply_left]
        · left; rw [hcb, Equiv.swap_apply_right]
      exact hx (hy.trans (SimpleGraph.Adj.reachable ⟨hxy.symm, hcab, hxab⟩))
    · push Not at hcab
      rw [Equiv.swap_apply_of_ne_of_ne hcab.1 hcab.2] at heq
      exact hne heq
  · exact hne

/-- Inside the Kempe component of `u`, `kempeSwitch` applies `Equiv.swap a b`. -/
theorem Coloring.kempeSwitch_apply_of_reachable {V : Type u} {α : Type v} [DecidableEq α]
    {G : SimpleGraph V} (c : G.Coloring α) (a b : α) {u x : V}
    (hx : (G.kempeSubgraph c a b).Reachable u x) :
    c.kempeSwitch a b u x = Equiv.swap a b (c x) := by
  have hdef : c.kempeSwitch a b u x =
      @ite α ((G.kempeSubgraph c a b).Reachable u x) (Classical.propDecidable _)
        (@Equiv.swap α (Classical.decEq α) a b (c x)) (c x) := rfl
  rw [hdef, @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ (h hx).elim]
  congr 1
  rw [Subsingleton.elim (Classical.decEq α) ‹DecidableEq α›]

/-- Outside the Kempe component of `u`, `kempeSwitch` preserves the color of `x`. -/
theorem Coloring.kempeSwitch_apply_of_not_reachable {V : Type u} {α : Type v}
    {G : SimpleGraph V} (c : G.Coloring α) (a b : α) {u x : V}
    (hx : ¬ (G.kempeSubgraph c a b).Reachable u x) :
    c.kempeSwitch a b u x = c x := by
  have hdef : c.kempeSwitch a b u x =
      @ite α ((G.kempeSubgraph c a b).Reachable u x) (Classical.propDecidable _)
        (@Equiv.swap α (Classical.decEq α) a b (c x)) (c x) := rfl
  rw [hdef, @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ (hx h).elim]

/-- `kempeSwitch` leaves every vertex whose color is neither `a` nor `b` unchanged. -/
theorem Coloring.kempeSwitch_apply_of_ne {V : Type u} {α : Type v}
    {G : SimpleGraph V} (c : G.Coloring α) (a b : α) (u x : V)
    (ha : c x ≠ a) (hb : c x ≠ b) :
    c.kempeSwitch a b u x = c x := by
  classical
  by_cases hx : (G.kempeSubgraph c a b).Reachable u x
  · rw [c.kempeSwitch_apply_of_reachable a b hx, Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact c.kempeSwitch_apply_of_not_reachable a b hx

/-- At `u` itself, `kempeSwitch` sends color `a` to `b`. -/
theorem Coloring.kempeSwitch_apply_self_of_eq_left {V : Type u} {α : Type v}
    {G : SimpleGraph V} (c : G.Coloring α) (a b : α) {u : V} (hu : c u = a) :
    c.kempeSwitch a b u u = b := by
  classical
  rw [c.kempeSwitch_apply_of_reachable a b Reachable.rfl, hu, Equiv.swap_apply_left]

/-- At `u` itself, `kempeSwitch` sends color `b` to `a`. -/
theorem Coloring.kempeSwitch_apply_self_of_eq_right {V : Type u} {α : Type v}
    {G : SimpleGraph V} (c : G.Coloring α) (a b : α) {u : V} (hu : c u = b) :
    c.kempeSwitch a b u u = a := by
  classical
  rw [c.kempeSwitch_apply_of_reachable a b Reachable.rfl, hu, Equiv.swap_apply_right]

private lemma exists_nonadj_neighbors_of_degree_five {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCombPlanar) {v : V}
    (hdeg : G.degree v = 5) :
    ∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ ¬ G.Adj u₁ u₂ := by
  classical
  by_contra h
  push Not at h
  have hcard : (G.neighborFinset v).card = 5 := by
    rw [G.card_neighborFinset_eq_degree, hdeg]
  let e : Fin 5 ≃ G.neighborFinset v := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, hcard])).symm
  let emb : completeGraph (Fin 5) ↪g G :=
    { toFun := fun i ↦ (e i).1
      inj' := fun i j hij ↦ e.injective (Subtype.ext hij)
      map_rel_iff' := by
        intro i j
        constructor
        · intro hadj hij
          subst hij
          exact G.loopless.irrefl _ hadj
        · intro hij
          exact h (e i).1 (e j).1 ((G.mem_neighborFinset v _).mp (e i).2)
            ((G.mem_neighborFinset v _).mp (e j).2)
            (fun heq ↦ hij (e.injective (Subtype.ext heq))) }
  exact not_isCombPlanar_complete_five (emb.isCombPlanar hG)

private lemma colorable_five_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      Fintype.card V = n → G.IsCombPlanar → G.Colorable 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hcard hG
    classical
    by_cases hn : n = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (hcard.trans hn)
      exact ⟨Coloring.mk isEmptyElim fun {v} ↦ isEmptyElim v⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, hv⟩ := hG.exists_degree_le_five
      by_cases hlt : G.degree v < 5
      · let V' := {x : V // x ≠ v}
        let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
        have hcard' : Fintype.card V' = n - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        obtain ⟨c'⟩ := ih (n - 1) (by omega) hcard' (hG.induce {x : V | x ≠ v})
        let used : Finset (Fin 5) :=
          (G.neighborFinset v).attach.image fun ⟨w, hw⟩ ↦
            c' ⟨w, fun hwv ↦ G.loopless.irrefl v (hwv ▸ (G.mem_neighborFinset v w).mp hw)⟩
        have hused_lt : used.card < (Finset.univ : Finset (Fin 5)).card := by
          calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
            _ = (G.neighborFinset v).card := Finset.card_attach
            _ = G.degree v := G.card_neighborFinset_eq_degree v
            _ < 5 := hlt
            _ = (Finset.univ : Finset (Fin 5)).card := by simp
        obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        refine ⟨Coloring.mk (fun x ↦ if hx : x = v then col else c' ⟨x, hx⟩) ?_⟩
        intro x y hxy
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx hy; exact (G.loopless.irrefl _ hxy).elim
        · subst hx
          simp only [dite_true, dite_false, hy]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨⟨y, (G.mem_neighborFinset x y).mpr hxy⟩,
            Finset.mem_attach _ _, heq.symm⟩)
        · subst hy
          simp only [dite_true, dite_false, hx]
          intro heq
          exact hcol (Finset.mem_image.mpr ⟨⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩,
            Finset.mem_attach _ _, heq⟩)
        · simp only [dite_false, hx, hy]
          exact c'.valid hxy
      · have hdeg5 : G.degree v = 5 := by omega
        obtain ⟨u₁, u₂, hv1, hv2, hu12, hnotadj⟩ :=
          exists_nonadj_neighbors_of_degree_five hG hdeg5
        let e₁ : Sym2 V := s(v, u₁)
        let G₁ := G.contractEdge e₁
        let π₁ := contractProj e₁
        have hG₁ : G₁.IsCombPlanar := hG.contractEdge hv1
        have hπ₁_ne : π₁ v ≠ π₁ u₂ := by
          intro heq
          rcases (contractProj_eq_iff (e := e₁)).mp heq with h | h
          · exact G.ne_of_adj hv2 h
          · rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact hu12 h2.symm
            · exact G.ne_of_adj hv1 h1
        have h12 : G₁.Adj (π₁ v) (π₁ u₂) :=
          (contractEdge_adj_iff (G := G) (e := e₁)).mpr ⟨hπ₁_ne, v, u₂, hv2, rfl, rfl⟩
        let e₂ : Sym2 (Quotient (edgeSetoid e₁)) := s(π₁ v, π₁ u₂)
        let G₂ := G₁.contractEdge e₂
        let π₂ := contractProj e₂
        have hG₂ : G₂.IsCombPlanar := hG₁.contractEdge h12
        have hcard₁ : Fintype.card (Quotient (edgeSetoid e₁)) + 1 = n := by
          rw [← hcard]; exact hv1.card_quotient_edgeSetoid_add_one
        have hcard₂ : Fintype.card (Quotient (edgeSetoid e₂)) + 1 =
            Fintype.card (Quotient (edgeSetoid e₁)) :=
          h12.card_quotient_edgeSetoid_add_one
        obtain ⟨c₂⟩ := ih (Fintype.card (Quotient (edgeSetoid e₂))) (by omega) rfl hG₂
        have hproj_eq : π₂ (π₁ u₁) = π₂ (π₁ u₂) := by
          have hu₁v : π₁ u₁ = π₁ v :=
            (contractProj_eq_iff (e := e₁)).mpr (Or.inr Sym2.eq_swap)
          rw [hu₁v]
          exact (contractProj_eq_iff (e := e₂)).mpr (Or.inr rfl)
        let used : Finset (Fin 5) :=
          ((G.neighborFinset v).erase u₁).image fun w ↦ c₂ (π₂ (π₁ w))
        have hu₁_mem : u₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v u₁).mpr hv1
        have hused_lt : used.card < (Finset.univ : Finset (Fin 5)).card := by
          calc used.card ≤ ((G.neighborFinset v).erase u₁).card := Finset.card_image_le
            _ = (G.neighborFinset v).card - 1 := Finset.card_erase_of_mem hu₁_mem
            _ = G.degree v - 1 := by rw [G.card_neighborFinset_eq_degree]
            _ = 4 := by omega
            _ < 5 := by decide
            _ = (Finset.univ : Finset (Fin 5)).card := by simp
        obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        have hnbr_ne : ∀ w : V, G.Adj v w → c₂ (π₂ (π₁ w)) ≠ col := by
          intro w hvw heq
          by_cases hwu₁ : w = u₁
          · subst hwu₁
            rw [hproj_eq] at heq
            exact hcol (Finset.mem_image.mpr ⟨u₂,
              Finset.mem_erase.mpr ⟨hu12.symm, (G.mem_neighborFinset v u₂).mpr hv2⟩, heq⟩)
          · exact hcol (Finset.mem_image.mpr ⟨w,
              Finset.mem_erase.mpr ⟨hwu₁, (G.mem_neighborFinset v w).mpr hvw⟩, heq⟩)
        refine ⟨Coloring.mk (fun x ↦ if x = v then col else c₂ (π₂ (π₁ x))) ?_⟩
        intro x y hxy
        by_cases hx : x = v <;> by_cases hy : y = v
        · subst hx hy; exact (G.loopless.irrefl _ hxy).elim
        · subst hx
          simp only [ite_true, ite_false, hy]
          exact (hnbr_ne y hxy).symm
        · subst hy
          simp only [ite_true, ite_false, hx]
          exact hnbr_ne x hxy.symm
        · simp only [ite_false, hx, hy]
          have hπ₁_xy : π₁ x ≠ π₁ y := by
            intro h
            rcases (contractProj_eq_iff (e := e₁)).mp h with hxy' | hxy'
            · exact G.ne_of_adj hxy hxy'
            · rcases Sym2.eq_iff.mp hxy' with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hx h1
              · exact hy h2
          have hG₁_xy : G₁.Adj (π₁ x) (π₁ y) :=
            (contractEdge_adj_iff (G := G) (e := e₁)).mpr ⟨hπ₁_xy, x, y, hxy, rfl, rfl⟩
          have hπ₁_eq_v : ∀ z : V, z ≠ v → π₁ z = π₁ v → z = u₁ := by
            intro z hz hzv
            rcases (contractProj_eq_iff (e := e₁)).mp hzv with h | h
            · exact (hz h).elim
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hz h1).elim
              · exact h1
          have hπ₁_eq_u₂ : ∀ z : V, z ≠ v → π₁ z = π₁ u₂ → z = u₂ := by
            intro z hz hzu₂
            rcases (contractProj_eq_iff (e := e₁)).mp hzu₂ with h | h
            · exact h
            · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact (hz h1).elim
              · exact (G.ne_of_adj hv2 h2.symm).elim
          have hπ₂_xy : π₂ (π₁ x) ≠ π₂ (π₁ y) := by
            intro h
            rcases (contractProj_eq_iff (e := e₂)).mp h with h' | h'
            · exact hπ₁_xy h'
            · rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact hnotadj ((hπ₁_eq_v x hx h1) ▸ (hπ₁_eq_u₂ y hy h2) ▸ hxy)
              · exact hnotadj ((hπ₁_eq_v y hy h2) ▸ (hπ₁_eq_u₂ x hx h1) ▸ hxy.symm)
          have hG₂_xy : G₂.Adj (π₂ (π₁ x)) (π₂ (π₁ y)) :=
            (contractEdge_adj_iff (G := G₁) (e := e₂)).mpr ⟨hπ₂_xy, π₁ x, π₁ y, hG₁_xy, rfl, rfl⟩
          exact c₂.valid hG₂_xy

/-- **Heawood's Five-Color Theorem**: every combinatorially planar simple graph is
$5$-colorable. -/
theorem IsCombPlanar.colorable_five {V : Type u} {G : SimpleGraph V}
    (hG : G.IsCombPlanar) : G.Colorable 5 := by
  classical
  have : Finite V := hG.finite
  let _ : Fintype V := Fintype.ofFinite V
  exact colorable_five_aux (Fintype.card V) rfl hG

end KempeAndFiveColor

/-! ### 7. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every edgeless finite graph is combinatorially planar. -/
theorem isCombPlanar_bot {V : Type u} [Finite V] : (⊥ : SimpleGraph V).IsCombPlanar := by
  rw [isCombPlanar_iff_graphGenus_eq_zero]
  exact graphGenus_bot

/-- Every cycle graph $C_n$ is combinatorially planar. -/
theorem isCombPlanar_cycleGraph (n : ℕ) : (cycleGraph n).IsCombPlanar := by
  rw [isCombPlanar_iff_graphGenus_eq_zero]
  exact graphGenus_cycleGraph n

/-- The complete graph $K_4$ is combinatorially planar. -/
theorem isCombPlanar_complete_four : (completeGraph (Fin 4)).IsCombPlanar := by
  rw [isCombPlanar_iff_graphGenus_eq_zero]
  exact graphGenus_top_fin_four

/-- The $4$-cycle $C_4$ is combinatorially planar. -/
theorem isCombPlanar_cycleGraph_four : (cycleGraph 4).IsCombPlanar :=
  isCombPlanar_cycleGraph 4

private def k4Next : Fin 4 → Fin 4 → Fin 4
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1 | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0 | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0 | _, b => b

private def k4Prev : Fin 4 → Fin 4 → Fin 4
  | 0, 2 => 1 | 0, 3 => 2 | 0, 1 => 3 | 1, 3 => 0 | 1, 2 => 3 | 1, 0 => 2
  | 2, 1 => 0 | 2, 3 => 1 | 2, 0 => 3 | 3, 2 => 0 | 3, 1 => 2 | 3, 0 => 1 | _, b => b

private def k4Rot : Perm (completeGraph (Fin 4)).Dart where
  toFun d := ⟨(d.fst, k4Next d.fst d.snd),
    (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ k4Next a b) d.fst d.snd d.adj⟩
  invFun d := ⟨(d.fst, k4Prev d.fst d.snd),
    (by decide : ∀ a b : Fin 4, a ≠ b → a ≠ k4Prev a b) d.fst d.snd d.adj⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl
    ((by decide : ∀ a b : Fin 4, a ≠ b → k4Prev a (k4Next a b) = b) d.fst d.snd d.adj))
  right_inv d := Dart.ext _ _ (Prod.ext rfl
    ((by decide : ∀ a b : Fin 4, a ≠ b → k4Next a (k4Prev a b) = b) d.fst d.snd d.adj))

private lemma isGraphRotation_k4Rot : IsGraphRotation (completeGraph (Fin 4)) k4Rot := by
  intro d₁ d₂
  constructor
  · rintro ⟨k, hk⟩
    have hfst : ∀ m : ℤ, ∀ d : (completeGraph (Fin 4)).Dart, ((k4Rot ^ m) d).fst = d.fst := by
      intro m
      refine Int.induction_on m (fun _ ↦ rfl) (fun n ih d ↦ ?_) (fun n ih d ↦ ?_)
      · rw [zpow_add, zpow_one]; exact ih (k4Rot d)
      · rw [sub_eq_add_neg, zpow_add, zpow_neg_one]; exact ih (k4Rot⁻¹ d)
    have h1 := hfst k d₁
    change (k4Rot ^ k) d₁ = d₂ at hk
    rw [hk] at h1
    exact h1.symm
  · intro hfst
    rcases d₁ with ⟨⟨a, b⟩, hab⟩; rcases d₂ with ⟨⟨a', c⟩, hac⟩
    dsimp only at hfst; subst hfst
    rcases (by decide : ∀ a b c : Fin 4, a ≠ b → a ≠ c →
      b = c ∨ k4Next a b = c ∨ k4Next a (k4Next a b) = c) a b c hab hac with h | h | h
    · exact ⟨0, Dart.ext _ _ (Prod.ext rfl h)⟩
    · exact ⟨1, Dart.ext _ _ (Prod.ext rfl h)⟩
    · exact ⟨2, Dart.ext _ _ (Prod.ext rfl h)⟩

private lemma rotationGenus_k4Rot : rotationGenus (completeGraph (Fin 4)) k4Rot = 0 := by
  have hconn : (completeGraph (Fin 4)).Connected := Connected.mk fun u v ↦ by
    by_cases h : u = v
    · subst h; exact Reachable.rfl
    · exact SimpleGraph.Adj.reachable h
  have hd : Nonempty (completeGraph (Fin 4)).Dart := ⟨⟨(0, 1), by decide⟩⟩
  have heuler := euler_formula_of_isGraphRotation hconn hd isGraphRotation_k4Rot
  have hface3 : ∀ d : (completeGraph (Fin 4)).Dart,
      (rotationFacePerm (completeGraph (Fin 4)) k4Rot)^[3] d = d := fun ⟨⟨a, b⟩, hab⟩ ↦ by
    have ⟨h1, h2⟩ := (by decide : ∀ a b : Fin 4, a ≠ b →
      k4Prev (k4Prev b a) b = a ∧ k4Prev a (k4Prev b a) = b) a b hab
    exact Dart.ext _ _ (Prod.ext h1 (by
      change k4Prev (k4Prev (k4Prev b a) b) (k4Prev b a) = b
      rw [h1]; exact h2))
  have hmin : ∀ v : Fin 4, 2 ≤ (completeGraph (Fin 4)).degree v := fun v ↦ by
    have hdeg3 : (completeGraph (Fin 4)).degree v = 3 := by
      rw [← card_neighborFinset_eq_degree]
      revert v
      decide
    omega
  have hdeg3 : ∀ f : RotationFace (completeGraph (Fin 4)) k4Rot,
      rotationFaceDegree (completeGraph (Fin 4)) k4Rot f = 3 := fun f ↦ by
    obtain ⟨d, rfl⟩ := rotationFaceOf_surjective (completeGraph (Fin 4)) k4Rot f
    have hge : 3 ≤ rotationFaceDegree (completeGraph (Fin 4)) k4Rot
        (rotationFaceOf (completeGraph (Fin 4)) k4Rot d) :=
      three_le_rotationFaceDegree isGraphRotation_k4Rot hmin _
    have hle : rotationFaceDegree (completeGraph (Fin 4)) k4Rot
        (rotationFaceOf (completeGraph (Fin 4)) k4Rot d) ≤ 3 := by
      rw [rotationFaceDegree_eq_minimalPeriod]
      exact Function.IsPeriodicPt.minimalPeriod_le (by decide) (hface3 d)
    omega
  have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges (completeGraph (Fin 4)) k4Rot
  have hsum3 : ∑ f : RotationFace (completeGraph (Fin 4)) k4Rot,
      rotationFaceDegree (completeGraph (Fin 4)) k4Rot f =
      3 * Fintype.card (RotationFace (completeGraph (Fin 4)) k4Rot) := by
    rw [Finset.sum_congr rfl fun f _ ↦ hdeg3 f, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  have hE : (completeGraph (Fin 4)).edgeFinset.card = 6 := by
    change (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  have hF : Fintype.card (RotationFace (completeGraph (Fin 4)) k4Rot) = 4 := by omega
  simp only [Fintype.card_fin, hE, hF] at heuler
  omega

/-- Explicit genus-zero rotation system on the complete graph $K_4$ on `Fin 4`, realizing the
tetrahedral spherical embedding with four triangular faces (`|V| = 4`, `|E| = 6`, `|F| = 4`). -/
def GenusZeroSystem.completeFour : GenusZeroSystem (completeGraph (Fin 4)) :=
  GenusZeroSystem.ofRotationGenusZero isGraphRotation_k4Rot rotationGenus_k4Rot

/-- Sharpness witness for the general Euler edge bound `|E| = 3|V| - 6`: the complete graph $K_4$
is combinatorially planar with `|V| = 4` and `|E| = 6 = 3 * 4 - 6`. -/
theorem complete_four_sharp_edge_bound :
    (completeGraph (Fin 4)).IsCombPlanar ∧
      (completeGraph (Fin 4)).edgeFinset.card = 3 * Fintype.card (Fin 4) - 6 := by
  refine ⟨isCombPlanar_complete_four, ?_⟩
  change (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 3 * Fintype.card (Fin 4) - 6
  rw [card_edgeFinset_top_eq_card_choose_two]
  decide

/-- Sharpness witness for the triangle-free Euler edge bound `|E| = 2|V| - 4`: the $4$-cycle $C_4$
is combinatorially planar, triangle-free, and satisfies `|E| = 4 = 2 * 4 - 4`. -/
theorem cycleGraph_four_sharp_edge_bound :
    (cycleGraph 4).IsCombPlanar ∧ (cycleGraph 4).CliqueFree 3 ∧
      (cycleGraph 4).edgeFinset.card = 2 * Fintype.card (Fin 4) - 4 := by
  refine ⟨isCombPlanar_cycleGraph_four, ?_, ?_⟩
  · intro s hs
    rw [isNClique_iff] at hs
    have : ∀ a b c : Fin 4, (cycleGraph 4).Adj a b → (cycleGraph 4).Adj a c →
        (cycleGraph 4).Adj b c → False := by decide
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.2
    exact this a b c
      (hs.1 (by simp) (by simp) hab)
      (hs.1 (by simp) (by simp) hac)
      (hs.1 (by simp) (by simp) hbc)
  · decide

end Witnesses

end SimpleGraph
