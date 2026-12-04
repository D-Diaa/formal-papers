module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.RigidMotion
public import Mathlib.Analysis.Convex.Cone.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Bar-Joint Rigidity, Maxwell--Calladine Index Theorem, and Tensegrity Duality

Foundational linear-algebraic and convex-conic rigidity theory for undirected bar-joint frameworks
and tensegrities on real inner product spaces and finite-dimensional Euclidean spaces:

* **Undirected bar-joint rigidity and equilibrium stresses**:
  `PaperLib.EuclideanGeometry.barRigidityMap` via `Sym2.lift` on edge inner products
  $\langle p(i) - p(j), u(i) - u(j) \rangle$, kernel identification with
  `EuclideanGeometry.asimowRothRigidityMap`, the discrete equilibrium operator
  `PaperLib.EuclideanGeometry.barEquilibriumMap`, discrete integration-by-parts duality
  `PaperLib.EuclideanGeometry.sum_inner_barEquilibriumMap_eq`, and the equilibrium stress subspace
  `PaperLib.EuclideanGeometry.barEquilibriumStressSubmodule` with orthogonal-complement dimension
  duality.
* **Maxwell--Calladine index theorem**: dimension-count identity
  `PaperLib.EuclideanGeometry.maxwell_calladine_index` in $\mathbb{R}^d$ for affinely spanning
  configurations, explicit $2\mathrm{D}$ trivial-flex characterization via
  `EuclideanGeometry.rot90` and `EuclideanGeometry.rot90LI`, and the planar Maxwell--Calladine
  formula `PaperLib.EuclideanGeometry.maxwell_calladine_index_finTwo` assuming only two distinct
  joint positions.
* **Tensegrity cones, Stiemke, and Roth--Whiteley**: unit edge sign assignments
  `PaperLib.EuclideanGeometry.IsUnitEdgeSign`, the closed convex flex cone
  `PaperLib.EuclideanGeometry.tensegrityFlexCone`, virtual-work pairing
  `PaperLib.EuclideanGeometry.tensegrityPairing`, the proper stress cone
  `PaperLib.EuclideanGeometry.tensegrityProperStressCone`, stretched and infinitesimally rigid
  tensegrities, Stiemke's positive-stress characterization, the Roth--Whiteley infinitesimal
  rigidity theorem, and concrete planar unit-square witnesses.

## Main definitions

* `PaperLib.EuclideanGeometry.barRigidityMap`, `PaperLib.EuclideanGeometry.barEquilibriumMap`,
  `PaperLib.EuclideanGeometry.barEquilibriumStressSubmodule`.
* `PaperLib.EuclideanGeometry.IsUnitEdgeSign`, `PaperLib.EuclideanGeometry.tensegrityFlexCone`,
  `PaperLib.EuclideanGeometry.tensegrityPairing`,
  `PaperLib.EuclideanGeometry.tensegrityProperStressCone`.
* `PaperLib.EuclideanGeometry.IsStretchedTensegrity`,
  `PaperLib.EuclideanGeometry.IsInfinitesimallyRigidTensegrity`,
  `PaperLib.EuclideanGeometry.unitSquareXBracedSign`.

## Main results

* `PaperLib.EuclideanGeometry.ker_barRigidityMap_eq_ker_asimowRothRigidityMap`,
  `PaperLib.EuclideanGeometry.isInfinitesimallyRigid_iff_ker_barRigidityMap`,
  `PaperLib.EuclideanGeometry.sum_inner_barEquilibriumMap_eq`,
  `PaperLib.EuclideanGeometry.finrank_ker_barEquilibriumMap_add_finrank_range_barRigidityMap`.
* `PaperLib.EuclideanGeometry.maxwell_calladine_index`,
  `PaperLib.EuclideanGeometry.mem_trivialFlexSubmodule_finTwo_iff`,
  `PaperLib.EuclideanGeometry.trivialFlexSubmodule_finTwo_eq_span_rot90`,
  `PaperLib.EuclideanGeometry.finrank_trivialFlexSubmodule_finTwo_eq_three`,
  `PaperLib.EuclideanGeometry.maxwell_calladine_index_finTwo`.
* `PaperLib.EuclideanGeometry.trivialFlexSubmodule_le_tensegrityFlexCone`,
  `PaperLib.EuclideanGeometry.ker_barRigidityMap_le_tensegrityFlexCone`,
  `PaperLib.EuclideanGeometry.tensegrityPairing_eq_sum_inner`,
  `PaperLib.EuclideanGeometry.mem_tensegrityProperStressCone_iff_equilibrium`,
  `PaperLib.EuclideanGeometry.isInfinitesimallyRigidTensegrity_iff_eq_trivialFlexSubmodule`,
  `PaperLib.EuclideanGeometry.isStretchedTensegrity_iff_exists_pos_properStress`,
  `PaperLib.EuclideanGeometry.isInfinitesimallyRigidTensegrity_iff_bar_and_exists_pos_properStress`.
* `PaperLib.EuclideanGeometry.isInfinitesimallyRigidTensegrity_top_unitSquareConfig_xBraced`,
  `PaperLib.EuclideanGeometry.not_isStretchedTensegrity_top_unitSquareConfig_allCables`,
  `PaperLib.EuclideanGeometry.not_isInfinitesimallyRigidTensegrity_top_unitSquareConfig_allCables`.

## References

* Leonard Asimow and Ben Roth, "The Rigidity of Graphs", *Trans. Amer. Math. Soc.* **245** (1978),
  279--289, DOI `10.1090/s0002-9947-1978-0511410-9`.
* Ben Roth and Walter Whiteley, "Tensegrity Frameworks", *Trans. Amer. Math. Soc.* **265** (1981),
  419--446, DOI `10.1090/s0002-9947-1981-0610958-6`.
* Robert Connelly, "Rigidity and energy", *Invent. Math.* **66** (1982), 11--33,
  DOI `10.1007/bf01404753`.
* Jack Graver, Brigitte Servatius, and Herman Servatius, *Combinatorial Rigidity*, Graduate Studies
  in Mathematics **2**, AMS (1993), DOI `10.1090/gsm/002`.
* Robert Connelly and Walter Whiteley, "Second-Order Rigidity and Prestress Stability for Tensegrity
  Frameworks", *SIAM J. Discrete Math.* **9** (1996), 453--491,
  DOI `10.1137/s0895480192229236`.
* Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  DOI `10.1017/cbo9780511804441`.
-/

public section

open scoped EuclideanGeometry InnerProductSpace

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

/-! ### Undirected Bar-Joint Rigidity Map and Equilibrium Stresses -/

section BarRigidity

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The undirected bar-joint rigidity map $R_{G, p} \colon V^\iota \to \mathbb{R}^{E(G)}$ sending
a vertex velocity assignment $u$ and undirected edge $e = \{i, j\} \in E(G)$ to
$\langle p(i) - p(j), u(i) - u(j) \rangle$, well-defined by symmetry of the real inner product under
simultaneous sign reversal. -/
def barRigidityMap (G : SimpleGraph ι) (p : ι → V) :
    (ι → V) →ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun u e :=
    Sym2.lift ⟨fun i j ↦ ⟪p i - p j, u i - u j⟫_ℝ,
      fun i j ↦ by
        dsimp only
        rw [← neg_sub (p i) (p j), ← neg_sub (u i) (u j), inner_neg_neg]⟩ e.1
  map_add' u v := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with | _ i j =>
    simp only [Pi.add_apply, Sym2.lift_mk]
    rw [show (u i + v i) - (u j + v j) = (u i - u j) + (v i - v j) by abel, inner_add_right]
  map_smul' c u := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with | _ i j =>
    simp only [Pi.smul_apply, Sym2.lift_mk, RingHom.id_apply, smul_eq_mul]
    rw [← smul_sub, real_inner_smul_right]

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.barRigidityMap`. -/
theorem barRigidityMap_def (G : SimpleGraph ι) (p : ι → V) :
    (barRigidityMap G p : (ι → V) → (G.edgeSet → ℝ)) = fun u e ↦
      Sym2.lift ⟨fun i j ↦ ⟪p i - p j, u i - u j⟫_ℝ,
        fun i j ↦ by
          dsimp only
          rw [← neg_sub (p i) (p j), ← neg_sub (u i) (u j), inner_neg_neg]⟩ e.1 := by rfl

/-- Evaluation of `barRigidityMap G p` on a velocity assignment `u` and undirected edge `e`. -/
theorem barRigidityMap_apply (G : SimpleGraph ι) (p : ι → V) (u : ι → V) (e : G.edgeSet) :
    barRigidityMap G p u e =
      Sym2.lift ⟨fun i j ↦ ⟪p i - p j, u i - u j⟫_ℝ,
        fun i j ↦ by
          dsimp only
          rw [← neg_sub (p i) (p j), ← neg_sub (u i) (u j), inner_neg_neg]⟩ e.1 := by rfl

/-- Evaluation of `barRigidityMap G p` on an explicit edge `⟨s(i, j), hij⟩`. -/
@[simp, grind =]
theorem barRigidityMap_apply_mk (G : SimpleGraph ι) (p : ι → V) (u : ι → V) {i j : ι}
    (hij : G.Adj i j) :
    barRigidityMap G p u ⟨s(i, j), hij⟩ = ⟪p i - p j, u i - u j⟫_ℝ := by rfl

/-- The kernel of the undirected bar-joint rigidity map coincides with the kernel of the directed
Asimow--Roth rigidity map `EuclideanGeometry.asimowRothRigidityMap`. -/
theorem ker_barRigidityMap_eq_ker_asimowRothRigidityMap (G : SimpleGraph ι) (p : ι → V) :
    LinearMap.ker (barRigidityMap G p) = LinearMap.ker (asimowRothRigidityMap G p) := by
  ext u
  rw [LinearMap.mem_ker, funext_iff, ← infinitesimalFlexSubmodule_def,
    mem_infinitesimalFlexSubmodule_iff]
  constructor
  · intro h i j hij
    exact (barRigidityMap_apply_mk G p u hij).symm.trans (h ⟨s(i, j), hij⟩)
  · intro h ⟨s, hs⟩
    induction s using Sym2.ind with | _ i j =>
    exact (barRigidityMap_apply_mk G p u hs).trans (h i j hs)

/-- Every trivial infinitesimal flex lies in the kernel of
`PaperLib.EuclideanGeometry.barRigidityMap`. -/
theorem trivialFlexSubmodule_le_ker_barRigidityMap (G : SimpleGraph ι) (p : ι → V) :
    trivialFlexSubmodule p ≤ LinearMap.ker (barRigidityMap G p) := by
  rw [ker_barRigidityMap_eq_ker_asimowRothRigidityMap]
  exact trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p

/-- A bar-joint framework `(G, p)` is infinitesimally rigid iff
`LinearMap.ker (barRigidityMap G p) = trivialFlexSubmodule p`. -/
theorem isInfinitesimallyRigid_iff_ker_barRigidityMap (G : SimpleGraph ι) (p : ι → V) :
    IsInfinitesimallyRigid G p ↔ LinearMap.ker (barRigidityMap G p) = trivialFlexSubmodule p := by
  rw [isInfinitesimallyRigid_iff, ker_barRigidityMap_eq_ker_asimowRothRigidityMap]

end BarRigidity

private lemma eq_zero_of_forall_sum_inner_eq_zero {ι V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] (f : ι → V)
    (h : ∀ u : ι → V, ∑ j : ι, ⟪f j, u j⟫_ℝ = 0) : f = 0 := by
  classical
  ext i
  let ui : ι → V := Pi.single i (f i)
  have hsum' : ∑ j : ι, ⟪f j, ui j⟫_ℝ = ⟪f i, f i⟫_ℝ := by
    dsimp only [ui]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp
  exact inner_self_eq_zero.mp (hsum'.symm.trans (h ui))

section EquilibriumStress

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

/-- The bar-joint equilibrium operator $R_{G, p}^* \colon \mathbb{R}^{E(G)} \to V^\iota$ mapping
an edge stress $\omega$ to the net nodal restoring force
$i \mapsto \sum_{j \in N_G(i)} \omega_{\{i, j\}} (p(i) - p(j))$. -/
def barEquilibriumMap (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) :
    (G.edgeSet → ℝ) →ₗ[ℝ] (ι → V) where
  toFun ω i := ∑ j : G.neighborSet i, ω ⟨s(i, j.1), j.2⟩ • (p i - p j.1)
  map_add' ω₁ ω₂ := by
    ext i
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.barEquilibriumMap`. -/
theorem barEquilibriumMap_def (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) :
    (barEquilibriumMap G p : (G.edgeSet → ℝ) → (ι → V)) =
      fun ω i ↦ ∑ j : G.neighborSet i, ω ⟨s(i, j.1), j.2⟩ • (p i - p j.1) := by rfl

/-- Evaluation of `barEquilibriumMap G p` on an edge stress `ω` and vertex `i`. -/
@[simp, grind =]
theorem barEquilibriumMap_apply (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ω : G.edgeSet → ℝ) (i : ι) :
    barEquilibriumMap G p ω i =
      ∑ j : G.neighborSet i, ω ⟨s(i, j.1), j.2⟩ • (p i - p j.1) := by rfl

/-- Discrete adjoint duality between `barEquilibriumMap` and `barRigidityMap`:
$\sum_i \langle (R_{G, p}^* \omega)_i, u_i \rangle = \sum_{e \in E(G)} \omega_e (R_{G, p} u)_e$. -/
theorem sum_inner_barEquilibriumMap_eq (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ω : G.edgeSet → ℝ) (u : ι → V) :
    ∑ i : ι, ⟪barEquilibriumMap G p ω i, u i⟫_ℝ =
      ∑ e : G.edgeSet, ω e * barRigidityMap G p u e := by
  classical
  let eDart : G.Dart ≃ Σ i : ι, G.neighborSet i :=
    { toFun := fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have h1 : ∑ i : ι, ⟪barEquilibriumMap G p ω i, u i⟫_ℝ =
      ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ := by
    calc ∑ i : ι, ⟪barEquilibriumMap G p ω i, u i⟫_ℝ
        = ∑ i : ι, ∑ j : G.neighborSet i, ω ⟨s(i, j.1), j.2⟩ * ⟪p i - p j.1, u i⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [barEquilibriumMap_apply, sum_inner]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_smul_left]
      _ = ∑ s : (Σ i : ι, G.neighborSet i),
            ω ⟨s(s.1, s.2.1), s.2.2⟩ * ⟪p s.1 - p s.2.1, u s.1⟫_ℝ := by
          rw [Fintype.sum_sigma]
      _ = ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ :=
          (Fintype.sum_equiv eDart _ _ fun d ↦ rfl).symm
  have hsymm : ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ =
      ∑ d : G.Dart, ω ⟨d.symm.edge, d.symm.edge_mem⟩ *
        ⟪p d.symm.fst - p d.symm.snd, u d.symm.fst⟫_ℝ :=
    (Fintype.sum_equiv (SimpleGraph.Dart.symm_involutive.toPerm SimpleGraph.Dart.symm)
      _ _ fun _ ↦ rfl).symm
  have hdouble : 2 * ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ =
      ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * barRigidityMap G p u ⟨d.edge, d.edge_mem⟩ := by
    calc 2 * ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ
        = ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ +
            ∑ d : G.Dart, ω ⟨d.symm.edge, d.symm.edge_mem⟩ *
              ⟪p d.symm.fst - p d.symm.snd, u d.symm.fst⟫_ℝ := by
          rw [two_mul, ← hsymm]
      _ = ∑ d : G.Dart, (ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ +
            ω ⟨d.symm.edge, d.symm.edge_mem⟩ *
              ⟪p d.symm.fst - p d.symm.snd, u d.symm.fst⟫_ℝ) :=
          Finset.sum_add_distrib.symm
      _ = ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * barRigidityMap G p u ⟨d.edge, d.edge_mem⟩ := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hedge : (⟨d.symm.edge, d.symm.edge_mem⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ :=
            Subtype.ext d.edge_symm
          have hsub_p : p d.symm.fst - p d.symm.snd = -(p d.fst - p d.snd) := by
            change p d.snd - p d.fst = -(p d.fst - p d.snd); abel
          have hbar : barRigidityMap G p u ⟨d.edge, d.edge_mem⟩ =
              ⟪p d.fst - p d.snd, u d.fst - u d.snd⟫_ℝ :=
            barRigidityMap_apply_mk G p u d.adj
          rw [hedge, hsub_p, inner_neg_left, hbar, inner_sub_right]
          change ω ⟨d.edge, d.edge_mem⟩ * ⟪p d.fst - p d.snd, u d.fst⟫_ℝ +
              ω ⟨d.edge, d.edge_mem⟩ * -⟪p d.fst - p d.snd, u d.snd⟫_ℝ =
            ω ⟨d.edge, d.edge_mem⟩ * (⟪p d.fst - p d.snd, u d.fst⟫_ℝ -
              ⟪p d.fst - p d.snd, u d.snd⟫_ℝ)
          ring
  have hfiber : ∑ d : G.Dart, ω ⟨d.edge, d.edge_mem⟩ * barRigidityMap G p u ⟨d.edge, d.edge_mem⟩ =
      2 * ∑ e : G.edgeSet, ω e * barRigidityMap G p u e := by
    let f : G.Dart → G.edgeSet := fun d ↦ ⟨d.edge, d.edge_mem⟩
    rw [← Finset.sum_fiberwise (Finset.univ : Finset G.Dart) f
      fun d ↦ ω (f d) * barRigidityMap G p u (f d), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ ↦ ?_
    induction s using Sym2.ind with | _ i j =>
    let d₀ : G.Dart := ⟨(i, j), hs⟩
    have hfilt : Finset.univ.filter (fun d : G.Dart ↦ f d = ⟨s(i, j), hs⟩) =
        {d₀, d₀.symm} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, f, ← SimpleGraph.dart_edge_eq_iff]
      rfl
    rw [hfilt, Finset.sum_pair d₀.symm_ne.symm]
    have hd₀ : f d₀ = ⟨s(i, j), hs⟩ := by rfl
    have hd₀s : f d₀.symm = ⟨s(i, j), hs⟩ := Subtype.ext d₀.edge_symm
    rw [hd₀, hd₀s, two_mul]
  linarith

/-- The $\mathbb{R}$-submodule $\ker(R_{G, p}^*) \subseteq \mathbb{R}^{E(G)}$ of equilibrium
self-stresses of a bar-joint framework $(G, p)$. -/
def barEquilibriumStressSubmodule (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) :
    Submodule ℝ (G.edgeSet → ℝ) :=
  LinearMap.ker (barEquilibriumMap G p)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.barEquilibriumStressSubmodule`. -/
theorem barEquilibriumStressSubmodule_def (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) :
    barEquilibriumStressSubmodule G p = LinearMap.ker (barEquilibriumMap G p) := by rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.barEquilibriumStressSubmodule`. -/
@[grind =]
theorem mem_barEquilibriumStressSubmodule_iff {G : SimpleGraph ι} [DecidableRel G.Adj] {p : ι → V}
    {ω : G.edgeSet → ℝ} :
    ω ∈ barEquilibriumStressSubmodule G p ↔
      ∀ i : ι, ∑ j : G.neighborSet i, ω ⟨s(i, j.1), j.2⟩ • (p i - p j.1) = 0 := by
  rw [barEquilibriumStressSubmodule_def, LinearMap.mem_ker, funext_iff]
  rfl

/-- Orthogonal-complement dimension duality between equilibrium self-stresses and the image of the
bar-joint rigidity map:
$\dim \ker(R_{G, p}^*) + \dim \mathrm{range}(R_{G, p}) = |E(G)|$. -/
theorem finrank_ker_barEquilibriumMap_add_finrank_range_barRigidityMap
    (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) :
    Module.finrank ℝ (barEquilibriumStressSubmodule G p) +
        Module.finrank ℝ (LinearMap.range (barRigidityMap G p)) =
      Fintype.card G.edgeSet := by
  classical
  let eLp : (G.edgeSet → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ G.edgeSet :=
    (WithLp.linearEquiv 2 ℝ (G.edgeSet → ℝ)).symm
  let W : Submodule ℝ (EuclideanSpace ℝ G.edgeSet) :=
    (LinearMap.range (barRigidityMap G p)).map eLp.toLinearMap
  have hker_eq : (barEquilibriumStressSubmodule G p).map eLp.toLinearMap = Wᗮ := by
    ext x
    rw [Submodule.mem_map_equiv, Submodule.mem_orthogonal, barEquilibriumStressSubmodule_def,
      LinearMap.mem_ker]
    constructor
    · intro hω y hy
      rw [Submodule.mem_map] at hy
      obtain ⟨z, ⟨u, rfl⟩, rfl⟩ := hy
      have hinner : ⟪eLp.toLinearMap (barRigidityMap G p u), x⟫_ℝ =
          ∑ e : G.edgeSet, (eLp.symm x) e * barRigidityMap G p u e := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, eLp]
      rw [show ⟪(eLp : (G.edgeSet → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet)
          (barRigidityMap G p u), x⟫_ℝ = ⟪eLp.toLinearMap (barRigidityMap G p u), x⟫_ℝ from rfl]
      rw [hinner, ← sum_inner_barEquilibriumMap_eq, hω]
      simp
    · intro horth
      refine eq_zero_of_forall_sum_inner_eq_zero _ fun u ↦ ?_
      rw [sum_inner_barEquilibriumMap_eq]
      have hinner : ∑ e : G.edgeSet, (eLp.symm x) e * barRigidityMap G p u e =
          ⟪eLp.toLinearMap (barRigidityMap G p u), x⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, eLp]
      rw [hinner]
      exact horth _ (Submodule.mem_map.mpr ⟨_, ⟨u, rfl⟩, rfl⟩)
  have hfin_eq : Module.finrank ℝ (barEquilibriumStressSubmodule G p) = Module.finrank ℝ Wᗮ := by
    rw [← hker_eq]
    exact (Submodule.equivMapOfInjective (eLp : (G.edgeSet → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet)
      eLp.injective (barEquilibriumStressSubmodule G p)).finrank_eq
  have hfin_W : Module.finrank ℝ (LinearMap.range (barRigidityMap G p)) = Module.finrank ℝ W :=
    (Submodule.equivMapOfInjective (eLp : (G.edgeSet → ℝ) →ₗ[ℝ] EuclideanSpace ℝ G.edgeSet)
      eLp.injective (LinearMap.range (barRigidityMap G p))).finrank_eq
  rw [hfin_eq, hfin_W, add_comm, W.finrank_add_finrank_orthogonal, finrank_euclideanSpace]

end EquilibriumStress

/-! ### Maxwell--Calladine Index Theorem and Planar Trivial Flexes -/

section MaxwellCalladine

private lemma ker_sub_equilibriumStress_eq_finrank_mul_sub_card
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) :
    (Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) : ℤ) -
        Module.finrank ℝ (barEquilibriumStressSubmodule G p) =
      Module.finrank ℝ V * Fintype.card ι - Fintype.card G.edgeSet := by
  have hrn : Module.finrank ℝ (LinearMap.range (barRigidityMap G p)) +
      Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) =
      Module.finrank ℝ V * Fintype.card ι := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hdual := finrank_ker_barEquilibriumMap_add_finrank_range_barRigidityMap G p
  omega

/-- **Maxwell--Calladine Index Theorem** in $\mathbb{R}^d$: for an affinely spanning finite
bar-joint framework $(G, p)$ in $\mathbb{R}^d$, the kinematic flexibility minus static redundancy
plus $d(d + 1)/2$ equals $d|\iota| - |E(G)|$. -/
theorem maxwell_calladine_index {ι : Type*} [Fintype ι] {d : ℕ}
    (G : SimpleGraph ι) [DecidableRel G.Adj] {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    (Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) -
        Module.finrank ℝ (trivialFlexSubmodule p) : ℤ) -
        Module.finrank ℝ (barEquilibriumStressSubmodule G p) + (d * (d + 1) / 2 : ℤ) =
      d * Fintype.card ι - Fintype.card G.edgeSet := by
  have htriv : Module.finrank ℝ (trivialFlexSubmodule p) = d * (d + 1) / 2 :=
    finrank_trivialFlexSubmodule_of_affineSpan_eq_top hp
  have htwo_dvd : 2 ∣ d * (d + 1) := by
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (d + 1), ?_⟩; rw [hk]; ring
    · refine ⟨d * (k + 1), ?_⟩; rw [hk]; ring
  have hdiv : ((d * (d + 1) / 2 : ℕ) : ℤ) = (d * (d + 1) / 2 : ℤ) := by
    obtain ⟨m, hm⟩ := htwo_dvd
    have hnat : d * (d + 1) / 2 = m := by rw [hm]; omega
    rw [hnat]
    have hint : (d : ℤ) * ((d : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast hm
    rw [hint]
    omega
  have hdiff := ker_sub_equilibriumStress_eq_finrank_mul_sub_card G p
  rw [finrank_euclideanSpace_fin] at hdiff
  linarith [show (Module.finrank ℝ (trivialFlexSubmodule p) : ℤ) = (d * (d + 1) / 2 : ℤ) by
    rw [htriv, hdiv]]

private lemma isSkewSymmetricLinearMap_rot90LI :
    IsSkewSymmetricLinearMap (rot90LI.toLinearMap :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  intro x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two]
  have hx : (rot90LI.toLinearMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) x =
      rot90 x := rot90LI_apply x
  have hy : (rot90LI.toLinearMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) y =
      rot90 y := rot90LI_apply y
  rw [hx, hy]
  simp only [rot90_apply_zero, rot90_apply_one]
  ring

private lemma isSkewSymmetricLinearMap_finTwo_iff
    {A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)} :
    IsSkewSymmetricLinearMap A ↔ ∃ α : ℝ, A = α • rot90LI.toLinearMap := by
  constructor
  · intro hA
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    have h00 : (A e₀) 0 = 0 := by
      have h := hA.inner_self_eq_zero e₀
      simpa [e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using h
    have h11 : (A e₁) 1 = 0 := by
      have h := hA.inner_self_eq_zero e₁
      simpa [e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using h
    have h01 : (A e₀) 1 + (A e₁) 0 = 0 := by
      have h := hA e₀ e₁
      simpa [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] using h
    refine ⟨(A e₀) 1, LinearMap.ext fun x ↦ ?_⟩
    have hx : x = x 0 • e₀ + x 1 • e₁ := by
      ext k
      fin_cases k <;> simp [e₀, e₁]
    have hrot : (rot90LI.toLinearMap :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) x = rot90 x := rot90LI_apply x
    ext k
    conv_lhs => rw [hx, map_add, map_smul, map_smul]
    rw [LinearMap.smul_apply, PiLp.smul_apply, hrot]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases k
    · change x 0 * (A e₀) 0 + x 1 * (A e₁) 0 = (A e₀) 1 * rot90 x 0
      rw [rot90_apply_zero, h00]
      linear_combination x 1 * h01
    · change x 0 * (A e₀) 1 + x 1 * (A e₁) 1 = (A e₀) 1 * rot90 x 1
      rw [rot90_apply_one, h11]
      ring
  · rintro ⟨α, rfl⟩
    exact (skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin 2))).smul_mem α
      isSkewSymmetricLinearMap_rot90LI

/-- Explicit characterization of planar trivial infinitesimal flexes: `u` lies in
`trivialFlexSubmodule p` iff `u i = α • rot90 (p i) + b` for some `α : ℝ` and
`b : EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_trivialFlexSubmodule_finTwo_iff {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)} {u : ι → EuclideanSpace ℝ (Fin 2)} :
    u ∈ trivialFlexSubmodule p ↔
      ∃ α : ℝ, ∃ b : EuclideanSpace ℝ (Fin 2), ∀ i : ι, u i = α • rot90 (p i) + b := by
  rw [mem_trivialFlexSubmodule_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨A, hA, b, hv_eq⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
    obtain ⟨α, rfl⟩ := isSkewSymmetricLinearMap_finTwo_iff.mp hA
    refine ⟨α, b, fun i ↦ ?_⟩
    rw [Function.comp_apply, hv_eq (p i)]
    simp
  · rintro ⟨α, b, hu⟩
    have hskew : IsSkewSymmetricLinearMap (α • rot90LI.toLinearMap) :=
      isSkewSymmetricLinearMap_finTwo_iff.mpr ⟨α, rfl⟩
    refine ⟨fun x ↦ α • rot90 x + b, ?_, funext fun i ↦ (hu i).symm⟩
    simpa [LinearMap.smul_apply, rot90LI_apply] using
      isInfinitesimalRigidMotion_of_skewSymmetric_add_const hskew b

/-- Spanning characterization of planar trivial infinitesimal flexes: `trivialFlexSubmodule p` is
spanned by the infinitesimal rotation `fun i ↦ rot90 (p i)` together with the two constant
coordinate translations. -/
theorem trivialFlexSubmodule_finTwo_eq_span_rot90 {ι : Type*}
    (p : ι → EuclideanSpace ℝ (Fin 2)) :
    trivialFlexSubmodule p =
      Submodule.span ℝ {fun i ↦ rot90 (p i), fun _ ↦ !₂[(1 : ℝ), 0], fun _ ↦ !₂[(0 : ℝ), 1]} := by
  ext u
  rw [mem_trivialFlexSubmodule_finTwo_iff]
  constructor
  · rintro ⟨α, b, hu⟩
    have hdecomp : u = α • (fun i ↦ rot90 (p i)) + b 0 • (fun _ ↦ !₂[(1 : ℝ), 0]) +
        b 1 • (fun _ ↦ !₂[(0 : ℝ), 1]) := by
      ext i k
      rw [hu i]
      fin_cases k <;> simp
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · intro hu
    refine Submodule.span_induction (fun v hv ↦ ?_) ⟨0, 0, fun i ↦ by simp⟩
      (fun v₁ v₂ _ _ ⟨α₁, b₁, h₁⟩ ⟨α₂, b₂, h₂⟩ ↦
        ⟨α₁ + α₂, b₁ + b₂, fun i ↦ by
          rw [Pi.add_apply, h₁ i, h₂ i, add_smul]
          abel⟩)
      (fun r v _ ⟨α, b, hv⟩ ↦
        ⟨r * α, r • b, fun i ↦ by
          rw [Pi.smul_apply, hv i, smul_add, smul_smul]⟩) hu
    rcases hv with rfl | rfl | rfl
    · exact ⟨1, 0, fun i ↦ by simp⟩
    · exact ⟨0, !₂[1, 0], fun i ↦ by simp⟩
    · exact ⟨0, !₂[0, 1], fun i ↦ by simp⟩

/-- In dimension $2$, whenever a configuration `p : ι → EuclideanSpace ℝ (Fin 2)` has at least two
distinct joint positions `p i ≠ p j`, the space `trivialFlexSubmodule p` of trivial infinitesimal
flexes has dimension $3$. -/
theorem finrank_trivialFlexSubmodule_finTwo_eq_three {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)} (hp : ∃ i j : ι, p i ≠ p j) :
    Module.finrank ℝ (trivialFlexSubmodule p) = 3 := by
  have hinj : Function.Injective
      ((restrictToConfig p).domRestrict
        (infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2)))) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ Subtype.ext ?_
    obtain ⟨A, hA, b, hv_eq⟩ := isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp v.2
    obtain ⟨α, rfl⟩ := isSkewSymmetricLinearMap_finTwo_iff.mp hA
    obtain ⟨i, j, hij⟩ := hp
    have hvi : α • rot90 (p i) + b = 0 := by
      have h := congr_fun hv i
      simpa [hv_eq (p i)] using h
    have hvj : α • rot90 (p j) + b = 0 := by
      have h := congr_fun hv j
      simpa [hv_eq (p j)] using h
    have hdiff : α • rot90 (p i - p j) = 0 := by
      rw [← rot90LI_apply (p i - p j), map_sub, rot90LI_apply, rot90LI_apply, smul_sub]
      calc α • rot90 (p i) - α • rot90 (p j)
          = (α • rot90 (p i) + b) - (α • rot90 (p j) + b) := by abel
        _ = 0 - 0 := by rw [hvi, hvj]
        _ = 0 := sub_zero 0
    have hrot_ne : rot90 (p i - p j) ≠ 0 := by
      intro h0
      apply hij
      rw [← sub_eq_zero]
      exact rot90LI.injective (by simpa [rot90LI_apply] using h0)
    have hα : α = 0 := (smul_eq_zero.mp hdiff).resolve_right hrot_ne
    have hb : b = 0 := by simpa [hα] using hvi
    ext x k
    change (v.1 x).ofLp k = ((0 : EuclideanSpace ℝ (Fin 2)).ofLp k)
    rw [hv_eq x, hα, zero_smul, hb, add_zero]
    rfl
  let e : infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ]
      trivialFlexSubmodule p :=
    (LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))
  rw [← e.finrank_eq, finrank_infinitesimalRigidMotionSubmodule 2]

/-- **Planar Maxwell--Calladine Index Theorem**: for any finite planar framework `(G, p)` with at
least two distinct joint positions,
$(\dim \ker R_{G, p} - \dim T_p) - \dim \ker R_{G, p}^* + 3 = 2|\iota| - |E(G)|$. -/
theorem maxwell_calladine_index_finTwo {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : ∃ i j : ι, p i ≠ p j) :
    (Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) -
        Module.finrank ℝ (trivialFlexSubmodule p) : ℤ) -
        Module.finrank ℝ (barEquilibriumStressSubmodule G p) + 3 =
      2 * Fintype.card ι - Fintype.card G.edgeSet := by
  have htriv : Module.finrank ℝ (trivialFlexSubmodule p) = 3 :=
    finrank_trivialFlexSubmodule_finTwo_eq_three hp
  have hdiff := ker_sub_equilibriumStress_eq_finrank_mul_sub_card G p
  rw [finrank_euclideanSpace_fin] at hdiff
  omega

end MaxwellCalladine

/-! ### Tensegrity Cones, Stiemke's Theorem, and Roth--Whiteley Rigidity -/

section TensegrityCones

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A sign assignment $\varepsilon \colon \mathrm{Sym}^2(\iota) \to \mathbb{R}$ is a unit edge sign
for $G$ if $\varepsilon(e) \in \{1, -1\}$ (strut or cable) for every edge $e \in E(G)$. -/
def IsUnitEdgeSign (G : SimpleGraph ι) (ε : Sym2 ι → ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, ε e = 1 ∨ ε e = -1

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsUnitEdgeSign`. -/
theorem isUnitEdgeSign_def (G : SimpleGraph ι) (ε : Sym2 ι → ℝ) :
    IsUnitEdgeSign G ε = ∀ e ∈ G.edgeSet, ε e = 1 ∨ ε e = -1 := by rfl

/-- Equivalence unfolding of `PaperLib.EuclideanGeometry.IsUnitEdgeSign`. -/
@[grind =]
theorem isUnitEdgeSign_iff {G : SimpleGraph ι} {ε : Sym2 ι → ℝ} :
    IsUnitEdgeSign G ε ↔ ∀ e ∈ G.edgeSet, ε e = 1 ∨ ε e = -1 := by rfl

private lemma IsUnitEdgeSign.ne_zero {G : SimpleGraph ι} {ε : Sym2 ι → ℝ}
    (hε : IsUnitEdgeSign G ε) {e : Sym2 ι} (he : e ∈ G.edgeSet) : ε e ≠ 0 := by
  rcases hε e he with h | h <;> simp [h]

/-- The proper convex cone of infinitesimal flexes of a tensegrity $(G, p, \varepsilon)$:
$u \in V^\iota$ belongs to the flex cone iff $\varepsilon(e) (R_{G, p} u)_e \ge 0$ for every edge
$e \in E(G)$. -/
def tensegrityFlexCone (G : SimpleGraph ι) (p : ι → V) (ε : Sym2 ι → ℝ) :
    ProperCone ℝ (ι → V) where
  carrier := {u : ι → V | ∀ e : G.edgeSet, 0 ≤ ε e * barRigidityMap G p u e}
  zero_mem' e := by rw [map_zero, Pi.zero_apply, mul_zero]
  add_mem' {u v} hu hv e := by
    rw [map_add, Pi.add_apply, mul_add]
    exact add_nonneg (hu e) (hv e)
  smul_mem' c {u} hu e := by
    change 0 ≤ ε e * barRigidityMap G p (c.1 • u) e
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_nonneg c.2 (hu e)
  isClosed' := by
    rw [show {u : ι → V | ∀ e : G.edgeSet, 0 ≤ ε e * barRigidityMap G p u e} =
        ⋂ e : G.edgeSet, (fun u : ι → V ↦ ε e * barRigidityMap G p u e) ⁻¹' Set.Ici 0 by
      ext u; simp]
    refine isClosed_iInter fun ⟨s, hs⟩ ↦ isClosed_Ici.preimage ?_
    induction s using Sym2.ind with | _ i j =>
    have hfun : (fun u : ι → V ↦ ε s(i, j) * barRigidityMap G p u ⟨s(i, j), hs⟩) =
        fun u ↦ ε s(i, j) * ⟪p i - p j, u i - u j⟫_ℝ := by
      ext u
      exact congrArg (ε s(i, j) * ·) (barRigidityMap_apply_mk G p u hs)
    rw [hfun]
    exact continuous_const.mul
      (continuous_const.inner ((continuous_apply i).sub (continuous_apply j)))

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.tensegrityFlexCone`. -/
theorem tensegrityFlexCone_def (G : SimpleGraph ι) (p : ι → V) (ε : Sym2 ι → ℝ) :
    (tensegrityFlexCone G p ε : Set (ι → V)) =
      {u : ι → V | ∀ e : G.edgeSet, 0 ≤ ε e * barRigidityMap G p u e} := by rfl

/-- Edge-indexed membership characterization of `PaperLib.EuclideanGeometry.tensegrityFlexCone`. -/
theorem mem_tensegrityFlexCone_edgeSet_iff {G : SimpleGraph ι} {p : ι → V} {ε : Sym2 ι → ℝ}
    {u : ι → V} :
    u ∈ tensegrityFlexCone G p ε ↔ ∀ e : G.edgeSet, 0 ≤ ε e * barRigidityMap G p u e := by rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.tensegrityFlexCone` on adjacent
pairs. -/
@[grind =]
theorem mem_tensegrityFlexCone_iff {G : SimpleGraph ι} {p : ι → V} {ε : Sym2 ι → ℝ}
    {u : ι → V} :
    u ∈ tensegrityFlexCone G p ε ↔
      ∀ i j : ι, G.Adj i j → 0 ≤ ε s(i, j) * ⟪p i - p j, u i - u j⟫_ℝ := by
  rw [mem_tensegrityFlexCone_edgeSet_iff]
  constructor
  · intro h i j hij
    exact (barRigidityMap_apply_mk G p u hij ▸ h ⟨s(i, j), hij⟩)
  · intro h ⟨s, hs⟩
    induction s using Sym2.ind with | _ i j =>
    change 0 ≤ ε s(i, j) * barRigidityMap G p u ⟨s(i, j), hs⟩
    rw [barRigidityMap_apply_mk G p u hs]
    exact h i j hs

/-- Every bar-joint infinitesimal flex belongs to
`PaperLib.EuclideanGeometry.tensegrityFlexCone`. -/
theorem ker_barRigidityMap_le_tensegrityFlexCone (G : SimpleGraph ι) (p : ι → V)
    (ε : Sym2 ι → ℝ) :
    (LinearMap.ker (barRigidityMap G p) : Set (ι → V)) ⊆ tensegrityFlexCone G p ε := by
  intro u hu
  rw [SetLike.mem_coe, mem_tensegrityFlexCone_edgeSet_iff]
  intro e
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hu
  rw [hu, Pi.zero_apply, mul_zero]

/-- Every trivial infinitesimal flex belongs to `PaperLib.EuclideanGeometry.tensegrityFlexCone`. -/
theorem trivialFlexSubmodule_le_tensegrityFlexCone (G : SimpleGraph ι) (p : ι → V)
    (ε : Sym2 ι → ℝ) :
    (trivialFlexSubmodule p : Set (ι → V)) ⊆ tensegrityFlexCone G p ε :=
  Set.Subset.trans (trivialFlexSubmodule_le_ker_barRigidityMap G p)
    (ker_barRigidityMap_le_tensegrityFlexCone G p ε)

section FinitePairing

variable [Fintype ι]

/-- Virtual-work pairing between an edge stress $\omega \colon E(G) \to \mathbb{R}$ and a velocity
assignment $u \colon \iota \to V$:
$(\omega, u) = \sum_{e \in E(G)} \omega_e \varepsilon(e) (R_{G, p} u)_e$. -/
def tensegrityPairing (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) (ω : G.edgeSet → ℝ) (u : ι → V) : ℝ :=
  ∑ e : G.edgeSet, ω e * (ε e * barRigidityMap G p u e)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.tensegrityPairing`. -/
theorem tensegrityPairing_def (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) (ω : G.edgeSet → ℝ) (u : ι → V) :
    tensegrityPairing G p ε ω u = ∑ e : G.edgeSet, ω e * (ε e * barRigidityMap G p u e) := by rfl

/-- The virtual-work pairing vanishes on zero edge weights. -/
@[simp]
theorem tensegrityPairing_zero_left (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) (u : ι → V) : tensegrityPairing G p ε 0 u = 0 := by
  simp [tensegrityPairing_def]

/-- Additivity of the virtual-work pairing in the edge-stress argument. -/
theorem tensegrityPairing_add_left (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) (ω₁ ω₂ : G.edgeSet → ℝ) (u : ι → V) :
    tensegrityPairing G p ε (ω₁ + ω₂) u =
      tensegrityPairing G p ε ω₁ u + tensegrityPairing G p ε ω₂ u := by
  simp only [tensegrityPairing_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of the virtual-work pairing in the edge-stress argument. -/
theorem tensegrityPairing_smul_left (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) (c : ℝ) (ω : G.edgeSet → ℝ) (u : ι → V) :
    tensegrityPairing G p ε (c • ω) u = c * tensegrityPairing G p ε ω u := by
  simp only [tensegrityPairing_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Expressing the virtual-work pairing via `PaperLib.EuclideanGeometry.barEquilibriumMap` on
signed edge
forces $\omega_e \varepsilon(e)$. -/
theorem tensegrityPairing_eq_sum_inner (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) (ω : G.edgeSet → ℝ) (u : ι → V) :
    tensegrityPairing G p ε ω u =
      ∑ i : ι, ⟪barEquilibriumMap G p (fun e ↦ ω e * ε e) i, u i⟫_ℝ := by
  rw [tensegrityPairing_def, sum_inner_barEquilibriumMap_eq]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- The proper stress cone of a tensegrity $(G, p, \varepsilon)$: nonnegative edge weights
$\omega \ge 0$ whose virtual work $(\omega, u)$ vanishes for all $u \in V^\iota$. -/
def tensegrityProperStressCone (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) : ProperCone ℝ (G.edgeSet → ℝ) where
  carrier := {ω : G.edgeSet → ℝ |
    (∀ e : G.edgeSet, 0 ≤ ω e) ∧ ∀ u : ι → V, tensegrityPairing G p ε ω u = 0}
  zero_mem' := ⟨fun _ ↦ le_rfl, fun u ↦ tensegrityPairing_zero_left G p ε u⟩
  add_mem' {ω₁ ω₂} h₁ h₂ := ⟨fun e ↦ add_nonneg (h₁.1 e) (h₂.1 e), fun u ↦ by
    rw [tensegrityPairing_add_left, h₁.2 u, h₂.2 u, add_zero]⟩
  smul_mem' c {ω} h := ⟨fun e ↦ mul_nonneg c.2 (h.1 e), fun u ↦ by
    change tensegrityPairing G p ε (c.1 • ω) u = 0
    rw [tensegrityPairing_smul_left, h.2 u, mul_zero]⟩
  isClosed' := by
    rw [show {ω : G.edgeSet → ℝ |
        (∀ e : G.edgeSet, 0 ≤ ω e) ∧ ∀ u : ι → V, tensegrityPairing G p ε ω u = 0} =
        (⋂ e : G.edgeSet, (fun ω : G.edgeSet → ℝ ↦ ω e) ⁻¹' Set.Ici 0) ∩
          (⋂ u : ι → V, (fun ω : G.edgeSet → ℝ ↦ tensegrityPairing G p ε ω u) ⁻¹' {0}) by
      ext ω; simp]
    refine IsClosed.inter
      (isClosed_iInter fun e ↦ isClosed_Ici.preimage (continuous_apply e))
      (isClosed_iInter fun u ↦ isClosed_singleton.preimage ?_)
    have hfun : (fun ω : G.edgeSet → ℝ ↦ tensegrityPairing G p ε ω u) =
        fun ω ↦ ∑ e : G.edgeSet, ω e * (ε e * barRigidityMap G p u e) := by rfl
    rw [hfun]
    exact continuous_finsetSum Finset.univ fun e _ ↦ (continuous_apply e).mul continuous_const

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.tensegrityProperStressCone`. -/
theorem tensegrityProperStressCone_def (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V)
    (ε : Sym2 ι → ℝ) :
    (tensegrityProperStressCone G p ε : Set (G.edgeSet → ℝ)) =
      {ω : G.edgeSet → ℝ |
        (∀ e : G.edgeSet, 0 ≤ ω e) ∧ ∀ u : ι → V, tensegrityPairing G p ε ω u = 0} := by rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.tensegrityProperStressCone`. -/
@[grind =]
theorem mem_tensegrityProperStressCone_iff {G : SimpleGraph ι} [DecidableRel G.Adj]
    {p : ι → V} {ε : Sym2 ι → ℝ} {ω : G.edgeSet → ℝ} :
    ω ∈ tensegrityProperStressCone G p ε ↔
      (∀ e : G.edgeSet, 0 ≤ ω e) ∧ ∀ u : ι → V, tensegrityPairing G p ε ω u = 0 := by rfl

/-- Proper tensegrity stresses are nonnegative edge weights whose signed edge force vector
$e \mapsto \omega_e \varepsilon(e)$ is a bar-joint equilibrium stress. -/
theorem mem_tensegrityProperStressCone_iff_equilibrium {G : SimpleGraph ι} [DecidableRel G.Adj]
    {p : ι → V} {ε : Sym2 ι → ℝ} {ω : G.edgeSet → ℝ} :
    ω ∈ tensegrityProperStressCone G p ε ↔
      (∀ e : G.edgeSet, 0 ≤ ω e) ∧
        (fun e : G.edgeSet ↦ ω e * ε e) ∈ barEquilibriumStressSubmodule G p := by
  rw [mem_tensegrityProperStressCone_iff, barEquilibriumStressSubmodule_def, LinearMap.mem_ker]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ eq_zero_of_forall_sum_inner_eq_zero _ fun u ↦ ?_,
    fun h u ↦ ?_⟩
  · rw [← tensegrityPairing_eq_sum_inner]; exact h u
  · rw [tensegrityPairing_eq_sum_inner, h]; simp

end FinitePairing

/-- A tensegrity $(G, p, \varepsilon)$ is *stretched* if every tensegrity infinitesimal flex is a
bar-joint infinitesimal flex, i.e., its flex cone equals $\ker(R_{G, p})$. -/
def IsStretchedTensegrity (G : SimpleGraph ι) (p : ι → V) (ε : Sym2 ι → ℝ) : Prop :=
  (tensegrityFlexCone G p ε : Set (ι → V)) = LinearMap.ker (barRigidityMap G p)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsStretchedTensegrity`. -/
theorem isStretchedTensegrity_def (G : SimpleGraph ι) (p : ι → V) (ε : Sym2 ι → ℝ) :
    IsStretchedTensegrity G p ε =
      ((tensegrityFlexCone G p ε : Set (ι → V)) = LinearMap.ker (barRigidityMap G p)) := by rfl

/-- Equivalence unfolding of `PaperLib.EuclideanGeometry.IsStretchedTensegrity`. -/
@[simp, grind =]
theorem isStretchedTensegrity_iff {G : SimpleGraph ι} {p : ι → V} {ε : Sym2 ι → ℝ} :
    IsStretchedTensegrity G p ε ↔
      (tensegrityFlexCone G p ε : Set (ι → V)) = LinearMap.ker (barRigidityMap G p) := by rfl

/-- A tensegrity $(G, p, \varepsilon)$ is *infinitesimally rigid* if it is stretched and
infinitesimally rigid as a bar-joint framework. -/
def IsInfinitesimallyRigidTensegrity (G : SimpleGraph ι) (p : ι → V) (ε : Sym2 ι → ℝ) : Prop :=
  IsStretchedTensegrity G p ε ∧ IsInfinitesimallyRigid G p

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsInfinitesimallyRigidTensegrity`. -/
theorem isInfinitesimallyRigidTensegrity_def (G : SimpleGraph ι) (p : ι → V) (ε : Sym2 ι → ℝ) :
    IsInfinitesimallyRigidTensegrity G p ε =
      (IsStretchedTensegrity G p ε ∧ IsInfinitesimallyRigid G p) := by rfl

/-- Equivalence unfolding of `PaperLib.EuclideanGeometry.IsInfinitesimallyRigidTensegrity`. -/
@[simp, grind =]
theorem isInfinitesimallyRigidTensegrity_iff {G : SimpleGraph ι} {p : ι → V} {ε : Sym2 ι → ℝ} :
    IsInfinitesimallyRigidTensegrity G p ε ↔
      IsStretchedTensegrity G p ε ∧ IsInfinitesimallyRigid G p := by rfl

/-- A tensegrity $(G, p, \varepsilon)$ is infinitesimally rigid iff its flex cone equals the
subspace $T_p$ of trivial infinitesimal flexes. -/
theorem isInfinitesimallyRigidTensegrity_iff_eq_trivialFlexSubmodule
    (G : SimpleGraph ι) (p : ι → V) (ε : Sym2 ι → ℝ) :
    IsInfinitesimallyRigidTensegrity G p ε ↔
      (tensegrityFlexCone G p ε : Set (ι → V)) = trivialFlexSubmodule p := by
  rw [isInfinitesimallyRigidTensegrity_iff, isStretchedTensegrity_iff,
    isInfinitesimallyRigid_iff_ker_barRigidityMap]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.trans (congrArg SetLike.coe h2)
  · intro heq
    have hle1 : (trivialFlexSubmodule p : Set (ι → V)) ⊆
        (LinearMap.ker (barRigidityMap G p) : Set (ι → V)) :=
      trivialFlexSubmodule_le_ker_barRigidityMap G p
    have hle2 : (LinearMap.ker (barRigidityMap G p) : Set (ι → V)) ⊆
        (tensegrityFlexCone G p ε : Set (ι → V)) :=
      ker_barRigidityMap_le_tensegrityFlexCone G p ε
    have hsub1 : (tensegrityFlexCone G p ε : Set (ι → V)) ⊆
        (LinearMap.ker (barRigidityMap G p) : Set (ι → V)) :=
      heq ▸ hle1
    have hsub2 : (LinearMap.ker (barRigidityMap G p) : Set (ι → V)) ⊆
        (trivialFlexSubmodule p : Set (ι → V)) :=
      heq ▸ hle2
    exact ⟨Set.Subset.antisymm hsub1 hle2,
      SetLike.coe_injective (Set.Subset.antisymm hsub2 hle1)⟩

/-- **Stiemke's Tensegrity Characterization**: for a finite tensegrity $(G, p, \varepsilon)$ with
unit edge signs $\varepsilon(e) \in \{\pm 1\}$, $(G, p, \varepsilon)$ is stretched iff there exists
a strictly positive vector $\omega$ in the proper stress cone `tensegrityProperStressCone G p ε`. -/
theorem isStretchedTensegrity_iff_exists_pos_properStress [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) {ε : Sym2 ι → ℝ}
    (hε : IsUnitEdgeSign G ε) :
    IsStretchedTensegrity G p ε ↔
      ∃ ω ∈ tensegrityProperStressCone G p ε, ∀ e : G.edgeSet, 0 < ω e := by
  let T : (ι → V) →ₗ[ℝ] (G.edgeSet → ℝ) :=
    { toFun := fun u e ↦ ε e * barRigidityMap G p u e
      map_add' := fun u v ↦ by ext e; rw [map_add, Pi.add_apply, mul_add]; rfl
      map_smul' := fun c u ↦ by
        ext e; rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]; rfl }
  have hstiemke := (LinearMap.range T).exists_pos_dotProduct_eq_zero_iff
  have hlhs : (∃ ω : G.edgeSet → ℝ, (∀ e : G.edgeSet, 0 < ω e) ∧
      ∀ x ∈ LinearMap.range T, ω ⬝ᵥ x = 0) ↔
      ∃ ω ∈ tensegrityProperStressCone G p ε, ∀ e : G.edgeSet, 0 < ω e := by
    constructor
    · rintro ⟨ω, hpos, hdot⟩
      refine ⟨ω, (mem_tensegrityProperStressCone_iff.mpr ⟨fun e ↦ (hpos e).le, fun u ↦ ?_⟩),
        hpos⟩
      simpa [tensegrityPairing_def, dotProduct, T] using hdot (T u) ⟨u, rfl⟩
    · rintro ⟨ω, hmem, hpos⟩
      rw [mem_tensegrityProperStressCone_iff] at hmem
      refine ⟨ω, hpos, ?_⟩
      rintro _ ⟨u, rfl⟩
      simpa [tensegrityPairing_def, dotProduct, T] using hmem.2 u
  have hrhs : (∀ x ∈ LinearMap.range T, 0 ≤ x → x = 0) ↔ IsStretchedTensegrity G p ε := by
    rw [isStretchedTensegrity_iff]
    constructor
    · intro h
      refine Set.Subset.antisymm ?_ (ker_barRigidityMap_le_tensegrityFlexCone G p ε)
      intro u hu
      rw [SetLike.mem_coe, mem_tensegrityFlexCone_edgeSet_iff] at hu
      have hx : T u = 0 := h (T u) ⟨u, rfl⟩ hu
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      ext e
      have hxe := congr_fun hx e
      exact (mul_eq_zero.mp hxe).resolve_left (hε.ne_zero e.2)
    · rintro heq _ ⟨u, rfl⟩ hx
      have hu : u ∈ tensegrityFlexCone G p ε := (mem_tensegrityFlexCone_edgeSet_iff).mpr hx
      have hker : u ∈ LinearMap.ker (barRigidityMap G p) := by
        rw [← SetLike.mem_coe, ← heq]; exact hu
      rw [LinearMap.mem_ker] at hker
      ext e
      change ε e * barRigidityMap G p u e = 0
      rw [hker, Pi.zero_apply, mul_zero]
  exact hrhs.symm.trans (hstiemke.symm.trans hlhs)

/-- **Roth--Whiteley Infinitesimal Rigidity Theorem**: for a finite tensegrity $(G, p, \varepsilon)$
with unit edge signs $\varepsilon(e) \in \{\pm 1\}$, $(G, p, \varepsilon)$ is infinitesimally rigid
iff $(G, p)$ is infinitesimally rigid as a bar-joint framework and admits a strictly positive proper
stress $\omega \in \mathrm{tensegrityProperStressCone}(G, p, \varepsilon)$. -/
theorem isInfinitesimallyRigidTensegrity_iff_bar_and_exists_pos_properStress [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) {ε : Sym2 ι → ℝ}
    (hε : IsUnitEdgeSign G ε) :
    IsInfinitesimallyRigidTensegrity G p ε ↔
      IsInfinitesimallyRigid G p ∧
        ∃ ω ∈ tensegrityProperStressCone G p ε, ∀ e : G.edgeSet, 0 < ω e := by
  rw [isInfinitesimallyRigidTensegrity_iff,
    isStretchedTensegrity_iff_exists_pos_properStress G p hε, and_comm]

end TensegrityCones

/-! ### Planar Unit-Square Tensegrity Witnesses -/

section PlanarTensegrityWitnesses

/-- X-braced planar tensegrity sign assignment on `Fin 4`: diagonals `s(0, 2)` and `s(1, 3)` are
struts (`+1`) and perimeter edges are cables (`-1`). -/
def unitSquareXBracedSign : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun i j ↦ if (i, j) = (0, 2) ∨ (i, j) = (2, 0) ∨
      (i, j) = (1, 3) ∨ (i, j) = (3, 1) then 1 else -1,
    fun i j ↦ by by_cases h : (i, j) = (0, 2) ∨ (i, j) = (2, 0) ∨
        (i, j) = (1, 3) ∨ (i, j) = (3, 1) <;> fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.unitSquareXBracedSign`. -/
theorem unitSquareXBracedSign_def :
    unitSquareXBracedSign =
      Sym2.lift ⟨fun i j ↦ if (i, j) = (0, 2) ∨ (i, j) = (2, 0) ∨
          (i, j) = (1, 3) ∨ (i, j) = (3, 1) then 1 else -1,
        fun i j ↦ by by_cases h : (i, j) = (0, 2) ∨ (i, j) = (2, 0) ∨
            (i, j) = (1, 3) ∨ (i, j) = (3, 1) <;> fin_cases i <;> fin_cases j <;> simp_all⟩ := by
  rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.unitSquareXBracedSign` on an unordered pair
`s(i, j)`. -/
@[simp, grind =]
theorem unitSquareXBracedSign_mk (i j : Fin 4) :
    unitSquareXBracedSign s(i, j) =
      if (i, j) = (0, 2) ∨ (i, j) = (2, 0) ∨ (i, j) = (1, 3) ∨ (i, j) = (3, 1)
      then 1 else -1 := by rfl

/-- `PaperLib.EuclideanGeometry.unitSquareXBracedSign` is a unit edge sign for the complete graph on
`Fin 4`. -/
theorem isUnitEdgeSign_top_unitSquareXBracedSign :
    IsUnitEdgeSign (⊤ : SimpleGraph (Fin 4)) unitSquareXBracedSign := by
  intro e _
  induction e using Sym2.ind with | _ i j =>
  fin_cases i <;> fin_cases j <;> simp

/-- The X-braced planar unit square (`K_4` with perimeter cables and diagonal struts) is an
infinitesimally rigid tensegrity. -/
theorem isInfinitesimallyRigidTensegrity_top_unitSquareConfig_xBraced :
    IsInfinitesimallyRigidTensegrity (⊤ : SimpleGraph (Fin 4)) unitSquareConfig
      unitSquareXBracedSign := by
  rw [isInfinitesimallyRigidTensegrity_iff_bar_and_exists_pos_properStress
    (⊤ : SimpleGraph (Fin 4)) unitSquareConfig isUnitEdgeSign_top_unitSquareXBracedSign]
  refine ⟨isInfinitesimallyRigid_top_unitSquareConfig,
    fun _ ↦ (1 : ℝ), ?_, fun _ ↦ zero_lt_one⟩
  rw [mem_tensegrityProperStressCone_iff_equilibrium]
  refine ⟨fun _ ↦ zero_le_one, ?_⟩
  rw [mem_barEquilibriumStressSubmodule_iff]
  intro i
  ext k
  simp only [PiLp.zero_apply]
  have hmap : (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
      (1 * unitSquareXBracedSign s(i, j.1)) •
        (unitSquareConfig i - unitSquareConfig j.1)).ofLp k =
      ∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
        ((1 * unitSquareXBracedSign s(i, j.1)) •
          (unitSquareConfig i - unitSquareConfig j.1)) k := by
    change ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
      (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
        (1 * unitSquareXBracedSign s(i, j.1)) •
          (unitSquareConfig i - unitSquareConfig j.1))) k = _
    rw [map_sum, Finset.sum_apply]
    rfl
  have hsub : (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
      ((1 * unitSquareXBracedSign s(i, j.1)) •
        (unitSquareConfig i - unitSquareConfig j.1)) k) =
      ∑ j : Fin 4, (1 * unitSquareXBracedSign s(i, j)) *
        (unitSquareConfig i k - unitSquareConfig j k) := by
    have h1 : (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
        ((1 * unitSquareXBracedSign s(i, j.1)) •
          (unitSquareConfig i - unitSquareConfig j.1)) k) =
        ∑ j : {j : Fin 4 // j ≠ i},
          (1 * unitSquareXBracedSign s(i, j.1)) *
            (unitSquareConfig i k - unitSquareConfig j.1 k) :=
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp [ne_comm]) _ _ fun j ↦ rfl
    rw [h1]
    have h2 := Fintype.sum_eq_add_sum_subtype_ne
      (fun j : Fin 4 ↦ (1 * unitSquareXBracedSign s(i, j)) *
        (unitSquareConfig i k - unitSquareConfig j k)) i
    rw [sub_self, mul_zero, zero_add] at h2
    exact h2.symm
  rw [hmap, hsub]
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_four]

/-- The all-cable unit square (`K_4` with every edge assigned `-1`) is not stretched as a
tensegrity (radial contraction strictly shortens every edge), even though `(K_4, unitSquareConfig)`
is infinitesimally rigid as a bar framework. -/
theorem not_isStretchedTensegrity_top_unitSquareConfig_allCables :
    ¬ IsStretchedTensegrity (⊤ : SimpleGraph (Fin 4)) unitSquareConfig (fun _ ↦ -1) := by
  intro hst
  let u : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ -unitSquareConfig i
  have hmem : u ∈ tensegrityFlexCone (⊤ : SimpleGraph (Fin 4)) unitSquareConfig (fun _ ↦ -1) := by
    rw [mem_tensegrityFlexCone_iff]
    intro i j _
    simp only [u, neg_sub_neg]
    rw [← neg_sub (unitSquareConfig i) (unitSquareConfig j), inner_neg_right, mul_neg, neg_mul,
      neg_neg, one_mul]
    exact real_inner_self_nonneg
  have hker : u ∈ LinearMap.ker (barRigidityMap (⊤ : SimpleGraph (Fin 4)) unitSquareConfig) := by
    rw [isStretchedTensegrity_iff] at hst
    rw [← SetLike.mem_coe, ← hst]
    exact hmem
  have hadj01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  have h01 : barRigidityMap (⊤ : SimpleGraph (Fin 4)) unitSquareConfig u ⟨s(0, 1), hadj01⟩ =
      0 := by
    rw [LinearMap.mem_ker] at hker
    exact congr_fun hker ⟨s(0, 1), hadj01⟩
  rw [barRigidityMap_apply_mk (⊤ : SimpleGraph (Fin 4)) unitSquareConfig u hadj01] at h01
  simp [u, PiLp.inner_apply, Fin.sum_univ_two] at h01

/-- The all-cable unit square (`K_4` with every edge assigned `-1`) is not infinitesimally rigid as
a tensegrity. -/
theorem not_isInfinitesimallyRigidTensegrity_top_unitSquareConfig_allCables :
    ¬ IsInfinitesimallyRigidTensegrity (⊤ : SimpleGraph (Fin 4)) unitSquareConfig (fun _ ↦ -1) :=
  fun h ↦ not_isStretchedTensegrity_top_unitSquareConfig_allCables h.1

end PlanarTensegrityWitnesses

end PaperLib.EuclideanGeometry
