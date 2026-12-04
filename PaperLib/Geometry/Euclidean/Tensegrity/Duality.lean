module

public import PaperLib.Geometry.Euclidean.Tensegrity.Basic
public import PaperLib.Optimization.Conic.FinitelyGenerated

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Planar Equilibrium Loads, Static--Kinematic Duality, Openness, and Witnesses

Static--kinematic duality, topological openness of planar infinitesimal rigidity, minimal vertex
counts, and concrete $K_4$ and $C_4$ rigidity and flexibility witnesses for planar bar-joint and
tensegrity frameworks:

* **Planar equilibrium loads and static--kinematic duality**: zero net-force and zero net-torque
  planar loads (`PaperLib.EuclideanGeometry.IsEquilibriumLoad`), conic load resolution
  (`PaperLib.EuclideanGeometry.ResolvesLoad`), the finitely generated resolvable load cone
  (`PaperLib.EuclideanGeometry.resolvableLoadCone`), static rigidity
  (`PaperLib.EuclideanGeometry.IsStaticallyRigidTensegrity`), orthogonal identification with
  $T_p^\perp$
  (`PaperLib.EuclideanGeometry.mem_orthogonal_trivialFlexSubmodule_iff_isEquilibriumLoad`),
  and the unconditional equivalence between infinitesimal and static tensegrity rigidity
  (`PaperLib.EuclideanGeometry.isInfinitesimallyRigidTensegrity_iff_isStaticallyRigidTensegrity`)
  via `ProperCone.fgSpan`, `ProperCone.mem_innerDual_fgSpan_iff`, and
  `ProperCone.innerDual_innerDual`.
* **Minimal vertex bounds and openness of planar rigidity**: non-constancy of planar bar-rigid
  frameworks with at least two vertices
  (`PaperLib.EuclideanGeometry.exists_ne_of_isInfinitesimallyRigid_finTwo`),
  the minimal edge and vertex bounds $m \ge 2n - 2$ and $n \ge 4$ for rigid planar tensegrities
  (`PaperLib.EuclideanGeometry.card_edgeSet_ge_of_isInfinitesimallyRigidTensegrity_finTwo`,
  `PaperLib.EuclideanGeometry.card_ge_four_of_isInfinitesimallyRigidTensegrity_finTwo`), openness
  of the planar bar-rigidity locus
  (`PaperLib.EuclideanGeometry.isOpen_isInfinitesimallyRigid_finTwo`) via maximal invertible minors
  of the rigidity matrix, and openness of the planar tensegrity-rigidity locus
  (`PaperLib.EuclideanGeometry.isOpen_isInfinitesimallyRigidTensegrity_finTwo`) via continuous
  block inversion of a strictly positive proper stress.
* **Concrete planar $K_4$ and $C_4$ witnesses**: a rigid $4$-vertex planar tensegrity
  (`PaperLib.EuclideanGeometry.k4WitnessConfig`, `PaperLib.EuclideanGeometry.k4WitnessSign`,
  `PaperLib.EuclideanGeometry.k4WitnessStress`) satisfying both infinitesimal and static rigidity
  on an open neighborhood, failure of stretchedness when all cables are replaced by struts
  (`PaperLib.EuclideanGeometry.not_isStretchedTensegrity_top_k4WitnessConfig_allStruts`), and
  universal failure of both infinitesimal and static rigidity on the unit square $C_4$ for every
  sign assignment:
`PaperLib.EuclideanGeometry.not_isInfinitesimallyRigidTensegrity_cycleGraph_four_unitSquareConfig`
  and
`PaperLib.EuclideanGeometry.not_isStaticallyRigidTensegrity_cycleGraph_four_unitSquareConfig`.

## Main definitions

* `PaperLib.EuclideanGeometry.IsEquilibriumLoad`, `PaperLib.EuclideanGeometry.ResolvesLoad`,
  `PaperLib.EuclideanGeometry.resolvableLoadCone`,
  `PaperLib.EuclideanGeometry.IsStaticallyRigidTensegrity`.
* `PaperLib.EuclideanGeometry.k4WitnessConfig`, `PaperLib.EuclideanGeometry.k4WitnessSign`,
  `PaperLib.EuclideanGeometry.k4WitnessStress`, `PaperLib.EuclideanGeometry.unitSquareShearLoad`.

## Main results

* `PaperLib.EuclideanGeometry.mem_orthogonal_trivialFlexSubmodule_iff_isEquilibriumLoad`,
  `PaperLib.EuclideanGeometry.resolvableLoadCone_le_orthogonal_trivialFlexSubmodule`,
  `PaperLib.EuclideanGeometry.neg_sum_inner_eq_tensegrityPairing_of_resolvesLoad`,
  `PaperLib.EuclideanGeometry.isStaticallyRigidTensegrity_iff_resolvableLoadCone_eq_orthogonal`,
  `PaperLib.EuclideanGeometry.isInfinitesimallyRigidTensegrity_iff_isStaticallyRigidTensegrity`.
* `PaperLib.EuclideanGeometry.exists_ne_of_isInfinitesimallyRigid_finTwo`,
  `PaperLib.EuclideanGeometry.card_edgeSet_ge_of_isInfinitesimallyRigidTensegrity_finTwo`,
  `PaperLib.EuclideanGeometry.card_ge_four_of_isInfinitesimallyRigidTensegrity_finTwo`,
  `PaperLib.EuclideanGeometry.isOpen_isInfinitesimallyRigid_finTwo`,
  `PaperLib.EuclideanGeometry.isOpen_isInfinitesimallyRigidTensegrity_finTwo`.
* `PaperLib.EuclideanGeometry.isInfinitesimallyRigidTensegrity_top_k4WitnessConfig`,
  `PaperLib.EuclideanGeometry.isStaticallyRigidTensegrity_top_k4WitnessConfig`,
  `PaperLib.EuclideanGeometry.k4WitnessConfig_mem_interior_isInfinitesimallyRigidTensegrity`,
  `PaperLib.EuclideanGeometry.not_isStretchedTensegrity_top_k4WitnessConfig_allStruts`.
* `PaperLib.EuclideanGeometry.not_isInfinitesimallyRigidTensegrity_cycleGraph_four_unitSquareConfig`
* `PaperLib.EuclideanGeometry.not_isStaticallyRigidTensegrity_cycleGraph_four_unitSquareConfig`.

## References

* Leonard Asimow and Ben Roth, "The Rigidity of Graphs", *Trans. Amer. Math. Soc.* **245** (1978),
  279--289, DOI `10.1090/s0002-9947-1978-0511410-9`.
* Ben Roth and Walter Whiteley, "Tensegrity Frameworks", *Trans. Amer. Math. Soc.* **265** (1981),
  419--446, DOI `10.1090/s0002-9947-1981-0610958-6`.
* Jack Graver, Brigitte Servatius, and Herman Servatius, *Combinatorial Rigidity*, Graduate Studies
  in Mathematics **2**, AMS (1993), DOI `10.1090/gsm/002`.
* Robert Connelly and Walter Whiteley, "Second-Order Rigidity and Prestress Stability for Tensegrity
  Frameworks", *SIAM J. Discrete Math.* **9** (1996), 453--491,
  DOI `10.1137/s0895480192229236`.
* Stephen Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  DOI `10.1017/cbo9780511804441`.
-/

public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry

/-! ### Planar Equilibrium Loads and Static--Kinematic Duality -/

section StaticLoads

variable {ι : Type*}

/-- A planar joint load $f \colon \iota \to \mathbb{R}^2$ is an *equilibrium load* for a
configuration $p \colon \iota \to \mathbb{R}^2$ if it has zero net force $\sum_i f_i = 0$ and
zero net torque $\sum_i \langle \rho(p_i), f_i \rangle = 0$. -/
def IsEquilibriumLoad [Fintype ι] (p f : ι → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∑ i : ι, f i = 0 ∧ ∑ i : ι, ⟪rot90 (p i), f i⟫_ℝ = 0

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsEquilibriumLoad`. -/
theorem isEquilibriumLoad_def [Fintype ι] (p f : ι → EuclideanSpace ℝ (Fin 2)) :
    IsEquilibriumLoad p f = (∑ i : ι, f i = 0 ∧ ∑ i : ι, ⟪rot90 (p i), f i⟫_ℝ = 0) := by rfl

/-- Equivalence unfolding of `PaperLib.EuclideanGeometry.IsEquilibriumLoad`. -/
@[simp, grind =]
theorem isEquilibriumLoad_iff [Fintype ι] {p f : ι → EuclideanSpace ℝ (Fin 2)} :
    IsEquilibriumLoad p f ↔ ∑ i : ι, f i = 0 ∧ ∑ i : ι, ⟪rot90 (p i), f i⟫_ℝ = 0 := by rfl

section GeneralLoadResolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

/-- An edge weight assignment $\omega \colon E(G) \to \mathbb{R}$ *resolves* a joint load
$f \colon \iota \to V$ in the tensegrity $(G, p, \varepsilon)$ if $\omega \ge 0$ edgewise and
$-f = R_{G, p}^*(\varepsilon \odot \omega)$. -/
def ResolvesLoad (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) (ε : Sym2 ι → ℝ)
    (ω : G.edgeSet → ℝ) (f : ι → V) : Prop :=
  (∀ e : G.edgeSet, 0 ≤ ω e) ∧ -f = barEquilibriumMap G p (fun e ↦ ω e * ε e)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.ResolvesLoad`. -/
theorem resolvesLoad_def (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → V) (ε : Sym2 ι → ℝ)
    (ω : G.edgeSet → ℝ) (f : ι → V) :
    ResolvesLoad G p ε ω f =
      ((∀ e : G.edgeSet, 0 ≤ ω e) ∧ -f = barEquilibriumMap G p (fun e ↦ ω e * ε e)) := by rfl

/-- Equivalence unfolding of `PaperLib.EuclideanGeometry.ResolvesLoad`. -/
@[grind =]
theorem resolvesLoad_iff {G : SimpleGraph ι} [DecidableRel G.Adj] {p : ι → V} {ε : Sym2 ι → ℝ}
    {ω : G.edgeSet → ℝ} {f : ι → V} :
    ResolvesLoad G p ε ω f ↔
      (∀ e : G.edgeSet, 0 ≤ ω e) ∧ -f = barEquilibriumMap G p (fun e ↦ ω e * ε e) := by rfl

/-- The finitely generated proper cone $K_{\mathrm{load}}(G, p, \varepsilon)$ of resolvable
restoring force vectors $R_{G, p}^*(\varepsilon \odot \omega)$ for
$\omega \in \mathbb{R}_{\ge 0}^{E(G)}$ inside `WithLp 2 (ι → V)`. -/
noncomputable def resolvableLoadCone [FiniteDimensional ℝ V] (G : SimpleGraph ι)
    [DecidableRel G.Adj] (p : ι → V) (ε : Sym2 ι → ℝ) :
    ProperCone ℝ (WithLp 2 (ι → V)) :=
  ProperCone.fgSpan fun e : G.edgeSet ↦
    WithLp.toLp 2 (barEquilibriumMap G p fun e' ↦
      @ite _ (e' = e) (Classical.propDecidable _) (ε e) 0)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.resolvableLoadCone`. -/
theorem resolvableLoadCone_def [FiniteDimensional ℝ V] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (p : ι → V) (ε : Sym2 ι → ℝ) :
    resolvableLoadCone G p ε = ProperCone.fgSpan (fun e : G.edgeSet ↦
      WithLp.toLp 2 (barEquilibriumMap G p fun e' ↦
        @ite _ (e' = e) (Classical.propDecidable _) (ε e) 0)) := by
  rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.resolvableLoadCone`: a vector in
`WithLp 2 (ι → V)` belongs to `resolvableLoadCone G p ε` iff it has the form
`WithLp.toLp 2 (barEquilibriumMap G p (fun e ↦ ω e * ε e))` for some $\omega \ge 0$. -/
@[grind =]
theorem mem_resolvableLoadCone_iff [FiniteDimensional ℝ V] {G : SimpleGraph ι}
    [DecidableRel G.Adj] {p : ι → V} {ε : Sym2 ι → ℝ} {z : WithLp 2 (ι → V)} :
    z ∈ resolvableLoadCone G p ε ↔
      ∃ ω : G.edgeSet → ℝ, (∀ e : G.edgeSet, 0 ≤ ω e) ∧
        WithLp.toLp 2 (barEquilibriumMap G p (fun e ↦ ω e * ε e)) = z := by
  classical
  rw [resolvableLoadCone_def, ProperCone.mem_fgSpan_iff]
  refine exists_congr fun ω ↦ and_congr_right fun _ ↦ ?_
  have hsum :
      (∑ e : G.edgeSet, ω e • WithLp.toLp 2 (barEquilibriumMap G p fun e' ↦
          @ite _ (e' = e) (Classical.propDecidable _) (ε e) 0)) =
        WithLp.toLp 2 (barEquilibriumMap G p (fun e ↦ ω e * ε e)) := by
    have hcoeff :
        (∑ e : G.edgeSet, ω e • (fun e' : G.edgeSet ↦
            @ite _ (e' = e) (Classical.propDecidable _) (ε e) 0)) =
          fun e ↦ ω e * ε e := by
      ext e'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single e'
        (fun e _ he ↦ by
          split_ifs with h
          · exact absurd h.symm he
          · exact mul_zero _)
        (fun he ↦ (he (Finset.mem_univ e')).elim)]
      split_ifs with h
      · rfl
      · exact (h rfl).elim
    rw [← hcoeff, map_sum]
    simp_rw [map_smul]
    rw [WithLp.toLp_sum]
    simp_rw [WithLp.toLp_smul]
  rw [hsum]

/-- A joint load `f` is resolved by some nonnegative edge weight vector `ω` iff `-f` (in `WithLp 2`)
lies in `PaperLib.EuclideanGeometry.resolvableLoadCone`. -/
theorem neg_toLp_mem_resolvableLoadCone_iff_exists_resolvesLoad [FiniteDimensional ℝ V]
    {G : SimpleGraph ι} [DecidableRel G.Adj] {p : ι → V} {ε : Sym2 ι → ℝ} {f : ι → V} :
    WithLp.toLp 2 (-f) ∈ resolvableLoadCone G p ε ↔
      ∃ ω : G.edgeSet → ℝ, ResolvesLoad G p ε ω f := by
  rw [mem_resolvableLoadCone_iff]
  refine exists_congr fun ω ↦ and_congr_right fun _ ↦ ?_
  rw [(WithLp.toLp_injective 2).eq_iff, eq_comm]

/-- Virtual-work identity for a resolved load: if $\omega$ resolves $f$ in $(G, p, \varepsilon)$,
then $-\sum_i \langle f_i, u_i \rangle = (\omega, u)$ for every velocity assignment $u$. -/
theorem neg_sum_inner_eq_tensegrityPairing_of_resolvesLoad {G : SimpleGraph ι}
    [DecidableRel G.Adj] {p : ι → V} {ε : Sym2 ι → ℝ} {ω : G.edgeSet → ℝ} {f : ι → V}
    (hres : ResolvesLoad G p ε ω f) (u : ι → V) :
    -(∑ i : ι, ⟪f i, u i⟫_ℝ) = tensegrityPairing G p ε ω u := by
  have hneg : -f = barEquilibriumMap G p (fun e ↦ ω e * ε e) := (resolvesLoad_iff.mp hres).2
  rw [tensegrityPairing_eq_sum_inner, ← hneg]
  simp [inner_neg_left, Finset.sum_neg_distrib]

/-- Inner dual characterization of `PaperLib.EuclideanGeometry.resolvableLoadCone`: an element
`u : WithLp 2 (ι → V)` belongs to `ProperCone.innerDual (resolvableLoadCone G p ε : Set _)` iff
`WithLp.ofLp u ∈ tensegrityFlexCone G p ε`. -/
theorem mem_innerDual_resolvableLoadCone_iff [FiniteDimensional ℝ V] {G : SimpleGraph ι}
    [DecidableRel G.Adj] {p : ι → V} {ε : Sym2 ι → ℝ} {u : WithLp 2 (ι → V)} :
    u ∈ ProperCone.innerDual (resolvableLoadCone G p ε : Set (WithLp 2 (ι → V))) ↔
      WithLp.ofLp u ∈ tensegrityFlexCone G p ε := by
  classical
  rw [resolvableLoadCone_def, ProperCone.mem_innerDual_fgSpan_iff,
    mem_tensegrityFlexCone_edgeSet_iff]
  refine forall_congr' fun e ↦ ?_
  have hinner :
      ⟪WithLp.toLp 2 (barEquilibriumMap G p fun e' ↦
          @ite _ (e' = e) (Classical.propDecidable _) (ε e) 0), u⟫_ℝ =
        ε e * barRigidityMap G p (WithLp.ofLp u) e := by
    rw [PiLp.inner_apply]
    have hdual := sum_inner_barEquilibriumMap_eq G p
      (fun e' ↦ @ite _ (e' = e) (Classical.propDecidable _) (ε e) 0) (WithLp.ofLp u)
    change ∑ i : ι, ⟪barEquilibriumMap G p _ i, (WithLp.ofLp u) i⟫_ℝ = _
    rw [hdual]
    rw [Finset.sum_eq_single e
      (fun e' _ he' ↦ by
        split_ifs with h
        · exact absurd h he'
        · exact zero_mul _)
      (fun he ↦ (he (Finset.mem_univ e)).elim)]
    split_ifs with h
    · rfl
    · exact (h rfl).elim
  rw [hinner]

end GeneralLoadResolution

/-- A planar tensegrity $(G, p, \varepsilon)$ is *statically rigid* if every equilibrium load for
$p$ is resolved by some nonnegative edge weight vector $\omega \in \mathbb{R}_{\ge 0}^{E(G)}$. -/
def IsStaticallyRigidTensegrity [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (p : ι → EuclideanSpace ℝ (Fin 2)) (ε : Sym2 ι → ℝ) : Prop :=
  ∀ f : ι → EuclideanSpace ℝ (Fin 2), IsEquilibriumLoad p f → ∃ ω, ResolvesLoad G p ε ω f

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.IsStaticallyRigidTensegrity`. -/
theorem isStaticallyRigidTensegrity_def [Fintype ι] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (p : ι → EuclideanSpace ℝ (Fin 2)) (ε : Sym2 ι → ℝ) :
    IsStaticallyRigidTensegrity G p ε =
      (∀ f : ι → EuclideanSpace ℝ (Fin 2),
        IsEquilibriumLoad p f → ∃ ω, ResolvesLoad G p ε ω f) := by
  rfl

/-- Equivalence unfolding of `PaperLib.EuclideanGeometry.IsStaticallyRigidTensegrity`. -/
@[grind =]
theorem isStaticallyRigidTensegrity_iff [Fintype ι] {G : SimpleGraph ι} [DecidableRel G.Adj]
    {p : ι → EuclideanSpace ℝ (Fin 2)} {ε : Sym2 ι → ℝ} :
    IsStaticallyRigidTensegrity G p ε ↔
      ∀ f : ι → EuclideanSpace ℝ (Fin 2), IsEquilibriumLoad p f → ∃ ω, ResolvesLoad G p ε ω f := by
  rfl

/-- Orthogonal characterization of planar equilibrium loads: a planar load `f` is an equilibrium
load for `p` iff `WithLp.toLp 2 f` lies in the orthogonal complement of the `WithLp 2` image of
`trivialFlexSubmodule p`. -/
theorem mem_orthogonal_trivialFlexSubmodule_iff_isEquilibriumLoad [Fintype ι]
    (p f : ι → EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 f ∈
        ((trivialFlexSubmodule p).map
          (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 2))).symm.toLinearMap)ᗮ ↔
      IsEquilibriumLoad p f := by
  rw [Submodule.mem_orthogonal, isEquilibriumLoad_iff]
  constructor
  · intro horth
    have hsum_zero : ∑ i : ι, f i = 0 := by
      let b : EuclideanSpace ℝ (Fin 2) := ∑ i : ι, f i
      have hb_mem : WithLp.toLp 2 (fun _ : ι ↦ b) ∈
          (trivialFlexSubmodule p).map
            (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 2))).symm.toLinearMap := by
        refine Submodule.mem_map.mpr ⟨fun _ ↦ b, ?_, rfl⟩
        exact mem_trivialFlexSubmodule_finTwo_iff.mpr ⟨0, b, fun _ ↦ by simp⟩
      have hb_inner := horth _ hb_mem
      rw [PiLp.inner_apply] at hb_inner
      change ∑ i : ι, ⟪b, f i⟫_ℝ = 0 at hb_inner
      rw [← inner_sum] at hb_inner
      exact inner_self_eq_zero.mp hb_inner
    have hrot_zero : ∑ i : ι, ⟪rot90 (p i), f i⟫_ℝ = 0 := by
      have hrot_mem : WithLp.toLp 2 (fun i : ι ↦ rot90 (p i)) ∈
          (trivialFlexSubmodule p).map
            (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 2))).symm.toLinearMap := by
        refine Submodule.mem_map.mpr ⟨fun i ↦ rot90 (p i), ?_, rfl⟩
        exact mem_trivialFlexSubmodule_finTwo_iff.mpr ⟨1, 0, fun i ↦ by simp⟩
      have hrot_inner := horth _ hrot_mem
      rw [PiLp.inner_apply] at hrot_inner
      exact hrot_inner
    exact ⟨hsum_zero, hrot_zero⟩
  · rintro ⟨hsum, hrot⟩ u hu
    rw [Submodule.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    obtain ⟨α, b, hv_eq⟩ := mem_trivialFlexSubmodule_finTwo_iff.mp hv
    rw [PiLp.inner_apply]
    simp only [WithLp.linearEquiv_symm_apply, LinearEquiv.coe_coe]
    calc ∑ i : ι, ⟪v i, f i⟫_ℝ
        = ∑ i : ι, ⟪α • rot90 (p i) + b, f i⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hv_eq i]
      _ = α * (∑ i : ι, ⟪rot90 (p i), f i⟫_ℝ) + ⟪b, ∑ i : ι, f i⟫_ℝ := by
          simp_rw [inner_add_left, real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← inner_sum]
      _ = 0 := by rw [hrot, hsum, mul_zero, inner_zero_right, add_zero]

/-- Every resolvable load vector lies in the orthogonal complement of `trivialFlexSubmodule p` (in
`WithLp 2`). -/
theorem resolvableLoadCone_le_orthogonal_trivialFlexSubmodule [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → EuclideanSpace ℝ (Fin 2))
    (ε : Sym2 ι → ℝ) :
    (resolvableLoadCone G p ε : Set (WithLp 2 (ι → EuclideanSpace ℝ (Fin 2)))) ⊆
      (((trivialFlexSubmodule p).map
        (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 2))).symm.toLinearMap)ᗮ :
        Set (WithLp 2 (ι → EuclideanSpace ℝ (Fin 2)))) := by
  intro z hz
  obtain ⟨ω, _, rfl⟩ := mem_resolvableLoadCone_iff.mp hz
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro u hu
  rw [Submodule.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  rw [PiLp.inner_apply]
  change ∑ i : ι, ⟪v i, barEquilibriumMap G p (fun e ↦ ω e * ε e) i⟫_ℝ = 0
  have hvker : barRigidityMap G p v = 0 := by
    rw [← LinearMap.mem_ker]
    exact trivialFlexSubmodule_le_ker_barRigidityMap G p hv
  have hsum : ∑ i : ι, ⟪v i, barEquilibriumMap G p (fun e ↦ ω e * ε e) i⟫_ℝ =
      ∑ i : ι, ⟪barEquilibriumMap G p (fun e ↦ ω e * ε e) i, v i⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  rw [hsum, sum_inner_barEquilibriumMap_eq, hvker]
  simp

/-- A planar tensegrity is statically rigid iff its resolvable load cone equals the orthogonal
complement of `trivialFlexSubmodule p` in `WithLp 2`. -/
theorem isStaticallyRigidTensegrity_iff_resolvableLoadCone_eq_orthogonal [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → EuclideanSpace ℝ (Fin 2))
    (ε : Sym2 ι → ℝ) :
    IsStaticallyRigidTensegrity G p ε ↔
      (resolvableLoadCone G p ε : Set (WithLp 2 (ι → EuclideanSpace ℝ (Fin 2)))) =
        (((trivialFlexSubmodule p).map
          (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 2))).symm.toLinearMap)ᗮ :
          Set (WithLp 2 (ι → EuclideanSpace ℝ (Fin 2)))) := by
  let Tlp : Submodule ℝ (WithLp 2 (ι → EuclideanSpace ℝ (Fin 2))) :=
    (trivialFlexSubmodule p).map
      (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 2))).symm.toLinearMap
  constructor
  · intro hstat
    refine Set.Subset.antisymm (resolvableLoadCone_le_orthogonal_trivialFlexSubmodule G p ε) ?_
    intro z hz
    have hneg_mem : WithLp.toLp 2 (-(WithLp.ofLp z)) ∈ Tlpᗮ := by
      rw [WithLp.toLp_neg, WithLp.toLp_ofLp]
      exact Tlpᗮ.neg_mem hz
    have heq_load : IsEquilibriumLoad p (-(WithLp.ofLp z)) :=
      (mem_orthogonal_trivialFlexSubmodule_iff_isEquilibriumLoad p (-(WithLp.ofLp z))).mp hneg_mem
    obtain ⟨ω, hω⟩ := hstat (-(WithLp.ofLp z)) heq_load
    have hmem := neg_toLp_mem_resolvableLoadCone_iff_exists_resolvesLoad.mpr ⟨ω, hω⟩
    exact SetLike.mem_coe.mpr (by simpa only [neg_neg, WithLp.toLp_ofLp] using hmem)
  · intro heq f hf
    have hz : WithLp.toLp 2 (-f) ∈ Tlpᗮ := by
      rw [WithLp.toLp_neg]
      exact Tlpᗮ.neg_mem ((mem_orthogonal_trivialFlexSubmodule_iff_isEquilibriumLoad p f).mpr hf)
    refine neg_toLp_mem_resolvableLoadCone_iff_exists_resolvesLoad.mp ?_
    rw [← SetLike.mem_coe, heq]
    exact hz

private lemma coe_innerDual_submodule_eq_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (L : Submodule ℝ E) :
    (ProperCone.innerDual (L : Set E) : Set E) = (Lᗮ : Set E) := by
  ext y
  simp only [SetLike.mem_coe, ProperCone.mem_innerDual, Submodule.mem_orthogonal]
  constructor
  · intro hy x hx
    exact le_antisymm (by simpa using neg_nonpos.mpr (hy (L.neg_mem hx))) (hy hx)
  · intro hy x hx
    exact (hy _ hx).ge

/-- **Static--Kinematic Duality for Planar Tensegrities**: a finite planar tensegrity
$(G, p, \varepsilon)$ is infinitesimally rigid iff it is statically rigid. -/
theorem isInfinitesimallyRigidTensegrity_iff_isStaticallyRigidTensegrity [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → EuclideanSpace ℝ (Fin 2))
    (ε : Sym2 ι → ℝ) :
    IsInfinitesimallyRigidTensegrity G p ε ↔ IsStaticallyRigidTensegrity G p ε := by
  let E := WithLp 2 (ι → EuclideanSpace ℝ (Fin 2))
  let Tlp : Submodule ℝ E :=
    (trivialFlexSubmodule p).map
      (WithLp.linearEquiv 2 ℝ (ι → EuclideanSpace ℝ (Fin 2))).symm.toLinearMap
  rw [isInfinitesimallyRigidTensegrity_iff_eq_trivialFlexSubmodule,
    isStaticallyRigidTensegrity_iff_resolvableLoadCone_eq_orthogonal]
  constructor
  · intro hflex
    have hdual : (ProperCone.innerDual (resolvableLoadCone G p ε : Set E) : Set E) =
        (Tlp : Set E) := by
      ext u
      rw [SetLike.mem_coe, mem_innerDual_resolvableLoadCone_iff, ← SetLike.mem_coe, hflex]
      exact ⟨fun hu ↦ Submodule.mem_map.mpr ⟨WithLp.ofLp u, hu, rfl⟩,
        fun hu ↦ by
          obtain ⟨v, hv, hveq⟩ := Submodule.mem_map.mp hu
          have hv' : v = WithLp.ofLp u := by simpa using congrArg WithLp.ofLp hveq
          exact hv' ▸ hv⟩
    have hbipolar : (resolvableLoadCone G p ε : Set E) =
        (ProperCone.innerDual (Tlp : Set E) : Set E) := by
      calc (resolvableLoadCone G p ε : Set E)
          = (ProperCone.innerDual
              (ProperCone.innerDual (resolvableLoadCone G p ε : Set E) : Set E) : Set E) := by
            rw [ProperCone.innerDual_innerDual]
        _ = (ProperCone.innerDual (Tlp : Set E) : Set E) := by rw [hdual]
    exact hbipolar.trans (coe_innerDual_submodule_eq_orthogonal Tlp)
  · intro hload
    ext u
    have hu_iff : u ∈ tensegrityFlexCone G p ε ↔
        WithLp.toLp 2 u ∈ ProperCone.innerDual (resolvableLoadCone G p ε : Set E) :=
      (mem_innerDual_resolvableLoadCone_iff (u := WithLp.toLp 2 u)).symm
    have horth_dual : (ProperCone.innerDual (Tlpᗮ : Set E) : Set E) = (Tlp : Set E) := by
      rw [coe_innerDual_submodule_eq_orthogonal (Tlpᗮ), Submodule.orthogonal_orthogonal Tlp]
    rw [SetLike.mem_coe, hu_iff, hload]
    change WithLp.toLp 2 u ∈ ProperCone.innerDual (Tlpᗮ : Set E) ↔
      u ∈ (trivialFlexSubmodule p : Set _)
    rw [← SetLike.mem_coe, horth_dual]
    constructor
    · intro hu
      obtain ⟨v, hv, hveq⟩ := Submodule.mem_map.mp hu
      have hv' : v = u := by simpa using congrArg WithLp.ofLp hveq
      exact hv' ▸ hv
    · intro hu
      exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩

end StaticLoads

/-! ### Minimal Vertex Bounds and Openness of Planar Infinitesimal Rigidity -/

section OpennessAndMinVertices

private lemma barRigidityMap_eq_zero_of_const {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (G : SimpleGraph ι) {p : ι → V} (hc : ∀ i j : ι, p i = p j) :
    barRigidityMap G p = 0 := by
  ext u ⟨s, hs⟩
  induction s using Sym2.ind with | _ i j =>
  rw [barRigidityMap_apply_mk G p u hs, hc i j, sub_self, inner_zero_left]
  rfl

private lemma trivialFlexSubmodule_eq_top_of_subsingleton {ι V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Subsingleton ι] (p : ι → V) :
    trivialFlexSubmodule p = ⊤ := by
  rw [eq_top_iff]
  intro u _
  rw [mem_trivialFlexSubmodule_iff]
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, (infinitesimalRigidMotionSubmodule V).zero_mem,
      funext fun i ↦ (hι.false i).elim⟩
  · obtain ⟨i₀⟩ := hι
    refine ⟨fun _ ↦ u i₀, isInfinitesimalRigidMotion_iff.mpr fun _ _ ↦ by simp, ?_⟩
    ext i
    rw [Subsingleton.elim i i₀]
    rfl

/-- Any bar-infinitesimally rigid planar framework `(G, p)` on at least `2` vertices has at least
two distinct joint positions `p i ≠ p j`. -/
theorem exists_ne_of_isInfinitesimallyRigid_finTwo {ι : Type*} [Fintype ι] (G : SimpleGraph ι)
    {p : ι → EuclideanSpace ℝ (Fin 2)} (hcard : 2 ≤ Fintype.card ι)
    (hrig : IsInfinitesimallyRigid G p) : ∃ i j : ι, p i ≠ p j := by
  by_contra hconst
  push Not at hconst
  have hbar0 : barRigidityMap G p = 0 := barRigidityMap_eq_zero_of_const G hconst
  have htriv_top : trivialFlexSubmodule p = ⊤ := by
    rw [← (isInfinitesimallyRigid_iff_ker_barRigidityMap G p).mp hrig, hbar0, LinearMap.ker_zero]
  have hdim_top : Module.finrank ℝ (trivialFlexSubmodule p) = 2 * Fintype.card ι := by
    rw [htriv_top, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, finrank_euclideanSpace_fin, mul_comm]
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := hne
  let bvec : Fin 2 → (ι → EuclideanSpace ℝ (Fin 2)) :=
    ![fun _ : ι ↦ !₂[(1 : ℝ), 0], fun _ : ι ↦ !₂[(0 : ℝ), 1]]
  have hle_span : trivialFlexSubmodule p ≤ Submodule.span ℝ (Set.range bvec) := by
    rw [trivialFlexSubmodule_finTwo_eq_span_rot90, Submodule.span_le]
    intro v hv
    rcases hv with rfl | rfl | rfl
    · have hrot_eq : (fun i : ι ↦ rot90 (p i)) =
          (rot90 (p i₀)) 0 • bvec 0 + (rot90 (p i₀)) 1 • bvec 1 := by
        ext i k
        rw [hconst i i₀]
        fin_cases k <;> simp [bvec]
      rw [hrot_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  have hdim_le : Module.finrank ℝ (trivialFlexSubmodule p) ≤ 2 := by
    refine (Submodule.finrank_mono hle_span).trans ?_
    exact (finrank_range_le_card bvec).trans_eq (Fintype.card_fin 2)
  omega

/-- Minimal edge count for planar tensegrity rigidity: an infinitesimally rigid finite simple
planar tensegrity on `n ≥ 2` vertices has at least `2n - 2` edges. -/
theorem card_edgeSet_ge_of_isInfinitesimallyRigidTensegrity_finTwo {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] {p : ι → EuclideanSpace ℝ (Fin 2)}
    {ε : Sym2 ι → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hrig : IsInfinitesimallyRigidTensegrity G p ε) :
    2 * Fintype.card ι - 2 ≤ Fintype.card G.edgeSet := by
  classical
  have hbar : IsInfinitesimallyRigid G p := (isInfinitesimallyRigidTensegrity_iff.mp hrig).2
  have hne : ∃ i j : ι, p i ≠ p j := exists_ne_of_isInfinitesimallyRigid_finTwo G hcard hbar
  have htriv : Module.finrank ℝ (trivialFlexSubmodule p) = 3 :=
    finrank_trivialFlexSubmodule_finTwo_eq_three hne
  have hmc := maxwell_calladine_index_finTwo G hne
  have hker : Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) = 3 := by
    rw [(isInfinitesimallyRigid_iff_ker_barRigidityMap G p).mp hbar, htriv]
  let T : (ι → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (G.edgeSet → ℝ) :=
    { toFun := fun u e ↦ ε e * barRigidityMap G p u e
      map_add' := fun u v ↦ by ext e; rw [map_add, Pi.add_apply, mul_add]; rfl
      map_smul' := fun c u ↦ by
        ext e; rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm]; rfl }
  have hstiemke_cond : ∀ x ∈ LinearMap.range T, 0 ≤ x → x = 0 := by
    rintro _ ⟨u, rfl⟩ hx
    have hu : u ∈ tensegrityFlexCone G p ε := (mem_tensegrityFlexCone_edgeSet_iff).mpr hx
    have htriv_u : u ∈ trivialFlexSubmodule p := by
      have hflex := (isInfinitesimallyRigidTensegrity_iff_eq_trivialFlexSubmodule G p ε).mp hrig
      rw [← SetLike.mem_coe, ← hflex]
      exact hu
    have hker_u : u ∈ LinearMap.ker (barRigidityMap G p) :=
      trivialFlexSubmodule_le_ker_barRigidityMap G p htriv_u
    rw [LinearMap.mem_ker] at hker_u
    ext e
    change ε e * barRigidityMap G p u e = 0
    rw [hker_u, Pi.zero_apply, mul_zero]
  obtain ⟨ω, hω_pos, hω_dot⟩ :=
    (LinearMap.range T).exists_pos_dotProduct_eq_zero_iff.mpr hstiemke_cond
  have hcone_mem : ω ∈ tensegrityProperStressCone G p ε := by
    refine mem_tensegrityProperStressCone_iff.mpr ⟨fun e ↦ (hω_pos e).le, fun u ↦ ?_⟩
    simpa [tensegrityPairing_def, dotProduct, T] using hω_dot (T u) ⟨u, rfl⟩
  have hstress : (fun e : G.edgeSet ↦ ω e * ε e) ∈ barEquilibriumStressSubmodule G p :=
    (mem_tensegrityProperStressCone_iff_equilibrium.mp hcone_mem).2
  have hne_zero : (fun e : G.edgeSet ↦ ω e * ε e) ≠ 0 := by
    intro h0
    have hε0 : ∀ e : G.edgeSet, ε e = 0 := fun e ↦
      (mul_eq_zero.mp (congr_fun h0 e)).resolve_left (hω_pos e).ne'
    have hflex_top :
        (tensegrityFlexCone G p ε : Set (ι → EuclideanSpace ℝ (Fin 2))) = Set.univ := by
      ext u
      simp only [SetLike.mem_coe, mem_tensegrityFlexCone_edgeSet_iff, Set.mem_univ, iff_true]
      intro e
      rw [hε0 e, zero_mul]
    have htriv_top : (trivialFlexSubmodule p : Set (ι → EuclideanSpace ℝ (Fin 2))) = Set.univ := by
      rw [← (isInfinitesimallyRigidTensegrity_iff_eq_trivialFlexSubmodule G p ε).mp hrig, hflex_top]
    have htriv_eq : trivialFlexSubmodule p = ⊤ := SetLike.coe_injective htriv_top
    have hdim_top : Module.finrank ℝ (trivialFlexSubmodule p) = 2 * Fintype.card ι := by
      rw [htriv_eq, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, finrank_euclideanSpace_fin, mul_comm]
    omega
  have hS_pos : 1 ≤ Module.finrank ℝ (barEquilibriumStressSubmodule G p) := by
    rw [Nat.succ_le_iff, Module.finrank_pos_iff]
    exact nontrivial_iff.mpr ⟨⟨fun e ↦ ω e * ε e, hstress⟩, 0,
      fun h0 ↦ hne_zero (congrArg Subtype.val h0)⟩
  omega

/-- Minimal vertex count for planar tensegrity rigidity: an infinitesimally rigid finite simple
planar tensegrity on `n ≥ 2` vertices has at least `4` vertices. -/
theorem card_ge_four_of_isInfinitesimallyRigidTensegrity_finTwo {ι : Type*} [Fintype ι]
    (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin 2)}
    {ε : Sym2 ι → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hrig : IsInfinitesimallyRigidTensegrity G p ε) :
    4 ≤ Fintype.card ι := by
  classical
  have hm_ge := card_edgeSet_ge_of_isInfinitesimallyRigidTensegrity_finTwo G hcard hrig
  have hm_le : Fintype.card G.edgeSet ≤ (Fintype.card ι).choose 2 := by
    rw [SimpleGraph.card_edgeSet]
    exact G.card_edgeFinset_le_card_choose_two
  have hchoose : (Fintype.card ι).choose 2 = Fintype.card ι * (Fintype.card ι - 1) / 2 :=
    Nat.choose_two_right (Fintype.card ι)
  have hle : 2 * Fintype.card ι - 2 ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 :=
    hm_ge.trans (hm_le.trans_eq hchoose)
  by_contra hlt
  push Not at hlt
  have h2or3 : Fintype.card ι = 2 ∨ Fintype.card ι = 3 := by omega
  rcases h2or3 with h2 | h3
  · rw [h2] at hle; norm_num at hle
  · rw [h3] at hle; norm_num at hle

private def coordEquiv (ι : Type*) : (ι → EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (ι × Fin 2 → ℝ) where
  toFun u ik := u ik.1 ik.2
  invFun x i := WithLp.toLp 2 (fun k ↦ x (i, k))
  left_inv u := by ext i k; rfl
  right_inv x := by ext ⟨i, k⟩; rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

private noncomputable def rigidityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (p : ι → EuclideanSpace ℝ (Fin 2)) :
    Matrix G.edgeSet (ι × Fin 2) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (ι × Fin 2)) (Pi.basisFun ℝ G.edgeSet)
    ((barRigidityMap G p).comp (coordEquiv ι).symm.toLinearMap)

private lemma rigidityMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (p u : ι → EuclideanSpace ℝ (Fin 2)) :
    (rigidityMatrix G p) *ᵥ (coordEquiv ι u) = barRigidityMap G p u := by
  have hlin : (rigidityMatrix G p).mulVecLin =
      (barRigidityMap G p).comp (coordEquiv ι).symm.toLinearMap := by
    rw [rigidityMatrix, ← Matrix.toLin'_apply', ← Matrix.toLin_eq_toLin', Matrix.toLin_toMatrix]
  have h := LinearMap.congr_fun hlin (coordEquiv ι u)
  simpa using h

private lemma rigidityMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (p : ι → EuclideanSpace ℝ (Fin 2))
    (e : G.edgeSet) (ik : ι × Fin 2) :
    rigidityMatrix G p e ik =
      barRigidityMap G p ((coordEquiv ι).symm (Pi.single ik 1)) e := by
  have hmul := congr_fun (rigidityMatrix_mulVec G p ((coordEquiv ι).symm (Pi.single ik 1))) e
  have hcoord : coordEquiv ι ((coordEquiv ι).symm (Pi.single ik 1)) = Pi.single ik 1 :=
    (coordEquiv ι).apply_symm_apply _
  rw [hcoord] at hmul
  rw [← hmul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ik (fun jk _ hjk ↦ by simp [Pi.single_eq_of_ne hjk])
    (fun hi ↦ (hi (Finset.mem_univ ik)).elim)]
  simp

private lemma rigidityMatrix_transpose_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (p : ι → EuclideanSpace ℝ (Fin 2))
    (ω : G.edgeSet → ℝ) :
    (rigidityMatrix G p)ᵀ *ᵥ ω = coordEquiv ι (barEquilibriumMap G p ω) := by
  ext ⟨i, k⟩
  rw [Matrix.mulVec_transpose]
  calc ∑ e : G.edgeSet, ω e * rigidityMatrix G p e (i, k)
      = ∑ e : G.edgeSet, ω e * barRigidityMap G p ((coordEquiv ι).symm (Pi.single (i, k) 1)) e :=
        Finset.sum_congr rfl fun e _ ↦ by rw [rigidityMatrix_apply]
    _ = ∑ j : ι, ⟪barEquilibriumMap G p ω j,
          ((coordEquiv ι).symm (Pi.single (i, k) 1)) j⟫_ℝ :=
        (sum_inner_barEquilibriumMap_eq G p ω _).symm
    _ = ∑ j : ι, ∑ l : Fin 2,
          (if j = i ∧ l = k then barEquilibriumMap G p ω j l else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [coordEquiv, RCLike.inner_apply, conj_trivial]
        by_cases hj : j = i <;> by_cases hl : l = k <;>
          simp [Pi.single_apply, Prod.mk.injEq, hj, hl]
    _ = coordEquiv ι (barEquilibriumMap G p ω) (i, k) := by
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl])
          (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
        split_ifs with h
        · rfl
        · exact (h ⟨rfl, rfl⟩).elim

private lemma rank_rigidityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (p : ι → EuclideanSpace ℝ (Fin 2)) :
    (rigidityMatrix G p).rank = Module.finrank ℝ (LinearMap.range (barRigidityMap G p)) := by
  have hlin : (rigidityMatrix G p).mulVecLin =
      (barRigidityMap G p).comp (coordEquiv ι).symm.toLinearMap := by
    rw [rigidityMatrix, ← Matrix.toLin'_apply', ← Matrix.toLin_eq_toLin', Matrix.toLin_toMatrix]
  rw [Matrix.rank, hlin, LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

private lemma continuous_rigidityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) :
    Continuous (fun p : ι → EuclideanSpace ℝ (Fin 2) ↦ rigidityMatrix G p) := by
  refine continuous_matrix fun ⟨s, hs⟩ ik ↦ ?_
  induction s using Sym2.ind with | _ a b =>
  let u₀ : ι → EuclideanSpace ℝ (Fin 2) := (coordEquiv ι).symm (Pi.single ik 1)
  have heq : (fun p : ι → EuclideanSpace ℝ (Fin 2) ↦
      rigidityMatrix G p ⟨s(a, b), hs⟩ ik) =
      fun p ↦ ⟪p a - p b, u₀ a - u₀ b⟫_ℝ := by
    ext p
    rw [rigidityMatrix_apply, barRigidityMap_apply_mk G p u₀ hs]
  rw [heq]
  exact ((continuous_apply a).sub (continuous_apply b)).inner continuous_const

/-- Openness of planar bar-framework infinitesimal rigidity: for any finite simple graph `G`,
the locus `{p : ι → EuclideanSpace ℝ (Fin 2) | IsInfinitesimallyRigid G p}` is open. -/
theorem isOpen_isInfinitesimallyRigid_finTwo {ι : Type*} [Finite ι] (G : SimpleGraph ι) :
    IsOpen {p : ι → EuclideanSpace ℝ (Fin 2) | IsInfinitesimallyRigid G p} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hcard : Fintype.card ι ≤ 1
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have huniv : {p : ι → EuclideanSpace ℝ (Fin 2) | IsInfinitesimallyRigid G p} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        isInfinitesimallyRigid_iff_ker_barRigidityMap]
      have hbar0 : barRigidityMap G p = 0 :=
        barRigidityMap_eq_zero_of_const G fun i j ↦ by rw [Subsingleton.elim i j]
      rw [hbar0, LinearMap.ker_zero, trivialFlexSubmodule_eq_top_of_subsingleton]
    rw [huniv]
    exact isOpen_univ
  · have hcard2 : 2 ≤ Fintype.card ι := by omega
    let r : ℕ := 2 * Fintype.card ι - 3
    have hr_pos : 1 ≤ r := by omega
    rw [isOpen_iff_forall_mem_open]
    intro p₀ hp₀
    have hne₀ : ∃ i j : ι, p₀ i ≠ p₀ j :=
      exists_ne_of_isInfinitesimallyRigid_finTwo G hcard2 hp₀
    have hrn₀ : Module.finrank ℝ (LinearMap.range (barRigidityMap G p₀)) +
        Module.finrank ℝ (LinearMap.ker (barRigidityMap G p₀)) = 2 * Fintype.card ι := by
      rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_euclideanSpace_fin, mul_comm]
    have hker₀ : Module.finrank ℝ (LinearMap.ker (barRigidityMap G p₀)) = 3 := by
      rw [(isInfinitesimallyRigid_iff_ker_barRigidityMap G p₀).mp hp₀,
        finrank_trivialFlexSubmodule_finTwo_eq_three hne₀]
    have hrank₀ : (rigidityMatrix G p₀).rank = r := by
      rw [rank_rigidityMatrix]
      omega
    obtain ⟨rowIdx, colIdx, hdet₀⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank₀.ge
    refine ⟨{p : ι → EuclideanSpace ℝ (Fin 2) |
        ((rigidityMatrix G p).submatrix rowIdx colIdx).det ≠ 0},
      fun p hpU ↦ ?_, ?_, hdet₀⟩
    · have hsub_rank : r ≤ (rigidityMatrix G p).rank := by
        calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
          _ = ((rigidityMatrix G p).submatrix rowIdx colIdx).rank :=
            (Matrix.rank_of_det_ne_zero hpU).symm
          _ ≤ (rigidityMatrix G p).rank := Matrix.rank_submatrix_le _ _ _
      have hne_p : ∃ i j : ι, p i ≠ p j := by
        by_contra hconst
        push Not at hconst
        have hbar0 : barRigidityMap G p = 0 := barRigidityMap_eq_zero_of_const G hconst
        have hr0 : (rigidityMatrix G p).rank = 0 := by
          rw [rank_rigidityMatrix, hbar0, LinearMap.range_zero, finrank_bot]
        omega
      have htriv_p : Module.finrank ℝ (trivialFlexSubmodule p) = 3 :=
        finrank_trivialFlexSubmodule_finTwo_eq_three hne_p
      have hker_ge : 3 ≤ Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) := by
        rw [← htriv_p]
        exact Submodule.finrank_mono (trivialFlexSubmodule_le_ker_barRigidityMap G p)
      have hrn_p : (rigidityMatrix G p).rank +
          Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) = 2 * Fintype.card ι := by
        rw [rank_rigidityMatrix, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
          Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_euclideanSpace_fin, mul_comm]
      have hker_eq : Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) = 3 := by omega
      change IsInfinitesimallyRigid G p
      rw [isInfinitesimallyRigid_iff_ker_barRigidityMap]
      exact (Submodule.eq_of_le_of_finrank_eq (trivialFlexSubmodule_le_ker_barRigidityMap G p)
        (htriv_p.trans hker_eq.symm)).symm
    · have hcont_det : Continuous (fun p : ι → EuclideanSpace ℝ (Fin 2) ↦
          ((rigidityMatrix G p).submatrix rowIdx colIdx).det) :=
        ((continuous_rigidityMatrix G).matrix_submatrix rowIdx colIdx).matrix_det
      exact isClosed_singleton.isOpen_compl.preimage hcont_det

/-- Openness of planar tensegrity infinitesimal rigidity: for any finite simple graph `G` and
unit edge-sign assignment `ε`,
`{p : ι → EuclideanSpace ℝ (Fin 2) | IsInfinitesimallyRigidTensegrity G p ε}` is open. -/
theorem isOpen_isInfinitesimallyRigidTensegrity_finTwo {ι : Type*} [Finite ι] (G : SimpleGraph ι)
    {ε : Sym2 ι → ℝ} (hε : IsUnitEdgeSign G ε) :
    IsOpen {p : ι → EuclideanSpace ℝ (Fin 2) | IsInfinitesimallyRigidTensegrity G p ε} := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hcard : Fintype.card ι ≤ 1
  · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard
    have hempty : IsEmpty G.edgeSet := ⟨fun ⟨s, hs⟩ ↦ by
      induction s using Sym2.ind with | _ i j =>
      exact G.ne_of_adj hs (Subsingleton.elim i j)⟩
    have huniv :
        {p : ι → EuclideanSpace ℝ (Fin 2) | IsInfinitesimallyRigidTensegrity G p ε} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true,
        isInfinitesimallyRigidTensegrity_iff_eq_trivialFlexSubmodule]
      have hflex : (tensegrityFlexCone G p ε : Set (ι → EuclideanSpace ℝ (Fin 2))) = Set.univ := by
        ext u
        simp only [SetLike.mem_coe, mem_tensegrityFlexCone_edgeSet_iff, Set.mem_univ, iff_true]
        intro e
        exact (hempty.false e).elim
      rw [hflex, trivialFlexSubmodule_eq_top_of_subsingleton, Submodule.top_coe]
    rw [huniv]
    exact isOpen_univ
  · have hcard2 : 2 ≤ Fintype.card ι := by omega
    let r : ℕ := 2 * Fintype.card ι - 3
    have hr_pos : 1 ≤ r := by omega
    rw [isOpen_iff_forall_mem_open]
    intro p₀ hp₀
    have hbar_pos :=
      (isInfinitesimallyRigidTensegrity_iff_bar_and_exists_pos_properStress G p₀ hε).mp hp₀
    have hbar₀ : IsInfinitesimallyRigid G p₀ := hbar_pos.1
    obtain ⟨ω₀, hω₀_mem, hω₀_pos⟩ := hbar_pos.2
    have hne₀ : ∃ i j : ι, p₀ i ≠ p₀ j :=
      exists_ne_of_isInfinitesimallyRigid_finTwo G hcard2 hbar₀
    have hker₀ : Module.finrank ℝ (LinearMap.ker (barRigidityMap G p₀)) = 3 := by
      rw [(isInfinitesimallyRigid_iff_ker_barRigidityMap G p₀).mp hbar₀,
        finrank_trivialFlexSubmodule_finTwo_eq_three hne₀]
    have hrn₀ : Module.finrank ℝ (LinearMap.range (barRigidityMap G p₀)) +
        Module.finrank ℝ (LinearMap.ker (barRigidityMap G p₀)) = 2 * Fintype.card ι := by
      rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_euclideanSpace_fin, mul_comm]
    have hrank₀ : (rigidityMatrix G p₀).rank = r := by
      rw [rank_rigidityMatrix]
      omega
    obtain ⟨rowIdx, colIdx, hdet₀⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank₀.ge
    let M : (ι → EuclideanSpace ℝ (Fin 2)) → Matrix (ι × Fin 2) G.edgeSet ℝ :=
      fun p ↦ (rigidityMatrix G p)ᵀ
    let A : (ι → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin r) (Fin r) ℝ :=
      fun p ↦ (M p).submatrix colIdx rowIdx
    let Nidx := {e : G.edgeSet // e ∉ Set.range rowIdx}
    let Q : (ι → EuclideanSpace ℝ (Fin 2)) → Matrix (Fin r) Nidx ℝ :=
      fun p ↦ (M p).submatrix colIdx Subtype.val
    let η₀ : G.edgeSet → ℝ := fun e ↦ ω₀ e * ε e
    let ηN : Nidx → ℝ := fun e ↦ η₀ e.1
    let ηB : (ι → EuclideanSpace ℝ (Fin 2)) → Fin r → ℝ :=
      fun p ↦ -((A p)⁻¹ *ᵥ (Q p *ᵥ ηN))
    let η : (ι → EuclideanSpace ℝ (Fin 2)) → G.edgeSet → ℝ :=
      fun p e ↦ if h : e ∈ Set.range rowIdx then ηB p (Classical.choose h) else η₀ e
    let ω : (ι → EuclideanSpace ℝ (Fin 2)) → G.edgeSet → ℝ :=
      fun p e ↦ ε e * η p e
    have hdetA₀ : (A p₀).det ≠ 0 := by
      have hAt : A p₀ = ((rigidityMatrix G p₀).submatrix rowIdx colIdx)ᵀ := by
        ext i j; rfl
      rw [hAt, Matrix.det_transpose]
      exact hdet₀
    have hcontA : Continuous A :=
      ((continuous_rigidityMatrix G).matrix_transpose).matrix_submatrix colIdx rowIdx
    have hcontQ : Continuous Q :=
      ((continuous_rigidityMatrix G).matrix_transpose).matrix_submatrix colIdx Subtype.val
    have hcontAt_inv : ContinuousAt (fun p ↦ (A p)⁻¹) p₀ :=
      ContinuousAt.matrix_inv hcontA.continuousAt hdetA₀
    have hcontAt_ηB : ContinuousAt ηB p₀ := by
      have hmul : ContinuousAt (fun p ↦ (A p)⁻¹ *ᵥ (Q p *ᵥ ηN)) p₀ := by
        have hQη : ContinuousAt (fun p ↦ Q p *ᵥ ηN) p₀ :=
          (hcontQ.matrix_mulVec continuous_const).continuousAt
        have hprod : ContinuousAt (fun p ↦ ((A p)⁻¹, Q p *ᵥ ηN)) p₀ :=
          hcontAt_inv.prodMk hQη
        have hact : Continuous (fun z : Matrix (Fin r) (Fin r) ℝ × (Fin r → ℝ) ↦ z.1 *ᵥ z.2) :=
          continuous_fst.matrix_mulVec continuous_snd
        exact hact.continuousAt.comp hprod
      exact hmul.neg
    have hη_row : ∀ p (k : Fin r), η p (rowIdx k) = ηB p k := fun p k ↦ by
      change (if h : rowIdx k ∈ Set.range rowIdx then ηB p (Classical.choose h)
        else η₀ (rowIdx k)) = ηB p k
      split_ifs with h
      · congr 1
        exact rowIdx.injective (Classical.choose_spec h)
      · exact (h ⟨k, rfl⟩).elim
    have hη_not : ∀ p {e : G.edgeSet}, e ∉ Set.range rowIdx → η p e = η₀ e := fun p e he ↦ by
      change (if h : e ∈ Set.range rowIdx then ηB p (Classical.choose h) else η₀ e) = η₀ e
      simp [he]
    have hsplit_mulVec : ∀ p (k : Fin r),
        ((M p).submatrix colIdx id *ᵥ η p) k =
          (A p *ᵥ ηB p) k + (Q p *ᵥ ηN) k := fun p k ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Set.range rowIdx)
        (fun e ↦ M p (colIdx k) e * η p e)]
      congr 1
      · let eEquiv : Fin r ≃ {e : G.edgeSet // e ∈ Set.range rowIdx} :=
          Equiv.ofInjective rowIdx rowIdx.injective
        convert (Fintype.sum_equiv eEquiv (fun j ↦ A p k j * ηB p j)
          (fun e ↦ M p (colIdx k) e.1 * η p e.1) fun j ↦ by
            simp only [eEquiv, Equiv.ofInjective_apply, hη_row p j]
            rfl).symm
      · exact Finset.sum_congr rfl fun e _ ↦ by rw [hη_not p e.2]; rfl
    have hsplit_η₀ : ∀ (k : Fin r),
        ((M p₀).submatrix colIdx id *ᵥ η₀) k =
          (A p₀ *ᵥ (η₀ ∘ rowIdx)) k + (Q p₀ *ᵥ ηN) k := fun k ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ Set.range rowIdx)
        (fun e ↦ M p₀ (colIdx k) e * η₀ e)]
      congr 1
      · let eEquiv : Fin r ≃ {e : G.edgeSet // e ∈ Set.range rowIdx} :=
          Equiv.ofInjective rowIdx rowIdx.injective
        convert (Fintype.sum_equiv eEquiv (fun j ↦ A p₀ k j * (η₀ ∘ rowIdx) j)
          (fun e ↦ M p₀ (colIdx k) e.1 * η₀ e.1) fun j ↦ by
            simp [eEquiv, Equiv.ofInjective_apply, A]).symm
    have hM₀η₀ : M p₀ *ᵥ η₀ = 0 := by
      have heq : barEquilibriumMap G p₀ η₀ = 0 := by
        rw [← LinearMap.mem_ker, ← barEquilibriumStressSubmodule_def]
        exact (mem_tensegrityProperStressCone_iff_equilibrium.mp hω₀_mem).2
      rw [show M p₀ = (rigidityMatrix G p₀)ᵀ from rfl, rigidityMatrix_transpose_mulVec, heq,
        map_zero]
    have hηB₀ : ηB p₀ = η₀ ∘ rowIdx := by
      have hMC₀ : (M p₀).submatrix colIdx id *ᵥ η₀ = 0 := by
        ext k
        exact congr_fun hM₀η₀ (colIdx k)
      have hsum₀ : A p₀ *ᵥ (η₀ ∘ rowIdx) = -(Q p₀ *ᵥ ηN) := by
        apply eq_neg_of_add_eq_zero_left
        ext k
        rw [Pi.add_apply, ← hsplit_η₀ k, hMC₀, Pi.zero_apply]
      calc ηB p₀ = -((A p₀)⁻¹ *ᵥ (Q p₀ *ᵥ ηN)) := by rfl
        _ = (A p₀)⁻¹ *ᵥ (-(Q p₀ *ᵥ ηN)) := by rw [Matrix.mulVec_neg]
        _ = (A p₀)⁻¹ *ᵥ (A p₀ *ᵥ (η₀ ∘ rowIdx)) := by rw [hsum₀]
        _ = η₀ ∘ rowIdx := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (Ne.isUnit hdetA₀), Matrix.one_mulVec]
    have hω_at_p₀ : ω p₀ = ω₀ := by
      ext e
      have hεsq : ε e * ε e = 1 := by
        rcases isUnitEdgeSign_iff.mp hε e e.2 with h1 | h1 <;> simp [h1]
      by_cases he : e ∈ Set.range rowIdx
      · obtain ⟨k, rfl⟩ := he
        change ε (rowIdx k) * η p₀ (rowIdx k) = ω₀ (rowIdx k)
        rw [hη_row p₀ k, hηB₀, Function.comp_apply]
        calc ε (rowIdx k) * (ω₀ (rowIdx k) * ε (rowIdx k))
            = ω₀ (rowIdx k) * (ε (rowIdx k) * ε (rowIdx k)) := by ring
          _ = ω₀ (rowIdx k) := by rw [hεsq, mul_one]
      · change ε e * η p₀ e = ω₀ e
        rw [hη_not p₀ he]
        calc ε e * (ω₀ e * ε e) = ω₀ e * (ε e * ε e) := by ring
          _ = ω₀ e := by rw [hεsq, mul_one]
    have hcontAt_ω : ∀ e : G.edgeSet, ContinuousAt (fun p ↦ ω p e) p₀ := fun e ↦ by
      by_cases he : e ∈ Set.range rowIdx
      · obtain ⟨k, rfl⟩ := he
        have hfun : (fun p ↦ ω p (rowIdx k)) = fun p ↦ ε (rowIdx k) * ηB p k := by
          ext p
          change ε (rowIdx k) * η p (rowIdx k) = _
          rw [hη_row p k]
        rw [hfun]
        exact continuousAt_const.mul ((continuous_apply k).continuousAt.comp hcontAt_ηB)
      · have hfun : (fun p ↦ ω p e) = fun _ ↦ ε e * η₀ e := by
          ext p
          change ε e * η p e = _
          rw [hη_not p he]
        rw [hfun]
        exact continuousAt_const
    have hUbar_nhds : {p : ι → EuclideanSpace ℝ (Fin 2) |
        ((rigidityMatrix G p).submatrix rowIdx colIdx).det ≠ 0} ∈ 𝓝 p₀ := by
      have hcont_det : Continuous (fun p : ι → EuclideanSpace ℝ (Fin 2) ↦
          ((rigidityMatrix G p).submatrix rowIdx colIdx).det) :=
        ((continuous_rigidityMatrix G).matrix_submatrix rowIdx colIdx).matrix_det
      exact (isClosed_singleton.isOpen_compl.preimage hcont_det).mem_nhds hdet₀
    have hev : ∀ᶠ p in 𝓝 p₀,
        ((rigidityMatrix G p).submatrix rowIdx colIdx).det ≠ 0 ∧
          ∀ e : G.edgeSet, 0 < ω p e :=
      Filter.Eventually.and hUbar_nhds (Filter.eventually_all.2 fun e ↦ by
        have hpos₀ : 0 < ω p₀ e := by rw [hω_at_p₀]; exact hω₀_pos e
        exact (hcontAt_ω e).eventually (Ioi_mem_nhds hpos₀))
    obtain ⟨U', hU'_sub, hU'_open, hp₀U'⟩ := mem_nhds_iff.mp hev
    refine ⟨U', fun p hpU' ↦ ?_, hU'_open, hp₀U'⟩
    have hdet_p : ((rigidityMatrix G p).submatrix rowIdx colIdx).det ≠ 0 := (hU'_sub hpU').1
    have hω_pos_p : ∀ e : G.edgeSet, 0 < ω p e := (hU'_sub hpU').2
    have hsub_rank : r ≤ (rigidityMatrix G p).rank := by
      calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
        _ = ((rigidityMatrix G p).submatrix rowIdx colIdx).rank :=
          (Matrix.rank_of_det_ne_zero hdet_p).symm
        _ ≤ (rigidityMatrix G p).rank := Matrix.rank_submatrix_le _ _ _
    have hne_p : ∃ i j : ι, p i ≠ p j := by
      by_contra hconst
      push Not at hconst
      have hbar0 : barRigidityMap G p = 0 := barRigidityMap_eq_zero_of_const G hconst
      have hr0 : (rigidityMatrix G p).rank = 0 := by
        rw [rank_rigidityMatrix, hbar0, LinearMap.range_zero, finrank_bot]
      omega
    have htriv_p : Module.finrank ℝ (trivialFlexSubmodule p) = 3 :=
      finrank_trivialFlexSubmodule_finTwo_eq_three hne_p
    have hker_ge : 3 ≤ Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) := by
      rw [← htriv_p]
      exact Submodule.finrank_mono (trivialFlexSubmodule_le_ker_barRigidityMap G p)
    have hrn_p : (rigidityMatrix G p).rank +
        Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) = 2 * Fintype.card ι := by
      rw [rank_rigidityMatrix, LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_euclideanSpace_fin, mul_comm]
    have hrank_p : (rigidityMatrix G p).rank = r := by omega
    have hker_eq : Module.finrank ℝ (LinearMap.ker (barRigidityMap G p)) = 3 := by omega
    have hbar_p : IsInfinitesimallyRigid G p := by
      rw [isInfinitesimallyRigid_iff_ker_barRigidityMap]
      exact (Submodule.eq_of_le_of_finrank_eq (trivialFlexSubmodule_le_ker_barRigidityMap G p)
        (htriv_p.trans hker_eq.symm)).symm
    have hdetA_p : (A p).det ≠ 0 := by
      have hAt : A p = ((rigidityMatrix G p).submatrix rowIdx colIdx)ᵀ := by ext i j; rfl
      rw [hAt, Matrix.det_transpose]
      exact hdet_p
    have hMC_mul : (M p).submatrix colIdx id *ᵥ η p = 0 := by
      ext k
      rw [hsplit_mulVec p k, Pi.zero_apply]
      have hcancel : A p *ᵥ ηB p = -(Q p *ᵥ ηN) := by
        change A p *ᵥ (-((A p)⁻¹ *ᵥ (Q p *ᵥ ηN))) = -(Q p *ᵥ ηN)
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdetA_p),
          Matrix.one_mulVec]
      rw [hcancel]
      simp
    have hspan_row : Submodule.span ℝ (Set.range ((M p).submatrix colIdx id).row) =
        Submodule.span ℝ (Set.range (M p).row) := by
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) ?_
      · rintro _ ⟨k, rfl⟩
        exact ⟨colIdx k, rfl⟩
      · rw [← Matrix.rank_eq_finrank_span_row, ← Matrix.rank_eq_finrank_span_row]
        have hMrank : (M p).rank = r := by
          rw [show M p = (rigidityMatrix G p)ᵀ from rfl, Matrix.rank_transpose, hrank_p]
        have hMC_le : ((M p).submatrix colIdx id).rank ≤ r :=
          (Matrix.rank_submatrix_le _ _ _).trans_eq hMrank
        have hMC_ge : r ≤ ((M p).submatrix colIdx id).rank := by
          have hsub_eq : ((M p).submatrix colIdx id).submatrix id rowIdx = A p := by
            ext i j; rfl
          calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
            _ = (A p).rank := (Matrix.rank_of_det_ne_zero hdetA_p).symm
            _ = (((M p).submatrix colIdx id).submatrix id rowIdx).rank := by rw [hsub_eq]
            _ ≤ ((M p).submatrix colIdx id).rank := Matrix.rank_submatrix_le _ _ _
        linarith
    have hM_mul : M p *ᵥ η p = 0 := by
      ext ik
      have hik_span :
          (M p).row ik ∈ Submodule.span ℝ (Set.range ((M p).submatrix colIdx id).row) := by
        rw [hspan_row]
        exact Submodule.subset_span ⟨ik, rfl⟩
      change (M p).row ik ⬝ᵥ η p = 0
      refine Submodule.span_induction (fun v hv ↦ ?_) (zero_dotProduct _)
        (fun v₁ v₂ _ _ ih₁ ih₂ ↦ by rw [add_dotProduct, ih₁, ih₂, add_zero])
        (fun c v _ ih ↦ by rw [smul_dotProduct, smul_eq_mul, ih, mul_zero]) hik_span
      obtain ⟨k, rfl⟩ := hv
      exact congr_fun hMC_mul k
    have heq_stress : (fun e : G.edgeSet ↦ ω p e * ε e) ∈ barEquilibriumStressSubmodule G p := by
      have hωε : (fun e : G.edgeSet ↦ ω p e * ε e) = η p := by
        ext e
        have hεsq : ε e * ε e = 1 := by
          rcases isUnitEdgeSign_iff.mp hε e e.2 with h1 | h1 <;> simp [h1]
        change (ε e * η p e) * ε e = η p e
        calc (ε e * η p e) * ε e = η p e * (ε e * ε e) := by ring
          _ = η p e := by rw [hεsq, mul_one]
      rw [hωε, barEquilibriumStressSubmodule_def, LinearMap.mem_ker]
      apply (coordEquiv ι).injective
      rw [← rigidityMatrix_transpose_mulVec, map_zero]
      exact hM_mul
    exact (isInfinitesimallyRigidTensegrity_iff_bar_and_exists_pos_properStress G p hε).mpr
      ⟨hbar_p, ω p, mem_tensegrityProperStressCone_iff_equilibrium.mpr
        ⟨fun e ↦ (hω_pos_p e).le, heq_stress⟩, hω_pos_p⟩

end OpennessAndMinVertices

/-! ### Planar $K_4$ and $C_4$ Tensegrity Witnesses -/

section PlanarWitnesses

/-- Planar $K_4$ witness configuration with vertices
`![(2, 0), (0, 2), (-1, -1), (1/4, 1/2)]`. -/
noncomputable def k4WitnessConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[2, 0], !₂[0, 2], !₂[-1, -1], !₂[1 / 4, 1 / 2]]

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.k4WitnessConfig`. -/
theorem k4WitnessConfig_def :
    k4WitnessConfig = ![!₂[2, 0], !₂[0, 2], !₂[-1, -1], !₂[1 / 4, 1 / 2]] := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.k4WitnessConfig` at vertex `0`. -/
@[simp, grind =]
theorem k4WitnessConfig_zero : k4WitnessConfig 0 = !₂[2, 0] := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.k4WitnessConfig` at vertex `1`. -/
@[simp, grind =]
theorem k4WitnessConfig_one : k4WitnessConfig 1 = !₂[0, 2] := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.k4WitnessConfig` at vertex `2`. -/
@[simp, grind =]
theorem k4WitnessConfig_two : k4WitnessConfig 2 = !₂[-1, -1] := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.k4WitnessConfig` at vertex `3`. -/
@[simp, grind =]
theorem k4WitnessConfig_three : k4WitnessConfig 3 = !₂[1 / 4, 1 / 2] := by rfl

/-- Edge-sign assignment on `Sym2 (Fin 4)` placing struts (`+1`) on the outer triangle `{0,1,2}`
and cables (`-1`) on edges incident to vertex `3`. -/
def k4WitnessSign : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun i j : Fin 4 ↦ if i = 3 ∨ j = 3 then (-1 : ℝ) else 1,
    fun i j ↦ by simp [or_comm]⟩

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.k4WitnessSign`. -/
theorem k4WitnessSign_def :
    k4WitnessSign = Sym2.lift ⟨fun i j : Fin 4 ↦ if i = 3 ∨ j = 3 then (-1 : ℝ) else 1,
      fun i j ↦ by simp [or_comm]⟩ := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.k4WitnessSign` on `s(i, j)`. -/
@[simp, grind =]
theorem k4WitnessSign_mk (i j : Fin 4) :
    k4WitnessSign s(i, j) = if i = 3 ∨ j = 3 then (-1 : ℝ) else 1 := by rfl

/-- `PaperLib.EuclideanGeometry.k4WitnessSign` is a unit edge sign for the complete graph on
`Fin 4`. -/
theorem isUnitEdgeSign_k4WitnessSign :
    IsUnitEdgeSign (⊤ : SimpleGraph (Fin 4)) k4WitnessSign := by
  rw [isUnitEdgeSign_iff]
  intro e _
  induction e using Sym2.ind with | _ i j =>
  rw [k4WitnessSign_mk]
  by_cases h : i = 3 ∨ j = 3 <;> simp [h]

/-- Explicit strictly positive proper edge stress on `(K_4, k4WitnessConfig, k4WitnessSign)` with
values `(117/1024, 45/512, 65/512, 9/32, 13/32, 5/16)` on
`{0,1}, {0,2}, {1,2}, {0,3}, {1,3}, {2,3}`. -/
noncomputable def k4WitnessStress (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) : ℝ :=
  Sym2.lift ⟨fun i j : Fin 4 ↦
    if (i, j) = (0, 1) ∨ (i, j) = (1, 0) then 117 / 1024
    else if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 45 / 512
    else if (i, j) = (1, 2) ∨ (i, j) = (2, 1) then 65 / 512
    else if (i, j) = (0, 3) ∨ (i, j) = (3, 0) then 9 / 32
    else if (i, j) = (1, 3) ∨ (i, j) = (3, 1) then 13 / 32
    else 5 / 16,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩ e.1

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.k4WitnessStress`. -/
theorem k4WitnessStress_def (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    k4WitnessStress e = Sym2.lift ⟨fun i j : Fin 4 ↦
      if (i, j) = (0, 1) ∨ (i, j) = (1, 0) then 117 / 1024
      else if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 45 / 512
      else if (i, j) = (1, 2) ∨ (i, j) = (2, 1) then 65 / 512
      else if (i, j) = (0, 3) ∨ (i, j) = (3, 0) then 9 / 32
      else if (i, j) = (1, 3) ∨ (i, j) = (3, 1) then 13 / 32
      else 5 / 16,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩ e.1 := by rfl

/-- Evaluation of `PaperLib.EuclideanGeometry.k4WitnessStress` on an edge `⟨s(i, j), hij⟩`. -/
@[simp, grind =]
theorem k4WitnessStress_mk {i j : Fin 4} (hij : (⊤ : SimpleGraph (Fin 4)).Adj i j) :
    k4WitnessStress ⟨s(i, j), hij⟩ =
      if (i, j) = (0, 1) ∨ (i, j) = (1, 0) then 117 / 1024
      else if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 45 / 512
      else if (i, j) = (1, 2) ∨ (i, j) = (2, 1) then 65 / 512
      else if (i, j) = (0, 3) ∨ (i, j) = (3, 0) then 9 / 32
      else if (i, j) = (1, 3) ∨ (i, j) = (3, 1) then 13 / 32
      else 5 / 16 := by rfl

/-- Every entry of `PaperLib.EuclideanGeometry.k4WitnessStress` is strictly positive. -/
theorem k4WitnessStress_pos (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) : 0 < k4WitnessStress e := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ i j =>
  rw [k4WitnessStress_mk hs]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma top_finFour_neighbor_sum_eq (i : Fin 4)
    (f : Fin 4 → Fin 4 → ℝ) (hf : f i i = 0) :
    (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i), f i j.1) = ∑ j : Fin 4, f i j := by
  have h1 : (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i), f i j.1) =
      ∑ j : {j : Fin 4 // j ≠ i}, f i j.1 :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun j ↦ by simp [ne_comm]) _ _ fun _ ↦ rfl
  rw [h1]
  have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun j : Fin 4 ↦ f i j) i
  linarith

/-- `PaperLib.EuclideanGeometry.k4WitnessStress` belongs to the proper stress cone of
`(K_4, k4WitnessConfig, k4WitnessSign)`. -/
theorem k4WitnessStress_mem_tensegrityProperStressCone :
    k4WitnessStress ∈
      tensegrityProperStressCone (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig k4WitnessSign := by
  rw [mem_tensegrityProperStressCone_iff_equilibrium]
  refine ⟨fun e ↦ (k4WitnessStress_pos e).le, ?_⟩
  rw [mem_barEquilibriumStressSubmodule_iff]
  intro i
  ext k
  simp only [PiLp.zero_apply]
  have hmap : (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
      (k4WitnessStress ⟨s(i, j.1), j.2⟩ * k4WitnessSign s(i, j.1)) •
        (k4WitnessConfig i - k4WitnessConfig j.1)).ofLp k =
      ∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
        ((k4WitnessStress ⟨s(i, j.1), j.2⟩ * k4WitnessSign s(i, j.1)) •
          (k4WitnessConfig i - k4WitnessConfig j.1)) k := by
    change ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
      (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
        (k4WitnessStress ⟨s(i, j.1), j.2⟩ * k4WitnessSign s(i, j.1)) •
          (k4WitnessConfig i - k4WitnessConfig j.1))) k = _
    rw [map_sum, Finset.sum_apply]
    rfl
  let w : Fin 4 → Fin 4 → ℝ := fun a b ↦
    if hab : a ≠ b then k4WitnessStress ⟨s(a, b), hab⟩ * k4WitnessSign s(a, b) else 0
  have hsub : (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
      ((k4WitnessStress ⟨s(i, j.1), j.2⟩ * k4WitnessSign s(i, j.1)) •
        (k4WitnessConfig i - k4WitnessConfig j.1)) k) =
      ∑ j : Fin 4, w i j * (k4WitnessConfig i k - k4WitnessConfig j k) := by
    have h1 : (∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
        ((k4WitnessStress ⟨s(i, j.1), j.2⟩ * k4WitnessSign s(i, j.1)) •
          (k4WitnessConfig i - k4WitnessConfig j.1)) k) =
        ∑ j : ((⊤ : SimpleGraph (Fin 4)).neighborSet i),
          w i j.1 * (k4WitnessConfig i k - k4WitnessConfig j.1 k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : i ≠ j.1 := j.2
      dsimp only [w]
      split_ifs
      rfl
    rw [h1]
    exact top_finFour_neighbor_sum_eq i
      (fun a b ↦ w a b * (k4WitnessConfig a k - k4WitnessConfig b k)) (by simp)
  rw [hmap, hsub]
  fin_cases i <;> fin_cases k <;>
    simp [w, Fin.sum_univ_four, k4WitnessStress_mk] <;> norm_num

/-- The `K_4` witness configuration affinely spans `ℝ²`. -/
theorem affineSpan_range_k4WitnessConfig :
    affineSpan ℝ (Set.range k4WitnessConfig) = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range fun j : Fin 4 ↦
      k4WitnessConfig j - k4WitnessConfig 2) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ((3 * v 0 - v 1) / 8) • (k4WitnessConfig 0 - k4WitnessConfig 2) +
        ((3 * v 1 - v 0) / 8) • (k4WitnessConfig 1 - k4WitnessConfig 2) := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h2 : k4WitnessConfig 2 ∈ affineSpan ℝ (Set.range k4WitnessConfig) :=
    mem_affineSpan ℝ ⟨2, rfl⟩
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨k4WitnessConfig 2, h2, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ k4WitnessConfig 2]
  exact hspan

/-- The bar-joint framework `(K_4, k4WitnessConfig)` is infinitesimally rigid. -/
theorem isInfinitesimallyRigid_top_k4WitnessConfig :
    IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig :=
  isInfinitesimallyRigid_top_of_affineSpan_eq_top k4WitnessConfig affineSpan_range_k4WitnessConfig

/-- The equilibrium self-stress space of `(K_4, k4WitnessConfig)` has dimension `1`. -/
theorem finrank_barEquilibriumStressSubmodule_top_k4WitnessConfig :
    Module.finrank ℝ
      (barEquilibriumStressSubmodule (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig) = 1 := by
  have hne : ∃ i j : Fin 4, k4WitnessConfig i ≠ k4WitnessConfig j := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at hc
  have hmc := maxwell_calladine_index_finTwo (⊤ : SimpleGraph (Fin 4)) hne
  have hker : Module.finrank ℝ
      (LinearMap.ker (barRigidityMap (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig)) = 3 := by
    rw [(isInfinitesimallyRigid_iff_ker_barRigidityMap
        (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig).mp isInfinitesimallyRigid_top_k4WitnessConfig,
      finrank_trivialFlexSubmodule_finTwo_eq_three hne]
  have htriv : Module.finrank ℝ (trivialFlexSubmodule k4WitnessConfig) = 3 :=
    finrank_trivialFlexSubmodule_finTwo_eq_three hne
  have hedge : Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
    decide
  rw [hker, htriv, hedge, Fintype.card_fin] at hmc
  omega

/-- The planar `K_4` tensegrity `(K_4, k4WitnessConfig, k4WitnessSign)` is infinitesimally rigid. -/
theorem isInfinitesimallyRigidTensegrity_top_k4WitnessConfig :
    IsInfinitesimallyRigidTensegrity (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig k4WitnessSign :=
  (isInfinitesimallyRigidTensegrity_iff_bar_and_exists_pos_properStress
    (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig isUnitEdgeSign_k4WitnessSign).mpr
    ⟨isInfinitesimallyRigid_top_k4WitnessConfig,
      k4WitnessStress, k4WitnessStress_mem_tensegrityProperStressCone, k4WitnessStress_pos⟩

/-- The planar `K_4` tensegrity `(K_4, k4WitnessConfig, k4WitnessSign)` is statically rigid. -/
theorem isStaticallyRigidTensegrity_top_k4WitnessConfig :
    IsStaticallyRigidTensegrity (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig k4WitnessSign :=
  (isInfinitesimallyRigidTensegrity_iff_isStaticallyRigidTensegrity
    (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig k4WitnessSign).mp
    isInfinitesimallyRigidTensegrity_top_k4WitnessConfig

/-- `k4WitnessConfig` lies in the interior of the tensegrity infinitesimal-rigidity locus for
`(K_4, k4WitnessSign)`. -/
theorem k4WitnessConfig_mem_interior_isInfinitesimallyRigidTensegrity :
    k4WitnessConfig ∈ interior
      {p : Fin 4 → EuclideanSpace ℝ (Fin 2) |
        IsInfinitesimallyRigidTensegrity (⊤ : SimpleGraph (Fin 4)) p k4WitnessSign} := by
  rw [(isOpen_isInfinitesimallyRigidTensegrity_finTwo
    (⊤ : SimpleGraph (Fin 4)) isUnitEdgeSign_k4WitnessSign).interior_eq]
  exact isInfinitesimallyRigidTensegrity_top_k4WitnessConfig

/-- Replacing all cables of `(K_4, k4WitnessConfig)` by struts (`ε ≡ +1`) fails stretchedness
(radial expansion `u := k4WitnessConfig` strictly lengthens every edge), demonstrating sharpness
of the sign condition in the Roth--Whiteley theorem. -/
theorem not_isStretchedTensegrity_top_k4WitnessConfig_allStruts :
    ¬ IsStretchedTensegrity (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig (fun _ ↦ 1) := by
  intro hst
  have hmem : k4WitnessConfig ∈
      tensegrityFlexCone (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig (fun _ ↦ 1) := by
    rw [mem_tensegrityFlexCone_iff]
    intro i j _
    rw [one_mul]
    exact real_inner_self_nonneg
  have hker : k4WitnessConfig ∈
      LinearMap.ker (barRigidityMap (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig) := by
    rw [isStretchedTensegrity_iff] at hst
    rw [← SetLike.mem_coe, ← hst]
    exact hmem
  have hadj01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
  have h01 : barRigidityMap (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig k4WitnessConfig
      ⟨s(0, 1), hadj01⟩ = 0 := by
    rw [LinearMap.mem_ker] at hker
    exact congr_fun hker ⟨s(0, 1), hadj01⟩
  rw [barRigidityMap_apply_mk (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig k4WitnessConfig hadj01]
    at h01
  simp only [inner_self_eq_zero, sub_eq_zero, k4WitnessConfig_zero, k4WitnessConfig_one] at h01
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h01
  norm_num at hc

/-- Replacing all cables of `(K_4, k4WitnessConfig)` by struts (`ε ≡ +1`) fails tensegrity
infinitesimal rigidity. -/
theorem not_isInfinitesimallyRigidTensegrity_top_k4WitnessConfig_allStruts :
    ¬ IsInfinitesimallyRigidTensegrity (⊤ : SimpleGraph (Fin 4)) k4WitnessConfig (fun _ ↦ 1) :=
  fun h ↦ not_isStretchedTensegrity_top_k4WitnessConfig_allStruts
    (isInfinitesimallyRigidTensegrity_iff.mp h).1

/-- The $4$-cycle unit square `(C_4, unitSquareConfig)` admits no nonzero equilibrium self-stress:
`barEquilibriumStressSubmodule (SimpleGraph.cycleGraph 4) unitSquareConfig = ⊥`. -/
theorem barEquilibriumStressSubmodule_cycleGraph_four_unitSquareConfig_eq_bot :
    barEquilibriumStressSubmodule (SimpleGraph.cycleGraph 4) unitSquareConfig = ⊥ := by
  rw [eq_bot_iff]
  intro ω hω
  rw [mem_barEquilibriumStressSubmodule_iff] at hω
  have h0 := hω 0
  have h2 := hω 2
  have hadj01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have hadj03 : (SimpleGraph.cycleGraph 4).Adj 0 3 := by decide
  have hadj21 : (SimpleGraph.cycleGraph 4).Adj 2 1 := by decide
  have hadj23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
  have hc0 : ∀ x : (SimpleGraph.cycleGraph 4).neighborSet 0, x.1 = 1 ∨ x.1 = 3 := by
    rintro ⟨j, hj⟩
    change (SimpleGraph.cycleGraph 4).Adj 0 j at hj
    fin_cases j
    · exfalso; revert hj; decide
    · exact Or.inl rfl
    · exfalso; revert hj; decide
    · exact Or.inr rfl
  have hc2 : ∀ x : (SimpleGraph.cycleGraph 4).neighborSet 2, x.1 = 1 ∨ x.1 = 3 := by
    rintro ⟨j, hj⟩
    change (SimpleGraph.cycleGraph 4).Adj 2 j at hj
    fin_cases j
    · exfalso; revert hj; decide
    · exact Or.inl rfl
    · exfalso; revert hj; decide
    · exact Or.inr rfl
  have hs0 : ∑ j : (SimpleGraph.cycleGraph 4).neighborSet 0,
      ω ⟨s(0, j.1), j.2⟩ • (unitSquareConfig 0 - unitSquareConfig j.1) =
      ω ⟨s(0, 1), hadj01⟩ • (unitSquareConfig 0 - unitSquareConfig 1) +
        ω ⟨s(0, 3), hadj03⟩ • (unitSquareConfig 0 - unitSquareConfig 3) := by
    have huniv : (Finset.univ : Finset ((SimpleGraph.cycleGraph 4).neighborSet 0)) =
        {⟨1, hadj01⟩, ⟨3, hadj03⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      exact hc0 x
    rw [huniv, Finset.sum_pair fun h ↦ by
      have hval := Fin.ext_iff.mp (congrArg Subtype.val h)
      norm_num at hval]
  have hs2 : ∑ j : (SimpleGraph.cycleGraph 4).neighborSet 2,
      ω ⟨s(2, j.1), j.2⟩ • (unitSquareConfig 2 - unitSquareConfig j.1) =
      ω ⟨s(2, 1), hadj21⟩ • (unitSquareConfig 2 - unitSquareConfig 1) +
        ω ⟨s(2, 3), hadj23⟩ • (unitSquareConfig 2 - unitSquareConfig 3) := by
    have huniv : (Finset.univ : Finset ((SimpleGraph.cycleGraph 4).neighborSet 2)) =
        {⟨1, hadj21⟩, ⟨3, hadj23⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      exact hc2 x
    rw [huniv, Finset.sum_pair fun h ↦ by
      have hval := Fin.ext_iff.mp (congrArg Subtype.val h)
      norm_num at hval]
  rw [hs0] at h0
  rw [hs2] at h2
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
  have h20 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2
  have h21 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2
  have h00' : ω ⟨s(0, 1), hadj01⟩ = 0 := by simpa using h00
  have h01' : ω ⟨s(0, 3), hadj03⟩ = 0 := by simpa using h01
  have h20' : ω ⟨s(2, 3), hadj23⟩ = 0 := by simpa using h20
  have h21' : ω ⟨s(2, 1), hadj21⟩ = 0 := by simpa using h21
  ext ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  change (SimpleGraph.cycleGraph 4).Adj a b at hs
  rw [SimpleGraph.cycleGraph_adj'] at hs
  fin_cases a <;> fin_cases b
  all_goals try (exfalso; revert hs; decide)
  · exact h00'
  · exact h01'
  · exact (congrArg ω (Subtype.ext Sym2.eq_swap)).trans h00'
  · exact (congrArg ω (Subtype.ext Sym2.eq_swap)).trans h21'
  · exact h21'
  · exact h20'
  · exact (congrArg ω (Subtype.ext Sym2.eq_swap)).trans h01'
  · exact (congrArg ω (Subtype.ext Sym2.eq_swap)).trans h20'

/-- For every edge-sign assignment `ε : Sym2 (Fin 4) → ℝ`, the $4$-cycle unit square
`(C_4, unitSquareConfig, ε)` fails tensegrity infinitesimal rigidity. -/
theorem not_isInfinitesimallyRigidTensegrity_cycleGraph_four_unitSquareConfig
    (ε : Sym2 (Fin 4) → ℝ) :
    ¬ IsInfinitesimallyRigidTensegrity (SimpleGraph.cycleGraph 4) unitSquareConfig ε :=
  fun h ↦ not_isInfinitesimallyRigid_cycleGraph_four_unitSquareConfig
    (isInfinitesimallyRigidTensegrity_iff.mp h).2

/-- For every edge-sign assignment `ε : Sym2 (Fin 4) → ℝ`, the $4$-cycle unit square
`(C_4, unitSquareConfig, ε)` fails static rigidity. -/
theorem not_isStaticallyRigidTensegrity_cycleGraph_four_unitSquareConfig
    (ε : Sym2 (Fin 4) → ℝ) :
    ¬ IsStaticallyRigidTensegrity (SimpleGraph.cycleGraph 4) unitSquareConfig ε :=
  fun h ↦ not_isInfinitesimallyRigidTensegrity_cycleGraph_four_unitSquareConfig ε
    ((isInfinitesimallyRigidTensegrity_iff_isStaticallyRigidTensegrity
      (SimpleGraph.cycleGraph 4) unitSquareConfig ε).mpr h)

/-- Explicit equilibrium load `![(-1, -1), (-1, 1), (1, 1), (1, -1)]` on the planar unit square
that cannot be resolved by any edge stress on `C_4`. -/
noncomputable def unitSquareShearLoad : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[-1, -1], !₂[-1, 1], !₂[1, 1], !₂[1, -1]]

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.unitSquareShearLoad`. -/
theorem unitSquareShearLoad_def :
    unitSquareShearLoad = ![!₂[-1, -1], !₂[-1, 1], !₂[1, 1], !₂[1, -1]] := by rfl

/-- `PaperLib.EuclideanGeometry.unitSquareShearLoad` is an equilibrium load for
`unitSquareConfig`. -/
theorem isEquilibriumLoad_unitSquareShearLoad :
    IsEquilibriumLoad unitSquareConfig unitSquareShearLoad := by
  rw [isEquilibriumLoad_iff]
  refine ⟨?_, ?_⟩
  · ext k
    fin_cases k <;> simp [unitSquareShearLoad_def, Fin.sum_univ_four]
  · simp [unitSquareShearLoad_def, Fin.sum_univ_four, PiLp.inner_apply, Fin.sum_univ_two]

/-- No edge stress `ω` (with any sign assignment `ε`) resolves `unitSquareShearLoad` on
`(C_4, unitSquareConfig)`. -/
theorem not_resolvesLoad_unitSquareShearLoad (ε : Sym2 (Fin 4) → ℝ)
    (ω : (SimpleGraph.cycleGraph 4).edgeSet → ℝ) :
    ¬ ResolvesLoad (SimpleGraph.cycleGraph 4) unitSquareConfig ε ω unitSquareShearLoad := by
  intro hres
  have hpair := neg_sum_inner_eq_tensegrityPairing_of_resolvesLoad hres unitSquareShear
  have hker :
      barRigidityMap (SimpleGraph.cycleGraph 4) unitSquareConfig unitSquareShear = 0 := by
    ext ⟨s, hs⟩
    induction s using Sym2.ind with | _ i j =>
    rw [barRigidityMap_apply_mk (SimpleGraph.cycleGraph 4) unitSquareConfig unitSquareShear hs,
      Pi.zero_apply]
    change (SimpleGraph.cycleGraph 4).Adj i j at hs
    rw [SimpleGraph.cycleGraph_adj'] at hs
    fin_cases i <;> fin_cases j
    all_goals try (exfalso; revert hs; decide)
    all_goals simp [unitSquareShear_def, PiLp.inner_apply, Fin.sum_univ_two]
  have h0 :
      tensegrityPairing (SimpleGraph.cycleGraph 4) unitSquareConfig ε ω unitSquareShear = 0 := by
    simp [tensegrityPairing_def, hker]
  rw [h0] at hpair
  simp [unitSquareShearLoad_def, unitSquareShear_def, Fin.sum_univ_four, PiLp.inner_apply,
    Fin.sum_univ_two] at hpair

end PlanarWitnesses

end PaperLib.EuclideanGeometry
