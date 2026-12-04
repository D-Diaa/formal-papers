module

public import PaperLib.Dynamics.Algebraic.Expansive

import PaperLib.Dynamics.Topological.AbelianExtensionLifting
import PaperLib.Dynamics.Topological.FiniteShiftDensity
import PaperLib.Dynamics.Topological.LamCommutativity
import PaperLib.Dynamics.Topological.UnitaryLieSubgroups
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Separation.Regular

/-!
# Kitchens–Schmidt Periodic-Point Density Theorem

This module proves **Kitchens–Schmidt periodic-point density** (Kitchens–Schmidt 1989, Corollary
7.4) unconditionally under standard Lean axioms: for every $d \in \mathbb{N}$ and every compact
Hausdorff topological group $X$ equipped with a uniformly expansive continuous action of
$\mathbb{Z}^d$ by group automorphisms, the $\mathbb{Z}^d$-periodic points are dense in $X$.

## Main declarations

- `PaperLib.Dynamics.Topological.dense_periodicPts_zd_of_isUniformlyExpansive`:
  density of $\mathbb{Z}^d$-periodic points for every uniformly expansive continuous
  $\mathbb{Z}^d$-action by automorphisms on a compact Hausdorff topological group.

## Proof outline

1. **Peter–Weyl unitary embedding**: Using uniform expansivity and Peter–Weyl representative
   separation (`TauCeti.exists_isRepresentative_apply_ne`,
   `TauCeti.isRepresentative_iff_exists_isUnitary`), construct a continuous unitary representation
   $\rho : X \to_{\mathrm{t}}^* L \le \mathcal{U}(V)$ (with $V$ a finite-dimensional complex
   Hilbert space and $L = \rho(X)$) whose kernel lies in an expansivity neighborhood of $1$,
   yielding an injective continuous $\mathbb{Z}^d$-equivariant homomorphism
   $\Phi : X \to L^{\mathbb{Z}^d}$.
2. **Lie structure of $L$**: By Cartan's closed subgroup theorem in $\mathcal{U}(V)$
   (`PaperLib.Dynamics.Topological.exp_closedSubgroupLieSubmodule_mem_nhds_one`), the identity
   component $L^0 = \mathrm{connectedComponentOfOne}\, L$ is an open normal subgroup of $L$, so
   $F := L / L^0$ is finite and discrete.
3. **Abelianness of $L^0$ via Lam's theorem**: By compactness and the intersection of open normal
   subgroups, $\rho(X^0) = L^0$ where $X^0 = \mathrm{connectedComponentOfOne}\, X$. Since $X^0$
   is connected, compact, Hausdorff, $\mathbb{Z}^d$-invariant, and uniformly expansive, Lam's
   commutativity theorem (`PaperLib.Dynamics.Topological.mul_comm_of_isUniformlyExpansive`)
   implies $X^0$ is abelian, hence $L^0$ is abelian.
4. **Reduction to finite-alphabet shifts and abelian lifting**: Setting
   $A := \Phi^{-1}((L^0)^{\mathbb{Z}^d}) \trianglelefteq X$, $A$ is closed, normal,
   $\mathbb{Z}^d$-invariant, abelian, and uniformly expansive, while $X / A$ embeds
   $\mathbb{Z}^d$-equivariantly into the finite-alphabet shift $F^{\mathbb{Z}^d}$. Applying
   `dense_periodicPts_zd_of_subgroup_shiftSpace_finite` to $X / A$ and
   `dense_periodicPts_zd_of_quotient_abelian_expansive` to $A \trianglelefteq X$ completes the
   proof.

## References

- Bruce Kitchens and Klaus Schmidt, *Automorphisms of compact groups*, Ergodic Theory Dynam.
  Systems **9** (1989), 691–735, Corollary 7.4, DOI: `10.1017/S0143385700005290`.
- Ping-Fun Lam, *On expansive transformation groups*, Trans. Amer. Math. Soc. **150** (1970),
  131–138, Theorem 3.2, DOI: `10.1090/s0002-9947-1970-0263056-0`.
- Klaus Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, 1995, Chapter II, ISBN: `978-3-7643-5174-8`.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators InnerProductSpace Uniformity

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: Block-Diagonal Peter–Weyl Unitary Separation -/

section PeterWeylSep

private abbrev BlockSpace {k : ℕ} (n : Fin k → ℕ) : Type :=
  PiLp 2 (fun i : Fin k ↦ EuclideanSpace ℂ (Fin (n i)))

private noncomputable def piBlockDiagOp {k : ℕ} {n : Fin k → ℕ}
    (T : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    BlockSpace n →L[ℂ] BlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ T i (v.ofLp i)
      map_add' := fun u v ↦ by ext i; simp [map_add]
      map_smul' := fun c v ↦ by ext i; simp [map_smul] }

private lemma piBlockDiagOp_apply {k : ℕ} {n : Fin k → ℕ}
    (T : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)))
    (v : BlockSpace n) (i : Fin k) :
    (piBlockDiagOp T v).ofLp i = T i (v.ofLp i) := rfl

private lemma piBlockDiagOp_one {k : ℕ} {n : Fin k → ℕ} :
    piBlockDiagOp (k := k) (n := n) (fun _ ↦ 1) = 1 := by
  ext v i; simp [piBlockDiagOp_apply]

private lemma piBlockDiagOp_mul {k : ℕ} {n : Fin k → ℕ}
    (T S : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    piBlockDiagOp (fun i ↦ T i * S i) = piBlockDiagOp T * piBlockDiagOp S := by
  ext v i; rfl

private lemma piBlockDiagOp_star {k : ℕ} {n : Fin k → ℕ}
    (T : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    star (piBlockDiagOp T) = piBlockDiagOp (fun i ↦ star (T i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff (piBlockDiagOp (fun i ↦ star (T i)))
    (piBlockDiagOp T)).mpr fun u v ↦ ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [piBlockDiagOp_apply, ContinuousLinearMap.star_eq_adjoint]
  exact ContinuousLinearMap.adjoint_inner_left (T i) (v.ofLp i) (u.ofLp i)

private lemma piBlockDiagOp_mem_unitary {k : ℕ} {n : Fin k → ℕ}
    (T : ∀ i : Fin k, unitary (EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)))) :
    piBlockDiagOp (fun i ↦ (T i).1) ∈ unitary (BlockSpace n →L[ℂ] BlockSpace n) := by
  refine ⟨?_, ?_⟩
  · rw [piBlockDiagOp_star, ← piBlockDiagOp_mul]
    simpa only [show (fun i ↦ star (T i).1 * (T i).1) = fun _ ↦ 1 from funext fun i ↦ (T i).2.1]
      using piBlockDiagOp_one (k := k) (n := n)
  · rw [piBlockDiagOp_star, ← piBlockDiagOp_mul]
    simpa only [show (fun i ↦ (T i).1 * star (T i).1) = fun _ ↦ 1 from funext fun i ↦ (T i).2.2]
      using piBlockDiagOp_one (k := k) (n := n)

private lemma continuous_piBlockDiagOp {k : ℕ} {n : Fin k → ℕ} :
    Continuous (piBlockDiagOp (k := k) (n := n)) := by
  let L : (∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i))) →ₗ[ℂ]
      (BlockSpace n →L[ℂ] BlockSpace n) :=
    { toFun := piBlockDiagOp
      map_add' := fun _ _ ↦ by ext v i; rfl
      map_smul' := fun _ _ ↦ by ext v i; rfl }
  exact LinearMap.continuous_of_finiteDimensional L

private lemma exists_unitary_rep_ker_subset {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X] {V : Set X} (hV : V ∈ 𝓝 (1 : X)) :
    ∃ (k : ℕ) (n : Fin k → ℕ)
      (ρ : X →ₜ* unitary (BlockSpace n →L[ℂ] BlockSpace n)),
      ∀ y : X, ρ y = 1 → y ∈ V := by
  obtain ⟨U, hUV, hU_open, h1U⟩ := mem_nhds_iff.mp hV
  have hUc_comp : IsCompact (Uᶜ : Set X) := hU_open.isClosed_compl.isCompact
  have hchoose : ∀ x : (Uᶜ : Set X), ∃ (d : ℕ)
      (ρ : X →ₜ* unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))),
      ρ x.1 ≠ 1 := by
    intro x
    have hx : x.1 ≠ 1 := fun h1 ↦ x.2 (h1 ▸ h1U)
    obtain ⟨f, hf, hne⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ) x.1 1 hx
    obtain ⟨d, π, hπ, hunitary, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
    let ρ : X →ₜ* unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
      { toFun := fun y ↦ ⟨π y, hunitary.mem_unitary y⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b ↦ Subtype.ext (map_mul π a b)
        continuous_toFun := Continuous.subtype_mk hπ _ }
    refine ⟨d, ρ, fun hρ ↦ hne ?_⟩
    have hrep : π x.1 = π 1 := by
      have hval : π x.1 = 1 := congrArg Subtype.val hρ
      rw [hval, map_one]
    simp only [ContRepresentation.matrixCoeff_apply, hrep]
  let dOf : (Uᶜ : Set X) → ℕ := fun x ↦ (hchoose x).choose
  let ρOf : ∀ x : (Uᶜ : Set X),
      X →ₜ* unitary (EuclideanSpace ℂ (Fin (dOf x)) →L[ℂ] EuclideanSpace ℂ (Fin (dOf x))) :=
    fun x ↦ (hchoose x).choose_spec.choose
  have hρOf_ne : ∀ x : (Uᶜ : Set X), ρOf x x.1 ≠ 1 := fun x ↦ (hchoose x).choose_spec.choose_spec
  let W : (Uᶜ : Set X) → Set X := fun x ↦ {y : X | ρOf x y ≠ 1}
  have hW_open : ∀ x : (Uᶜ : Set X), IsOpen (W x) := fun x ↦ isOpen_ne.preimage (ρOf x).continuous
  have hcov : (Uᶜ : Set X) ⊆ ⋃ x : (Uᶜ : Set X), W x := fun y hy ↦
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hρOf_ne ⟨y, hy⟩⟩
  obtain ⟨s, hs_cov⟩ := hUc_comp.elim_finite_subcover W hW_open hcov
  let e : Fin s.card ≃ s := s.equivFin.symm
  let n : Fin s.card → ℕ := fun i ↦ dOf (e i).1
  let ρ : X →ₜ* unitary (BlockSpace n →L[ℂ] BlockSpace n) :=
    { toFun := fun y ↦
        ⟨piBlockDiagOp (fun i ↦ (ρOf (e i).1 y).1),
         piBlockDiagOp_mem_unitary (fun i ↦ ρOf (e i).1 y)⟩
      map_one' := Subtype.ext (by
        simpa only [map_one, Submonoid.coe_one] using piBlockDiagOp_one (k := s.card) (n := n))
      map_mul' := fun a b ↦ Subtype.ext (by
        simp only [map_mul, Submonoid.coe_mul, ← piBlockDiagOp_mul])
      continuous_toFun := Continuous.subtype_mk
        (continuous_piBlockDiagOp.comp
          (continuous_pi fun i ↦ continuous_subtype_val.comp (ρOf (e i).1).continuous)) _ }
  refine ⟨s.card, n, ρ, fun y hy1 ↦ hUV ?_⟩
  by_contra hyU
  have hy_cov := hs_cov hyU
  rw [Set.mem_iUnion₂] at hy_cov
  obtain ⟨x, hxs, hxy⟩ := hy_cov
  let i : Fin s.card := e.symm ⟨x, hxs⟩
  have hx_eq : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxs⟩)
  apply hxy
  apply Subtype.ext
  have hval : piBlockDiagOp (fun j ↦ (ρOf (e j).1 y).1) = 1 := congrArg Subtype.val hy1
  rw [← hx_eq]
  apply ContinuousLinearMap.ext
  intro v
  have hcoord := congrArg (fun T : BlockSpace n →L[ℂ] BlockSpace n ↦
    (T (WithLp.toLp 2 (Pi.single i v))).ofLp i) hval
  simpa [piBlockDiagOp_apply] using hcoord

end PeterWeylSep

/-! ### Section 2: Identity Component of Closed Unitary Subgroups and Compact Quotients -/

section ConnectedComponent

/-- By Cartan's closed subgroup theorem in $\mathcal{U}(V)$, the identity component of any closed
subgroup $L \le \mathcal{U}(V)$ is open in $L$. -/
private lemma isOpen_connectedComponentOfOne_unitary {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (L : Subgroup (unitary (V →L[ℂ] V)))
    (hL : IsClosed (L : Set (unitary (V →L[ℂ] V)))) :
    IsOpen (Subgroup.connectedComponentOfOne L : Set L) := by
  have hnhds := PaperLib.Dynamics.Topological.exp_closedSubgroupLieSubmodule_mem_nhds_one L hL
  have hsub : {u : L | ∃ A ∈ PaperLib.Dynamics.Topological.closedSubgroupLieSubmodule L hL,
      NormedSpace.exp A = (u.1 : V →L[ℂ] V)} ⊆ (Subgroup.connectedComponentOfOne L : Set L) := by
    rintro u ⟨A, hA, hAu⟩
    have hex : ∀ t : ℝ, ∃ w : L, (w.1 : V →L[ℂ] V) = NormedSpace.exp (t • A) := fun t ↦ by
      obtain ⟨w, hwL, hwt⟩ :=
        ((PaperLib.Dynamics.Topological.mem_closedSubgroupLieSubmodule_iff hL).mp hA).2 t
      exact ⟨⟨w, hwL⟩, hwt⟩
    let γ : ℝ → L := fun t ↦ (hex t).choose
    have hγ_val : ∀ t : ℝ, ((γ t).1 : V →L[ℂ] V) = NormedSpace.exp (t • A) := fun t ↦
      (hex t).choose_spec
    have hγ_cont : Continuous γ := by
      have hcomp : Continuous (fun t : ℝ ↦ ((γ t).1 : V →L[ℂ] V)) := by
        let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
        simp_rw [hγ_val]
        exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
      exact continuous_induced_rng.mpr (continuous_induced_rng.mpr hcomp)
    have hγ0 : γ 0 = 1 := Subtype.ext (Subtype.ext (by simp [hγ_val]))
    have hγ1 : γ 1 = u := Subtype.ext (Subtype.ext (by simp [hγ_val, hAu]))
    have hconn : IsConnected (Set.range γ) := isConnected_range hγ_cont
    have h1_mem : (1 : L) ∈ Set.range γ := ⟨0, hγ0⟩
    have hu_mem : u ∈ Set.range γ := ⟨1, hγ1⟩
    exact hconn.isPreconnected.subset_connectedComponent h1_mem hu_mem
  exact Subgroup.isOpen_of_mem_nhds (Subgroup.connectedComponentOfOne L)
    (Filter.mem_of_superset hnhds hsub)

/-- For a continuous surjective homomorphism $\rho : X \to_{\mathrm{t}}^* L$ between compact
Hausdorff topological groups, $\rho(X^0) = L^0$. -/
private lemma map_connectedComponentOfOne_eq {X L : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [CompactSpace L] [T2Space L]
    (ρ : X →ₜ* L) (hsurj : Function.Surjective ρ) :
    (Subgroup.connectedComponentOfOne X).map ρ.toMonoidHom =
      Subgroup.connectedComponentOfOne L := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hconn : IsConnected (ρ '' (Subgroup.connectedComponentOfOne X : Set X)) :=
      isConnected_connectedComponent.image ρ ρ.continuous.continuousOn
    have h1 : (1 : L) ∈ ρ '' (Subgroup.connectedComponentOfOne X : Set X) :=
      ⟨1, mem_connectedComponent, map_one ρ⟩
    exact hconn.isPreconnected.subset_connectedComponent h1 ⟨x, hx, rfl⟩
  · intro y hy
    let C : OpenNormalSubgroup X → Set X := fun N ↦ ρ ⁻¹' {y} ∩ (N : Set X)
    have hC_closed : ∀ N : OpenNormalSubgroup X, IsClosed (C N) := fun N ↦
      (isClosed_singleton.preimage ρ.continuous).inter N.isClosed
    have hfin_inter : ∀ s : Finset (OpenNormalSubgroup X), (⋂ N ∈ s, C N).Nonempty := by
      intro s
      let Ns : Subgroup X := ⨅ N ∈ s, N.toSubgroup
      have hNs_open : IsOpen (Ns : Set X) := by
        have hcoe : (Ns : Set X) = ⋂ N ∈ s, (N : Set X) := by
          ext x
          simp only [Ns, Subgroup.coe_iInf, Set.mem_iInter]
          rfl
        rw [hcoe]
        exact s.finite_toSet.isOpen_biInter fun N _ ↦ N.isOpen
      have hNs_closed : IsClosed (Ns : Set X) := Ns.isClosed_of_isOpen hNs_open
      have hNs_fin : Ns.FiniteIndex := by
        have hopen_quot : DiscreteTopology (X ⧸ Ns) :=
          QuotientGroup.discreteTopology_iff.mpr hNs_open
        have _ : CompactSpace (X ⧸ Ns) := Quotient.compactSpace
        have _ : Finite (X ⧸ Ns) := finite_of_compact_of_discrete
        exact Subgroup.finiteIndex_of_finite_quotient
      let M : Subgroup L := Ns.map ρ.toMonoidHom
      have hM_closed : IsClosed (M : Set L) :=
        (hNs_closed.isCompact.image ρ.continuous).isClosed
      have hM_fin : M.FiniteIndex := by
        have _ : Finite (X ⧸ Ns) := Subgroup.finite_quotient_of_finiteIndex
        let qmap : X ⧸ Ns → L ⧸ M :=
          Quotient.lift (fun x ↦ QuotientGroup.mk (ρ x)) (by
            intro x₁ x₂ hrel
            change (QuotientGroup.leftRel Ns) x₁ x₂ at hrel
            rw [QuotientGroup.leftRel_apply] at hrel
            rw [QuotientGroup.eq]
            have : (ρ x₁)⁻¹ * ρ x₂ = ρ (x₁⁻¹ * x₂) := by rw [map_mul, map_inv]
            rw [this]
            exact ⟨x₁⁻¹ * x₂, hrel, rfl⟩)
        have hq_surj : Function.Surjective qmap := by
          intro q
          refine QuotientGroup.induction_on q fun l ↦ ?_
          obtain ⟨x, rfl⟩ := hsurj l
          exact ⟨QuotientGroup.mk x, rfl⟩
        have _ : Finite (L ⧸ M) := Finite.of_surjective qmap hq_surj
        exact Subgroup.finiteIndex_of_finite_quotient
      have hM_open : IsOpen (M : Set L) := M.isOpen_of_isClosed_of_finiteIndex hM_closed
      have hM_clopen : IsClopen (M : Set L) := ⟨hM_closed, hM_open⟩
      have hyM : y ∈ M := by
        have hy' : y ∈ connectedComponent (1 : L) := hy
        rw [connectedComponent_eq_iInter_isClopen (1 : L)] at hy'
        exact Set.mem_iInter.mp hy' ⟨(M : Set L), hM_clopen, M.one_mem⟩
      obtain ⟨x, hxNs, hxy⟩ := hyM
      refine ⟨x, Set.mem_iInter₂.mpr fun N hNs ↦ ⟨hxy, ?_⟩⟩
      exact (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hxNs N) hNs)
    have hne : (⋂ N : OpenNormalSubgroup X, C N).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcov : (Set.univ : Set X) ⊆ ⋃ N : OpenNormalSubgroup X, (C N)ᶜ := by
        intro x _
        rw [Set.mem_iUnion]
        by_contra hall
        push Not at hall
        have hx : x ∈ ⋂ N : OpenNormalSubgroup X, C N :=
          Set.mem_iInter.mpr fun N ↦ not_not.mp (hall N)
        rw [hempty] at hx
        exact hx
      obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun N ↦ (C N)ᶜ)
        (fun N ↦ (hC_closed N).isOpen_compl) hcov
      obtain ⟨x, hx⟩ := hfin_inter s
      have hxc := hs (Set.mem_univ x)
      rw [Set.mem_iUnion₂] at hxc
      obtain ⟨N, hNs, hN⟩ := hxc
      exact hN (Set.mem_iInter₂.mp hx N hNs)
    obtain ⟨x, hx⟩ := hne
    have hxy : ρ x = y := by
      have htop : OpenNormalSubgroup X :=
        { toSubgroup := ⊤, isOpen' := isOpen_univ }
      exact (Set.mem_iInter.mp hx htop).1
    have hx_conn : x ∈ Subgroup.connectedComponentOfOne X := by
      change x ∈ connectedComponent (1 : X)
      rw [connectedComponent_eq_iInter_isClopen (1 : X)]
      refine Set.mem_iInter.mpr fun ⟨W, hW_clopen, h1W⟩ ↦ ?_
      obtain ⟨N, hNW⟩ :=
        IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hW_clopen h1W
      exact hNW (Set.mem_iInter.mp hx N).2
    exact ⟨x, hx_conn, hxy⟩

end ConnectedComponent

/-! ### Section 3: Kitchens–Schmidt Periodic-Point Density Theorem -/

section MainTheorem

/-- If $\Psi : X \to^* F^{\mathbb{Z}^d}$ is a continuous $\mathbb{Z}^d$-equivariant homomorphism
from a compact Hausdorff group $X$ to a finite-alphabet shift with kernel $A = \ker \Psi$, then
the $\mathbb{Z}^d$-periodic points are dense in $X / A$. -/
private lemma dense_periodicPts_quotient_ker_shiftSpace
    (d : ℕ) (X F : Type*) [Group X] [TopologicalSpace X] [CompactSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [Group F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (Ψ : X →* Dynamics.ShiftSpace (Multiplicative (Fin d → ℤ)) F)
    (hΨ_cont : Continuous Ψ)
    (hΨ_eq : ∀ (g : Multiplicative (Fin d → ℤ)) (x : X), Ψ (g • x) = g • Ψ x)
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) (X ⧸ Ψ.ker)]
    (hQ_smul : ∀ (g : Multiplicative (Fin d → ℤ)) (x : X),
      g • (QuotientGroup.mk x : X ⧸ Ψ.ker) = QuotientGroup.mk (g • x)) :
    Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) (X ⧸ Ψ.ker)) := by
  let G := Multiplicative (Fin d → ℤ)
  let A : Subgroup X := Ψ.ker
  let Y : Subgroup (Dynamics.ShiftSpace G F) := Ψ.range
  have hY_closed : IsClosed (Y : Set (Dynamics.ShiftSpace G F)) := by
    have h1 : IsClosed (Ψ '' Set.univ) := (isCompact_univ.image hΨ_cont).isClosed
    rwa [Set.image_univ] at h1
  have hY_inv : ∀ (g : G) (y : Dynamics.ShiftSpace G F), y ∈ Y → g • y ∈ Y := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, hΨ_eq g x⟩
  have hY_dense := dense_periodicPts_zd_of_subgroup_shiftSpace_finite d F Y hY_closed hY_inv
  let toY : X ⧸ A →* Y :=
    QuotientGroup.lift A
      { toFun := fun x ↦ ⟨Ψ x, ⟨x, rfl⟩⟩
        map_one' := Subtype.ext (map_one Ψ)
        map_mul' := fun a b ↦ Subtype.ext (map_mul Ψ a b) }
      (fun x hx ↦ Subtype.ext hx)
  have htoY_cont : Continuous toY :=
    continuous_quot_lift _ (Continuous.subtype_mk hΨ_cont _)
  have htoY_inj : Function.Injective toY := by
    intro q₁ q₂
    refine QuotientGroup.induction_on q₁ fun x₁ ↦
      QuotientGroup.induction_on q₂ fun x₂ hq ↦ ?_
    rw [QuotientGroup.eq]
    change Ψ (x₁⁻¹ * x₂) = 1
    have hval : Ψ x₁ = Ψ x₂ := congrArg Subtype.val hq
    rw [map_mul, map_inv, hval, inv_mul_cancel]
  have htoY_surj : Function.Surjective toY := by
    rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨QuotientGroup.mk x, rfl⟩
  have htoY_val_eq : ∀ (g : G) (q : X ⧸ A), (toY (g • q)).1 = g • (toY q).1 := fun g q ↦
    QuotientGroup.induction_on q fun x ↦ by
      rw [hQ_smul g x]
      exact hΨ_eq g x
  have _ : CompactSpace (X ⧸ A) := Quotient.compactSpace
  let homeo : (X ⧸ A) ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toY ⟨htoY_inj, htoY_surj⟩)
      htoY_cont
  rw [dense_iff_inter_open] at hY_dense ⊢
  intro W hW ⟨q₀, hq₀⟩
  obtain ⟨y, hyW, hyP⟩ := hY_dense (homeo.symm ⁻¹' W) (hW.preimage homeo.symm.continuous)
    ⟨homeo q₀, by simpa using hq₀⟩
  refine ⟨homeo.symm y, hyW, ?_⟩
  have hy1_per : Dynamics.IsPeriodicPt G y.1 := by
    have hfin : (Set.range fun g : G ↦ (⟨g • y.1, hY_inv g y.1 y.2⟩ : Y)).Finite := hyP
    exact (hfin.image Subtype.val).subset fun _ ⟨g, hg⟩ ↦ ⟨_, ⟨g, rfl⟩, hg⟩
  obtain ⟨H, hH, hfix_val⟩ := Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup.mp hy1_per
  rw [Dynamics.mem_periodicPts, Dynamics.isPeriodicPt_iff_exists_finiteIndex_subgroup]
  refine ⟨H, hH, fun g hg ↦ htoY_inj (Subtype.ext ?_)⟩
  have hty : toY (homeo.symm y) = y := homeo.apply_symm_apply y
  exact (htoY_val_eq g (homeo.symm y)).trans
    ((congrArg (fun z : Y ↦ g • z.1) hty).trans
      ((hfix_val g hg).trans (congrArg Subtype.val hty).symm))

/-- Given a continuous unitary representation $\rho : X \to_{\mathrm{t}}^* \mathcal{U}(V)$ on a
finite-dimensional complex Hilbert space whose $\mathbb{Z}^d$-orbit separates points of $X$,
the $\mathbb{Z}^d$-periodic points are dense in $X$. -/
private lemma dense_periodicPts_zd_of_unitary_orbit_sep
    (d : ℕ) (X : Type*) [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : X →ₜ* unitary (V →L[ℂ] V))
    (hρ_sep : ∀ a b : X,
      (∀ g : Multiplicative (Fin d → ℤ), ρ (g • a) = ρ (g • b)) → a = b) :
    Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) X) := by
  let G := Multiplicative (Fin d → ℤ)
  let L : Subgroup (unitary (V →L[ℂ] V)) := ρ.toMonoidHom.range
  have hL_comp : IsCompact (L : Set (unitary (V →L[ℂ] V))) := by
    have h1 : IsCompact (ρ '' Set.univ) := isCompact_univ.image ρ.continuous
    rwa [Set.image_univ] at h1
  have hL_closed : IsClosed (L : Set (unitary (V →L[ℂ] V))) := hL_comp.isClosed
  have _ : CompactSpace L := isCompact_iff_compactSpace.mp hL_comp
  let ρL : X →ₜ* L :=
    { toFun := fun x ↦ ⟨ρ x, ⟨x, rfl⟩⟩
      map_one' := Subtype.ext (map_one ρ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ρ a b)
      continuous_toFun := Continuous.subtype_mk ρ.continuous _ }
  have hρL_surj : Function.Surjective ρL := by
    rintro ⟨_, ⟨x, rfl⟩⟩; exact ⟨x, rfl⟩
  let Φ : X →* Dynamics.ShiftSpace G L :=
    { toFun := fun x ↦ Dynamics.ShiftSpace.ofFun fun g ↦ ρL (g⁻¹ • x)
      map_one' := Dynamics.ShiftSpace.ext fun g ↦ by
        change ρL (g⁻¹ • (1 : X)) = 1
        rw [smul_one, map_one]
      map_mul' := fun a b ↦ Dynamics.ShiftSpace.ext fun g ↦ by
        change ρL (g⁻¹ • (a * b)) = ρL (g⁻¹ • a) * ρL (g⁻¹ • b)
        rw [smul_mul', map_mul] }
  have hΦ_cont : Continuous Φ :=
    Dynamics.ShiftSpace.continuous_iff.mpr fun g ↦ ρL.continuous.comp (continuous_const_smul g⁻¹)
  have hΦ_eq : ∀ (g : G) (x : X), Φ (g • x) = g • Φ x := fun g x ↦
    Dynamics.ShiftSpace.ext fun g' ↦ by
      change ρL (g'⁻¹ • (g • x)) = ρL ((g⁻¹ * g')⁻¹ • x)
      rw [← mul_smul, mul_inv_rev, inv_inv, mul_comm]
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    refine hρ_sep a b fun g ↦ ?_
    have hcoord := congrArg (fun z : Dynamics.ShiftSpace G L ↦ z g⁻¹) hab
    change ρL ((g⁻¹)⁻¹ • a) = ρL ((g⁻¹)⁻¹ • b) at hcoord
    rw [inv_inv] at hcoord
    exact congrArg Subtype.val hcoord
  let L0 : Subgroup L := Subgroup.connectedComponentOfOne L
  have hL0_open : IsOpen (L0 : Set L) := isOpen_connectedComponentOfOne_unitary L hL_closed
  have hL0_closed : IsClosed (L0 : Set L) := isClosed_connectedComponent
  have hL0_norm : L0.Normal := by
    constructor
    intro a ha l
    let conjL : L → L := fun z ↦ l * z * l⁻¹
    have hconj_cont : Continuous conjL := (continuous_const.mul continuous_id).mul continuous_const
    have hconn : IsConnected (conjL '' (L0 : Set L)) :=
      isConnected_connectedComponent.image conjL hconj_cont.continuousOn
    have h1 : (1 : L) ∈ conjL '' (L0 : Set L) :=
      ⟨1, mem_connectedComponent, by change l * 1 * l⁻¹ = 1; rw [mul_one, mul_inv_cancel]⟩
    exact hconn.isPreconnected.subset_connectedComponent h1 ⟨a, ha, rfl⟩
  have _ : DiscreteTopology (L ⧸ L0) := QuotientGroup.discreteTopology_iff.mpr hL0_open
  have _ : CompactSpace (L ⧸ L0) := Quotient.compactSpace
  have _ : Finite (L ⧸ L0) := finite_of_compact_of_discrete
  let X0 : Subgroup X := Subgroup.connectedComponentOfOne X
  have hX0_closed : IsClosed (X0 : Set X) := isClosed_connectedComponent
  have _ : CompactSpace X0 := isCompact_iff_compactSpace.mp hX0_closed.isCompact
  have _ : ConnectedSpace X0 := Subtype.connectedSpace isConnected_connectedComponent
  have hX0_inv : ∀ (g : G) (x : X), x ∈ X0 → g • x ∈ X0 := by
    intro g x hx
    have hconn : IsConnected ((fun z : X ↦ g • z) '' (X0 : Set X)) :=
      isConnected_connectedComponent.image (fun z : X ↦ g • z)
        (continuous_const_smul g).continuousOn
    have h1 : (1 : X) ∈ (fun z : X ↦ g • z) '' (X0 : Set X) :=
      ⟨1, mem_connectedComponent, smul_one g⟩
    exact hconn.isPreconnected.subset_connectedComponent h1 ⟨x, hx, rfl⟩
  let _ : MulDistribMulAction G X0 :=
    { smul := fun g x ↦ ⟨g • x.1, hX0_inv g x.1 x.2⟩
      one_smul := fun x ↦ Subtype.ext (one_smul G x.1)
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (mul_smul g₁ g₂ x.1)
      smul_one := fun g ↦ Subtype.ext (smul_one g)
      smul_mul := fun g x y ↦ Subtype.ext (smul_mul' g x.1 y.1) }
  have _ : ContinuousConstSMul G X0 :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtype_val) _⟩
  have hX0_exp : Dynamics.IsUniformlyExpansive G X0 :=
    hexp.subtype (fun _ _ ↦ rfl)
  have hX0_comm : ∀ a b : X0, a * b = b * a :=
    PaperLib.Dynamics.Topological.mul_comm_of_isUniformlyExpansive G X0 hX0_exp
  have hL0_eq : X0.map ρL.toMonoidHom = L0 := map_connectedComponentOfOne_eq ρL hρL_surj
  have hL0_comm : ∀ a b : L0, a * b = b * a := by
    intro a b
    have ha : a.1 ∈ X0.map ρL.toMonoidHom := hL0_eq.symm ▸ a.2
    have hb : b.1 ∈ X0.map ρL.toMonoidHom := hL0_eq.symm ▸ b.2
    obtain ⟨x, hx, hxa⟩ := ha
    obtain ⟨y, hy, hyb⟩ := hb
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← hxa, ← hyb, ← map_mul, ← map_mul]
    have hxy : x * y = y * x := congrArg Subtype.val (hX0_comm ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hxy]
  let qL : L →* L ⧸ L0 := QuotientGroup.mk' L0
  let Ψ : X →* Dynamics.ShiftSpace G (L ⧸ L0) :=
    { toFun := fun x ↦ Dynamics.ShiftSpace.ofFun fun g ↦ qL (Φ x g)
      map_one' := Dynamics.ShiftSpace.ext fun g ↦ by
        change qL (Φ 1 g) = 1
        rw [map_one]
        exact map_one qL
      map_mul' := fun a b ↦ Dynamics.ShiftSpace.ext fun g ↦ by
        change qL (Φ (a * b) g) = qL (Φ a g) * qL (Φ b g)
        rw [map_mul]
        exact map_mul qL (Φ a g) (Φ b g) }
  have hΨ_cont : Continuous Ψ :=
    Dynamics.ShiftSpace.continuous_iff.mpr fun g ↦
      continuous_quot_mk.comp ((Dynamics.ShiftSpace.continuous_eval g).comp hΦ_cont)
  have hΨ_eq : ∀ (g : G) (x : X), Ψ (g • x) = g • Ψ x := fun g x ↦
    Dynamics.ShiftSpace.ext fun g' ↦ by
      change qL (Φ (g • x) g') = qL (Φ x (g⁻¹ * g'))
      rw [hΦ_eq g x]; rfl
  let A : Subgroup X := Ψ.ker
  have hA_norm : A.Normal := inferInstance
  have hA_closed : IsClosed (A : Set X) := isClosed_singleton.preimage hΨ_cont
  have hA_inv : ∀ (g : G) (x : X), x ∈ A → g • x ∈ A := by
    intro g x hx
    change Ψ (g • x) = 1
    rw [hΨ_eq, show Ψ x = 1 from hx, smul_one]
  have hA_comm : ∀ a b : A, a * b = b * a := by
    intro a b
    apply Subtype.ext
    apply hΦ_inj
    change Φ (a.1 * b.1) = Φ (b.1 * a.1)
    rw [map_mul, map_mul]
    refine Dynamics.ShiftSpace.ext fun g ↦ ?_
    have ha : Φ a.1 g ∈ L0 := by
      have h1 : qL (Φ a.1 g) = 1 :=
        congrArg (fun z : Dynamics.ShiftSpace G (L ⧸ L0) ↦ z g) a.2
      rw [← QuotientGroup.ker_mk' L0]
      exact h1
    have hb : Φ b.1 g ∈ L0 := by
      have h1 : qL (Φ b.1 g) = 1 :=
        congrArg (fun z : Dynamics.ShiftSpace G (L ⧸ L0) ↦ z g) b.2
      rw [← QuotientGroup.ker_mk' L0]
      exact h1
    exact congrArg Subtype.val (hL0_comm ⟨Φ a.1 g, ha⟩ ⟨Φ b.1 g, hb⟩)
  let _ : MulDistribMulAction G A :=
    { smul := fun g a ↦ ⟨g • a.1, hA_inv g a.1 a.2⟩
      one_smul := fun a ↦ Subtype.ext (one_smul G a.1)
      mul_smul := fun g₁ g₂ a ↦ Subtype.ext (mul_smul g₁ g₂ a.1)
      smul_one := fun g ↦ Subtype.ext (smul_one g)
      smul_mul := fun g a b ↦ Subtype.ext (smul_mul' g a.1 b.1) }
  have hA_exp : Dynamics.IsUniformlyExpansive G A :=
    hexp.subtype (fun _ _ ↦ rfl)
  let _ : MulDistribMulAction G (X ⧸ A) :=
    { smul := fun g ↦ QuotientGroup.map A A
        { toFun := fun x ↦ g • x, map_one' := smul_one g, map_mul' := smul_mul' g }
        (fun a ha ↦ hA_inv g a ha)
      one_smul := fun q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (one_smul G x)
      mul_smul := fun g₁ g₂ q ↦ QuotientGroup.induction_on q fun x ↦
        congrArg QuotientGroup.mk (mul_smul g₁ g₂ x)
      smul_one := fun g ↦ congrArg QuotientGroup.mk (smul_one g)
      smul_mul := fun g q₁ q₂ ↦ QuotientGroup.induction_on q₁ fun x₁ ↦
        QuotientGroup.induction_on q₂ fun x₂ ↦
          congrArg QuotientGroup.mk (smul_mul' g x₁ x₂) }
  have hQ_dense : Dense (Dynamics.periodicPts G (X ⧸ A)) :=
    dense_periodicPts_quotient_ker_shiftSpace d X (L ⧸ L0) Ψ hΨ_cont hΨ_eq (fun _ _ ↦ rfl)
  exact dense_periodicPts_zd_of_quotient_abelian_expansive d X A hA_closed hA_inv hA_comm
    hA_exp hQ_dense

/-- **Kitchens–Schmidt periodic-point density theorem** (Kitchens–Schmidt 1989, Corollary 7.4):
for every $d \in \mathbb{N}$ and every compact Hausdorff topological group $X$ equipped with a
uniformly expansive continuous action of $\mathbb{Z}^d$ by group automorphisms, the set of
$\mathbb{Z}^d$-periodic points is dense in $X$. -/
theorem dense_periodicPts_zd_of_isUniformlyExpansive
    (d : ℕ) (X : Type*) [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hexp : Dynamics.IsUniformlyExpansive (Multiplicative (Fin d → ℤ)) X) :
    Dense (Dynamics.periodicPts (Multiplicative (Fin d → ℤ)) X) := by
  obtain ⟨U, hU, hsep⟩ := hexp
  have hu : ‹UniformSpace X› = IsTopologicalGroup.rightUniformSpace X :=
    unique_uniformity_of_compact rfl rfl
  have hU_right : U ∈ @uniformity X (IsTopologicalGroup.rightUniformSpace X) := hu ▸ hU
  have hV_ex : ∃ V ∈ 𝓝 (1 : X), ∀ a b : X, b * a⁻¹ ∈ V → (a, b) ∈ U := by
    change U ∈ Filter.comap (fun p : X × X ↦ p.2 * p.1⁻¹) (𝓝 (1 : X)) at hU_right
    rw [Filter.mem_comap] at hU_right
    obtain ⟨V, hV, hVU⟩ := hU_right
    exact ⟨V, hV, fun a b hab ↦ hVU hab⟩
  obtain ⟨V, hV, hVU⟩ := hV_ex
  obtain ⟨k, n, ρ, hρ_ker⟩ := exists_unitary_rep_ker_subset hV
  have hρ_sep : ∀ a b : X,
      (∀ g : Multiplicative (Fin d → ℤ), ρ (g • a) = ρ (g • b)) → a = b := by
    intro a b hall
    refine hsep a b fun g ↦ hVU (g • a) (g • b) (hρ_ker ((g • b) * (g • a)⁻¹) ?_)
    rw [map_mul, map_inv, hall g, mul_inv_cancel]
  exact dense_periodicPts_zd_of_unitary_orbit_sep d X ⟨U, hU, hsep⟩
    (BlockSpace n) ρ hρ_sep

end MainTheorem

end PaperLib.Dynamics.Topological
