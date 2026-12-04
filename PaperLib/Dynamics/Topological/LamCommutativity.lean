module

public import PaperLib.Dynamics.Algebraic.Expansive

import PaperLib.Dynamics.Topological.UnitaryQuaternionReps
import TauCeti.RepresentationTheory.Compact.RepresentativeDensity
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lam's Commutativity Theorem for Uniformly Expansive Compact Groups

This module proves **Lam's commutativity theorem** (Lam 1970, Theorem 3.2) unconditionally under
standard Lean axioms: every connected compact Hausdorff topological group $X$ admitting a
uniformly expansive continuous action of a group $G$ by group automorphisms is abelian.

The proof combines four ingredients:
1. Finite-dimensional unitary representation separation via the Peter--Weyl representative
   separation theorem (`TauCeti.exists_isRepresentative_apply_ne`,
   `TauCeti.isRepresentative_iff_exists_isUnitary`).
2. Surjective section lifting for $\mathcal{U}(\mathbb{H}) \simeq \mathrm{SU}(2)$
   (`PaperLib.Dynamics.Topological.exists_hom_unitaryQuaternion_section_of_surjective`) combined
   with Zorn's lemma to construct a non-trivial continuous homomorphism
   $\varphi \colon \mathcal{U}(\mathbb{H}) \to X$ whenever $X$ is connected compact Hausdorff and
   non-abelian.
3. Uniform equicontinuity of all continuous unitary representations of $\mathcal{U}(\mathbb{H})$ on
   a fixed finite-dimensional complex Hilbert space
   (`PaperLib.Dynamics.Topological.exists_nhds_one_unitaryQuaternion_forall_hom_norm_sub_lt`).
4. Open-closedness of $\ker \varphi$ in the connected group $\mathcal{U}(\mathbb{H})$, forcing
   $\varphi$ to be trivial and yielding a contradiction.

## Main results

- `PaperLib.Dynamics.Topological.mul_comm_of_isUniformlyExpansive`

## References

- P.-F. Lam, *On expansive transformation groups*, Trans. Amer. Math. Soc. **150** (1970),
  131--138, Theorem 3.2, DOI: `10.1090/s0002-9947-1970-0263056-0`.
- K. H. Hofmann and S. A. Morris, *The Structure of Compact Groups*, 4th ed., de Gruyter Studies
  in Mathematics **25**, De Gruyter, 2020, Chapters 6 and 9, DOI: `10.1515/9783110695991`.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators ComplexConjugate InnerProductSpace Uniformity

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: Finite Block-Diagonal Unitary Operators -/

section BlockDiag

private abbrev BlockSpace {k : ℕ} (n : Fin k → ℕ) : Type :=
  PiLp 2 (fun i : Fin k ↦ EuclideanSpace ℂ (Fin (n i)))

private noncomputable def piBlockDiagOp {k : ℕ} {n : Fin k → ℕ}
    (T : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i))) :
    BlockSpace n →L[ℂ] BlockSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ T i (v.ofLp i)
      map_add' := fun u v ↦ by
        ext i; simp [map_add]
      map_smul' := fun c v ↦ by
        ext i; simp [map_smul] }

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
      map_add' := fun T S ↦ by ext v i; rfl
      map_smul' := fun c T ↦ by ext v i; rfl }
  exact LinearMap.continuous_of_finiteDimensional L

private lemma norm_sub_one_le_piBlockDiagOp {k : ℕ} {n : Fin k → ℕ}
    (T : ∀ i : Fin k, EuclideanSpace ℂ (Fin (n i)) →L[ℂ] EuclideanSpace ℂ (Fin (n i)))
    (i : Fin k) :
    ‖T i - 1‖ ≤ ‖piBlockDiagOp T - 1‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let w : BlockSpace n := WithLp.toLp 2 (Pi.single i v)
  have hw_norm : ‖w‖ = ‖v‖ := by
    have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hcongr : ∀ j : Fin k, ‖w.ofLp j‖ ^ 2 = if j = i then ‖v‖ ^ 2 else 0 := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [w]
        · simp [w, hj]
      simp [hcongr]
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hcoord : ‖(T i - 1) v‖ ≤ ‖(piBlockDiagOp T - 1) w‖ := by
    have h1 : ((piBlockDiagOp T - 1) w).ofLp i = (T i - 1) v := by
      simp [w, piBlockDiagOp_apply]
    rw [← h1]
    exact PiLp.norm_apply_le ((piBlockDiagOp T - 1) w) i
  calc ‖(T i - 1) v‖
      ≤ ‖(piBlockDiagOp T - 1) w‖ := hcoord
    _ ≤ ‖piBlockDiagOp T - 1‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ w
    _ = ‖piBlockDiagOp T - 1‖ * ‖v‖ := by rw [hw_norm]

end BlockDiag

/-! ### Section 2: Peter--Weyl Separation of Points and Identity Neighborhoods -/

section PeterWeylSep

private lemma exists_unitary_rep_ne_one_of_ne_one {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X] {x : X} (hx : x ≠ 1) :
    ∃ (n : ℕ)
      (ρ : X →ₜ* unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))),
      ρ x ≠ 1 := by
  obtain ⟨f, hf, hne⟩ := TauCeti.exists_isRepresentative_apply_ne (𝕜 := ℂ) x 1 hx
  obtain ⟨n, π, hπ, hunitary, v, w, rfl⟩ := TauCeti.isRepresentative_iff_exists_isUnitary.mp hf
  let ρ : X →ₜ* unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    { toFun := fun y ↦ ⟨π y, hunitary.mem_unitary y⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b ↦ Subtype.ext (map_mul π a b)
      continuous_toFun := Continuous.subtype_mk hπ _ }
  refine ⟨n, ρ, fun hρ ↦ hne ?_⟩
  have hrep : π x = π 1 := by
    have hval : π x = 1 := congrArg Subtype.val hρ
    rw [hval, map_one]
  simp only [ContRepresentation.matrixCoeff_apply, hrep]

private lemma exists_unitary_rep_sep_nhds_one {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X] {V : Set X} (hV : V ∈ 𝓝 (1 : X)) :
    ∃ (k : ℕ) (n : Fin k → ℕ)
      (ρ : X →ₜ* unitary (BlockSpace n →L[ℂ] BlockSpace n))
      (ε : ℝ), 0 < ε ∧ ∀ y : X, ‖(ρ y : BlockSpace n →L[ℂ] BlockSpace n) - 1‖ < ε → y ∈ V := by
  obtain ⟨U, hUV, hU_open, h1U⟩ := mem_nhds_iff.mp hV
  have hUc_comp : IsCompact (Uᶜ : Set X) := hU_open.isClosed_compl.isCompact
  by_cases hne : (Uᶜ : Set X).Nonempty
  · let Uc : Set X := Uᶜ
    have hchoose : ∀ x : Uc, ∃ (d : ℕ)
        (ρ : X →ₜ* unitary (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))),
        ρ x.1 ≠ 1 := fun x ↦
      exists_unitary_rep_ne_one_of_ne_one fun hx1 ↦ x.2 (hx1 ▸ h1U)
    let dOf : Uc → ℕ := fun x ↦ Classical.choose (hchoose x)
    let ρOf : ∀ x : Uc,
        X →ₜ* unitary (EuclideanSpace ℂ (Fin (dOf x)) →L[ℂ] EuclideanSpace ℂ (Fin (dOf x))) :=
      fun x ↦ Classical.choose (Classical.choose_spec (hchoose x))
    have hρOf_ne : ∀ x : Uc, ρOf x x.1 ≠ 1 := fun x ↦
      Classical.choose_spec (Classical.choose_spec (hchoose x))
    let W : Uc → Set X := fun x ↦ {y : X | ρOf x y ≠ 1}
    have hW_open : ∀ x : Uc, IsOpen (W x) := fun x ↦
      isOpen_ne.preimage (ρOf x).continuous
    have hcov : Uc ⊆ ⋃ x : Uc, W x := fun y hy ↦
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
    have hf_cont : Continuous (fun y : X ↦ ‖(ρ y : BlockSpace n →L[ℂ] BlockSpace n) - 1‖) :=
      ((continuous_subtype_val.comp ρ.continuous).sub continuous_const).norm
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hUc_comp.exists_isMinOn hne hf_cont.continuousOn
    have hpos : 0 < ‖(ρ y₀ : BlockSpace n →L[ℂ] BlockSpace n) - 1‖ := by
      have hy₀_cov := hs_cov hy₀_mem
      rw [Set.mem_iUnion₂] at hy₀_cov
      obtain ⟨x, hxs, hxy₀⟩ := hy₀_cov
      let i : Fin s.card := e.symm ⟨x, hxs⟩
      have hx_eq : (e i).1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxs⟩)
      have hne_op : ((ρOf (e i).1 y₀).1 : _) ≠ 1 := by
        intro heq
        apply hxy₀
        have h1 : ρOf (e i).1 y₀ = 1 := Subtype.ext heq
        rw [hx_eq] at h1
        exact h1
      have hpos_i : 0 < ‖((ρOf (e i).1 y₀).1 : _) - 1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hne_op)
      exact hpos_i.trans_le (norm_sub_one_le_piBlockDiagOp (fun j ↦ (ρOf (e j).1 y₀).1) i)
    refine ⟨s.card, n, ρ, ‖(ρ y₀ : BlockSpace n →L[ℂ] BlockSpace n) - 1‖, hpos, fun y hy ↦ ?_⟩
    apply hUV
    by_contra hyU
    have hle : ‖(ρ y₀ : BlockSpace n →L[ℂ] BlockSpace n) - 1‖ ≤
        ‖(ρ y : BlockSpace n →L[ℂ] BlockSpace n) - 1‖ := hy₀_min hyU
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    let n : Fin 0 → ℕ := Fin.elim0
    let ρ : X →ₜ* unitary (BlockSpace n →L[ℂ] BlockSpace n) :=
      { toFun := fun _ ↦ 1
        map_one' := rfl
        map_mul' := fun _ _ ↦ (mul_one 1).symm
        continuous_toFun := continuous_const }
    refine ⟨0, n, ρ, 1, zero_lt_one, fun y _ ↦ hUV ?_⟩
    by_contra hyU
    have : y ∈ (∅ : Set X) := hne ▸ hyU
    exact this

end PeterWeylSep

/-! ### Section 3: Zorn Lifting of $\mathcal{U}(\mathbb{H}) \to X$ for Non-Abelian $X$ -/

section ZornLifting

private noncomputable def quatToOpLinear :
    Quaternion ℝ →ₗ[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  { toFun := quatToOp
    map_add' := quatToOp_add
    map_smul' := quatToOp_smul }

private noncomputable def opToQuatLinear :
    (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗ[ℝ] Quaternion ℝ :=
  (quatToOpLinear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr quatToOp_injective)).choose

/-- Extract the quaternion $q$ back from `quatToOp q` via a linear left inverse. -/
private noncomputable def opToQuat
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) : Quaternion ℝ :=
  opToQuatLinear T

private lemma opToQuat_quatToOp (q : Quaternion ℝ) : opToQuat (quatToOp q) = q := by
  have h := (quatToOpLinear.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr quatToOp_injective)).choose_spec
  exact LinearMap.congr_fun h q

private lemma continuous_opToQuat : Continuous opToQuat := by
  have _ : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    FiniteDimensional.trans ℝ ℂ _
  exact LinearMap.continuous_of_finiteDimensional opToQuatLinear

/-- Closed-graph continuity criterion for a map from a topological space to a compact Hausdorff
space. -/
private lemma continuous_of_isClosed_graph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [CompactSpace β] {f : α → β}
    (hgr : IsClosed {p : α × β | f p.1 = p.2}) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro K hK
  have heq : f ⁻¹' K = Prod.fst '' ({p : α × β | f p.1 = p.2} ∩ (Set.univ ×ˢ K)) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, true_and]
    constructor
    · intro ha; exact ⟨(a, f a), ⟨rfl, ha⟩, rfl⟩
    · rintro ⟨⟨a', b⟩, ⟨hab, hbK⟩, rfl⟩; exact hab ▸ hbK
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (hgr.inter (isClosed_univ.prod hK))

private structure LiftData {X : Type*} [Group X] [TopologicalSpace X]
    (K₀ : Subgroup X) [K₀.Normal] (φ₀ : unitary (Quaternion ℝ) →ₜ* X ⧸ K₀) where
  N : Subgroup X
  hN_closed : IsClosed (N : Set X)
  hN_normal : N.Normal
  hN_le : N ≤ K₀
  φ : unitary (Quaternion ℝ) →ₜ* X ⧸ N
  hcompat : ∀ (q : unitary (Quaternion ℝ)) (x : X),
    (x : X ⧸ N) = φ q → (x : X ⧸ K₀) = φ₀ q

private instance {X : Type*} [Group X] [TopologicalSpace X]
    {K₀ : Subgroup X} [K₀.Normal] {φ₀ : unitary (Quaternion ℝ) →ₜ* X ⧸ K₀}
    (a : LiftData K₀ φ₀) : a.N.Normal := a.hN_normal

private instance compactSpace_unitary_quaternion : CompactSpace (unitary (Quaternion ℝ)) := by
  have hcl : IsClosed (unitary (Quaternion ℝ) : Set (Quaternion ℝ)) :=
    (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  have hsub :
      (unitary (Quaternion ℝ) : Set (Quaternion ℝ)) ⊆ Metric.closedBall (0 : Quaternion ℝ) 1 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    have hns : Quaternion.normSq q = 1 := by
      have h := hq.2
      rw [Quaternion.self_mul_star] at h
      simpa using congrArg QuaternionAlgebra.re h
    have h2 := Quaternion.normSq_eq_norm_mul_self q
    rw [hns] at h2
    nlinarith [norm_nonneg q]
  exact isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : Quaternion ℝ) 1).of_isClosed_subset hcl hsub)

private abbrev ProdHilbert (V₁ V₂ : Type*) := WithLp 2 (V₁ × V₂)

private noncomputable def prodBlockOp {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (A : V₁ →L[ℂ] V₁) (B : V₂ →L[ℂ] V₂) :
    ProdHilbert V₁ V₂ →L[ℂ] ProdHilbert V₁ V₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (A v.ofLp.1, B v.ofLp.2)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (map_add A _ _) (map_add B _ _)
      map_smul' := fun c v ↦ by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (map_smul A _ _) (map_smul B _ _) }

private lemma prodBlockOp_one {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂] :
    prodBlockOp (1 : V₁ →L[ℂ] V₁) (1 : V₂ →L[ℂ] V₂) = 1 := by
  ext v; rfl

private lemma prodBlockOp_mul {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (A₁ A₂ : V₁ →L[ℂ] V₁) (B₁ B₂ : V₂ →L[ℂ] V₂) :
    prodBlockOp (A₁ * A₂) (B₁ * B₂) = prodBlockOp A₁ B₁ * prodBlockOp A₂ B₂ := by
  ext v; rfl

private lemma prodBlockOp_star {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂] [FiniteDimensional ℂ V₂]
    (A : V₁ →L[ℂ] V₁) (B : V₂ →L[ℂ] V₂) :
    star (prodBlockOp A B) = prodBlockOp (star A) (star B) := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℂ (A u.ofLp.1) v.ofLp.1 + inner ℂ (B u.ofLp.2) v.ofLp.2 =
    inner ℂ u.ofLp.1 (star A v.ofLp.1) + inner ℂ u.ofLp.2 (star B v.ofLp.2)
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]

private lemma prodBlockOp_mem_unitary {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂] [FiniteDimensional ℂ V₂]
    (A : unitary (V₁ →L[ℂ] V₁)) (B : unitary (V₂ →L[ℂ] V₂)) :
    prodBlockOp A.1 B.1 ∈ unitary (ProdHilbert V₁ V₂ →L[ℂ] ProdHilbert V₁ V₂) :=
  ⟨by rw [prodBlockOp_star, ← prodBlockOp_mul, A.2.1, B.2.1, prodBlockOp_one],
   by rw [prodBlockOp_star, ← prodBlockOp_mul, A.2.2, B.2.2, prodBlockOp_one]⟩

private lemma continuous_prodBlockOp {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂] :
    Continuous (fun p : (V₁ →L[ℂ] V₁) × (V₂ →L[ℂ] V₂) ↦ prodBlockOp p.1 p.2) := by
  let L : ((V₁ →L[ℂ] V₁) × (V₂ →L[ℂ] V₂)) →ₗ[ℂ] (ProdHilbert V₁ V₂ →L[ℂ] ProdHilbert V₁ V₂) :=
    { toFun := fun p ↦ prodBlockOp p.1 p.2
      map_add' := fun p q ↦ by ext v; rfl
      map_smul' := fun c p ↦ by ext v; rfl }
  exact LinearMap.continuous_of_finiteDimensional L

private noncomputable def topLeftOp {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (T : ProdHilbert V₁ V₂ →L[ℂ] ProdHilbert V₁ V₂) : V₁ →L[ℂ] V₁ :=
  let proj0 : ProdHilbert V₁ V₂ →L[ℂ] V₁ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v.ofLp.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let incl0 : V₁ →L[ℂ] ProdHilbert V₁ V₂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (v, (0 : V₂))
        map_add' := fun u v ↦ by
          apply WithLp.ofLp_injective 2; exact Prod.ext rfl (add_zero 0).symm
        map_smul' := fun c v ↦ by
          apply WithLp.ofLp_injective 2; exact Prod.ext rfl (smul_zero c).symm }
  proj0.comp (T.comp incl0)

private lemma topLeftOp_prodBlockOp {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (A : V₁ →L[ℂ] V₁) (B : V₂ →L[ℂ] V₂) :
    topLeftOp (prodBlockOp A B) = A := by
  ext v; rfl

private lemma topLeftOp_one {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂] :
    topLeftOp (1 : ProdHilbert V₁ V₂ →L[ℂ] ProdHilbert V₁ V₂) = 1 := by
  ext v; rfl

private lemma continuous_topLeftOp {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂] :
    Continuous (topLeftOp (V₁ := V₁) (V₂ := V₂)) := by
  let L : (ProdHilbert V₁ V₂ →L[ℂ] ProdHilbert V₁ V₂) →ₗ[ℂ] (V₁ →L[ℂ] V₁) :=
    { toFun := topLeftOp
      map_add' := fun T₁ T₂ ↦ by ext v; rfl
      map_smul' := fun c T ↦ by ext v; rfl }
  exact LinearMap.continuous_of_finiteDimensional L

private lemma quatToOp_mem_unitary (q : unitary (Quaternion ℝ)) :
    quatToOp q.1 ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ⟨by rw [← quatToOp_star, ← quatToOp_mul, q.2.1, quatToOp_one],
   by rw [← quatToOp_star, ← quatToOp_mul, q.2.2, quatToOp_one]⟩

private lemma continuous_quatToOp : Continuous quatToOp := by
  let Lq : Quaternion ℝ →ₗ[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := quatToOp, map_add' := quatToOp_add, map_smul' := quatToOp_smul }
  exact LinearMap.continuous_of_finiteDimensional Lq

private lemma exists_section_of_proj_unitary {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]
    (E : Subgroup (unitary (W →L[ℂ] W)))
    (hE : IsClosed (E : Set (unitary (W →L[ℂ] W))))
    (f : (W →L[ℂ] W) → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
    (hf : Continuous f)
    (hmem : ∀ e : E, ∃ q : unitary (Quaternion ℝ), f e.1.1 = quatToOp q.1)
    (hsurj : ∀ q : unitary (Quaternion ℝ), ∃ e : E, f e.1.1 = quatToOp q.1)
    (hone : f (1 : E).1.1 = 1)
    (hmul : ∀ e₁ e₂ : E, f (e₁ * e₂).1.1 = f e₁.1.1 * f e₂.1.1) :
    ∃ s : unitary (Quaternion ℝ) →ₜ* unitary (W →L[ℂ] W),
      ∀ q : unitary (Quaternion ℝ), s q ∈ E ∧ f (s q).1 = quatToOp q.1 := by
  have hπ_mem : ∀ e : E, opToQuat (f e.1.1) ∈ unitary (Quaternion ℝ) := by
    intro e
    obtain ⟨q, hq⟩ := hmem e
    rw [hq, opToQuat_quatToOp]
    exact q.2
  let π : E →ₜ* unitary (Quaternion ℝ) :=
    { toFun := fun e ↦ ⟨opToQuat (f e.1.1), hπ_mem e⟩
      map_one' := Subtype.ext (by
        change opToQuat (f (1 : E).1.1) = 1
        rw [hone, ← quatToOp_one, opToQuat_quatToOp])
      map_mul' := fun e₁ e₂ ↦ Subtype.ext (by
        obtain ⟨q₁, hq₁⟩ := hmem e₁
        obtain ⟨q₂, hq₂⟩ := hmem e₂
        change opToQuat (f (e₁ * e₂).1.1) = opToQuat (f e₁.1.1) * opToQuat (f e₂.1.1)
        rw [hmul, hq₁, hq₂, ← quatToOp_mul, opToQuat_quatToOp,
          opToQuat_quatToOp, opToQuat_quatToOp])
      continuous_toFun := Continuous.subtype_mk
        (continuous_opToQuat.comp (hf.comp
          (continuous_subtype_val.comp continuous_subtype_val))) _ }
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨e, he⟩ := hsurj q
    refine ⟨e, Subtype.ext ?_⟩
    change opToQuat (f e.1.1) = q.1
    rw [he, opToQuat_quatToOp]
  obtain ⟨s, hs⟩ := exists_hom_unitaryQuaternion_section_of_surjective E hE π hπ_surj
  refine ⟨{ toFun := fun q ↦ (s q).1
            map_one' := (congrArg Subtype.val s.map_one).trans (Subgroup.coe_one E)
            map_mul' := fun p q ↦
              (congrArg Subtype.val (s.map_mul p q)).trans (Subgroup.coe_mul E (s p) (s q))
            continuous_toFun := continuous_subtype_val.comp s.continuous }, fun q ↦ ?_⟩
  refine ⟨(s q).2, ?_⟩
  obtain ⟨q', hq'⟩ := hmem (s q)
  have hπsq : π (s q) = q' := by
    apply Subtype.ext
    change opToQuat (f (s q).1.1) = q'.1
    rw [hq', opToQuat_quatToOp]
  have hqq' : q' = q := hπsq.symm.trans (hs q)
  change f (s q).1.1 = quatToOp q.1
  rw [hq', hqq']

private lemma liftData_section_of_rep {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X]
    {K₀ : Subgroup X} [K₀.Normal] {φ₀ : unitary (Quaternion ℝ) →ₜ* X ⧸ K₀}
    (m : LiftData K₀ φ₀) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (τ : X →ₜ* unitary (V →L[ℂ] V)) :
    ∃ s : unitary (Quaternion ℝ) →ₜ*
        unitary (ProdHilbert (EuclideanSpace ℂ (Fin 2)) V →L[ℂ]
          ProdHilbert (EuclideanSpace ℂ (Fin 2)) V),
      ∀ q : unitary (Quaternion ℝ),
        ∃ x : X, (x : X ⧸ m.N) = m.φ q ∧
          prodBlockOp (quatToOp q.1) (τ x).1 = (s q).1 := by
  have _ : m.N.Normal := m.hN_normal
  have _ : T1Space (X ⧸ m.N) := QuotientGroup.t1Space_iff.mpr m.hN_closed
  have _ : T2Space (X ⧸ m.N) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  let ι : unitary (Quaternion ℝ) × X →ₜ*
      unitary (ProdHilbert (EuclideanSpace ℂ (Fin 2)) V →L[ℂ]
        ProdHilbert (EuclideanSpace ℂ (Fin 2)) V) :=
    { toFun := fun p ↦
        ⟨prodBlockOp (quatToOp p.1.1) (τ p.2).1,
          prodBlockOp_mem_unitary ⟨quatToOp p.1.1, quatToOp_mem_unitary p.1⟩ (τ p.2)⟩
      map_one' := Subtype.ext (by
        change prodBlockOp (quatToOp 1) (τ 1).1 = 1
        rw [quatToOp_one, map_one, Submonoid.coe_one, prodBlockOp_one])
      map_mul' := fun p q ↦ Subtype.ext (by
        change prodBlockOp (quatToOp (p.1.1 * q.1.1)) (τ (p.2 * q.2)).1 =
          prodBlockOp (quatToOp p.1.1) (τ p.2).1 * prodBlockOp (quatToOp q.1.1) (τ q.2).1
        rw [quatToOp_mul, map_mul, Submonoid.coe_mul, prodBlockOp_mul])
      continuous_toFun := Continuous.subtype_mk
        (continuous_prodBlockOp.comp
          ((continuous_quatToOp.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            (continuous_subtype_val.comp (τ.continuous.comp continuous_snd)))) _ }
  let S : Subgroup (unitary (Quaternion ℝ) × X) :=
    { carrier := {p | (p.2 : X ⧸ m.N) = m.φ p.1}
      one_mem' := (map_one m.φ).symm
      mul_mem' := fun {p q} hp hq ↦ by
        change ((p.2 * q.2 : X) : X ⧸ m.N) = m.φ (p.1 * q.1)
        rw [QuotientGroup.mk_mul, map_mul, hp, hq]
      inv_mem' := fun {p} hp ↦ by
        change ((p.2⁻¹ : X) : X ⧸ m.N) = m.φ p.1⁻¹
        rw [QuotientGroup.mk_inv, map_inv, hp] }
  have hS_closed : IsClosed (S : Set (unitary (Quaternion ℝ) × X)) :=
    isClosed_eq (QuotientGroup.continuous_mk.comp continuous_snd)
      (m.φ.continuous.comp continuous_fst)
  have hS_comp : IsCompact (S : Set (unitary (Quaternion ℝ) × X)) := hS_closed.isCompact
  let E : Subgroup (unitary (ProdHilbert (EuclideanSpace ℂ (Fin 2)) V →L[ℂ]
      ProdHilbert (EuclideanSpace ℂ (Fin 2)) V)) := S.map ι.toMonoidHom
  have hE_closed :
      IsClosed (E : Set (unitary (ProdHilbert (EuclideanSpace ℂ (Fin 2)) V →L[ℂ]
        ProdHilbert (EuclideanSpace ℂ (Fin 2)) V))) :=
    (hS_comp.image ι.continuous).isClosed
  have htopLeft_ι : ∀ p : unitary (Quaternion ℝ) × X, topLeftOp (ι p).1 = quatToOp p.1.1 :=
    fun p ↦ topLeftOp_prodBlockOp (quatToOp p.1.1) (τ p.2).1
  obtain ⟨s, hs⟩ := exists_section_of_proj_unitary E hE_closed topLeftOp continuous_topLeftOp
    (by rintro ⟨_, p, _, rfl⟩; exact ⟨p.1, htopLeft_ι p⟩)
    (fun q ↦ by
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (m.φ q)
      exact ⟨⟨ι (q, x), (q, x), hx, rfl⟩, htopLeft_ι (q, x)⟩)
    topLeftOp_one
    (by
      rintro ⟨_, p, _, rfl⟩ ⟨_, q, _, rfl⟩
      change topLeftOp (ι p * ι q).1 = topLeftOp (ι p).1 * topLeftOp (ι q).1
      rw [← map_mul ι, htopLeft_ι, htopLeft_ι, htopLeft_ι, ← quatToOp_mul]; rfl)
  refine ⟨s, fun q ↦ ?_⟩
  obtain ⟨⟨⟨q', x⟩, hxS, hιeq⟩, htop⟩ := hs q
  have hqq' : q' = q := by
    apply Subtype.ext
    apply quatToOp_injective
    rw [← htop, ← hιeq]
    exact htopLeft_ι (q', x)
  subst hqq'
  exact ⟨x, hxS, congrArg Subtype.val hιeq⟩

private lemma liftData_extend_of_ne_one {X : Type*} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    {K₀ : Subgroup X} [K₀.Normal] {φ₀ : unitary (Quaternion ℝ) →ₜ* X ⧸ K₀}
    (m : LiftData K₀ φ₀) {x₀ : X} (hx₀_ne : x₀ ≠ 1) :
    ∃ m' : LiftData K₀ φ₀, m'.N ≤ m.N ∧ x₀ ∉ m'.N ∧
      ∀ (q : unitary (Quaternion ℝ)) (x : X), (x : X ⧸ m'.N) = m'.φ q → (x : X ⧸ m.N) = m.φ q := by
  obtain ⟨d, τ, hτ_ne⟩ := exists_unitary_rep_ne_one_of_ne_one hx₀_ne
  obtain ⟨s, hs_wit⟩ := liftData_section_of_rep m τ
  let M : Subgroup X := m.N ⊓ τ.ker
  have hM_closed : IsClosed (M : Set X) :=
    m.hN_closed.inter (isClosed_singleton.preimage τ.continuous)
  have _ : τ.ker.Normal := MonoidHom.normal_ker _
  have hM_normal : M.Normal := Subgroup.normal_inf_normal m.N τ.ker
  have hM_le_N : M ≤ m.N := inf_le_left
  have _ : m.N.Normal := m.hN_normal
  have _ : M.Normal := hM_normal
  have _ : T1Space (X ⧸ m.N) := QuotientGroup.t1Space_iff.mpr m.hN_closed
  have _ : T2Space (X ⧸ m.N) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  have _ : T1Space (X ⧸ M) := QuotientGroup.t1Space_iff.mpr hM_closed
  have _ : T2Space (X ⧸ M) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  let V2 := EuclideanSpace ℂ (Fin 2)
  let Vd := EuclideanSpace ℂ (Fin d)
  have huniqM : ∀ (q : unitary (Quaternion ℝ)) (x y : X),
      ((x : X ⧸ m.N) = m.φ q ∧ prodBlockOp (quatToOp q.1) (τ x).1 = (s q).1) →
      ((y : X ⧸ m.N) = m.φ q ∧ prodBlockOp (quatToOp q.1) (τ y).1 = (s q).1) →
      (x : X ⧸ M) = (y : X ⧸ M) := by
    intro q x y hx hy
    rw [QuotientGroup.eq]
    refine ⟨QuotientGroup.eq.mp (hx.1.trans hy.1.symm), ?_⟩
    change τ (x⁻¹ * y) = 1
    have hιxy : prodBlockOp (quatToOp q.1) (τ x).1 = prodBlockOp (quatToOp q.1) (τ y).1 :=
      hx.2.trans hy.2.symm
    have hτxy : τ x = τ y := by
      apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro v
      exact congrArg (fun T : ProdHilbert V2 Vd →L[ℂ] ProdHilbert V2 Vd ↦
        (T (WithLp.toLp 2 ((0 : V2), v))).ofLp.2) hιxy
    rw [map_mul, map_inv, hτxy, inv_mul_cancel]
  let pickM (q : unitary (Quaternion ℝ)) : X := Classical.choose (hs_wit q)
  have hpickM : ∀ q, (pickM q : X ⧸ m.N) = m.φ q ∧
      prodBlockOp (quatToOp q.1) (τ (pickM q)).1 = (s q).1 :=
    fun q ↦ Classical.choose_spec (hs_wit q)
  let φMFun : unitary (Quaternion ℝ) → X ⧸ M := fun q ↦ (pickM q : X ⧸ M)
  have hφM_cont : Continuous φMFun := by
    refine continuous_of_isClosed_graph ?_
    have hprojN_cont : Continuous (QuotientGroup.map M m.N (MonoidHom.id X)
        (by intro x hx; exact hM_le_N hx)) := by
      rw [(QuotientGroup.isQuotientMap_mk M).continuous_iff]
      exact QuotientGroup.continuous_mk
    let τbar : X ⧸ M → unitary (Vd →L[ℂ] Vd) :=
      QuotientGroup.lift M τ.toMonoidHom fun x hx ↦ MonoidHom.mem_ker.mp hx.2
    have hτbar_cont : Continuous τbar := by
      rw [(QuotientGroup.isQuotientMap_mk M).continuous_iff]
      exact τ.continuous
    have hquatToOp_cont : Continuous quatToOp := by
      let Lq : Quaternion ℝ →ₗ[ℝ] (V2 →L[ℂ] V2) :=
        { toFun := quatToOp, map_add' := quatToOp_add, map_smul' := quatToOp_smul }
      exact LinearMap.continuous_of_finiteDimensional Lq
    let ιbar : unitary (Quaternion ℝ) × (X ⧸ M) →
        (ProdHilbert V2 Vd →L[ℂ] ProdHilbert V2 Vd) :=
      fun p ↦ prodBlockOp (quatToOp p.1.1) (τbar p.2).1
    have hιbar_cont : Continuous ιbar :=
      continuous_prodBlockOp.comp
        ((hquatToOp_cont.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (hτbar_cont.comp continuous_snd)))
    have hgr : {p : unitary (Quaternion ℝ) × (X ⧸ M) | φMFun p.1 = p.2} =
        {p | QuotientGroup.map M m.N (MonoidHom.id X)
            (by intro x hx; exact hM_le_N hx) p.2 = m.φ p.1} ∩
        {p | ιbar p = (s p.1).1} := by
      ext ⟨q, y⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, φMFun]
      constructor
      · intro h
        have hmem : x⁻¹ * pickM q ∈ M := QuotientGroup.eq.mp h.symm
        have hN : (x : X ⧸ m.N) = m.φ q :=
          (QuotientGroup.eq.mpr hmem.1).trans (hpickM q).1
        have hτ : τ x = τ (pickM q) := by
          have h1 : τ (x⁻¹ * pickM q) = 1 := hmem.2
          rw [map_mul, map_inv] at h1
          exact inv_mul_eq_one.mp h1
        refine ⟨hN, ?_⟩
        change prodBlockOp (quatToOp q.1) (τ x).1 = (s q).1
        rw [hτ]
        exact (hpickM q).2
      · rintro ⟨h1, h2⟩
        exact huniqM q (pickM q) x (hpickM q) ⟨h1, h2⟩
    rw [hgr]
    exact (isClosed_eq (hprojN_cont.comp continuous_snd)
      (m.φ.continuous.comp continuous_fst)).inter
      (isClosed_eq hιbar_cont ((continuous_subtype_val.comp s.continuous).comp continuous_fst))
  let φM : unitary (Quaternion ℝ) →ₜ* X ⧸ M :=
    { toFun := φMFun
      map_one' := huniqM 1 (pickM 1) 1 (hpickM 1)
        ⟨(map_one m.φ).symm, by
          change prodBlockOp (quatToOp 1) (τ 1).1 = (s 1).1
          rw [quatToOp_one, map_one, Submonoid.coe_one, prodBlockOp_one, map_one]; rfl⟩
      map_mul' := fun p q ↦ huniqM (p * q) (pickM (p * q)) (pickM p * pickM q) (hpickM (p * q))
        ⟨by rw [QuotientGroup.mk_mul, (hpickM p).1, (hpickM q).1, map_mul],
         by
           change prodBlockOp (quatToOp (p.1 * q.1)) (τ (pickM p * pickM q)).1 = (s (p * q)).1
           rw [quatToOp_mul, map_mul, Submonoid.coe_mul, prodBlockOp_mul,
             (hpickM p).2, (hpickM q).2, map_mul, Submonoid.coe_mul]⟩
      continuous_toFun := hφM_cont }
  have hcompatM : ∀ (q : unitary (Quaternion ℝ)) (x : X),
      (x : X ⧸ M) = φM q → (x : X ⧸ m.N) = m.φ q := by
    intro q x hx
    have hmem : x⁻¹ * pickM q ∈ M := QuotientGroup.eq.mp hx
    exact (QuotientGroup.eq.mpr hmem.1).trans (hpickM q).1
  refine ⟨⟨M, hM_closed, hM_normal, hM_le_N.trans m.hN_le, φM,
    fun q x hx ↦ m.hcompat q x (hcompatM q x hx)⟩, hM_le_N, fun hx₀M ↦ hτ_ne hx₀M.2, hcompatM⟩

private lemma exists_nonconst_hom_unitaryQuaternion_of_not_comm {X : Type*} [Group X]
    [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    (hnc : ∃ a b : X, a * b ≠ b * a) :
    ∃ φ : unitary (Quaternion ℝ) →ₜ* X, ∃ q : unitary (Quaternion ℝ), φ q ≠ 1 := by
  -- Step 1: Find a finite-dimensional unitary representation σ with non-abelian image.
  obtain ⟨a, b, hab⟩ := hnc
  have hcomm_ne : a * b * a⁻¹ * b⁻¹ ≠ 1 := by
    intro h
    apply hab
    have h1 := congrArg (· * b * a) h
    simp only [one_mul, mul_assoc, inv_mul_cancel_left] at h1
    simpa using h1
  obtain ⟨d₀, σ, hσ_ne⟩ := exists_unitary_rep_ne_one_of_ne_one hcomm_ne
  let V₀ := EuclideanSpace ℂ (Fin d₀)
  let L : Subgroup (unitary (V₀ →L[ℂ] V₀)) := σ.range
  have hL_comp : IsCompact (L : Set (unitary (V₀ →L[ℂ] V₀))) := by
    change IsCompact (Set.range σ)
    exact isCompact_range σ.continuous
  have hL_closed : IsClosed (L : Set (unitary (V₀ →L[ℂ] V₀))) := hL_comp.isClosed
  have hL_conn : IsConnected (L : Set (unitary (V₀ →L[ℂ] V₀))) := by
    change IsConnected (Set.range σ)
    exact isConnected_range σ.continuous
  have hL_nc : ∃ u ∈ L, ∃ v ∈ L, u * v ≠ v * u := by
    refine ⟨σ a, ⟨a, rfl⟩, σ b, ⟨b, rfl⟩, fun hcomm ↦ hσ_ne ?_⟩
    simp only [map_mul, map_inv]
    rw [hcomm]
    group
  obtain ⟨e₁, e₂, e₃, he₁_mem, he₂_mem, he₃_mem, htriple, he₁_ne⟩ :=
    exists_isSO3Triple_of_not_comm_closedSubgroup L hL_closed hL_conn hL_nc
  obtain ⟨ψ₀, hψ₀_exp⟩ := exists_hom_unitaryQuaternion_of_isSO3Triple htriple
  have hψ₀_mem : ∀ q : unitary (Quaternion ℝ), ψ₀ q ∈ L := by
    intro q
    obtain ⟨v, hv, _, hexp⟩ := exists_re_eq_zero_exp_eq_of_mem_unitary q
    have hq : q = ⟨NormedSpace.exp v, exp_mem_unitary_quaternion_of_re_eq_zero hv⟩ :=
      Subtype.ext hexp.symm
    let 𝔏 := closedSubgroupLieSubmodule L hL_closed
    have hA_mem : (2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃ ∈ 𝔏 :=
      𝔏.add_mem (𝔏.add_mem (𝔏.smul_mem _ he₁_mem) (𝔏.smul_mem _ he₂_mem))
        (𝔏.smul_mem _ he₃_mem)
    obtain ⟨w, hwL, hweq⟩ := ((mem_closedSubgroupLieSubmodule_iff hL_closed).mp hA_mem).2 1
    have heq : ψ₀ q = w := by
      apply Subtype.ext
      rw [hq, hψ₀_exp v hv,
        ← one_smul ℝ ((2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃), ← hweq]
    exact heq ▸ hwL
  -- Factor σ through K₀ := ker σ, getting an isomorphism X ⧸ K₀ ≃ₜ L.
  let K₀ : Subgroup X := σ.ker
  have hK₀_normal : K₀.Normal := MonoidHom.normal_ker σ.toMonoidHom
  have hK₀_closed : IsClosed (K₀ : Set X) :=
    isClosed_singleton.preimage σ.continuous
  have _ : K₀.Normal := hK₀_normal
  have _ : T1Space (X ⧸ K₀) := QuotientGroup.t1Space_iff.mpr hK₀_closed
  have _ : T2Space (X ⧸ K₀) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  let σbar : X ⧸ K₀ →* L :=
    QuotientGroup.lift K₀ (σ.toMonoidHom.rangeRestrict) fun x hx ↦
      Subtype.ext (MonoidHom.mem_ker.mp hx)
  have hσbar_cont : Continuous σbar := by
    rw [(QuotientGroup.isQuotientMap_mk K₀).continuous_iff]
    exact Continuous.subtype_mk σ.continuous _
  have hσbar_bij : Function.Bijective σbar := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [QuotientGroup.eq]
      change σ (x⁻¹ * y) = 1
      have hxy : σ x = σ y := congrArg Subtype.val hab
      rw [map_mul, map_inv, hxy, inv_mul_cancel]
    · rintro ⟨_, x, rfl⟩
      exact ⟨(x : X ⧸ K₀), rfl⟩
  let hHomeo : (X ⧸ K₀) ≃ₜ L :=
    hσbar_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective σbar hσbar_bij)
  have hHomeo_one : hHomeo 1 = 1 := map_one σbar
  let φ₀ : unitary (Quaternion ℝ) →ₜ* (X ⧸ K₀) :=
    { toFun := fun q ↦ hHomeo.symm ⟨ψ₀ q, hψ₀_mem q⟩
      map_one' := by
        apply hHomeo.injective
        rw [hHomeo.apply_symm_apply, hHomeo_one]
        apply Subtype.ext; exact map_one ψ₀
      map_mul' := fun p q ↦ by
        apply hHomeo.injective
        rw [hHomeo.apply_symm_apply]
        have hm : hHomeo (hHomeo.symm ⟨ψ₀ p, hψ₀_mem p⟩ * hHomeo.symm ⟨ψ₀ q, hψ₀_mem q⟩) =
            hHomeo (hHomeo.symm ⟨ψ₀ p, hψ₀_mem p⟩) * hHomeo (hHomeo.symm ⟨ψ₀ q, hψ₀_mem q⟩) :=
          map_mul σbar _ _
        rw [hm, hHomeo.apply_symm_apply, hHomeo.apply_symm_apply]
        apply Subtype.ext; exact map_mul ψ₀ p q
      continuous_toFun := hHomeo.symm.continuous.comp (Continuous.subtype_mk ψ₀.continuous _) }
  have hφ₀_nc : ∃ q : unitary (Quaternion ℝ), φ₀ q ≠ 1 := by
    by_contra hall
    push Not at hall
    have hq₁ : qBasis₁ = ⟨0, 1 / 2, 0, 0⟩ := by
      have h := qBasis_decomp ⟨0, 1 / 2, 0, 0⟩ rfl
      simpa using h.symm
    have hψ₀_triv : ∀ t : ℝ, NormedSpace.exp (t • e₁) = 1 := by
      intro t
      let q : unitary (Quaternion ℝ) :=
        ⟨NormedSpace.exp (t • qBasis₁),
          exp_mem_unitary_quaternion_of_re_eq_zero (by simp [hq₁])⟩
      have h1 : ψ₀ q = 1 := by
        have hq1 := hall q
        have h2 := congrArg (fun z ↦ (hHomeo z).1) hq1
        have h3 : (hHomeo (φ₀ q)).1 = ψ₀ q := congrArg Subtype.val (hHomeo.apply_symm_apply _)
        have h4 : (hHomeo 1).1 = 1 := congrArg Subtype.val hHomeo_one
        rw [h3, h4] at h2
        exact h2
      have h5 := hψ₀_exp (t • qBasis₁) (by simp [hq₁])
      have h6 : (2 * (t • qBasis₁).imI) • e₁ + (2 * (t • qBasis₁).imJ) • e₂ +
          (2 * (t • qBasis₁).imK) • e₃ = t • e₁ := by
        have hi : 2 * (t • qBasis₁).imI = t := by simp [hq₁]; ring
        have hj : 2 * (t • qBasis₁).imJ = 0 := by simp [hq₁]
        have hk : 2 * (t • qBasis₁).imK = 0 := by simp [hq₁]
        rw [hi, hj, hk, zero_smul, zero_smul, add_zero, add_zero]
      rw [h6] at h5
      have h7 : (ψ₀ q : V₀ →L[ℂ] V₀) = 1 := congrArg Subtype.val h1
      rw [← h5]
      exact h7
    have hd := hasDerivAt_exp_smul e₁
    have hfun : (fun t : ℝ ↦ NormedSpace.exp (t • e₁)) = fun _ ↦ 1 := funext hψ₀_triv
    rw [hfun] at hd
    exact he₁_ne (hd.unique (hasDerivAt_const (0 : ℝ) (1 : V₀ →L[ℂ] V₀)))
  -- Step 2: Apply Zorn's lemma to the poset of compatible closed-normal lifts (N, φ).
  let leLift : LiftData K₀ φ₀ → LiftData K₀ φ₀ → Prop := fun a b ↦
    b.N ≤ a.N ∧ ∀ (q : unitary (Quaternion ℝ)) (x : X),
      (x : X ⧸ b.N) = b.φ q → (x : X ⧸ a.N) = a.φ q
  have hle_trans : ∀ {a b c : LiftData K₀ φ₀}, leLift a b → leLift b c → leLift a c :=
    fun hab hbc ↦ ⟨hbc.1.trans hab.1, fun q x h ↦ hab.2 q x (hbc.2 q x h)⟩
  have hchain_ub : ∀ C : Set (LiftData K₀ φ₀), IsChain leLift C →
      ∃ ub : LiftData K₀ φ₀, ∀ a ∈ C, leLift a ub := by
    intro C hC
    by_cases hCne : C.Nonempty
    · let N : Subgroup X := ⨅ a ∈ C, a.N
      have hN_closed : IsClosed (N : Set X) := by
        have hcoe : (N : Set X) = ⋂ a ∈ C, (a.N : Set X) := by
          ext x; simp [N]
        rw [hcoe]
        exact isClosed_biInter fun a _ ↦ a.hN_closed
      have hN_normal : N.Normal := by
        constructor
        intro x hx g
        simp only [N, Subgroup.mem_iInf] at hx ⊢
        intro a ha
        exact a.hN_normal.conj_mem x (hx a ha) g
      have hN_le : N ≤ K₀ := by
        obtain ⟨a₀, ha₀⟩ := hCne
        exact (biInf_le (fun a : LiftData K₀ φ₀ ↦ a.N) ha₀).trans a₀.hN_le
      have _ : N.Normal := hN_normal
      have _ : T1Space (X ⧸ N) := QuotientGroup.t1Space_iff.mpr hN_closed
      have _ : T2Space (X ⧸ N) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
      -- For each q ∈ U(ℍ), the fibers {x | (x : X ⧸ a.N) = a.φ q} have nonempty intersection.
      have hfiber : ∀ q : unitary (Quaternion ℝ),
          ∃ x : X, ∀ a ∈ C, (x : X ⧸ a.N) = a.φ q := by
        intro q
        let F : C → Set X := fun a ↦ {x : X | (x : X ⧸ a.1.N) = a.1.φ q}
        have hF_closed : ∀ a : C, IsClosed (F a) := fun a ↦ by
          have _ : T1Space (X ⧸ a.1.N) := QuotientGroup.t1Space_iff.mpr a.1.hN_closed
          exact isClosed_singleton.preimage QuotientGroup.continuous_mk
        have hF_comp : ∀ a : C, IsCompact (F a) := fun a ↦ (hF_closed a).isCompact
        have hF_ne : ∀ a : C, (F a).Nonempty := fun a ↦ by
          obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (a.1.φ q)
          exact ⟨x, hx⟩
        have hF_dir : Directed (· ⊇ ·) F := by
          intro a b
          by_cases heq : a = b
          · subst heq; exact ⟨a, Subset.rfl, Subset.rfl⟩
          · rcases hC a.2 b.2 (fun h ↦ heq (Subtype.ext h)) with hab | hba
            · exact ⟨b, fun x hx ↦ hab.2 q x hx, Subset.rfl⟩
            · exact ⟨a, Subset.rfl, fun x hx ↦ hba.2 q x hx⟩
        have _ : Nonempty C := hCne.to_subtype
        obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          F hF_dir hF_ne hF_comp hF_closed
        exact ⟨x, fun a ha ↦ Set.mem_iInter.mp hx ⟨a, ha⟩⟩
      let pick (q : unitary (Quaternion ℝ)) : X := Classical.choose (hfiber q)
      have hpick : ∀ q a, a ∈ C → (pick q : X ⧸ a.N) = a.φ q :=
        fun q a ha ↦ Classical.choose_spec (hfiber q) a ha
      have huniq : ∀ (q : unitary (Quaternion ℝ)) (x y : X),
          (∀ a ∈ C, (x : X ⧸ a.N) = a.φ q) →
          (∀ a ∈ C, (y : X ⧸ a.N) = a.φ q) →
          (x : X ⧸ N) = (y : X ⧸ N) := by
        intro q x y hx hy
        rw [QuotientGroup.eq]
        simp only [N, Subgroup.mem_iInf]
        intro a ha
        have hxy : (x : X ⧸ a.N) = (y : X ⧸ a.N) := (hx a ha).trans (hy a ha).symm
        exact QuotientGroup.eq.mp hxy
      let φFun : unitary (Quaternion ℝ) → X ⧸ N := fun q ↦ (pick q : X ⧸ N)
      have hφ_cont : Continuous φFun := by
        refine continuous_of_isClosed_graph ?_
        have hgr : {p : unitary (Quaternion ℝ) × (X ⧸ N) | φFun p.1 = p.2} =
            ⋂ a ∈ C, {p : unitary (Quaternion ℝ) × (X ⧸ N) |
              QuotientGroup.map N a.N (MonoidHom.id X)
                (fun _ hx ↦ biInf_le (fun b : LiftData K₀ φ₀ ↦ b.N) ‹a ∈ C› hx) p.2 =
                a.φ p.1} := by
          ext ⟨q, y⟩
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, φFun]
          constructor
          · intro h a ha
            have hx : (x : X ⧸ N) = (pick q : X ⧸ N) := h.symm
            have hmem : x⁻¹ * pick q ∈ a.N := by
              have := QuotientGroup.eq.mp hx
              simp only [N, Subgroup.mem_iInf] at this
              exact this a ha
            have : (x : X ⧸ a.N) = (pick q : X ⧸ a.N) := QuotientGroup.eq.mpr hmem
            change (x : X ⧸ a.N) = a.φ q
            rw [this, hpick q a ha]
          · intro h
            exact huniq q (pick q) x (fun a ha ↦ hpick q a ha) h
        rw [hgr]
        refine isClosed_iInter fun a ↦ isClosed_iInter fun ha ↦ ?_
        have _ : T1Space (X ⧸ a.N) := QuotientGroup.t1Space_iff.mpr a.hN_closed
        have _ : T2Space (X ⧸ a.N) :=
          IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
        have hmap_cont : Continuous (QuotientGroup.map N a.N (MonoidHom.id X)
            (fun _ hx ↦ biInf_le (fun b : LiftData K₀ φ₀ ↦ b.N) ha hx)) := by
          rw [(QuotientGroup.isQuotientMap_mk N).continuous_iff]
          exact QuotientGroup.continuous_mk
        exact isClosed_eq (hmap_cont.comp continuous_snd) (a.φ.continuous.comp continuous_fst)
      let φ : unitary (Quaternion ℝ) →ₜ* X ⧸ N :=
        { toFun := φFun
          map_one' := huniq 1 (pick 1) 1 (fun a ha ↦ hpick 1 a ha)
            (fun a _ ↦ (map_one a.φ).symm)
          map_mul' := fun p q ↦ huniq (p * q) (pick (p * q)) (pick p * pick q)
            (fun a ha ↦ hpick (p * q) a ha)
            (fun a ha ↦ by
              rw [QuotientGroup.mk_mul, hpick p a ha, hpick q a ha, map_mul])
          continuous_toFun := hφ_cont }
      have hcompat_a : ∀ a ∈ C, ∀ (q : unitary (Quaternion ℝ)) (x : X),
          (x : X ⧸ N) = φ q → (x : X ⧸ a.N) = a.φ q := by
        intro a ha q x hx
        have hmem : x⁻¹ * pick q ∈ a.N := by
          have := QuotientGroup.eq.mp hx
          simp only [N, Subgroup.mem_iInf] at this
          exact this a ha
        exact (QuotientGroup.eq.mpr hmem).trans (hpick q a ha)
      obtain ⟨a₀, ha₀⟩ := hCne
      refine ⟨⟨N, hN_closed, hN_normal, hN_le, φ, fun q x hx ↦
        a₀.hcompat q x (hcompat_a a₀ ha₀ q x hx)⟩, fun a ha ↦
        ⟨biInf_le (fun b : LiftData K₀ φ₀ ↦ b.N) ha, hcompat_a a ha⟩⟩
    · refine ⟨⟨K₀, hK₀_closed, hK₀_normal, le_rfl, φ₀, fun _ _ h ↦ h⟩,
        fun a ha ↦ absurd ⟨a, ha⟩ hCne⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded (r := leLift) hchain_ub hle_trans
  -- Step 3: Show m.N = ⊥ by contradiction using surjective section lifting.
  have hmN_bot : m.N = ⊥ := by
    by_contra hne_bot
    have hex_ne : ∃ x₀ ∈ m.N, x₀ ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne_bot
      ext x
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx.symm ▸ m.N.one_mem⟩
    obtain ⟨x₀, hx₀N, hx₀_ne⟩ := hex_ne
    obtain ⟨m', hle, hx₀_not, hcompat⟩ := liftData_extend_of_ne_one m hx₀_ne
    exact hx₀_not ((hm_max m' ⟨hle, hcompat⟩).1 hx₀N)
  -- Step 4: Identify X ⧸ m.N = X ⧸ ⊥ with X to obtain a non-trivial hom U(ℍ) →ₜ* X.
  have _ : m.N.Normal := m.hN_normal
  have _ : T1Space (X ⧸ m.N) := QuotientGroup.t1Space_iff.mpr m.hN_closed
  have _ : T2Space (X ⧸ m.N) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  have hmk_bij : Function.Bijective (QuotientGroup.mk (s := m.N)) := by
    refine ⟨fun x y hxy ↦ ?_, QuotientGroup.mk_surjective⟩
    have hmem : x⁻¹ * y ∈ (⊥ : Subgroup X) := hmN_bot ▸ QuotientGroup.eq.mp hxy
    exact inv_mul_eq_one.mp hmem
  let hHomeoX : X ≃ₜ (X ⧸ m.N) :=
    QuotientGroup.continuous_mk.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hmk_bij)
  let φ : unitary (Quaternion ℝ) →ₜ* X :=
    { toFun := fun q ↦ hHomeoX.symm (m.φ q)
      map_one' := by
        apply hHomeoX.injective
        rw [hHomeoX.apply_symm_apply, map_one]; rfl
      map_mul' := fun p q ↦ by
        apply hHomeoX.injective
        rw [hHomeoX.apply_symm_apply, map_mul]
        change m.φ p * m.φ q = ((hHomeoX.symm (m.φ p) * hHomeoX.symm (m.φ q) : X) : X ⧸ m.N)
        rw [QuotientGroup.mk_mul]
        have hp := hHomeoX.apply_symm_apply (m.φ p)
        have hq := hHomeoX.apply_symm_apply (m.φ q)
        exact (congrArg₂ (· * ·) hp hq).symm
      continuous_toFun := hHomeoX.symm.continuous.comp m.φ.continuous }
  obtain ⟨q₀, hq₀⟩ := hφ₀_nc
  refine ⟨φ, q₀, fun h1 ↦ hq₀ ?_⟩
  have hcompat := m.hcompat q₀ (φ q₀) (hHomeoX.apply_symm_apply (m.φ q₀))
  rw [h1] at hcompat
  exact hcompat.symm

end ZornLifting

/-! ### Section 4: Lam's Commutativity Theorem -/

/-- **Lam's commutativity theorem** (Ping-Fun Lam, *On expansive transformation groups*, Trans.
Amer. Math. Soc. **150** (1970), 131--138, Theorem 3.2): let $X$ be a connected compact Hausdorff
topological group equipped with a continuous action of a group $G$ by group automorphisms. If the
action of $G$ on $X$ (with its unique compact Hausdorff uniformity) is uniformly expansive, then $X$
is abelian. -/
theorem mul_comm_of_isUniformlyExpansive
    (G X : Type*) [Group G] [Group X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [MulDistribMulAction G X] [ContinuousConstSMul G X]
    (hexp : _root_.Dynamics.IsUniformlyExpansive G X) (x y : X) :
    x * y = y * x := by
  by_contra hne
  obtain ⟨φ, q₀, hq₀⟩ := exists_nonconst_hom_unitaryQuaternion_of_not_comm ⟨x, y, hne⟩
  obtain ⟨U, hU, hsep⟩ := hexp
  have hV_nhds : {z : X | (1, z) ∈ U} ∈ 𝓝 (1 : X) := mem_nhds_left (1 : X) hU
  obtain ⟨k, n, ρ, ε, hε, hρ_sep⟩ := exists_unitary_rep_sep_nhds_one hV_nhds
  obtain ⟨W, hW_nhds, hW_unif⟩ :=
    exists_nhds_one_unitaryQuaternion_forall_hom_norm_sub_lt (BlockSpace n) hε
  have hW_ker : W ⊆ (φ.ker : Set (unitary (Quaternion ℝ))) := by
    intro q hqW
    change φ q = 1
    refine (hsep 1 (φ q) fun g ↦ ?_).symm
    rw [smul_one]
    let gHom : X →ₜ* X :=
      { toFun := fun z ↦ g • z
        map_one' := smul_one g
        map_mul' := fun a b ↦ smul_mul' g a b
        continuous_toFun := continuous_const_smul g }
    let ψg : unitary (Quaternion ℝ) →ₜ* unitary (BlockSpace n →L[ℂ] BlockSpace n) :=
      ρ.comp (gHom.comp φ)
    have hnorm : ‖(ρ (g • φ q) : BlockSpace n →L[ℂ] BlockSpace n) - 1‖ < ε :=
      hW_unif ψg q hqW
    exact hρ_sep (g • φ q) hnorm
  have hker_open : IsOpen (φ.ker : Set (unitary (Quaternion ℝ))) :=
    Subgroup.isOpen_of_mem_nhds φ.ker (Filter.mem_of_superset hW_nhds hW_ker)
  have hker_closed : IsClosed (φ.ker : Set (unitary (Quaternion ℝ))) :=
    isClosed_singleton.preimage φ.continuous
  have _ : ConnectedSpace (unitary (Quaternion ℝ)) := connectedSpace_unitary_quaternion
  have hker_top : (φ.ker : Set (unitary (Quaternion ℝ))) = Set.univ :=
    IsClopen.eq_univ (s := (φ.ker : Set (unitary (Quaternion ℝ)))) ⟨hker_closed, hker_open⟩
      ⟨1, φ.ker.one_mem⟩
  have hq₀_ker : q₀ ∈ φ.ker := by rw [← SetLike.mem_coe, hker_top]; trivial
  exact hq₀ hq₀_ker

end PaperLib.Dynamics.Topological
