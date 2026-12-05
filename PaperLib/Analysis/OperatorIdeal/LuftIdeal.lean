/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.InnerProductSpace.HilbertDimension
public import PaperLib.Analysis.Spectral.SelfAdjointProjection
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.SetTheory.Cardinal.Order

import PaperLib.Analysis.CStarAlgebra.Calkin
import PaperLib.Analysis.OperatorIdeal.Calkin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Luft's Characterization of Norm-Closed Two-Sided Ideals of $\mathcal{B}(H)$

This module formalizes E. Luft's 1968 classification of all norm-closed two-sided ideals of the
$C^*$-algebra $\mathcal{B}(H) = H \to_L[\mathbb{C}] H$ of bounded linear operators on an
arbitrary (possibly non-separable) complex Hilbert space $H$.

For any cardinal $\alpha \ge \aleph_0$, the *Luft ideal* $\mathcal{K}_\alpha(H)$ consists of
all operators $T \in \mathcal{B}(H)$ such that every closed linear subspace
$M \subseteq \mathrm{ran}(T)$ has Hilbert dimension strictly less than $\alpha$, and
$\mathcal{F}_\alpha(H)$ consists of all $F \in \mathcal{B}(H)$ with
$\dim_{\mathrm{Hilb}}(\overline{\mathrm{ran}(F)}) < \alpha$.

## Main definitions

* `PaperLib.OperatorIdeal.luftSet`, `PaperLib.OperatorIdeal.luftIdeal`: the Luft set and
  norm-closed two-sided $*$-ideal $\mathcal{K}_\alpha(H)$ for $\alpha \ge \aleph_0$.
* `PaperLib.OperatorIdeal.alphaBoundedRangeSet`,
  `PaperLib.OperatorIdeal.alphaBoundedRangeIdeal`: the two-sided $*$-ideal
  $\mathcal{F}_\alpha(H)$ of operators whose closed range has Hilbert dimension strictly less
  than $\alpha$.
* `PaperLib.OperatorIdeal.luftAlphaMax`, `PaperLib.OperatorIdeal.luftIdealIndex`: the upper
  threshold $\alpha_{\max}(H) = \max(\aleph_0, (\dim_{\mathrm{Hilb}}(H))^+)$ and the canonical
  cardinal invariant $\alpha(I)$ attached to a nonzero norm-closed two-sided ideal $I$.

## Main results

* `PaperLib.OperatorIdeal.hilbertDim_prodLp`: orthogonal direct-sum additivity of Hilbert
  dimension for `WithLp 2 (H₁ × H₂)`.
* `PaperLib.OperatorIdeal.kalpha_char_tfae`,
  `PaperLib.OperatorIdeal.coe_luftIdeal_eq_closure_alphaBoundedRangeSet`: five-way equivalence
  characterizing $T \in \mathcal{K}_\alpha(H)$ via orthogonal projections, bounded-below
  subspaces, spectral projections $\mathbb{P}_{T^* T > \delta}$, and operator-norm closure
  $\overline{\mathcal{F}_\alpha(H)}$.
* `PaperLib.OperatorIdeal.luftIdeal_aleph0_eq_compactTwoSidedIdeal`,
  `PaperLib.OperatorIdeal.luftIdeal_eq_top_iff`: identification of $\mathcal{K}_{\aleph_0}(H)$
  with the compact operator ideal and criterion for $\mathcal{K}_\alpha(H) = \mathcal{B}(H)$.
* `PaperLib.OperatorIdeal.luftIdeal_strict_ssubset`,
  `PaperLib.OperatorIdeal.luftIdeal_le_iff`, `PaperLib.OperatorIdeal.luftIdeal_eq_iff`: strict
  monotonicity of the hierarchy $\alpha \mapsto \mathcal{K}_\alpha(H)$ on
  $[\aleph_0, \alpha_{\max}(H)]$.
* `PaperLib.OperatorIdeal.eq_luftIdeal_luftIdealIndex`,
  `PaperLib.OperatorIdeal.existsUnique_eq_luftIdeal`,
  `PaperLib.OperatorIdeal.luftIdealOrderIso`: Luft's classification theorem and order
  isomorphism between $[\aleph_0, \alpha_{\max}(H)]$ and nonzero norm-closed two-sided ideals
  of $\mathcal{B}(H)$.
* `PaperLib.OperatorIdeal.calkin_dichotomy_of_hilbertDim_eq_aleph0`,
  `PaperLib.OperatorIdeal.strict_ideal_chain_lp_set_nat`,
  `PaperLib.OperatorIdeal.not_add_closed_luftSet_euclideanSpace_fin_two_two`: separable Calkin
  dichotomy, strict non-separable ideal chain on
  $\ell^2(\mathcal{P}(\mathbb{N}), \mathbb{C})$, and sharpness of $\alpha \ge \aleph_0$.

## References

* E. Luft, *The two-sided closed ideals of the algebra of bounded linear operators of a Hilbert
  space*, Czechoslovak Math. J. 18(93) (1968), 595–605.
* J. B. Conway, *A Course in Functional Analysis*, Springer (1985),
  doi:10.1007/978-1-4757-3828-5.
* R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras, Vol. II*,
  Amer. Math. Soc. (1997), doi:10.1090/gsm/016.
* J. W. Calkin, *Two-sided ideals and congruences in the ring of bounded operators in Hilbert
  space*, Ann. of Math. 42 (1941), 839–873, doi:10.2307/1968771.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Set Submodule Topology
open scoped Cardinal InnerProduct InnerProductSpace lp

namespace PaperLib.OperatorIdeal

local instance instCompleteSpaceClosedSubmodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : ClosedSubmodule ℂ H) :
    CompleteSpace M :=
  completeSpace_coe_iff_isComplete.mpr M.isClosed.isComplete

local instance instCompleteSpaceClosedSubmoduleToSubmodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : ClosedSubmodule ℂ H) :
    CompleteSpace M.toSubmodule :=
  completeSpace_coe_iff_isComplete.mpr M.isClosed.isComplete

/-! ### 1. Hilbert Dimension: Invariance, Monotonicity, and Direct-Sum Additivity -/

section HilbertDimHelpers

universe u v

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Topological invariance of `InnerProductSpace.hilbertDim` under a continuous linear
bijection between Hilbert spaces. -/
theorem hilbertDim_eq_of_bijective {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →L[𝕜] H₂} (hT : Function.Bijective T) :
    Cardinal.lift.{v} (InnerProductSpace.hilbertDim 𝕜 H₁) =
      Cardinal.lift.{u} (InnerProductSpace.hilbertDim 𝕜 H₂) :=
  le_antisymm
    (T.hilbertDim_le_of_injective hT.injective)
    (T.hilbertDim_le_of_denseRange hT.surjective.denseRange)

/-- Same-universe continuous linear bijection invariance of `InnerProductSpace.hilbertDim`. -/
theorem hilbertDim_eq_of_bijective' {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {T : H₁ →L[𝕜] H₂} (hT : Function.Bijective T) :
    InnerProductSpace.hilbertDim 𝕜 H₁ = InnerProductSpace.hilbertDim 𝕜 H₂ :=
  Cardinal.lift_inj.mp (hilbertDim_eq_of_bijective hT)

/-- Monotonicity of `InnerProductSpace.hilbertDim` along inclusions of complete subspaces. -/
theorem hilbertDim_le_of_le {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {M N : Submodule 𝕜 H} [CompleteSpace M] [CompleteSpace N] (hMN : M ≤ N) :
    InnerProductSpace.hilbertDim 𝕜 M ≤ InnerProductSpace.hilbertDim 𝕜 N := by
  let ι : M →L[𝕜] N :=
    { toLinearMap := Submodule.inclusion hMN
      cont := continuous_induced_rng.mpr continuous_subtype_val }
  exact ι.hilbertDim_le_of_injective' (Submodule.inclusion_injective hMN)

/-- Orthogonal direct-sum additivity of Hilbert dimension for `WithLp 2 (H₁ × H₂)`. -/
theorem hilbertDim_prodLp {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] :
    InnerProductSpace.hilbertDim 𝕜 (WithLp 2 (H₁ × H₂)) =
      Cardinal.lift.{v} (InnerProductSpace.hilbertDim 𝕜 H₁) +
        Cardinal.lift.{u} (InnerProductSpace.hilbertDim 𝕜 H₂) := by
  let w₁ := (exists_hilbertBasis 𝕜 H₁).choose
  let b₁ : HilbertBasis w₁ 𝕜 H₁ := (exists_hilbertBasis 𝕜 H₁).choose_spec.choose
  let w₂ := (exists_hilbertBasis 𝕜 H₂).choose
  let b₂ : HilbertBasis w₂ 𝕜 H₂ := (exists_hilbertBasis 𝕜 H₂).choose_spec.choose
  let v : w₁ ⊕ w₂ → WithLp 2 (H₁ × H₂) :=
    Sum.elim (fun i ↦ WithLp.toLp 2 (b₁ i, (0 : H₂)))
      (fun j ↦ WithLp.toLp 2 ((0 : H₁), b₂ j))
  have hv_ortho : Orthonormal 𝕜 v := by
    refine ⟨?_, ?_⟩
    · rintro (i | j)
      · simp [v, b₁.orthonormal.1 i]
      · simp [v, b₂.orthonormal.1 j]
    · rintro (i₁ | j₁) (i₂ | j₂) hne
      · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
        simp [v, WithLp.prod_inner_apply, b₁.orthonormal.2 hi]
      · simp [v, WithLp.prod_inner_apply]
      · simp [v, WithLp.prod_inner_apply]
      · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
        simp [v, WithLp.prod_inner_apply, b₂.orthonormal.2 hj]
  have hv_orth_bot : (Submodule.span 𝕜 (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
    have hx₁ : x.fst = 0 := b₁.repr.injective (by
      ext i
      have h0' : ⟪b₁ i, x.fst⟫_𝕜 = 0 := by
        simpa [v, WithLp.prod_inner_apply] using
          hx (v (Sum.inl i)) (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
      simp [b₁.repr_apply_apply, h0'])
    have hx₂ : x.snd = 0 := b₂.repr.injective (by
      ext j
      have h0' : ⟪b₂ j, x.snd⟫_𝕜 = 0 := by
        simpa [v, WithLp.prod_inner_apply] using
          hx (v (Sum.inr j)) (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      simp [b₂.repr_apply_apply, h0'])
    rw [Submodule.mem_bot]
    exact (WithLp.equiv 2 (H₁ × H₂)).injective (Prod.ext hx₁ hx₂)
  let b : HilbertBasis (w₁ ⊕ w₂) 𝕜 (WithLp 2 (H₁ × H₂)) :=
    HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_orth_bot
  rw [← b.card_eq_hilbertDim', Cardinal.mk_sum]; rfl

/-- Same-universe orthogonal direct-sum additivity for `WithLp 2 (H₁ × H₂)`. -/
theorem hilbertDim_prodLp' {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] :
    InnerProductSpace.hilbertDim 𝕜 (WithLp 2 (H₁ × H₂)) =
      InnerProductSpace.hilbertDim 𝕜 H₁ + InnerProductSpace.hilbertDim 𝕜 H₂ := by
  simpa using hilbertDim_prodLp (𝕜 := 𝕜) (H₁ := H₁) (H₂ := H₂)

end HilbertDimHelpers

/-! ### 2. The Luft Ideals $\mathcal{K}_\alpha(H)$ and Dense Subideals $\mathcal{F}_\alpha(H)$ -/

section Definitions

universe u

section SubmoduleDefs

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closed range $\overline{\mathrm{ran}(F)}$ of a bounded linear operator `F : H →L[ℂ] H`,
packaged as a `ClosedSubmodule ℂ H`. -/
@[expose] def closedRange (F : H →L[ℂ] H) : ClosedSubmodule ℂ H :=
  ⟨(LinearMap.range (F : H →ₗ[ℂ] H)).topologicalClosure,
    (LinearMap.range (F : H →ₗ[ℂ] H)).isClosed_topologicalClosure⟩

/-- The underlying set of `closedRange F` is `closure (Set.range F)`. -/
theorem coe_closedRange (F : H →L[ℂ] H) :
    (closedRange F : Set H) = closure (Set.range (F : H → H)) :=
  rfl

/-- The closed range $\mathrm{ran}(P)$ of an orthogonal projection `P : H →L[ℂ] H`
(`IsStarProjection P`), packaged as a `ClosedSubmodule ℂ H`. -/
@[expose] def closedSubmoduleOfStarProjection [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsStarProjection P) : ClosedSubmodule ℂ H :=
  ⟨LinearMap.range (P : H →ₗ[ℂ] H), by
    have hker : (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) =
        (LinearMap.ker ((1 - P : H →L[ℂ] H) : H →ₗ[ℂ] H) : Set H) := by
      ext y
      simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        LinearMap.mem_ker, sub_apply, one_apply_eq_self, sub_eq_zero]
      refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨y, hy.symm⟩⟩
      simpa [mul_apply_eq_comp, ← hx] using (DFunLike.congr_fun hP.isIdempotentElem.eq x).symm
    change IsClosed (LinearMap.range (P : H →ₗ[ℂ] H) : Set H)
    rw [hker]; exact (1 - P).isClosed_ker⟩

/-- The underlying set of `closedSubmoduleOfStarProjection hP` is `Set.range P`. -/
theorem coe_closedSubmoduleOfStarProjection [CompleteSpace H]
    {P : H →L[ℂ] H} (hP : IsStarProjection P) :
    (closedSubmoduleOfStarProjection hP : Set H) = Set.range (P : H → H) :=
  rfl

end SubmoduleDefs

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **Luft set** $\mathcal{K}_\alpha(H) \subseteq \mathcal{B}(H)$ for a cardinal
$\alpha : \mathrm{Cardinal}$, consisting of all bounded operators `T : H →L[ℂ] H` such that every
closed linear subspace `M` contained in `Set.range T` satisfies `hilbertDim ℂ M < α`. -/
@[expose] def luftSet (α : Cardinal.{u}) : Set (H →L[ℂ] H) :=
  {T : H →L[ℂ] H | ∀ M : ClosedSubmodule ℂ H, (M : Set H) ⊆ Set.range T →
    InnerProductSpace.hilbertDim ℂ M < α}

/-- The **$\alpha$-bounded-range set** $\mathcal{F}_\alpha(H) \subseteq \mathcal{B}(H)$,
consisting of all bounded operators `F : H →L[ℂ] H` whose closed range has Hilbert dimension
strictly less than `α`. -/
@[expose] def alphaBoundedRangeSet (α : Cardinal.{u}) : Set (H →L[ℂ] H) :=
  {F : H →L[ℂ] H | InnerProductSpace.hilbertDim ℂ (closedRange F) < α}

variable {H}

/-- Membership characterization of `luftSet H α` for any cardinal `α`. -/
theorem mem_luftSet_iff {α : Cardinal.{u}} {T : H →L[ℂ] H} :
    T ∈ luftSet H α ↔ ∀ M : ClosedSubmodule ℂ H, (M : Set H) ⊆ Set.range T →
      InnerProductSpace.hilbertDim ℂ M < α :=
  Iff.rfl

/-- Membership characterization of `alphaBoundedRangeSet H α` for any cardinal `α`. -/
theorem mem_alphaBoundedRangeSet_iff {α : Cardinal.{u}} {F : H →L[ℂ] H} :
    F ∈ alphaBoundedRangeSet H α ↔ InnerProductSpace.hilbertDim ℂ (closedRange F) < α :=
  Iff.rfl

/-- Every operator in $\mathcal{F}_\alpha(H)$ belongs to $\mathcal{K}_\alpha(H)$. -/
theorem alphaBoundedRangeSet_subset_luftSet (α : Cardinal.{u}) :
    alphaBoundedRangeSet H α ⊆ luftSet H α := by
  intro F hF M hMF
  have hle : M.toSubmodule ≤ (closedRange F).toSubmodule := fun _ hx ↦
    Submodule.le_topologicalClosure _ (hMF hx)
  exact (hilbertDim_le_of_le hle).trans_lt hF

private lemma hilbertDim_bot_eq_zero :
    InnerProductSpace.hilbertDim ℂ (⊥ : ClosedSubmodule ℂ H) = 0 := by
  let v : PEmpty.{u + 1} → (⊥ : ClosedSubmodule ℂ H) := PEmpty.elim
  let b : HilbertBasis PEmpty.{u + 1} ℂ (⊥ : ClosedSubmodule ℂ H) :=
    HilbertBasis.mkOfOrthogonalEqBot (v := v) ⟨fun i ↦ i.elim, fun i ↦ i.elim⟩
      (by rw [eq_bot_iff]; intro x _; rw [Submodule.mem_bot]; exact Subtype.ext x.2)
  rw [← b.card_eq_hilbertDim', Cardinal.mk_pempty]

/-- The zero operator belongs to $\mathcal{F}_\alpha(H)$ whenever $0 < \alpha$. -/
theorem zero_mem_alphaBoundedRangeSet {α : Cardinal.{u}} (hα : 0 < α) :
    (0 : H →L[ℂ] H) ∈ alphaBoundedRangeSet H α := by
  change InnerProductSpace.hilbertDim ℂ (closedRange (0 : H →L[ℂ] H)) < α
  have hbot : closedRange (0 : H →L[ℂ] H) = ⊥ :=
    ClosedSubmodule.toSubmodule_injective (by simp [closedRange])
  rw [hbot, hilbertDim_bot_eq_zero]; exact hα

/-- $\mathcal{F}_\alpha(H)$ is closed under scalar multiplication. -/
theorem smul_mem_alphaBoundedRangeSet {α : Cardinal.{u}} (c : ℂ) {F : H →L[ℂ] H}
    (hF : F ∈ alphaBoundedRangeSet H α) :
    c • F ∈ alphaBoundedRangeSet H α := by
  have hle : (closedRange (c • F)).toSubmodule ≤ (closedRange F).toSubmodule := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨c • x, by simp⟩
    · exact (closedRange F).isClosed
  exact (hilbertDim_le_of_le hle).trans_lt hF

private lemma add_lt_of_aleph0_le {α a b : Cardinal.{u}} (hα : Cardinal.aleph0 ≤ α)
    (ha : a < α) (hb : b < α) : a + b < α := by
  by_cases hfin : a < Cardinal.aleph0 ∧ b < Cardinal.aleph0
  · exact (Cardinal.add_lt_aleph0 hfin.1 hfin.2).trans_le hα
  · have hm : Cardinal.aleph0 ≤ max a b := by
      by_contra! hlt
      exact hfin ⟨(le_max_left a b).trans_lt hlt, (le_max_right a b).trans_lt hlt⟩
    calc a + b ≤ max a b + max a b := add_le_add (le_max_left a b) (le_max_right a b)
      _ = max a b := by rw [Cardinal.add_eq_max hm, max_self]
      _ < α := max_lt ha hb

/-- $\mathcal{F}_\alpha(H)$ is closed under addition for every infinite cardinal
$\alpha \ge \aleph_0$. -/
theorem add_mem_alphaBoundedRangeSet {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α)
    {F G : H →L[ℂ] H} (hF : F ∈ alphaBoundedRangeSet H α)
    (hG : G ∈ alphaBoundedRangeSet H α) :
    F + G ∈ alphaBoundedRangeSet H α := by
  let M₁ := closedRange F
  let M₂ := closedRange G
  let W : ClosedSubmodule ℂ H :=
    ⟨(M₁.toSubmodule ⊔ M₂.toSubmodule).topologicalClosure,
      (M₁.toSubmodule ⊔ M₂.toSubmodule).isClosed_topologicalClosure⟩
  let Φ : WithLp 2 (M₁ × M₂) →L[ℂ] W :=
    LinearMap.mkContinuous
      { toFun := fun u ↦
          ⟨(u.fst : H) + (u.snd : H),
            Submodule.le_topologicalClosure _
              (Submodule.add_mem_sup u.fst.2 u.snd.2)⟩
        map_add' := fun u v ↦ by ext; simp [add_add_add_comm]
        map_smul' := fun c u ↦ by ext; simp [smul_add] }
      2 (fun u ↦ by
        have hsq1 : ‖(u.fst : H)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          change ‖u.fst‖ ^ 2 ≤ ‖u‖ ^ 2
          rw [WithLp.prod_norm_sq_eq_of_L2 u]
          exact le_add_of_nonneg_right (sq_nonneg _)
        have hsq2 : ‖(u.snd : H)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
          change ‖u.snd‖ ^ 2 ≤ ‖u‖ ^ 2
          rw [WithLp.prod_norm_sq_eq_of_L2 u]
          exact le_add_of_nonneg_left (sq_nonneg _)
        have h1 : ‖(u.fst : H)‖ ≤ ‖u‖ := le_of_sq_le_sq hsq1 (norm_nonneg u)
        have h2 : ‖(u.snd : H)‖ ≤ ‖u‖ := le_of_sq_le_sq hsq2 (norm_nonneg u)
        calc ‖(u.fst : H) + (u.snd : H)‖
            ≤ ‖(u.fst : H)‖ + ‖(u.snd : H)‖ := norm_add_le _ _
          _ ≤ ‖u‖ + ‖u‖ := add_le_add h1 h2
          _ = 2 * ‖u‖ := by ring)
  have hΦ_dense : DenseRange Φ := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    rintro ⟨y, hy⟩
    have hcl : y ∈ closure ((M₁.toSubmodule ⊔ M₂.toSubmodule : Submodule ℂ H) : Set H) := hy
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    obtain ⟨z, hz, hzy⟩ := hcl ε hε
    rw [SetLike.mem_coe, Submodule.mem_sup] at hz
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
    refine ⟨Φ (WithLp.toLp 2 (⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩)), ⟨_, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hzy ⊢
    change ‖y - (z₁ + z₂)‖ < ε
    exact hzy
  have hW_le : InnerProductSpace.hilbertDim ℂ W ≤
      InnerProductSpace.hilbertDim ℂ M₁ + InnerProductSpace.hilbertDim ℂ M₂ := by
    calc InnerProductSpace.hilbertDim ℂ W
        ≤ InnerProductSpace.hilbertDim ℂ (WithLp 2 (M₁ × M₂)) :=
          Φ.hilbertDim_le_of_denseRange' hΦ_dense
      _ = InnerProductSpace.hilbertDim ℂ M₁ + InnerProductSpace.hilbertDim ℂ M₂ :=
          hilbertDim_prodLp'
  have hW_lt : InnerProductSpace.hilbertDim ℂ W < α :=
    hW_le.trans_lt (add_lt_of_aleph0_le hα hF hG)
  have hFG_le : (closedRange (F + G)).toSubmodule ≤ W.toSubmodule := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x, rfl⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.add_mem_sup
          (Submodule.le_topologicalClosure _ ⟨x, rfl⟩)
          (Submodule.le_topologicalClosure _ ⟨x, rfl⟩))
    · exact W.isClosed
  exact (hilbertDim_le_of_le hFG_le).trans_lt hW_lt

/-- $\mathcal{F}_\alpha(H)$ is closed under left multiplication by arbitrary bounded operators. -/
theorem mul_left_mem_alphaBoundedRangeSet {α : Cardinal.{u}} (A : H →L[ℂ] H)
    {F : H →L[ℂ] H} (hF : F ∈ alphaBoundedRangeSet H α) :
    A * F ∈ alphaBoundedRangeSet H α := by
  have hmap : ∀ x ∈ closedRange F, A x ∈ closedRange (A * F) := by
    intro x hx
    have himg : A x ∈ A '' closure (Set.range (F : H → H)) := ⟨x, hx, rfl⟩
    have hsub := image_closure_subset_closure_image A.continuous himg
    have hrange : A '' Set.range (F : H → H) = Set.range ((A * F : H →L[ℂ] H) : H → H) := by
      ext y
      simp
    rwa [hrange] at hsub
  let A₀ : closedRange F →L[ℂ] closedRange (A * F) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨A x, hmap x x.2⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun c x ↦ by ext; simp }
      ‖A‖ (fun x ↦ A.le_opNorm x.1)
  have hA₀_dense : DenseRange A₀ := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    rintro ⟨y, hy⟩
    have hcl : y ∈ closure (Set.range ((A * F : H →L[ℂ] H) : H → H)) := hy
    rw [Metric.mem_closure_iff] at hcl ⊢
    intro ε hε
    obtain ⟨z, ⟨x, rfl⟩, hzy⟩ := hcl ε hε
    refine ⟨A₀ ⟨F x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hzy ⊢
    change ‖y - A (F x)‖ < ε
    exact hzy
  exact (A₀.hilbertDim_le_of_denseRange' hA₀_dense).trans_lt hF

/-- $\mathcal{F}_\alpha(H)$ is closed under right multiplication by arbitrary bounded operators. -/
theorem mul_right_mem_alphaBoundedRangeSet {α : Cardinal.{u}} {F : H →L[ℂ] H}
    (hF : F ∈ alphaBoundedRangeSet H α) (B : H →L[ℂ] H) :
    F * B ∈ alphaBoundedRangeSet H α := by
  have hle : (closedRange (F * B)).toSubmodule ≤ (closedRange F).toSubmodule := by
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨x, rfl⟩
      exact Submodule.le_topologicalClosure _ ⟨B x, rfl⟩
    · exact (closedRange F).isClosed
  exact (hilbertDim_le_of_le hle).trans_lt hF

/-- $\mathcal{F}_\alpha(H)$ is closed under taking adjoints (`star`). -/
theorem star_mem_alphaBoundedRangeSet {α : Cardinal.{u}} {F : H →L[ℂ] H}
    (hF : F ∈ alphaBoundedRangeSet H α) :
    star F ∈ alphaBoundedRangeSet H α := by
  have horth : (LinearMap.range ((star F : H →L[ℂ] H) : H →ₗ[ℂ] H))ᗮ =
      LinearMap.ker (F : H →ₗ[ℂ] H) := by
    ext x
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      LinearMap.mem_ker, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hx
      refine inner_self_eq_zero (𝕜 := ℂ).mp ?_
      have h0 := hx (F x)
      rwa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at h0
    · intro hx y
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hx,
        inner_zero_right]
  have hcl_eq : (closedRange (star F)).toSubmodule = (LinearMap.ker (F : H →ₗ[ℂ] H))ᗮ := by
    rw [closedRange, ← horth, Submodule.orthogonal_orthogonal_eq_closure]
  let G : closedRange (star F) →L[ℂ] closedRange F :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨F x, Submodule.le_topologicalClosure _ ⟨x, rfl⟩⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun c x ↦ by ext; simp }
      ‖F‖ (fun x ↦ F.le_opNorm x.1)
  have hG_inj : Function.Injective G := by
    intro x y hxy
    have hsub : x.1 - y.1 ∈ LinearMap.ker (F : H →ₗ[ℂ] H) := by
      have hval : F x.1 = F y.1 := congrArg Subtype.val hxy
      simp [LinearMap.mem_ker, hval]
    have horth_mem : x.1 - y.1 ∈ (LinearMap.ker (F : H →ₗ[ℂ] H))ᗮ := by
      rw [← hcl_eq]
      exact (closedRange (star F)).toSubmodule.sub_mem x.2 y.2
    have hzero : x.1 - y.1 = 0 :=
      inner_self_eq_zero (𝕜 := ℂ).mp (horth_mem _ hsub)
    exact Subtype.ext (sub_eq_zero.mp hzero)
  exact (G.hilbertDim_le_of_injective' hG_inj).trans_lt hF

variable (H) in
/-- For every infinite cardinal $\alpha \ge \aleph_0$, $\mathcal{F}_\alpha(H)$ as a two-sided
ideal of $\mathcal{B}(H)$. -/
def alphaBoundedRangeIdeal (α : Cardinal.{u}) (hα : Cardinal.aleph0.{u} ≤ α) :
    TwoSidedIdeal (H →L[ℂ] H) :=
  TwoSidedIdeal.mk' (alphaBoundedRangeSet H α)
    (zero_mem_alphaBoundedRangeSet (Cardinal.aleph0_pos.trans_le hα))
    (add_mem_alphaBoundedRangeSet hα)
    (fun hF ↦ by simpa using smul_mem_alphaBoundedRangeSet (-1 : ℂ) hF)
    (fun hF ↦ mul_left_mem_alphaBoundedRangeSet _ hF)
    (fun hF ↦ mul_right_mem_alphaBoundedRangeSet hF _)

/-- Membership in `alphaBoundedRangeIdeal H α hα` agrees with membership in
`alphaBoundedRangeSet H α`. -/
@[simp]
theorem mem_alphaBoundedRangeIdeal_iff {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α)
    {F : H →L[ℂ] H} :
    F ∈ alphaBoundedRangeIdeal H α hα ↔ F ∈ alphaBoundedRangeSet H α := by
  simp [alphaBoundedRangeIdeal]

/-- Underlying set of `alphaBoundedRangeIdeal H α hα`. -/
theorem coe_alphaBoundedRangeIdeal {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) :
    (alphaBoundedRangeIdeal H α hα : Set (H →L[ℂ] H)) = alphaBoundedRangeSet H α :=
  Set.ext fun _ ↦ mem_alphaBoundedRangeIdeal_iff hα

/-- `alphaBoundedRangeIdeal H α hα` is closed under taking adjoints (`star`). -/
theorem star_mem_alphaBoundedRangeIdeal {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α)
    {F : H →L[ℂ] H} (hF : F ∈ alphaBoundedRangeIdeal H α hα) :
    star F ∈ alphaBoundedRangeIdeal H α hα := by
  rw [mem_alphaBoundedRangeIdeal_iff] at hF ⊢
  exact star_mem_alphaBoundedRangeSet hF

end Definitions

/-! ### 3. Spectral Characterization and Norm-Closedness of $\mathcal{K}_\alpha(H)$ -/

section SpectralCharacterization

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Shared lifting isomorphism: when a closed subspace $M \subseteq H$ is contained in
$\mathrm{ran}(T)$, the restriction of $T$ to $D = T^{-1}(M) \cap (\ker T)^\perp$ is a
topological linear isomorphism $D \simeq_L M$, yielding a bounded right factor
$R \in \mathcal{B}(H)$ with $T R = P_M$. -/
private lemma exists_closedSubmodule_equiv_and_factor (T : H →L[ℂ] H) (M : ClosedSubmodule ℂ H)
    (hMT : (M : Set H) ⊆ Set.range T) :
    ∃ D : ClosedSubmodule ℂ H, ∃ e : D ≃L[ℂ] M,
      (∀ x : D, (e x : H) = T x) ∧
      ∃ R : H →L[ℂ] H, T * R = M.toSubmodule.starProjection := by
  let Dsub : Submodule ℂ H :=
    (M.toSubmodule.comap (T : H →ₗ[ℂ] H)) ⊓ (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ
  have hDclosed : IsClosed (Dsub : Set H) :=
    (M.isClosed.preimage T.continuous).inter (LinearMap.ker (T : H →ₗ[ℂ] H)).isClosed_orthogonal
  let D : ClosedSubmodule ℂ H := ⟨Dsub, hDclosed⟩
  let T₀ : D →L[ℂ] M :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨T x, x.2.1⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun c x ↦ by ext; simp }
      ‖T‖ (fun x ↦ T.le_opNorm x.1)
  have hT₀_inj : Function.Injective T₀ := by
    intro x y hxy
    have hker : x.1 - y.1 ∈ LinearMap.ker (T : H →ₗ[ℂ] H) := by
      have hval : T x.1 = T y.1 := congrArg Subtype.val hxy
      simp [LinearMap.mem_ker, hval]
    have horth : x.1 - y.1 ∈ (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ :=
      (LinearMap.ker (T : H →ₗ[ℂ] H))ᗮ.sub_mem x.2.2 y.2.2
    have hzero : x.1 - y.1 = 0 :=
      inner_self_eq_zero (𝕜 := ℂ).mp (horth _ hker)
    exact Subtype.ext (sub_eq_zero.mp hzero)
  have hT₀_surj : Function.Surjective T₀ := by
    intro y
    obtain ⟨u, hu⟩ := hMT y.2
    let kerT := LinearMap.ker (T : H →ₗ[ℂ] H)
    have hker_orth : kerT.HasOrthogonalProjection := by
      have hcl : IsClosed (kerT : Set H) := T.isClosed_ker
      have : CompleteSpace kerT := completeSpace_coe_iff_isComplete.mpr hcl.isComplete
      infer_instance
    let u₀ : H := kerT.starProjection u
    let u₁ : H := u - u₀
    have hu₀_ker : T u₀ = 0 := by
      have hmem : u₀ ∈ kerT := kerT.starProjection_apply_mem u
      simpa [kerT] using hmem
    have hu₁_orth : u₁ ∈ kerTᗮ := by
      change u - kerT.starProjection u ∈ kerTᗮ
      exact kerT.sub_starProjection_mem_orthogonal u
    have hTu₁ : T u₁ = y := by
      simp [u₁, hu, hu₀_ker]
    have hu₁_D : u₁ ∈ D := ⟨by simp [hTu₁], hu₁_orth⟩
    exact ⟨⟨u₁, hu₁_D⟩, Subtype.ext hTu₁⟩
  let e : D ≃L[ℂ] M :=
    ContinuousLinearEquiv.ofBijective T₀
      (LinearMap.ker_eq_bot.mpr hT₀_inj) (LinearMap.range_eq_top.mpr hT₀_surj)
  have he_apply : ∀ x : D, (e x : H) = T x := fun x ↦
    congrArg Subtype.val (congrFun (ContinuousLinearEquiv.coeFn_ofBijective _ _ _) x)
  let R : H →L[ℂ] H :=
    D.toSubmodule.subtypeL.comp
      (e.symm.toContinuousLinearMap.comp M.toSubmodule.orthogonalProjectionOnto)
  have hTR : T * R = M.toSubmodule.starProjection := by
    ext x
    change T (e.symm (M.toSubmodule.orthogonalProjectionOnto x) : D).1 =
      M.toSubmodule.starProjection x
    rw [← he_apply, e.apply_symm_apply]
    rfl
  exact ⟨D, e, he_apply, R, hTR⟩

/-- Equivalence between (i) and (ii) of Luft's spectral characterization:
`T ∈ luftSet H α` iff every orthogonal projection with range in `Set.range T` has
Hilbert dimension strictly less than `α`. -/
theorem mem_luftSet_iff_forall_starProjection (α : Cardinal.{u}) (T : H →L[ℂ] H) :
    T ∈ luftSet H α ↔
      ∀ P : H →L[ℂ] H, ∀ hP : IsStarProjection P,
        (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) ⊆ Set.range T →
          InnerProductSpace.hilbertDim ℂ (closedSubmoduleOfStarProjection hP) < α := by
  constructor
  · intro hT P hP hPT
    exact hT (closedSubmoduleOfStarProjection hP) hPT
  · intro hP M hMT
    have hP_proj : IsStarProjection M.toSubmodule.starProjection := isStarProjection_starProjection
    have hrange : (LinearMap.range (M.toSubmodule.starProjection : H →ₗ[ℂ] H) : Set H) ⊆
        Set.range T := by
      simpa [M.toSubmodule.range_starProjection] using hMT
    have hdim := hP M.toSubmodule.starProjection hP_proj hrange
    have heq : closedSubmoduleOfStarProjection hP_proj = M := by
      apply ClosedSubmodule.toSubmodule_injective
      simp [closedSubmoduleOfStarProjection]
    rwa [heq] at hdim

/-- Implication (i) ⇒ (iii): if `T ∈ luftSet H α`, then every closed subspace on which `T` is
bounded below has Hilbert dimension strictly less than `α`. -/
theorem hilbertDim_lt_of_mem_luftSet_of_boundedBelow {α : Cardinal.{u}} {T : H →L[ℂ] H}
    (hT : T ∈ luftSet H α) (N : ClosedSubmodule ℂ H)
    {c : ℝ} (hc : 0 < c) (hbd : ∀ x ∈ N, c * ‖x‖ ≤ ‖T x‖) :
    InnerProductSpace.hilbertDim ℂ N < α := by
  have hMclosed : IsClosed (LinearMap.range ((T.comp N.toSubmodule.subtypeL : N →L[ℂ] H) :
      N →ₗ[ℂ] H) : Set H) := by
    refine IsSeqClosed.isClosed fun u y hu_mem hu_lim ↦ ?_
    choose x hx using hu_mem
    have hx_cauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      have hdiff : c * ‖x m - x n‖ ≤ ‖T (x m - x n : N)‖ :=
        hbd (x m - x n : N) (N.toSubmodule.sub_mem (x m).2 (x n).2)
      have hdist : dist (T (x m)) (T (x n)) < c * ε := by
        have hxm : T (x m).1 = u m := hx m
        have hxn : T (x n).1 = u n := hx n
        rw [hxm, hxn]
        exact hN₀ m hm n hn
      rw [dist_eq_norm, ← map_sub] at hdist
      have hnorm : ‖x m - x n‖ < ε :=
        lt_of_mul_lt_mul_left (hdiff.trans_lt hdist) hc.le
      simpa [dist_eq_norm] using hnorm
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hlim : Tendsto u atTop (𝓝 (T x₀)) := by
      have h := ((T.continuous.comp continuous_subtype_val).continuousAt.tendsto.comp hx₀)
      have h_eq : (fun n ↦ T (x n).1) = u := funext fun n ↦ hx n
      exact h_eq ▸ h
    exact ⟨x₀, tendsto_nhds_unique hlim hu_lim⟩
  let M : ClosedSubmodule ℂ H :=
    ⟨LinearMap.range ((T.comp N.toSubmodule.subtypeL : N →L[ℂ] H) : N →ₗ[ℂ] H), hMclosed⟩
  have hMT : (M : Set H) ⊆ Set.range T := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  have hM_lt : InnerProductSpace.hilbertDim ℂ M < α := hT M hMT
  let T₀ : N →L[ℂ] M :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ⟨T x.1, ⟨x, rfl⟩⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun r x ↦ by ext; simp }
      ‖T‖ (fun x ↦ T.le_opNorm x.1)
  have hT₀_inj : Function.Injective T₀ := by
    intro x y hxy
    have h0 : T (x.1 - y.1) = 0 := by
      have hval : T x.1 = T y.1 := congrArg Subtype.val hxy
      simp [map_sub, hval]
    have hnorm := hbd (x.1 - y.1) (N.toSubmodule.sub_mem x.2 y.2)
    rw [h0, norm_zero] at hnorm
    have hnx : ‖x.1 - y.1‖ ≤ 0 := nonpos_of_mul_nonpos_right hnorm hc
    exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp hnx))
  exact (T₀.hilbertDim_le_of_injective' hT₀_inj).trans_lt hM_lt

/-- `T† * T` is self-adjoint for every bounded linear operator `T`. -/
theorem isSelfAdjoint_adjoint_mul_self (T : H →L[ℂ] H) :
    IsSelfAdjoint (T† * T) := by
  rw [IsSelfAdjoint, star_mul]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint]

/-- Every spectral projection `ℙ_{T† T > δ}` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_spectralProjGt (T : H →L[ℂ] H) (δ : ℝ) :
    IsStarProjection (ContinuousLinearMap.spectralProjGt (T† * T)
      (isSelfAdjoint_adjoint_mul_self T) δ) :=
  ⟨ContinuousLinearMap.spectralProjGt_mul_self _ _ _,
   ContinuousLinearMap.isSelfAdjoint_spectralProjGt _ _ _⟩

/-- Implication (iii) ⇒ (iv): if `T` has Hilbert dimension `< α` on every closed bounded-below
subspace, then for every `δ > 0`, `hilbertDim ℂ (ran ℙ_{T† T > δ}) < α`. -/
theorem hilbertDim_spectralProjGt_lt_of_boundedBelow {α : Cardinal.{u}} {T : H →L[ℂ] H}
    (hbd : ∀ N : ClosedSubmodule ℂ H,
      (∃ c : ℝ, 0 < c ∧ ∀ x ∈ N, c * ‖x‖ ≤ ‖T x‖) → InnerProductSpace.hilbertDim ℂ N < α)
    {δ : ℝ} (hδ : 0 < δ) :
    InnerProductSpace.hilbertDim ℂ
      (closedSubmoduleOfStarProjection (isStarProjection_spectralProjGt T δ)) < α := by
  have hA : IsSelfAdjoint (T† * T) := isSelfAdjoint_adjoint_mul_self T
  let Pδ := ContinuousLinearMap.spectralProjGt (T† * T) hA δ
  have hPδ : IsStarProjection Pδ := isStarProjection_spectralProjGt T δ
  refine hbd (closedSubmoduleOfStarProjection hPδ) ⟨Real.sqrt δ, Real.sqrt_pos.mpr hδ, ?_⟩
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  have hPx : Pδ (Pδ y) = Pδ y := ContinuousLinearMap.spectralProjGt_apply_apply (T† * T) hA δ y
  have hle :=
    (ContinuousLinearMap.le_def.mp
      (ContinuousLinearMap.le_spectralProjGt_mul (T† * T) hA δ)).re_inner_nonneg_right (Pδ y)
  simp only [sub_apply, smul_apply, ← Complex.coe_smul,
    inner_sub_right, inner_smul_right, map_sub, RCLike.re_to_complex,
    Complex.re_ofReal_mul] at hle
  have hnorm_P : (⟪Pδ y, Pδ (Pδ y)⟫_ℂ).re = ‖Pδ y‖ ^ 2 := by
    rw [hPx]
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (Pδ y)
  have hnorm_T : (⟪Pδ y, ((T† * T) * Pδ) (Pδ y)⟫_ℂ).re = ‖T (Pδ y)‖ ^ 2 := by
    rw [mul_apply_eq_comp, hPx, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right]
    simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (T (Pδ y))
  rw [hnorm_P, hnorm_T] at hle
  have hsq : (Real.sqrt δ * ‖Pδ y‖) ^ 2 ≤ ‖T (Pδ y)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hδ.le]
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Implication (iv) ⇒ (v): if `hilbertDim ℂ (ran ℙ_{T† T > δ}) < α` for all `δ > 0`, then
`T ∈ closure (alphaBoundedRangeSet H α)`. -/
theorem mem_closure_alphaBoundedRangeSet_of_spectralProjGt {α : Cardinal.{u}} {T : H →L[ℂ] H}
    (hspec : ∀ δ : ℝ, 0 < δ →
      InnerProductSpace.hilbertDim ℂ
        (closedSubmoduleOfStarProjection (isStarProjection_spectralProjGt T δ)) < α) :
    T ∈ closure (alphaBoundedRangeSet H α) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hA : IsSelfAdjoint (T† * T) := isSelfAdjoint_adjoint_mul_self T
  let δ : ℝ := (ε / 2) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (half_pos hε)
  let Pδ := ContinuousLinearMap.spectralProjGt (T† * T) hA δ
  let Qδ := ContinuousLinearMap.spectralProjLe (T† * T) hA δ
  have hPδ : IsStarProjection Pδ := isStarProjection_spectralProjGt T δ
  let F : H →L[ℂ] H := T * Pδ
  refine ⟨F, ?_, ?_⟩
  · change InnerProductSpace.hilbertDim ℂ (closedRange F) < α
    let T₀ : closedSubmoduleOfStarProjection hPδ →L[ℂ] closedRange F :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ ⟨T x.1, by
            obtain ⟨z, hz⟩ := x.2
            refine Submodule.le_topologicalClosure _ ⟨z, ?_⟩
            change (T * Pδ) z = T x.1
            rw [mul_apply_eq_comp]
            exact congrArg T hz⟩
          map_add' := fun x y ↦ by ext; simp
          map_smul' := fun c x ↦ by ext; simp }
        ‖T‖ (fun x ↦ T.le_opNorm x.1)
    have hT₀_dense : DenseRange T₀ := by
      rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
      rintro ⟨y, hy⟩
      have hcl : y ∈ closure (Set.range (F : H → H)) := hy
      rw [Metric.mem_closure_iff] at hcl ⊢
      intro η hη
      obtain ⟨z, ⟨x, rfl⟩, hzy⟩ := hcl η hη
      refine ⟨T₀ ⟨Pδ x, ⟨x, rfl⟩⟩, ⟨_, rfl⟩, ?_⟩
      rw [dist_eq_norm] at hzy ⊢
      change ‖y - T (Pδ x)‖ < η
      exact hzy
    exact (T₀.hilbertDim_le_of_denseRange' hT₀_dense).trans_lt (hspec δ hδ)
  · rw [dist_eq_norm]
    have hsub : T - F = T * Qδ := by
      simp [F, Pδ, Qδ, ContinuousLinearMap.spectralProjGt_def, mul_sub]
    rw [hsub]
    have hbound : ‖T * Qδ‖ ≤ ε / 2 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le
      intro x
      have hcomm : Qδ * (T† * T) = (T† * T) * Qδ :=
        (ContinuousLinearMap.commute_spectralProjLe_self (T† * T) hA δ).eq
      have hQsa : IsSelfAdjoint Qδ := ContinuousLinearMap.isSelfAdjoint_spectralProjLe (T† * T) hA δ
      have hQidem : Qδ * Qδ = Qδ := ContinuousLinearMap.spectralProjLe_mul_self (T† * T) hA δ
      have hnorm_sq : ‖(T * Qδ) x‖ ^ 2 = (⟪x, ((T† * T) * Qδ) x⟫_ℂ).re := by
        calc ‖(T * Qδ) x‖ ^ 2 = ‖T (Qδ x)‖ ^ 2 := rfl
          _ = (⟪T (Qδ x), T (Qδ x)⟫_ℂ).re := by
            simpa only [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) (T (Qδ x))).symm
          _ = (⟪Qδ x, (T† * T) (Qδ x)⟫_ℂ).re := by
            rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
          _ = (⟪x, Qδ ((T† * T) (Qδ x))⟫_ℂ).re := by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint, hQsa.star_eq]
          _ = (⟪x, ((T† * T) * Qδ) x⟫_ℂ).re := by
            have hmul : Qδ * (T† * T) * Qδ = (T† * T) * Qδ := by
              rw [hcomm, mul_assoc, hQidem]
            rw [← mul_apply_eq_comp (T† * T) Qδ, ← mul_apply_eq_comp Qδ,
              ← mul_assoc, hmul]
      have hle_re := ContinuousLinearMap.re_inner_mul_spectralProjLe_le (T† * T) hA δ x
      have hQnorm : ‖Qδ x‖ ≤ ‖x‖ := by
        calc ‖Qδ x‖ ≤ ‖Qδ‖ * ‖x‖ := Qδ.le_opNorm x
          _ ≤ 1 * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (ContinuousLinearMap.norm_spectralProjLe_le_one (T† * T) hA δ) (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      have hsq : ‖(T * Qδ) x‖ ^ 2 ≤ (ε / 2 * ‖x‖) ^ 2 := by
        rw [hnorm_sq]
        calc (⟪x, ((T† * T) * Qδ) x⟫_ℂ).re ≤ δ * ‖Qδ x‖ ^ 2 := hle_re
          _ ≤ δ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hQnorm 2) hδ.le
          _ = (ε / 2 * ‖x‖) ^ 2 := by simp [δ, mul_pow]
      exact le_of_sq_le_sq hsq (mul_nonneg (half_pos hε).le (norm_nonneg x))
    exact hbound.trans_lt (half_lt_self hε)

/-- Implication (v) ⇒ (i): the Luft set $\mathcal{K}_\alpha(H)$ contains the operator-norm
closure $\overline{\mathcal{F}_\alpha(H)}$. -/
theorem closure_alphaBoundedRangeSet_subset_luftSet {α : Cardinal.{u}}
    (hα : Cardinal.aleph0.{u} ≤ α) :
    closure (alphaBoundedRangeSet H α) ⊆ luftSet H α := by
  intro T hT M hMT
  by_cases hM : M = ⊥
  · rw [hM, hilbertDim_bot_eq_zero]
    exact Cardinal.aleph0_pos.trans_le hα
  · obtain ⟨D, e, he_apply, -, -⟩ := exists_closedSubmodule_equiv_and_factor T M hMT
    have hM_sub_ne : M.toSubmodule ≠ ⊥ := fun h ↦ hM (ClosedSubmodule.toSubmodule_injective h)
    have hM_nt : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr hM_sub_ne
    have hS_ne : e.symm.toContinuousLinearMap ≠ 0 := by
      intro h0
      obtain ⟨y, hy⟩ := exists_ne (0 : M)
      have h1 : e (e.symm y) = y := e.apply_symm_apply y
      have h2 : e.symm y = 0 := by
        change e.symm.toContinuousLinearMap y = 0
        simp [h0]
      rw [h2, map_zero] at h1
      exact hy h1.symm
    have hS_pos : 0 < ‖e.symm.toContinuousLinearMap‖ := norm_pos_iff.mpr hS_ne
    let c : ℝ := ‖e.symm.toContinuousLinearMap‖⁻¹
    have hc : 0 < c := inv_pos.mpr hS_pos
    rw [Metric.mem_closure_iff] at hT
    obtain ⟨F, hF, hTF⟩ := hT c hc
    rw [dist_eq_norm] at hTF
    let F₀ : D →L[ℂ] closedRange F :=
      LinearMap.mkContinuous
        { toFun := fun x ↦ ⟨F x.1, Submodule.le_topologicalClosure _ ⟨x.1, rfl⟩⟩
          map_add' := fun x y ↦ by ext; simp
          map_smul' := fun r x ↦ by ext; simp }
        ‖F‖ (fun x ↦ F.le_opNorm x.1)
    have hF₀_inj : Function.Injective F₀ := by
      intro x y hxy
      have h0 : F (x.1 - y.1) = 0 := by
        have hval : F x.1 = F y.1 := congrArg Subtype.val hxy
        simp [map_sub, hval]
      have hcx : c * ‖x.1 - y.1‖ ≤ ‖T (x.1 - y.1)‖ := by
        have hle1 : ‖x - y‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (x - y)‖ := by
          simpa using e.symm.toContinuousLinearMap.le_opNorm (e (x - y))
        have hle2 : ‖x.1 - y.1‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T (x.1 - y.1)‖ := by
          change ‖(x - y : D)‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T ((x - y : D) : H)‖
          rw [← he_apply (x - y)]
          exact hle1
        calc c * ‖x.1 - y.1‖
            ≤ c * (‖e.symm.toContinuousLinearMap‖ * ‖T (x.1 - y.1)‖) :=
              mul_le_mul_of_nonneg_left hle2 hc.le
          _ = ‖T (x.1 - y.1)‖ := by
              rw [← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
      have hbd2 : ‖T (x.1 - y.1)‖ ≤ ‖T - F‖ * ‖x.1 - y.1‖ := by
        have hTsub : T (x.1 - y.1) = (T - F) (x.1 - y.1) := by simp [h0]
        rw [hTsub]
        exact (T - F).le_opNorm (x.1 - y.1)
      have hle_tot : c * ‖x.1 - y.1‖ ≤ ‖T - F‖ * ‖x.1 - y.1‖ := hcx.trans hbd2
      by_cases hzero : x.1 - y.1 = 0
      · exact Subtype.ext (sub_eq_zero.mp hzero)
      · have hpos_n : 0 < ‖x.1 - y.1‖ := norm_pos_iff.mpr hzero
        have hcle : c ≤ ‖T - F‖ := le_of_mul_le_mul_right hle_tot hpos_n
        exact absurd hcle (not_le_of_gt hTF)
    have hdim_eq : InnerProductSpace.hilbertDim ℂ M = InnerProductSpace.hilbertDim ℂ D :=
      e.symm.hilbertDim_eq'
    rw [hdim_eq]
    exact (F₀.hilbertDim_le_of_injective' hF₀_inj).trans_lt hF

/-- Five-way spectral and closure characterization of $\mathcal{K}_\alpha(H)$ for any infinite
cardinal $\alpha \ge \aleph_0$. -/
theorem kalpha_char_tfae {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) (T : H →L[ℂ] H) :
    List.TFAE
      [ T ∈ luftSet H α,
        ∀ P : H →L[ℂ] H, ∀ hP : IsStarProjection P,
          (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) ⊆ Set.range T →
            InnerProductSpace.hilbertDim ℂ (closedSubmoduleOfStarProjection hP) < α,
        ∀ N : ClosedSubmodule ℂ H,
          (∃ c : ℝ, 0 < c ∧ ∀ x ∈ N, c * ‖x‖ ≤ ‖T x‖) →
            InnerProductSpace.hilbertDim ℂ N < α,
        ∀ δ : ℝ, 0 < δ →
          InnerProductSpace.hilbertDim ℂ
            (closedSubmoduleOfStarProjection (isStarProjection_spectralProjGt T δ)) < α,
        T ∈ closure (alphaBoundedRangeSet H α) ] := by
  tfae_have 1 → 2 := (mem_luftSet_iff_forall_starProjection α T).mp
  tfae_have 2 → 1 := (mem_luftSet_iff_forall_starProjection α T).mpr
  tfae_have 1 → 3 := fun hT N ⟨_, hc, hbd⟩ ↦
    hilbertDim_lt_of_mem_luftSet_of_boundedBelow hT N hc hbd
  tfae_have 3 → 4 := fun hbd _ hδ ↦ hilbertDim_spectralProjGt_lt_of_boundedBelow hbd hδ
  tfae_have 4 → 5 := mem_closure_alphaBoundedRangeSet_of_spectralProjGt
  tfae_have 5 → 1 := fun hT ↦ closure_alphaBoundedRangeSet_subset_luftSet hα hT
  tfae_finish

/-- Equivalence between membership in $\mathcal{K}_\alpha(H)$ and membership in the
operator-norm closure $\overline{\mathcal{F}_\alpha(H)}$. -/
theorem mem_luftSet_iff_mem_closure_alphaBoundedRangeSet {α : Cardinal.{u}}
    (hα : Cardinal.aleph0.{u} ≤ α) (T : H →L[ℂ] H) :
    T ∈ luftSet H α ↔ T ∈ closure (alphaBoundedRangeSet H α) :=
  (kalpha_char_tfae hα T).out 1 5

variable (H) in
/-- For every infinite cardinal $\alpha \ge \aleph_0$, the **Luft ideal**
$\mathcal{K}_\alpha(H)$ as a norm-closed two-sided $*$-ideal of $\mathcal{B}(H)$. -/
def luftIdeal (α : Cardinal.{u}) (hα : Cardinal.aleph0.{u} ≤ α) : TwoSidedIdeal (H →L[ℂ] H) :=
  TwoSidedIdeal.mk' (luftSet H α)
    (by
      rw [mem_luftSet_iff_mem_closure_alphaBoundedRangeSet hα]
      exact subset_closure (zero_mem_alphaBoundedRangeSet (Cardinal.aleph0_pos.trans_le hα)))
    (by
      intro a b ha hb
      rw [mem_luftSet_iff_mem_closure_alphaBoundedRangeSet hα] at ha hb ⊢
      have hadd : a + b ∈ closure ((fun p : (H →L[ℂ] H) × (H →L[ℂ] H) ↦ p.1 + p.2) ''
          (alphaBoundedRangeSet H α ×ˢ alphaBoundedRangeSet H α)) := by
        apply image_closure_subset_closure_image continuous_add
        rw [closure_prod_eq]; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
      refine closure_mono ?_ hadd
      rintro _ ⟨⟨f, g⟩, ⟨hf, hg⟩, rfl⟩; exact add_mem_alphaBoundedRangeSet hα hf hg)
    (by
      intro a ha
      rw [mem_luftSet_iff_mem_closure_alphaBoundedRangeSet hα] at ha ⊢
      refine closure_mono ?_ (image_closure_subset_closure_image continuous_neg ⟨a, ha, rfl⟩)
      rintro _ ⟨f, hf, rfl⟩; simpa using smul_mem_alphaBoundedRangeSet (-1 : ℂ) hf)
    (by
      intro a b hb
      rw [mem_luftSet_iff_mem_closure_alphaBoundedRangeSet hα] at hb ⊢
      have hmul := image_closure_subset_closure_image
        (continuous_const.mul continuous_id : Continuous fun x : H →L[ℂ] H ↦ a * x) ⟨b, hb, rfl⟩
      refine closure_mono ?_ hmul
      rintro _ ⟨f, hf, rfl⟩; exact mul_left_mem_alphaBoundedRangeSet a hf)
    (by
      intro a b ha
      rw [mem_luftSet_iff_mem_closure_alphaBoundedRangeSet hα] at ha ⊢
      have hmul := image_closure_subset_closure_image
        (continuous_id.mul continuous_const : Continuous fun x : H →L[ℂ] H ↦ x * b) ⟨a, ha, rfl⟩
      refine closure_mono ?_ hmul
      rintro _ ⟨f, hf, rfl⟩; exact mul_right_mem_alphaBoundedRangeSet hf b)

/-- Membership in `luftIdeal H α hα` agrees with membership in `luftSet H α`. -/
@[simp]
theorem mem_luftIdeal_iff {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) {T : H →L[ℂ] H} :
    T ∈ luftIdeal H α hα ↔ T ∈ luftSet H α := by
  simp [luftIdeal]

/-- Underlying set of `luftIdeal H α hα`. -/
theorem coe_luftIdeal {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) :
    (luftIdeal H α hα : Set (H →L[ℂ] H)) = luftSet H α :=
  Set.ext fun _ ↦ mem_luftIdeal_iff hα

/-- $\mathcal{K}_\alpha(H) = \overline{\mathcal{F}_\alpha(H)}$ as subsets of $\mathcal{B}(H)$. -/
theorem coe_luftIdeal_eq_closure_alphaBoundedRangeSet {α : Cardinal.{u}}
    (hα : Cardinal.aleph0.{u} ≤ α) :
    (luftIdeal H α hα : Set (H →L[ℂ] H)) = closure (alphaBoundedRangeSet H α) := by
  ext T
  rw [SetLike.mem_coe, mem_luftIdeal_iff, mem_luftSet_iff_mem_closure_alphaBoundedRangeSet hα]

/-- Every Luft ideal $\mathcal{K}_\alpha(H)$ ($\alpha \ge \aleph_0$) is norm-closed in
$\mathcal{B}(H)$. -/
theorem isClosed_luftIdeal {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) :
    IsClosed (luftIdeal H α hα : Set (H →L[ℂ] H)) := by
  rw [coe_luftIdeal_eq_closure_alphaBoundedRangeSet hα]
  exact isClosed_closure

/-- Every Luft ideal $\mathcal{K}_\alpha(H)$ ($\alpha \ge \aleph_0$) is closed under adjoints
(`star`). -/
theorem star_mem_luftIdeal {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) {T : H →L[ℂ] H}
    (hT : T ∈ luftIdeal H α hα) :
    star T ∈ luftIdeal H α hα := by
  rw [mem_luftIdeal_iff, mem_luftSet_iff_mem_closure_alphaBoundedRangeSet hα] at hT ⊢
  have hstar := image_closure_subset_closure_image continuous_star ⟨T, hT, rfl⟩
  refine closure_mono ?_ hstar
  rintro _ ⟨f, hf, rfl⟩
  exact star_mem_alphaBoundedRangeSet hf

/-- Identification $\mathcal{K}_{\aleph_0}(H) = \mathcal{K}(H)$ with the compact operator ideal. -/
theorem luftIdeal_aleph0_eq_compactTwoSidedIdeal :
    luftIdeal H Cardinal.aleph0 le_rfl = ContinuousLinearMap.compactTwoSidedIdeal ℂ H := by
  apply TwoSidedIdeal.ext
  intro T
  change T ∈ (luftIdeal H Cardinal.aleph0 le_rfl : Set (H →L[ℂ] H)) ↔
    T ∈ (ContinuousLinearMap.compactTwoSidedIdeal ℂ H : Set (H →L[ℂ] H))
  rw [coe_luftIdeal_eq_closure_alphaBoundedRangeSet le_rfl,
    ContinuousLinearMap.coe_compactTwoSidedIdeal_eq_closure_hasFiniteRange H]
  have hset : alphaBoundedRangeSet H Cardinal.aleph0 =
      {R : H →L[ℂ] H | (R : H →ₗ[ℂ] H).HasFiniteRange} := by
    ext F
    simp only [alphaBoundedRangeSet, Set.mem_ofPred_eq,
      InnerProductSpace.hilbertDim_lt_aleph0_iff_finiteDimensional]
    constructor
    · intro hfin
      have hle : LinearMap.range (F : H →ₗ[ℂ] H) ≤ (closedRange F).toSubmodule :=
        Submodule.le_topologicalClosure _
      have : FiniteDimensional ℂ (LinearMap.range (F : H →ₗ[ℂ] H)) :=
        Submodule.finiteDimensional_of_le hle
      exact (Submodule.fg_iff_finiteDimensional _).mpr this
    · intro hfg
      have : FiniteDimensional ℂ (LinearMap.range (F : H →ₗ[ℂ] H)) := .of_fg hfg
      have hclosed : IsClosed (LinearMap.range (F : H →ₗ[ℂ] H) : Set H) :=
        (LinearMap.range (F : H →ₗ[ℂ] H)).isClosed_of_finiteDimensional
      have hcl_eq : (closedRange F).toSubmodule = LinearMap.range (F : H →ₗ[ℂ] H) :=
        hclosed.submodule_topologicalClosure_eq
      change FiniteDimensional ℂ (closedRange F).toSubmodule
      rw [hcl_eq]
      exact this
  rw [hset]

/-- Criterion for exhaustion: $\mathcal{K}_\alpha(H) = \mathcal{B}(H)$ if and only if
$\dim_{\mathrm{Hilb}}(H) < \alpha$. -/
theorem luftIdeal_eq_top_iff {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) :
    luftIdeal H α hα = ⊤ ↔ InnerProductSpace.hilbertDim ℂ H < α := by
  constructor
  · intro htop
    have h1 : (1 : H →L[ℂ] H) ∈ luftIdeal H α hα := by rw [htop]; trivial
    rw [mem_luftIdeal_iff] at h1
    have hsub : ((⊤ : ClosedSubmodule ℂ H) : Set H) ⊆ Set.range ((1 : H →L[ℂ] H) : H → H) := by
      intro x _
      exact ⟨x, rfl⟩
    have hlt := h1 (⊤ : ClosedSubmodule ℂ H) hsub
    have heq : InnerProductSpace.hilbertDim ℂ (⊤ : ClosedSubmodule ℂ H) =
        InnerProductSpace.hilbertDim ℂ H := by
      let e : (⊤ : ClosedSubmodule ℂ H) ≃L[ℂ] H :=
        ContinuousLinearEquiv.ofBijective (⊤ : ClosedSubmodule ℂ H).toSubmodule.subtypeL
          (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
          (LinearMap.range_eq_top.mpr fun x ↦ ⟨⟨x, trivial⟩, rfl⟩)
      exact e.hilbertDim_eq'
    rwa [heq] at hlt
  · intro hdim
    rw [← TwoSidedIdeal.one_mem_iff, mem_luftIdeal_iff]
    intro M _
    have hle : InnerProductSpace.hilbertDim ℂ M ≤ InnerProductSpace.hilbertDim ℂ H :=
      M.toSubmodule.hilbertDim_le
    exact hle.trans_lt hdim

end SpectralCharacterization

/-! ### 4. Projection Dimension Realization, Ideal Transfer, and Strict Hierarchy -/

section Hierarchy

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Subspace dimension realization: for every cardinal $\beta \le \dim_{\mathrm{Hilb}}(H)$,
there exists a closed linear subspace $M \subseteq H$ with $\dim_{\mathrm{Hilb}}(M) = \beta$. -/
theorem exists_closedSubmodule_hilbertDim_eq {β : Cardinal.{u}}
    (hβ : β ≤ InnerProductSpace.hilbertDim ℂ H) :
    ∃ M : ClosedSubmodule ℂ H, InnerProductSpace.hilbertDim ℂ M = β := by
  let Λ := (exists_hilbertBasis ℂ H).choose
  let b : HilbertBasis Λ ℂ H := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hΛ : Cardinal.mk Λ = InnerProductSpace.hilbertDim ℂ H := b.card_eq_hilbertDim'
  rw [← hΛ] at hβ
  obtain ⟨J, hJ⟩ := Cardinal.le_mk_iff_exists_set.mp hβ
  let Msub : Submodule ℂ H := (Submodule.span ℂ (b '' J)).topologicalClosure
  let M : ClosedSubmodule ℂ H := ⟨Msub, Submodule.isClosed_topologicalClosure _⟩
  refine ⟨M, ?_⟩
  let v : J → M := fun j ↦ ⟨b j.1, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨j.1, j.2, rfl⟩)⟩
  have hv_ortho : Orthonormal ℂ v := by
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hne ↦ ?_⟩
    · change ‖b j.1‖ = 1; exact b.orthonormal.1 j.1
    · change ⟪b j₁.1, b j₂.1⟫_ℂ = 0
      exact b.orthonormal.2 (fun h ↦ hne (Subtype.ext h))
  have hv_orth_bot : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hx_orth : (x : H) ∈ (Submodule.span ℂ (b '' J))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, hj, rfl⟩ := hz
        change ⟪b j, (x : H)⟫_ℂ = 0
        exact hx (v ⟨j, hj⟩) (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
      | zero => simp
      | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
      | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
    have hx_cl : (x : H) ∈ (Submodule.span ℂ (b '' J))ᗮᗮ := by
      rw [Submodule.orthogonal_orthogonal_eq_closure]
      exact x.2
    rw [Submodule.mem_bot]
    exact Subtype.ext (inner_self_eq_zero (𝕜 := ℂ).mp (hx_cl (x : H) hx_orth))
  let bM : HilbertBasis J ℂ M := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_orth_bot
  rw [← bM.card_eq_hilbertDim', hJ]

/-- Ideal transfer for projections: if $I \trianglelefteq \mathcal{B}(H)$ is a two-sided ideal,
$P_M \in I$, and $\dim_{\mathrm{Hilb}}(K) \le \dim_{\mathrm{Hilb}}(M)$, then $P_K \in I$. -/
theorem starProjection_mem_of_hilbertDim_le {I : TwoSidedIdeal (H →L[ℂ] H)}
    {K M : ClosedSubmodule ℂ H} (hPM : M.toSubmodule.starProjection ∈ I)
    (hKM : InnerProductSpace.hilbertDim ℂ K ≤ InnerProductSpace.hilbertDim ℂ M) :
    K.toSubmodule.starProjection ∈ I := by
  let ι := (exists_hilbertBasis ℂ K).choose
  let e : HilbertBasis ι ℂ K := (exists_hilbertBasis ℂ K).choose_spec.choose
  let κ := (exists_hilbertBasis ℂ M).choose
  let f : HilbertBasis κ ℂ M := (exists_hilbertBasis ℂ M).choose_spec.choose
  have hcard : Cardinal.mk ι ≤ Cardinal.mk κ := by
    rwa [e.card_eq_hilbertDim', f.card_eq_hilbertDim']
  obtain ⟨φ⟩ := Cardinal.lift_mk_le'.{u, u}.mp (by simpa using hcard)
  have hf_comp : Orthonormal ℂ (f ∘ φ) := f.orthonormal.comp φ φ.injective
  let V₀ : K →ₗᵢ[ℂ] M :=
    hf_comp.orthogonalFamily.linearIsometry.comp e.repr.toLinearIsometry
  let V : H →L[ℂ] H :=
    M.toSubmodule.subtypeL.comp
      (V₀.toContinuousLinearMap.comp K.toSubmodule.orthogonalProjectionOnto)
  have hfac : star V * M.toSubmodule.starProjection * V = K.toSubmodule.starProjection := by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    have hVx : V x ∈ M.toSubmodule := (V₀ (K.toSubmodule.orthogonalProjectionOnto x)).2
    have hPM_Vx : M.toSubmodule.starProjection (V x) = V x :=
      M.toSubmodule.starProjection_eq_self_iff.mpr hVx
    have hK_orth : ⟪y - K.toSubmodule.starProjection y, K.toSubmodule.starProjection x⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((K.toSubmodule.sub_starProjection_mem_orthogonal y)
        (K.toSubmodule.starProjection x) (K.toSubmodule.starProjection_apply_mem x))
    calc ⟪y, (star V * M.toSubmodule.starProjection * V) x⟫_ℂ
        = ⟪V y, M.toSubmodule.starProjection (V x)⟫_ℂ := by
          rw [mul_apply_eq_comp, mul_apply_eq_comp,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪V y, V x⟫_ℂ := by rw [hPM_Vx]
      _ = ⟪V₀ (K.toSubmodule.orthogonalProjectionOnto y),
            V₀ (K.toSubmodule.orthogonalProjectionOnto x)⟫_ℂ := rfl
      _ = ⟪K.toSubmodule.orthogonalProjectionOnto y,
            K.toSubmodule.orthogonalProjectionOnto x⟫_ℂ :=
          V₀.inner_map_map _ _
      _ = ⟪(K.toSubmodule.starProjection y : H), (K.toSubmodule.starProjection x : H)⟫_ℂ := rfl
      _ = ⟪y, K.toSubmodule.starProjection x⟫_ℂ := by
          rw [inner_sub_left, sub_eq_zero] at hK_orth
          exact hK_orth.symm
  rw [← hfac]
  exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hPM)

variable (H) in
/-- Upper threshold cardinal
$\alpha_{\max}(H) \coloneqq \max(\aleph_0, (\dim_{\mathrm{Hilb}}(H))^+)$. -/
@[expose] def luftAlphaMax : Cardinal.{u} :=
  max Cardinal.aleph0.{u} (Order.succ (InnerProductSpace.hilbertDim ℂ H))

/-- Formula for `luftAlphaMax H`. -/
theorem luftAlphaMax_eq :
    luftAlphaMax H = max Cardinal.aleph0.{u} (Order.succ (InnerProductSpace.hilbertDim ℂ H)) :=
  rfl

theorem aleph0_le_luftAlphaMax : Cardinal.aleph0.{u} ≤ luftAlphaMax H :=
  le_max_left _ _

theorem hilbertDim_lt_luftAlphaMax : InnerProductSpace.hilbertDim ℂ H < luftAlphaMax H :=
  (Order.lt_succ _).trans_le (le_max_right _ _)

/-- Monotonicity of the Luft ideal hierarchy: $\alpha \le \beta \implies
\mathcal{K}_\alpha(H) \subseteq \mathcal{K}_\beta(H)$. -/
theorem luftIdeal_mono {α β : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α)
    (hβ : Cardinal.aleph0.{u} ≤ β) (hαβ : α ≤ β) :
    luftIdeal H α hα ≤ luftIdeal H β hβ := by
  intro T hT
  rw [mem_luftIdeal_iff] at hT ⊢
  exact fun M hMT ↦ (hT M hMT).trans_le hαβ

/-- Strictness of the Luft ideal hierarchy: if $\alpha < \beta$ and
$\alpha \le \dim_{\mathrm{Hilb}}(H)$, then
$\mathcal{K}_\alpha(H) \subsetneq \mathcal{K}_\beta(H)$. -/
theorem luftIdeal_strict_ssubset {α β : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α)
    (hβ : Cardinal.aleph0.{u} ≤ β) (hαβ : α < β)
    (hH : α ≤ InnerProductSpace.hilbertDim ℂ H) :
    luftIdeal H α hα < luftIdeal H β hβ := by
  refine lt_of_le_of_ne (luftIdeal_mono hα hβ hαβ.le) ?_
  intro heq
  obtain ⟨M, hM_dim⟩ := exists_closedSubmodule_hilbertDim_eq hH
  let PM : H →L[ℂ] H := M.toSubmodule.starProjection
  have hPM_mem : PM ∈ luftIdeal H β hβ := by
    rw [mem_luftIdeal_iff]
    intro N hNM
    have hle : N.toSubmodule ≤ M.toSubmodule := by
      intro x hx
      obtain ⟨z, hz⟩ := hNM hx
      rw [← hz]
      exact M.toSubmodule.starProjection_apply_mem z
    exact (hilbertDim_le_of_le hle).trans_lt (hM_dim.symm ▸ hαβ)
  have hPM_not : PM ∉ luftIdeal H α hα := by
    rw [mem_luftIdeal_iff]
    intro hmem
    have hsub : (M : Set H) ⊆ Set.range PM := by
      intro x hx
      exact ⟨x, M.toSubmodule.starProjection_eq_self_iff.mpr hx⟩
    have hlt := hmem M hsub
    rw [hM_dim] at hlt
    exact lt_irrefl α hlt
  rw [← heq] at hPM_mem
  exact hPM_not hPM_mem

/-- Truncation identity: $\mathcal{K}_\alpha(H) = \mathcal{K}_{\min(\alpha, \alpha_{\max}(H))}(H)$
for every $\alpha \ge \aleph_0$. -/
theorem luftIdeal_eq_min_luftAlphaMax {α : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α) :
    luftIdeal H α hα =
      luftIdeal H (min α (luftAlphaMax H)) (le_min hα (aleph0_le_luftAlphaMax)) := by
  by_cases hle : α ≤ luftAlphaMax H
  · simp [min_eq_left hle]
  · have hlt : luftAlphaMax H < α := lt_of_not_ge hle
    have hdim1 : InnerProductSpace.hilbertDim ℂ H < α := hilbertDim_lt_luftAlphaMax.trans hlt
    have hdim2 : InnerProductSpace.hilbertDim ℂ H < luftAlphaMax H := hilbertDim_lt_luftAlphaMax
    have htop1 : luftIdeal H α hα = ⊤ := (luftIdeal_eq_top_iff hα).mpr hdim1
    have htop2 : luftIdeal H (luftAlphaMax H) aleph0_le_luftAlphaMax = ⊤ :=
      (luftIdeal_eq_top_iff aleph0_le_luftAlphaMax).mpr hdim2
    simp only [min_eq_right hlt.le, htop1, htop2]

/-- Order-embedding property on $[\aleph_0, \alpha_{\max}(H)]$:
$\mathcal{K}_\alpha(H) \le \mathcal{K}_\beta(H) \iff \alpha \le \beta$. -/
theorem luftIdeal_le_iff {α β : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α)
    (hβ : Cardinal.aleph0.{u} ≤ β) (hα_max : α ≤ luftAlphaMax H)
    (_hβ_max : β ≤ luftAlphaMax H) :
    luftIdeal H α hα ≤ luftIdeal H β hβ ↔ α ≤ β := by
  refine ⟨fun hle ↦ ?_, luftIdeal_mono hα hβ⟩
  by_contra! hβα
  have hmax_gt : Cardinal.aleph0.{u} < Order.succ (InnerProductSpace.hilbertDim ℂ H) := by
    have h1 : Cardinal.aleph0.{u} < luftAlphaMax H := hβ.trans_lt (hβα.trans_le hα_max)
    by_contra! hle'
    have heq : luftAlphaMax H = Cardinal.aleph0.{u} := max_eq_left hle'
    exact lt_irrefl _ (heq ▸ h1)
  have hmax_eq : luftAlphaMax H = Order.succ (InnerProductSpace.hilbertDim ℂ H) :=
    max_eq_right hmax_gt.le
  have hβ_lt_succ : β < Order.succ (InnerProductSpace.hilbertDim ℂ H) :=
    hβα.trans_le (hmax_eq ▸ hα_max)
  have hβ_le_dim : β ≤ InnerProductSpace.hilbertDim ℂ H := Order.lt_succ_iff.mp hβ_lt_succ
  have hss := luftIdeal_strict_ssubset hβ hα hβα hβ_le_dim
  exact not_le_of_gt hss hle

/-- Injectivity on $[\aleph_0, \alpha_{\max}(H)]$:
$\mathcal{K}_\alpha(H) = \mathcal{K}_\beta(H) \iff \alpha = \beta$. -/
theorem luftIdeal_eq_iff {α β : Cardinal.{u}} (hα : Cardinal.aleph0.{u} ≤ α)
    (hβ : Cardinal.aleph0.{u} ≤ β) (hα_max : α ≤ luftAlphaMax H)
    (hβ_max : β ≤ luftAlphaMax H) :
    luftIdeal H α hα = luftIdeal H β hβ ↔ α = β := by
  simp only [le_antisymm_iff, luftIdeal_le_iff hα hβ hα_max hβ_max,
    luftIdeal_le_iff hβ hα hβ_max hα_max]

end Hierarchy

/-! ### 5. Luft's Characterization of Norm-Closed Two-Sided Ideals of $\mathcal{B}(H)$ -/

section Classification

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def idealDimSet (I : TwoSidedIdeal (H →L[ℂ] H)) : Set Cardinal.{u} :=
  {κ : Cardinal.{u} | Cardinal.aleph0.{u} ≤ κ ∧ κ ≤ luftAlphaMax H ∧
    ∀ M : ClosedSubmodule ℂ H, M.toSubmodule.starProjection ∈ I →
      InnerProductSpace.hilbertDim ℂ M < κ}

private lemma luftAlphaMax_mem_idealDimSet (I : TwoSidedIdeal (H →L[ℂ] H)) :
    luftAlphaMax H ∈ idealDimSet I :=
  ⟨aleph0_le_luftAlphaMax, le_rfl, fun M _ ↦
    M.toSubmodule.hilbertDim_le.trans_lt hilbertDim_lt_luftAlphaMax⟩

/-- The canonical cardinal invariant $\alpha(I) \in [\aleph_0, \alpha_{\max}(H)]$ associated to
a two-sided ideal $I \trianglelefteq \mathcal{B}(H)$. -/
def luftIdealIndex (I : TwoSidedIdeal (H →L[ℂ] H)) : Cardinal.{u} :=
  sInf (idealDimSet I)

private lemma luftIdealIndex_mem_idealDimSet (I : TwoSidedIdeal (H →L[ℂ] H)) :
    luftIdealIndex I ∈ idealDimSet I :=
  csInf_mem ⟨luftAlphaMax H, luftAlphaMax_mem_idealDimSet I⟩

theorem aleph0_le_luftIdealIndex (I : TwoSidedIdeal (H →L[ℂ] H)) :
    Cardinal.aleph0.{u} ≤ luftIdealIndex I :=
  (luftIdealIndex_mem_idealDimSet I).1

theorem luftIdealIndex_le_luftAlphaMax (I : TwoSidedIdeal (H →L[ℂ] H)) :
    luftIdealIndex I ≤ luftAlphaMax H :=
  (luftIdealIndex_mem_idealDimSet I).2.1

/-- **Luft's classification theorem**: every nonzero norm-closed two-sided ideal
$I \trianglelefteq \mathcal{B}(H)$ equals $\mathcal{K}_{\alpha(I)}(H)$. -/
theorem eq_luftIdeal_luftIdealIndex {I : TwoSidedIdeal (H →L[ℂ] H)}
    (hI : I ≠ ⊥) (hI_cl : IsClosed (I : Set (H →L[ℂ] H))) :
    I = luftIdeal H (luftIdealIndex I) (aleph0_le_luftIdealIndex I) := by
  let α := luftIdealIndex I
  have hα_mem := luftIdealIndex_mem_idealDimSet I
  have hα : Cardinal.aleph0.{u} ≤ α := hα_mem.1
  apply le_antisymm
  · intro T hT
    rw [mem_luftIdeal_iff]
    intro M hMT
    obtain ⟨-, -, -, R, hTR⟩ := exists_closedSubmodule_equiv_and_factor T M hMT
    have hPM : M.toSubmodule.starProjection ∈ I := by
      rw [← hTR]
      exact I.mul_mem_right _ _ hT
    exact hα_mem.2.2 M hPM
  · change (luftIdeal H α hα : Set (H →L[ℂ] H)) ⊆ (I : Set (H →L[ℂ] H))
    rw [coe_luftIdeal_eq_closure_alphaBoundedRangeSet hα]
    refine closure_minimal (fun F hF ↦ ?_) hI_cl
    let K := closedRange F
    have hKF : K.toSubmodule.starProjection * F = F := by
      ext x
      have hFx : F x ∈ K.toSubmodule := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
      exact K.toSubmodule.starProjection_eq_self_iff.mpr hFx
    have hPK : K.toSubmodule.starProjection ∈ I := by
      by_cases hK_fin : InnerProductSpace.hilbertDim ℂ K < Cardinal.aleph0.{u}
      · have : FiniteDimensional ℂ K :=
          InnerProductSpace.hilbertDim_lt_aleph0_iff_finiteDimensional.mp hK_fin
        have hfr : (K.toSubmodule.starProjection : H →ₗ[ℂ] H).HasFiniteRange := by
          have hfin_range : FiniteDimensional ℂ
              (LinearMap.range (K.toSubmodule.starProjection : H →ₗ[ℂ] H)) := by
            rw [K.toSubmodule.range_starProjection]
            exact this
          exact (Submodule.fg_iff_finiteDimensional _).mpr hfin_range
        exact ContinuousLinearMap.mem_of_hasFiniteRange_of_ne_bot hI hfr
      · have hK_inf : Cardinal.aleph0.{u} ≤ InnerProductSpace.hilbertDim ℂ K :=
          le_of_not_gt hK_fin
        have hK_lt : InnerProductSpace.hilbertDim ℂ K < α := hF
        have hK_not : InnerProductSpace.hilbertDim ℂ K ∉ idealDimSet I := by
          intro hmem
          exact not_le_of_gt hK_lt (csInf_le (OrderBot.bddBelow _) hmem)
        have hK_le_max : InnerProductSpace.hilbertDim ℂ K ≤ luftAlphaMax H :=
          K.toSubmodule.hilbertDim_le.trans hilbertDim_lt_luftAlphaMax.le
        simp only [idealDimSet, Set.mem_ofPred_eq, hK_inf, hK_le_max, true_and, not_forall,
          not_lt] at hK_not
        obtain ⟨M, hPM, hKM⟩ := hK_not
        exact starProjection_mem_of_hilbertDim_le hPM hKM
    rw [← hKF]
    exact I.mul_mem_right _ _ hPK

/-- Existence and uniqueness of the Luft cardinal index $\alpha \in [\aleph_0, \alpha_{\max}(H)]$
for every nonzero norm-closed two-sided ideal of $\mathcal{B}(H)$. -/
theorem existsUnique_eq_luftIdeal {I : TwoSidedIdeal (H →L[ℂ] H)}
    (hI : I ≠ ⊥) (hI_cl : IsClosed (I : Set (H →L[ℂ] H))) :
    ∃! α : Cardinal.{u}, ∃ hα : Cardinal.aleph0.{u} ≤ α, α ≤ luftAlphaMax H ∧
      I = luftIdeal H α hα := by
  refine ⟨luftIdealIndex I,
    ⟨aleph0_le_luftIdealIndex I, luftIdealIndex_le_luftAlphaMax I,
      eq_luftIdeal_luftIdealIndex hI hI_cl⟩, ?_⟩
  rintro β ⟨hβ, hβ_max, hIβ⟩
  have hEq : luftIdeal H β hβ =
      luftIdeal H (luftIdealIndex I) (aleph0_le_luftIdealIndex I) := by
    rw [← hIβ, ← eq_luftIdeal_luftIdealIndex hI hI_cl]
  exact (luftIdeal_eq_iff hβ (aleph0_le_luftIdealIndex I) hβ_max
    (luftIdealIndex_le_luftAlphaMax I)).mp hEq

private lemma luftIdeal_ne_bot [Nontrivial H] {α : Cardinal.{u}}
    (hα : Cardinal.aleph0.{u} ≤ α) : luftIdeal H α hα ≠ ⊥ := by
  intro hbot
  have hle : ContinuousLinearMap.compactTwoSidedIdeal ℂ H ≤ luftIdeal H α hα := by
    rw [← luftIdeal_aleph0_eq_compactTwoSidedIdeal]
    exact luftIdeal_mono le_rfl hα hα
  rw [hbot, le_bot_iff] at hle
  exact ContinuousLinearMap.compactTwoSidedIdeal_ne_bot hle

variable (H) in
/-- Order isomorphism between $[\aleph_0, \alpha_{\max}(H)]$ and the poset of all nonzero
norm-closed two-sided ideals of $\mathcal{B}(H)$ when $H \neq \{0\}$. -/
def luftIdealOrderIso [Nontrivial H] :
    Set.Icc Cardinal.aleph0.{u} (luftAlphaMax H) ≃o
      {I : TwoSidedIdeal (H →L[ℂ] H) // I ≠ ⊥ ∧ IsClosed (I : Set (H →L[ℂ] H))} where
  toFun α :=
    ⟨luftIdeal H α.1 α.2.1, luftIdeal_ne_bot (H := H) α.2.1, isClosed_luftIdeal α.2.1⟩
  invFun I :=
    ⟨luftIdealIndex I.1, aleph0_le_luftIdealIndex I.1, luftIdealIndex_le_luftAlphaMax I.1⟩
  left_inv α := by
    ext
    have hEq := (eq_luftIdeal_luftIdealIndex
      (luftIdeal_ne_bot (H := H) α.2.1) (isClosed_luftIdeal α.2.1)).symm
    exact (luftIdeal_eq_iff (aleph0_le_luftIdealIndex _) α.2.1
      (luftIdealIndex_le_luftAlphaMax _) α.2.2).mp hEq
  right_inv I := by
    ext x; exact SetLike.ext_iff.mp (eq_luftIdeal_luftIdealIndex I.2.1 I.2.2).symm x
  map_rel_iff' {α β} := by
    change luftIdeal H α.1 α.2.1 ≤ luftIdeal H β.1 β.2.1 ↔ α.1 ≤ β.1
    exact luftIdeal_le_iff α.2.1 β.2.1 α.2.2 β.2.2

/-- Forward evaluation of `luftIdealOrderIso`. -/
@[simp]
theorem luftIdealOrderIso_apply [Nontrivial H]
    (α : Set.Icc Cardinal.aleph0.{u} (luftAlphaMax H)) :
    (luftIdealOrderIso H α).1 = luftIdeal H α.1 α.2.1 := by
  rfl

/-- Inverse evaluation of `luftIdealOrderIso`. -/
@[simp]
theorem luftIdealOrderIso_symm_apply [Nontrivial H]
    (I : {I : TwoSidedIdeal (H →L[ℂ] H) // I ≠ ⊥ ∧ IsClosed (I : Set (H →L[ℂ] H))}) :
    ((luftIdealOrderIso H).symm I).1 = luftIdealIndex I.1 := by
  rfl

end Classification

/-! ### 6. Separable Calkin Dichotomy, Strict Non-Separable Hierarchy, and Sharpness -/

section CorollariesAndWitnesses

universe u

/-- **Separable Calkin dichotomy**: when $\dim_{\mathrm{Hilb}}(H) = \aleph_0$, the only nonzero
norm-closed two-sided ideals of $\mathcal{B}(H)$ are $\mathcal{K}(H)$ and $\mathcal{B}(H)$. -/
theorem calkin_dichotomy_of_hilbertDim_eq_aleph0 {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (hH : InnerProductSpace.hilbertDim ℂ H = Cardinal.aleph0.{u})
    {I : TwoSidedIdeal (H →L[ℂ] H)} (hI : I ≠ ⊥) (hI_cl : IsClosed (I : Set (H →L[ℂ] H))) :
    I = ContinuousLinearMap.compactTwoSidedIdeal ℂ H ∨ I = ⊤ := by
  have hmax : luftAlphaMax H = Order.succ Cardinal.aleph0.{u} := by
    rw [luftAlphaMax_eq, hH]; exact max_eq_right (Order.le_succ _)
  have hα_ge := aleph0_le_luftIdealIndex I
  have hα_le : luftIdealIndex I ≤ Order.succ Cardinal.aleph0.{u} := by
    rw [← hmax]; exact luftIdealIndex_le_luftAlphaMax I
  have hEq := eq_luftIdeal_luftIdealIndex hI hI_cl
  rcases Order.le_succ_iff_eq_or_le.mp hα_le with hsucc | hle_aleph0
  · refine Or.inr ?_
    rw [hEq, luftIdeal_eq_top_iff, hH, hsucc]; exact Order.lt_succ _
  · have haleph0 : luftIdealIndex I = Cardinal.aleph0.{u} := le_antisymm hle_aleph0 hα_ge
    refine Or.inl ?_
    rw [hEq]
    have hcast : luftIdeal H (luftIdealIndex I) hα_ge =
        luftIdeal H Cardinal.aleph0.{u} le_rfl := by congr 1
    rw [hcast, luftIdeal_aleph0_eq_compactTwoSidedIdeal]

/-- Non-separable strict chain witness on $H = \ell^2(\mathcal{P}(\mathbb{N}), \mathbb{C})$:
$\{0\} < \mathcal{K}(H) < \mathcal{K}_{\aleph_1}(H) < \mathcal{B}(H)$. -/
theorem strict_ideal_chain_lp_set_nat :
    (⊥ : TwoSidedIdeal (lp (fun _ : Set ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Set ℕ ↦ ℂ) 2)) <
      ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : Set ℕ ↦ ℂ) 2) ∧
    ContinuousLinearMap.compactTwoSidedIdeal ℂ (lp (fun _ : Set ℕ ↦ ℂ) 2) <
      luftIdeal (lp (fun _ : Set ℕ ↦ ℂ) 2) (Order.succ Cardinal.aleph0) (Order.le_succ _) ∧
    luftIdeal (lp (fun _ : Set ℕ ↦ ℂ) 2) (Order.succ Cardinal.aleph0) (Order.le_succ _) < ⊤ := by
  let H := lp (fun _ : Set ℕ ↦ ℂ) 2
  let b : HilbertBasis (Set ℕ) ℂ H := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hdim : InnerProductSpace.hilbertDim ℂ H = 2 ^ Cardinal.aleph0 := by
    rw [← b.card_eq_hilbertDim', Cardinal.mk_set, Cardinal.mk_nat]
  have haleph0_lt : Cardinal.aleph0 < InnerProductSpace.hilbertDim ℂ H := by
    rw [hdim]; exact Cardinal.cantor Cardinal.aleph0
  have hsucc_le : Order.succ Cardinal.aleph0 ≤ InnerProductSpace.hilbertDim ℂ H :=
    Order.succ_le_of_lt haleph0_lt
  have hNontriv : Nontrivial H := by
    refine ⟨⟨b ∅, b Set.univ, fun h ↦ ?_⟩⟩
    have h0 : ‖b ∅ - b Set.univ‖ = 0 := by rw [h, sub_self, norm_zero]
    have hne : (∅ : Set ℕ) ≠ Set.univ := fun h ↦ absurd (Set.ext_iff.mp h 0) (by simp)
    have hsq : ‖b ∅ - b Set.univ‖ ^ 2 = 2 := by
      rw [@norm_sub_sq ℂ, b.orthonormal.1 ∅, b.orthonormal.1 Set.univ, b.orthonormal.2 hne]
      norm_num
    have h2 : ‖b ∅ - b Set.univ‖ = Real.sqrt 2 := by rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [h2] at h0; exact (Real.sqrt_pos.mpr (by norm_num)).ne' h0
  have hbot_lt : (⊥ : TwoSidedIdeal (H →L[ℂ] H)) <
      ContinuousLinearMap.compactTwoSidedIdeal ℂ H :=
    bot_lt_iff_ne_bot.mpr ContinuousLinearMap.compactTwoSidedIdeal_ne_bot
  have h1_lt : ContinuousLinearMap.compactTwoSidedIdeal ℂ H <
      luftIdeal H (Order.succ Cardinal.aleph0) (Order.le_succ _) := by
    rw [← luftIdeal_aleph0_eq_compactTwoSidedIdeal]
    exact luftIdeal_strict_ssubset le_rfl (Order.le_succ _)
      (Order.lt_succ Cardinal.aleph0) haleph0_lt.le
  have h2_lt : luftIdeal H (Order.succ Cardinal.aleph0) (Order.le_succ _) < ⊤ :=
    lt_top_iff_ne_top.mpr ((luftIdeal_eq_top_iff (Order.le_succ _)).not.mpr (not_lt_of_ge hsucc_le))
  exact ⟨hbot_lt, h1_lt, h2_lt⟩

/-- Sharpness of $\alpha \ge \aleph_0$: on $\mathbb{C}^2$ with $\alpha = 2$, the Luft set
$\{T \in \mathcal{B}(\mathbb{C}^2) : \forall M \subseteq \mathrm{ran}(T) \text{ closed},\
\dim_{\mathrm{Hilb}}(M) < 2\}$ is not closed under addition and therefore not an ideal. -/
theorem not_add_closed_luftSet_euclideanSpace_fin_two_two :
    ∃ E₀ E₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      E₀ ∈ luftSet (EuclideanSpace ℂ (Fin 2)) 2 ∧
      E₁ ∈ luftSet (EuclideanSpace ℂ (Fin 2)) 2 ∧
      E₀ + E₁ ∉ luftSet (EuclideanSpace ℂ (Fin 2)) 2 := by
  let H := EuclideanSpace ℂ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
  let K₀ : Submodule ℂ H := Submodule.span ℂ {e₀}
  let E₀ : H →L[ℂ] H := K₀.starProjection
  let E₁ : H →L[ℂ] H := K₀ᗮ.starProjection
  have : CompleteSpace K₀ :=
    completeSpace_coe_iff_isComplete.mpr K₀.isClosed_of_finiteDimensional.isComplete
  have : CompleteSpace K₀ᗮ :=
    completeSpace_coe_iff_isComplete.mpr K₀.isClosed_orthogonal.isComplete
  have hdim_K₀ : InnerProductSpace.hilbertDim ℂ K₀ = 1 := by
    rw [InnerProductSpace.hilbertDim_eq_finrank]
    have hne : e₀ ≠ 0 := by
      intro h; have h0 : e₀ 0 = 0 := by { rw [h]; rfl }; simp [e₀] at h0
    rw [finrank_span_singleton hne]; norm_num
  have hdim_K₀perp : InnerProductSpace.hilbertDim ℂ K₀ᗮ = 1 := by
    have hadd := K₀.hilbertDim_add_orthogonal
    rw [hdim_K₀, InnerProductSpace.hilbertDim_euclideanSpace_fin_two] at hadd
    have hfin : FiniteDimensional ℂ K₀ᗮ := inferInstance
    rw [InnerProductSpace.hilbertDim_eq_finrank] at hadd ⊢
    have : 1 + (Module.finrank ℂ K₀ᗮ : Cardinal.{0}) = 2 := hadd
    norm_cast at this ⊢; omega
  refine ⟨E₀, E₁, ?_, ?_, ?_⟩
  · intro M hM
    have hle : M.toSubmodule ≤ K₀ := fun x hx ↦ by
      obtain ⟨z, hz⟩ := hM hx; rw [← hz]; exact K₀.starProjection_apply_mem z
    calc InnerProductSpace.hilbertDim ℂ M ≤ InnerProductSpace.hilbertDim ℂ K₀ :=
          hilbertDim_le_of_le hle
      _ = 1 := hdim_K₀
      _ < 2 := by norm_num
  · intro M hM
    have hle : M.toSubmodule ≤ K₀ᗮ := fun x hx ↦ by
      obtain ⟨z, hz⟩ := hM hx; rw [← hz]; exact K₀ᗮ.starProjection_apply_mem z
    calc InnerProductSpace.hilbertDim ℂ M ≤ InnerProductSpace.hilbertDim ℂ K₀ᗮ :=
          hilbertDim_le_of_le hle
      _ = 1 := hdim_K₀perp
      _ < 2 := by norm_num
  · intro hmem
    have hsum : E₀ + E₁ = 1 := by simp [E₀, E₁, Submodule.starProjection_orthogonal]; rfl
    rw [hsum] at hmem
    have hsub : ((⊤ : ClosedSubmodule ℂ H) : Set H) ⊆ Set.range ((1 : H →L[ℂ] H) : H → H) :=
      fun x _ ↦ ⟨x, rfl⟩
    have hlt := hmem (⊤ : ClosedSubmodule ℂ H) hsub
    have heq : InnerProductSpace.hilbertDim ℂ (⊤ : ClosedSubmodule ℂ H) =
        InnerProductSpace.hilbertDim ℂ H := by
      let e : (⊤ : ClosedSubmodule ℂ H) ≃L[ℂ] H :=
        ContinuousLinearEquiv.ofBijective (⊤ : ClosedSubmodule ℂ H).toSubmodule.subtypeL
          (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
          (LinearMap.range_eq_top.mpr fun x ↦ ⟨⟨x, trivial⟩, rfl⟩)
      exact e.hilbertDim_eq'
    rw [heq, InnerProductSpace.hilbertDim_euclideanSpace_fin_two] at hlt
    exact lt_irrefl (2 : Cardinal.{0}) hlt

end CorollariesAndWitnesses

end PaperLib.OperatorIdeal
