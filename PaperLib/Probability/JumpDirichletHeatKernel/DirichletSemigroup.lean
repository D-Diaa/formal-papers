module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDirichletSpace
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.SemigroupResolvent
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.LpOrder
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Killed Jump Dirichlet Semigroups, Positivity, Domain Monotonicity, and $L^1$-Contraction

Construction and properties of the killed `SymmetricContractionSemigroup` $(T_t^D)_{t \ge 0}$
on $L^2_0(D)$ associated with an admissible Euclidean jump kernel $(\beta, \alpha, \psi, \kappa)$
and any open set $D \subseteq \mathbb{R}^d$.

## Main declarations

* `ProbabilityTheory.dirichletFormResolventOne`, `ProbabilityTheory.dirichletL2ResolventOne`,
  `ProbabilityTheory.dirichletGenerator`, `ProbabilityTheory.dirichletSemigroup`:
  variational $1$-resolvent, $m$-dissipative generator, and symmetric contraction semigroup.
* `ProbabilityTheory.dirichletSemigroup_nonneg`, `ProbabilityTheory.dirichletSemigroup_le_const`,
  `ProbabilityTheory.dirichletSemigroup_mono_domain`, `ProbabilityTheory.dirichletSemigroup_mono`,
  `ProbabilityTheory.dirichletSemigroup_l1_contraction`:
  positivity, sub-Markovianity, domain monotonicity, order monotonicity, and $L^1$-contraction.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section VariationalSemigroup

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Hilbert-space adjoint pullback along a contractive linear map `π : H₂ →L[ℝ] H₁`. -/
noncomputable def dualPullback {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (π : H₂ →L[ℝ] H₁) (hπ : ∀ v : H₂, ‖π v‖ ≤ ‖v‖) : H₁ →L[ℝ] H₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (InnerProductSpace.toDual ℝ H₂).symm
        ((InnerProductSpace.toDual ℝ H₁ f).comp π)
      map_add' := fun f₁ f₂ ↦ ext_inner_right ℝ fun v ↦ by
        rw [inner_add_left, InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
        exact inner_add_left f₁ f₂ (π v)
      map_smul' := fun c f ↦ ext_inner_right ℝ fun v ↦ by
        rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
          InnerProductSpace.toDual_symm_apply]
        exact real_inner_smul_left f (π v) c }
    1 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map, one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      rw [ContinuousLinearMap.coe_comp, Function.comp_apply,
        InnerProductSpace.toDual_apply_apply]
      exact (abs_real_inner_le_norm f (π v)).trans
        (mul_le_mul_of_nonneg_left (hπ v) (norm_nonneg _))

lemma inner_dualPullback {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (π : H₂ →L[ℝ] H₁) (hπ : ∀ v : H₂, ‖π v‖ ≤ ‖v‖) (f : H₁) (v : H₂) :
    ⟪dualPullback π hπ f, v⟫ = ⟪f, π v⟫ := by
  dsimp only [dualPullback, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply]

/-- Variational $1$-resolvent operator $R_1^D : L^2_0(D) \to V_D$ defined by Riesz representation:
$\langle v, R_1^D f \rangle_{V_D} = \langle \pi_1 v, f \rangle_{L^2_0(D)}$ for all $v \in V_D$. -/
noncomputable def dirichletFormResolventOne (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    ↥(dirichletL2Submodule d D) →L[ℝ] ↥(dirichletFormSpace hadm D) :=
  dualPullback (dirichletFormFst hadm D) (norm_dirichletFormFst_le hadm D)

lemma inner_dirichletFormResolventOne (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : ↥(dirichletL2Submodule d D)) (v : ↥(dirichletFormSpace hadm D)) :
    ⟪dirichletFormResolventOne hadm D f, v⟫ = ⟪f, dirichletFormFst hadm D v⟫ :=
  inner_dualPullback (dirichletFormFst hadm D) (norm_dirichletFormFst_le hadm D) f v

private lemma eq_zero_of_inner_dirichletFormFst_eq_zero (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : ↥(dirichletL2Submodule d D)}
    (hf : ∀ v : ↥(dirichletFormSpace hadm D), ⟪f, dirichletFormFst hadm D v⟫ = 0) :
    f = 0 := by
  have hclosure : f ∈ closure (Set.range (dirichletFormFst hadm D)) := by
    rw [(denseRange_dirichletFormFst hadm hD).closure_range]; trivial
  have hself : ⟪f, f⟫ = 0 := by
    refine (isClosed_eq (InnerProductSpace.toDual ℝ _ f).continuous
      continuous_const).closure_subset_iff.mpr ?_ hclosure
    rintro _ ⟨v, rfl⟩; exact hf v
  exact inner_self_eq_zero.mp hself

/-- Projected $1$-resolvent $G_1^D := \pi_1 \circ R_1^D : L^2_0(D) \to L^2_0(D)$. -/
noncomputable def dirichletL2ResolventOne (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    ↥(dirichletL2Submodule d D) →L[ℝ] ↥(dirichletL2Submodule d D) :=
  (dirichletFormFst hadm D).comp (dirichletFormResolventOne hadm D)

@[simp]
lemma dirichletL2ResolventOne_apply (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (D : Set (EuclideanSpace ℝ (Fin d))) (f : ↥(dirichletL2Submodule d D)) :
    dirichletL2ResolventOne hadm D f =
      dirichletFormFst hadm D (dirichletFormResolventOne hadm D f) := rfl

lemma dirichletL2ResolventOne_injective (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    Function.Injective (dirichletL2ResolventOne hadm D) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hR1 : dirichletFormResolventOne hadm D f = 0 :=
    dirichletFormFst_injective hadm D (by simpa [dirichletL2ResolventOne] using hf)
  refine eq_zero_of_inner_dirichletFormFst_eq_zero hadm hD fun v ↦ ?_
  rw [← inner_dirichletFormResolventOne hadm D f v, hR1, inner_zero_left]

lemma dirichletL2ResolventOne_denseRange (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    Dense (LinearMap.range (dirichletL2ResolventOne hadm D).toLinearMap :
      Set ↥(dirichletL2Submodule d D)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  intro f
  rw [← Submodule.orthogonal_orthogonal (Submodule.topologicalClosure _),
    Submodule.mem_orthogonal]
  intro g hg
  have hg_orth : ∀ h : ↥(dirichletL2Submodule d D),
      ⟪dirichletL2ResolventOne hadm D h, g⟫ = 0 := fun h ↦
    (Submodule.mem_orthogonal _ _).mp hg _
      ((LinearMap.range _).le_topologicalClosure ⟨h, rfl⟩)
  have hnorm : ‖dirichletFormResolventOne hadm D g‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_dirichletFormResolventOne]
    simpa [dirichletL2ResolventOne, real_inner_comm] using hg_orth g
  have hR1 : dirichletFormResolventOne hadm D g = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hg0 : g = 0 := eq_zero_of_inner_dirichletFormFst_eq_zero hadm hD fun v ↦ by
    rw [← inner_dirichletFormResolventOne hadm D g v, hR1, inner_zero_left]
  rw [hg0, inner_zero_left]

/-- Unbounded Dirichlet-form generator $A_D$ on $L^2_0(D)$ defined via
$(I - A_D)(G_1^D f) = f$, i.e. $A_D u = u - (G_1^D)^{-1} u$. -/
noncomputable def dirichletGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    ↥(dirichletL2Submodule d D) →ₗ.[ℝ] ↥(dirichletL2Submodule d D) where
  domain := LinearMap.range (dirichletL2ResolventOne hadm D).toLinearMap
  toFun :=
    let e := LinearEquiv.ofInjective (dirichletL2ResolventOne hadm D).toLinearMap
      (dirichletL2ResolventOne_injective hadm hD)
    { toFun := fun u ↦ (u : ↥(dirichletL2Submodule d D)) - e.symm u
      map_add' := fun u₁ u₂ ↦ by simp only [Submodule.coe_add, map_add]; abel
      map_smul' := fun c u ↦ by
        simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, ← smul_sub] }

lemma dirichletGenerator_apply_resolventOne (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (f : ↥(dirichletL2Submodule d D)) :
    dirichletGenerator hadm hD ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩ =
      dirichletL2ResolventOne hadm D f - f := by
  change dirichletL2ResolventOne hadm D f -
      (LinearEquiv.ofInjective (dirichletL2ResolventOne hadm D).toLinearMap
        (dirichletL2ResolventOne_injective hadm hD)).symm
        ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩ = _
  congr 1
  exact (LinearEquiv.ofInjective (dirichletL2ResolventOne hadm D).toLinearMap
    (dirichletL2ResolventOne_injective hadm hD)).symm_apply_apply f

lemma isMDissipative_dirichletGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    TauCeti.Semigroups.IsMDissipative (dirichletGenerator hadm hD) := by
  refine ⟨(TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos _).mpr fun u ↦ ?_,
    1, one_pos, fun f ↦ ⟨⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩, ?_⟩⟩
  · obtain ⟨f, hf⟩ := u.2
    have hu_eq : (u : ↥(dirichletL2Submodule d D)) = dirichletL2ResolventOne hadm D f := hf.symm
    have hAu : dirichletGenerator hadm hD u = dirichletL2ResolventOne hadm D f - f := by
      rw [← dirichletGenerator_apply_resolventOne hadm hD f]
      congr 1; exact Subtype.ext hu_eq
    rw [hAu, hu_eq, inner_sub_left]
    have hin : ⟪dirichletL2ResolventOne hadm D f, f⟫ =
        ‖dirichletFormResolventOne hadm D f‖ ^ 2 := by
      rw [real_inner_comm]
      change ⟪f, dirichletFormFst hadm D (dirichletFormResolventOne hadm D f)⟫ = _
      rw [← inner_dirichletFormResolventOne, real_inner_self_eq_norm_sq]
    have hcomm : ⟪f, dirichletL2ResolventOne hadm D f⟫ =
        ⟪dirichletL2ResolventOne hadm D f, f⟫ := real_inner_comm _ _
    have hle : ‖dirichletL2ResolventOne hadm D f‖ ^ 2 ≤
        ‖dirichletFormResolventOne hadm D f‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_dirichletFormFst_le hadm D (dirichletFormResolventOne hadm D f)) 2
    rw [real_inner_self_eq_norm_sq, hcomm, hin]
    linarith
  · change 1 • dirichletL2ResolventOne hadm D f -
      dirichletGenerator hadm hD ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩ = f
    rw [one_smul, dirichletGenerator_apply_resolventOne]
    abel

/-- TauCeti contraction semigroup generated by `dirichletGenerator hadm hD`. -/
noncomputable def dirichletContractionSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    TauCeti.Semigroups.ContractionSemigroup ↥(dirichletL2Submodule d D) :=
  (isMDissipative_dirichletGenerator hadm hD).yosidaLimitSemigroup
    (dirichletL2ResolventOne_denseRange hadm hD)

lemma dirichletGenerator_eq_generator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    (dirichletContractionSemigroup hadm hD).toStronglyContinuousSemigroup.generator =
      dirichletGenerator hadm hD :=
  (isMDissipative_dirichletGenerator hadm hD).yosidaLimitSemigroup_generator
    (dirichletL2ResolventOne_denseRange hadm hD)

/-- Exact variational characterization of the generator $A_D$: every $u \in D(A_D)$ has a lift
$z \in V_D$ with $\pi_1 z = u$ and
$\langle v, z \rangle_{V_D} = \langle \pi_1 v, u - A_D u \rangle$. -/
lemma dirichletGenerator_variational (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (u : (dirichletGenerator hadm hD).domain) :
    ∃ z : ↥(dirichletFormSpace hadm D),
      dirichletFormFst hadm D z = u.1 ∧
      ∀ v : ↥(dirichletFormSpace hadm D),
        ⟪(WithLp.ofLp v.1).snd, (WithLp.ofLp z.1).snd⟫ =
          ⟪dirichletFormFst hadm D v, -dirichletGenerator hadm hD u⟫ := by
  obtain ⟨f, hf⟩ := u.2
  have hu_eq : u = ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  refine ⟨dirichletFormResolventOne hadm D f, hf, fun v ↦ ?_⟩
  have h1 := inner_dirichletFormResolventOne hadm D f v
  change ⟪(dirichletFormResolventOne hadm D f).1, v.1⟫ = _ at h1
  rw [real_inner_comm, WithLp.prod_inner_apply] at h1
  have hAu : -dirichletGenerator hadm hD u = f - dirichletL2ResolventOne hadm D f := by
    rw [hu_eq, dirichletGenerator_apply_resolventOne]; abel
  rw [hAu, inner_sub_right]
  have h2 : ⟪(WithLp.ofLp v.1).fst,
      (WithLp.ofLp (dirichletFormResolventOne hadm D f).1).fst⟫ =
      ⟪dirichletFormFst hadm D v, dirichletL2ResolventOne hadm D f⟫ := rfl
  have h3 : ⟪f, dirichletFormFst hadm D v⟫ = ⟪dirichletFormFst hadm D v, f⟫ :=
    real_inner_comm _ _
  linarith

private lemma neg_of_sub_eq {G : Type*} [AddCommGroup G] {a b c : G} (h : a - b = c) :
    -b = c - a := by
  subst h; abel

/-- Variational resolvent identity for every $\lambda > 0$: $R(\lambda, A_D) f$ lifts to
$z_\lambda \in V_D$ satisfying $\lambda \langle \pi_1 v, \pi_1 z_\lambda \rangle +
\langle v.\mathrm{snd}, z_\lambda.\mathrm{snd} \rangle = \langle \pi_1 v, f \rangle$. -/
lemma dirichletGenerator_resolvent_variational (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lambda : ℝ} (hlambda : 0 < lambda) (f : ↥(dirichletL2Submodule d D)) :
    ∃ z : ↥(dirichletFormSpace hadm D),
      dirichletFormFst hadm D z =
        LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f ∧
      ∀ v : ↥(dirichletFormSpace hadm D),
        lambda * ⟪dirichletFormFst hadm D v, dirichletFormFst hadm D z⟫ +
          ⟪(WithLp.ofLp v.1).snd, (WithLp.ofLp z.1).snd⟫ =
          ⟪dirichletFormFst hadm D v, f⟫ := by
  have hres := (isMDissipative_dirichletGenerator hadm hD).mem_resolventSet hlambda
  have hmem := LinearPMap.resolvent_mem_domain hres f
  obtain ⟨z, hz_fst, hz_var⟩ := dirichletGenerator_variational hadm hD
    ⟨LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f, hmem⟩
  refine ⟨z, hz_fst, fun v ↦ ?_⟩
  have heq : -dirichletGenerator hadm hD
      ⟨LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f, hmem⟩ =
      f - lambda • LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f :=
    neg_of_sub_eq (LinearPMap.smul_sub_apply_resolvent hres f)
  have hvar := hz_var v
  rw [heq, inner_sub_right, real_inner_smul_right] at hvar
  rw [hz_fst, hvar]
  ring

lemma dirichletGenerator_resolvent_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lambda : ℝ} (hlambda : 0 < lambda) (f g : ↥(dirichletL2Submodule d D)) :
    ⟪LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f, g⟫ =
      ⟪f, LinearPMap.resolvent (dirichletGenerator hadm hD) lambda g⟫ := by
  obtain ⟨zf, hzf_fst, hzf_var⟩ := dirichletGenerator_resolvent_variational hadm hD hlambda f
  obtain ⟨zg, hzg_fst, hzg_var⟩ := dirichletGenerator_resolvent_variational hadm hD hlambda g
  have h1 := hzf_var zg
  have h2 := hzg_var zf
  rw [hzf_fst, hzg_fst] at h1 h2
  calc ⟪LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f, g⟫
      = lambda * ⟪LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f,
          LinearPMap.resolvent (dirichletGenerator hadm hD) lambda g⟫ +
          ⟪(WithLp.ofLp zf.1).snd, (WithLp.ofLp zg.1).snd⟫ := h2.symm
    _ = lambda * ⟪LinearPMap.resolvent (dirichletGenerator hadm hD) lambda g,
          LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f⟫ +
          ⟪(WithLp.ofLp zg.1).snd, (WithLp.ofLp zf.1).snd⟫ := by
        rw [real_inner_comm (LinearPMap.resolvent (dirichletGenerator hadm hD) lambda f),
          real_inner_comm (WithLp.ofLp zf.1).snd]
    _ = ⟪LinearPMap.resolvent (dirichletGenerator hadm hD) lambda g, f⟫ := h1
    _ = ⟪f, LinearPMap.resolvent (dirichletGenerator hadm hD) lambda g⟫ := real_inner_comm _ _

private lemma exp_symm_of_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (Y : H →L[ℝ] H)
    (hY : ∀ a b : H, ⟪Y a, b⟫ = ⟪a, Y b⟫) (u v : H) :
    ⟪NormedSpace.exp Y u, v⟫ = ⟪u, NormedSpace.exp Y v⟫ := by
  have hpow : ∀ k : ℕ, ∀ a b : H, ⟪(Y ^ k) a, b⟫ = ⟪a, (Y ^ k) b⟫ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      calc ⟪(Y ^ (k + 1)) a, b⟫
          = ⟪Y ((Y ^ k) a), b⟫ := by rw [pow_succ', mul_apply_eq_comp]
        _ = ⟪(Y ^ k) a, Y b⟫ := hY _ _
        _ = ⟪a, (Y ^ k) (Y b)⟫ := ih a (Y b)
        _ = ⟪a, (Y ^ (k + 1)) b⟫ := by rw [pow_succ, mul_apply_eq_comp]
  have hs : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • Y ^ n) (NormedSpace.exp Y) := by
    have h0 := (NormedSpace.expSeries_summable' (𝕂 := ℝ) Y).hasSum
    rwa [← congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := H →L[ℝ] H)) Y] at h0
  have hs_nat :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • Y ^ k)
        atTop (nhds (NormedSpace.exp Y)) := hs.tendsto_sum_nat
  have hinner1 : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ * ⟪(Y ^ k) u, v⟫) atTop
      (nhds ⟪NormedSpace.exp Y u, v⟫) := by
    have h1 := ((InnerProductSpace.toDual ℝ H v).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ H u).continuous.tendsto _).comp hs_nat)
    rw [ContinuousLinearMap.apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_comm] at h1
    refine h1.congr fun n ↦ ?_
    simp only [Function.comp_apply, map_sum, ContinuousLinearMap.apply_apply, map_smul,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hinner2 : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ * ⟪u, (Y ^ k) v⟫) atTop
      (nhds ⟪u, NormedSpace.exp Y v⟫) := by
    have h2 := ((InnerProductSpace.toDual ℝ H u).continuous.tendsto _).comp
      (((ContinuousLinearMap.apply ℝ H v).continuous.tendsto _).comp hs_nat)
    rw [ContinuousLinearMap.apply_apply, InnerProductSpace.toDual_apply_apply] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply, map_sum, ContinuousLinearMap.apply_apply, map_smul,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  refine tendsto_nhds_unique hinner1 (hinner2.congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hpow]

lemma dirichletContractionSemigroup_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 ≤ t) (f g : ↥(dirichletL2Submodule d D)) :
    ⟪(dirichletContractionSemigroup hadm hD).realOperator t f, g⟫ =
      ⟪f, (dirichletContractionSemigroup hadm hD).realOperator t g⟫ := by
  have hA := isMDissipative_dirichletGenerator hadm hD
  have hd := dirichletL2ResolventOne_denseRange hadm hD
  have hf_lim := hA.tendsto_yosidaLimit hd ht f
  have hg_lim := hA.tendsto_yosidaLimit hd ht g
  have hexp_symm : ∀ lambda > 0, ∀ u v : ↥(dirichletL2Submodule d D),
      ⟪NormedSpace.exp
        (t • LinearPMap.yosidaApproximation (dirichletGenerator hadm hD) lambda) u, v⟫ =
      ⟪u, NormedSpace.exp
        (t • LinearPMap.yosidaApproximation (dirichletGenerator hadm hD) lambda) v⟫ :=
    fun lambda hlambda u v ↦ exp_symm_of_symm _ (fun a b ↦ by
      simp only [smul_apply, LinearPMap.yosidaApproximation_def,
        sub_apply, one_apply_eq_self, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
        dirichletGenerator_resolvent_symm hadm hD hlambda a b]) u v
  have h1 : Tendsto (fun lambda : ℝ ↦ ⟪NormedSpace.exp
      (t • LinearPMap.yosidaApproximation (dirichletGenerator hadm hD) lambda) f, g⟫)
      atTop (nhds ⟪TauCeti.Semigroups.yosidaLimit (dirichletGenerator hadm hD) t f, g⟫) :=
    hf_lim.inner tendsto_const_nhds
  have h2 : Tendsto (fun lambda : ℝ ↦ ⟪f, NormedSpace.exp
      (t • LinearPMap.yosidaApproximation (dirichletGenerator hadm hD) lambda) g⟫)
      atTop (nhds ⟪f, TauCeti.Semigroups.yosidaLimit (dirichletGenerator hadm hD) t g⟫) :=
    tendsto_const_nhds.inner hg_lim
  rw [dirichletContractionSemigroup, hA.yosidaLimitSemigroup_realOperator_apply hd ht f,
    hA.yosidaLimitSemigroup_realOperator_apply hd ht g]
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lambda hlambda
  exact (hexp_symm lambda hlambda f g).symm

/-- Killed `SymmetricContractionSemigroup` $(T_t^D)_{t \ge 0}$ on $L^2_0(D)$ associated with the
nonlocal jump Dirichlet form on open $D \subseteq \mathbb{R}^d$. -/
noncomputable def dirichletSemigroup (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    SymmetricContractionSemigroup ↥(dirichletL2Submodule d D) where
  op := (dirichletContractionSemigroup hadm hD).realOperator
  op_zero := (dirichletContractionSemigroup hadm hD).realOperator_zero
  op_add hs ht := (dirichletContractionSemigroup hadm hD).realOperator_add _ _ hs ht
  opNorm_le_one {t} _ := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    exact (dirichletContractionSemigroup hadm hD).contracting t.toNNReal
  symm ht u v := dirichletContractionSemigroup_symm hadm hD ht u v
  tendsto_zero u := by
    have h := ((dirichletContractionSemigroup hadm hD).realOperator_continuousAt_zero u).tendsto
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply] at h
    exact h.mono_left nhdsWithin_le_nhds

end VariationalSemigroup

/-! ### 2. Positivity, Sub-Markovianity, Domain Monotonicity, and $L^1$-Contraction -/

section ResolventAndSemigroupOrder

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma dirichletSemigroup_resolvent_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) (f : ↥(dirichletL2Submodule d D)) :
    (dirichletSemigroup hadm hD).resolvent lam f =
      LinearPMap.resolvent (dirichletGenerator hadm hD) lam f := by
  have h1 : (dirichletSemigroup hadm hD).resolvent lam f =
      (dirichletContractionSemigroup hadm hD).resolvent lam hlam f := by
    rw [SymmetricContractionSemigroup.resolvent_def,
      TauCeti.Semigroups.ContractionSemigroup.resolvent_apply]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [neg_mul]; rfl
  rw [h1, ← (dirichletContractionSemigroup hadm hD).generator_resolvent_eq hlam,
    dirichletGenerator_eq_generator hadm hD]

private lemma isNormalContraction_min_zero : IsNormalContraction (fun r : ℝ ↦ min r 0) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨min_self 0, fun a b ↦ ?_⟩
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma isNormalContraction_min_const {c : ℝ} (hc : 0 ≤ c) :
    IsNormalContraction (fun r : ℝ ↦ min r c) := by
  refine (isNormalContraction_iff_abs_sub_le _).mpr ⟨min_eq_left hc, fun a b ↦ ?_⟩
  rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
    simp only [min_eq_left, min_eq_right, ha, hb] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma min_zero_sq_le_mul_sub (a b : ℝ) :
    (min a 0 - min b 0) ^ 2 ≤ (min a 0 - min b 0) * (a - b) := by
  have hmono : 0 ≤ (min a 0 - min b 0) * (max a 0 - max b 0) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (min_le_min_right 0 hab)) (sub_nonpos.mpr (max_le_max_right 0 hab))
    · exact mul_nonneg
        (sub_nonneg.mpr (min_le_min_right 0 hba)) (sub_nonneg.mpr (max_le_max_right 0 hba))
  have hsplit : a - b = (min a 0 - min b 0) + (max a 0 - max b 0) := by
    have ha := min_add_max a 0
    have hb := min_add_max b 0
    linarith
  rw [hsplit, mul_add, ← sq]
  linarith

private lemma posPart_sq_le_mul_sub (a b : ℝ) :
    (max a 0 - max b 0) ^ 2 ≤ (max a 0 - max b 0) * (a - b) := by
  have hmono : 0 ≤ (max a 0 - max b 0) * (min a 0 - min b 0) := by
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (max_le_max_right 0 hab)) (sub_nonpos.mpr (min_le_min_right 0 hab))
    · exact mul_nonneg
        (sub_nonneg.mpr (max_le_max_right 0 hba)) (sub_nonneg.mpr (min_le_min_right 0 hba))
  have hsplit : a - b = (max a 0 - max b 0) + (min a 0 - min b 0) := by
    have ha := min_add_max a 0
    have hb := min_add_max b 0
    linarith
  rw [hsplit, mul_add, ← sq]
  linarith

private lemma sub_min_const_sq_le_mul_sub (c a b : ℝ) :
    ((a - min a c) - (b - min b c)) ^ 2 ≤ ((a - min a c) - (b - min b c)) * (a - b) := by
  have hmono : 0 ≤ ((a - min a c) - (b - min b c)) * (min a c - min b c) := by
    rcases le_total a b with hab | hba
    · have h1 : a - min a c ≤ b - min b c := by
        rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
          simp only [min_eq_left, min_eq_right, ha, hb] <;> linarith
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1)
        (sub_nonpos.mpr (min_le_min_right c hab))
    · have h1 : b - min b c ≤ a - min a c := by
        rcases le_total a c with ha | ha <;> rcases le_total b c with hb | hb <;>
          simp only [min_eq_left, min_eq_right, ha, hb] <;> linarith
      exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (min_le_min_right c hba))
  have hsplit : a - b = ((a - min a c) - (b - min b c)) + (min a c - min b c) := by ring
  rw [hsplit, mul_add, ← sq]
  linarith

private lemma inner_snd_nonneg_of_ae_contraction
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    {z : ↥(dirichletFormSpace hadm D₁)} {w : ↥(dirichletFormSpace hadm D₂)}
    {φ : ℝ → ℝ} (hφ : ∀ a b : ℝ, (φ a - φ b) ^ 2 ≤ (φ a - φ b) * (a - b))
    (hae : ((WithLp.ofLp w.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ φ ((WithLp.ofLp z.1).fst x)) :
    ‖(WithLp.ofLp w.1).snd‖ ^ 2 ≤ ⟪(WithLp.ofLp w.1).snd, (WithLp.ofLp z.1).snd⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
  have hae1 : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (WithLp.ofLp w.1).fst q.1) =ᵐ[jumpProdMeasure β α ψ κ]
      fun q ↦ φ ((WithLp.ofLp z.1).fst q.1) :=
    (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hae)
  have hae2 : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (WithLp.ofLp w.1).fst q.2) =ᵐ[jumpProdMeasure β α ψ κ]
      fun q ↦ φ ((WithLp.ofLp z.1).fst q.2) :=
    (jumpProdMeasure_absolutelyContinuous β α ψ κ).ae_le
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hae)
  have hw_int : Integrable (fun q ↦ ⟪(WithLp.ofLp w.1).snd q, (WithLp.ofLp w.1).snd q⟫)
      (jumpProdMeasure β α ψ κ) :=
    L2.integrable_inner (WithLp.ofLp w.1).snd (WithLp.ofLp w.1).snd
  have hz_int : Integrable (fun q ↦ ⟪(WithLp.ofLp w.1).snd q, (WithLp.ofLp z.1).snd q⟫)
      (jumpProdMeasure β α ψ κ) :=
    L2.integrable_inner (WithLp.ofLp w.1).snd (WithLp.ofLp z.1).snd
  refine integral_mono_ae hw_int hz_int ?_
  filter_upwards [dirichletFormSpace_snd_ae_eq_sub hadm w.2,
    dirichletFormSpace_snd_ae_eq_sub hadm z.2, hae1, hae2] with q hwq hzq h1 h2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hwq, hzq, h1, h2, ← sq]
  exact (hφ _ _).trans_eq (mul_comm _ _)

private lemma min_zero_mul_self (a : ℝ) : min a 0 * a = min a 0 * min a 0 := by
  rcases le_total a 0 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, zero_mul, zero_mul]

private lemma max_zero_mul_sub_self (a b : ℝ) (hb : 0 ≤ b) :
    max (a - b) 0 * (a - b) = max (a - b) 0 * max (a - b) 0 := by
  have _ := hb
  rcases le_total (a - b) 0 with h | h
  · rw [max_eq_right h, zero_mul, zero_mul]
  · rw [max_eq_left h]

lemma dirichletGenerator_resolvent_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam : ℝ} (hlam : 0 < lam) {f : ↥(dirichletL2Submodule d D)}
    (hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((LinearPMap.resolvent (dirichletGenerator hadm hD) lam f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
  obtain ⟨z, hz_fst, hz_var⟩ := dirichletGenerator_resolvent_variational hadm hD hlam f
  obtain ⟨w_val, hw_mem, hw_ae⟩ := mem_dirichletFormSpace_normalContraction hadm z.2
    isNormalContraction_min_zero
  let w : ↥(dirichletFormSpace hadm D) := ⟨w_val, hw_mem⟩
  have hvar := hz_var w
  have hsnd_nn : 0 ≤ ⟪(WithLp.ofLp w.1).snd, (WithLp.ofLp z.1).snd⟫ :=
    (sq_nonneg _).trans
      (inner_snd_nonneg_of_ae_contraction hadm min_zero_sq_le_mul_sub hw_ae)
  have hfst_eq : ⟪dirichletFormFst hadm D w, dirichletFormFst hadm D z⟫ =
      ‖dirichletFormFst hadm D w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(WithLp.ofLp w.1).fst, (WithLp.ofLp z.1).fst⟫ =
      ⟪(WithLp.ofLp w.1).fst, (WithLp.ofLp w.1).fst⟫
    rw [dirichletL2_inner_eq, dirichletL2_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hw_ae] with x hx
    rw [hx]
    exact min_zero_mul_self _
  have hrhs_le : ⟪dirichletFormFst hadm D w, f⟫ ≤ 0 := by
    change ⟪(WithLp.ofLp w.1).fst, f.1⟫ ≤ 0
    rw [dirichletL2_inner_eq]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hw_ae, hf] with x hwx hfx
    rw [hwx]
    exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) hfx
  have hnorm0 : ‖dirichletFormFst hadm D w‖ = 0 := by
    have hle : lam * ‖dirichletFormFst hadm D w‖ ^ 2 ≤ 0 := by
      rw [← hfst_eq]; linarith
    have hsq0 : ‖dirichletFormFst hadm D w‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hw0 : (WithLp.ofLp w.1).fst = 0 :=
    congrArg Subtype.val (norm_eq_zero.mp hnorm0)
  have hwae0 : ((WithLp.ofLp w.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    rw [hw0]; exact Lp.coeFn_zero ℝ 2 volume
  have hz_eq : ((LinearPMap.resolvent (dirichletGenerator hadm hD) lam f).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) = (WithLp.ofLp z.1).fst := by
    rw [← hz_fst]; rfl
  rw [hz_eq]
  filter_upwards [hw_ae, hwae0] with x hx h0
  have hmin0 : min ((WithLp.ofLp z.1).fst x) 0 = 0 := by
    rw [← hx]; exact h0
  exact min_eq_right_iff.mp hmin0

lemma dirichletGenerator_resolvent_le_const (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) {f : ↥(dirichletL2Submodule d D)}
    (hf : (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c) :
    ((LinearPMap.resolvent (dirichletGenerator hadm hD) lam f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c / lam := by
  obtain ⟨z, hz_fst, hz_var⟩ := dirichletGenerator_resolvent_variational hadm hD hlam f
  let M : ℝ := c / lam
  have hM : 0 ≤ M := div_nonneg hc hlam.le
  obtain ⟨w_val, hw_mem, hw_ae⟩ := mem_dirichletFormSpace_normalContraction hadm z.2
    (isNormalContraction_min_const hM)
  let v : ↥(dirichletFormSpace hadm D) := ⟨z.1 - w_val, sub_mem z.2 hw_mem⟩
  have hv_ae : ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ (WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M := by
    have hsub : ((WithLp.ofLp (z.1 - w_val)).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        ((WithLp.ofLp z.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) -
          ((WithLp.ofLp w_val).fst : EuclideanSpace ℝ (Fin d) → ℝ) :=
      Lp.coeFn_sub (WithLp.ofLp z.1).fst (WithLp.ofLp w_val).fst
    filter_upwards [hsub, hw_ae] with x hxs hxw
    change ((WithLp.ofLp (z.1 - w_val)).fst : EuclideanSpace ℝ (Fin d) → ℝ) x = _
    rw [hxs, Pi.sub_apply, hxw]
  have hsnd_nn : 0 ≤ ⟪(WithLp.ofLp v.1).snd, (WithLp.ofLp z.1).snd⟫ :=
    (sq_nonneg _).trans
      (inner_snd_nonneg_of_ae_contraction hadm (sub_min_const_sq_le_mul_sub M) hv_ae)
  have hvar := hz_var v
  have hdiff : ⟪dirichletFormFst hadm D v, f⟫ -
      lam * ⟪dirichletFormFst hadm D v, dirichletFormFst hadm D z⟫ ≤
      -(lam * ‖dirichletFormFst hadm D v‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(WithLp.ofLp v.1).fst, f.1⟫ -
      lam * ⟪(WithLp.ofLp v.1).fst, (WithLp.ofLp z.1).fst⟫ ≤
      -(lam * ⟪(WithLp.ofLp v.1).fst, (WithLp.ofLp v.1).fst⟫)
    have hint_vf : Integrable (fun x ↦ (WithLp.ofLp v.1).fst x * f.1 x) volume :=
      (Lp.memLp _).integrable_mul (Lp.memLp _)
    have hint_vz : Integrable
        (fun x ↦ lam * ((WithLp.ofLp v.1).fst x * (WithLp.ofLp z.1).fst x)) volume :=
      ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul lam
    have hint_vv : Integrable
        (fun x ↦ lam * ((WithLp.ofLp v.1).fst x * (WithLp.ofLp v.1).fst x)) volume :=
      ((Lp.memLp _).integrable_mul (Lp.memLp _)).const_mul lam
    rw [dirichletL2_inner_eq, dirichletL2_inner_eq, dirichletL2_inner_eq]
    rw [← integral_const_mul lam (fun x ↦ (WithLp.ofLp v.1).fst x * (WithLp.ofLp z.1).fst x)]
    rw [← integral_sub hint_vf hint_vz]
    rw [← integral_const_mul lam (fun x ↦ (WithLp.ofLp v.1).fst x * (WithLp.ofLp v.1).fst x)]
    rw [← integral_neg]
    refine integral_mono_ae (hint_vf.sub hint_vz) hint_vv.neg ?_
    filter_upwards [hv_ae, hf] with x hxv hxf
    rw [hxv]
    have hlamM : lam * M = c := mul_div_cancel₀ c hlam.ne'
    have hvx_nn : 0 ≤ (WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M :=
      sub_nonneg.mpr (min_le_left _ _)
    have hle1 : ((WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M) * f.1 x -
        lam * (((WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M) *
          (WithLp.ofLp z.1).fst x) =
        ((WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M) *
          (f.1 x - c - lam * ((WithLp.ofLp z.1).fst x - M)) := by
      rw [← hlamM]; ring
    have hle2 : ((WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M) *
        (f.1 x - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hvx_nn (sub_nonpos.mpr hxf)
    have hle3 : ((WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M) *
        ((WithLp.ofLp z.1).fst x - M) =
        ((WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M) ^ 2 := by
      rcases le_total ((WithLp.ofLp z.1).fst x) M with h | h
      · rw [min_eq_left h, sub_self, zero_mul, zero_pow two_ne_zero]
      · rw [min_eq_right h, sq]
    rw [hle1, mul_sub, mul_sub]
    nlinarith [hle2, hle3]
  have hnorm0 : ‖dirichletFormFst hadm D v‖ = 0 := by
    have hle : lam * ‖dirichletFormFst hadm D v‖ ^ 2 ≤ 0 := by linarith
    have hsq0 : ‖dirichletFormFst hadm D v‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hlam) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hv0 : (WithLp.ofLp v.1).fst = 0 :=
    congrArg Subtype.val (norm_eq_zero.mp hnorm0)
  have hvae0 : ((WithLp.ofLp v.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    rw [hv0]; exact Lp.coeFn_zero ℝ 2 volume
  have hz_eq : ((LinearPMap.resolvent (dirichletGenerator hadm hD) lam f).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) = (WithLp.ofLp z.1).fst := by
    rw [← hz_fst]; rfl
  rw [hz_eq]
  filter_upwards [hv_ae, hvae0] with x hx h0
  have hsub0 : (WithLp.ofLp z.1).fst x - min ((WithLp.ofLp z.1).fst x) M = 0 := by
    rw [← hx]; exact h0
  have hmin : (WithLp.ofLp z.1).fst x = min ((WithLp.ofLp z.1).fst x) M := sub_eq_zero.mp hsub0
  exact min_eq_left_iff.mp hmin.symm

lemma dirichletGenerator_resolvent_mono_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {lam : ℝ} (hlam : 0 < lam)
    {f₁ : ↥(dirichletL2Submodule d D₁)} {f₂ : ↥(dirichletL2Submodule d D₂)}
    (hf₂_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hle : (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    ((LinearPMap.resolvent (dirichletGenerator hadm hD₁) lam f₁).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((LinearPMap.resolvent (dirichletGenerator hadm hD₂) lam f₂).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) := by
  obtain ⟨z₁, hz₁_fst, hz₁_var⟩ :=
    dirichletGenerator_resolvent_variational hadm hD₁ hlam f₁
  obtain ⟨z₂, hz₂_fst, hz₂_var⟩ :=
    dirichletGenerator_resolvent_variational hadm hD₂ hlam f₂
  have hz₂_nn_ae : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((WithLp.ofLp z₂.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) := by
    have hnn := dirichletGenerator_resolvent_nonneg hadm hD₂ hlam hf₂_nn
    rwa [← hz₂_fst] at hnn
  have hz₂_nn : (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≤
      (WithLp.ofLp z₂.1).fst :=
    (Lp.coeFn_nonneg _).mp hz₂_nn_ae
  obtain ⟨w_val, hw_mem₁, hw_ae⟩ :=
    mem_dirichletFormSpace_posPart_sub hadm z₁.2 z₂.2 hz₂_nn
  let w₁ : ↥(dirichletFormSpace hadm D₁) := ⟨w_val, hw_mem₁⟩
  let w₂ : ↥(dirichletFormSpace hadm D₂) :=
    ⟨w_val, dirichletFormSpace_mono_domain hadm hsub hw_mem₁⟩
  have hvar₁ := hz₁_var w₁
  have hvar₂ := hz₂_var w₂
  have hfst_inner : ⟪dirichletFormFst hadm D₁ w₁, dirichletFormFst hadm D₁ z₁⟫ -
      ⟪dirichletFormFst hadm D₂ w₂, dirichletFormFst hadm D₂ z₂⟫ =
      ‖dirichletFormFst hadm D₁ w₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪(WithLp.ofLp w_val).fst, (WithLp.ofLp z₁.1).fst⟫ -
        ⟪(WithLp.ofLp w_val).fst, (WithLp.ofLp z₂.1).fst⟫ =
      ⟪(WithLp.ofLp w_val).fst, (WithLp.ofLp w_val).fst⟫
    have hi1 : Integrable (fun x ↦ (WithLp.ofLp w_val).fst x * (WithLp.ofLp z₁.1).fst x)
        volume := (Lp.memLp _).integrable_mul (Lp.memLp _)
    have hi2 : Integrable (fun x ↦ (WithLp.ofLp w_val).fst x * (WithLp.ofLp z₂.1).fst x)
        volume := (Lp.memLp _).integrable_mul (Lp.memLp _)
    rw [dirichletL2_inner_eq, dirichletL2_inner_eq, dirichletL2_inner_eq,
      ← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [hw_ae] with x hx
    rw [hx, ← mul_sub]
    rcases le_total ((WithLp.ofLp z₁.1).fst x - (WithLp.ofLp z₂.1).fst x) 0 with h | h
    · rw [max_eq_right h, zero_mul, zero_mul]
    · rw [max_eq_left h]
  have hsnd_inner : 0 ≤ ⟪(WithLp.ofLp w₁.1).snd, (WithLp.ofLp z₁.1).snd⟫ -
      ⟪(WithLp.ofLp w₂.1).snd, (WithLp.ofLp z₂.1).snd⟫ := by
    let zdiff : ↥(dirichletFormSpace hadm D₂) :=
      ⟨z₁.1 - z₂.1, sub_mem (dirichletFormSpace_mono_domain hadm hsub z₁.2) z₂.2⟩
    have hzdiff_ae : ((WithLp.ofLp zdiff.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ (WithLp.ofLp z₁.1).fst x - (WithLp.ofLp z₂.1).fst x :=
      Lp.coeFn_sub (WithLp.ofLp z₁.1).fst (WithLp.ofLp z₂.1).fst
    have hw_ae' : ((WithLp.ofLp w₁.1).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun x ↦ max ((WithLp.ofLp zdiff.1).fst x) 0 := by
      filter_upwards [hw_ae, hzdiff_ae] with x hx hd; rw [hx, hd]
    have hnn := (sq_nonneg _).trans
      (inner_snd_nonneg_of_ae_contraction hadm posPart_sq_le_mul_sub hw_ae')
    simpa only [zdiff, WithLp.ofLp_sub, Prod.snd_sub, inner_sub_right] using hnn
  have hrhs_le : ⟪dirichletFormFst hadm D₁ w₁, f₁⟫ -
      ⟪dirichletFormFst hadm D₂ w₂, f₂⟫ ≤ 0 := by
    change ⟪(WithLp.ofLp w_val).fst, f₁.1⟫ - ⟪(WithLp.ofLp w_val).fst, f₂.1⟫ ≤ 0
    have hi1 : Integrable (fun x ↦ (WithLp.ofLp w_val).fst x * f₁.1 x) volume :=
      (Lp.memLp _).integrable_mul (Lp.memLp _)
    have hi2 : Integrable (fun x ↦ (WithLp.ofLp w_val).fst x * f₂.1 x) volume :=
      (Lp.memLp _).integrable_mul (Lp.memLp _)
    rw [dirichletL2_inner_eq, dirichletL2_inner_eq, ← integral_sub hi1 hi2]
    refine integral_nonpos_of_ae ?_
    filter_upwards [hw_ae, hle] with x hx hfx
    rw [hx, ← mul_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (sub_nonpos.mpr hfx)
  have hnorm0 : ‖dirichletFormFst hadm D₁ w₁‖ = 0 := by
    have hle_zero : lam * ‖dirichletFormFst hadm D₁ w₁‖ ^ 2 ≤ 0 := by
      rw [← hfst_inner]
      linarith
    have hsq0 : ‖dirichletFormFst hadm D₁ w₁‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle_zero hlam) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  have hw0 : (WithLp.ofLp w_val).fst = 0 :=
    congrArg Subtype.val (norm_eq_zero.mp hnorm0)
  have hwae0 : ((WithLp.ofLp w_val).fst : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] 0 := by
    rw [hw0]; exact Lp.coeFn_zero ℝ 2 volume
  have hz1_eq : ((LinearPMap.resolvent (dirichletGenerator hadm hD₁) lam f₁).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) = (WithLp.ofLp z₁.1).fst := by
    rw [← hz₁_fst]; rfl
  have hz2_eq : ((LinearPMap.resolvent (dirichletGenerator hadm hD₂) lam f₂).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) = (WithLp.ofLp z₂.1).fst := by
    rw [← hz₂_fst]; rfl
  rw [hz1_eq, hz2_eq]
  filter_upwards [hw_ae, hwae0] with x hx h0
  have hmax0 : max ((WithLp.ofLp z₁.1).fst x - (WithLp.ofLp z₂.1).fst x) 0 = 0 := by
    rw [← hx]; exact h0
  exact sub_nonpos.mp (max_eq_right_iff.mp hmax0)

private lemma partialSum_exp_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (B : X →L[ℝ] X) (f : X) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • (B ^ k) f)
      atTop (nhds (NormedSpace.exp B f)) := by
  have hs : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • B ^ n) (NormedSpace.exp B) := by
    have h0 := (NormedSpace.expSeries_summable' (𝕂 := ℝ) B).hasSum
    rwa [← congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ) (𝔸 := X →L[ℝ] X)) B] at h0
  have h1 := ((ContinuousLinearMap.apply ℝ X f).continuous.tendsto _).comp hs.tendsto_sum_nat
  refine h1.congr fun N ↦ ?_
  simp only [Function.comp_apply, map_sum, ContinuousLinearMap.apply_apply, map_smul]

private lemma exp_smul_one_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (c : ℝ) (f : X) :
    NormedSpace.exp (c • (1 : X →L[ℝ] X)) f = Real.exp c • f := by
  have hs_real : HasSum (fun k : ℕ ↦ c ^ k / (k.factorial : ℝ)) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  have h_smul :
      Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, c ^ k / (k.factorial : ℝ)) • f)
        atTop (nhds (Real.exp c • f)) :=
    hs_real.tendsto_sum_nat.smul tendsto_const_nhds
  refine tendsto_nhds_unique
    (partialSum_exp_tendsto (c • (1 : X →L[ℝ] X)) f) (h_smul.congr fun N ↦ ?_)
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, one_pow, smul_apply, one_apply_eq_self, smul_smul, div_eq_inv_mul]

private lemma exp_yosidaApproximation_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (A : X →ₗ.[ℝ] X) (lam t : ℝ) (f : X) :
    NormedSpace.exp (t • LinearPMap.yosidaApproximation A lam) f =
      Real.exp (-(t * lam)) •
        NormedSpace.exp ((t * lam) • (lam • LinearPMap.resolvent A lam)) f := by
  rw [TauCeti.Semigroups.exp_yosidaApproximation, mul_apply_eq_comp,
    exp_smul_one_apply, smul_smul, sq, mul_assoc]

private lemma ae_nonneg_of_tendsto_Lp_submodule {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {u_seq : ℕ → ↥(dirichletL2Submodule d D)} {u : ↥(dirichletL2Submodule d D)}
    (htend : Tendsto u_seq atTop (nhds u))
    (hnn : ∀ n, (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((u_seq n).1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have htend_lp : Tendsto (fun n ↦ (u_seq n).1) atTop (nhds u.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp htend
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp htend_lp).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.mpr fun n ↦ hnn (φ n), hφ] with x hxn hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ Set.mem_iInter.mp hxn n)

private lemma ae_le_const_of_tendsto_Lp_submodule {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {u_seq : ℕ → ↥(dirichletL2Submodule d D)} {u : ↥(dirichletL2Submodule d D)} {c : ℝ}
    (htend : Tendsto u_seq atTop (nhds u))
    (hle : ∀ n, ((u_seq n).1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c) :
    (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c := by
  have htend_lp : Tendsto (fun n ↦ (u_seq n).1) atTop (nhds u.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp htend
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp htend_lp).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.mpr fun n ↦ hle (φ n), hφ] with x hxn hlim
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ Set.mem_iInter.mp hxn n)

private lemma ae_le_of_tendsto_Lp_submodule {d : ℕ}
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    {u_seq : ℕ → ↥(dirichletL2Submodule d D₁)}
    {v_seq : ℕ → ↥(dirichletL2Submodule d D₂)}
    {u : ↥(dirichletL2Submodule d D₁)} {v : ↥(dirichletL2Submodule d D₂)}
    (hu : Tendsto u_seq atTop (nhds u)) (hv : Tendsto v_seq atTop (nhds v))
    (hle : ∀ n, ((u_seq n).1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((v_seq n).1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (v.1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hu_lp : Tendsto (fun n ↦ (u_seq n).1) atTop (nhds u.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu
  have hv_lp : Tendsto (fun n ↦ (v_seq n).1) atTop (nhds v.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hv
  obtain ⟨φ₁, hφ₁_mono, hφ₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hu_lp).exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂_mono, hφ₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (hv_lp.comp hφ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hφ₁' : ∀ᵐ x,
      Tendsto (fun k ↦ (u_seq (φ₁ (φ₂ k))).1 x) atTop (nhds (u.1 x)) := by
    filter_upwards [hφ₁] with x hx
    exact hx.comp hφ₂_mono.tendsto_atTop
  filter_upwards [countable_iInter_mem.mpr fun k ↦ hle (φ₁ (φ₂ k)), hφ₁', hφ₂]
    with x hx hu_x hv_x
  exact le_of_tendsto_of_tendsto hu_x hv_x
    (Eventually.of_forall fun k ↦ Set.mem_iInter.mp hx k)

private lemma exp_mem_of_closed_cone {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_closed : IsClosed C) (hC_zero : (0 : H) ∈ C)
    (hC_add : ∀ {u v : H}, u ∈ C → v ∈ C → u + v ∈ C)
    (hC_smul : ∀ {c : ℝ} {u : H}, 0 ≤ c → u ∈ C → c • u ∈ C)
    (B : H →L[ℝ] H) (hB : ∀ {u : H}, u ∈ C → B u ∈ C)
    {s : ℝ} (hs : 0 ≤ s) {f : H} (hf : f ∈ C) :
    NormedSpace.exp (s • B) f ∈ C := by
  have hpow : ∀ k : ℕ, (B ^ k) f ∈ C := fun k ↦ by
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hB ih
  refine hC_closed.mem_of_tendsto (partialSum_exp_tendsto (s • B) f)
    (Eventually.of_forall fun N ↦ ?_)
  refine Finset.sum_induction _ (fun u ↦ u ∈ C) (fun _ _ ha hb ↦ hC_add ha hb) hC_zero
    fun k _ ↦ ?_
  have hsm : (((s • B) ^ k) f) = (s ^ k) • (B ^ k) f := by rw [smul_pow]; rfl
  rw [hsm, smul_smul]
  exact hC_smul (by positivity) (hpow k)

private lemma exp_mem_of_closed_convex {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H]
    (C : Set H) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (hC_zero : (0 : H) ∈ C)
    (B : H →L[ℝ] H) (hB : ∀ {u : H}, u ∈ C → B u ∈ C)
    {s : ℝ} (hs : 0 ≤ s) {f : H} (hf : f ∈ C) :
    Real.exp (-s) • NormedSpace.exp (s • B) f ∈ C := by
  have hpow : ∀ k : ℕ, (B ^ k) f ∈ C := fun k ↦ by
    induction k with
    | zero => simpa using hf
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hB ih
  have htend : Tendsto (fun N : ℕ ↦ Real.exp (-s) •
      ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • (((s • B) ^ k) f)) atTop
      (nhds (Real.exp (-s) • NormedSpace.exp (s • B) f)) :=
    (continuous_const_smul _).continuousAt.tendsto.comp (partialSum_exp_tendsto (s • B) f)
  refine hC_closed.mem_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  let w : ℕ → ℝ := fun k ↦ Real.exp (-s) * (k.factorial : ℝ)⁻¹ * s ^ k
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by dsimp only [w]; positivity
  have hsum_w_le : ∑ k ∈ Finset.range N, w k ≤ 1 := by
    have hs_sum : HasSum (fun k : ℕ ↦ s ^ k / (k.factorial : ℝ)) (Real.exp s) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s
    have hle := sum_le_hasSum (Finset.range N) (fun k _ ↦ by positivity) hs_sum
    calc ∑ k ∈ Finset.range N, w k
        = Real.exp (-s) * ∑ k ∈ Finset.range N, s ^ k / (k.factorial : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [w]; rw [div_eq_inv_mul]; ring
      _ ≤ Real.exp (-s) * Real.exp s := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let w' : ℕ → ℝ := fun k ↦ if k < N then w k else 1 - ∑ j ∈ Finset.range N, w j
  let g : ℕ → H := fun k ↦ if k < N then (B ^ k) f else 0
  have hw'_nn : ∀ k ∈ Finset.range (N + 1), 0 ≤ w' k := fun k hk ↦ by
    dsimp only [w']; split_ifs with h
    · exact hw_nn k
    · exact sub_nonneg.mpr hsum_w_le
  have hw'_sum : ∑ k ∈ Finset.range (N + 1), w' k = 1 := by
    rw [Finset.sum_range_succ]
    have h1 : ∑ k ∈ Finset.range N, w' k = ∑ k ∈ Finset.range N, w k :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp only [w', ite_eq_left_iff, not_lt]
        exact fun h ↦ absurd (Finset.mem_range.mp hk) (not_lt.mpr h)
    have h2 : w' N = 1 - ∑ j ∈ Finset.range N, w j := by simp [w']
    rw [h1, h2, add_sub_cancel]
  have hg_mem : ∀ k ∈ Finset.range (N + 1), g k ∈ C := fun k _ ↦ by
    dsimp only [g]; split_ifs with h
    · exact hpow k
    · exact hC_zero
  have hmem := hC_convex.sum_mem hw'_nn hw'_sum hg_mem
  have heq : ∑ k ∈ Finset.range (N + 1), w' k • g k = Real.exp (-s) •
      ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • (((s • B) ^ k) f) := by
    rw [Finset.sum_range_succ]
    have hN0 : g N = 0 := by simp [g]
    rw [hN0, smul_zero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < N := Finset.mem_range.mp hk
    have hsm : (((s • B) ^ k) f) = (s ^ k) • (B ^ k) f := by rw [smul_pow]; rfl
    rw [hsm, smul_smul, smul_smul]
    have hw_k : w' k = w k := by simp [w', hklt]
    have hg_k : g k = (B ^ k) f := by simp [g, hklt]
    rw [hw_k, hg_k]
  rwa [heq] at hmem

private lemma exp_pair_mem_of_closed_cone {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    (C : Set (H₁ × H₂)) (hC_closed : IsClosed C) (hC_zero : (0 : H₁ × H₂) ∈ C)
    (hC_add : ∀ {p q : H₁ × H₂}, p ∈ C → q ∈ C → p + q ∈ C)
    (hC_smul : ∀ {c : ℝ} {p : H₁ × H₂}, 0 ≤ c → p ∈ C → c • p ∈ C)
    (B₁ : H₁ →L[ℝ] H₁) (B₂ : H₂ →L[ℝ] H₂)
    (hB : ∀ {p : H₁ × H₂}, p ∈ C → (B₁ p.1, B₂ p.2) ∈ C)
    {s : ℝ} (hs : 0 ≤ s) {f₁ : H₁} {f₂ : H₂} (hf : (f₁, f₂) ∈ C) :
    (NormedSpace.exp (s • B₁) f₁, NormedSpace.exp (s • B₂) f₂) ∈ C := by
  have hpow : ∀ k : ℕ, ((B₁ ^ k) f₁, (B₂ ^ k) f₂) ∈ C := fun k ↦ by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      exact hB ih
  have htend : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • (((s • B₁) ^ k) f₁),
       ∑ k ∈ Finset.range N, (k.factorial : ℝ)⁻¹ • (((s • B₂) ^ k) f₂))) atTop
      (nhds (NormedSpace.exp (s • B₁) f₁, NormedSpace.exp (s • B₂) f₂)) :=
    (partialSum_exp_tendsto (s • B₁) f₁).prodMk_nhds
      (partialSum_exp_tendsto (s • B₂) f₂)
  refine hC_closed.mem_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
    exact hC_zero
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (((s • B₁) ^ N) f₁) = (s ^ N) • (B₁ ^ N) f₁ := by rw [smul_pow]; rfl
    have h2 : (((s • B₂) ^ N) f₂) = (s ^ N) • (B₂ ^ N) f₂ := by rw [smul_pow]; rfl
    have hterm : ((N.factorial : ℝ)⁻¹ • (((s • B₁) ^ N) f₁),
        (N.factorial : ℝ)⁻¹ • (((s • B₂) ^ N) f₂)) ∈ C := by
      rw [h1, h2, smul_smul, smul_smul]
      exact hC_smul (by positivity) (hpow N)
    exact hC_add ih hterm

private lemma yosida_pair_mem_of_resolvent {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [CompleteSpace H₂]
    (C : Set (H₁ × H₂)) (hC_closed : IsClosed C) (hC_zero : (0 : H₁ × H₂) ∈ C)
    (hC_add : ∀ {p q : H₁ × H₂}, p ∈ C → q ∈ C → p + q ∈ C)
    (hC_smul : ∀ {c : ℝ} {p : H₁ × H₂}, 0 ≤ c → p ∈ C → c • p ∈ C)
    (A₁ : H₁ →ₗ.[ℝ] H₁) (A₂ : H₂ →ₗ.[ℝ] H₂)
    (hR : ∀ lam > 0, ∀ {p : H₁ × H₂}, p ∈ C →
      (lam • LinearPMap.resolvent A₁ lam p.1, lam • LinearPMap.resolvent A₂ lam p.2) ∈ C)
    {t : ℝ} (ht : 0 ≤ t) {f₁ : H₁} {f₂ : H₂} {u₁ : H₁} {u₂ : H₂}
    (htend₁ : Tendsto (fun n : ℕ ↦
        NormedSpace.exp (t • LinearPMap.yosidaApproximation A₁ ((n : ℝ) + 1)) f₁)
      atTop (nhds u₁))
    (htend₂ : Tendsto (fun n : ℕ ↦
        NormedSpace.exp (t • LinearPMap.yosidaApproximation A₂ ((n : ℝ) + 1)) f₂)
      atTop (nhds u₂))
    (hf : (f₁, f₂) ∈ C) : (u₁, u₂) ∈ C := by
  refine hC_closed.mem_of_tendsto (htend₁.prodMk_nhds htend₂)
    (Eventually.of_forall fun n ↦ ?_)
  set lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  rw [exp_yosidaApproximation_apply, exp_yosidaApproximation_apply, ← Prod.smul_mk]
  refine hC_smul (Real.exp_pos _).le ?_
  exact exp_pair_mem_of_closed_cone C hC_closed hC_zero hC_add hC_smul
    (lam • LinearPMap.resolvent A₁ lam) (lam • LinearPMap.resolvent A₂ lam)
    (fun {p} hp ↦ hR lam hlam hp) (mul_nonneg ht hlam.le) hf

private lemma ae_nonneg_smul {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℝ} (hc : 0 ≤ c) {u : ↥(dirichletL2Submodule d D)}
    (hu : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((c • u).1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [Lp.coeFn_smul c u.1, hu] with x hxs hx
  change 0 ≤ ((c • u.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
  rw [hxs, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hc hx

private lemma ae_le_smul {d : ℕ} {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℝ} (hc : 0 ≤ c)
    {u : ↥(dirichletL2Submodule d D₁)} {v : ↥(dirichletL2Submodule d D₂)}
    (huv : (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (v.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (((c • u).1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((c • v).1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  filter_upwards [Lp.coeFn_smul c u.1, Lp.coeFn_smul c v.1, huv] with x hx1 hx2 hx
  change ((c • u.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
    ((c • v.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
  rw [hx1, hx2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hx hc

private lemma ae_le_const_smul {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {c a : ℝ} (hc : 0 ≤ c) {u : ↥(dirichletL2Submodule d D)}
    (hu : (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ a) :
    (((c • u).1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      fun _ ↦ c * a := by
  filter_upwards [Lp.coeFn_smul c u.1, hu] with x hxs hx
  change ((c • u.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c * a
  rw [hxs, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hx hc

private lemma dirichletSemigroup_eq_yosidaLimit (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 ≤ t) (f : ↥(dirichletL2Submodule d D)) :
    (dirichletSemigroup hadm hD).op t f =
      TauCeti.Semigroups.yosidaLimit (dirichletGenerator hadm hD) t f := by
  have hA := isMDissipative_dirichletGenerator hadm hD
  have hd := dirichletL2ResolventOne_denseRange hadm hD
  change (dirichletContractionSemigroup hadm hD).realOperator t f = _
  rw [dirichletContractionSemigroup, hA.yosidaLimitSemigroup_realOperator_apply hd ht f]

private lemma tendsto_exp_yosidaApproximation_dirichletSemigroup
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 ≤ t) (f : ↥(dirichletL2Submodule d D)) :
    Tendsto (fun n : ℕ ↦ NormedSpace.exp
        (t • LinearPMap.yosidaApproximation (dirichletGenerator hadm hD) ((n : ℝ) + 1)) f)
      atTop (nhds ((dirichletSemigroup hadm hD).op t f)) := by
  have hA := isMDissipative_dirichletGenerator hadm hD
  have hd := dirichletL2ResolventOne_denseRange hadm hD
  rw [dirichletSemigroup_eq_yosidaLimit hadm hD ht f]
  exact (hA.tendsto_yosidaLimit hd ht f).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma isClosed_ae_nonneg_submodule {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed {u : ↥(dirichletL2Submodule d D) |
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)} :=
  IsSeqClosed.isClosed fun _ _ hu hlim ↦ ae_nonneg_of_tendsto_Lp_submodule hlim hu

private lemma isClosed_ae_le_const_submodule {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    IsClosed {u : ↥(dirichletL2Submodule d D) |
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c} :=
  IsSeqClosed.isClosed fun _ _ hu hlim ↦ ae_le_const_of_tendsto_Lp_submodule hlim hu

private lemma isClosed_ae_pair_submodule {d : ℕ}
    (D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed {p : ↥(dirichletL2Submodule d D₁) × ↥(dirichletL2Submodule d D₂) |
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (p.2.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      ((p.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (p.2.1 : EuclideanSpace ℝ (Fin d) → ℝ))} :=
  IsSeqClosed.isClosed fun _ _ hu hlim ↦
    ⟨ae_nonneg_of_tendsto_Lp_submodule
        (continuous_snd.continuousAt.tendsto.comp hlim) fun n ↦ (hu n).1,
      ae_le_of_tendsto_Lp_submodule
        (continuous_fst.continuousAt.tendsto.comp hlim)
        (continuous_snd.continuousAt.tendsto.comp hlim) fun n ↦ (hu n).2⟩

lemma dirichletSemigroup_nonneg (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 ≤ t) {f : ↥(dirichletL2Submodule d D)}
    (hf : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  let C : Set ↥(dirichletL2Submodule d D) :=
    {u | (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)}
  have hC_closed : IsClosed C := isClosed_ae_nonneg_submodule D
  have hC_zero : (0 : ↥(dirichletL2Submodule d D)) ∈ C := (Lp.coeFn_zero ℝ 2 volume).ge
  have hC_add : ∀ {u v : ↥(dirichletL2Submodule d D)}, u ∈ C → v ∈ C → u + v ∈ C :=
    fun {u v} hu hv ↦ by
      change (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((u + v).1 : EuclideanSpace ℝ (Fin d) → ℝ)
      filter_upwards [Lp.coeFn_add u.1 v.1, hu, hv] with x hxa hxu hxv
      change 0 ≤ ((u.1 + v.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
      rw [hxa, Pi.add_apply]; exact add_nonneg hxu hxv
  have hC_smul : ∀ {c : ℝ} {u : ↥(dirichletL2Submodule d D)},
      0 ≤ c → u ∈ C → c • u ∈ C := fun hc hu ↦ ae_nonneg_smul hc hu
  refine hC_closed.mem_of_tendsto
    (tendsto_exp_yosidaApproximation_dirichletSemigroup hadm hD ht f)
    (Eventually.of_forall fun n ↦ ?_)
  set lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  rw [exp_yosidaApproximation_apply]
  refine hC_smul (Real.exp_pos _).le ?_
  exact exp_mem_of_closed_cone C hC_closed hC_zero hC_add hC_smul
    (lam • LinearPMap.resolvent (dirichletGenerator hadm hD) lam)
    (fun hu ↦ hC_smul hlam.le (dirichletGenerator_resolvent_nonneg hadm hD hlam hu))
    (mul_nonneg ht hlam.le) hf

lemma dirichletSemigroup_le_const (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t c : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) {f : ↥(dirichletL2Submodule d D)}
    (hf : (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c) :
    (((dirichletSemigroup hadm hD).op t f).1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      fun _ ↦ c := by
  let C : Set ↥(dirichletL2Submodule d D) :=
    {u | (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c}
  have hC_closed : IsClosed C := isClosed_ae_le_const_submodule D c
  have hC_zero : (0 : ↥(dirichletL2Submodule d D)) ∈ C := by
    change ((0 : ↥(dirichletL2Submodule d D)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      fun _ ↦ c
    filter_upwards [Lp.coeFn_zero ℝ 2 volume] with x hx
    change ((0 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c
    rw [hx]; exact hc
  have hC_convex : Convex ℝ C := fun u hu v hv a b ha hb hab ↦ by
    change ((a • u + b • v).1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ c
    filter_upwards [Lp.coeFn_add (a • u.1) (b • v.1), Lp.coeFn_smul a u.1,
      Lp.coeFn_smul b v.1, hu, hv] with x hadd hsa hsb hux hvx
    change ((a • u.1 + b • v.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ c
    rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    nlinarith
  refine hC_closed.mem_of_tendsto
    (tendsto_exp_yosidaApproximation_dirichletSemigroup hadm hD ht f)
    (Eventually.of_forall fun n ↦ ?_)
  set lam : ℝ := (n : ℝ) + 1
  have hlam : 0 < lam := by positivity
  rw [exp_yosidaApproximation_apply]
  refine exp_mem_of_closed_convex C hC_closed hC_convex hC_zero
    (lam • LinearPMap.resolvent (dirichletGenerator hadm hD) lam) (fun hu ↦ ?_)
    (mul_nonneg ht hlam.le) hf
  filter_upwards [ae_le_const_smul hlam.le
    (dirichletGenerator_resolvent_le_const hadm hD hlam hc hu)] with x hx
  exact hx.trans_eq (mul_div_cancel₀ c hlam.ne')

lemma dirichletSemigroup_mono_domain (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D₁ D₂ : Set (EuclideanSpace ℝ (Fin d))} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hsub : D₁ ⊆ D₂) {t : ℝ} (ht : 0 ≤ t)
    {f₁ : ↥(dirichletL2Submodule d D₁)} {f₂ : ↥(dirichletL2Submodule d D₂)}
    (hf₂_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hle : (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (((dirichletSemigroup hadm hD₁).op t f₁).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((dirichletSemigroup hadm hD₂).op t f₂).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  let C : Set (↥(dirichletL2Submodule d D₁) × ↥(dirichletL2Submodule d D₂)) :=
    {p | ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (p.2.1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      ((p.1.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (p.2.1 : EuclideanSpace ℝ (Fin d) → ℝ))}
  have hC_closed : IsClosed C := isClosed_ae_pair_submodule D₁ D₂
  have hC_zero : (0 : ↥(dirichletL2Submodule d D₁) × ↥(dirichletL2Submodule d D₂)) ∈ C :=
    ⟨(Lp.coeFn_zero ℝ 2 volume).ge,
      by filter_upwards [Lp.coeFn_zero ℝ 2 volume] with _ _; rfl⟩
  have hC_add : ∀ {p q : ↥(dirichletL2Submodule d D₁) × ↥(dirichletL2Submodule d D₂)},
      p ∈ C → q ∈ C → p + q ∈ C := fun {p q} hp hq ↦ by
    refine ⟨?_, ?_⟩
    · change (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((p.2 + q.2).1 : EuclideanSpace ℝ (Fin d) → ℝ)
      filter_upwards [Lp.coeFn_add p.2.1 q.2.1, hp.1, hq.1] with x hxa hx1 hx2
      change 0 ≤ ((p.2.1 + q.2.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
      rw [hxa, Pi.add_apply]; exact add_nonneg hx1 hx2
    · change ((p.1 + q.1).1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((p.2 + q.2).1 : EuclideanSpace ℝ (Fin d) → ℝ)
      filter_upwards [Lp.coeFn_add p.1.1 q.1.1, Lp.coeFn_add p.2.1 q.2.1, hp.2, hq.2]
        with x ha1 ha2 hx1 hx2
      change ((p.1.1 + q.1.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
        ((p.2.1 + q.2.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
      rw [ha1, ha2, Pi.add_apply, Pi.add_apply]; exact add_le_add hx1 hx2
  have hC_smul :
      ∀ {c : ℝ} {p : ↥(dirichletL2Submodule d D₁) × ↥(dirichletL2Submodule d D₂)},
      0 ≤ c → p ∈ C → c • p ∈ C :=
    fun hc hp ↦ ⟨ae_nonneg_smul hc hp.1, ae_le_smul hc hp.2⟩
  exact (yosida_pair_mem_of_resolvent C hC_closed hC_zero hC_add hC_smul
    (dirichletGenerator hadm hD₁) (dirichletGenerator hadm hD₂)
    (fun lam hlam {p} hp ↦ ⟨ae_nonneg_smul hlam.le
        (dirichletGenerator_resolvent_nonneg hadm hD₂ hlam hp.1),
      ae_le_smul hlam.le
        (dirichletGenerator_resolvent_mono_domain hadm hD₁ hD₂ hsub hlam hp.1 hp.2)⟩)
    ht
    (tendsto_exp_yosidaApproximation_dirichletSemigroup hadm hD₁ ht f₁)
    (tendsto_exp_yosidaApproximation_dirichletSemigroup hadm hD₂ ht f₂)
    ⟨hf₂_nn, hle⟩).2

lemma dirichletSemigroup_mono (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ : ↥(dirichletL2Submodule d D)}
    (hle : (f₁.1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f₂.1 : EuclideanSpace ℝ (Fin d) → ℝ)) :
    (((dirichletSemigroup hadm hD).op t f₁).1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((dirichletSemigroup hadm hD).op t f₂).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hdiff_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((f₂ - f₁).1 : EuclideanSpace ℝ (Fin d) → ℝ) := by
    filter_upwards [Lp.coeFn_sub f₂.1 f₁.1, hle] with x hxs hx
    change 0 ≤ ((f₂.1 - f₁.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
    rw [hxs, Pi.sub_apply]; exact sub_nonneg.mpr hx
  have hnn := dirichletSemigroup_nonneg hadm hD ht hdiff_nn
  filter_upwards [Lp.coeFn_sub ((dirichletSemigroup hadm hD).op t f₂).1
    ((dirichletSemigroup hadm hD).op t f₁).1, hnn] with x hxs hx
  have hmap : ((dirichletSemigroup hadm hD).op t (f₂ - f₁)).1 =
      ((dirichletSemigroup hadm hD).op t f₂).1 -
        ((dirichletSemigroup hadm hD).op t f₁).1 := by
    rw [map_sub]; rfl
  rw [hmap] at hx
  rw [hxs, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

lemma dirichletSemigroup_l1_integral_le (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 ≤ t) {f : ↥(dirichletL2Submodule d D)}
    (hf_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (f.1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable (((dirichletSemigroup hadm hD).op t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, ((dirichletSemigroup hadm hD).op t f).1 x ≤ ∫ x, f.1 x := by
  have hT_nn := dirichletSemigroup_nonneg hadm hD ht hf_nn
  let ball_mem : ∀ n : ℕ, MemLp
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator fun _ ↦ (1 : ℝ))
      2 volume := fun _ ↦
    memLp_indicator_const 2 Metric.isOpen_ball.measurableSet.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  let ball_lp : ℕ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun n ↦
    (ball_mem n).toLp
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator fun _ ↦ (1 : ℝ))
  let g_n : ℕ → ↥(dirichletL2Submodule d D) := fun n ↦
    restrictDirichletL2 hD.measurableSet (ball_lp n)
  have hball_ae : ∀ n,
      ((ball_lp n : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator
        fun _ ↦ (1 : ℝ) := fun n ↦ MemLp.coeFn_toLp (ball_mem n)
  have hg_ae : ∀ n, ((g_n n).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator
        fun _ ↦ (1 : ℝ) :=
    fun n ↦ by
      filter_upwards [restrictDirichletL2_ae hD.measurableSet (ball_lp n),
        hball_ae n] with x h1 h2
      rw [h1]
      by_cases hxD : x ∈ D
      · rw [Set.indicator_of_mem hxD, h2]
        by_cases hxB : x ∈ Metric.ball (0 : _) ((n : ℝ) + 1) <;> simp [hxD, hxB]
      · simp [hxD]
  have hg_bounds : ∀ n, ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      ((g_n n).1 : EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      (((g_n n).1 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        fun _ ↦ (1 : ℝ)) := fun n ↦ by
    constructor
    · filter_upwards [hg_ae n] with x hx
      rw [hx]; by_cases h : x ∈ D ∩ Metric.ball 0 ((n : ℝ) + 1) <;> simp [h]
    · filter_upwards [hg_ae n] with x hx
      rw [hx]; by_cases h : x ∈ D ∩ Metric.ball 0 ((n : ℝ) + 1) <;> simp [h]
  have hTg_bounds : ∀ n, ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
      (((dirichletSemigroup hadm hD).op t (g_n n)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ)) ∧
      ((((dirichletSemigroup hadm hD).op t (g_n n)).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] fun _ ↦ (1 : ℝ)) := fun n ↦
    ⟨dirichletSemigroup_nonneg hadm hD ht (hg_bounds n).1,
      dirichletSemigroup_le_const hadm hD ht zero_le_one (hg_bounds n).2⟩
  have hinner_le : ∀ n,
      ∫ x, ((dirichletSemigroup hadm hD).op t f).1 x * (g_n n).1 x ≤
        ∫ x, f.1 x := fun n ↦ by
    have hsym :
        ⟪(dirichletSemigroup hadm hD).op t f, g_n n⟫ =
          ⟪f, (dirichletSemigroup hadm hD).op t (g_n n)⟫ :=
      (dirichletSemigroup hadm hD).symm ht f (g_n n)
    simp only [Submodule.coe_inner, dirichletL2_inner_eq] at hsym
    rw [hsym]
    refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _)) hf_int ?_
    filter_upwards [hf_nn, (hTg_bounds n).2] with x hfx hgx
    exact mul_le_of_le_one_right hfx hgx
  let u_fn : ℕ → EuclideanSpace ℝ (Fin d) → ENNReal := fun n x ↦
    ENNReal.ofReal (((dirichletSemigroup hadm hD).op t f).1 x *
      (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator
        (fun _ ↦ (1 : ℝ)) x)
  have hu_meas : ∀ n, Measurable (u_fn n) := fun n ↦
    (ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable _).measurable.mul
      (measurable_const.indicator
        (hD.measurableSet.inter Metric.isOpen_ball.measurableSet))))
  have hu_mono : Monotone u_fn := fun m n hmn x ↦ by
    dsimp only [u_fn]
    by_cases hxT : 0 ≤ ((dirichletSemigroup hadm hD).op t f).1 x
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hxT)
      by_cases hxD : x ∈ D
      · by_cases hm : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)
        · have hn : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) := by
            rw [Metric.mem_ball] at hm ⊢
            linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]
          simp [hxD, hm, hn]
        · by_cases hn : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) <;>
            simp [hxD, hm, hn]
      · simp [hxD]
    · push Not at hxT
      have hm_nn : 0 ≤ (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d))
          ((m : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
        by_cases h : x ∈ D ∩ Metric.ball 0 ((m : ℝ) + 1) <;> simp [h]
      have hn_nn : 0 ≤ (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d))
          ((n : ℝ) + 1)).indicator (fun _ ↦ (1 : ℝ)) x := by
        by_cases h : x ∈ D ∩ Metric.ball 0 ((n : ℝ) + 1) <;> simp [h]
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hxT.le hm_nn),
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hxT.le hn_nn)]
  have hsup_ae : (fun x ↦ ⨆ n : ℕ, u_fn n x) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (((dirichletSemigroup hadm hD).op t f).1 x) := by
    filter_upwards [((dirichletSemigroup hadm hD).op t f).2, hT_nn] with x hxD _
    by_cases hmem : x ∈ D
    · obtain ⟨n₀, hn₀⟩ := exists_nat_gt ‖x‖
      have hxB : ∀ n ≥ n₀,
          x ∈ D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1) :=
        fun n hn ↦ ⟨hmem, by
          rw [Metric.mem_ball, dist_zero_right]
          exact hn₀.trans_le (by exact_mod_cast le_trans hn (Nat.le_succ n))⟩
      have hev : ∀ᶠ n in atTop,
          u_fn n x = ENNReal.ofReal (((dirichletSemigroup hadm hD).op t f).1 x) := by
        filter_upwards [eventually_ge_atTop n₀] with n hn
        simp [u_fn, hxB n hn]
      exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n h ↦ hu_mono h x)
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    · have hx0 : ((dirichletSemigroup hadm hD).op t f).1 x = 0 := hxD hmem
      have hu0 : ∀ n, u_fn n x = 0 := fun n ↦ by simp [u_fn, hx0]
      simp [hx0, hu0]
  have hlin_le : ∀ n, ∫⁻ x, u_fn n x ≤ ENNReal.ofReal (∫ x, f.1 x) := fun n ↦ by
    have hint_n : Integrable (fun x ↦ ((dirichletSemigroup hadm hD).op t f).1 x *
        (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator
          (fun _ ↦ (1 : ℝ)) x) volume := by
      refine ((Lp.memLp ((dirichletSemigroup hadm hD).op t f).1).integrable_mul
        (Lp.memLp (g_n n).1)).congr ?_
      filter_upwards [hg_ae n] with x hx
      rw [Pi.mul_apply, hx]
    have hnn_n : 0 ≤ᵐ[volume] fun x ↦ ((dirichletSemigroup hadm hD).op t f).1 x *
        (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator
          (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [hT_nn] with x hx
      change 0 ≤ (((dirichletSemigroup hadm hD).op t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) x at hx
      by_cases h : x ∈ D ∩ Metric.ball 0 ((n : ℝ) + 1) <;> simp [h, hx]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq_int : ∫ x, ((dirichletSemigroup hadm hD).op t f).1 x *
          (D ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((n : ℝ) + 1)).indicator
            (fun _ ↦ (1 : ℝ)) x =
        ∫ x, ((dirichletSemigroup hadm hD).op t f).1 x * (g_n n).1 x := by
      refine integral_congr_ae ?_
      filter_upwards [hg_ae n] with x hx; rw [hx]
    rw [heq_int]
    exact hinner_le n
  have hlin_T : ∫⁻ x, ENNReal.ofReal (((dirichletSemigroup hadm hD).op t f).1 x) ≤
      ENNReal.ofReal (∫ x, f.1 x) := by
    rw [← lintegral_congr_ae hsup_ae, lintegral_iSup hu_meas hu_mono]
    exact iSup_le hlin_le
  have hT_int : Integrable (((dirichletSemigroup hadm hD).op t f).1 :
      EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine ⟨(Lp.aestronglyMeasurable _), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hT_nn]
    exact hlin_T.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hT_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hf_nn),
    ofReal_integral_eq_lintegral_ofReal hT_int hT_nn]
  exact hlin_T

private lemma l1_contraction_of_pos_decomp {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (S : ↥(dirichletL2Submodule d D) →L[ℝ] ↥(dirichletL2Submodule d D))
    (hS_nn : ∀ u : ↥(dirichletL2Submodule d D),
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) →
      (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        ((S u).1 : EuclideanSpace ℝ (Fin d) → ℝ))
    (hS_int : ∀ u : ↥(dirichletL2Submodule d D),
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume]
        (u.1 : EuclideanSpace ℝ (Fin d) → ℝ)) →
      Integrable (u.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume →
      Integrable ((S u).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
        ∫ x, (S u).1 x ≤ ∫ x, u.1 x)
    (f : ↥(dirichletL2Submodule d D))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable ((S f).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, |(S f).1 x| ≤ ∫ x, |f.1 x| := by
  have hf_pos_memLp : MemLp (fun x ↦ max (f.1 x) 0) 2 volume :=
    (Lp.memLp f.1).sup (MemLp.zero (p := 2) (μ := volume))
  have hf_neg_memLp : MemLp (fun x ↦ max ((-f.1) x) 0) 2 volume :=
    (Lp.memLp (-f.1)).sup (MemLp.zero (p := 2) (μ := volume))
  have hf_pos_mem : hf_pos_memLp.toLp (fun x ↦ max (f.1 x) 0) ∈
      dirichletL2Submodule d D := by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [MemLp.coeFn_toLp hf_pos_memLp, f.2] with x hx hD0 hnot
    rw [hx, hD0 hnot, max_self]
  let fpos : ↥(dirichletL2Submodule d D) :=
    ⟨hf_pos_memLp.toLp (fun x ↦ max (f.1 x) 0), hf_pos_mem⟩
  have hf_neg_mem : hf_neg_memLp.toLp (fun x ↦ max ((-f.1) x) 0) ∈
      dirichletL2Submodule d D := by
    rw [mem_dirichletL2Submodule_iff]
    filter_upwards [MemLp.coeFn_toLp hf_neg_memLp, Lp.coeFn_neg f.1, f.2]
      with x hx hn hD0 hnot
    rw [hx, hn, Pi.neg_apply, hD0 hnot, neg_zero, max_self]
  let fneg : ↥(dirichletL2Submodule d D) :=
    ⟨hf_neg_memLp.toLp (fun x ↦ max ((-f.1) x) 0), hf_neg_mem⟩
  have hfp_ae : (fpos.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ max (f.1 x) 0 := MemLp.coeFn_toLp hf_pos_memLp
  have hfn_ae : (fneg.1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ max (-f.1 x) 0 := by
    filter_upwards [MemLp.coeFn_toLp hf_neg_memLp, Lp.coeFn_neg f.1] with x hx hn
    rw [hx, hn]; rfl
  have hf_decomp : f = fpos - fneg := by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [Lp.coeFn_sub fpos.1 fneg.1, hfp_ae, hfn_ae] with x hsub hp hn
    change f.1 x = ((fpos.1 - fneg.1 : Lp ℝ 2 volume) : EuclideanSpace ℝ (Fin d) → ℝ) x
    rw [hsub, Pi.sub_apply, hp, hn]
    linarith [max_neg_zero (f.1 x)]
  have hfp_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (fpos.1 : _) := by
    filter_upwards [hfp_ae] with x hx; rw [hx]; exact le_max_right _ _
  have hfn_nn : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ≤ᵐ[volume] (fneg.1 : _) := by
    filter_upwards [hfn_ae] with x hx; rw [hx]; exact le_max_right _ _
  have hfp_int : Integrable (fpos.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine Integrable.mono' hf_int.norm (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hfp_ae] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hfn_int : Integrable (fneg.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume := by
    refine Integrable.mono' hf_int.norm (Lp.aestronglyMeasurable _) ?_
    filter_upwards [hfn_ae] with x hx
    rw [hx, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (neg_le_abs _) (abs_nonneg _)
  obtain ⟨hTp_int, hTp_le⟩ := hS_int fpos hfp_nn hfp_int
  obtain ⟨hTn_int, hTn_le⟩ := hS_int fneg hfn_nn hfn_int
  have hS_sub_ae : ((S f).1 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      fun x ↦ (S fpos).1 x - (S fneg).1 x := by
    have h1 := congrArg Subtype.val (map_sub S fpos fneg)
    rw [← hf_decomp] at h1
    filter_upwards [Lp.coeFn_sub (S fpos).1 (S fneg).1] with x hx
    rw [h1, Submodule.coe_sub, hx, Pi.sub_apply]
  have hS_int' : Integrable ((S f).1 : EuclideanSpace ℝ (Fin d) → ℝ) volume :=
    (hTp_int.sub hTn_int).congr hS_sub_ae.symm
  refine ⟨hS_int', ?_⟩
  have hTp_nn := hS_nn fpos hfp_nn
  have hTn_nn := hS_nn fneg hfn_nn
  have habs_le : ∫ x, |(S f).1 x| ≤ ∫ x, ((S fpos).1 x + (S fneg).1 x) := by
    refine integral_mono_ae hS_int'.abs (hTp_int.add hTn_int) ?_
    filter_upwards [hS_sub_ae, hTp_nn, hTn_nn] with x hx hp hn
    change 0 ≤ (S fpos).1 x at hp
    change 0 ≤ (S fneg).1 x at hn
    rw [hx, abs_le]; constructor <;> linarith
  have habs_f : ∫ x, (fpos.1 x + fneg.1 x) = ∫ x, |f.1 x| := by
    refine integral_congr_ae ?_
    filter_upwards [hfp_ae, hfn_ae] with x hp hn
    rw [hp, hn]
    rcases le_total (f.1 x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  calc ∫ x, |(S f).1 x|
      ≤ ∫ x, ((S fpos).1 x + (S fneg).1 x) := habs_le
    _ = (∫ x, (S fpos).1 x) + ∫ x, (S fneg).1 x := integral_add hTp_int hTn_int
    _ ≤ (∫ x, fpos.1 x) + ∫ x, fneg.1 x := add_le_add hTp_le hTn_le
    _ = ∫ x, (fpos.1 x + fneg.1 x) := (integral_add hfp_int hfn_int).symm
    _ = ∫ x, |f.1 x| := habs_f

lemma dirichletSemigroup_l1_contraction (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 ≤ t) (f : ↥(dirichletL2Submodule d D))
    (hf_int : Integrable (f.1 : EuclideanSpace ℝ (Fin d) → ℝ) volume) :
    Integrable (((dirichletSemigroup hadm hD).op t f).1 :
        EuclideanSpace ℝ (Fin d) → ℝ) volume ∧
      ∫ x, |((dirichletSemigroup hadm hD).op t f).1 x| ≤ ∫ x, |f.1 x| :=
  l1_contraction_of_pos_decomp ((dirichletSemigroup hadm hD).op t)
    (fun _ hu ↦ dirichletSemigroup_nonneg hadm hD ht hu)
    (fun _ hu hi ↦ dirichletSemigroup_l1_integral_le hadm hD ht hu hi)
    f hf_int

end ResolventAndSemigroupOrder

end ProbabilityTheory

