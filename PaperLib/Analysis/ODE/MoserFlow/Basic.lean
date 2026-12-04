module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import TauCeti.Dynamics.Flow.RestPoint

/-!
# Local Moser Flows Near Rest Points and Homotopy Conjugacy

Reusable local time-dependent Moser flow infrastructure near a rest point in finite-dimensional
real normed spaces, verified solely under standard Lean axioms.

1. **Matrix smoothness**: `ContDiffOn` regularity of `Matrix.det` and `Matrix.adjugate` for
   matrix-valued maps (`ODE.contDiffOn_matrix_det`, `ODE.contDiffOn_matrix_adjugate`).
2. **Uniform Lipschitz ball bounds**: extracting a positive radius `ε` and a uniform Lipschitz
   constant `K` on `Metric.ball x₀ ε` for `t ∈ [0, 1)` from joint `C^1` regularity on `T ×ˢ U`
   (`ODE.exists_lipschitzOnWith_of_contDiffOn`).
3. **Smooth local rest-point flows**: existence of a `C^∞` local flow and its inverse from
   either uniform `C^∞` regularity (`ODE.exists_contDiffAt_infty_flow_of_contDiffOn_infty`) or
   pointwise `ContDiffAt ℝ ∞` along `[0, 1] × {x₀}`
   (`ODE.exists_contDiffAt_infty_flow_of_restPoint`), packaged as an `OpenPartialHomeomorph`
   (`ODE.exists_openPartialHomeomorph_flow_of_restPoint`).
4. **Moser homotopy theorems**: right-equivalence (`ODE.moser_homotopy_right_equiv`) and
   $\mathcal{A}$-equivalence homotopy conjugation (`ODE.moser_homotopy_conjugacy`), together with
   explicit polynomial/rational scaling witnesses.

## Main declarations

* `ODE.contDiffOn_matrix_det`, `ODE.contDiffOn_matrix_adjugate`
* `ODE.exists_lipschitzOnWith_of_contDiffOn`
* `ODE.exists_contDiffAt_infty_flow_of_contDiffOn_infty`
* `ODE.exists_contDiffAt_infty_flow_of_restPoint`
* `ODE.exists_openPartialHomeomorph_flow_of_restPoint`
* `ODE.moser_homotopy_right_equiv`, `ODE.moser_homotopy_conjugacy`
* `ODE.moser_homotopy_right_equiv_scaling_witness`,
  `ODE.moser_homotopy_conjugacy_quadratic_witness`
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix NNReal

namespace ODE

/-! ### 1. Matrix determinant and adjugate smoothness -/

private lemma contDiffOn_finset_prod {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ∞ω} {S : Set P} (t : Finset ι) {f : ι → P → ℝ}
    (hf : ∀ i ∈ t, ContDiffOn ℝ m (f i) S) :
    ContDiffOn ℝ m (fun p ↦ ∏ i ∈ t, f i p) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a t ha ih =>
    have hmul : (fun p ↦ ∏ i ∈ insert a t, f i p) = fun p ↦ f a p * ∏ i ∈ t, f i p :=
      funext fun p ↦ Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Smoothness of the determinant of a matrix-valued map with `ContDiffOn` entries. -/
theorem contDiffOn_matrix_det {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {m : ℕ∞ω} {S : Set P} {M : P → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ m (fun p ↦ M p i j) S) :
    ContDiffOn ℝ m (fun p ↦ (M p).det) S := by
  rw [show (fun p ↦ (M p).det) =
      fun p ↦ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M p (σ i) i from
    funext fun p ↦ Matrix.det_apply (M p)]
  exact ContDiffOn.sum fun σ _ ↦
    (contDiffOn_finset_prod Finset.univ fun i _ ↦ hM (σ i) i).const_smul (Equiv.Perm.sign σ)

/-- Smoothness of every entry of the adjugate of a matrix-valued map with `ContDiffOn` entries. -/
theorem contDiffOn_matrix_adjugate {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {n : ℕ} {m : ℕ∞ω} {S : Set P} {M : P → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ m (fun p ↦ M p i j) S) (i j : Fin n) :
    ContDiffOn ℝ m (fun p ↦ (M p).adjugate i j) S := by
  rw [show (fun p ↦ (M p).adjugate i j) = fun p ↦ ((M p).updateRow j (Pi.single i 1)).det from
    funext fun p ↦ Matrix.adjugate_apply (M p) i j]
  refine contDiffOn_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha; simpa [Matrix.updateRow_self] using contDiffOn_const
  · simpa [Matrix.updateRow_ne ha] using hM a b

/-! ### 2. Uniform Lipschitz ball extraction and `C^∞` rest-point flows -/

/-- A `C^1` time-dependent vector field on `T ×ˢ U` with `[0, 1] ⊆ T` and `x₀ ∈ U` admits a
closed ball `closedBall x₀ ε ⊆ U` on which `X t` is uniformly `K`-Lipschitz on `ball x₀ ε` for
all `t ∈ [0, 1)`. -/
theorem exists_lipschitzOnWith_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℝ → E → E} {T : Set ℝ} {U : Set E} {x₀ : E}
    (hT : IsOpen T) (hU : IsOpen U) (hTI : Set.Icc (0 : ℝ) 1 ⊆ T) (hx₀ : x₀ ∈ U)
    (hX : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ X p.1 p.2) (T ×ˢ U)) :
    ∃ (ε : ℝ) (K : ℝ≥0), 0 < ε ∧ Metric.closedBall x₀ ε ⊆ U ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, LipschitzOnWith K (X t) (Metric.ball x₀ ε) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hcb_sub : Metric.closedBall x₀ ε ⊆ U := fun x hx ↦ hδU (by
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hx
    dsimp [ε] at hx
    linarith)
  have hball_sub : Metric.ball x₀ ε ⊆ U := Metric.ball_subset_closedBall.trans hcb_sub
  have hD_cont : ContinuousOn
      (fun p : ℝ × E ↦ ‖fderiv ℝ (fun z : ℝ × E ↦ X z.1 z.2) p‖)
      (Set.Icc 0 1 ×ˢ Metric.closedBall x₀ ε) := by
    have hf := (hX.continuousOn_fderivWithin
      (hT.prod hU).uniqueDiffOn le_rfl).mono (Set.prod_mono hTI hcb_sub)
    exact (hf.congr fun p hp ↦
      (fderivWithin_of_isOpen (hT.prod hU) ⟨hTI hp.1, hcb_sub hp.2⟩).symm).norm
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall x₀ ε)).exists_bound_of_continuousOn hD_cont
  refine ⟨ε, Real.toNNReal (max C 0), hε, hcb_sub, fun t ht ↦
    (convex_ball x₀ ε).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      (fun q hq ↦ ?_) (fun q hq ↦ ?_)⟩
  · have hp : (t, q) ∈ T ×ˢ U := ⟨hTI ⟨ht.1, ht.2.le⟩, hball_sub hq⟩
    exact ((hX.differentiableOn (by norm_num) (t, q) hp).differentiableAt
      ((hT.prod hU).mem_nhds hp)).comp q
      ((differentiableAt_const t).prodMk differentiableAt_id)
  · have hp : (t, q) ∈ T ×ˢ U := ⟨hTI ⟨ht.1, ht.2.le⟩, hball_sub hq⟩
    have hdiff := (hX.differentiableOn (by norm_num) (t, q) hp).differentiableAt
      ((hT.prod hU).mem_nhds hp)
    have hcomp : HasFDerivAt (X t)
        ((fderiv ℝ (fun z : ℝ × E ↦ X z.1 z.2) (t, q)).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) q :=
      hdiff.hasFDerivAt.comp q ((hasFDerivAt_const t q).prodMk (hasFDerivAt_id q))
    rw [hcomp.fderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
    have hle := hC (t, q) ⟨⟨ht.1, ht.2.le⟩, Metric.ball_subset_closedBall hq⟩
    calc ‖(fderiv ℝ (fun z : ℝ × E ↦ X z.1 z.2) (t, q)).comp
          (ContinuousLinearMap.inr ℝ ℝ E)‖
        ≤ ‖fderiv ℝ (fun z : ℝ × E ↦ X z.1 z.2) (t, q)‖ *
            ‖ContinuousLinearMap.inr ℝ ℝ E‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fun z : ℝ × E ↦ X z.1 z.2) (t, q)‖ * 1 :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inr_le_one ..) (norm_nonneg _)
      _ ≤ max C 0 := by rw [mul_one]; exact (le_abs_self _).trans (hle.trans (le_max_left C 0))

/-- Local `C^∞` time-dependent flow near a rest point from uniform `C^∞` regularity on `T ×ˢ U`
with `[0, 1] ⊆ T`, `x₀ ∈ U`, and `X t x₀ = 0` for `t ∈ [0, 1]`. -/
theorem exists_contDiffAt_infty_flow_of_contDiffOn_infty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℝ → E → E} {T : Set ℝ} {U : Set E} {x₀ : E}
    (hT : IsOpen T) (hU : IsOpen U) (hTI : Set.Icc (0 : ℝ) 1 ⊆ T) (hx₀ : x₀ ∈ U)
    (hX : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (T ×ˢ U))
    (hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t x₀ = 0) :
    ∃ (ψ : ℝ → E → E) (ψ' : E → E),
      ContDiffAt ℝ ∞ (ψ 1) x₀ ∧ ContDiffAt ℝ ∞ ψ' x₀ ∧
      Function.LeftInverse ψ' (ψ 1) ∧ Function.RightInverse ψ' (ψ 1) ∧
      ψ 0 = id ∧ (∀ t, ψ t x₀ = x₀) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ψ t x ∈ U ∧ HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t := by
  let X' : ℝ → E → E := fun t x ↦ X t x - X t x₀
  have hX'_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × E ↦ X' p.1 p.2) (T ×ˢ U) := by
    have h0 : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ X p.1 x₀) (T ×ˢ U) :=
      hX.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun p hp ↦ ⟨hp.1, hx₀⟩
    exact hX.sub h0
  obtain ⟨ψ, ψ', hψ1, hψ', hleft, hright, hψ0, hfix, horb⟩ :=
    TauCeti.exists_eventually_forall_hasDerivAt_fderiv_of_contDiffOn (r := (⊤ : ℕ∞)) le_top
      hT hU hTI hx₀ hX'_cd (fun t _ ↦ by simp [X'])
  refine ⟨ψ, ψ', hψ1.contDiffAt, hψ'.contDiffAt, hleft, hright, hψ0,
    hfix x₀ (fun t _ ↦ by simp [X']), ?_⟩
  filter_upwards [horb] with x hx t ht
  refine ⟨(hx t ht).1, ?_⟩
  have hXt : X' t (ψ t x) = X t (ψ t x) := by simp [X', hX₀ t ht]
  simpa [hXt] using (hx t ht).2.1

private lemma exists_tube_contDiffOn_of_forall_mem_Icc {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ → E → F} {x₀ : E} {m : ℕ}
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ G p.1 p.2) (t, x₀)) :
    ∃ (T : Set ℝ) (U : Set E), IsOpen T ∧ IsOpen U ∧ Set.Icc (0 : ℝ) 1 ⊆ T ∧ x₀ ∈ U ∧
      ContDiffOn ℝ m (fun p : ℝ × E ↦ G p.1 p.2) (T ×ˢ U) := by
  let S : Set (ℝ × E) := {p | ContDiffAt ℝ (m : ℕ∞ω) (fun q : ℝ × E ↦ G q.1 q.2) p}
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.2 fun _ hp ↦ hp.eventually (by simp)
  have hS_cd : ContDiffOn ℝ m (fun q : ℝ × E ↦ G q.1 q.2) S :=
    hS_open.contDiffOn_iff.2 fun _ h ↦ h
  have hsub : Set.Icc (0 : ℝ) 1 ×ˢ ({x₀} : Set E) ⊆ S := fun p hp ↦ by
    rcases hp with ⟨ht, hx⟩
    have hx' : p.2 = x₀ := Set.mem_singleton_iff.mp hx
    change ContDiffAt ℝ (m : ℕ∞ω) (fun q : ℝ × E ↦ G q.1 q.2) (p.1, p.2)
    rw [hx']
    exact (hG p.1 ht).of_le (by simp)
  obtain ⟨T, U, hT, hU, hTI, hxU, hTU⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_singleton (x := x₀)) hS_open hsub
  exact ⟨T, U, hT, hU, hTI, hxU rfl, hS_cd.mono hTU⟩

private lemma exists_contDiffAt_infty_flow_of_restPoint_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℝ → E → E} {x₀ : E}
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (t, x₀))
    (hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t x₀ = 0) :
    ∃ (ψ : ℝ → E → E) (ψ' : E → E) (ε : ℝ) (K : ℝ≥0),
      0 < ε ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, LipschitzOnWith K (X t) (Metric.ball x₀ ε)) ∧
      Continuous (ψ 1) ∧ Continuous ψ' ∧
      ContDiffAt ℝ ∞ (ψ 1) x₀ ∧ ContDiffAt ℝ ∞ ψ' x₀ ∧
      Function.LeftInverse ψ' (ψ 1) ∧ Function.RightInverse ψ' (ψ 1) ∧
      ψ 0 = id ∧ (∀ t, ψ t x₀ = x₀) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ψ t x ∈ Metric.ball x₀ ε ∧ HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t) ∧
      (∀ W ∈ 𝓝 x₀, ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t x ∈ W) := by
  let X' : ℝ → E → E := fun t x ↦ X t x - X t x₀
  have hX'_cdAt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ X' p.1 p.2) (t, x₀) := fun t ht ↦ by
    have h0 : ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ X p.1 x₀) (t, x₀) :=
      (hX t ht).comp (t, x₀) (contDiffAt_fst.prodMk contDiffAt_const)
    exact (hX t ht).sub h0
  have hX'₀ : ∀ t, X' t x₀ = 0 := fun t ↦ by simp [X']
  have hX'_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, X' t x = X t x := fun t ht x ↦ by
    simp [X', hX₀ t ht]
  obtain ⟨T₁, U₁, hT₁, hU₁, hTI₁, hxU₁, hcd₁⟩ :=
    exists_tube_contDiffOn_of_forall_mem_Icc (m := 1) hX'_cdAt
  obtain ⟨ε, K, hε, hcb_sub, hK'⟩ :=
    exists_lipschitzOnWith_of_contDiffOn hT₁ hU₁ hTI₁ hxU₁ hcd₁
  have hball_sub : Metric.ball x₀ ε ⊆ U₁ := Metric.ball_subset_closedBall.trans hcb_sub
  have hK : ∀ t ∈ Set.Ico (0 : ℝ) 1, LipschitzOnWith K (X t) (Metric.ball x₀ ε) :=
    fun t ht x hx y hy ↦ by
      simpa [hX'_eq t ⟨ht.1, ht.2.le⟩] using hK' t ht hx hy
  obtain ⟨ψ, ψ', hψ1_cd1, hψ'_cd1, hleft, hright, hψ0, hfix, horb'⟩ :=
    TauCeti.exists_eventually_forall_hasDerivAt_fderiv_of_contDiffOn (r := (1 : ℕ∞)) le_rfl
      hT₁ Metric.isOpen_ball hTI₁ (Metric.mem_ball_self hε)
      (hcd₁.mono (Set.prod_mono Subset.rfl hball_sub)) (fun t _ ↦ hX'₀ t)
  have hψ_fix : ∀ t, ψ t x₀ = x₀ := hfix x₀ (fun t _ ↦ hX'₀ t)
  have hψ'0 : ψ' x₀ = x₀ := by
    calc ψ' x₀ = ψ' (ψ 1 x₀) := by rw [hψ_fix 1]
      _ = x₀ := hleft x₀
  have hψ1_cont : Continuous (ψ 1) := hψ1_cd1.continuous
  have hψ'_cont : Continuous ψ' := hψ'_cd1.continuous
  have hψ_cd_nat : ∀ m : ℕ, 1 ≤ m → ContDiffAt ℝ m (ψ 1) x₀ ∧ ContDiffAt ℝ m ψ' x₀ := by
    intro m hm
    obtain ⟨Tm, Um, hTm, hUm, hTIm, hxUm, hcdm⟩ :=
      exists_tube_contDiffOn_of_forall_mem_Icc (m := m) hX'_cdAt
    have hcdm' : ContDiffOn ℝ (m : ℕ∞) (fun p : ℝ × E ↦ X' p.1 p.2)
        ((T₁ ∩ Tm) ×ˢ (Metric.ball x₀ ε ∩ Um)) :=
      hcdm.mono (Set.prod_mono Set.inter_subset_right Set.inter_subset_right)
    obtain ⟨ψm, ψm', hψm1_cd, hψm'_cd, hψm_left, -, hψm0, -, horbm⟩ :=
      TauCeti.exists_eventually_forall_hasDerivAt_fderiv_of_contDiffOn (r := (m : ℕ∞))
        (by exact_mod_cast hm) (hT₁.inter hTm) (Metric.isOpen_ball.inter hUm)
        (Set.subset_inter hTI₁ hTIm) ⟨Metric.mem_ball_self hε, hxUm⟩ hcdm' (fun t _ ↦ hX'₀ t)
    have hψ1_eq : ψ 1 =ᶠ[𝓝 x₀] ψm 1 := by
      filter_upwards [horb', horbm] with x hx hxm
      exact ODE_solution_unique_of_mem_Icc_right (K := K) (v := X')
        (s := fun _ ↦ Metric.ball x₀ ε) hK'
        (fun t ht ↦ (hx t ht).2.1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hx t ⟨ht.1, ht.2.le⟩).2.1.hasDerivWithinAt)
        (fun t ht ↦ (hx t ⟨ht.1, ht.2.le⟩).1)
        (fun t ht ↦ (hxm t ht).2.1.continuousAt.continuousWithinAt)
        (fun t ht ↦ (hxm t ⟨ht.1, ht.2.le⟩).2.1.hasDerivWithinAt)
        (fun t ht ↦ (hxm t ⟨ht.1, ht.2.le⟩).1.1)
        (by simp [hψ0, hψm0]) (Set.right_mem_Icc.mpr zero_le_one)
    have hψ'_eq : ψ' =ᶠ[𝓝 x₀] ψm' := by
      have hpull := hψ'_cont.continuousAt.tendsto.eventually (hψ'0 ▸ hψ1_eq)
      filter_upwards [hpull] with y hy
      calc ψ' y = ψm' (ψm 1 (ψ' y)) := (hψm_left (ψ' y)).symm
        _ = ψm' (ψ 1 (ψ' y)) := by rw [hy]
        _ = ψm' y := by rw [hright y]
    exact ⟨hψm1_cd.contDiffAt.congr_of_eventuallyEq hψ1_eq,
      hψm'_cd.contDiffAt.congr_of_eventuallyEq hψ'_eq⟩
  have hψ1_inf : ContDiffAt ℝ ∞ (ψ 1) x₀ := contDiffAt_infty.mpr fun m ↦ match m with
    | 0 => (hψ_cd_nat 1 le_rfl).1.of_le (by norm_num)
    | m + 1 => (hψ_cd_nat (m + 1) (by omega)).1
  have hψ'_inf : ContDiffAt ℝ ∞ ψ' x₀ := contDiffAt_infty.mpr fun m ↦ match m with
    | 0 => (hψ_cd_nat 1 le_rfl).2.of_le (by norm_num)
    | m + 1 => (hψ_cd_nat (m + 1) (by omega)).2
  have horb : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ψ t x ∈ Metric.ball x₀ ε ∧ HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t := by
    filter_upwards [horb'] with x hx t ht
    exact ⟨(hx t ht).1, by simpa [hX'_eq t ht (ψ t x)] using (hx t ht).2.1⟩
  have hstay : ∀ W ∈ 𝓝 x₀, ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t x ∈ W := by
    intro W hW
    obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp (isOpen_interior) x₀
      (mem_interior_iff_mem_nhds.mpr hW)
    have hexp_pos : 0 < Real.exp (K : ℝ) := Real.exp_pos _
    filter_upwards [horb, Metric.ball_mem_nhds x₀ (div_pos hδ hexp_pos)] with x hx hxδ t ht
    have hcont : ContinuousOn (fun s ↦ ψ s x) (Set.Icc (0 : ℝ) 1) :=
      fun s hs ↦ (hx s hs).2.continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ ψ τ x) (X s (ψ s x)) (Set.Ici s) s :=
      fun s hs ↦ (hx s ⟨hs.1, hs.2.le⟩).2.hasDerivWithinAt
    have hconst_deriv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt (fun _ : ℝ ↦ x₀) (X s x₀) (Set.Ici s) s := fun s hs ↦ by
      rw [hX₀ s ⟨hs.1, hs.2.le⟩]
      exact hasDerivWithinAt_const s (Set.Ici s) x₀
    have hbound := dist_le_of_trajectories_ODE_of_mem (δ := dist x x₀) hK hcont hderiv
      (fun s hs ↦ (hx s ⟨hs.1, hs.2.le⟩).1)
      continuousOn_const hconst_deriv (fun _ _ ↦ Metric.mem_ball_self hε)
      (le_of_eq (by simp [hψ0])) t ht
    have hKt : Real.exp ((K : ℝ) * (t - 0)) ≤ Real.exp (K : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      have : t - 0 ≤ 1 := by linarith [ht.2]
      nlinarith [K.coe_nonneg]
    have hlt : dist (ψ t x) x₀ < δ := by
      calc dist (ψ t x) x₀ ≤ dist x x₀ * Real.exp ((K : ℝ) * (t - 0)) := hbound
        _ ≤ dist x x₀ * Real.exp (K : ℝ) :=
            mul_le_mul_of_nonneg_left hKt dist_nonneg
        _ < (δ / Real.exp (K : ℝ)) * Real.exp (K : ℝ) :=
            mul_lt_mul_of_pos_right (Metric.mem_ball.mp hxδ) hexp_pos
        _ = δ := div_mul_cancel₀ δ hexp_pos.ne'
    exact interior_subset (hδW (Metric.mem_ball.mpr hlt))
  exact ⟨ψ, ψ', ε, K, hε, hK, hψ1_cont, hψ'_cont, hψ1_inf, hψ'_inf,
    hleft, hright, hψ0, hψ_fix, horb, hstay⟩

/-- **Shrinking-neighborhood rest-point flow**: if `X` is `ContDiffAt ℝ ∞` at `(t, x₀)` for all
`t ∈ [0, 1]` and vanishes at `x₀` along `[0, 1]`, there exists a local flow `ψ` near `x₀` whose
time-one map and inverse `ψ'` are `ContDiffAt ℝ ∞` at `x₀`. -/
theorem exists_contDiffAt_infty_flow_of_restPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℝ → E → E} {x₀ : E}
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (t, x₀))
    (hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t x₀ = 0) :
    ∃ (ψ : ℝ → E → E) (ψ' : E → E),
      ContDiffAt ℝ ∞ (ψ 1) x₀ ∧ ContDiffAt ℝ ∞ ψ' x₀ ∧
      Function.LeftInverse ψ' (ψ 1) ∧ Function.RightInverse ψ' (ψ 1) ∧
      ψ 0 = id ∧ (∀ t, ψ t x₀ = x₀) ∧
      (∀ᶠ x in 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ψ s x) (X t (ψ t x)) t) := by
  obtain ⟨ψ, ψ', _, _, _, _, _, _, hψ1, hψ', hleft, hright, hψ0, hfix, horb, -⟩ :=
    exists_contDiffAt_infty_flow_of_restPoint_aux hX hX₀
  exact ⟨ψ, ψ', hψ1, hψ', hleft, hright, hψ0, hfix,
    horb.mono fun x hx t ht ↦ (hx t ht).2⟩

/-- Packages the time-one map of the local `C^∞` rest-point flow as an
`OpenPartialHomeomorph E E` fixing `x₀` with `C^∞` germ and inverse germ at `x₀`. -/
theorem exists_openPartialHomeomorph_flow_of_restPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℝ → E → E} {x₀ : E}
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (t, x₀))
    (hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t x₀ = 0) :
    ∃ φ : OpenPartialHomeomorph E E,
      x₀ ∈ φ.source ∧ φ x₀ = x₀ ∧ ContDiffAt ℝ ∞ φ x₀ ∧ ContDiffAt ℝ ∞ φ.symm x₀ := by
  obtain ⟨ψ, ψ', _, _, _, _, hψ1c, hψ'c, hψ1, hψ', hleft, hright, -, hfix, -, -⟩ :=
    exists_contDiffAt_infty_flow_of_restPoint_aux hX hX₀
  let h : E ≃ₜ E := ⟨⟨ψ 1, ψ', hleft, hright⟩, hψ1c, hψ'c⟩
  refine ⟨h.toOpenPartialHomeomorph, Set.mem_univ x₀, hfix 1, hψ1, hψ'⟩

/-! ### 3. Moser homotopy right-equivalence and conjugation -/

private lemma hasDerivAt_homotopy_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ → E → F} {γ : ℝ → E} {τ : ℝ} {u : E} {v : F}
    (hHd : DifferentiableAt ℝ (fun p : ℝ × E ↦ H p.1 p.2) (τ, γ τ))
    (hγ : HasDerivAt γ u τ)
    (hHt : HasDerivAt (fun s ↦ H s (γ τ)) v τ) :
    HasDerivAt (fun s ↦ H s (γ s)) (v + fderiv ℝ (H τ) (γ τ) u) τ := by
  let L := fderiv ℝ (fun p : ℝ × E ↦ H p.1 p.2) (τ, γ τ)
  have hcomp : HasDerivAt (fun s ↦ H s (γ s)) (L (1, u)) τ := by
    have hd := hHd.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id' τ).prodMk hγ)
    exact hd
  have htime : HasDerivAt (fun s ↦ H s (γ τ)) (L (1, 0)) τ := by
    have hd := hHd.hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_id' τ).prodMk (hasDerivAt_const τ (γ τ)))
    exact hd
  have hLtime : L (1, 0) = v := htime.unique hHt
  have hspace : HasFDerivAt (H τ) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (γ τ) :=
    hHd.hasFDerivAt.comp (γ τ) ((hasFDerivAt_const τ (γ τ)).prodMk (hasFDerivAt_id (γ τ)))
  have hLspace : fderiv ℝ (H τ) (γ τ) u = L (0, u) := by
    rw [hspace.fderiv]; rfl
  have hsplit : L (1, u) = L (1, 0) + L (0, u) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [hsplit, hLtime, ← hLspace] at hcomp
  exact hcomp

/-- **Moser homotopy right-equivalence**: if a `C^∞` homotopy `H : ℝ → E → F` near `[0, 1] × {x₀}`
satisfies the homological equation `∂_t H(t, x) = -D_x H_t(x)(X_t(x))` near `x₀` for a `C^∞`
time-dependent field `X` vanishing at `x₀`, then there is a local `C^∞` diffeomorphism `φ` fixing
`x₀` such that `H 1 (φ x) = H 0 x` near `x₀`. -/
theorem moser_homotopy_right_equiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : ℝ → E → F} {X : ℝ → E → E} {x₀ : E}
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ H p.1 p.2) (t, x₀))
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (t, x₀))
    (hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t x₀ = 0)
    (hEq : ∃ U ∈ 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U,
      HasDerivAt (fun τ ↦ H τ x) (-(fderiv ℝ (H t) x (X t x))) t) :
    ∃ φ : OpenPartialHomeomorph E E,
      x₀ ∈ φ.source ∧ φ x₀ = x₀ ∧ ContDiffAt ℝ ∞ φ x₀ ∧ ContDiffAt ℝ ∞ φ.symm x₀ ∧
      ∀ᶠ x in 𝓝 x₀, H 1 (φ x) = H 0 x := by
  obtain ⟨U, hU, hEqU⟩ := hEq
  obtain ⟨TH, UH, hTH, hUH, hTIH, hxUH, hH_cd1⟩ :=
    exists_tube_contDiffOn_of_forall_mem_Icc (m := 1) hH
  obtain ⟨ψ, ψ', _, _, _, _, hψ1c, hψ'c, hψ1, hψ', hleft, hright, hψ0, hfix, horb, hstay⟩ :=
    exists_contDiffAt_infty_flow_of_restPoint_aux hX hX₀
  let h : E ≃ₜ E := ⟨⟨ψ 1, ψ', hleft, hright⟩, hψ1c, hψ'c⟩
  refine ⟨h.toOpenPartialHomeomorph, Set.mem_univ x₀, hfix 1, hψ1, hψ', ?_⟩
  have hstayW := hstay (UH ∩ U) (Filter.inter_mem (hUH.mem_nhds hxUH) hU)
  filter_upwards [horb, hstayW] with x hx hxW
  let Φ : ℝ → F := fun τ ↦ H τ (ψ τ x)
  have hΦ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ 0 τ := fun τ hτ ↦ by
    have hmem : (τ, ψ τ x) ∈ TH ×ˢ UH := ⟨hTIH hτ, (hxW τ hτ).1⟩
    have hHd := (hH_cd1.differentiableOn (by norm_num) (τ, ψ τ x) hmem).differentiableAt
      ((hTH.prod hUH).mem_nhds hmem)
    have hd := hasDerivAt_homotopy_comp hHd (hx τ hτ).2
      (hEqU τ hτ (ψ τ x) (hxW τ hτ).2)
    simpa [Φ, neg_add_cancel] using hd
  have hconst : Φ 1 = Φ 0 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun τ hτ ↦ (hΦ_deriv τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by
        rw [(hΦ_deriv τ hτ).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc zero_lt_one τ hτ)]
        simp)
      (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  simpa [Φ, h, hψ0] using hconst

/-- **Moser homotopy conjugation ($\mathcal{A}$-equivalence)**: if a `C^∞` homotopy
`H : ℝ → E → F` near `[0, 1] × {x₀}` satisfies `H t x₀ = y₀` and the infinitesimal conjugation
equation `∂_t H(t, x) = Y_t(H_t(x)) - D_x H_t(x)(X_t(x))` near `x₀` for `C^∞` fields `X` at
`x₀` and `Y` at `y₀`, then there exist local `C^∞` diffeomorphisms `φ` near `x₀` and `Φ` near
`y₀` satisfying `Φ (H 0 x) = H 1 (φ x)` and `Φ.symm (H 1 (φ x)) = H 0 x` near `x₀`. -/
theorem moser_homotopy_conjugacy {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : ℝ → E → F} {X : ℝ → E → E} {Y : ℝ → F → F} {x₀ : E} {y₀ : F}
    (hH : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ H p.1 p.2) (t, x₀))
    (hX : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × E ↦ X p.1 p.2) (t, x₀))
    (hY : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (fun p : ℝ × F ↦ Y p.1 p.2) (t, y₀))
    (hH₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t x₀ = y₀)
    (hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t x₀ = 0)
    (hY₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Y t y₀ = 0)
    (hEq : ∃ U ∈ 𝓝 x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U,
      HasDerivAt (fun τ ↦ H τ x) (Y t (H t x) - fderiv ℝ (H t) x (X t x)) t) :
    ∃ (φ : OpenPartialHomeomorph E E) (Φ : OpenPartialHomeomorph F F),
      x₀ ∈ φ.source ∧ φ x₀ = x₀ ∧ ContDiffAt ℝ ∞ φ x₀ ∧ ContDiffAt ℝ ∞ φ.symm x₀ ∧
      y₀ ∈ Φ.source ∧ Φ y₀ = y₀ ∧ ContDiffAt ℝ ∞ Φ y₀ ∧ ContDiffAt ℝ ∞ Φ.symm y₀ ∧
      (∀ᶠ x in 𝓝 x₀, H 1 (φ x) ∈ Φ.source ∧ Φ.symm (H 1 (φ x)) = H 0 x) ∧
      (∀ᶠ x in 𝓝 x₀, H 0 x ∈ Φ.source ∧ Φ (H 0 x) = H 1 (φ x)) := by
  obtain ⟨U, hU, hEqU⟩ := hEq
  obtain ⟨TH, UH, hTH, hUH, hTIH, hxUH, hH_cd1⟩ :=
    exists_tube_contDiffOn_of_forall_mem_Icc (m := 1) hH
  obtain ⟨ψ, ψ', _, _, _, _, hψ1c, hψ'c, hψ1, hψ', hψl, hψr, hψ0, hψfix, horbX, hstayX⟩ :=
    exists_contDiffAt_infty_flow_of_restPoint_aux hX hX₀
  obtain ⟨χ, χ', εY, KY, hεY, hKY, hχ1c, hχ'c, hχ1, hχ', hχl, hχr, hχ0, hχfix, horbY, -⟩ :=
    exists_contDiffAt_infty_flow_of_restPoint_aux hY hY₀
  have hO_open : IsOpen ((TH ×ˢ UH) ∩ (fun p : ℝ × E ↦ H p.1 p.2) ⁻¹' Metric.ball y₀ εY) :=
    hH_cd1.continuousOn.isOpen_inter_preimage (hTH.prod hUH) Metric.isOpen_ball
  obtain ⟨T₁, W₁, -, hW₁, hTI_W₁, hxW₁, hW₁_sub⟩ := generalized_tube_lemma
    isCompact_Icc (isCompact_singleton (x := x₀)) hO_open fun p hp ↦ by
      refine ⟨⟨hTIH hp.1, ?_⟩, ?_⟩
      · rw [Set.mem_singleton_iff.mp hp.2]; exact hxUH
      · change H p.1 p.2 ∈ Metric.ball y₀ εY
        rw [Set.mem_singleton_iff.mp hp.2, hH₀ p.1 hp.1]
        exact Metric.mem_ball_self hεY
  have hH0_cont : ContinuousAt (H 0) x₀ :=
    (hH 0 (Set.left_mem_Icc.mpr zero_le_one)).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hH0_ten : Tendsto (H 0) (𝓝 x₀) (𝓝 y₀) := by
    have ht := hH0_cont.tendsto
    rwa [hH₀ 0 (Set.left_mem_Icc.mpr zero_le_one)] at ht
  have hH0_pull := hH0_ten.eventually horbY
  have hstayW := hstayX (W₁ ∩ (UH ∩ U))
    (Filter.inter_mem (hW₁.mem_nhds (hxW₁ rfl)) (Filter.inter_mem (hUH.mem_nhds hxUH) hU))
  have heq_flow : ∀ᶠ x in 𝓝 x₀, H 1 (ψ 1 x) = χ 1 (H 0 x) := by
    filter_upwards [horbX, hstayW, hH0_pull] with x hx hW hχx
    have hγ_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ H s (ψ s x)) (Y τ (H τ (ψ τ x))) τ := fun τ hτ ↦ by
      have hmem : (τ, ψ τ x) ∈ TH ×ˢ UH := ⟨hTIH hτ, (hW τ hτ).2.1⟩
      have hHd := (hH_cd1.differentiableOn (by norm_num) (τ, ψ τ x) hmem).differentiableAt
        ((hTH.prod hUH).mem_nhds hmem)
      have hd := hasDerivAt_homotopy_comp hHd (hx τ hτ).2
        (hEqU τ hτ (ψ τ x) (hW τ hτ).2.2)
      simpa [sub_add_cancel] using hd
    have hγ_ball : ∀ τ ∈ Set.Ico (0 : ℝ) 1, H τ (ψ τ x) ∈ Metric.ball y₀ εY := fun τ hτ ↦
      (hW₁_sub (Set.mk_mem_prod (hTI_W₁ ⟨hτ.1, hτ.2.le⟩) (hW τ ⟨hτ.1, hτ.2.le⟩).1)).2
    have huniq := ODE_solution_unique_of_mem_Icc_right (K := KY) (v := Y)
      (s := fun _ ↦ Metric.ball y₀ εY) hKY
      (fun τ hτ ↦ (hγ_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hγ_deriv τ ⟨hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      hγ_ball
      (fun τ hτ ↦ (hχx τ hτ).2.continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hχx τ ⟨hτ.1, hτ.2.le⟩).2.hasDerivWithinAt)
      (fun τ hτ ↦ (hχx τ ⟨hτ.1, hτ.2.le⟩).1)
      (by simp [hψ0, hχ0]) (Set.right_mem_Icc.mpr zero_le_one)
    exact huniq
  let hφ : E ≃ₜ E := ⟨⟨ψ 1, ψ', hψl, hψr⟩, hψ1c, hψ'c⟩
  let hΦ : F ≃ₜ F := ⟨⟨χ 1, χ', hχl, hχr⟩, hχ1c, hχ'c⟩
  refine ⟨hφ.toOpenPartialHomeomorph, hΦ.toOpenPartialHomeomorph,
    Set.mem_univ x₀, hψfix 1, hψ1, hψ',
    Set.mem_univ y₀, hχfix 1, hχ1, hχ', ?_, ?_⟩
  · filter_upwards [heq_flow] with x hx
    refine ⟨Set.mem_univ _, ?_⟩
    change χ' (H 1 (ψ 1 x)) = H 0 x
    rw [hx, hχl (H 0 x)]
  · filter_upwards [heq_flow] with x hx
    refine ⟨Set.mem_univ _, ?_⟩
    change χ 1 (H 0 x) = H 1 (ψ 1 x)
    exact hx.symm

/-! ### 4. Concrete non-vacuity witnesses -/

section Witnesses

/-- **Concrete right-equivalence witness**: the scaling homotopy `H t x = (1 + t) * x ^ 2` with
nonzero time-dependent Moser vector field `X t x = -(2 * (1 + t))⁻¹ * x` produces a local
`C^∞` diffeomorphism `φ` near `0` satisfying `2 * (φ x) ^ 2 = x ^ 2`. -/
theorem moser_homotopy_right_equiv_scaling_witness :
    ∃ φ : OpenPartialHomeomorph ℝ ℝ,
      (0 : ℝ) ∈ φ.source ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), (2 : ℝ) * (φ x) ^ 2 = x ^ 2 := by
  let H : ℝ → ℝ → ℝ := fun t x ↦ (1 + t) * x ^ 2
  let X : ℝ → ℝ → ℝ := fun t x ↦ -(2 * (1 + t))⁻¹ * x
  have hH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ H p.1 p.2) (t, 0) := fun t _ ↦
    (contDiffAt_const.add contDiffAt_fst).mul (contDiffAt_snd.pow 2)
  have hX : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ X p.1 p.2) (t, 0) := fun t ht ↦ by
    have hne : (2 : ℝ) * (1 + t) ≠ 0 := by linarith [ht.1]
    exact (((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_fst)).inv hne).neg).mul
      contDiffAt_snd
  have hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t 0 = 0 := fun t _ ↦ by simp [X]
  have hEq : ∃ U ∈ 𝓝 (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ U,
      HasDerivAt (fun τ ↦ H τ x) (-(fderiv ℝ (H t) x (X t x))) t := by
    refine ⟨Set.univ, Filter.univ_mem, fun t ht x _ ↦ ?_⟩
    have hne : 1 + t ≠ 0 := by linarith [ht.1]
    have hdt : HasDerivAt (fun τ ↦ H τ x) (x ^ 2) t := by
      have hd := ((hasDerivAt_id t).const_add (1 : ℝ)).mul_const (x ^ 2)
      simpa [H] using hd
    have hdx : HasDerivAt (H t) ((1 + t) * (2 * x)) x := by
      have hd := (hasDerivAt_pow 2 x).const_mul (1 + t)
      simpa [H] using hd
    have hderiv_eq : -(fderiv ℝ (H t) x (X t x)) = x ^ 2 := by
      rw [hdx.hasFDerivAt.fderiv]
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, X]
      field_simp [hne]
    exact hderiv_eq ▸ hdt
  simpa [H, (by norm_num : (1 : ℝ) + 1 = 2)] using moser_homotopy_right_equiv hH hX hX₀ hEq

/-- **Concrete homotopy-conjugacy witness**: for `H t (x, y) = (1 + t) ^ 2 * x ^ 2 + (1 + t) * y`
with nonzero fields `X t (x, y) = (-(2 * (1 + t))⁻¹ * x, 0)` and `Y t z = (1 + t)⁻¹ * z`,
`ODE.moser_homotopy_conjugacy` produces local `C^∞` diffeomorphisms `φ` on `ℝ × ℝ` and `Φ` on `ℝ`
conjugating `x ^ 2 + y` to `4 * x ^ 2 + 2 * y` near the origin. -/
theorem moser_homotopy_conjugacy_quadratic_witness :
    ∃ (φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (Φ : OpenPartialHomeomorph ℝ ℝ),
      (0 : ℝ × ℝ) ∈ φ.source ∧ φ 0 = 0 ∧ ContDiffAt ℝ ∞ φ 0 ∧ ContDiffAt ℝ ∞ φ.symm 0 ∧
      (0 : ℝ) ∈ Φ.source ∧ Φ 0 = 0 ∧ ContDiffAt ℝ ∞ Φ 0 ∧ ContDiffAt ℝ ∞ Φ.symm 0 ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
        4 * (φ p).1 ^ 2 + 2 * (φ p).2 ∈ Φ.source ∧
          Φ.symm (4 * (φ p).1 ^ 2 + 2 * (φ p).2) = p.1 ^ 2 + p.2) ∧
      (∀ᶠ p in 𝓝 (0 : ℝ × ℝ),
        p.1 ^ 2 + p.2 ∈ Φ.source ∧
          Φ (p.1 ^ 2 + p.2) = 4 * (φ p).1 ^ 2 + 2 * (φ p).2) := by
  let H : ℝ → ℝ × ℝ → ℝ := fun t p ↦ (1 + t) ^ 2 * p.1 ^ 2 + (1 + t) * p.2
  let X : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p ↦ (-(2 * (1 + t))⁻¹ * p.1, 0)
  let Y : ℝ → ℝ → ℝ := fun t z ↦ (1 + t)⁻¹ * z
  have hH : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2) (t, (0 : ℝ × ℝ)) := fun t _ ↦ by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (1 + p.1) ^ 2 * p.2.1 ^ 2) (t, 0) :=
      ((contDiffAt_const.add contDiffAt_fst).pow 2).mul
        ((contDiffAt_fst.comp (t, 0) contDiffAt_snd).pow 2)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (1 + p.1) * p.2.2) (t, 0) :=
      (contDiffAt_const.add contDiffAt_fst).mul (contDiffAt_snd.comp (t, 0) contDiffAt_snd)
    exact h1.add h2
  have hX : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ X p.1 p.2) (t, (0 : ℝ × ℝ)) := fun t ht ↦ by
    have hne : (2 : ℝ) * (1 + t) ≠ 0 := by linarith [ht.1]
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ -(2 * (1 + p.1))⁻¹ * p.2.1) (t, 0) :=
      (((contDiffAt_const.mul (contDiffAt_const.add contDiffAt_fst)).inv hne).neg).mul
        (contDiffAt_fst.comp (t, 0) contDiffAt_snd)
    exact h1.prodMk contDiffAt_const
  have hY : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ Y p.1 p.2) (t, 0) := fun t ht ↦ by
    have hne : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    exact ((contDiffAt_const.add contDiffAt_fst).inv hne).mul contDiffAt_snd
  have hH₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, H t 0 = 0 := fun t _ ↦ by simp [H]
  have hX₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, X t 0 = 0 := fun t _ ↦ by simp [X]
  have hY₀ : ∀ t ∈ Set.Icc (0 : ℝ) 1, Y t 0 = 0 := fun t _ ↦ by simp [Y]
  have hEq : ∃ U ∈ 𝓝 (0 : ℝ × ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ U,
      HasDerivAt (fun τ ↦ H τ p) (Y t (H t p) - fderiv ℝ (H t) p (X t p)) t := by
    refine ⟨Set.univ, Filter.univ_mem, fun t ht p _ ↦ ?_⟩
    have hne : 1 + t ≠ 0 := by linarith [ht.1]
    have hdt : HasDerivAt (fun τ ↦ H τ p) (2 * (1 + t) * p.1 ^ 2 + p.2) t := by
      have hd1 := (((hasDerivAt_id' t).const_add (1 : ℝ)).pow 2).mul_const (p.1 ^ 2)
      have hd2 := ((hasDerivAt_id' t).const_add (1 : ℝ)).mul_const p.2
      exact (hd1.add hd2).congr_deriv (by norm_num)
    have hdp : HasFDerivAt (H t)
        (((1 + t) ^ 2 * (2 * p.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (1 + t) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
          ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        have hd := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
        exact hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
      have hf := (hf1.const_mul ((1 + t) ^ 2)).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul (1 + t))
      exact hf.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_smul])
    have hrhs : Y t (H t p) - fderiv ℝ (H t) p (X t p) = 2 * (1 + t) * p.1 ^ 2 + p.2 := by
      rw [hdp.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, H, X, Y]
      field_simp [hne]
      ring
    exact hrhs ▸ hdt
  have hres := moser_homotopy_conjugacy hH hX hY hH₀ hX₀ hY₀ hEq
  simpa [H, (by norm_num : (1 : ℝ) + 1 = 2), (by norm_num : (2 : ℝ) ^ 2 = 4)] using hres

end Witnesses

end ODE
