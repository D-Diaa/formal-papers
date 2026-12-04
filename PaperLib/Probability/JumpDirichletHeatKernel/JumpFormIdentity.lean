module

public import PaperLib.Probability.JumpDirichletHeatKernel.DirichletSemigroup

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Dirichlet Form Identification, Clause 3, and Generator Regularity

Identifies the quadratic form and domain of `dirichletSemigroup hadm hD` with the nonlocal
Dirichlet space `dirichletFormSpace hadm D`, establishes Clause 3 of `IsJumpHuntHeatKernel`
in semigroup form (`tendsto_dirichletForm_of_lipschitz`), and proves the $L^2$-analytic estimate
$\|A_D T_t^D f\|_2 \le t^{-1}\|f\|_2$ for $t > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section FormIdentification

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Density of `range (dirichletFormResolventOne hadm D)` in `dirichletFormSpace hadm D`
for every open set $D \subseteq \mathbb{R}^d$. -/
lemma denseRange_dirichletFormResolventOne (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} :
    DenseRange (dirichletFormResolventOne hadm D) := by
  rw [DenseRange, ← ContinuousLinearMap.coe_coe, ← LinearMap.coe_range,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  intro v
  rw [← Submodule.orthogonal_orthogonal (Submodule.topologicalClosure _),
    Submodule.mem_orthogonal]
  intro w hw
  have hnorm : ‖dirichletFormFst hadm D w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_dirichletFormResolventOne]
    exact (Submodule.mem_orthogonal _ _).mp hw _
      ((LinearMap.range _).le_topologicalClosure ⟨dirichletFormFst hadm D w, rfl⟩)
  have hfst : dirichletFormFst hadm D w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hw0 : w = 0 := dirichletFormFst_injective hadm D (hfst.trans (map_zero _).symm)
  rw [hw0, inner_zero_left]

namespace SymmetricContractionSemigroup

section SemigroupFormAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (T : SymmetricContractionSemigroup H)

lemma bilinearForm_self_eq_form {u : H} (hu : u ∈ T.formDomain) :
    T.bilinearForm u u = T.form u := by
  have hlim1 : Tendsto (fun t ↦ t⁻¹ * ⟪u, u - T.op t u⟫)
      (nhdsWithin 0 (Ioi 0)) (nhds (T.bilinearForm u u)) :=
    T.tendsto_bilinearFormQuotient hu hu
  have hlim2 : Tendsto (fun t ↦ T.formQuotient t u)
      (nhdsWithin 0 (Ioi 0)) (nhds (T.form u)) := T.tendsto_formQuotient hu
  exact tendsto_nhds_unique hlim1 hlim2

lemma bilinearForm_symm {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    T.bilinearForm u v = T.bilinearForm v u := by
  have h1 := T.tendsto_bilinearFormQuotient hu hv
  have h2 := T.tendsto_bilinearFormQuotient hv hu
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  have huv : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  have hsym : ⟪v, T.op t u⟫ = ⟪u, T.op t v⟫ := by
    have h1 : ⟪v, T.op t u⟫ = ⟪T.op t u, v⟫ := real_inner_comm _ _
    rw [h1, T.symm ht0]
  rw [inner_sub_right, inner_sub_right, huv, hsym]

lemma bilinearForm_add_left {u₁ u₂ v : H} (hu₁ : u₁ ∈ T.formDomain)
    (hu₂ : u₂ ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    T.bilinearForm (u₁ + u₂) v = T.bilinearForm u₁ v + T.bilinearForm u₂ v := by
  have h1 := T.tendsto_bilinearFormQuotient (T.add_mem_formDomain hu₁ hu₂) hv
  have h2 := (T.tendsto_bilinearFormQuotient hu₁ hv).add
    (T.tendsto_bilinearFormQuotient hu₂ hv)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [inner_add_left, mul_add]

lemma bilinearForm_smul_left (c : ℝ) {u v : H} (hu : u ∈ T.formDomain)
    (hv : v ∈ T.formDomain) :
    T.bilinearForm (c • u) v = c * T.bilinearForm u v := by
  have h1 := T.tendsto_bilinearFormQuotient (T.smul_mem_formDomain hu c) hv
  have h2 := (T.tendsto_bilinearFormQuotient hu hv).const_mul c
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [real_inner_smul_left]; ring

lemma bilinearForm_sub_left {u₁ u₂ v : H} (hu₁ : u₁ ∈ T.formDomain)
    (hu₂ : u₂ ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    T.bilinearForm (u₁ - u₂) v = T.bilinearForm u₁ v - T.bilinearForm u₂ v := by
  rw [sub_eq_add_neg, T.bilinearForm_add_left hu₁ (T.neg_mem_formDomain hu₂) hv,
    show -u₂ = (-1 : ℝ) • u₂ by simp, T.bilinearForm_smul_left (-1) hu₂ hv]
  ring

lemma bilinearForm_add_right {u v₁ v₂ : H} (hu : u ∈ T.formDomain)
    (hv₁ : v₁ ∈ T.formDomain) (hv₂ : v₂ ∈ T.formDomain) :
    T.bilinearForm u (v₁ + v₂) = T.bilinearForm u v₁ + T.bilinearForm u v₂ := by
  rw [T.bilinearForm_symm hu (T.add_mem_formDomain hv₁ hv₂),
    T.bilinearForm_add_left hv₁ hv₂ hu, T.bilinearForm_symm hv₁ hu,
    T.bilinearForm_symm hv₂ hu]

lemma bilinearForm_smul_right (c : ℝ) {u v : H} (hu : u ∈ T.formDomain)
    (hv : v ∈ T.formDomain) :
    T.bilinearForm u (c • v) = c * T.bilinearForm u v := by
  rw [T.bilinearForm_symm hu (T.smul_mem_formDomain hv c),
    T.bilinearForm_smul_left c hv hu, T.bilinearForm_symm hv hu]

lemma bilinearForm_sub_right {u v₁ v₂ : H} (hu : u ∈ T.formDomain)
    (hv₁ : v₁ ∈ T.formDomain) (hv₂ : v₂ ∈ T.formDomain) :
    T.bilinearForm u (v₁ - v₂) = T.bilinearForm u v₁ - T.bilinearForm u v₂ := by
  rw [T.bilinearForm_symm hu (T.sub_mem_formDomain hv₁ hv₂),
    T.bilinearForm_sub_left hv₁ hv₂ hu, T.bilinearForm_symm hv₁ hu,
    T.bilinearForm_symm hv₂ hu]

lemma form_add_eq {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    T.form (u + v) = T.form u + 2 * T.bilinearForm u v + T.form v := by
  rw [← T.bilinearForm_self_eq_form (T.add_mem_formDomain hu hv),
    T.bilinearForm_add_left hu hv (T.add_mem_formDomain hu hv),
    T.bilinearForm_add_right hu hu hv, T.bilinearForm_add_right hv hu hv,
    T.bilinearForm_self_eq_form hu, T.bilinearForm_self_eq_form hv,
    T.bilinearForm_symm hv hu]
  ring

lemma form_sub_eq {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    T.form (u - v) = T.form u - 2 * T.bilinearForm u v + T.form v := by
  rw [← T.bilinearForm_self_eq_form (T.sub_mem_formDomain hu hv),
    T.bilinearForm_sub_left hu hv (T.sub_mem_formDomain hu hv),
    T.bilinearForm_sub_right hu hu hv, T.bilinearForm_sub_right hv hu hv,
    T.bilinearForm_self_eq_form hu, T.bilinearForm_self_eq_form hv,
    T.bilinearForm_symm hv hu]
  ring

lemma form_smul_eq (c : ℝ) {u : H} (hu : u ∈ T.formDomain) :
    T.form (c • u) = c ^ 2 * T.form u := by
  rw [← T.bilinearForm_self_eq_form (T.smul_mem_formDomain hu c),
    T.bilinearForm_smul_left c hu (T.smul_mem_formDomain hu c),
    T.bilinearForm_smul_right c hu hu, T.bilinearForm_self_eq_form hu]
  ring

lemma bilinearForm_sq_le {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    T.bilinearForm u v ^ 2 ≤ T.form u * T.form v := by
  have hquad : ∀ r : ℝ, 0 ≤ T.form u + 2 * r * T.bilinearForm u v + r ^ 2 * T.form v := by
    intro r
    have hnn := T.form_nonneg (u + r • v)
    have hpow : T.form (u + r • v) =
        T.form u + 2 * r * T.bilinearForm u v + r ^ 2 * T.form v := by
      rw [T.form_add_eq hu (T.smul_mem_formDomain hv r),
        T.bilinearForm_smul_right r hu hv, T.form_smul_eq r hv]
      ring
    linarith
  by_cases hfv : T.form v = 0
  · have hb0 : T.bilinearForm u v = 0 := by
      by_contra hne
      have h1 := hquad (-(T.form u + 1) / (2 * T.bilinearForm u v))
      rw [hfv, mul_zero, add_zero] at h1
      have hmul : 2 * (-(T.form u + 1) / (2 * T.bilinearForm u v)) * T.bilinearForm u v =
          -(T.form u + 1) := by
        field_simp [hne]
      linarith
    rw [hb0, hfv, mul_zero, zero_pow two_ne_zero]
  · have hfv_pos : 0 < T.form v := lt_of_le_of_ne (T.form_nonneg v) (Ne.symm hfv)
    have h1 := hquad (-T.bilinearForm u v / T.form v)
    have hsimp : T.form u + 2 * (-T.bilinearForm u v / T.form v) * T.bilinearForm u v +
        (-T.bilinearForm u v / T.form v) ^ 2 * T.form v =
        (T.form u * T.form v - T.bilinearForm u v ^ 2) / T.form v := by
      field_simp [hfv]
      ring
    rw [hsimp, div_nonneg_iff] at h1
    rcases h1 with ⟨hn, _⟩ | ⟨_, hd⟩ <;> linarith

lemma abs_bilinearForm_le {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    |T.bilinearForm u v| ≤ Real.sqrt (T.form u) * Real.sqrt (T.form v) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (T.form_nonneg u)]
  exact Real.sqrt_le_sqrt (T.bilinearForm_sq_le hu hv)

lemma abs_sqrt_form_sub_le {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    |Real.sqrt (T.form u) - Real.sqrt (T.form v)| ≤ Real.sqrt (T.form (u - v)) := by
  rw [abs_le]
  have h1 : T.form u ≤ (Real.sqrt (T.form (u - v)) + Real.sqrt (T.form v)) ^ 2 := by
    have hadd : u = (u - v) + v := by abel
    conv_lhs => rw [hadd, T.form_add_eq (T.sub_mem_formDomain hu hv) hv]
    have hb := (le_abs_self _).trans (T.abs_bilinearForm_le (T.sub_mem_formDomain hu hv) hv)
    have hsq1 : Real.sqrt (T.form (u - v)) ^ 2 = T.form (u - v) :=
      Real.sq_sqrt (T.form_nonneg _)
    have hsq2 : Real.sqrt (T.form v) ^ 2 = T.form v := Real.sq_sqrt (T.form_nonneg _)
    nlinarith
  have h2 : T.form v ≤ (Real.sqrt (T.form (u - v)) + Real.sqrt (T.form u)) ^ 2 := by
    have hadd : v = u - (u - v) := by abel
    conv_lhs => rw [hadd, T.form_sub_eq hu (T.sub_mem_formDomain hu hv)]
    have hb := (neg_le_abs _).trans (T.abs_bilinearForm_le hu (T.sub_mem_formDomain hu hv))
    have hsq1 : Real.sqrt (T.form (u - v)) ^ 2 = T.form (u - v) :=
      Real.sq_sqrt (T.form_nonneg _)
    have hsq2 : Real.sqrt (T.form u) ^ 2 = T.form u := Real.sq_sqrt (T.form_nonneg _)
    nlinarith
  have h1' : Real.sqrt (T.form u) ≤ Real.sqrt (T.form (u - v)) + Real.sqrt (T.form v) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (T.form (u - v)) + Real.sqrt (T.form v))]
    exact Real.sqrt_le_sqrt h1
  have h2' : Real.sqrt (T.form v) ≤ Real.sqrt (T.form (u - v)) + Real.sqrt (T.form u) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (T.form (u - v)) + Real.sqrt (T.form u))]
    exact Real.sqrt_le_sqrt h2
  constructor <;> linarith

end SemigroupFormAlgebra

end SymmetricContractionSemigroup

private lemma dirichletSemigroup_resolvent_one_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (f : ↥(dirichletL2Submodule d D)) :
    (dirichletSemigroup hadm hD).resolvent 1 f =
      dirichletFormFst hadm D (dirichletFormResolventOne hadm D f) := by
  rw [dirichletSemigroup_resolvent_eq hadm hD one_pos f]
  have h1 := (isMDissipative_dirichletGenerator hadm hD).mem_resolventSet one_pos
  let x : (dirichletGenerator hadm hD).domain :=
    ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩
  have hId : (1 : ℝ) • (x : ↥(dirichletL2Submodule d D)) -
      dirichletGenerator hadm hD x = f := by
    rw [one_smul]
    change dirichletL2ResolventOne hadm D f -
      dirichletGenerator hadm hD ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩ = f
    rw [dirichletGenerator_apply_resolventOne]; abel
  have hx_eq := LinearPMap.resolvent_smul_sub_apply h1 (x := x)
  rw [hId] at hx_eq
  rw [hx_eq]
  rfl

private lemma form_dirichletFormResolventOne (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (f : ↥(dirichletL2Submodule d D)) :
    dirichletFormFst hadm D (dirichletFormResolventOne hadm D f) ∈
        (dirichletSemigroup hadm hD).formDomain ∧
      (dirichletSemigroup hadm hD).form
          (dirichletFormFst hadm D (dirichletFormResolventOne hadm D f)) =
        ‖(WithLp.ofLp (dirichletFormResolventOne hadm D f).1).snd‖ ^ 2 := by
  let T := dirichletSemigroup hadm hD
  let z := dirichletFormResolventOne hadm D f
  have hres_eq := dirichletSemigroup_resolvent_one_eq hadm hD f
  obtain ⟨hw_dom, hw_var⟩ := T.resolvent_mem_formDomain_and_bilinearForm one_pos f
  rw [hres_eq] at hw_dom hw_var
  refine ⟨hw_dom, ?_⟩
  have hvar := hw_var hw_dom
  rw [one_mul, T.bilinearForm_self_eq_form hw_dom] at hvar
  have hinner : ⟪dirichletFormFst hadm D z, dirichletFormFst hadm D z⟫ +
      ‖(WithLp.ofLp z.1).snd‖ ^ 2 = ⟪dirichletFormFst hadm D z, f⟫ := by
    have hR := inner_dirichletFormResolventOne hadm D f z
    change ⟪z.1, z.1⟫ = ⟪f, dirichletFormFst hadm D z⟫ at hR
    rw [WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hR
    have hcomm : ⟪f, dirichletFormFst hadm D z⟫ = ⟪dirichletFormFst hadm D z, f⟫ :=
      real_inner_comm _ _
    have hR' : ‖(WithLp.ofLp z.1).fst‖ ^ 2 + ‖(WithLp.ofLp z.1).snd‖ ^ 2 =
        ⟪dirichletFormFst hadm D z, f⟫ := hR.trans hcomm
    have h1 : ⟪dirichletFormFst hadm D z, dirichletFormFst hadm D z⟫ =
        ‖(WithLp.ofLp z.1).fst‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq]; rfl
    linarith
  linarith

/-- Every $z \in V_D$ maps via $\pi_1$ into the semigroup form domain of `dirichletSemigroup`,
with exact form identity $\mathcal{E}_T(\pi_1 z) = \|z.\mathrm{snd}\|_{L^2(\mu_J)}^2$. -/
theorem dirichletFormFst_mem_formDomain_and_form_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (z : ↥(dirichletFormSpace hadm D)) :
    dirichletFormFst hadm D z ∈ (dirichletSemigroup hadm hD).formDomain ∧
      (dirichletSemigroup hadm hD).form (dirichletFormFst hadm D z) =
        ‖(WithLp.ofLp z.1).snd‖ ^ 2 := by
  let T := dirichletSemigroup hadm hD
  have hdense := (denseRange_dirichletFormResolventOne hadm (D := D)).closure_range
  have hz_cl : z ∈ closure (Set.range (dirichletFormResolventOne hadm D)) := by
    rw [hdense]; trivial
  rw [Metric.mem_closure_iff] at hz_cl
  choose y_seq hy_seq using fun n : ℕ ↦ hz_cl ((n + 1 : ℝ)⁻¹) (by positivity)
  choose f_seq hf_seq using fun n : ℕ ↦ (hy_seq n).1
  let z_seq : ℕ → ↥(dirichletFormSpace hadm D) :=
    fun n ↦ dirichletFormResolventOne hadm D (f_seq n)
  have hz_tend : Tendsto z_seq atTop (nhds z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    refine (hf_seq n ▸ (hy_seq n).2).trans_le ?_
    rw [one_div] at hN
    exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le
  have hfst_tend : Tendsto (fun n ↦ dirichletFormFst hadm D (z_seq n)) atTop
      (nhds (dirichletFormFst hadm D z)) :=
    (dirichletFormFst hadm D).continuous.continuousAt.tendsto.comp hz_tend
  have hcont_snd : Continuous (fun w : ↥(dirichletFormSpace hadm D) ↦
      (WithLp.ofLp w.1).snd) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).continuous.snd).comp continuous_subtype_val
  have hsnd_tend : Tendsto (fun n ↦ (WithLp.ofLp (z_seq n).1).snd) atTop
      (nhds (WithLp.ofLp z.1).snd) :=
    hcont_snd.continuousAt.tendsto.comp hz_tend
  have hform_seq : ∀ n, dirichletFormFst hadm D (z_seq n) ∈ T.formDomain ∧
      T.form (dirichletFormFst hadm D (z_seq n)) =
        ‖(WithLp.ofLp (z_seq n).1).snd‖ ^ 2 :=
    fun n ↦ form_dirichletFormResolventOne hadm hD (f_seq n)
  have hbnd : ∃ M : ℝ, ∀ n, ‖(WithLp.ofLp (z_seq n).1).snd‖ ^ 2 ≤ M := by
    obtain ⟨M, hM⟩ := (hsnd_tend.norm.pow 2).bddAbove_range
    exact ⟨M, fun n ↦ hM ⟨n, rfl⟩⟩
  obtain ⟨M, hM⟩ := hbnd
  obtain ⟨hz_dom, _⟩ := T.form_le_of_tendsto hfst_tend (fun n ↦ (hform_seq n).1)
    fun n ↦ (hform_seq n).2.le.trans (hM n)
  refine ⟨hz_dom, ?_⟩
  have hdiff_form_le : ∀ n,
      T.form (dirichletFormFst hadm D (z_seq n) - dirichletFormFst hadm D z) ≤
        ‖z_seq n - z‖ ^ 2 := by
    intro n
    have hle_eps : ∀ δ > 0,
        T.form (dirichletFormFst hadm D (z_seq n) - dirichletFormFst hadm D z) ≤
          (‖z_seq n - z‖ + δ) ^ 2 := by
      intro δ hδ
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hz_tend) δ hδ
      let tail : ℕ → ↥(dirichletL2Submodule d D) :=
        fun k ↦ dirichletFormFst hadm D (z_seq n - z_seq (k + K))
      have htail_lim : Tendsto tail atTop
          (nhds (dirichletFormFst hadm D (z_seq n - z))) := by
        have ht : Tendsto (fun k ↦ z_seq n - z_seq (k + K)) atTop (nhds (z_seq n - z)) :=
          tendsto_const_nhds.sub (hz_tend.comp (tendsto_add_atTop_nat K))
        exact (dirichletFormFst hadm D).continuous.continuousAt.tendsto.comp ht
      have htail_dom : ∀ k, tail k ∈ T.formDomain := fun k ↦ by
        dsimp only [tail]
        rw [map_sub]
        exact T.sub_mem_formDomain (hform_seq n).1 (hform_seq (k + K)).1
      have htail_le : ∀ k, T.form (tail k) ≤ (‖z_seq n - z‖ + δ) ^ 2 := fun k ↦ by
        dsimp only [tail]
        have heq : z_seq n - z_seq (k + K) =
            dirichletFormResolventOne hadm D (f_seq n - f_seq (k + K)) := by
          simp only [z_seq, map_sub]
        rw [heq, (form_dirichletFormResolventOne hadm hD _).2, ← heq]
        have hsnd_norm : ‖(WithLp.ofLp (z_seq n - z_seq (k + K)).1).snd‖ ≤
            ‖z_seq n - z‖ + δ := by
          have h1 : ‖(WithLp.ofLp (z_seq n - z_seq (k + K)).1).snd‖ ≤
              ‖z_seq n - z_seq (k + K)‖ := by
            change ‖(WithLp.ofLp (z_seq n - z_seq (k + K)).1).snd‖ ≤
              ‖(z_seq n - z_seq (k + K)).1‖
            refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
            rw [WithLp.prod_norm_sq_eq_of_L2]
            exact le_add_of_nonneg_left (sq_nonneg _)
          have h2 : ‖z_seq n - z_seq (k + K)‖ ≤ ‖z_seq n - z‖ + δ := by
            have hd : ‖z - z_seq (k + K)‖ < δ := by
              rw [← dist_eq_norm, dist_comm]
              exact hK (k + K) (Nat.le_add_left K k)
            calc ‖z_seq n - z_seq (k + K)‖
                = ‖(z_seq n - z) + (z - z_seq (k + K))‖ := by abel_nf
              _ ≤ ‖z_seq n - z‖ + ‖z - z_seq (k + K)‖ := norm_add_le _ _
              _ ≤ ‖z_seq n - z‖ + δ := add_le_add le_rfl hd.le
          exact h1.trans h2
        exact pow_le_pow_left₀ (norm_nonneg _) hsnd_norm 2
      have hfl := (T.form_le_of_tendsto htail_lim htail_dom htail_le).2
      simpa only [map_sub] using hfl
    by_contra hlt
    push Not at hlt
    have hab : ‖z_seq n - z‖ <
        Real.sqrt (T.form (dirichletFormFst hadm D (z_seq n) - dirichletFormFst hadm D z)) := by
      rw [← Real.sqrt_sq (norm_nonneg (z_seq n - z))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    have hδ := hle_eps ((Real.sqrt
      (T.form (dirichletFormFst hadm D (z_seq n) - dirichletFormFst hadm D z)) -
      ‖z_seq n - z‖) / 2) (by linarith)
    have hsqb : Real.sqrt (T.form (dirichletFormFst hadm D (z_seq n) -
        dirichletFormFst hadm D z)) ^ 2 =
        T.form (dirichletFormFst hadm D (z_seq n) - dirichletFormFst hadm D z) :=
      Real.sq_sqrt (T.form_nonneg _)
    have hlt' : (‖z_seq n - z‖ + (Real.sqrt (T.form (dirichletFormFst hadm D (z_seq n) -
        dirichletFormFst hadm D z)) - ‖z_seq n - z‖) / 2) ^ 2 <
        Real.sqrt (T.form (dirichletFormFst hadm D (z_seq n) -
          dirichletFormFst hadm D z)) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    linarith
  have hsqrt_tend : Tendsto (fun n ↦ Real.sqrt (T.form (dirichletFormFst hadm D (z_seq n))))
      atTop (nhds (Real.sqrt (T.form (dirichletFormFst hadm D z)))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hnorm_lim : Tendsto (fun n ↦ ‖z_seq n - z‖) atTop (nhds 0) := by
      simpa using (hz_tend.sub (tendsto_const_nhds (x := z))).norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm_lim) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := T.abs_sqrt_form_sub_le (hform_seq n).1 hz_dom
    have h2 : Real.sqrt (T.form (dirichletFormFst hadm D (z_seq n) - dirichletFormFst hadm D z)) ≤
        ‖z_seq n - z‖ := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hdiff_form_le n)
    have h3 : ‖z_seq n - z‖ < ε := by
      have h0 := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0
    exact (h1.trans h2).trans_lt h3
  have hsqrt_tend' : Tendsto (fun n ↦ Real.sqrt (T.form (dirichletFormFst hadm D (z_seq n))))
      atTop (nhds ‖(WithLp.ofLp z.1).snd‖) := by
    have hnorm_lim : Tendsto (fun n ↦ ‖(WithLp.ofLp (z_seq n).1).snd‖) atTop
        (nhds ‖(WithLp.ofLp z.1).snd‖) := hsnd_tend.norm
    refine hnorm_lim.congr fun n ↦ ?_
    rw [(hform_seq n).2, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt_eq := tendsto_nhds_unique hsqrt_tend hsqrt_tend'
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hsqrt_eq
  rwa [Real.sq_sqrt (T.form_nonneg _)] at hsq

/-- Polarized bilinear form identity on `dirichletFormSpace`:
$\mathcal{E}_T(\pi_1 z_1, \pi_1 z_2) = \langle z_1.\mathrm{snd}, z_2.\mathrm{snd} \rangle$. -/
theorem dirichletSemigroup_bilinearForm_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (z₁ z₂ : ↥(dirichletFormSpace hadm D)) :
    (dirichletSemigroup hadm hD).bilinearForm
        (dirichletFormFst hadm D z₁) (dirichletFormFst hadm D z₂) =
      ⟪(WithLp.ofLp z₁.1).snd, (WithLp.ofLp z₂.1).snd⟫ := by
  let T := dirichletSemigroup hadm hD
  have h1 := dirichletFormFst_mem_formDomain_and_form_eq hadm hD (z₁ + z₂)
  have h2 := dirichletFormFst_mem_formDomain_and_form_eq hadm hD (z₁ - z₂)
  have hz1 := (dirichletFormFst_mem_formDomain_and_form_eq hadm hD z₁).1
  have hz2 := (dirichletFormFst_mem_formDomain_and_form_eq hadm hD z₂).1
  rw [T.bilinearForm_def, ← map_add, ← map_sub, h1.2, h2.2]
  have hadd_snd : (WithLp.ofLp (z₁ + z₂).1).snd =
      (WithLp.ofLp z₁.1).snd + (WithLp.ofLp z₂.1).snd := rfl
  have hsub_snd : (WithLp.ofLp (z₁ - z₂).1).snd =
      (WithLp.ofLp z₁.1).snd - (WithLp.ofLp z₂.1).snd := rfl
  rw [hadd_snd, hsub_snd, norm_add_sq_real, norm_sub_sq_real]
  ring

private lemma riesz_bilinear_bound_aux {a b c d : ℝ} :
    a * c + b * d ≤ Real.sqrt (c ^ 2 + d ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) := by
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg c) (sq_nonneg d)),
    Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))]
  nlinarith [sq_nonneg (a * d - b * c)]

private lemma abstract_form_riesz_lift {H V : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (T : SymmetricContractionSemigroup H)
    (π : V →L[ℝ] H) (R1 : H →L[ℝ] V)
    (hinner : ∀ (g : H) (v : V), ⟪R1 g, v⟫ = ⟪g, π v⟫)
    (hres : ∀ g : H, T.resolvent 1 g = π (R1 g))
    (hform_eq : ∀ v : V, π v ∈ T.formDomain ∧ ‖v‖ ^ 2 = ‖π v‖ ^ 2 + T.form (π v))
    {u : H} (hu : u ∈ T.formDomain) :
    u ∈ Set.range π := by
  let φLin : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪π v, u⟫ + T.bilinearForm (π v) u
      map_add' := fun v₁ v₂ ↦ by
        rw [map_add, inner_add_left,
          T.bilinearForm_add_left (hform_eq v₁).1 (hform_eq v₂).1 hu]
        ring
      map_smul' := fun c v ↦ by
        rw [map_smul, real_inner_smul_left,
          T.bilinearForm_smul_left c (hform_eq v).1 hu, RingHom.id_apply]
        ring }
  let C : ℝ := Real.sqrt (‖u‖ ^ 2 + T.form u)
  let φ : V →L[ℝ] ℝ :=
    LinearMap.mkContinuous φLin C fun v ↦ by
      have hv := hform_eq v
      have hcs1 : |⟪π v, u⟫| ≤ ‖π v‖ * ‖u‖ := abs_real_inner_le_norm _ _
      have hcs2 : |T.bilinearForm (π v) u| ≤ Real.sqrt (T.form (π v)) * Real.sqrt (T.form u) :=
        T.abs_bilinearForm_le hv.1 hu
      have hsum_abs : |φLin v| ≤
          ‖π v‖ * ‖u‖ + Real.sqrt (T.form (π v)) * Real.sqrt (T.form u) :=
        (abs_add_le _ _).trans (add_le_add hcs1 hcs2)
      have haux : ‖π v‖ * ‖u‖ +
          Real.sqrt (T.form (π v)) * Real.sqrt (T.form u) ≤ C * ‖v‖ := by
        have h0 :=
          riesz_bilinear_bound_aux (a := ‖π v‖) (b := Real.sqrt (T.form (π v)))
            (c := ‖u‖) (d := Real.sqrt (T.form u))
        rw [Real.sq_sqrt (T.form_nonneg u), Real.sq_sqrt (T.form_nonneg (π v)), ← hv.2,
          Real.sqrt_sq (norm_nonneg v)] at h0
        exact h0
      exact hsum_abs.trans haux
  let z : V := (InnerProductSpace.toDual ℝ V).symm φ
  have hz_eq : ∀ v : V, ⟪v, z⟫ = ⟪π v, u⟫ + T.bilinearForm (π v) u := fun v ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
  have hinner_eq : ∀ g : H, ⟪g, π z⟫ = ⟪g, u⟫ := fun g ↦ by
    have hz1 := hz_eq (R1 g)
    rw [hinner g z] at hz1
    have hvar := (T.resolvent_mem_formDomain_and_bilinearForm one_pos g).2 hu
    rw [hres g, one_mul, T.bilinearForm_symm hu (hform_eq (R1 g)).1] at hvar
    have hc1 : ⟪π (R1 g), u⟫ = ⟪u, π (R1 g)⟫ := real_inner_comm _ _
    have hc2 : ⟪g, u⟫ = ⟪u, g⟫ := real_inner_comm _ _
    rw [hz1, hc1, hc2]
    exact hvar
  exact ⟨z, ext_inner_left ℝ hinner_eq⟩

/-- Complete domain identification: `T_D.formDomain = Set.range (dirichletFormFst hadm D)`. -/
theorem mem_formDomain_iff_mem_range_dirichletFormFst
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {u : ↥(dirichletL2Submodule d D)} :
    u ∈ (dirichletSemigroup hadm hD).formDomain ↔
      u ∈ Set.range (dirichletFormFst hadm D) := by
  constructor
  · intro hu
    refine abstract_form_riesz_lift (dirichletSemigroup hadm hD)
      (dirichletFormFst hadm D) (dirichletFormResolventOne hadm D)
      (inner_dirichletFormResolventOne hadm D)
      (dirichletSemigroup_resolvent_one_eq hadm hD) (fun v ↦ ?_) hu
    have hv := dirichletFormFst_mem_formDomain_and_form_eq hadm hD v
    refine ⟨hv.1, ?_⟩
    rw [hv.2]
    change ‖v.1‖ ^ 2 = ‖(WithLp.ofLp v.1).fst‖ ^ 2 + ‖(WithLp.ofLp v.1).snd‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  · rintro ⟨z, rfl⟩
    exact (dirichletFormFst_mem_formDomain_and_form_eq hadm hD z).1

/-- Semigroup form of Clause 3 of `IsJumpHuntHeatKernel`: for compactly supported Lipschitz
functions $u, v$ with $\mathrm{tsupport}\,u, \mathrm{tsupport}\,v \subseteq D$, the semigroup
difference quotient converges to $\frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(u, v)$. -/
theorem tendsto_dirichletForm_of_lipschitz (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v)
    (hu_D : tsupport u ⊆ D) (hv_D : tsupport v ⊆ D) :
    let fu_mem : MemLp u 2 volume := hu_lip.continuous.memLp_of_hasCompactSupport hu_supp
    let fv_mem : MemLp v 2 volume := hv_lip.continuous.memLp_of_hasCompactSupport hv_supp
    let fu : ↥(dirichletL2Submodule d D) := ⟨fu_mem.toLp u, by
      rw [mem_dirichletL2Submodule_iff]
      filter_upwards [MemLp.coeFn_toLp fu_mem] with x hx hnot
      rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hu_D hm)⟩
    let fv : ↥(dirichletL2Submodule d D) := ⟨fv_mem.toLp v, by
      rw [mem_dirichletL2Submodule_iff]
      filter_upwards [MemLp.coeFn_toLp fv_mem] with x hx hnot
      rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hv_D hm)⟩
    Tendsto (fun t : ℝ ↦
        t⁻¹ * ⟪fu, fv - (dirichletSemigroup hadm hD).op t fv⟫)
      (nhdsWithin 0 (Ioi 0))
      (nhds ((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v)) := by
  intro fu_mem fv_mem fu fv
  let hu_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hu_supp hu_lip
  let hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hv_supp hv_lip
  let zu : ↥(dirichletFormSpace hadm D) :=
    ⟨toJumpEnergySpace hadm fu_mem hu_dom,
      Submodule.le_topologicalClosure _ ⟨K_u, u, hu_supp, hu_lip, hu_D, rfl⟩⟩
  let zv : ↥(dirichletFormSpace hadm D) :=
    ⟨toJumpEnergySpace hadm fv_mem hv_dom,
      Submodule.le_topologicalClosure _ ⟨K_v, v, hv_supp, hv_lip, hv_D, rfl⟩⟩
  have hfu_eq : dirichletFormFst hadm D zu = fu := rfl
  have hfv_eq : dirichletFormFst hadm D zv = fv := rfl
  have htend := (dirichletSemigroup hadm hD).tendsto_bilinearFormQuotient
    (dirichletFormFst_mem_formDomain_and_form_eq hadm hD zu).1
    (dirichletFormFst_mem_formDomain_and_form_eq hadm hD zv).1
  rw [dirichletSemigroup_bilinearForm_eq hadm hD zu zv, hfu_eq, hfv_eq] at htend
  have hinner_snd : ⟪(WithLp.ofLp zu.1).snd, (WithLp.ofLp zv.1).snd⟫ =
      (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v := by
    have htot := toJumpEnergySpace_inner hadm fu_mem fv_mem hu_dom hv_dom
    change ⟪zu.1, zv.1⟫ = _ at htot
    rw [WithLp.prod_inner_apply] at htot
    have hfst_eq : ⟪(WithLp.ofLp zu.1).fst, (WithLp.ofLp zv.1).fst⟫ = ∫ x, u x * v x := by
      rw [dirichletL2_inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp fu_mem, MemLp.coeFn_toLp fv_mem] with x h1 h2
      change (fu_mem.toLp u) x * (fv_mem.toLp v) x = u x * v x
      rw [h1, h2]
    linarith
  rwa [hinner_snd] at htend

end FormIdentification

/-! ### 2. Generator Regularity and Elliptic Variational Equation -/

section GeneratorRegularity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

lemma isClosed_dirichletGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) :
    (dirichletGenerator hadm hD).IsClosed := by
  rw [← dirichletGenerator_eq_generator hadm hD]
  exact (dirichletContractionSemigroup hadm hD).toStronglyContinuousSemigroup.isClosed_generator

private lemma dirichletL2ResolventOne_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (fx fy : ↥(dirichletL2Submodule d D)) :
    ⟪fx, dirichletL2ResolventOne hadm D fy⟫ = ⟪dirichletL2ResolventOne hadm D fx, fy⟫ := by
  have h1 : ⟪fx, dirichletL2ResolventOne hadm D fy⟫ =
      ⟪dirichletFormResolventOne hadm D fx, dirichletFormResolventOne hadm D fy⟫ :=
    (inner_dirichletFormResolventOne hadm D fx (dirichletFormResolventOne hadm D fy)).symm
  have h2 : ⟪fy, dirichletL2ResolventOne hadm D fx⟫ =
      ⟪dirichletFormResolventOne hadm D fy, dirichletFormResolventOne hadm D fx⟫ :=
    (inner_dirichletFormResolventOne hadm D fy (dirichletFormResolventOne hadm D fx)).symm
  have hc1 : ⟪dirichletFormResolventOne hadm D fx, dirichletFormResolventOne hadm D fy⟫ =
      ⟪dirichletFormResolventOne hadm D fy, dirichletFormResolventOne hadm D fx⟫ :=
    real_inner_comm _ _
  have hc2 : ⟪fy, dirichletL2ResolventOne hadm D fx⟫ =
      ⟪dirichletL2ResolventOne hadm D fx, fy⟫ := real_inner_comm _ _
  rw [h1, hc1, ← h2, hc2]

private lemma abstract_generator_symm_of_resolvent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A : H →ₗ.[ℝ] H) (R1 : H →L[ℝ] H)
    (hdom : ∀ x : A.domain, ∃ f : H, R1 f = x.1)
    (happly : ∀ f : H, ∃ hmem : R1 f ∈ A.domain, A ⟨R1 f, hmem⟩ = R1 f - f)
    (hR1_symm : ∀ fx fy : H, ⟪fx, R1 fy⟫ = ⟪R1 fx, fy⟫)
    (x y : A.domain) : ⟪A x, y.1⟫ = ⟪x.1, A y⟫ := by
  obtain ⟨fx, hfx⟩ := hdom x
  obtain ⟨fy, hfy⟩ := hdom y
  obtain ⟨hmx, hAx⟩ := happly fx
  obtain ⟨hmy, hAy⟩ := happly fy
  have hx_sub : x = ⟨R1 fx, hmx⟩ := Subtype.ext hfx.symm
  have hy_sub : y = ⟨R1 fy, hmy⟩ := Subtype.ext hfy.symm
  rw [hx_sub, hy_sub, hAx, hAy]
  change ⟪R1 fx - fx, R1 fy⟫ = ⟪R1 fx, R1 fy - fy⟫
  rw [inner_sub_left, inner_sub_right, hR1_symm fx fy]

lemma dirichletGenerator_symm (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (x y : (dirichletGenerator hadm hD).domain) :
    ⟪dirichletGenerator hadm hD x, y.1⟫ = ⟪x.1, dirichletGenerator hadm hD y⟫ :=
  abstract_generator_symm_of_resolvent (dirichletGenerator hadm hD)
    (dirichletL2ResolventOne hadm D) (fun z ↦ z.2)
    (fun f ↦ ⟨⟨f, rfl⟩, dirichletGenerator_apply_resolventOne hadm hD f⟩)
    (dirichletL2ResolventOne_symm hadm) x y

private lemma form_eq_inner_neg_dirichletGenerator (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    (u : (dirichletGenerator hadm hD).domain) :
    (dirichletSemigroup hadm hD).form u.1 = ⟪u.1, -dirichletGenerator hadm hD u⟫ := by
  obtain ⟨f, hf⟩ := u.2
  have hu : u = ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  have h1 := form_dirichletFormResolventOne hadm hD f
  have h2 := inner_dirichletFormResolventOne hadm D f (dirichletFormResolventOne hadm D f)
  change ⟪(dirichletFormResolventOne hadm D f).1, (dirichletFormResolventOne hadm D f).1⟫ =
    ⟪f, dirichletL2ResolventOne hadm D f⟫ at h2
  rw [WithLp.prod_inner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
  rw [hu]
  change (dirichletSemigroup hadm hD).form
      (dirichletFormFst hadm D (dirichletFormResolventOne hadm D f)) =
    ⟪dirichletL2ResolventOne hadm D f,
      -dirichletGenerator hadm hD ⟨dirichletL2ResolventOne hadm D f, ⟨f, rfl⟩⟩⟫
  have hcomm :
      ⟪dirichletL2ResolventOne hadm D f, f⟫ = ⟪f, dirichletL2ResolventOne hadm D f⟫ :=
    real_inner_comm _ _
  rw [h1.2, dirichletGenerator_apply_resolventOne, neg_sub, inner_sub_right,
    real_inner_self_eq_norm_sq, hcomm]
  have hnorm_eq : ‖(WithLp.ofLp (dirichletFormResolventOne hadm D f).1).fst‖ =
      ‖dirichletL2ResolventOne hadm D f‖ := rfl
  rw [hnorm_eq] at h2
  linarith

section AbstractGeneratorRegularity

private lemma abstract_op_mem_domain {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    {r : ℝ} {u : H} (hu : u ∈ A.domain) :
    T.op r u ∈ A.domain := by
  have huS : u ∈ S.domain := by rw [← S.generator_domain, hgen]; exact hu
  rw [← hgen, S.generator_domain, ← hSop]
  exact S.realOperator_mem_domain huS

private lemma abstract_generator_op_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    {r : ℝ} (u : A.domain) :
    A ⟨T.op r u.1, abstract_op_mem_domain T S hSop A hgen u.2⟩ = T.op r (A u) := by
  have huS : u.1 ∈ S.domain := by rw [← S.generator_domain, hgen]; exact u.2
  have hcomm := S.realOperator_generator_map (s := r) ⟨u.1, huS⟩
  have hL : S.generator ⟨S.realOperator r u.1, by
        rw [S.generator_domain]; exact S.realOperator_mem_domain huS⟩ =
      A ⟨T.op r u.1, abstract_op_mem_domain T S hSop A hgen u.2⟩ := by
    subst hgen; simp_rw [hSop]
  have hR : S.realOperator r (S.generator ⟨u.1, by
        rw [S.generator_domain]; exact huS⟩) = T.op r (A u) := by
    subst hgen; rw [hSop]
  rw [← hL, ← hR, hcomm]

private lemma abstract_hasDerivAt_op {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    (u : A.domain) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ T.op s u.1) (T.op r (A u)) r := by
  have huS : u.1 ∈ S.domain := by rw [← S.generator_domain, hgen]; exact u.2
  have hd := (S.realOperator_hasDerivWithinAt_Ici ⟨u.1, huS⟩ hr.le).hasDerivAt
    (Ici_mem_nhds hr)
  have hfn : (fun s : ℝ ↦ S.realOperator s u.1) = (fun s : ℝ ↦ T.op s u.1) := by
    ext s; exact hSop s u.1
  have h1 : S.generator ⟨S.realOperator r u.1, by
        rw [S.generator_domain]; exact S.realOperator_mem_domain huS⟩ = T.op r (A u) := by
    rw [← abstract_generator_op_comm T S hSop A hgen u]
    subst hgen; simp_rw [hSop]
  rw [h1, hfn] at hd
  exact hd

private lemma abstract_two_mul_form_op_le_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    (hsym : ∀ x y : A.domain, ⟪A x, y.1⟫ = ⟪x.1, A y⟫)
    (hform : ∀ u : A.domain, T.form u.1 = ⟪u.1, -A u⟫)
    (v : A.domain) (hAv : A v ∈ A.domain) {s : ℝ} (hs : 0 < s) :
    2 * s * T.form (T.op s v.1) ≤ ‖v.1‖ ^ 2 := by
  let g : ℝ → ℝ := fun r ↦ ‖T.op r v.1‖ ^ 2
  let h : ℝ → ℝ := fun r ↦ T.form (T.op r v.1)
  have hg_cont : ContinuousOn g (Ici 0) := (T.continuousOn_orbit v.1).norm.pow 2
  have hh_eq : ∀ r : ℝ, h r = ⟪T.op r v.1, -T.op r (A v)⟫ := fun r ↦ by
    dsimp only [h]
    rw [hform ⟨T.op r v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩,
      abstract_generator_op_comm T S hSop A hgen v]
  have hh_cont : ContinuousOn h (Ici 0) :=
    ContinuousOn.congr (f := fun r ↦ ⟪T.op r v.1, -T.op r (A v)⟫)
      ((T.continuousOn_orbit v.1).inner (T.continuousOn_orbit (A v)).neg)
      fun r _ ↦ hh_eq r
  have hh_deriv : ∀ r > 0, HasDerivAt h (-2 * ‖T.op r (A v)‖ ^ 2) r := fun r hr ↦ by
    have h0 : HasDerivAt (fun x ↦ ⟪T.op x v.1, -T.op x (A v)⟫)
        (-2 * ⟪T.op r (A v), T.op r (A v)⟫) r := by
      have hd1 := abstract_hasDerivAt_op T S hSop A hgen v hr
      have hd2 := (abstract_hasDerivAt_op T S hSop A hgen ⟨A v, hAv⟩ hr).fun_neg
      have hprod := hd1.inner ℝ hd2
      have hsym' : ⟪T.op r v.1, T.op r (A ⟨A v, hAv⟩)⟫ =
          ⟪T.op r (A v), T.op r (A v)⟫ := by
        rw [← abstract_generator_op_comm T S hSop A hgen ⟨A v, hAv⟩,
          ← hsym ⟨T.op r v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩
            ⟨T.op r (A v), abstract_op_mem_domain T S hSop A hgen hAv⟩,
          abstract_generator_op_comm T S hSop A hgen v]
      refine hprod.congr_deriv ?_
      rw [inner_neg_right, inner_neg_right, hsym']
      ring
    rw [real_inner_self_eq_norm_sq] at h0
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hh_eq x)
  have hh_anti : AntitoneOn h (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hh_cont
      (fun r hr ↦ (hh_deriv r (by simpa [interior_Ici] using hr)).hasDerivWithinAt)
      fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  have hg_deriv : ∀ r > 0, HasDerivAt g (-2 * h r) r := fun r hr ↦ by
    have hd1 := abstract_hasDerivAt_op T S hSop A hgen v hr
    have hprod := hd1.inner ℝ hd1
    have hrew : ⟪T.op r v.1, T.op r (A v)⟫ = -h r := by
      rw [hh_eq r, inner_neg_right, neg_neg]
    have hmid : ⟪T.op r v.1, T.op r (A v)⟫ + ⟪T.op r (A v), T.op r v.1⟫ = -2 * h r := by
      have hcomm : ⟪T.op r (A v), T.op r v.1⟫ = ⟪T.op r v.1, T.op r (A v)⟫ :=
        real_inner_comm _ _
      rw [hcomm, hrew]
      ring
    exact (hprod.congr_deriv hmid).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      (real_inner_self_eq_norm_sq _).symm)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun r ↦ -2 * h r) hs
    (hg_cont.mono Set.Icc_subset_Ici_self) fun r hr ↦ hg_deriv r hr.1
  have hc_anti : h s ≤ h c := hh_anti (mem_Ici.mpr hc.1.le) (mem_Ici.mpr hs.le) hc.2.le
  have hg0 : g 0 = ‖v.1‖ ^ 2 := by simp [g, T.op_zero_apply]
  have hgs : 0 ≤ g s := sq_nonneg _
  rw [hg0, sub_zero] at hslope
  have hmul : -2 * h c * s = g s - ‖v.1‖ ^ 2 := by
    rw [hslope, div_mul_cancel₀ _ hs.ne']
  nlinarith

private lemma abstract_two_mul_norm_generator_op_le_form {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (T : SymmetricContractionSemigroup H)
    (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    (hsym : ∀ x y : A.domain, ⟪A x, y.1⟫ = ⟪x.1, A y⟫)
    (hform : ∀ u : A.domain, T.form u.1 = ⟪u.1, -A u⟫)
    (u : A.domain) (hAu : A u ∈ A.domain) {s : ℝ} (hs : 0 < s) :
    2 * s * ‖A ⟨T.op s u.1, abstract_op_mem_domain T S hSop A hgen u.2⟩‖ ^ 2 ≤
      T.form u.1 := by
  let h : ℝ → ℝ := fun r ↦ T.form (T.op r u.1)
  have hh_eq : ∀ r : ℝ, h r = ⟪T.op r u.1, -T.op r (A u)⟫ := fun r ↦ by
    dsimp only [h]
    rw [hform ⟨T.op r u.1, abstract_op_mem_domain T S hSop A hgen u.2⟩,
      abstract_generator_op_comm T S hSop A hgen u]
  have hh_cont : ContinuousOn h (Ici 0) :=
    ContinuousOn.congr (f := fun r ↦ ⟪T.op r u.1, -T.op r (A u)⟫)
      ((T.continuousOn_orbit u.1).inner (T.continuousOn_orbit (A u)).neg)
      fun r _ ↦ hh_eq r
  have hh_deriv : ∀ r > 0, HasDerivAt h (-2 * ‖T.op r (A u)‖ ^ 2) r := fun r hr ↦ by
    have h0 : HasDerivAt (fun x ↦ ⟪T.op x u.1, -T.op x (A u)⟫)
        (-2 * ⟪T.op r (A u), T.op r (A u)⟫) r := by
      have hd1 := abstract_hasDerivAt_op T S hSop A hgen u hr
      have hd2 := (abstract_hasDerivAt_op T S hSop A hgen ⟨A u, hAu⟩ hr).fun_neg
      have hprod := hd1.inner ℝ hd2
      have hsym' : ⟪T.op r u.1, T.op r (A ⟨A u, hAu⟩)⟫ =
          ⟪T.op r (A u), T.op r (A u)⟫ := by
        rw [← abstract_generator_op_comm T S hSop A hgen ⟨A u, hAu⟩,
          ← hsym ⟨T.op r u.1, abstract_op_mem_domain T S hSop A hgen u.2⟩
            ⟨T.op r (A u), abstract_op_mem_domain T S hSop A hgen hAu⟩,
          abstract_generator_op_comm T S hSop A hgen u]
      refine hprod.congr_deriv ?_
      rw [inner_neg_right, inner_neg_right, hsym']
      ring
    rw [real_inner_self_eq_norm_sq] at h0
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ hh_eq x)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun r ↦ -2 * ‖T.op r (A u)‖ ^ 2) hs (hh_cont.mono Set.Icc_subset_Ici_self)
    fun r hr ↦ hh_deriv r hr.1
  have hanti : ‖T.op s (A u)‖ ^ 2 ≤ ‖T.op c (A u)‖ ^ 2 := by
    have hdiff : 0 ≤ s - c := sub_nonneg.mpr hc.2.le
    have hrew : T.op s (A u) = T.op (s - c) (T.op c (A u)) := by
      rw [← T.op_add_apply hdiff hc.1.le, sub_add_cancel]
    rw [hrew]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.norm_op_le hdiff _) 2
  have hh0 : h 0 = T.form u.1 := by simp [h, T.op_zero_apply]
  have hhs : 0 ≤ h s := T.form_nonneg _
  rw [hh0, sub_zero] at hslope
  have hmul : -2 * ‖T.op c (A u)‖ ^ 2 * s = h s - T.form u.1 := by
    rw [hslope, div_mul_cancel₀ _ hs.ne']
  rw [abstract_generator_op_comm T S hSop A hgen u]
  nlinarith

private lemma abstract_norm_generator_op_le_of_double_domain {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : SymmetricContractionSemigroup H) (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    (hsym : ∀ x y : A.domain, ⟪A x, y.1⟫ = ⟪x.1, A y⟫)
    (hform : ∀ u : A.domain, T.form u.1 = ⟪u.1, -A u⟫)
    (v : A.domain) (hAv : A v ∈ A.domain) {t : ℝ} (ht : 0 < t) :
    ‖A ⟨T.op t v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩‖ ≤
      t⁻¹ * ‖v.1‖ := by
  have hs : 0 < t / 2 := half_pos ht
  have h1 := abstract_two_mul_form_op_le_norm_sq T S hSop A hgen hsym hform v hAv hs
  let u : A.domain := ⟨T.op (t / 2) v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩
  have hAu : A u ∈ A.domain := by
    rw [abstract_generator_op_comm T S hSop A hgen v]
    exact abstract_op_mem_domain T S hSop A hgen hAv
  have h2 := abstract_two_mul_norm_generator_op_le_form T S hSop A hgen hsym hform u hAu hs
  have hrew : T.op (t / 2) u.1 = T.op t v.1 := by
    change T.op (t / 2) (T.op (t / 2) v.1) = T.op t v.1
    rw [← T.op_add_apply hs.le hs.le, add_halves]
  have hnorm_eq : ‖A ⟨T.op (t / 2) u.1, abstract_op_mem_domain T S hSop A hgen u.2⟩‖ =
      ‖A ⟨T.op t v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩‖ := by
    congr 2; exact Subtype.ext hrew
  rw [hnorm_eq] at h2
  have ht2 : 2 * (t / 2) = t := mul_div_cancel₀ t two_ne_zero
  rw [ht2] at h1 h2
  have hsq : (t * ‖A ⟨T.op t v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩‖) ^ 2 ≤
      ‖v.1‖ ^ 2 := by
    rw [mul_pow]; nlinarith
  have hle :
      t * ‖A ⟨T.op t v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩‖ ≤ ‖v.1‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  calc ‖A ⟨T.op t v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩‖
      = t⁻¹ * (t * ‖A ⟨T.op t v.1, abstract_op_mem_domain T S hSop A hgen v.2⟩‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    _ ≤ t⁻¹ * ‖v.1‖ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht.le)

private lemma abstract_exists_seq_double_resolvent_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G1 : H →L[ℝ] H) (hdense : DenseRange G1) (hG1_norm : ∀ h : H, ‖G1 h‖ ≤ ‖h‖)
    (f : H) :
    ∃ g_seq : ℕ → H, Tendsto (fun n ↦ G1 (G1 (g_seq n))) atTop (nhds f) := by
  have hcl : ∀ x : H, x ∈ closure (Set.range G1) := fun x ↦ by
    rw [hdense.closure_range]; trivial
  have hex : ∀ n : ℕ, ∃ g : H, dist (G1 (G1 g)) f < (n + 1 : ℝ)⁻¹ := fun n ↦ by
    obtain ⟨y1, ⟨h, rfl⟩, hy1⟩ :=
      Metric.mem_closure_iff.mp (hcl f) ((2 * (n + 1 : ℝ))⁻¹) (by positivity)
    obtain ⟨y2, ⟨g, rfl⟩, hy2⟩ :=
      Metric.mem_closure_iff.mp (hcl h) ((2 * (n + 1 : ℝ))⁻¹) (by positivity)
    refine ⟨g, ?_⟩
    rw [dist_eq_norm] at hy1 hy2 ⊢
    rw [norm_sub_rev f (G1 h)] at hy1
    have htri : ‖G1 (G1 g) - f‖ ≤ ‖G1 (G1 g - h)‖ + ‖G1 h - f‖ := by
      rw [map_sub]
      calc ‖G1 (G1 g) - f‖
          = ‖(G1 (G1 g) - G1 h) + (G1 h - f)‖ := by abel_nf
        _ ≤ _ := norm_add_le _ _
    have h1 := hG1_norm (G1 g - h)
    have hhalf : (2 * (n + 1 : ℝ))⁻¹ + (2 * (n + 1 : ℝ))⁻¹ = (n + 1 : ℝ)⁻¹ := by
      field_simp; ring
    rw [norm_sub_rev] at hy2
    have hsum : ‖G1 (G1 g - h)‖ + ‖G1 h - f‖ < (n + 1 : ℝ)⁻¹ := by
      rw [← hhalf]
      exact add_lt_add (h1.trans_lt hy2) hy1
    exact htri.trans_lt hsum
  choose g_seq hg_seq using hex
  refine ⟨g_seq, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ (hg_seq n).trans_le ?_⟩
  rw [one_div] at hN
  exact (inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans hN.le

private lemma abstract_op_mem_domain_and_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : SymmetricContractionSemigroup H) (S : TauCeti.Semigroups.ContractionSemigroup H)
    (hSop : ∀ r f, S.realOperator r f = T.op r f)
    (A : H →ₗ.[ℝ] H) (hgen : S.generator = A)
    (hclosed : A.IsClosed)
    (hsym : ∀ x y : A.domain, ⟪A x, y.1⟫ = ⟪x.1, A y⟫)
    (hform : ∀ u : A.domain, T.form u.1 = ⟪u.1, -A u⟫)
    (G1 : H →L[ℝ] H) (hG1_mem : ∀ x : H, G1 x ∈ A.domain)
    (hG1_apply : ∀ x : H, A ⟨G1 x, hG1_mem x⟩ = G1 x - x)
    (hdense : DenseRange G1) (hG1_norm : ∀ h : H, ‖G1 h‖ ≤ ‖h‖)
    {t : ℝ} (ht : 0 < t) (f : H) :
    ∃ hmem : T.op t f ∈ A.domain, ‖A ⟨T.op t f, hmem⟩‖ ≤ t⁻¹ * ‖f‖ := by
  obtain ⟨g_seq, hg_lim⟩ := abstract_exists_seq_double_resolvent_tendsto G1 hdense hG1_norm f
  let v_seq : ℕ → H := fun n ↦ G1 (G1 (g_seq n))
  have hv_mem : ∀ n, v_seq n ∈ A.domain := fun n ↦ hG1_mem (G1 (g_seq n))
  have hAv_mem : ∀ n, A ⟨v_seq n, hv_mem n⟩ ∈ A.domain := fun n ↦ by
    have hrew : (⟨v_seq n, hv_mem n⟩ : A.domain) =
        ⟨G1 (G1 (g_seq n)), hG1_mem (G1 (g_seq n))⟩ := rfl
    rw [hrew, hG1_apply]
    exact A.domain.sub_mem (hv_mem n) (hG1_mem (g_seq n))
  have hdiff_bound : ∀ m n,
      ‖A ⟨T.op t (v_seq m), abstract_op_mem_domain T S hSop A hgen (hv_mem m)⟩ -
          A ⟨T.op t (v_seq n), abstract_op_mem_domain T S hSop A hgen (hv_mem n)⟩‖ ≤
        t⁻¹ * ‖v_seq m - v_seq n‖ := fun m n ↦ by
    let v_diff : A.domain := ⟨v_seq m - v_seq n, A.domain.sub_mem (hv_mem m) (hv_mem n)⟩
    have hAv_diff : A v_diff ∈ A.domain := by
      have hsub : A v_diff = A ⟨v_seq m, hv_mem m⟩ - A ⟨v_seq n, hv_mem n⟩ :=
        A.map_sub ⟨v_seq m, hv_mem m⟩ ⟨v_seq n, hv_mem n⟩
      rw [hsub]
      exact A.domain.sub_mem (hAv_mem m) (hAv_mem n)
    have hb := abstract_norm_generator_op_le_of_double_domain
      T S hSop A hgen hsym hform v_diff hAv_diff ht
    have hlin : A ⟨T.op t v_diff.1, abstract_op_mem_domain T S hSop A hgen v_diff.2⟩ =
        A ⟨T.op t (v_seq m), abstract_op_mem_domain T S hSop A hgen (hv_mem m)⟩ -
          A ⟨T.op t (v_seq n), abstract_op_mem_domain T S hSop A hgen (hv_mem n)⟩ := by
      have hmap : T.op t v_diff.1 = T.op t (v_seq m) - T.op t (v_seq n) := map_sub (T.op t) _ _
      have heq :
          (⟨T.op t v_diff.1, abstract_op_mem_domain T S hSop A hgen v_diff.2⟩ : A.domain) =
          ⟨T.op t (v_seq m), abstract_op_mem_domain T S hSop A hgen (hv_mem m)⟩ -
          ⟨T.op t (v_seq n), abstract_op_mem_domain T S hSop A hgen (hv_mem n)⟩ :=
        Subtype.ext hmap
      rw [heq, A.map_sub]
    rwa [← hlin]
  have hA_seq_bnd : ∀ n,
      ‖A ⟨T.op t (v_seq n), abstract_op_mem_domain T S hSop A hgen (hv_mem n)⟩‖ ≤
        t⁻¹ * ‖v_seq n‖ := fun n ↦
    abstract_norm_generator_op_le_of_double_domain
      T S hSop A hgen hsym hform ⟨v_seq n, hv_mem n⟩ (hAv_mem n) ht
  let w_seq : ℕ → H :=
    fun n ↦ A ⟨T.op t (v_seq n), abstract_op_mem_domain T S hSop A hgen (hv_mem n)⟩
  have hw_cauchy : CauchySeq w_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc_v : CauchySeq v_seq := hg_lim.cauchySeq
    rw [Metric.cauchySeq_iff] at hc_v
    obtain ⟨N, hN⟩ := hc_v (ε * t) (mul_pos hε ht)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    refine (hdiff_bound m n).trans_lt ?_
    have hd : ‖v_seq m - v_seq n‖ < ε * t := by simpa [dist_eq_norm] using hN m hm n hn
    calc t⁻¹ * ‖v_seq m - v_seq n‖
        < t⁻¹ * (ε * t) := mul_lt_mul_of_pos_left hd (inv_pos.mpr ht)
      _ = ε := by rw [mul_comm ε t, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  obtain ⟨y, hy_lim⟩ := cauchySeq_tendsto_of_complete hw_cauchy
  have hT_lim : Tendsto (fun n ↦ T.op t (v_seq n)) atTop (nhds (T.op t f)) :=
    (T.op t).continuous.continuousAt.tendsto.comp hg_lim
  have hpair_lim : Tendsto (fun n ↦ (T.op t (v_seq n), w_seq n)) atTop (nhds (T.op t f, y)) :=
    hT_lim.prodMk_nhds hy_lim
  have hgraph_mem : (T.op t f, y) ∈ (A.graph : Set _) :=
    hclosed.mem_of_tendsto hpair_lim (Eventually.of_forall fun n ↦
      A.mem_graph ⟨T.op t (v_seq n), abstract_op_mem_domain T S hSop A hgen (hv_mem n)⟩)
  change (T.op t f, y) ∈ A.graph at hgraph_mem
  rw [A.mem_graph_iff] at hgraph_mem
  obtain ⟨u_dom, hu_eq, hy_eq⟩ := hgraph_mem
  dsimp only at hu_eq hy_eq
  have hmem : T.op t f ∈ A.domain := by rw [← hu_eq]; exact u_dom.2
  refine ⟨hmem, ?_⟩
  have hAy : A ⟨T.op t f, hmem⟩ = y := by
    rw [← hy_eq]; congr 1; exact Subtype.ext hu_eq.symm
  rw [hAy]
  have hnorm_y : Tendsto (fun n ↦ ‖w_seq n‖) atTop (nhds ‖y‖) := hy_lim.norm
  have hnorm_rhs : Tendsto (fun n ↦ t⁻¹ * ‖v_seq n‖) atTop (nhds (t⁻¹ * ‖f‖)) :=
    tendsto_const_nhds.mul hg_lim.norm
  exact le_of_tendsto_of_tendsto hnorm_y hnorm_rhs (Eventually.of_forall hA_seq_bnd)

end AbstractGeneratorRegularity

/-- For every open set $D \subseteq \mathbb{R}^d$, every $f \in L^2_0(D)$, and every $t > 0$,
$T_t^D f$ belongs to the domain of $A_D$ and satisfies $\|A_D T_t^D f\|_2 \le t^{-1}\|f\|_2$. -/
theorem dirichletSemigroup_op_mem_generator_domain_and_norm_le
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f : ↥(dirichletL2Submodule d D)) :
    ∃ hmem : (dirichletSemigroup hadm hD).op t f ∈ (dirichletGenerator hadm hD).domain,
      ‖dirichletGenerator hadm hD ⟨(dirichletSemigroup hadm hD).op t f, hmem⟩‖ ≤
        t⁻¹ * ‖f‖ := by
  have hnorm_G1 : ∀ h : ↥(dirichletL2Submodule d D),
      ‖dirichletL2ResolventOne hadm D h‖ ≤ ‖h‖ := fun h ↦ by
    rw [dirichletL2ResolventOne_apply]
    refine (norm_dirichletFormFst_le hadm D _).trans ?_
    have hR := norm_dirichletFormFst_le hadm D (dirichletFormResolventOne hadm D h)
    have hsq : ‖dirichletFormResolventOne hadm D h‖ ^ 2 ≤
        ‖dirichletFormFst hadm D (dirichletFormResolventOne hadm D h)‖ * ‖h‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_dirichletFormResolventOne, real_inner_comm]
      exact real_inner_le_norm _ _
    have hle : ‖dirichletFormResolventOne hadm D h‖ ^ 2 ≤
        ‖dirichletFormResolventOne hadm D h‖ * ‖h‖ :=
      hsq.trans (mul_le_mul_of_nonneg_right hR (norm_nonneg h))
    by_cases hz : ‖dirichletFormResolventOne hadm D h‖ = 0
    · rw [hz]; exact norm_nonneg h
    · exact le_of_mul_le_mul_left (by rwa [sq] at hle)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  exact abstract_op_mem_domain_and_norm_le (dirichletSemigroup hadm hD)
    (dirichletContractionSemigroup hadm hD) (fun _ _ ↦ rfl)
    (dirichletGenerator hadm hD) (dirichletGenerator_eq_generator hadm hD)
    (isClosed_dirichletGenerator hadm hD) (dirichletGenerator_symm hadm hD)
    (form_eq_inner_neg_dirichletGenerator hadm hD) (dirichletL2ResolventOne hadm D)
    (fun x ↦ ⟨x, rfl⟩) (dirichletGenerator_apply_resolventOne hadm hD)
    (dirichletL2ResolventOne_denseRange hadm hD) hnorm_G1 ht f

/-- Elliptic variational identity for `u = T_t^D f` ($t > 0$): `u` lifts to $z \in V_D$
satisfying $\langle v, z \rangle_{V_D} = \langle \pi_1 v, g \rangle_{L^2_0(D)}$ for all
$v \in V_D$, with $\|g\|_2 \le (1 + t^{-1}) \|f\|_2$. -/
theorem dirichletSemigroup_op_elliptic_eq (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {t : ℝ} (ht : 0 < t) (f : ↥(dirichletL2Submodule d D)) :
    ∃ g : ↥(dirichletL2Submodule d D),
      ‖g‖ ≤ (1 + t⁻¹) * ‖f‖ ∧
      (dirichletSemigroup hadm hD).op t f =
        dirichletFormFst hadm D (dirichletFormResolventOne hadm D g) ∧
      ∀ v : ↥(dirichletFormSpace hadm D),
        ⟪dirichletFormFst hadm D v, (dirichletSemigroup hadm hD).op t f⟫ +
          ⟪(WithLp.ofLp v.1).snd,
            (WithLp.ofLp (dirichletFormResolventOne hadm D g).1).snd⟫ =
          ⟪dirichletFormFst hadm D v, g⟫ := by
  obtain ⟨hmem, hnorm⟩ := dirichletSemigroup_op_mem_generator_domain_and_norm_le hadm hD ht f
  let u := (dirichletSemigroup hadm hD).op t f
  let Au := dirichletGenerator hadm hD ⟨u, hmem⟩
  let g := u - Au
  have hg_norm : ‖g‖ ≤ (1 + t⁻¹) * ‖f‖ := by
    have hu_norm : ‖u‖ ≤ ‖f‖ := (dirichletSemigroup hadm hD).norm_op_le ht.le f
    calc ‖u - Au‖ ≤ ‖u‖ + ‖Au‖ := norm_sub_le u Au
      _ ≤ ‖f‖ + t⁻¹ * ‖f‖ := add_le_add hu_norm hnorm
      _ = (1 + t⁻¹) * ‖f‖ := by ring
  obtain ⟨h, hh⟩ := hmem
  have hAu_eq : Au = u - h := by
    have hu_sub : (⟨u, ⟨h, hh⟩⟩ : (dirichletGenerator hadm hD).domain) =
        ⟨dirichletL2ResolventOne hadm D h, ⟨h, rfl⟩⟩ := Subtype.ext hh.symm
    change dirichletGenerator hadm hD ⟨u, ⟨h, hh⟩⟩ = _
    rw [hu_sub, dirichletGenerator_apply_resolventOne]
    exact congrArg (· - h) hh
  have hg_eq_h : g = h := by dsimp only [g]; rw [hAu_eq]; abel
  have hu_eq : u = dirichletFormFst hadm D (dirichletFormResolventOne hadm D g) := by
    rw [hg_eq_h]; exact hh.symm
  refine ⟨g, hg_norm, hu_eq, fun v ↦ ?_⟩
  have hR := inner_dirichletFormResolventOne hadm D g v
  change
    ⟪(dirichletFormResolventOne hadm D g).1, v.1⟫ = ⟪g, dirichletFormFst hadm D v⟫ at hR
  rw [WithLp.prod_inner_apply] at hR
  have hc1 : ⟪(WithLp.ofLp (dirichletFormResolventOne hadm D g).1).fst,
      (WithLp.ofLp v.1).fst⟫ =
      ⟪(WithLp.ofLp v.1).fst,
        (WithLp.ofLp (dirichletFormResolventOne hadm D g).1).fst⟫ :=
    real_inner_comm _ _
  have hc2 : ⟪(WithLp.ofLp (dirichletFormResolventOne hadm D g).1).snd,
      (WithLp.ofLp v.1).snd⟫ =
      ⟪(WithLp.ofLp v.1).snd,
        (WithLp.ofLp (dirichletFormResolventOne hadm D g).1).snd⟫ :=
    real_inner_comm _ _
  have hc3 : ⟪g, dirichletFormFst hadm D v⟫ = ⟪dirichletFormFst hadm D v, g⟫ :=
    real_inner_comm _ _
  rw [hc1, hc2, hc3] at hR
  have hfst_eq : (WithLp.ofLp (dirichletFormResolventOne hadm D g).1).fst = u.1 := by
    rw [hu_eq]; rfl
  rwa [hfst_eq] at hR

end GeneratorRegularity

end ProbabilityTheory
