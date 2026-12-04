/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DoublePhase.StarShapedApproximation

import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.Analysis.Sobolev.W1p.Localization

/-!
# Smooth Approximation and Absence of Lavrentiev's Phenomenon for Double-Phase Functionals

Sequential density of smooth compactly supported test functions $C_c^\infty(\Omega)$ in the
homogeneous double-phase Musielak–Orlicz–Sobolev space $W(\Omega)$ and its Hölder subspace
$W(\Omega) \cap C^{0,\gamma}(\Omega)$ on bounded Lipschitz domains $\Omega$ for weights
$a \in Z^\kappa(\Omega)$, together with absence of Lavrentiev's phenomenon for general
Carathéodory functionals, the model double-phase Dirichlet energy, and the Morrey-enhanced
supercritical exponent range $q \le p + \kappa \max(p/n, 1)$.

## Main declarations

* `DoublePhase.exists_holderWith_ae_eq_of_w1p0_integrableOn_rpow_gradient`
* `DoublePhase.exists_testFunction_tendstoInDoublePhaseW_of_bdd`,
  `DoublePhase.exists_testFunction_tendstoInDoublePhaseW`,
  `DoublePhase.exists_testFunction_tendstoInDoublePhaseW_of_holderOn`,
  `DoublePhase.exists_testFunction_tendstoInDoublePhaseW_morrey`
* `DoublePhase.lavrentiev_general_of_zClass`, `DoublePhase.lavrentiev_general_holder_of_zClass`,
  `DoublePhase.lavrentiev_model_of_zClass`, `DoublePhase.lavrentiev_model_holder_of_zClass`,
  `DoublePhase.lavrentiev_morrey_general_of_zClass`, `DoublePhase.lavrentiev_morrey_of_zClass`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Pointwise Topology

namespace DoublePhase

private lemma tendsto_div_add_four_nhds_zero (R : ℝ) :
    Tendsto (fun k : ℕ ↦ R / ((k : ℝ) + 4)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 4)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 3)).congr fun k ↦ by
      simp only [Function.comp_apply, one_div]; congr 1; push_cast; ring
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using h1.const_mul R

private lemma extend_holderOn_to_closure {X : Type*} [NormedAddCommGroup X] {s : Set X} {γ C : ℝ}
    (hγ : 0 < γ) (hC : 0 ≤ C) {g : X → ℝ}
    (hH : ∀ x ∈ s, ∀ y ∈ s, |g x - g y| ≤ C * ‖x - y‖ ^ γ) :
    ∃ g_cl : X → ℝ, ContinuousOn g_cl (closure s) ∧ EqOn g g_cl s ∧
      ∀ x ∈ closure s, ∀ y ∈ closure s, |g_cl x - g_cl y| ≤ C * ‖x - y‖ ^ γ := by
  classical
  let S : Set (closure s) := {z | z.1 ∈ s}
  have hS_dense : Dense S := fun z ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨w, hws, hw⟩ := Metric.mem_closure_iff.mp z.2 ε hε
    exact ⟨⟨w, subset_closure hws⟩, hws, hw⟩
  have hf₀ : HolderOnWith C.toNNReal γ.toNNReal (fun z : closure s ↦ g z.1) S :=
    HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm,
        Real.coe_toNNReal C hC, Real.coe_toNNReal γ hγ.le]
      exact hH z₁.1 hz₁ z₂.1 hz₂
  have hγ_pos : 0 < γ.toNNReal := Real.toNNReal_pos.mpr hγ
  obtain ⟨f_cl, hf_cl_H, hf_cl_eq⟩ := hf₀.extend_of_dense hS_dense
  let g_cl : X → ℝ := fun x ↦ if hx : x ∈ closure s then f_cl ⟨x, hx⟩ else 0
  have hg_on : ∀ (x : X) (hx : x ∈ closure s), g_cl x = f_cl ⟨x, hx⟩ :=
    fun x hx ↦ by simp [g_cl, hx]
  refine ⟨g_cl, continuousOn_iff_continuous_domRestrict.mpr ?_,
    fun x hx ↦ ((hg_on x (subset_closure hx)).trans (hf_cl_eq hx).symm).symm, fun x hx y hy ↦ ?_⟩
  · rw [show (closure s).domRestrict g_cl = f_cl from
      funext fun z ↦ by simp [Set.domRestrict, g_cl, z.2]]
    exact hf_cl_H.continuous hγ_pos
  · rw [hg_on x hx, hg_on y hy]
    have hd := (hf_cl_H.holderOnWith Set.univ).dist_le (Set.mem_univ ⟨x, hx⟩) (Set.mem_univ ⟨y, hy⟩)
    rwa [Real.dist_eq, Subtype.dist_eq, dist_eq_norm,
      Real.coe_toNNReal C hC, Real.coe_toNNReal γ hγ.le] at hd

private lemma exists_holder_indicator_mul_cutoff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω V : Opens X} {D_Ω γ C_g B_g : ℝ}
    (hD_Ω : ∀ ⦃x⦄, x ∈ (Ω : Set X) → ∀ ⦃y⦄, y ∈ (Ω : Set X) → dist x y ≤ D_Ω)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hCg : 0 ≤ C_g) (hBg_nn : 0 ≤ B_g)
    {ψ : X → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_range : Set.range ψ ⊆ Set.Icc 0 1)
    (hψ_cpt : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ (V : Set X))
    {g_cl : X → ℝ} (hg_cl_cont : ContinuousOn g_cl (closure (Ω : Set X)))
    (hBg : ∀ x ∈ (Ω : Set X), |g_cl x| ≤ B_g)
    (hg_cl_H : ∀ x ∈ closure (Ω : Set X), ∀ y ∈ closure (Ω : Set X),
      |g_cl x - g_cl y| ≤ C_g * ‖x - y‖ ^ γ)
    (hg_cl_bd : ∀ x ∈ frontier (Ω : Set X), g_cl x = 0) :
    ∃ C_V ≥ 0, ∀ x y : X,
      |((Ω ⊓ V : Opens X) : Set X).indicator (fun z ↦ ψ z * g_cl z) x -
        ((Ω ⊓ V : Opens X) : Set X).indicator (fun z ↦ ψ z * g_cl z) y| ≤ C_V * ‖x - y‖ ^ γ := by
  let W : Opens X := Ω ⊓ V
  obtain ⟨L₀, hL₀⟩ :=
    (hψ_cpt.fderiv ℝ).exists_bound_of_continuous (hψ_cd.continuous_fderiv (by simp))
  let L_ψ : ℝ≥0 := L₀.toNNReal
  have hLip_ψ : LipschitzWith L_ψ ψ := lipschitzOnWith_univ.mp <|
    convex_univ.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (hψ_cd.differentiable (by simp)) x) fun x _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hL₀ x).trans (Real.le_coe_toNNReal _)
  let D_1 : ℝ := max D_Ω 1
  let C_V : ℝ := (L_ψ : ℝ) * B_g * D_1 ^ (1 - γ) + C_g
  have hCV_nn : 0 ≤ C_V := by dsimp [C_V, D_1]; positivity
  refine ⟨C_V, hCV_nn, holder_indicator_of_frontier_eq_zero W.isOpen hγ0 hCV_nn
    (hψ_cd.continuous.continuousOn.mul (hg_cl_cont.mono (closure_mono Set.inter_subset_left)))
    (fun x hx y hy ↦ ?_) (fun x hx ↦ ?_)⟩
  · rcases eq_or_ne x y with rfl | hxy
    · simp [Real.zero_rpow hγ0.ne']
    · have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
      have hxy_D : ‖x - y‖ ≤ D_1 := by
        rw [← dist_eq_norm]; exact (hD_Ω hx.1 hy.1).trans (le_max_left D_Ω 1)
      have hlip_xy : |ψ x - ψ y| ≤ (L_ψ : ℝ) * ‖x - y‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hLip_ψ.dist_le_mul x y
      have hψ_y : |ψ y| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hψ_range ⟨y, rfl⟩).1], (hψ_range ⟨y, rfl⟩).2⟩
      have hpow_split : ‖x - y‖ ≤ D_1 ^ (1 - γ) * ‖x - y‖ ^ γ :=
        (show ‖x - y‖ = ‖x - y‖ ^ (1 - γ) * ‖x - y‖ ^ γ by
          rw [← Real.rpow_add hxy_pos, sub_add_cancel, Real.rpow_one]).trans_le
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hxy_pos.le hxy_D (sub_nonneg.mpr hγ1))
            (Real.rpow_nonneg hxy_pos.le γ))
      calc |ψ x * g_cl x - ψ y * g_cl y|
          = |(ψ x - ψ y) * g_cl x + ψ y * (g_cl x - g_cl y)| := by ring_nf
        _ ≤ |ψ x - ψ y| * |g_cl x| + |ψ y| * |g_cl x - g_cl y| :=
            (abs_add_le _ _).trans (by simp_rw [abs_mul]; rfl)
        _ ≤ ((L_ψ : ℝ) * ‖x - y‖) * B_g + 1 * (C_g * ‖x - y‖ ^ γ) :=
            add_le_add (mul_le_mul hlip_xy (hBg x hx.1) (abs_nonneg _) (by positivity))
              (mul_le_mul hψ_y (hg_cl_H x (subset_closure hx.1) y (subset_closure hy.1))
                (abs_nonneg _) zero_le_one)
        _ ≤ (L_ψ : ℝ) * B_g * (D_1 ^ (1 - γ) * ‖x - y‖ ^ γ) + C_g * ‖x - y‖ ^ γ := by
            linarith [mul_le_mul_of_nonneg_left hpow_split (mul_nonneg L_ψ.coe_nonneg hBg_nn)]
        _ = C_V * ‖x - y‖ ^ γ := by dsimp [C_V]; ring
  · have hx_cl_not : x ∈ closure (W : Set X) \ (W : Set X) := W.isOpen.frontier_eq ▸ hx
    have hx_clΩ : x ∈ closure (Ω : Set X) := closure_mono Set.inter_subset_left hx_cl_not.1
    by_cases hxΩ : x ∈ (Ω : Set X)
    · simp [image_eq_zero_of_notMem_tsupport fun hs ↦ hx_cl_not.2 ⟨hxΩ, hψ_supp hs⟩]
    · have hx_frΩ : x ∈ frontier (Ω : Set X) := by rw [Ω.isOpen.frontier_eq]; exact ⟨hx_clΩ, hxΩ⟩
      simp [hg_cl_bd x hx_frΩ]

private lemma nonneg_of_le_add_mul_max_one {p q κ c : ℝ} (hpq : p ≤ q)
    (h : q ≤ p + κ * max c 1) : 0 ≤ κ := by
  by_contra hlt; push Not at hlt
  have : κ * max c 1 < 0 := mul_neg_of_neg_of_pos hlt (zero_lt_one.trans_le (le_max_right c 1))
  linarith

/-! ### Partition-of-unity localization and smooth density on bounded Lipschitz domains -/

section PartitionOfUnityCore

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma localize_mem_doublePhaseW_and_extendByZeroL {Ω V : Opens F}
    (hb : Bornology.IsBounded (Ω : Set F)) {p q M_a B_u : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha_nn : ∀ x ∈ (Ω : Set F), 0 ≤ a x) (hMa : ∀ x ∈ (Ω : Set F), a x ≤ M_a)
    {ψ : F → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_range : Set.range ψ ⊆ Set.Icc 0 1)
    (hψ_cpt : HasCompactSupport ψ) (hψ_supp : tsupport ψ ⊆ (V : Set F))
    {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u) (hBu_nn : 0 ≤ B_u)
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set F), |TauCeti.W1p.value u.1 x| ≤ B_u) :
    ∃ u_loc : TauCeti.W1p0 volume (Ω ⊓ V) 1,
      MemDoublePhaseW (Ω ⊓ V) p q a u_loc ∧
      TauCeti.W1p.value u_loc.1 =ᵐ[volume.restrict ((Ω ⊓ V : Opens F) : Set F)]
        (fun x ↦ ψ x * TauCeti.W1p.value u.1 x) ∧
      TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ V ≤ Ω) u_loc).1
        =ᵐ[volume.restrict (Ω : Set F)] (fun x ↦ ψ x * TauCeti.W1p.value u.1 x) := by
  have hq : 0 < q := hp.trans_le hpq
  let W : Opens F := Ω ⊓ V
  have hψ_abs : ∀ x, |ψ x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [(hψ_range ⟨x, rfl⟩).1], (hψ_range ⟨x, rfl⟩).2⟩
  obtain ⟨G₀, hG₀⟩ := hψ_cpt.gradient.exists_bound_of_continuous
    (hψ_cd.continuous_gradient (by simp))
  let M_ψ : ℝ := max 1 G₀
  have hMψ_nn : 0 ≤ M_ψ := by dsimp [M_ψ]; positivity
  have hψM : ∀ x ∈ (Ω : Set F), |ψ x| ≤ M_ψ := fun x _ ↦ (hψ_abs x).trans (le_max_left 1 G₀)
  have hgM : ∀ x ∈ (Ω : Set F), ‖∇ ψ x‖ ≤ M_ψ := fun x _ ↦ (hG₀ x).trans (le_max_right 1 G₀)
  have hW_sub : (W : Set F) ∩ tsupport ψ ⊆ (Ω : Set F) := fun _ hx ↦ hx.1.1
  let u_loc : TauCeti.W1p0 volume W 1 :=
    ⟨_, TauCeti.W1p.localizeL_restrictL_mem_w1p0Submodule (μ := volume) (p := 1)
      hψ_cd hMψ_nn hψM hgM hW_sub (fun _ hx ↦ ⟨hx.1, hψ_supp hx.2⟩) u.2⟩
  have hrv := (ae_restrict_iff' (Ω ⊓ W).isOpen.measurableSet).mp
    (TauCeti.W1p.value_restrictL_ae (mu := volume) (p := 1) (inf_le_left : Ω ⊓ W ≤ Ω) u.1)
  have hrg := (ae_restrict_iff' (Ω ⊓ W).isOpen.measurableSet).mp
    (TauCeti.W1p.gradient_restrictL_ae (mu := volume) (p := 1) (inf_le_left : Ω ⊓ W ≤ Ω) u.1)
  have hval_W : TauCeti.W1p.value u_loc.1 =ᵐ[volume.restrict (W : Set F)]
      fun x ↦ ψ x * TauCeti.W1p.value u.1 x := by
    filter_upwards [TauCeti.W1p.value_localizeL_ae (μ := volume) (p := 1)
        (inf_le_right : Ω ⊓ W ≤ W) hψ_cd hMψ_nn (fun x hx ↦ hψM x hx.1) (fun x hx ↦ hgM x hx.1)
        (fun _ hx ↦ ⟨hW_sub hx, hx.1⟩) (TauCeti.W1p.restrictL inf_le_left u.1),
      ae_restrict_of_ae hrv, ae_restrict_mem W.isOpen.measurableSet] with x hloc hr hxW
    have hxΩW : x ∈ ((Ω ⊓ W : Opens F) : Set F) := ⟨hxW.1, hxW⟩
    rw [hloc, indicator_of_mem hxΩW, hr hxΩW, smul_eq_mul]
  have hgrad_W : TauCeti.W1p.gradient u_loc.1 =ᵐ[volume.restrict (W : Set F)]
      fun x ↦ ψ x • TauCeti.W1p.gradient u.1 x + TauCeti.W1p.value u.1 x • ∇ ψ x := by
    filter_upwards [TauCeti.W1p.gradient_localizeL_ae (μ := volume) (p := 1)
        (inf_le_right : Ω ⊓ W ≤ W) hψ_cd hMψ_nn (fun x hx ↦ hψM x hx.1) (fun x hx ↦ hgM x hx.1)
        (fun _ hx ↦ ⟨hW_sub hx, hx.1⟩) (TauCeti.W1p.restrictL inf_le_left u.1),
      ae_restrict_of_ae hrv, ae_restrict_of_ae hrg, ae_restrict_mem W.isOpen.measurableSet]
      with x hloc hv hg hxW
    have hxΩW : x ∈ ((Ω ⊓ W : Opens F) : Set F) := ⟨hxW.1, hxW⟩
    rw [hloc, indicator_of_mem hxΩW, hv hxΩW, hg hxΩW]
  have hu_loc_W : MemDoublePhaseW W p q a u_loc := by
    rw [memDoublePhaseW_iff]
    have hW_sub_Ω : (W : Set F) ⊆ (Ω : Set F) := Set.inter_subset_left
    let C_rem : ℝ := (B_u * M_ψ) ^ p + M_a * (B_u * M_ψ) ^ q
    refine (((((memDoublePhaseW_iff Ω p q a u).mp hu).mono_set hW_sub_Ω).add
      (integrableOn_const (hb.subset hW_sub_Ω).measure_lt_top.ne (C := C_rem))).const_mul
        (2 ^ q)).mono'
      (aestronglyMeasurable_doublePhaseIntegrand_norm
        (ha_meas.mono_measure (Measure.restrict_mono hW_sub_Ω le_rfl))
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hgrad_W, ae_restrict_mem W.isOpen.measurableSet,
      hu_bdd.filter_mono (ae_mono (Measure.restrict_mono hW_sub_Ω le_rfl))] with x hgx hxW hubx
    have hax_nn : 0 ≤ a x := ha_nn x hxW.1
    rw [Real.norm_of_nonneg (doublePhaseIntegrand_nonneg hax_nn (norm_nonneg _))]
    have htri : ‖TauCeti.W1p.gradient u_loc.1 x‖ ≤ ‖TauCeti.W1p.gradient u.1 x‖ + B_u * M_ψ := by
      rw [hgx]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hψ_abs x)
      · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hubx (hgM x hxW.1) (norm_nonneg _) hBu_nn
    refine (doublePhaseIntegrand_le_of_le hp.le hq.le hax_nn (norm_nonneg _) htri).trans
      ((doublePhaseIntegrand_add_le hp.le hpq hax_nn (norm_nonneg _)
        (mul_nonneg hBu_nn hMψ_nn)).trans ?_)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
    rw [doublePhaseIntegrand_apply]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hMa x hxW.1)
      (Real.rpow_nonneg (mul_nonneg hBu_nn hMψ_nn) q))
  have hext_val : TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (inf_le_left : W ≤ Ω) u_loc).1
      =ᵐ[volume.restrict (Ω : Set F)] fun x ↦ ψ x * TauCeti.W1p.value u.1 x := by
    rw [TauCeti.W1p0.value_extendByZeroL]
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℝ W.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (inf_le_left : W ≤ Ω)) (TauCeti.W1p.value u_loc.1),
      ae_restrict_of_ae ((ae_restrict_iff' W.isOpen.measurableSet).mp hval_W),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hvW hxΩ
    rw [hx]; by_cases hxW : x ∈ (W : Set F)
    · rw [indicator_of_mem hxW]; exact hvW hxW
    · rw [indicator_of_notMem hxW,
        image_eq_zero_of_notMem_tsupport (fun hs ↦ hxW ⟨hxΩ, hψ_supp hs⟩), zero_mul]
  exact ⟨u_loc, hu_loc_W, hval_W, hext_val⟩

private lemma localize_and_assemble_partition {Ω : Opens F}
    (hb : Bornology.IsBounded (Ω : Set F)) {K : ℕ} {U : Fin K → Opens F} {θ : Fin K → F → ℝ}
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i) ∧ Set.range (θ i) ⊆ Set.Icc 0 1 ∧
      HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ U i)
    (hsum : ∀ y ∈ closure (Ω : Set F), ∑ i, θ i y = 1)
    {p q κ B_u : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hκ_nn : 0 ≤ κ)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha : IsZClassOn (Ω : Set F) κ a) {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u)
    (hBu_nn : 0 ≤ B_u)
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set F), |TauCeti.W1p.value u.1 x| ≤ B_u)
    (P : ℝ → Prop) (hP_nn : ∀ ⦃M⦄, P M → 0 ≤ M)
    (hlocal : ∀ (i : Fin K) (u_i : TauCeti.W1p0 volume (Ω ⊓ U i) 1),
      MemDoublePhaseW (Ω ⊓ U i) p q a u_i →
      (TauCeti.W1p.value u_i.1 =ᵐ[volume.restrict ((Ω ⊓ U i : Opens F) : Set F)]
        fun x ↦ θ i x * TauCeti.W1p.value u.1 x) →
      ∃ φ_i : ℕ → 𝓓(Ω ⊓ U i, ℝ),
        TendstoInDoublePhaseW (Ω ⊓ U i) p q a
          (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume (Ω ⊓ U i) 1 (φ_i k),
            TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ_i k)⟩) u_i ∧
        ∀ ⦃M : ℝ⦄, P M → ∀ k x, |(φ_i k : F → ℝ) x| ≤ M) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ),
      TendstoInDoublePhaseW Ω p q a
        (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u ∧
        ∀ ⦃M : ℝ⦄, P M → ∀ k x, |(φ k : F → ℝ) x| ≤ max (K : ℝ) 1 * M := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  obtain ⟨M_a, _, hMa⟩ := ha.exists_bound_of_isBounded hκ_nn hb
  choose u_i hu_i_W hval_i hext_i using fun i : Fin K ↦
    localize_mem_doublePhaseW_and_extendByZeroL hb hp0 hpq ha_meas ha.nonneg hMa
      (hθ i).1 (hθ i).2.1 (hθ i).2.2.1 (hθ i).2.2.2 hu hBu_nn hu_bdd
  choose φ_i hφ_i_conv hφ_i_bdd using fun i : Fin K ↦ hlocal i (u_i i) (hu_i_W i) (hval_i i)
  let φ : ℕ → 𝓓(Ω, ℝ) := fun k ↦ ∑ i : Fin K, TestFunction.monoCLM ℝ (φ_i i k)
  refine ⟨φ, ?_, fun M hPM k x ↦ ?_⟩
  · have hu_sum : (∑ i : Fin K,
        TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ U i ≤ Ω) (u_i i)) = u := by
      apply Subtype.ext; apply TauCeti.W1p.ext_value; apply Lp.ext
      rw [show TauCeti.W1p.value
          ((∑ i : Fin K, TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ U i ≤ Ω) (u_i i) :
            TauCeti.W1p0 volume Ω 1) : TauCeti.W1p volume Ω 1) =
          ∑ i : Fin K, TauCeti.W1p.value
            (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ U i ≤ Ω) (u_i i)).1 by
        simp_rw [← TauCeti.W1p.valueL_apply, Submodule.coe_sum, map_sum]]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin K ↦
          TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ U i ≤ Ω) (u_i i)).1),
        ae_all_iff.mpr hext_i, ae_restrict_mem Ω.isOpen.measurableSet] with x hsum_fn hx_i hxΩ
      rw [hsum_fn, Finset.sum_apply, Finset.sum_congr rfl fun i _ ↦ hx_i i, ← Finset.sum_mul,
        hsum x (subset_closure hxΩ), one_mul]
    have hφ_sum : ∀ k, (⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩ : TauCeti.W1p0 volume Ω 1) =
        ∑ i : Fin K, TauCeti.W1p0.extendByZeroL (inf_le_left : Ω ⊓ U i ≤ Ω)
          ⟨TauCeti.W1p.ofTestFunctionₗ volume (Ω ⊓ U i) 1 (φ_i i k),
            TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ_i i k)⟩ := fun k ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦
        extendByZeroL_ofTestFunction (inf_le_left : Ω ⊓ U i ≤ Ω) (φ_i i k)]
      apply Subtype.ext; rw [Submodule.coe_sum]
      exact map_sum (TauCeti.W1p.ofTestFunctionₗ volume Ω 1) _ Finset.univ
    have hφ_mem : ∀ i k, MemDoublePhaseW (Ω ⊓ U i) p q a
        ⟨TauCeti.W1p.ofTestFunctionₗ volume (Ω ⊓ U i) 1 (φ_i i k),
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ_i i k)⟩ := fun i k ↦
      memDoublePhaseW_ofTestFunction hp0 hq0
        (ha_meas.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
        ⟨M_a, fun x hx ↦ by rw [abs_of_nonneg (ha.nonneg x hx.1)]; exact hMa x hx.1⟩ (φ_i i k)
    simp_rw [hφ_sum, ← hu_sum]
    exact TendstoInDoublePhaseW.finset_sum Finset.univ hp0 hpq ha.nonneg
      (fun i _ k ↦ (hφ_mem i k).extendByZeroL inf_le_left hp0 hq0)
      (fun i _ ↦ (hu_i_W i).extendByZeroL inf_le_left hp0 hq0)
      (fun i _ ↦ (hφ_i_conv i).extendByZeroL inf_le_left hp0 hpq ha.nonneg (hφ_mem i) (hu_i_W i))
  · have hcoe_sum : (φ k : F → ℝ) x = ∑ i : Fin K, (φ_i i k : F → ℝ) x := by
      have happ : (φ k : F → ℝ) x =
          ∑ i : Fin K, (TestFunction.monoCLM ℝ (φ_i i k) : 𝓓(Ω, ℝ)) x := by
        dsimp [φ]; induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
        | empty => rfl
        | @insert j t hjt ih => simp [Finset.sum_insert hjt, ih]
      rw [happ]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : Ω ⊓ U i ≤ Ω := inf_le_left
      rw [TestFunction.monoCLM_apply]; simp [hle]
    rw [hcoe_sum]
    exact ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hφ_i_bdd i hPM k x).trans_eq (by simp))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hP_nn hPM))

private lemma approx_of_starShaped_partition_bdd {Ω : Opens F}
    (hb : Bornology.IsBounded (Ω : Set F)) {K : ℕ} {U : Fin K → Opens F}
    {x₀ : Fin K → F} {R : Fin K → ℝ} {θ : Fin K → F → ℝ}
    (hstar : ∀ i, IsStarShapedBall ((Ω ⊓ U i : Opens F) : Set F) (x₀ i) (R i))
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i) ∧ Set.range (θ i) ⊆ Set.Icc 0 1 ∧
      HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ U i)
    (hsum : ∀ y ∈ closure (Ω : Set F), ∑ i, θ i y = 1)
    {p q κ M : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hκ : q - p ≤ κ)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha : IsZClassOn (Ω : Set F) κ a) {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u)
    (hM : 0 ≤ M) (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set F), |TauCeti.W1p.value u.1 x| ≤ M) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ),
      TendstoInDoublePhaseW Ω p q a
        (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u ∧
        ∀ k x, |(φ k : F → ℝ) x| ≤ max (K : ℝ) 1 * M := by
  obtain ⟨φ, hφ_lim, hφ_bdd⟩ := localize_and_assemble_partition hb hθ hsum hp hpq
    ((sub_nonneg.mpr hpq).trans hκ) ha_meas ha hu hM hu_bdd (· = M) (fun _ h ↦ h ▸ hM)
    fun i u_i hu_i_W hval_i ↦ by
      have hu_i_bdd : ∀ᵐ x ∂volume.restrict ((Ω ⊓ U i : Opens F) : Set F),
          |TauCeti.W1p.value u_i.1 x| ≤ M := by
        filter_upwards [hval_i, hu_bdd.filter_mono
          (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))] with x hvx hbx
        have hθ_01 := (hθ i).2.1 ⟨x, rfl⟩
        rw [hvx, abs_mul, abs_of_nonneg hθ_01.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hθ_01.2).trans hbx
      have hRi : 0 < R i := (isStarShapedBall_iff.mp (hstar i)).1
      have hres := tendstoInDoublePhaseW_shrinkingMollifyTestFunc_of_bdd
        (hb.subset Set.inter_subset_left) (hstar i) hp hpq hκ
        (ha_meas.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
        (ha.mono_set Set.inter_subset_left) hu_i_W hM hu_i_bdd
        (δ := fun k ↦ R i / ((k : ℝ) + 4)) (fun k ↦ by positivity)
        (fun k ↦ div_lt_self hRi (by linarith)) (tendsto_div_add_four_nhds_zero (R i))
      exact ⟨_, hres.1, fun _ hEq ↦ hEq ▸ hres.2⟩
  exact ⟨φ, hφ_lim, hφ_bdd rfl⟩

private lemma approx_of_starShaped_partition_holder {Ω : Opens F}
    (hb : Bornology.IsBounded (Ω : Set F)) {K : ℕ} {U : Fin K → Opens F}
    {x₀ : Fin K → F} {R : Fin K → ℝ} {θ : Fin K → F → ℝ}
    (hstar : ∀ i, IsStarShapedBall ((Ω ⊓ U i : Opens F) : Set F) (x₀ i) (R i))
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i) ∧ Set.range (θ i) ⊆ Set.Icc 0 1 ∧
      HasCompactSupport (θ i) ∧ tsupport (θ i) ⊆ U i)
    (hsum : ∀ y ∈ closure (Ω : Set F), ∑ i, θ i y = 1)
    {p q κ γ C_g : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hκ : (q - p) * (1 - γ) ≤ κ) (hCg : 0 ≤ C_g)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha : IsZClassOn (Ω : Set F) κ a) {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u)
    {g_cl : F → ℝ} (hg_cl_cont : ContinuousOn g_cl (closure (Ω : Set F)))
    (hu_ae_cl : TauCeti.W1p.value u.1 =ᵐ[volume.restrict (Ω : Set F)] g_cl)
    (hg_cl_H : ∀ x ∈ closure (Ω : Set F), ∀ y ∈ closure (Ω : Set F),
      |g_cl x - g_cl y| ≤ C_g * ‖x - y‖ ^ γ)
    (hg_cl_bd : ∀ x ∈ frontier (Ω : Set F), g_cl x = 0) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ),
      TendstoInDoublePhaseW Ω p q a
        (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u ∧
        ∀ ⦃M : ℝ⦄, 0 ≤ M → (∀ x ∈ (Ω : Set F), |g_cl x| ≤ M) →
          ∀ k x, |(φ k : F → ℝ) x| ≤ max (K : ℝ) 1 * M := by
  obtain ⟨D_Ω, hD_Ω⟩ := Metric.isBounded_iff.mp hb
  have hg_cl_bdd : ∃ B_g ≥ 0, ∀ x ∈ (Ω : Set F), |g_cl x| ≤ B_g := by
    rcases (Ω : Set F).eq_empty_or_nonempty with h_emp | ⟨y₀, hy₀⟩
    · exact ⟨0, le_rfl, fun _ hx ↦ False.elim (by simp [h_emp] at hx)⟩
    · refine ⟨|g_cl y₀| + C_g * (max D_Ω 0) ^ γ, by positivity, fun x hx ↦ ?_⟩
      have hd : ‖x - y₀‖ ≤ max D_Ω 0 := by
        rw [← dist_eq_norm]; exact (hD_Ω hx hy₀).trans (le_max_left D_Ω 0)
      linarith [abs_sub_abs_le_abs_sub (g_cl x) (g_cl y₀),
        hg_cl_H x (subset_closure hx) y₀ (subset_closure hy₀),
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hγ0.le) hCg]
  obtain ⟨B_g, hBg_nn, hBg⟩ := hg_cl_bdd
  have hu_bdd_ae : ∀ᵐ x ∂volume.restrict (Ω : Set F), |TauCeti.W1p.value u.1 x| ≤ B_g := by
    filter_upwards [hu_ae_cl, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx]; exact hBg x hxΩ
  obtain ⟨φ, hφ_lim, hφ_bdd⟩ := localize_and_assemble_partition hb hθ hsum hp hpq
    ((mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hγ1)).trans hκ) ha_meas ha hu hBg_nn hu_bdd_ae
    (fun M ↦ 0 ≤ M ∧ ∀ x ∈ (Ω : Set F), |g_cl x| ≤ M) (fun _ h ↦ h.1)
    fun i u_i hu_i_W hval_i ↦ by
      have hu_i_ae : TauCeti.W1p.value u_i.1 =ᵐ[volume.restrict ((Ω ⊓ U i : Opens F) : Set F)]
          fun x ↦ θ i x * g_cl x := by
        filter_upwards [hval_i, hu_ae_cl.filter_mono
          (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl))] with x hvx hgx
        rw [hvx, hgx]
      obtain ⟨C_i, hCi_nn, hind_H⟩ := exists_holder_indicator_mul_cutoff (V := U i) hD_Ω hγ0 hγ1
        hCg hBg_nn (hθ i).1 (hθ i).2.1 (hθ i).2.2.1 (hθ i).2.2.2 hg_cl_cont hBg hg_cl_H hg_cl_bd
      have hRi : 0 < R i := (isStarShapedBall_iff.mp (hstar i)).1
      have hres := tendstoInDoublePhaseW_shrinkingMollifyTestFunc_of_holder
        (hb.subset Set.inter_subset_left) (hstar i) hp hpq hγ0 hγ1 hκ
        (ha_meas.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
        (ha.mono_set Set.inter_subset_left) hu_i_W hu_i_ae hCi_nn hind_H
        (δ := fun k ↦ R i / ((k : ℝ) + 4)) (fun k ↦ by positivity)
        (fun k ↦ div_lt_self hRi (by linarith)) (tendsto_div_add_four_nhds_zero (R i))
      refine ⟨_, hres.1, fun M ⟨hM, hgM⟩ k x ↦ hres.2 hM (fun z hz ↦ ?_) k x⟩
      have hθ_z := (hθ i).2.1 ⟨z, rfl⟩
      rw [abs_mul, abs_of_nonneg hθ_z.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ_z.2).trans (hgM z hz.1)
  exact ⟨φ, hφ_lim, fun M hM hgM ↦ hφ_bdd ⟨hM, hgM⟩⟩

private lemma dense_testFunction_of_bdd_dense {Ω : Opens F}
    (hb : Bornology.IsBounded (Ω : Set F)) {p q κ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hκ : q - p ≤ κ)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha : IsZClassOn (Ω : Set F) κ a)
    (h_bdd : ∀ {w : TauCeti.W1p0 volume Ω 1} {M : ℝ}, MemDoublePhaseW Ω p q a w → 0 ≤ M →
      (∀ᵐ x ∂volume.restrict (Ω : Set F), |TauCeti.W1p.value w.1 x| ≤ M) →
      ∃ φ : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
        (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) w)
    {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  obtain ⟨M_a, _, hMa⟩ := ha.exists_bound_of_isBounded ((sub_nonneg.mpr hpq).trans hκ) hb
  let u_tr : ℕ → TauCeti.W1p0 volume Ω 1 := fun k ↦ truncW1p0 (Nat.cast_nonneg k) u
  have hutr_W : ∀ k, MemDoublePhaseW Ω p q a (u_tr k) :=
    fun k ↦ hu.truncW1p0 (Nat.cast_nonneg k) hp0 hq0
  obtain ⟨htr_L1, htr_mod⟩ := (tendstoInDoublePhaseW_iff_L1_and_modular hp0 hpq ha.nonneg
    hutr_W hu).mp (tendsto_truncW1p0_doublePhaseW hp0 hpq ha.nonneg hu)
  have hφ_mem : ∀ ψ : 𝓓(Ω, ℝ), MemDoublePhaseW Ω p q a
      ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 ψ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ := fun ψ ↦
    memDoublePhaseW_ofTestFunction hp0 hq0 ha_meas
      ⟨M_a, fun x hx ↦ by rw [abs_of_nonneg (ha.nonneg x hx)]; exact hMa x hx⟩ ψ
  have hdiag : ∀ k : ℕ, ∃ ψ : 𝓓(Ω, ℝ),
      ‖TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 1 ψ) -
        TauCeti.W1p.value (u_tr k).1‖ < 1 / ((k : ℝ) + 1) ∧
      ∫ x in (Ω : Set F), doublePhaseIntegrand p q a x
        ‖TauCeti.W1p.gradient ((⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 ψ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ - u_tr k :
          TauCeti.W1p0 volume Ω 1) : TauCeti.W1p volume Ω 1) x‖ <
          1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨φSeq, hφ_lim⟩ := h_bdd (hutr_W k) (Nat.cast_nonneg k) (by
      rw [coe_truncW1p0]
      exact (abs_value_truncW1p_le_ae (Nat.cast_nonneg k) u.1).mono fun _ h ↦ h.1)
    obtain ⟨hL1_m, hmod_m⟩ := (tendstoInDoublePhaseW_iff_L1_and_modular hp0 hpq ha.nonneg
      (fun m ↦ hφ_mem (φSeq m)) (hutr_W k)).mp hφ_lim
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨m, hm⟩ := eventually_atTop.mp <|
      ((tendsto_iff_norm_sub_tendsto_zero.mp hL1_m).eventually (Iio_mem_nhds hε)).and
        (hmod_m.eventually (Iio_mem_nhds hε))
    exact ⟨φSeq m, (hm m le_rfl).1, (hm m le_rfl).2⟩
  choose φ hφ_L1 hφ_mod using hdiag
  let wSeq : ℕ → TauCeti.W1p0 volume Ω 1 := fun k ↦
    ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
      TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩
  have hinv0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨φ, (tendstoInDoublePhaseW_iff_L1_and_modular hp0 hpq ha.nonneg
    (fun k ↦ hφ_mem (φ k)) hu).mpr ⟨?_, ?_⟩⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [add_zero] using hinv0.add (tendsto_iff_norm_sub_tendsto_zero.mp htr_L1))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (TauCeti.W1p.value (u_tr k).1) _).trans
      (add_le_add (hφ_L1 k).le le_rfl)
  · refine squeeze_zero
      (fun _ ↦ setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦
        doublePhaseIntegrand_nonneg (ha.nonneg x hx) (norm_nonneg _))
      (fun k ↦ ?_) (by simpa only [add_zero, mul_zero] using (hinv0.add htr_mod).const_mul (2 ^ q))
    rw [show wSeq k - u = (wSeq k - u_tr k) + (u_tr k - u) by abel]
    exact (integral_doublePhaseIntegrand_add_le hp0 hpq ha.nonneg
      ((hφ_mem (φ k)).sub hp0 hpq ha.nonneg (hutr_W k))
      ((hutr_W k).sub hp0 hpq ha.nonneg hu)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hφ_mod k).le le_rfl) (by positivity))

end PartitionOfUnityCore

/-! ### Supercritical Morrey regularity and absence of Lavrentiev's phenomenon -/

section MorreyCore

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private lemma eLpNorm_fderiv_shrinkingMollify_w1p0_le {B : Opens F} {R p : ℝ}
    (hbB : Bornology.IsBounded (B : Set F)) (hstarB : IsStarShapedBall (B : Set F) 0 R)
    (hR : 0 < R) (hp1 : 1 ≤ p) (hp_nn_pos : (0 : ℝ≥0) < p.toNNReal)
    {v : TauCeti.W1p0 volume B 1}
    (hgv_p_int : IntegrableOn (fun z ↦ ‖TauCeti.W1p.gradient v.1 z‖ ^ p) (B : Set F) volume)
    {δ : ℕ → ℝ} (hδ_pos : ∀ k, 0 < δ k) (hδ_R2 : ∀ k, δ k ≤ R / 2)
    (hδ_gt : Tendsto δ atTop (𝓝[>] 0)) :
    ∃ K₀ : ℕ, ∃ M_nn : ℝ≥0, ∀ k ≥ K₀,
      eLpNorm (fderiv ℝ (shrinkingMollify (B : Set F) 0 R (δ k) (TauCeti.W1p.value v.1)))
        (p.toNNReal : ℝ≥0∞) volume ≤ (M_nn : ℝ≥0∞) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hδ_lt : ∀ k, δ k < R := fun k ↦ by linarith [hδ_R2 k]
  have hv_int : IntegrableOn (TauCeti.W1p.value v.1) (B : Set F) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hgv_int : IntegrableOn (TauCeti.W1p.gradient v.1) (B : Set F) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  let wp : F → ℝ := fun z ↦ ‖TauCeti.W1p.gradient v.1 z‖ ^ p
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (((tendsto_shrinkingMollify_L1 (x₀ := (0 : F))
    B.isOpen.measurableSet hR hgv_p_int).comp hδ_gt).eventually (Iio_mem_nhds zero_lt_one))
  let M_int : ℝ := (2 : ℝ) ^ p * ((∫ z in (B : Set F), wp z) + 1)
  have hMint_nn : 0 ≤ M_int := mul_nonneg (by positivity)
    (add_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) zero_le_one)
  refine ⟨K₀, (M_int ^ (1 / p)).toNNReal, fun k hk ↦ ?_⟩
  have hψ_cd := contDiff_shrinkingMollify (x₀ := (0 : F)) B.isOpen.measurableSet hR
    (hδ_pos k) (hδ_lt k) hv_int
  rw [eLpNorm_nnreal_eq_lintegral hp_nn_pos.ne'
    ((hψ_cd.continuous_fderiv (by simp)).aestronglyMeasurable),
    Real.coe_toNNReal p hp0.le, ENNReal.ofNNReal_toNNReal]
  have hκ_pos : 0 < shrinkParam R (δ k) := by linarith [one_half_le_shrinkParam hR (hδ_R2 k)]
  have hκ_inv : (shrinkParam R (δ k))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hκ_pos (by norm_num)]
    simpa only [one_div] using one_half_le_shrinkParam hR (hδ_R2 k)
  have hSwp_int : Integrable (shrinkingMollify (B : Set F) 0 R (δ k) wp) volume :=
    (contDiff_shrinkingMollify B.isOpen.measurableSet hR (hδ_pos k) (hδ_lt k)
      hgv_p_int).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_shrinkingMollify hbB hR (hδ_pos k) (hδ_lt k))
  have hSwp_supp := tsupport_shrinkingMollify_subset (v := wp) hbB hstarB (hδ_pos k) (hδ_lt k)
  have hSwp_bound : ∫ x, shrinkingMollify (B : Set F) 0 R (δ k) wp x ≤
      (∫ z in (B : Set F), wp z) + 1 := by
    have heq_B : ∫ x, shrinkingMollify (B : Set F) 0 R (δ k) wp x =
        ∫ x in (B : Set F), shrinkingMollify (B : Set F) 0 R (δ k) wp x := by
      rw [← integral_indicator B.isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hxB : x ∈ (B : Set F)
      · simp [hxB]
      · simp [hxB, image_eq_zero_of_notMem_tsupport fun hs ↦ hxB (hSwp_supp hs)]
    rw [heq_B]
    have hk_diff : ∫ x in (B : Set F), ‖shrinkingMollify (B : Set F) 0 R (δ k) wp x - wp x‖ < 1 :=
      hK₀ k hk
    have hsub_le : (∫ x in (B : Set F), shrinkingMollify (B : Set F) 0 R (δ k) wp x) -
        ∫ x in (B : Set F), wp x ≤
        ∫ x in (B : Set F), ‖shrinkingMollify (B : Set F) 0 R (δ k) wp x - wp x‖ := by
      rw [← integral_sub hSwp_int.integrableOn hgv_p_int]
      exact (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _)
    linarith
  have hlint : ∫⁻ x,
      ‖fderiv ℝ (shrinkingMollify (B : Set F) 0 R (δ k) (TauCeti.W1p.value v.1)) x‖ₑ ^ p ≤
      ENNReal.ofReal M_int := by
    calc ∫⁻ x, ‖fderiv ℝ (shrinkingMollify (B : Set F) 0 R (δ k) (TauCeti.W1p.value v.1)) x‖ₑ ^ p
        ≤ ∫⁻ x, ENNReal.ofReal (2 ^ p * shrinkingMollify (B : Set F) 0 R (δ k) wp x) := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← TauCeti.norm_gradient_eq_norm_fderiv,
            gradient_shrinkingMollify_w1p0 hR (hδ_pos k) (hδ_lt k) v x,
            norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ_pos)]
          have hj := convex_comp_norm_shrinkingMollify_le (x₀ := (0 : F)) B.isOpen.measurableSet
            hR (hδ_pos k) (hδ_lt k) (convexOn_rpow hp1)
            (fun _ hs₁ _ _ hs ↦ Real.rpow_le_rpow hs₁ hs hp0.le)
            (Real.zero_rpow hp0.ne') hgv_int hgv_p_int x
          exact ((Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_right hκ_inv (norm_nonneg _)) hp0.le).trans_eq
            (Real.mul_rpow zero_le_two (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hj (by positivity))
      _ = ENNReal.ofReal (∫ x, 2 ^ p * shrinkingMollify (B : Set F) 0 R (δ k) wp x) :=
          (ofReal_integral_eq_lintegral_ofReal (hSwp_int.const_mul (2 ^ p))
            (Eventually.of_forall fun x ↦ mul_nonneg (by positivity)
              (shrinkingMollify_nonneg (hδ_pos k)
                (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) x))).symm
      _ ≤ ENNReal.ofReal M_int := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hSwp_bound (by positivity))
  exact (ENNReal.rpow_le_rpow hlint (one_div_nonneg.mpr hp0.le)).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg hMint_nn (one_div_nonneg.mpr hp0.le))

/-- **Morrey regularity for $W^{1,1}_0(\Omega)$ functions with $L^p(\Omega)$ gradient ($p > n$)**:
on any bounded open set $\Omega \subset F$, if $1 \le p$, $\dim_{\mathbb{R}} F < p$, and
$u \in W^{1,1}_0(\Omega)$ satisfies $\int_\Omega \|\nabla u\|^p < \infty$, then $u$ agrees a.e. on
$\Omega$ with a globally $(1 - \dim_{\mathbb{R}} F / p)$-Hölder continuous function on $F$. -/
theorem exists_holderWith_ae_eq_of_w1p0_integrableOn_rpow_gradient
    {Ω : Opens F} (hb : Bornology.IsBounded (Ω : Set F))
    {p : ℝ} (hp1 : 1 ≤ p) (hpn : (Module.finrank ℝ F : ℝ) < p) {u : TauCeti.W1p0 volume Ω 1}
    (hg_int : IntegrableOn
      (fun x ↦ ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 1) x‖ ^ p) (Ω : Set F) volume) :
    ∃ g : F → ℝ, ∃ C : ℝ≥0,
      HolderWith C (1 - (Module.finrank ℝ F : ℝ≥0) / p.toNNReal) g ∧
      TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1) =ᵐ[volume.restrict (Ω : Set F)] g := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  let p_nn : ℝ≥0 := p.toNNReal
  have hpn_nn : (Module.finrank ℝ F : ℝ≥0) < p_nn := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal p hp0.le, NNReal.coe_natCast]; exact hpn
  have hp_nn_pos : (0 : ℝ≥0) < p_nn := zero_le.trans_lt hpn_nn
  let α : ℝ≥0 := 1 - (Module.finrank ℝ F : ℝ≥0) / p_nn
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : F)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := by dsimp [R]; positivity
  let B : Opens F := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  have hΩB : Ω ≤ B := fun _ hx ↦ Metric.ball_subset_ball (le_max_left R₀ 1) (hR₀ hx)
  have hbB : Bornology.IsBounded (B : Set F) := Metric.isBounded_ball
  have hstarB : IsStarShapedBall (B : Set F) 0 R := isStarShapedBall_ball hR
  let v : TauCeti.W1p0 volume B 1 := TauCeti.W1p0.extendByZeroL hΩB u
  have hv_int : IntegrableOn (TauCeti.W1p.value v.1) (B : Set F) volume :=
    memLp_one_iff_integrable.mp (Lp.memLp _)
  have hgv_p_int : IntegrableOn (fun x ↦ ‖TauCeti.W1p.gradient v.1 x‖ ^ p) (B : Set F) volume := by
    rw [TauCeti.W1p0.gradient_extendByZeroL]
    refine (((integrable_indicator_iff Ω.isOpen.measurableSet).mpr hg_int).integrableOn).congr ?_
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hΩB) (TauCeti.W1p.gradient u.1)] with x hx
    rw [hx]; by_cases hxΩ : x ∈ (Ω : Set F) <;> simp [hxΩ, Real.zero_rpow hp0.ne']
  let δ : ℕ → ℝ := fun k ↦ R / ((k : ℝ) + 4)
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hδ_R2 : ∀ k, δ k ≤ R / 2 := fun k ↦ by
    dsimp [δ]; exact div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
  have hδ_lt : ∀ k, δ k < R := fun k ↦ by linarith [hδ_R2 k]
  have hδ_gt : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_div_add_four_nhds_zero R) (Eventually.of_forall hδ_pos)
  obtain ⟨K₀, M_nn, heLp_le⟩ := eLpNorm_fderiv_shrinkingMollify_w1p0_le hbB hstarB hR hp1 hp_nn_pos
    hgv_p_int hδ_pos hδ_R2 hδ_gt
  let ψ : ℕ → F → ℝ := fun k ↦ shrinkingMollify (B : Set F) 0 R (δ k) (TauCeti.W1p.value v.1)
  let C_mor : ℝ≥0 := Real.toNNReal (2 ^ (Module.finrank ℝ F + 1) /
    (Module.finrank ℝ F * volume.real (Metric.ball (0 : F) 1)) *
    (Module.finrank ℝ F * volume.real (Metric.ball (0 : F) 1) * (p_nn - 1) /
      (p_nn - Module.finrank ℝ F)) ^ (1 - 1 / (p_nn : ℝ)) *
    2 ^ (1 - Module.finrank ℝ F / (p_nn : ℝ)))
  let C_unif : ℝ≥0 := C_mor * M_nn
  have hψ_holder : ∀ k : ℕ, HolderWith C_unif α (ψ (k + K₀)) := fun k ↦ by
    have hk_le := heLp_le (k + K₀) (Nat.le_add_left K₀ k)
    have hfin : eLpNorm (fderiv ℝ (ψ (k + K₀))) (p_nn : ℝ≥0∞) volume ≠ (⊤ : ℝ≥0∞) :=
      (hk_le.trans_lt ENNReal.coe_lt_top).ne
    have hcd : ContDiff ℝ 1 (ψ (k + K₀)) :=
      (contDiff_shrinkingMollify (x₀ := (0 : F)) B.isOpen.measurableSet hR
        (hδ_pos (k + K₀)) (hδ_lt (k + K₀)) hv_int).of_le (by simp)
    have hH := TauCeti.holderWith_of_contDiff_of_finrank_lt (μ := volume) hcd hpn_nn hfin
    exact fun x y ↦ (hH x y).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_left
        ((ENNReal.toNNReal_mono ENNReal.coe_ne_top hk_le).trans_eq (ENNReal.toNNReal_coe M_nn))
        (by positivity))) (by positivity))
  obtain ⟨ns, _, hns_ae_B⟩ := ((tendstoInMeasure_shrinkingMollify (x₀ := (0 : F))
    B.isOpen.measurableSet hR hv_int).comp
      (hδ_gt.comp (tendsto_add_atTop_nat K₀))).exists_seq_tendsto_ae
  let w₀ : F → ℝ := (B : Set F).indicator (TauCeti.W1p.value v.1)
  have hA : ∀ᵐ x ∂volume, Tendsto (fun j ↦ ψ (ns j + K₀) x) atTop (𝓝 (w₀ x)) := by
    filter_upwards [(ae_restrict_iff' B.isOpen.measurableSet).mp hns_ae_B] with x hx
    by_cases hxB : x ∈ (B : Set F)
    · rw [show w₀ x = TauCeti.W1p.value v.1 x from indicator_of_mem hxB _]; exact hx hxB
    · have h0 : ∀ j, ψ (ns j + K₀) x = 0 := fun j ↦ image_eq_zero_of_notMem_tsupport fun hs ↦
        hxB (tsupport_shrinkingMollify_subset hbB hstarB (hδ_pos _) (hδ_lt _) hs)
      simp [w₀, hxB, h0]
  let A : Set F := {x | Tendsto (fun j ↦ ψ (ns j + K₀) x) atTop (𝓝 (w₀ x))}
  have hw₀_H : HolderOnWith C_unif α w₀ A := fun x hx y hy ↦
    le_of_tendsto_of_tendsto' (hx.edist hy) tendsto_const_nhds fun j ↦ hψ_holder (ns j) x y
  obtain ⟨g, hg_H, hg_A⟩ := hw₀_H.extend_of_dense (volume.dense_of_ae hA)
  have hv_ae_Ω : (TauCeti.W1p.value u.1 : F → ℝ) =ᵐ[volume.restrict (Ω : Set F)]
      TauCeti.W1p.value v.1 := by
    rw [TauCeti.W1p0.value_extendByZeroL]
    exact (TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hΩB) (TauCeti.W1p.value u.1)).symm
  refine ⟨g, C_unif, hg_H, hv_ae_Ω.trans ?_⟩
  filter_upwards [(hA.mono fun x hx ↦ hg_A hx).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem Ω.isOpen.measurableSet] with x hwg hxΩ
  rw [← hwg]; exact (indicator_of_mem (hΩB hxΩ) _).symm

private lemma lavrentiev_general_of_subset_dense_zClass
    {Ω : Opens F} (hb : Bornology.IsBounded (Ω : Set F)) {S : Set (TauCeti.W1p0 volume Ω 1)}
    {p q κ ν L : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hκ_nn : 0 ≤ κ) (hν : 0 < ν) (hL : 0 < L)
    {a Λ : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha : IsZClassOn (Ω : Set F) κ a) (hΛ_int : IntegrableOn Λ (Ω : Set F) volume)
    {G : F → ℝ → F → ℝ}
    (hG_meas : ∀ z ξ, AEStronglyMeasurable (fun x ↦ G x z ξ) (volume.restrict (Ω : Set F)))
    (hG_cont : ∀ᵐ x ∂volume.restrict (Ω : Set F), Continuous (fun r : ℝ × F ↦ G x r.1 r.2))
    (hG_sandwich : ∀ x ∈ (Ω : Set F), ∀ z ξ,
      ν * doublePhaseIntegrand p q a x ‖ξ‖ ≤ G x z ξ ∧
        G x z ξ ≤ L * (doublePhaseIntegrand p q a x ‖ξ‖ + Λ x))
    {u₀ : TauCeti.W1p volume Ω 1} (hu₀ : IntegrableOn
      (fun x ↦ G x (TauCeti.W1p.value u₀ x) (TauCeti.W1p.gradient u₀ x)) (Ω : Set F) volume)
    (h_test : (∃ C, ∀ x ∈ (Ω : Set F), |a x| ≤ C) → ∀ φ : 𝓓(Ω, ℝ),
      (⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : TauCeti.W1p0 volume Ω 1) ∈ S)
    (hS_sub : ∀ u ∈ S, MemDoublePhaseW Ω p q a u)
    (hdense : ∀ u ∈ S, ∃ φSeq : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φSeq k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φSeq k)⟩) u) :
    (⨅ u : S, ∫ x in (Ω : Set F),
        G x (TauCeti.W1p.value (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)
          (TauCeti.W1p.gradient (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)) =
      ⨅ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set F),
        G x (TauCeti.W1p.value (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x)
          (TauCeti.W1p.gradient (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M_a, _, hMa⟩ := ha.exists_bound_of_isBounded hκ_nn hb
  exact lavrentiev_eq_of_dense_testFunction_general (S := S)
    hp hpq hν hL ha_meas ha.nonneg hΛ_int hG_meas hG_cont hG_sandwich hu₀
    (h_test ⟨M_a, fun x hx ↦ by rw [abs_of_nonneg (ha.nonneg x hx)]; exact hMa x hx⟩)
    hS_sub hdense

private lemma lavrentiev_energy_of_subset_dense_zClass
    {Ω : Opens F} (hb : Bornology.IsBounded (Ω : Set F)) {S : Set (TauCeti.W1p0 volume Ω 1)}
    {p q κ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hκ_nn : 0 ≤ κ)
    {a : F → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set F)))
    (ha : IsZClassOn (Ω : Set F) κ a)
    {u₀ : TauCeti.W1p volume Ω 1} (hu₀ : IntegrableOn
      (fun x ↦ doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u₀ x‖) (Ω : Set F) volume)
    (h_test : (∃ C, ∀ x ∈ (Ω : Set F), |a x| ≤ C) → ∀ φ : 𝓓(Ω, ℝ),
      (⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ,
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : TauCeti.W1p0 volume Ω 1) ∈ S)
    (hS_sub : ∀ u ∈ S, MemDoublePhaseW Ω p q a u)
    (hdense : ∀ u ∈ S, ∃ φSeq : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φSeq k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φSeq k)⟩) u) :
    (⨅ u : S, doublePhaseEnergy Ω p q a (u₀ + (u.1 : TauCeti.W1p volume Ω 1))) =
      ⨅ φ : 𝓓(Ω, ℝ), doublePhaseEnergy Ω p q a
        (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set F)) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M_a, _, hMa⟩ := ha.exists_bound_of_isBounded hκ_nn hb
  exact lavrentiev_eq_of_dense_testFunction_energy (S := S) hp hpq ha_meas ha.nonneg hu₀
    (h_test ⟨M_a, fun x hx ↦ by rw [abs_of_nonneg (ha.nonneg x hx)]; exact hMa x hx⟩)
    hS_sub hdense

end MorreyCore

section LipschitzDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {L_lip : ℝ≥0}

/-- **Smooth density for bounded functions in $W(\Omega)$ on a bounded Lipschitz domain**: if
$\Omega$ is a bounded Lipschitz domain, there exists $c > 0$ depending only on $\Omega$ such that
whenever $1 \le p \le q$, $q - p \le \kappa$, $a \in Z^\kappa(\Omega)$ is a.e. strongly measurable
on $\Omega$, and $u \in W(\Omega)$ satisfies $|u| \le M$ a.e. on $\Omega$ ($M \ge 0$), there exists
$\varphi_k \in C_c^\infty(\Omega)$ converging to $u$ in $W(\Omega)$ with $|\varphi_k| \le c M$. -/
theorem exists_testFunction_tendstoInDoublePhaseW_of_bdd
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_lip)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ c > 0, ∀ {p q κ M : ℝ}, 1 ≤ p → p ≤ q → q - p ≤ κ →
      ∀ {a : WithLp 2 (ℝ × E) → ℝ},
        AEStronglyMeasurable a (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →
        IsZClassOn (Ω : Set (WithLp 2 (ℝ × E))) κ a →
        ∀ {u : TauCeti.W1p0 volume Ω 1}, MemDoublePhaseW Ω p q a u → 0 ≤ M →
          (∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
            |TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1) x| ≤ M) →
          ∃ φ : ℕ → 𝓓(Ω, ℝ),
            TendstoInDoublePhaseW Ω p q a
              (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
                TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u ∧
              ∀ k x, |(φ k : WithLp 2 (ℝ × E) → ℝ) x| ≤ c * M := by
  obtain ⟨K, U, x₀, R, θ, hstar, hθ, hsum⟩ :=
    exists_starShaped_partitionOfUnity_of_isLipschitzDomainWith hΩ hb
  refine ⟨max (K : ℝ) 1, by positivity, ?_⟩
  intro p q κ M hp hpq hκ a ha_meas ha u hu hM hu_bdd
  exact approx_of_starShaped_partition_bdd hb hstar hθ hsum hp hpq hκ ha_meas ha hu hM hu_bdd

/-- **Sequential density of $C_c^\infty(\Omega)$ in $W(\Omega)$ on bounded Lipschitz domains**: if
$\Omega$ is a bounded Lipschitz domain, $1 \le p \le q$, $q - p \le \kappa$, and
$a \in Z^\kappa(\Omega)$ is a.e. strongly measurable on $\Omega$, then every $u \in W(\Omega)$ is
the limit in `TendstoInDoublePhaseW` of a sequence of test functions in $C_c^\infty(\Omega)$. -/
theorem exists_testFunction_tendstoInDoublePhaseW
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_lip)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p q κ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hκ : q - p ≤ κ) {a : WithLp 2 (ℝ × E) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (ha : IsZClassOn (Ω : Set (WithLp 2 (ℝ × E))) κ a)
    {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u := by
  obtain ⟨_, _, h_bdd⟩ := exists_testFunction_tendstoInDoublePhaseW_of_bdd hΩ hb
  exact dense_testFunction_of_bdd_dense hb hp hpq hκ ha_meas ha
    (fun hw hM hw_bdd ↦ let ⟨φ, hφ, _⟩ := h_bdd hp hpq hκ ha_meas ha hw hM hw_bdd; ⟨φ, hφ⟩) hu

/-- **Sequential density of $C_c^\infty(\Omega)$ in $W(\Omega) \cap C^{0,\gamma}(\Omega)$ on
bounded Lipschitz domains**: if $\Omega$ is a bounded Lipschitz domain, there exists $c > 0$
depending only on $\Omega$ such that whenever $1 \le p \le q$, $0 < \gamma \le 1$,
$(q - p)(1 - \gamma) \le \kappa$, $a \in Z^\kappa(\Omega)$ is a.e. strongly measurable on $\Omega$,
and $u \in W(\Omega)$ agrees a.e. on $\Omega$ with a $\gamma$-Hölder function $g$ on $\Omega$,
there exists $\varphi_k \in C_c^\infty(\Omega)$ converging to $u$ in $W(\Omega)$ and satisfying
$|\varphi_k(x)| \le c M$ for any uniform bound $|g| \le M$ on $\Omega$. -/
theorem exists_testFunction_tendstoInDoublePhaseW_of_holderOn
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_lip)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ c > 0, ∀ {p q κ γ C_g : ℝ}, 1 ≤ p → p ≤ q → 0 < γ → γ ≤ 1 →
      (q - p) * (1 - γ) ≤ κ → 0 ≤ C_g →
      ∀ {a : WithLp 2 (ℝ × E) → ℝ},
        AEStronglyMeasurable a (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) →
        IsZClassOn (Ω : Set (WithLp 2 (ℝ × E))) κ a →
        ∀ {u : TauCeti.W1p0 volume Ω 1} {g : WithLp 2 (ℝ × E) → ℝ},
          MemDoublePhaseW Ω p q a u →
          TauCeti.W1p.value (u : TauCeti.W1p volume Ω 1)
            =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] g →
          (∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), ∀ y ∈ (Ω : Set (WithLp 2 (ℝ × E))),
            |g x - g y| ≤ C_g * ‖x - y‖ ^ γ) →
          ∃ φ : ℕ → 𝓓(Ω, ℝ),
            TendstoInDoublePhaseW Ω p q a
              (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
                TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u ∧
              ∀ ⦃M : ℝ⦄, 0 ≤ M → (∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), |g x| ≤ M) →
                ∀ k x, |(φ k : WithLp 2 (ℝ × E) → ℝ) x| ≤ c * M := by
  obtain ⟨K, U, x₀, R, θ, hstar, hθ, hsum⟩ :=
    exists_starShaped_partitionOfUnity_of_isLipschitzDomainWith hΩ hb
  refine ⟨max (K : ℝ) 1, by positivity, ?_⟩
  intro p q κ γ C_g hp hpq hγ0 hγ1 hκ hCg a ha_meas ha u g hu hu_ae hg_H
  obtain ⟨g_cl, hg_cl_cont, hg_eq_cl, hg_cl_H⟩ := extend_holderOn_to_closure hγ0 hCg hg_H
  have hu_ae_cl : TauCeti.W1p.value u.1
      =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] g_cl := by
    filter_upwards [hu_ae, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    exact hx.trans (hg_eq_cl hxΩ)
  have hg_cl_bd : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), g_cl x = 0 :=
    continuousOn_closure_eq_zero_frontier_of_mem_w1p0 ENNReal.one_ne_top hΩ hb hg_cl_cont hu_ae_cl
  obtain ⟨φ, hφ_lim, hφ_bdd⟩ := approx_of_starShaped_partition_holder hb hstar hθ hsum
    hp hpq hγ0 hγ1 hκ hCg ha_meas ha hu hg_cl_cont hu_ae_cl hg_cl_H hg_cl_bd
  exact ⟨φ, hφ_lim, fun M hM hgM ↦ hφ_bdd hM fun x hx ↦ hg_eq_cl hx ▸ hgM x hx⟩

private lemma exists_testFunction_tendstoInDoublePhaseWHolder
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_lip)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p q κ γ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hκ : (q - p) * (1 - γ) ≤ κ) {a : WithLp 2 (ℝ × E) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (ha : IsZClassOn (Ω : Set (WithLp 2 (ℝ × E))) κ a)
    {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseWHolder Ω p q a γ u) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u := by
  obtain ⟨_, _, h_holder_approx⟩ := exists_testFunction_tendstoInDoublePhaseW_of_holderOn hΩ hb
  obtain ⟨huW, g, ⟨C_g, hCg, hg_H⟩, hu_ae⟩ :=
    (memDoublePhaseWHolder_iff_exists_abs_sub_le hγ0.le u).mp hu
  obtain ⟨φ, hφ_lim, -⟩ := h_holder_approx hp hpq hγ0 hγ1 hκ hCg ha_meas ha huW hu_ae hg_H
  exact ⟨φ, hφ_lim⟩

/-- **Morrey-enhanced smooth density in $W(\Omega)$ on bounded Lipschitz domains**: if $\Omega$ is a
bounded Lipschitz domain in dimension $n = \dim_{\mathbb{R}}(\mathbb{R} \times E)$,
$1 \le p \le q \le p + \kappa \max(p / n, 1)$, and $a \in Z^\kappa(\Omega)$ is a.e. strongly
measurable on $\Omega$, then every $u \in W(\Omega)$ is the limit in `TendstoInDoublePhaseW` of a
sequence of test functions in $C_c^\infty(\Omega)$. -/
theorem exists_testFunction_tendstoInDoublePhaseW_morrey
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_lip)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {p q κ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hκ : q ≤ p + κ * max (p / (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ)) 1)
    {a : WithLp 2 (ℝ × E) → ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (ha : IsZClassOn (Ω : Set (WithLp 2 (ℝ × E))) κ a)
    {u : TauCeti.W1p0 volume Ω 1} (hu : MemDoublePhaseW Ω p q a u) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), TendstoInDoublePhaseW Ω p q a
      (fun k ↦ ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 1 (φ k),
        TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ k)⟩) u := by
  let n : ℕ := Module.finrank ℝ (WithLp 2 (ℝ × E))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℝ)
  rcases le_or_gt p (n : ℝ) with hpn_le | hpn_gt
  · rw [max_eq_right ((div_le_one hn_pos).mpr hpn_le), mul_one] at hκ
    exact exists_testFunction_tendstoInDoublePhaseW hΩ hb hp hpq (by linarith) ha_meas ha hu
  · have hp_pos : 0 < p := hn_pos.trans hpn_gt
    rw [max_eq_left ((one_lt_div hn_pos).mpr hpn_gt).le] at hκ
    obtain ⟨g, C_u, hg_H, hu_ae⟩ := exists_holderWith_ae_eq_of_w1p0_integrableOn_rpow_gradient
      hb hp hpn_gt (integrableOn_rpow_norm_gradient_of_memDoublePhaseW hu ha.nonneg)
    let γ : ℝ := 1 - (n : ℝ) / p
    have hγ0 : 0 < γ := sub_pos.mpr ((div_lt_one hp_pos).mpr hpn_gt)
    have hγ1 : γ ≤ 1 := sub_le_self 1 (div_nonneg hn_pos.le hp_pos.le)
    have hκ_γ : (q - p) * (1 - γ) ≤ κ := by
      rw [show 1 - γ = (n : ℝ) / p by dsimp [γ]; ring]
      exact (mul_le_mul_of_nonneg_right (by linarith : q - p ≤ κ * (p / (n : ℝ)))
        (div_nonneg hn_pos.le hp_pos.le)).trans_eq (by field_simp [hp_pos.ne', hn_pos.ne'])
    have hα_eq : (((1 - (n : ℝ≥0) / p.toNNReal : ℝ≥0)) : ℝ) = γ := by
      have hpn_nn : (n : ℝ≥0) < p.toNNReal := by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal p hp_pos.le, NNReal.coe_natCast]; exact hpn_gt
      rw [NNReal.coe_sub ((div_le_one (zero_le.trans_lt hpn_nn)).mpr hpn_nn.le),
        NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast, Real.coe_toNNReal p hp_pos.le]
    obtain ⟨_, _, h_holder_approx⟩ := exists_testFunction_tendstoInDoublePhaseW_of_holderOn hΩ hb
    obtain ⟨φ, hφ_lim, -⟩ := h_holder_approx hp hpq hγ0 hγ1 hκ_γ C_u.coe_nonneg ha_meas ha hu hu_ae
      fun x _ y _ ↦ by
        have hd := (hg_H.holderOnWith Set.univ).dist_le (Set.mem_univ x) (Set.mem_univ y)
        rwa [Real.dist_eq, dist_eq_norm, hα_eq] at hd
    exact ⟨φ, hφ_lim⟩

section LavrentievGeneral

variable (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_lip)
  (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  {p q κ ν L : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (hν : 0 < ν) (hL : 0 < L)
  {a Λ : WithLp 2 (ℝ × E) → ℝ}
  (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (ha : IsZClassOn (Ω : Set (WithLp 2 (ℝ × E))) κ a)
  (hΛ_int : IntegrableOn Λ (Ω : Set (WithLp 2 (ℝ × E))) volume)
  {G : WithLp 2 (ℝ × E) → ℝ → WithLp 2 (ℝ × E) → ℝ}
  (hG_meas : ∀ z ξ, AEStronglyMeasurable (fun x ↦ G x z ξ)
    (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (hG_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (WithLp 2 (ℝ × E))),
    Continuous (fun r : ℝ × WithLp 2 (ℝ × E) ↦ G x r.1 r.2))
  (hG_sandwich : ∀ x ∈ (Ω : Set (WithLp 2 (ℝ × E))), ∀ z ξ,
    ν * doublePhaseIntegrand p q a x ‖ξ‖ ≤ G x z ξ ∧
      G x z ξ ≤ L * (doublePhaseIntegrand p q a x ‖ξ‖ + Λ x))
  {u₀ : TauCeti.W1p volume Ω 1}
  (hu₀ : IntegrableOn (fun x ↦ G x (TauCeti.W1p.value u₀ x) (TauCeti.W1p.gradient u₀ x))
    (Ω : Set (WithLp 2 (ℝ × E))) volume)

include hΩ hb hp hpq hν hL ha_meas ha hΛ_int hG_meas hG_cont hG_sandwich hu₀

/-- **Absence of Lavrentiev's phenomenon for general Carathéodory functionals on $W(\Omega)$**: if
$\Omega$ is a bounded Lipschitz domain, $1 \le p \le q$, $q - p \le \kappa$, and
$a \in Z^\kappa(\Omega)$ is a.e. strongly measurable on $\Omega$, then for any double-phase
Carathéodory integrand $G$ and $u_0$ with $\mathcal{G}[u_0] < \infty$, the infima over
$u_0 + W(\Omega)$ and $u_0 + C_c^\infty(\Omega)$ coincide. -/
theorem lavrentiev_general_of_zClass (hκ : q - p ≤ κ) :
    (⨅ u : DoublePhaseW Ω p q a, ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        G x (TauCeti.W1p.value (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)
          (TauCeti.W1p.gradient (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)) =
      ⨅ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        G x (TauCeti.W1p.value (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x)
          (TauCeti.W1p.gradient (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x) :=
  lavrentiev_general_of_subset_dense_zClass (S := {u | MemDoublePhaseW Ω p q a u})
    hb hp hpq ((sub_nonneg.mpr hpq).trans hκ) hν hL ha_meas ha hΛ_int hG_meas hG_cont
    hG_sandwich hu₀
    (fun hbdd φ ↦ memDoublePhaseW_ofTestFunction (zero_lt_one.trans_le hp)
      ((zero_lt_one.trans_le hp).trans_le hpq) ha_meas hbdd φ)
    (fun _ hu ↦ hu)
    (fun _ hu ↦ exists_testFunction_tendstoInDoublePhaseW hΩ hb hp hpq hκ ha_meas ha hu)

/-- **Absence of Lavrentiev's phenomenon for general Carathéodory functionals on
$W(\Omega) \cap C^{0,\gamma}(\Omega)$**: if $\Omega$ is a bounded Lipschitz domain, $1 \le p \le q$,
$0 < \gamma \le 1$, $(q - p)(1 - \gamma) \le \kappa$, and $a \in Z^\kappa(\Omega)$ is a.e. strongly
measurable on $\Omega$, then the variational infima over
$u_0 + (W(\Omega) \cap C^{0,\gamma}(\Omega))$ and $u_0 + C_c^\infty(\Omega)$ coincide. -/
theorem lavrentiev_general_holder_of_zClass {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hκ : (q - p) * (1 - γ) ≤ κ) :
    (⨅ u : DoublePhaseWHolder Ω p q a γ, ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        G x (TauCeti.W1p.value (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)
          (TauCeti.W1p.gradient (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)) =
      ⨅ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        G x (TauCeti.W1p.value (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x)
          (TauCeti.W1p.gradient (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x) :=
  lavrentiev_general_of_subset_dense_zClass (S := {u | MemDoublePhaseWHolder Ω p q a γ u})
    hb hp hpq ((mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hγ1)).trans hκ) hν hL
    ha_meas ha hΛ_int hG_meas hG_cont hG_sandwich hu₀
    (fun hbdd φ ↦ (memDoublePhaseWHolder_iff ..).mpr
      ⟨memDoublePhaseW_ofTestFunction (zero_lt_one.trans_le hp)
        ((zero_lt_one.trans_le hp).trans_le hpq) ha_meas hbdd φ,
        exists_holderOnWith_testFunction hγ1 φ⟩)
    (fun _ hu ↦ ((memDoublePhaseWHolder_iff ..).mp hu).1)
    (fun _ hu ↦ exists_testFunction_tendstoInDoublePhaseWHolder hΩ hb hp hpq hγ0 hγ1 hκ
      ha_meas ha hu)

/-- **Morrey-enhanced absence of Lavrentiev's phenomenon for general Carathéodory functionals**: if
$\Omega$ is a bounded Lipschitz domain in dimension $n = \dim_{\mathbb{R}}(\mathbb{R} \times E)$,
$1 \le p \le q \le p + \kappa \max(p / n, 1)$, and $a \in Z^\kappa(\Omega)$ is a.e. strongly
measurable on $\Omega$, then for any double-phase Carathéodory integrand $G$ with
$\mathcal{G}[u_0] < \infty$, the infima over $u_0 + W(\Omega)$ and $u_0 + C_c^\infty(\Omega)$
coincide. -/
theorem lavrentiev_morrey_general_of_zClass
    (hκ : q ≤ p + κ * max (p / (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ)) 1) :
    (⨅ u : DoublePhaseW Ω p q a, ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        G x (TauCeti.W1p.value (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)
          (TauCeti.W1p.gradient (u₀ + (u.1 : TauCeti.W1p volume Ω 1)) x)) =
      ⨅ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        G x (TauCeti.W1p.value (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x)
          (TauCeti.W1p.gradient (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) x) :=
  lavrentiev_general_of_subset_dense_zClass (S := {u | MemDoublePhaseW Ω p q a u})
    hb hp hpq (nonneg_of_le_add_mul_max_one hpq hκ) hν hL ha_meas ha hΛ_int hG_meas hG_cont
    hG_sandwich hu₀
    (fun hbdd φ ↦ memDoublePhaseW_ofTestFunction (zero_lt_one.trans_le hp)
      ((zero_lt_one.trans_le hp).trans_le hpq) ha_meas hbdd φ)
    (fun _ hu ↦ hu)
    (fun _ hu ↦ exists_testFunction_tendstoInDoublePhaseW_morrey hΩ hb hp hpq hκ ha_meas ha hu)

end LavrentievGeneral

section LavrentievModel

variable (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L_lip)
  (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
  {p q κ : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) {a : WithLp 2 (ℝ × E) → ℝ}
  (ha_meas : AEStronglyMeasurable a (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
  (ha : IsZClassOn (Ω : Set (WithLp 2 (ℝ × E))) κ a)
  {u₀ : TauCeti.W1p volume Ω 1}
  (hu₀ : IntegrableOn (fun x ↦ doublePhaseIntegrand p q a x ‖TauCeti.W1p.gradient u₀ x‖)
    (Ω : Set (WithLp 2 (ℝ × E))) volume)

include hΩ hb hp hpq ha_meas ha hu₀

/-- **Absence of Lavrentiev's phenomenon for the double-phase Dirichlet energy on $W(\Omega)$**: if
$\Omega$ is a bounded Lipschitz domain, $1 \le p \le q$, $q - p \le \kappa$, and
$a \in Z^\kappa(\Omega)$ is a.e. strongly measurable on $\Omega$, then for
$\mathcal{F}[u_0] < \infty$, $\inf_{u \in W(\Omega)} \mathcal{F}[u_0 + u] =
\inf_{\varphi \in C_c^\infty(\Omega)} \mathcal{F}[u_0 + \varphi]$. -/
theorem lavrentiev_model_of_zClass (hκ : q - p ≤ κ) :
    (⨅ u : DoublePhaseW Ω p q a,
        doublePhaseEnergy Ω p q a (u₀ + (u.1 : TauCeti.W1p volume Ω 1))) =
      ⨅ φ : 𝓓(Ω, ℝ),
        doublePhaseEnergy Ω p q a (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) :=
  lavrentiev_energy_of_subset_dense_zClass (S := {u | MemDoublePhaseW Ω p q a u})
    hb hp hpq ((sub_nonneg.mpr hpq).trans hκ) ha_meas ha hu₀
    (fun hbdd φ ↦ memDoublePhaseW_ofTestFunction (zero_lt_one.trans_le hp)
      ((zero_lt_one.trans_le hp).trans_le hpq) ha_meas hbdd φ)
    (fun _ hu ↦ hu)
    (fun _ hu ↦ exists_testFunction_tendstoInDoublePhaseW hΩ hb hp hpq hκ ha_meas ha hu)

/-- **Absence of Lavrentiev's phenomenon for the double-phase Dirichlet energy on
$W(\Omega) \cap C^{0,\gamma}(\Omega)$**: if $\Omega$ is a bounded Lipschitz domain, $1 \le p \le q$,
$0 < \gamma \le 1$, $(q - p)(1 - \gamma) \le \kappa$, and $a \in Z^\kappa(\Omega)$ is a.e. strongly
measurable on $\Omega$, then for $\mathcal{F}[u_0] < \infty$,
$\inf_{u \in W(\Omega) \cap C^{0,\gamma}(\Omega)} \mathcal{F}[u_0 + u] =
\inf_{\varphi \in C_c^\infty(\Omega)} \mathcal{F}[u_0 + \varphi]$. -/
theorem lavrentiev_model_holder_of_zClass {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hκ : (q - p) * (1 - γ) ≤ κ) :
    (⨅ u : DoublePhaseWHolder Ω p q a γ,
        doublePhaseEnergy Ω p q a (u₀ + (u.1 : TauCeti.W1p volume Ω 1))) =
      ⨅ φ : 𝓓(Ω, ℝ),
        doublePhaseEnergy Ω p q a (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) :=
  lavrentiev_energy_of_subset_dense_zClass (S := {u | MemDoublePhaseWHolder Ω p q a γ u})
    hb hp hpq ((mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hγ1)).trans hκ) ha_meas ha hu₀
    (fun hbdd φ ↦ (memDoublePhaseWHolder_iff ..).mpr
      ⟨memDoublePhaseW_ofTestFunction (zero_lt_one.trans_le hp)
        ((zero_lt_one.trans_le hp).trans_le hpq) ha_meas hbdd φ,
        exists_holderOnWith_testFunction hγ1 φ⟩)
    (fun _ hu ↦ ((memDoublePhaseWHolder_iff ..).mp hu).1)
    (fun _ hu ↦ exists_testFunction_tendstoInDoublePhaseWHolder hΩ hb hp hpq hγ0 hγ1 hκ
      ha_meas ha hu)

/-- **Morrey-enhanced absence of Lavrentiev's phenomenon for the double-phase Dirichlet energy**: if
$\Omega$ is a bounded Lipschitz domain in dimension $n = \dim_{\mathbb{R}}(\mathbb{R} \times E)$,
$1 \le p \le q \le p + \kappa \max(p / n, 1)$, and $a \in Z^\kappa(\Omega)$ is a.e. strongly
measurable on $\Omega$, then for $\mathcal{F}[u_0] < \infty$,
$\inf_{u \in W(\Omega)} \mathcal{F}[u_0 + u] =
\inf_{\varphi \in C_c^\infty(\Omega)} \mathcal{F}[u_0 + \varphi]$. -/
theorem lavrentiev_morrey_of_zClass
    (hκ : q ≤ p + κ * max (p / (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ)) 1) :
    (⨅ u : DoublePhaseW Ω p q a,
        doublePhaseEnergy Ω p q a (u₀ + (u.1 : TauCeti.W1p volume Ω 1))) =
      ⨅ φ : 𝓓(Ω, ℝ),
        doublePhaseEnergy Ω p q a (u₀ + TauCeti.W1p.ofTestFunctionₗ volume Ω 1 φ) :=
  lavrentiev_energy_of_subset_dense_zClass (S := {u | MemDoublePhaseW Ω p q a u})
    hb hp hpq (nonneg_of_le_add_mul_max_one hpq hκ) ha_meas ha hu₀
    (fun hbdd φ ↦ memDoublePhaseW_ofTestFunction (zero_lt_one.trans_le hp)
      ((zero_lt_one.trans_le hp).trans_le hpq) ha_meas hbdd φ)
    (fun _ hu ↦ hu)
    (fun _ hu ↦ exists_testFunction_tendstoInDoublePhaseW_morrey hΩ hb hp hpq hκ ha_meas ha hu)

end LavrentievModel

end LipschitzDomain

end DoublePhase
