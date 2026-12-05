/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.TruncatedForm

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Active Main Part, Truncated Forms, and Killing Part of a Dirichlet Form

Closed truncated Dirichlet forms $Q_\varphi$ (`partForm`) as the Hilbert closure of `prePartForm`
(`[S18, Prop 2.1]`), active main part $Q^{(M)}$ (`activeMainPart`) as the monotone supremum over
$[0, 1]$-cutoffs $\varphi \in D(Q)$, domination $Q \preceq_{\mathrm{dom}} Q^{(M)}$ and maximality
(`[S18, Thm 3.6 & 3.19]`), positivity, locality, and monotonicity of `killingPart`
(`[S18, Lem 3.11 & Lem B.1]`), and `[Nontrivial]` `Bool` witnesses.

## Main declarations

* `Analysis.DirichletForm.partForm` and bounded-domain / order / cutoff-antitonicity theorems
  (`mem_partForm_domain_iff_of_memLp_top`, `partForm_form_eq_of_memLp_top`, `le_partForm`,
  `partForm_antitone`).
* `Analysis.DirichletForm.Cutoff`, `Analysis.DirichletForm.activeMainPart`, domination
  (`dominates_activeMainPart`), and maximality (`le_activeMainPart_of_dominates`).
* `Analysis.DirichletForm.killingPart`, positivity/locality/monotonicity, and
  `Analysis.DirichletForm.HasZeroKillingPart`.
* `Bool` witnesses (`boolTwoPoint_activeMainPart`, `hasZeroKillingPart_boolTwoPoint`,
  `boolPureKilling_activeMainPart`, `not_hasZeroKillingPart_boolPureKilling`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

section PrivateHelpers
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
private lemma ae_abs_le_eLpNorm_top {f : X → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal :=
  (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun _ hx ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hf.eLpNorm_ne_top hx

private lemma ae_abs_le_one {u : Lp ℝ 2 μ} (hu0 : 0 ≤ u) (hu1 : u ≤ᵐ[μ] (1 : X → ℝ)) :
    ∀ᵐ x ∂μ, |(u : X → ℝ) x| ≤ 1 :=
  ((Lp.coeFn_nonneg u).mpr hu0 |>.and hu1).mono fun _ ⟨h0, h1⟩ ↦ (abs_of_nonneg h0).trans_le h1

private lemma mulLp_nonneg {f g : Lp ℝ 2 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hg_top : MemLp (g : X → ℝ) ⊤ μ) : 0 ≤ mulLpOfMemLpTop f g hg_top :=
  (Lp.coeFn_nonneg _).mp <| (mulLpOfMemLpTop_coeFn f g hg_top |>.and ((Lp.coeFn_nonneg f).mpr hf
    |>.and ((Lp.coeFn_nonneg g).mpr hg))).mono fun _ ⟨h1, h2, h3⟩ ↦ h1.symm ▸ mul_nonneg h2 h3

private lemma norm_mulLp_le (f g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) {B : ℝ} (hB : 0 ≤ B)
    (hgB : ∀ᵐ x ∂μ, |(g : X → ℝ) x| ≤ B) : ‖mulLpOfMemLpTop f g hg‖ ≤ B * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hB, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) ?_
  rw [← Real.eNorm_of_nonneg hB, ← eLpNorm_const_smul]
  exact eLpNorm_mono_ae (Lp.aestronglyMeasurable _) <| (mulLpOfMemLpTop_coeFn f g hg |>.and
    hgB).mono fun _ ⟨h1, h2⟩ ↦ by
      simp only [Real.norm_eq_abs, h1, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hB]
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

private lemma mulLp_sub_left (f₁ f₂ g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) :
    mulLpOfMemLpTop f₁ g hg - mulLpOfMemLpTop f₂ g hg = mulLpOfMemLpTop (f₁ - f₂) g hg := by
  rw [sub_eq_add_neg, sub_eq_add_neg f₁, ← neg_one_smul ℝ f₂, ← neg_one_smul ℝ
    (mulLpOfMemLpTop _ g hg), ← mulLpOfMemLpTop_smul_left, ← mulLpOfMemLpTop_add_left]

private lemma tendsto_mulLp_right {s : ℕ → Lp ℝ 2 μ} {u g : Lp ℝ 2 μ} (hs : Tendsto s atTop (𝓝 u))
    (hg : MemLp (g : X → ℝ) ⊤ μ) {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ᵐ x ∂μ, |(g : X → ℝ) x| ≤ B) :
    Tendsto (fun n ↦ mulLpOfMemLpTop (s n) g hg) atTop (𝓝 (mulLpOfMemLpTop u g hg)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
    (mulLp_sub_left (s n) u g hg).symm ▸ norm_mulLp_le (s n - u) g hg hB hgB) <| by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := B)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hs)

private lemma mulLp_polarization {f g : Lp ℝ 2 μ} (hf : MemLp (f : X → ℝ) ⊤ μ)
    (hg : MemLp (g : X → ℝ) ⊤ μ) :
    have h1 : MemLp ((f + g : Lp ℝ 2 μ) : X → ℝ) ⊤ μ := (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
    have h2 : MemLp ((f - g : Lp ℝ 2 μ) : X → ℝ) ⊤ μ := (hf.sub hg).ae_eq (Lp.coeFn_sub f g).symm
    mulLpOfMemLpTop f g hg = (1 / 4 : ℝ) •
      (mulLpOfMemLpTop (f + g) (f + g) h1 - mulLpOfMemLpTop (f - g) (f - g) h2) := by
  intro h1 h2; apply Lp.ext
  filter_upwards [mulLpOfMemLpTop_coeFn f g hg, Lp.coeFn_smul (1 / 4 : ℝ)
    (mulLpOfMemLpTop (f + g) (f + g) h1 - mulLpOfMemLpTop (f - g) (f - g) h2),
    Lp.coeFn_sub (mulLpOfMemLpTop (f + g) (f + g) h1) (mulLpOfMemLpTop (f - g) (f - g) h2),
    mulLpOfMemLpTop_coeFn (f + g) (f + g) h1, mulLpOfMemLpTop_coeFn (f - g) (f - g) h2,
    Lp.coeFn_add f g, Lp.coeFn_sub f g] with _ x1 x2 x3 x4 x5 x6 x7
  simp only [x1, x2, Pi.smul_apply, smul_eq_mul, x3, Pi.sub_apply, x4, x5, x6, Pi.add_apply, x7]
  ring

private lemma unitCutoffLp_eq_lipLp (u : Lp ℝ 2 μ) : unitCutoffLp u =
    lipLp unitCutoff unitCutoff_zero abs_unitCutoff_sub_le continuous_unitCutoff u :=
  Lp.ext ((unitCutoffLp_coeFn u).trans (lipLp_coeFn _ _ _ _ u).symm)

private lemma norm_unitCutoffLp_le (u : Lp ℝ 2 μ) : ‖unitCutoffLp u‖ ≤ ‖u‖ :=
  Lp.norm_def (f := unitCutoffLp u) ▸ Lp.norm_def (f := u) ▸ ENNReal.toReal_mono
    (Lp.eLpNorm_ne_top u) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) <|
      (unitCutoffLp_coeFn u).mono fun _ hx ↦ by
        rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]
        simpa [unitCutoff_zero] using abs_unitCutoff_sub_le (u _) 0)

private lemma exists_seq_dense {E : Type*} [NormedAddCommGroup E] (w : E) {ι : Type*}
    {f : ι → E} (hf : DenseRange f) : ∃ s : ℕ → ι, Tendsto (fun n ↦ f (s n)) atTop (𝓝 w) := by
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp (hf.closure_eq ▸ Set.mem_univ w)
  choose s hs using fun n ↦ hx n; exact ⟨s, by simpa only [hs] using hlim⟩

private lemma clampLp_nonneg {K : ℝ} (hK : 0 ≤ K) {u : Lp ℝ 2 μ} (hu : 0 ≤ u) :
    0 ≤ clampLp K hK u :=
  (Lp.coeFn_nonneg _).mp <| ((clampLp_coeFn hK u).and ((Lp.coeFn_nonneg u).mpr hu)).mono
    fun _ ⟨h1, h2⟩ ↦ h1 ▸ le_max_of_le_right (le_min h2 hK)

private lemma tendsto_clampLp_lim {s : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (hs : Tendsto s atTop (𝓝 u))
    {M : ℝ} (hM : 0 ≤ M) (huM : ∀ᵐ x ∂μ, |(u : X → ℝ) x| ≤ M) :
    Tendsto (fun n ↦ clampLp M hM (s n)) atTop (𝓝 u) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
    have h0 := norm_lipLp_sub_le (clampReal M) (clampReal_zero hM) (clampReal_lip M)
      (continuous_const.max (continuous_id.min continuous_const)) (s n) u
    rwa [show lipLp _ _ _ _ u = u from clampLp_eq_self hM huM] at h0)
    (tendsto_iff_norm_sub_tendsto_zero.mp hs)

private def posShiftReal (n : ℕ) (x : ℝ) : ℝ := max (x - 1 / ((n : ℝ) + 1)) 0

private lemma posShiftReal_zero (n : ℕ) : posShiftReal n 0 = 0 := by
  dsimp only [posShiftReal]; rw [zero_sub, max_eq_right (neg_nonpos.mpr (by positivity))]

private lemma posShiftReal_lip (n : ℕ) (x y : ℝ) :
    |posShiftReal n x - posShiftReal n y| ≤ |x - y| := by
  rcases le_total (x - 1 / ((n : ℝ) + 1)) 0 with hx | hx <;> rcases le_total
    (y - 1 / ((n : ℝ) + 1)) 0 with hy | hy <;> simp only [posShiftReal, max_eq_right, max_eq_left,
    *] <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]

private def posShiftLp (n : ℕ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  lipLp (posShiftReal n) (posShiftReal_zero n) (posShiftReal_lip n)
    ((continuous_id.sub continuous_const).max continuous_const) u

private lemma posShiftLp_coeFn (n : ℕ) (u : Lp ℝ 2 μ) :
    (posShiftLp n u : X → ℝ) =ᵐ[μ] fun x ↦ posShiftReal n (u x) := lipLp_coeFn _ _ _ _ u

private lemma posShiftLp_nonneg (n : ℕ) (u : Lp ℝ 2 μ) : 0 ≤ posShiftLp n u :=
  (Lp.coeFn_nonneg _).mp <| (posShiftLp_coeFn n u).mono fun _ hx ↦ hx ▸ le_max_right _ _

private lemma memLp_top_posShiftLp (n : ℕ) {w : Lp ℝ 2 μ} (hw_top : MemLp (w : X → ℝ) ⊤ μ) :
    MemLp ((posShiftLp n w : Lp ℝ 2 μ) : X → ℝ) ⊤ μ :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _) (eLpNorm (w : X → ℝ) ⊤ μ).toReal <|
    (posShiftLp_coeFn n w |>.and (ae_abs_le_eLpNorm_top hw_top)).mono fun x ⟨h1, h2⟩ ↦ by
      rw [Real.norm_eq_abs, h1, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (w x), div_pos one_pos (by positivity : (0 : ℝ) <
        (n : ℝ) + 1)]) ENNReal.toReal_nonneg

private lemma tendsto_posShiftLp {u : Lp ℝ 2 μ} (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ ↦ posShiftLp n u) atTop (𝓝 u) :=
  tendsto_lipLp posShiftReal posShiftReal_zero posShiftReal_lip _ u <|
    ((Lp.coeFn_nonneg u).mpr hu).mono fun x hux ↦ by
      rw [Pi.zero_apply] at hux
      simpa [posShiftReal, max_eq_left hux, one_div] using ((tendsto_const_nhds (x := u x)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).max (tendsto_const_nhds (x := (0 : ℝ)))

private lemma memLp_top_sup_zero {f : Lp ℝ 2 μ} (hf : MemLp (f : X → ℝ) ⊤ μ) :
    MemLp ((f ⊔ 0 : Lp ℝ 2 μ) : X → ℝ) ⊤ μ :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _) (eLpNorm (f : X → ℝ) ⊤ μ).toReal <|
    (Lp.coeFn_sup f 0 |>.and (Lp.coeFn_zero ℝ 2 μ |>.and (ae_abs_le_eLpNorm_top hf))).mono
      fun _ ⟨hs, hz, hm⟩ ↦ by
        rw [Real.norm_eq_abs, hs, Pi.sup_apply, hz, Pi.zero_apply, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans hm) ENNReal.toReal_nonneg

private lemma lp_eq_pos_sub_neg (w : Lp ℝ 2 μ) : w = (w ⊔ 0) - ((-w) ⊔ 0) := Lp.ext <| by
  filter_upwards [Lp.coeFn_sub (w ⊔ 0) ((-w) ⊔ 0), Lp.coeFn_sup w 0, Lp.coeFn_sup (-w) 0,
    Lp.coeFn_neg w, Lp.coeFn_zero ℝ 2 μ] with _ h1 h2 h3 h4 hz
  simp only [h1, Pi.sub_apply, h2, h3, Pi.sup_apply, h4, Pi.neg_apply, hz, Pi.zero_apply]
  rcases le_total 0 (w _) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

private lemma bilin_add_sub_eq {M : Type*} [AddCommGroup M] [Module ℝ M] (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (x y : M) :
    B (x + y) (x + y) + B (x - y) (x - y) = 2 * B x x + 2 * B y y := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hsym y x]; ring
end PrivateHelpers

namespace DirichletForm
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
private lemma dirichlet_le_of_bounded (P₁ P₂ : DirichletForm μ)
    (hbdd : ∀ f : P₁.domain, MemLp (f.1 : X → ℝ) ⊤ μ →
      ∃ hf : f.1 ∈ P₂.domain, P₂.form ⟨f.1, hf⟩ ⟨f.1, hf⟩ ≤ P₁.form f f) : P₁ ≤ P₂ :=
  DirichletForm.le_iff.mpr <|
    have hgen (u : P₁.domain) : ∃ h : u.1 ∈ P₂.domain, P₂.form ⟨u.1, h⟩ ⟨u.1, h⟩ ≤ P₁.form u u :=
      have hc (n : ℕ) := P₁.normal_contraction_mem_domain u (clampReal_zero n.cast_nonneg)
        (clampReal_lip n) (clampLp_coeFn n.cast_nonneg u.1)
      P₂.mem_domain_and_form_le_of_tendsto_Lp (s := fun n ↦ ⟨clampLp n n.cast_nonneg u.1,
        (hbdd ⟨_, (hc n).1⟩ (memLp_top_clampLp n.cast_nonneg u.1)).1⟩) (tendsto_clampLp u.1)
        fun n ↦ (hbdd ⟨_, (hc n).1⟩ (memLp_top_clampLp n.cast_nonneg u.1)).2.trans (hc n).2
    ⟨fun _ hu ↦ (hgen ⟨_, hu⟩).1, fun u ↦ (hgen u).2⟩

section Helpers
variable {Q : DirichletForm μ} {φ : Q.domain}
  {hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)} {hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)}
private lemma prePart_clamp (s : Q.prePartDomain φ hφ0 hφ1) {M : ℝ} (hM : 0 ≤ M) :
    ∃ hm : clampLp M hM s.1 ∈ Q.prePartDomain φ hφ0 hφ1,
      Q.prePartForm φ hφ0 hφ1 ⟨_, hm⟩ ⟨_, hm⟩ ≤ Q.prePartForm φ hφ0 hφ1 s s :=
  Q.prePartForm_contraction_le φ hφ0 hφ1 s (clampReal M) (clampReal_zero hM) (clampReal_lip M)
    (continuous_const.max (continuous_id.min continuous_const)) (memLp_top_clampLp hM s.1)

private lemma ae_clampLp_abs_le {M : ℝ} (hM : 0 ≤ M) (u : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, |(clampLp M hM u : Lp ℝ 2 μ) x| ≤ M :=
  (clampLp_coeFn hM u).mono fun _ hx ↦ hx ▸ clampReal_abs_le hM _

private lemma tendsto_prePart_bdd {s : ℕ → Q.prePartDomain φ hφ0 hφ1}
    {u : Q.prePartDomain φ hφ0 hφ1} (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 u.1))
    {M R : ℝ} (hM : 0 ≤ M) (hsM : ∀ n : ℕ, ∀ᵐ x ∂μ, |((s n : Lp ℝ 2 μ) : X → ℝ) x| ≤ M)
    (hs_bd : ∀ n : ℕ, Q.prePartForm φ hφ0 hφ1 (s n) (s n) ≤ R) (v : Q.prePartDomain φ hφ0 hφ1) :
    Tendsto (fun n ↦ Q.prePartForm φ hφ0 hφ1 (s n) v) atTop
      (𝓝 (Q.prePartForm φ hφ0 hφ1 u v)) := by
  have hφ_top := memLp_top_of_nonneg_le_one hφ0 hφ1; have hφB := ae_abs_le_one hφ0 hφ1
  have hv_top := memLp_top_of_mem_prePartDomain v.2; set Mv := (eLpNorm (v.1 : X → ℝ) ⊤ μ).toReal
  have hMv : 0 ≤ Mv := ENNReal.toReal_nonneg; have hvM := ae_abs_le_eLpNorm_top hv_top
  let a (w : Q.prePartDomain φ hφ0 hφ1) : Q.domain :=
    ⟨mulLpOfMemLpTop w.1 φ.1 hφ_top, (mem_prePartDomain_iff.mp w.2).2⟩
  let b (w : Q.prePartDomain φ hφ0 hφ1) : Q.domain := ⟨mulLpOfMemLpTop (mulLpOfMemLpTop w.1 v.1
    hv_top) φ.1 hφ_top, (mem_prePartDomain_iff.mp (mul_mem_prePartDomain w.2 v.2)).2⟩
  have hlim1 := Q.tendsto_form_of_bounded_tendsto_Lp (s := fun n ↦ a (s n)) (u := a u)
    (R := 2 * max R 0 + 4 * M ^ 2 * Q.form φ φ) (tendsto_mulLp_right hs_lim hφ_top zero_le_one hφB)
    (fun n ↦ by
      have h1 := Q.form_mul_le_prePartForm φ hφ0 hφ1 (s n) hM (hsM n)
      change Q.form (a (s n)) (a (s n)) ≤ _ at h1; linarith [hs_bd n, le_max_left R 0]) (a v)
  have hbv_lim : Tendsto (fun n ↦ (b (s n) : Lp ℝ 2 μ)) atTop (𝓝 (b u).1) :=
    tendsto_mulLp_right (tendsto_mulLp_right hs_lim hv_top hMv hvM) hφ_top zero_le_one hφB
  let E := Q.prePartForm φ hφ0 hφ1; let R1 := 2 * max R 0 + 2 * E v v
  let sq (w : Q.prePartDomain φ hφ0 hφ1) : Q.prePartDomain φ hφ0 hφ1 :=
    ⟨_, sq_mem_prePartDomain w.2⟩
  have hb_bd (n : ℕ) : Q.form (b (s n)) (b (s n)) ≤
      2 * ((M + Mv) ^ 2 * R1) + 4 * (M * Mv) ^ 2 * Q.form φ φ := by
    have hsnv_mem := mul_mem_prePartDomain (s n).2 v.2
    have hsnvM : ∀ᵐ x ∂μ, |(mulLpOfMemLpTop (s n).1 v.1 hv_top : X → ℝ) x| ≤ M * Mv :=
      (mulLpOfMemLpTop_coeFn (s n).1 v.1 hv_top |>.and ((hsM n).and hvM)).mono fun _ ⟨h1, h2, h3⟩ ↦
        by rw [h1, abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hM
    have hpM : ∀ᵐ x ∂μ, |((s n + v).1 : X → ℝ) x| ≤ M + Mv :=
      (Lp.coeFn_add (s n).1 v.1 |>.and ((hsM n).and hvM)).mono fun _ ⟨h1, h2, h3⟩ ↦
        (congrArg abs h1).trans_le ((abs_add_le _ _).trans (add_le_add h2 h3))
    have hmM : ∀ᵐ x ∂μ, |((s n - v).1 : X → ℝ) x| ≤ M + Mv :=
      (Lp.coeFn_sub (s n).1 v.1 |>.and ((hsM n).and hvM)).mono fun _ ⟨h1, h2, h3⟩ ↦
        (congrArg abs h1).trans_le ((abs_sub _ _).trans (add_le_add h2 h3))
    have hR1 : E (s n + v) (s n + v) ≤ R1 ∧ E (s n - v) (s n - v) ≤ R1 := by
      have := bilin_add_sub_eq E (Q.prePartForm_symm φ hφ0 hφ1) (s n) v; dsimp [E, R1]
      constructor <;> linarith [hs_bd n, le_max_left R 0, Q.prePartForm_nonneg φ hφ0 hφ1 (s n + v),
        Q.prePartForm_nonneg φ hφ0 hφ1 (s n - v)]
    have hE_snv : E ⟨_, hsnv_mem⟩ ⟨_, hsnv_mem⟩ ≤ (M + Mv) ^ 2 * R1 := by
      rw [show (⟨mulLpOfMemLpTop (s n).1 v.1 hv_top, hsnv_mem⟩ : Q.prePartDomain φ hφ0 hφ1) =
        (1 / 4 : ℝ) • (sq (s n + v) - sq (s n - v)) from
        Subtype.ext (mulLp_polarization (memLp_top_of_mem_prePartDomain (s n).2) hv_top)]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hsp := (Q.prePartForm_sq_le φ hφ0 hφ1 (s n + v) (add_nonneg hM hMv) hpM).trans
        (mul_le_mul_of_nonneg_left hR1.1 (by positivity))
      have hsm := (Q.prePartForm_sq_le φ hφ0 hφ1 (s n - v) (add_nonneg hM hMv) hmM).trans
        (mul_le_mul_of_nonneg_left hR1.2 (by positivity))
      nlinarith [bilin_add_sub_eq E (Q.prePartForm_symm φ hφ0 hφ1) (sq (s n + v)) (sq (s n - v)),
        Q.prePartForm_nonneg φ hφ0 hφ1 (sq (s n + v) + sq (s n - v))]
    have hmul := Q.form_mul_le_prePartForm φ hφ0 hφ1 ⟨_, hsnv_mem⟩ (mul_nonneg hM hMv) hsnvM
    change Q.form (b (s n)) (b (s n)) ≤ _ at hmul; linarith
  simp_rw [Q.prePartForm_apply φ hφ0 hφ1 _ v]
  exact hlim1.sub (Q.tendsto_form_of_bounded_tendsto_Lp (s := fun n ↦ b (s n)) (u := b u)
    hbv_lim hb_bd φ)

private lemma prePart_le_bdd_lim {s : ℕ → Q.prePartDomain φ hφ0 hφ1}
    {u : Q.prePartDomain φ hφ0 hφ1} (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 u.1))
    {M R : ℝ} (hM : 0 ≤ M) (hsM : ∀ n : ℕ, ∀ᵐ x ∂μ, |((s n : Lp ℝ 2 μ) : X → ℝ) x| ≤ M)
    (hs_bd : ∀ n : ℕ, Q.prePartForm φ hφ0 hφ1 (s n) (s n) ≤ R) :
    Q.prePartForm φ hφ0 hφ1 u u ≤ R := by
  suffices 2 * Q.prePartForm φ hφ0 hφ1 u u - Q.prePartForm φ hφ0 hφ1 u u ≤ R by linarith
  exact le_of_tendsto (((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_prePart_bdd hs_lim
    hM hsM hs_bd u)).sub tendsto_const_nhds) (Eventually.of_forall fun n ↦ by
      have h0 := Q.prePartForm_nonneg φ hφ0 hφ1 (s n - u)
      simp only [map_sub, LinearMap.sub_apply, Q.prePartForm_symm φ hφ0 hφ1 u (s n)] at h0
      linarith [hs_bd n])

private lemma prePart_le_lim {s : ℕ → Q.prePartDomain φ hφ0 hφ1} {u : Q.prePartDomain φ hφ0 hφ1}
    (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 u.1))
    {R : ℝ} (hs_bd : ∀ n : ℕ, Q.prePartForm φ hφ0 hφ1 (s n) (s n) ≤ R) :
    Q.prePartForm φ hφ0 hφ1 u u ≤ R := by
  set M := (eLpNorm (u.1 : X → ℝ) ⊤ μ).toReal; have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hc (n : ℕ) := prePart_clamp (s n) hM
  exact prePart_le_bdd_lim (s := fun n ↦ ⟨clampLp M hM (s n).1, (hc n).1⟩)
    (tendsto_clampLp_lim hs_lim hM (ae_abs_le_eLpNorm_top (memLp_top_of_mem_prePartDomain u.2)))
    hM (fun n ↦ ae_clampLp_abs_le hM (s n).1) (fun n ↦ (hc n).2.trans (hs_bd n))

private lemma prePart_closable {s : ℕ → Q.prePartDomain φ hφ0 hφ1}
    (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 0)) (hs_cau : ∀ ε > 0, ∃ N : ℕ,
      ∀ m ≥ N, ∀ n ≥ N, Q.prePartForm φ hφ0 hφ1 (s m - s n) (s m - s n) ≤ ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, Q.prePartForm φ hφ0 hφ1 (s m) (s m) ≤ ε := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := hs_cau ε hε
  refine ⟨N, fun m hm ↦ prePart_le_lim ?_ (fun k ↦ hN m hm (k + N) (Nat.le_add_left N k))⟩
  simpa [Function.comp_def] using (tendsto_const_nhds (x := (s m).1)).sub
    (hs_lim.comp (tendsto_add_atTop_nat N))
end Helpers

@[ext] private structure PrePartH (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) where
  val : Q.prePartDomain φ hφ0 hφ1

section CompletionConstruction
variable {Q : DirichletForm μ} {φ : Q.domain}
  {hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)} {hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)}
private instance instAddCommGroupPrePartH : AddCommGroup (PrePartH Q φ hφ0 hφ1) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul z u := ⟨z • u.val⟩
  add_assoc _ _ _ := PrePartH.ext (add_assoc _ _ _); zero_add _ := PrePartH.ext (zero_add _)
  add_zero _ := PrePartH.ext (add_zero _); nsmul_zero _ := PrePartH.ext (zero_nsmul _)
  nsmul_succ _ _ := PrePartH.ext (succ_nsmul _ _); zsmul_zero' _ := PrePartH.ext (zero_zsmul _)
  zsmul_succ' n _ := PrePartH.ext <| by
    change ((n + 1 : ℕ) : ℤ) • _ = ((n : ℕ) : ℤ) • _ + _
    rw [natCast_zsmul, natCast_zsmul, succ_nsmul]
  zsmul_neg' n _ := PrePartH.ext <| by
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _); rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel _ := PrePartH.ext (neg_add_cancel _); add_comm _ _ := PrePartH.ext (add_comm _ _)
  sub_eq_add_neg _ _ := PrePartH.ext (sub_eq_add_neg _ _)

private instance instModulePrePartH : Module ℝ (PrePartH Q φ hφ0 hφ1) where
  smul c u := ⟨c • u.val⟩; one_smul _ := PrePartH.ext (one_smul _ _)
  mul_smul _ _ _ := PrePartH.ext (mul_smul _ _ _); smul_zero _ := PrePartH.ext (smul_zero _)
  smul_add _ _ _ := PrePartH.ext (smul_add _ _ _); add_smul _ _ _ := PrePartH.ext (add_smul _ _ _)
  zero_smul _ := PrePartH.ext (zero_smul ℝ _)

@[instance_reducible]
private def prePartCore (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) : InnerProductSpace.Core ℝ (PrePartH Q φ hφ0 hφ1) where
  inner u v := Q.prePartForm φ hφ0 hφ1 u.val v.val + inner ℝ (u.val : Lp ℝ 2 μ) (v.val : Lp ℝ 2 μ)
  conj_inner_symm u v := by
    simp [Q.prePartForm_symm φ hφ0 hφ1 v.val u.val, real_inner_comm (v.val : Lp ℝ 2 μ)]
  re_inner_nonneg u := add_nonneg (Q.prePartForm_nonneg φ hφ0 hφ1 u.val) real_inner_self_nonneg
  add_left u v w := by
    change Q.prePartForm φ hφ0 hφ1 (u.val + v.val) w.val +
      inner ℝ ((u.val + v.val : Q.prePartDomain φ hφ0 hφ1) : Lp ℝ 2 μ) (w.val : Lp ℝ 2 μ) = _
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_left]; ring
  smul_left u v c := by
    change Q.prePartForm φ hφ0 hφ1 (c • u.val) v.val +
      inner ℝ ((c • u.val : Q.prePartDomain φ hφ0 hφ1) : Lp ℝ 2 μ) (v.val : Lp ℝ 2 μ) = _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Submodule.coe_smul, inner_smul_left,
      starRingEnd_apply, star_trivial]; ring
  definite u hu := by
    rw [real_inner_self_eq_norm_sq] at hu
    refine PrePartH.ext <| Subtype.ext <| norm_eq_zero.mp <| le_antisymm ?_ (norm_nonneg _)
    nlinarith [Q.prePartForm_nonneg φ hφ0 hφ1 u.val, norm_nonneg (u.val : Lp ℝ 2 μ)]

private instance instNormedAddCommGroupPrePartH : NormedAddCommGroup (PrePartH Q φ hφ0 hφ1) :=
  (prePartCore Q φ hφ0 hφ1).toNormedAddCommGroup

private instance instInnerProductSpacePrePartH : InnerProductSpace ℝ (PrePartH Q φ hφ0 hφ1) :=
  InnerProductSpace.ofCore (prePartCore Q φ hφ0 hφ1).toCore

private abbrev PartH (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) := UniformSpace.Completion (PrePartH Q φ hφ0 hφ1)

private lemma prePartH_norm_sq (u : PrePartH Q φ hφ0 hφ1) :
    ‖u‖ ^ 2 = Q.prePartForm φ hφ0 hφ1 u.val u.val + ‖(u.val : Lp ℝ 2 μ)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]; change Q.prePartForm φ hφ0 hφ1 u.val u.val +
    inner ℝ (u.val : Lp ℝ 2 μ) (u.val : Lp ℝ 2 μ) = _; rw [real_inner_self_eq_norm_sq]

private lemma norm_val_le_prePartH (u : PrePartH Q φ hφ0 hφ1) : ‖(u.val : Lp ℝ 2 μ)‖ ≤ ‖u‖ := by
  have := prePartH_norm_sq u; have := Q.prePartForm_nonneg φ hφ0 hφ1 u.val
  nlinarith [norm_nonneg (u.val : Lp ℝ 2 μ), norm_nonneg u]

private def partToLp (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) : PartH Q φ hφ0 hφ1 →L[ℝ] Lp ℝ 2 μ :=
  (LinearMap.mkContinuous
    { toFun := fun u ↦ (u.val : Lp ℝ 2 μ), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ (one_mul ‖u‖).symm ▸ norm_val_le_prePartH u).fromCompletion

private abbrev PartDom (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) := LinearMap.range (partToLp Q φ hφ0 hφ1).toLinearMap

private lemma partToLp_coe (u : PrePartH Q φ hφ0 hφ1) :
    partToLp Q φ hφ0 hφ1 (u : PartH Q φ hφ0 hφ1) = (u.val : Lp ℝ 2 μ) :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

private lemma norm_partToLp_le (w : PartH Q φ hφ0 hφ1) : ‖partToLp Q φ hφ0 hφ1 w‖ ≤ ‖w‖ :=
  UniformSpace.Completion.denseRange_coe.induction_on w
    (isClosed_le (partToLp Q φ hφ0 hφ1).continuous.norm continuous_norm) fun u ↦ by
    rw [partToLp_coe, UniformSpace.Completion.norm_coe]; exact norm_val_le_prePartH u

private lemma partToLp_inj : Function.Injective (partToLp Q φ hφ0 hφ1) := by
  rw [injective_iff_map_eq_zero]; intro w hw
  obtain ⟨s, hs_lim⟩ := exists_seq_dense w UniformSpace.Completion.denseRange_coe
  have hs_lp : Tendsto (fun n ↦ ((s n).val : Lp ℝ 2 μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, partToLp_coe, hw] using
      (partToLp Q φ hφ0 hφ1).continuous.continuousAt.tendsto.comp hs_lim
  have hcl := prePart_closable hs_lp fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hs_lim.cauchySeq (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsq : ‖s m - s n‖ ^ 2 < ε := by
      have hd := hN m hm n hn
      rw [dist_eq_norm, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe] at hd
      nlinarith [Real.sq_sqrt hε.le, norm_nonneg (s m - s n)]
    rw [prePartH_norm_sq] at hsq
    change Q.prePartForm φ hφ0 hφ1 ((s m).val - (s n).val) ((s m).val - (s n).val) + _ < ε at hsq
    linarith [sq_nonneg ‖((s m - s n).val : Lp ℝ 2 μ)‖]
  have hsq0 : Tendsto (fun n ↦ ‖(s n : PartH Q φ hφ0 hφ1)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [UniformSpace.Completion.norm_coe, prePartH_norm_sq]
    have hE0 : Tendsto (fun n ↦ Q.prePartForm φ hφ0 hφ1 (s n).val (s n).val) atTop (𝓝 0) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ (hcl (ε / 2) (by positivity)).imp fun N hN n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Q.prePartForm_nonneg φ hφ0 hφ1 _)]
        exact (hN n hn).trans_lt (half_lt_self hε)
    simpa using hE0.add (hs_lp.norm.pow 2)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique (hs_lim.norm.pow 2) hsq0))

private def partEquiv (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) : PartH Q φ hφ0 hφ1 ≃ₗ[ℝ] PartDom Q φ hφ0 hφ1 :=
  LinearEquiv.ofInjective _ partToLp_inj

private lemma partEquiv_apply_symm (u : PartDom Q φ hφ0 hφ1) :
    partToLp Q φ hφ0 hφ1 ((partEquiv Q φ hφ0 hφ1).symm u) = u.1 :=
  congrArg Subtype.val ((partEquiv Q φ hφ0 hφ1).apply_symm_apply u)

private def partBilin (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) :
    PartDom Q φ hφ0 hφ1 →ₗ[ℝ] PartDom Q φ hφ0 hφ1 →ₗ[ℝ] ℝ :=
  let E := (partEquiv Q φ hφ0 hφ1).symm
  LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ (E u) (E v) - inner ℝ (u : Lp ℝ 2 μ) (v : Lp ℝ 2 μ))
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left, Submodule.coe_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, inner_smul_left, Submodule.coe_smul, starRingEnd_apply,
      star_trivial]; ring)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right, Submodule.coe_add]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, inner_smul_right, Submodule.coe_smul]; ring)

private lemma partBilin_nonneg (u : PartDom Q φ hφ0 hφ1) : 0 ≤ partBilin Q φ hφ0 hφ1 u u := by
  change 0 ≤ inner ℝ ((partEquiv Q φ hφ0 hφ1).symm u) _ - inner ℝ (u : Lp ℝ 2 μ) u.1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sub_nonneg, ← partEquiv_apply_symm u]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_partToLp_le _) 2

private lemma partClosed_complete (s : ℕ → PartDom Q φ hφ0 hφ1)
    (hs_cau : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 +
      partBilin Q φ hφ0 hφ1 (s m - s n) (s m - s n) < ε) : ∃ u : PartDom Q φ hφ0 hφ1,
      Tendsto (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 +
        partBilin Q φ hφ0 hφ1 (s n - u) (s n - u)) atTop (𝓝 0) := by
  let E := (partEquiv Q φ hφ0 hφ1).symm
  have hid (a b : PartDom Q φ hφ0 hφ1) : ‖(a : Lp ℝ 2 μ) - (b : Lp ℝ 2 μ)‖ ^ 2 +
      partBilin Q φ hφ0 hφ1 (a - b) (a - b) = ‖E a - E b‖ ^ 2 := by
    change _ + (inner ℝ (E (a - b)) (E (a - b)) - inner ℝ ((a - b : _) : Lp ℝ 2 μ) _) = _
    rw [map_sub, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Submodule.coe_sub]; ring
  have hc : CauchySeq (fun n ↦ E (s n)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hs_cau (ε ^ 2) (sq_pos_of_pos hε); refine ⟨N, fun m hm n hn ↦ ?_⟩
    have : ‖E (s m) - E (s n)‖ ^ 2 < ε ^ 2 := hid (s m) (s n) ▸ hN m hm n hn
    rw [dist_eq_norm]; nlinarith [norm_nonneg (E (s m) - E (s n))]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hw_eq : E ⟨partToLp Q φ hφ0 hφ1 w, w, rfl⟩ = w := (partEquiv Q φ hφ0 hφ1).symm_apply_apply w
  have h0 := (hw.sub_const w).norm.pow 2; rw [sub_self, norm_zero, zero_pow two_ne_zero] at h0
  exact ⟨⟨partToLp Q φ hφ0 hφ1 w, w, rfl⟩, h0.congr fun n ↦ by rw [hid, hw_eq]⟩

private lemma partClosed_markov (u : PartDom Q φ hφ0 hφ1) : ∃ u_star : PartDom Q φ hφ0 hφ1,
    (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
      partBilin Q φ hφ0 hφ1 u_star u_star ≤ partBilin Q φ hφ0 hφ1 u u := by
  let J := partToLp Q φ hφ0 hφ1; let w := (partEquiv Q φ hφ0 hφ1).symm u; let H := PartH Q φ hφ0 hφ1
  obtain ⟨s, hs_lim⟩ := exists_seq_dense w UniformSpace.Completion.denseRange_coe
  have ht_mem (n : ℕ) : ∃ ht : unitCutoffLp (s n).val.1 ∈ Q.prePartDomain φ hφ0 hφ1,
      Q.prePartForm φ hφ0 hφ1 ⟨_, ht⟩ ⟨_, ht⟩ ≤ Q.prePartForm φ hφ0 hφ1 (s n).val (s n).val := by
    have heq := unitCutoffLp_eq_lipLp (s n).val.1
    obtain ⟨hm, hl⟩ := Q.prePartForm_contraction_le φ hφ0 hφ1 (s n).val unitCutoff unitCutoff_zero
      abs_unitCutoff_sub_le continuous_unitCutoff ((memLp_top_of_nonneg_le_one
        (unitCutoffLp_nonneg _) (unitCutoffLp_le_one _)).ae_eq (by rw [heq]))
    exact ⟨by rwa [heq], by rwa [show (⟨unitCutoffLp (s n).val.1, by rwa [heq]⟩ :
      Q.prePartDomain φ hφ0 hφ1) = ⟨_, hm⟩ from Subtype.ext heq]⟩
  let t (n : ℕ) : PrePartH Q φ hφ0 hφ1 := ⟨⟨unitCutoffLp (s n).val.1, (ht_mem n).1⟩⟩
  let K (n : ℕ) : Set H := closedConvexHull ℝ (Set.range fun k : ℕ ↦ (t (n + k) : H))
  have hK_anti {n m : ℕ} (hnm : n ≤ m) : K m ⊆ K n := (closedConvexHull ℝ).monotone <| by
    rintro _ ⟨k, rfl⟩; exact ⟨m - n + k, by dsimp; rw [show n + (m - n + k) = m + k by omega]⟩
  choose p hp_mem hp_min using fun n ↦ exists_norm_eq_iInf_of_complete_convex (⟨(t n : H),
    subset_closedConvexHull ⟨0, rfl⟩⟩ : (K n).Nonempty) isClosed_closedConvexHull.isComplete
    convex_closedConvexHull 0
  have hp_le (n : ℕ) {z : H} (hz : z ∈ K n) : ‖p n‖ ≤ ‖z‖ := by
    have h1 := hp_min n; simp only [zero_sub, norm_neg] at h1
    exact h1 ▸ ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨z, hz⟩ : K n)
  have hs_lp : Tendsto (fun n ↦ ((s n).val : Lp ℝ 2 μ)) atTop (𝓝 u.1) := by
    have hw_eq : J w = u.1 := partEquiv_apply_symm u
    simpa only [J, Function.comp_def, partToLp_coe, hw_eq] using
      J.continuous.continuousAt.tendsto.comp hs_lim
  have ht_lp : Tendsto (fun n ↦ ((t n).val : Lp ℝ 2 μ)) atTop (𝓝 (unitCutoffLp u.1)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by
      change ‖unitCutoffLp (s n).val.1 - unitCutoffLp u.1‖ ≤ ‖(s n).val.1 - u.1‖
      rw [unitCutoffLp_eq_lipLp, unitCutoffLp_eq_lipLp]; exact norm_lipLp_sub_le _ _ _ _ _ _)
      (tendsto_iff_norm_sub_tendsto_zero.mp hs_lp)
  have ht_bd_s (n : ℕ) : ‖(t n : H)‖ ≤ ‖(s n : H)‖ := by
    rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    nlinarith [prePartH_norm_sq (t n), prePartH_norm_sq (s n), (ht_mem n).2,
      norm_unitCutoffLp_le (s n).val.1, norm_nonneg (t n), norm_nonneg (s n),
      norm_nonneg ((t n).val : Lp ℝ 2 μ)]
  obtain ⟨Bs, hBs⟩ := hs_lim.cauchySeq.isBounded_range.subset_closedBall 0
  have hp_norm_conv : CauchySeq fun n ↦ ‖p n‖ ^ 2 := (tendsto_atTop_ciSup (fun _ _ hnm ↦
    pow_le_pow_left₀ (norm_nonneg _) (hp_le _ (hK_anti hnm (hp_mem _))) 2) ⟨Bs ^ 2, by
      rintro _ ⟨n, rfl⟩
      have hns : ‖(s n : H)‖ ≤ Bs := by simpa [dist_zero_right] using hBs (Set.mem_range_self n)
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((hp_le n (subset_closedConvexHull ⟨0, rfl⟩)).trans ((ht_bd_s n).trans hns)) 2⟩).cauchySeq
  have hp_cau : CauchySeq p := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hp_norm_conv (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; wlog hnm : n ≤ m generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hnm)
    have hple := hp_le n (convex_closedConvexHull (hp_mem n) (hK_anti hnm (hp_mem m))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by positivity)] at hple
    have hd : |‖p m‖ ^ 2 - ‖p n‖ ^ 2| < ε ^ 2 / 2 := by simpa [Real.dist_eq] using hN m hm n hn
    have hsq : ‖p m - p n‖ ^ 2 < ε ^ 2 := by
      rw [norm_sub_rev]
      nlinarith [parallelogram_law_with_norm ℝ (p n) (p m),
        (le_abs_self (‖p m‖ ^ 2 - ‖p n‖ ^ 2)).trans_lt hd, norm_nonneg (p n),
        norm_nonneg (p n + p m)]
    rw [dist_eq_norm]; nlinarith [norm_nonneg (p m - p n)]
  obtain ⟨p_lim, hp_lim⟩ := cauchySeq_tendsto_of_complete hp_cau
  have hJp_eq : J p_lim = unitCutoffLp u.1 := sub_eq_zero.mp <| norm_eq_zero.mp <| le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_lp ε hε
      have hK_sub : K N ⊆ J ⁻¹' Metric.closedBall (unitCutoffLp u.1) ε := closedConvexHull_min
        (by
          rintro _ ⟨k, rfl⟩
          simpa [J, partToLp_coe] using (hN (N + k) (Nat.le_add_right N k)).le)
        ((convex_closedBall _ _).linear_preimage J.toLinearMap)
        (Metric.isClosed_closedBall.preimage J.continuous)
      simpa [dist_eq_norm] using hK_sub (isClosed_closedConvexHull.mem_of_tendsto hp_lim
        (eventually_atTop.mpr ⟨N, fun m hm ↦ hK_anti hm (hp_mem m)⟩))) (norm_nonneg _)
  refine ⟨⟨unitCutoffLp u.1, ⟨p_lim, hJp_eq⟩⟩, unitCutoffLp_coeFn u.1, ?_⟩
  have hp_inv : (partEquiv Q φ hφ0 hφ1).symm ⟨unitCutoffLp u.1, ⟨p_lim, hJp_eq⟩⟩ = p_lim :=
    partToLp_inj (by rw [partEquiv_apply_symm, hJp_eq])
  change inner ℝ ((partEquiv Q φ hφ0 hφ1).symm ⟨unitCutoffLp u.1, _⟩) _ -
    inner ℝ (unitCutoffLp u.1) (unitCutoffLp u.1) ≤ inner ℝ w w - inner ℝ u.1 u.1
  simp_rw [hp_inv, real_inner_self_eq_norm_sq]
  refine le_of_tendsto_of_tendsto ((hp_lim.norm.pow 2).sub (ht_lp.norm.pow 2))
    ((hs_lim.norm.pow 2).sub (hs_lp.norm.pow 2)) (Eventually.of_forall fun n ↦ ?_)
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hp_le n (subset_closedConvexHull ⟨0, rfl⟩)) 2
  dsimp only; simp only [add_zero] at h1
  rw [UniformSpace.Completion.norm_coe, prePartH_norm_sq] at h1 ⊢; linarith [(ht_mem n).2]

private def partClosed (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) : ClosedMarkovForm μ where
  domain := PartDom Q φ hφ0 hφ1; form := partBilin Q φ hφ0 hφ1
  nonneg := partBilin_nonneg; complete := partClosed_complete; markov := partClosed_markov
  symm u v := by
    change inner ℝ ((partEquiv Q φ hφ0 hφ1).symm u) _ - inner ℝ (u : Lp ℝ 2 μ) v.1 =
      inner ℝ ((partEquiv Q φ hφ0 hφ1).symm v) _ - inner ℝ (v : Lp ℝ 2 μ) u.1
    rw [real_inner_comm ((partEquiv Q φ hφ0 hφ1).symm v), real_inner_comm v.1]

private lemma partClosed_form_eq (f g : Q.prePartDomain φ hφ0 hφ1)
    (hf : f.1 ∈ (partClosed Q φ hφ0 hφ1).domain) (hg : g.1 ∈ (partClosed Q φ hφ0 hφ1).domain) :
    (partClosed Q φ hφ0 hφ1).form ⟨f.1, hf⟩ ⟨g.1, hg⟩ = Q.prePartForm φ hφ0 hφ1 f g := by
  have hinv (x : Q.prePartDomain φ hφ0 hφ1) (hx : x.1 ∈ (partClosed Q φ hφ0 hφ1).domain) :
      (partEquiv Q φ hφ0 hφ1).symm ⟨x.1, hx⟩ = ((⟨x⟩ : PrePartH Q φ hφ0 hφ1) : PartH Q φ hφ0 hφ1) :=
    partToLp_inj (by rw [partEquiv_apply_symm, partToLp_coe])
  change inner ℝ ((partEquiv Q φ hφ0 hφ1).symm ⟨f.1, hf⟩) ((partEquiv Q φ hφ0 hφ1).symm
    ⟨g.1, hg⟩) - inner ℝ f.1 g.1 = _
  rw [hinv f hf, hinv g hg, UniformSpace.Completion.inner_coe]
  change Q.prePartForm φ hφ0 hφ1 f g + inner ℝ f.1 g.1 - inner ℝ f.1 g.1 = _; ring

private lemma dense_partClosed_dom : Dense ((partClosed Q φ hφ0 hφ1).domain : Set (Lp ℝ 2 μ)) :=
  fun x ↦ closure_minimal (fun u hu ↦ mem_closure_of_tendsto (tendsto_clampLp u)
    (Eventually.of_forall fun n ↦ by
      let hn : clampLp (n : ℝ) n.cast_nonneg u ∈ Q.prePartDomain φ hφ0 hφ1 :=
        mem_prePartDomain_iff.mpr ⟨memLp_top_clampLp n.cast_nonneg u, Q.mul_mem_of_memLp_top
          (Q.normal_contraction_mem_domain ⟨u, hu⟩ (clampReal_zero n.cast_nonneg) (clampReal_lip n)
            (clampLp_coeFn n.cast_nonneg u)).1 φ.2 (memLp_top_clampLp n.cast_nonneg u)
          (memLp_top_of_nonneg_le_one hφ0 hφ1) (mulLpOfMemLpTop_coeFn _ _ _)⟩
      exact ⟨((⟨⟨_, hn⟩⟩ : PrePartH Q φ hφ0 hφ1) : PartH Q φ hφ0 hφ1), partToLp_coe ⟨⟨_, hn⟩⟩⟩))
    isClosed_closure (Q.dense_domain x)
end CompletionConstruction

/-- The localized truncated Dirichlet form `Q_φ` obtained as the closure of
`Q.prePartForm φ hφ0 hφ1` (`[S18, Prop 2.1]`). -/
def partForm (Q : DirichletForm μ) (φ : Q.domain) (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ))
    (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) : DirichletForm μ where
  toClosedMarkovForm := partClosed Q φ hφ0 hφ1; dense_domain := dense_partClosed_dom

/-- The pre-domain `Q.prePartDomain φ hφ0 hφ1` is contained in `(Q.partForm φ hφ0 hφ1).domain`. -/
theorem prePartDomain_le_partForm_domain (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) :
    Q.prePartDomain φ hφ0 hφ1 ≤ (Q.partForm φ hφ0 hφ1).domain := fun f hf ↦
  ⟨(⟨⟨f, hf⟩⟩ : PrePartH Q φ hφ0 hφ1), partToLp_coe ⟨⟨f, hf⟩⟩⟩

/-- On `Q.prePartDomain φ hφ0 hφ1`, `Q.partForm` agrees with `Q.prePartForm`. -/
theorem partForm_form_eq_prePartForm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f g : Q.prePartDomain φ hφ0 hφ1) :
    (Q.partForm φ hφ0 hφ1).form ⟨f.1, Q.prePartDomain_le_partForm_domain φ hφ0 hφ1 f.2⟩
      ⟨g.1, Q.prePartDomain_le_partForm_domain φ hφ0 hφ1 g.2⟩ = Q.prePartForm φ hφ0 hφ1 f g :=
  partClosed_form_eq f g _ _

/-- Bounded-domain characterization (`[S18, Prop 2.1(a)]`):
`(Q.partForm φ).domain ∩ L^∞(μ) = Q.prePartDomain φ`. -/
theorem mem_partForm_domain_iff_of_memLp_top (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {u : Lp ℝ 2 μ} (hu_top : MemLp (u : X → ℝ) ⊤ μ) :
    u ∈ (Q.partForm φ hφ0 hφ1).domain ↔ u ∈ Q.prePartDomain φ hφ0 hφ1 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ Q.prePartDomain_le_partForm_domain φ hφ0 hφ1 hu⟩
  obtain ⟨s, hs_lim⟩ := exists_seq_dense ((partEquiv Q φ hφ0 hφ1).symm ⟨u, hu⟩)
    (UniformSpace.Completion.denseRange_coe (α := PrePartH Q φ hφ0 hφ1))
  have hs_lp : Tendsto (fun n ↦ ((s n).val : Lp ℝ 2 μ)) atTop (𝓝 u) := by
    simpa only [Function.comp_def, partToLp_coe, partEquiv_apply_symm (Q := Q) (φ := φ)
      (hφ0 := hφ0) (hφ1 := hφ1) ⟨u, hu⟩] using
      (partToLp Q φ hφ0 hφ1).continuous.continuousAt.tendsto.comp hs_lim
  obtain ⟨B, hB⟩ := hs_lim.cauchySeq.isBounded_range.subset_closedBall 0
  have hs_bd (n : ℕ) : Q.prePartForm φ hφ0 hφ1 (s n).val (s n).val ≤ B ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [dist_zero_right] using hB (Set.mem_range_self n)) 2
    rw [prePartH_norm_sq] at hsq; linarith [sq_nonneg ‖((s n).val.1 : Lp ℝ 2 μ)‖]
  set M := (eLpNorm (u : X → ℝ) ⊤ μ).toReal; have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have h_ex (n : ℕ) := prePart_clamp (s n).val hM
  let a (n : ℕ) : Q.domain := ⟨mulLpOfMemLpTop (clampLp M hM (s n).val.1) φ.1
    (memLp_top_of_nonneg_le_one hφ0 hφ1), (mem_prePartDomain_iff.mp (h_ex n).1).2⟩
  have ha_bd (n : ℕ) : Q.form (a n) (a n) ≤ 2 * B ^ 2 + 4 * M ^ 2 * Q.form φ φ := by
    have h1 := Q.form_mul_le_prePartForm φ hφ0 hφ1 ⟨clampLp M hM (s n).val.1, (h_ex n).1⟩
      hM (ae_clampLp_abs_le hM (s n).val.1)
    change Q.form (a n) (a n) ≤ _ at h1; linarith [(h_ex n).2, hs_bd n]
  exact mem_prePartDomain_iff.mpr ⟨hu_top, (Q.mem_domain_and_form_le_of_tendsto_Lp (s := a)
    (tendsto_mulLp_right (tendsto_clampLp_lim hs_lp hM (ae_abs_le_eLpNorm_top hu_top))
      (memLp_top_of_nonneg_le_one hφ0 hφ1) zero_le_one (ae_abs_le_one hφ0 hφ1)) ha_bd).1⟩

/-- Agreement of `(Q.partForm φ).form` with `Q.prePartForm` on bounded domain elements. -/
theorem partForm_form_eq_of_memLp_top (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {f g : Lp ℝ 2 μ} (hf : f ∈ (Q.partForm φ hφ0 hφ1).domain)
    (hg : g ∈ (Q.partForm φ hφ0 hφ1).domain)
    (hf_top : MemLp (f : X → ℝ) ⊤ μ) (hg_top : MemLp (g : X → ℝ) ⊤ μ) :
    (Q.partForm φ hφ0 hφ1).form ⟨f, hf⟩ ⟨g, hg⟩ = Q.prePartForm φ hφ0 hφ1
      ⟨f, (Q.mem_partForm_domain_iff_of_memLp_top φ hφ0 hφ1 hf_top).mp hf⟩
      ⟨g, (Q.mem_partForm_domain_iff_of_memLp_top φ hφ0 hφ1 hg_top).mp hg⟩ :=
  Q.partForm_form_eq_prePartForm φ hφ0 hφ1
    ⟨f, (Q.mem_partForm_domain_iff_of_memLp_top φ hφ0 hφ1 hf_top).mp hf⟩
    ⟨g, (Q.mem_partForm_domain_iff_of_memLp_top φ hφ0 hφ1 hg_top).mp hg⟩

/-- Order monotonicity (`[S18, Prop 2.1(b)]`): `Q ≤ Q.partForm φ`. -/
theorem le_partForm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) :
    Q ≤ Q.partForm φ hφ0 hφ1 := dirichlet_le_of_bounded Q (Q.partForm φ hφ0 hφ1) fun f hf_top ↦
  have hf_pre : f.1 ∈ Q.prePartDomain φ hφ0 hφ1 := mem_prePartDomain_iff.mpr ⟨hf_top,
    Q.mul_mem_of_memLp_top f.2 φ.2 hf_top (memLp_top_of_nonneg_le_one hφ0 hφ1)
      (mulLpOfMemLpTop_coeFn f.1 φ.1 _)⟩
  ⟨Q.prePartDomain_le_partForm_domain φ hφ0 hφ1 hf_pre, by
    rw [Q.partForm_form_eq_prePartForm φ hφ0 hφ1 ⟨f.1, hf_pre⟩ ⟨f.1, hf_pre⟩]
    exact le_of_tendsto_of_tendsto (Q.tendsto_approxPartForm φ hφ0 hφ1 ⟨f.1, hf_pre⟩ ⟨f.1, hf_pre⟩)
      (Q.tendsto_approxForm f f) (Eventually.of_forall fun t ↦
      Q.approxPartForm_le_approxForm_of_dominates (Dominates.refl Q) φ hφ0 hφ1 t.2 f.1)⟩

/-- Antitonicity in the cutoff (`[S18, Prop 2.1(c)]`): `φ ≤ ψ → Q_ψ ≤ Q_φ`. -/
theorem partForm_antitone (Q : DirichletForm μ) {φ ψ : Q.domain}
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφψ : (φ : Lp ℝ 2 μ) ≤ (ψ : Lp ℝ 2 μ))
    (hψ1 : (ψ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) : Q.partForm ψ (hφ0.trans hφψ) hψ1 ≤
    Q.partForm φ hφ0 ((Lp.coeFn_le φ.1 ψ.1).mpr hφψ |>.trans hψ1) := by
  let hφ1 := (Lp.coeFn_le φ.1 ψ.1).mpr hφψ |>.trans hψ1; let hψ0 := hφ0.trans hφψ
  refine dirichlet_le_of_bounded (Q.partForm ψ hψ0 hψ1) (Q.partForm φ hφ0 hφ1) fun f hf_top ↦ ?_
  have hf_ψ := (Q.mem_partForm_domain_iff_of_memLp_top ψ hψ0 hψ1 hf_top).mp f.2
  obtain ⟨_, C, hC⟩ := Q.mem_prePartDomain_iff_bddAbove_approxPartForm.mp hf_ψ
  have hf_φ : f.1 ∈ Q.prePartDomain φ hφ0 hφ1 := Q.mem_prePartDomain_iff_bddAbove_approxPartForm.mpr
    ⟨hf_top, ⟨C, by rintro _ ⟨t, rfl⟩; exact
      (Q.approxPartForm_mono_cutoff hφ0 hφψ hψ1 t.2 f.1).trans (hC ⟨t, rfl⟩)⟩⟩
  refine ⟨Q.prePartDomain_le_partForm_domain φ hφ0 hφ1 hf_φ, ?_⟩
  rw [Q.partForm_form_eq_prePartForm φ hφ0 hφ1 ⟨f.1, hf_φ⟩ ⟨f.1, hf_φ⟩,
    Q.partForm_form_eq_of_memLp_top ψ hψ0 hψ1 f.2 f.2 hf_top hf_top]
  exact le_of_tendsto_of_tendsto (Q.tendsto_approxPartForm φ hφ0 hφ1 ⟨f.1, hf_φ⟩ ⟨f.1, hf_φ⟩)
    (Q.tendsto_approxPartForm ψ hψ0 hψ1 ⟨f.1, hf_ψ⟩ ⟨f.1, hf_ψ⟩)
    (Eventually.of_forall fun t ↦ Q.approxPartForm_mono_cutoff hφ0 hφψ hψ1 t.2 f.1)

/-- A `[0, 1]`-bounded cutoff element `φ ∈ Q.domain`. -/
@[ext]
structure Cutoff (Q : DirichletForm μ) where
  /-- Underlying domain element. -/
  val : Q.domain
  /-- Pointwise nonnegativity `0 ≤ val`. -/
  nonneg : 0 ≤ (val : Lp ℝ 2 μ)
  /-- Pointwise upper bound `val ≤ 1` almost everywhere. -/
  le_one : (val : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)

namespace Cutoff
instance {Q : DirichletForm μ} : Zero Q.Cutoff where
  zero := ⟨0, le_rfl, (Lp.coeFn_zero ℝ 2 μ).mono fun _ hx ↦ by
    rw [Pi.one_apply]; change ((0 : Lp ℝ 2 μ) : X → ℝ) _ ≤ 1; rw [hx, Pi.zero_apply]; norm_num⟩

instance {Q : DirichletForm μ} : Inhabited Q.Cutoff := ⟨0⟩

instance {Q : DirichletForm μ} : PartialOrder Q.Cutoff where
  le c₁ c₂ := (c₁.val : Lp ℝ 2 μ) ≤ (c₂.val : Lp ℝ 2 μ)
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm _ _ h1 h2 := Cutoff.ext (Subtype.ext (le_antisymm h1 h2))

instance {Q : DirichletForm μ} : SemilatticeSup Q.Cutoff where
  sup c₁ c₂ := ⟨⟨(c₁.val : Lp ℝ 2 μ) ⊔ (c₂.val : Lp ℝ 2 μ), by
    have heq : (c₁.val : Lp ℝ 2 μ) ⊔ (c₂.val : Lp ℝ 2 μ) =
        ((c₁.val - c₂.val).1 ⊔ 0) + c₂.val.1 := Lp.ext <| by
      filter_upwards [Lp.coeFn_sup c₁.val.1 c₂.val.1, Lp.coeFn_add ((c₁.val - c₂.val).1 ⊔ 0)
        c₂.val.1, Lp.coeFn_sup (c₁.val - c₂.val).1 0, Lp.coeFn_sub c₁.val.1 c₂.val.1,
        Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3 h4 hz
      rw [h1, Pi.sup_apply, h2, Pi.add_apply, h3, Pi.sup_apply, hz, Pi.zero_apply]
      change max (c₁.val.1 x) (c₂.val.1 x) = max ((c₁.val - c₂.val).1 x) 0 + c₂.val.1 x
      rw [show (c₁.val - c₂.val).1 x = (c₁.val.1 - c₂.val.1) x from rfl, h4, Pi.sub_apply,
        max_add, sub_add_cancel, zero_add]
    rw [heq]; exact Q.domain.add_mem (Q.posPart_mem_domain _) c₂.val.2⟩,
    le_sup_of_le_left c₁.nonneg, (Lp.coeFn_sup c₁.val.1 c₂.val.1 |>.and
      (c₁.le_one.and c₂.le_one)).mono fun _ ⟨hs, h1, h2⟩ ↦ by
      rw [hs, Pi.sup_apply, Pi.one_apply]; rw [Pi.one_apply] at h1 h2; exact max_le h1 h2⟩
  le_sup_left _ _ := _root_.le_sup_left (α := Lp ℝ 2 μ)
  le_sup_right _ _ := _root_.le_sup_right (α := Lp ℝ 2 μ)
  sup_le _ _ _ := _root_.sup_le (α := Lp ℝ 2 μ)

/-- The closed truncated Dirichlet form `Q.partForm c.val c.nonneg c.le_one` for `c : Q.Cutoff`. -/
@[expose] def partForm {Q : DirichletForm μ} (c : Q.Cutoff) : DirichletForm μ :=
  Q.partForm c.val c.nonneg c.le_one

private lemma partForm_mono {Q : DirichletForm μ} {c₁ c₂ : Q.Cutoff} (h : c₁ ≤ c₂) :
    c₂.partForm ≤ c₁.partForm := Q.partForm_antitone c₁.nonneg h c₂.le_one

private lemma partForm_form {Q : DirichletForm μ} (c : Q.Cutoff) {f g : Lp ℝ 2 μ}
    (hf : f ∈ c.partForm.domain) (hg : g ∈ c.partForm.domain) : c.partForm.form ⟨f, hf⟩ ⟨g, hg⟩ =
    (Q.partForm c.val c.nonneg c.le_one).form ⟨f, hf⟩ ⟨g, hg⟩ := rfl
end Cutoff

private def ampSubmod (Q : DirichletForm μ) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {u : Lp ℝ 2 μ | ∃ h : ∀ c : Q.Cutoff, u ∈ c.partForm.domain,
    BddAbove (Set.range fun c : Q.Cutoff ↦ c.partForm.form ⟨u, h c⟩ ⟨u, h c⟩)}
  zero_mem' := ⟨fun c ↦ c.partForm.domain.zero_mem, ⟨0, by
    rintro _ ⟨c, rfl⟩; change c.partForm.form 0 0 ≤ 0; simp⟩⟩
  add_mem' {a b} := fun ⟨haD, Ba, hBa⟩ ⟨hbD, Bb, hBb⟩ ↦
    ⟨fun c ↦ c.partForm.domain.add_mem (haD c) (hbD c), ⟨2 * Ba + 2 * Bb, by
      rintro _ ⟨c, rfl⟩
      change c.partForm.form (⟨a, haD c⟩ + ⟨b, hbD c⟩) (⟨a, haD c⟩ + ⟨b, hbD c⟩) ≤ _
      linarith [bilin_add_sub_eq c.partForm.form c.partForm.symm ⟨a, haD c⟩ ⟨b, hbD c⟩,
        c.partForm.nonneg (⟨a, haD c⟩ - ⟨b, hbD c⟩), hBa ⟨c, rfl⟩, hBb ⟨c, rfl⟩]⟩⟩
  smul_mem' r {a} := fun ⟨haD, Ba, hBa⟩ ↦
    ⟨fun c ↦ c.partForm.domain.smul_mem r (haD c), ⟨r ^ 2 * Ba, by
      rintro _ ⟨c, rfl⟩; change c.partForm.form (r • ⟨a, haD c⟩) (r • ⟨a, haD c⟩) ≤ _
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left (hBa ⟨c, rfl⟩) (sq_nonneg r)⟩⟩

private abbrev AmpDom (Q : DirichletForm μ) := ampSubmod Q

private def ampQuad (Q : DirichletForm μ) (u : AmpDom Q) : ℝ :=
  ⨆ c : Q.Cutoff, c.partForm.form ⟨u.1, u.2.choose c⟩ ⟨u.1, u.2.choose c⟩

private lemma tendsto_ampQuad (Q : DirichletForm μ) (u : AmpDom Q) :
    Tendsto (fun c : Q.Cutoff ↦ c.partForm.form ⟨u.1, u.2.choose c⟩ ⟨u.1, u.2.choose c⟩)
      atTop (𝓝 (ampQuad Q u)) :=
  tendsto_atTop_ciSup (fun _ _ h ↦ (DirichletForm.le_iff.mp (Cutoff.partForm_mono h)).2 ⟨u.1, _⟩)
    u.2.choose_spec

private lemma tendsto_ampBilin (Q : DirichletForm μ) (u v : AmpDom Q) :
    Tendsto (fun c : Q.Cutoff ↦ c.partForm.form ⟨u.1, u.2.choose c⟩ ⟨v.1, v.2.choose c⟩)
      atTop (𝓝 ((ampQuad Q (u + v) - ampQuad Q (u - v)) / 4)) := by
  simp_rw [fun c : Q.Cutoff ↦ c.partForm.polarization ⟨u.1, u.2.choose c⟩ ⟨v.1, v.2.choose c⟩]
  exact ((tendsto_ampQuad Q (u + v)).sub (tendsto_ampQuad Q (u - v))).div_const 4

private def ampBilin (Q : DirichletForm μ) : AmpDom Q →ₗ[ℝ] AmpDom Q →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (ampQuad Q (u + v) - ampQuad Q (u - v)) / 4)
    (fun u₁ u₂ v ↦ tendsto_nhds_unique (tendsto_ampBilin Q (u₁ + u₂) v) <|
      ((tendsto_ampBilin Q u₁ v).add (tendsto_ampBilin Q u₂ v)).congr fun c ↦ by
        change _ = c.partForm.form (⟨u₁.1, u₁.2.choose c⟩ + ⟨u₂.1, u₂.2.choose c⟩) _
        rw [map_add, LinearMap.add_apply])
    (fun r u v ↦ tendsto_nhds_unique (tendsto_ampBilin Q (r • u) v) <|
      ((tendsto_const_nhds (x := r)).mul (tendsto_ampBilin Q u v)).congr fun c ↦ by
        change _ = c.partForm.form (r • ⟨u.1, u.2.choose c⟩) _
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun u v₁ v₂ ↦ tendsto_nhds_unique (tendsto_ampBilin Q u (v₁ + v₂)) <|
      ((tendsto_ampBilin Q u v₁).add (tendsto_ampBilin Q u v₂)).congr fun c ↦ by
        change _ = c.partForm.form _ (⟨v₁.1, v₁.2.choose c⟩ + ⟨v₂.1, v₂.2.choose c⟩); rw [map_add])
    (fun r u v ↦ tendsto_nhds_unique (tendsto_ampBilin Q u (r • v)) <|
      ((tendsto_const_nhds (x := r)).mul (tendsto_ampBilin Q u v)).congr fun c ↦ by
        change _ = c.partForm.form _ (r • ⟨v.1, v.2.choose c⟩); rw [map_smul, smul_eq_mul])

private lemma ampBilin_self (Q : DirichletForm μ) (u : AmpDom Q) : ampBilin Q u u = ampQuad Q u :=
  tendsto_nhds_unique (tendsto_ampBilin Q u u) (tendsto_ampQuad Q u)

private lemma ampBilin_nonneg (Q : DirichletForm μ) (u : AmpDom Q) : 0 ≤ ampBilin Q u u :=
  (ampBilin_self Q u).symm ▸ ge_of_tendsto (tendsto_ampQuad Q u)
    (Eventually.of_forall fun c ↦ c.partForm.nonneg ⟨u.1, u.2.choose c⟩)

private lemma ampBilin_symm (Q : DirichletForm μ) (u v : AmpDom Q) :
    ampBilin Q u v = ampBilin Q v u := tendsto_nhds_unique (tendsto_ampBilin Q u v) <| by
  simp_rw [fun c : Q.Cutoff ↦ c.partForm.symm ⟨u.1, u.2.choose c⟩ ⟨v.1, v.2.choose c⟩]
  exact tendsto_ampBilin Q v u

private lemma ampClosed_complete (Q : DirichletForm μ) (s : ℕ → AmpDom Q)
    (hs_cau : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ‖(s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ)‖ ^ 2 +
      ampBilin Q (s m - s n) (s m - s n) < ε) : ∃ u : AmpDom Q,
      Tendsto (fun n ↦ ‖(s n : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 +
        ampBilin Q (s n - u) (s n - u)) atTop (𝓝 0) := by
  have hc : CauchySeq (fun n ↦ (s n : Lp ℝ 2 μ)) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hs_cau (ε ^ 2) (sq_pos_of_pos hε); refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]; nlinarith [hN m hm n hn, ampBilin_nonneg Q (s m - s n),
      norm_nonneg ((s m : Lp ℝ 2 μ) - (s n : Lp ℝ 2 μ))]
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hc; obtain ⟨N₀, hN₀⟩ := hs_cau 1 one_pos
  let R : ℝ := 2 + 2 * ampQuad Q (s N₀) + ∑ k ∈ Finset.range N₀, ampQuad Q (s k)
  have hQ_bd (n : ℕ) : ampQuad Q (s n) ≤ R := by
    have hnn (k : ℕ) : 0 ≤ ampQuad Q (s k) := ampBilin_self Q (s k) ▸ ampBilin_nonneg Q (s k)
    by_cases hn : n < N₀
    · linarith [Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_range.mpr hn), hnn N₀]
    · have hid := bilin_add_sub_eq (ampBilin Q) (ampBilin_symm Q) (s n - s N₀) (s N₀)
      simp only [sub_add_cancel, ampBilin_self] at hid
      linarith [hN₀ n (not_lt.mp hn) N₀ le_rfl, (ampBilin_self Q (s n - s N₀)).symm,
        (ampBilin_self Q (s n - s N₀ - s N₀)).symm ▸ ampBilin_nonneg Q (s n - s N₀ - s N₀),
        sq_nonneg ‖(s n : Lp ℝ 2 μ) - (s N₀ : Lp ℝ 2 μ)‖,
        Finset.sum_nonneg fun k (_ : k ∈ Finset.range N₀) ↦ hnn k]
  have hu_c (c : Q.Cutoff) : ∃ hc : u₀ ∈ c.partForm.domain, c.partForm.form ⟨u₀, hc⟩ ⟨u₀, hc⟩ ≤ R :=
    c.partForm.mem_domain_and_form_le_of_tendsto_Lp (s := fun n ↦ ⟨(s n).1, (s n).2.choose c⟩) hu₀
      fun n ↦ (le_ciSup (s n).2.choose_spec c).trans (hQ_bd n)
  let u : AmpDom Q := ⟨u₀, fun c ↦ (hu_c c).1, ⟨R, by rintro _ ⟨c, rfl⟩; exact (hu_c c).2⟩⟩
  refine ⟨u, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hs_cau (ε / 3) (by positivity); refine ⟨N, fun m hm ↦ ?_⟩
  have hlim : Tendsto (fun k ↦ (s m : Lp ℝ 2 μ) - (s (k + N) : Lp ℝ 2 μ)) atTop
      (𝓝 ((s m : Lp ℝ 2 μ) - u₀)) := tendsto_const_nhds.sub (hu₀.comp (tendsto_add_atTop_nat N))
  have hnorm_le : ‖(s m : Lp ℝ 2 μ) - (u : Lp ℝ 2 μ)‖ ^ 2 ≤ ε / 3 := le_of_tendsto
    (hlim.norm.pow 2) (Eventually.of_forall fun k ↦ by
      linarith [hN m hm (k + N) (Nat.le_add_left N k), ampBilin_nonneg Q (s m - s (k + N))])
  have hform_le : ampBilin Q (s m - u) (s m - u) ≤ ε / 3 := ampBilin_self Q _ ▸ ciSup_le fun c ↦
    (c.partForm.mem_domain_and_form_le_of_tendsto_Lp (s := fun k ↦
      (⟨(s m - s (k + N)).1, (s m - s (k + N)).2.choose c⟩ : c.partForm.domain)) hlim fun k ↦ by
        have hs := (le_ciSup (s m - s (k + N)).2.choose_spec c).trans_eq (ampBilin_self Q _).symm
        linarith [hN m hm (k + N) (Nat.le_add_left N k),
          sq_nonneg ‖(s m : Lp ℝ 2 μ) - (s (k + N) : Lp ℝ 2 μ)‖]).2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (sq_nonneg _) (ampBilin_nonneg Q _))]
  linarith

private lemma ampClosed_markov (Q : DirichletForm μ) (u : AmpDom Q) :
    ∃ u_star : AmpDom Q, (u_star : Lp ℝ 2 μ) =ᵐ[μ] (fun x ↦ unitCutoff ((u : Lp ℝ 2 μ) x)) ∧
      ampBilin Q u_star u_star ≤ ampBilin Q u u := by
  have hc (c : Q.Cutoff) : ∃ hc : unitCutoffLp u.1 ∈ c.partForm.domain,
      c.partForm.form ⟨unitCutoffLp u.1, hc⟩ ⟨unitCutoffLp u.1, hc⟩ ≤
        c.partForm.form ⟨u.1, u.2.choose c⟩ ⟨u.1, u.2.choose c⟩ := by
    obtain ⟨u_star, h_ae, hle⟩ := c.partForm.markov ⟨u.1, u.2.choose c⟩
    have heq : u_star.1 = unitCutoffLp u.1 := Lp.ext (h_ae.trans (unitCutoffLp_coeFn u.1).symm)
    exact ⟨heq ▸ u_star.2, by rwa [show (⟨unitCutoffLp u.1, heq ▸ u_star.2⟩ : c.partForm.domain) =
      u_star from Subtype.ext heq.symm]⟩
  refine ⟨⟨unitCutoffLp u.1, fun c ↦ (hc c).1, ⟨ampQuad Q u, fun _ ⟨c, h⟩ ↦
    h ▸ (hc c).2.trans (le_ciSup u.2.choose_spec c)⟩⟩, unitCutoffLp_coeFn u.1, ?_⟩
  rw [ampBilin_self, ampBilin_self]
  exact ciSup_le fun c ↦ (hc c).2.trans (le_ciSup u.2.choose_spec c)

private def ampClosed (Q : DirichletForm μ) : ClosedMarkovForm μ where
  domain := AmpDom Q; form := ampBilin Q; symm := ampBilin_symm Q; nonneg := ampBilin_nonneg Q
  complete := ampClosed_complete Q; markov := ampClosed_markov Q

private lemma dom_le_ampDom (Q : DirichletForm μ) (u : Q.domain) :
    ∃ hu : u.1 ∈ AmpDom Q, ampBilin Q ⟨u.1, hu⟩ ⟨u.1, hu⟩ ≤ Q.form u u :=
  have hc (c : Q.Cutoff) := DirichletForm.le_iff.mp (Q.le_partForm c.val c.nonneg c.le_one)
  ⟨⟨fun c ↦ (hc c).1 u.2, ⟨Q.form u u, by rintro _ ⟨c, rfl⟩; exact (hc c).2 u⟩⟩, by
    rw [ampBilin_self]; exact ciSup_le fun c ↦ (hc c).2 u⟩

/-- The active main part `Q^{(M)}` of a Dirichlet form `Q` (`[S18, Thm 3.6 & 3.19]`), defined as
the monotone supremum of the truncated forms `Q_c` over all bounded cutoffs `c ∈ Q.Cutoff`. -/
def activeMainPart (Q : DirichletForm μ) : DirichletForm μ where
  toClosedMarkovForm := ampClosed Q
  dense_domain := Q.dense_domain.mono fun _ hu ↦ (dom_le_ampDom Q ⟨_, hu⟩).1

/-- Domain membership characterization for `Q.activeMainPart`. -/
theorem mem_activeMainPart_domain_iff (Q : DirichletForm μ) {u : Lp ℝ 2 μ} :
    u ∈ Q.activeMainPart.domain ↔ ∃ h : ∀ c : Q.Cutoff, u ∈ c.partForm.domain,
      BddAbove (Set.range fun c : Q.Cutoff ↦ c.partForm.form ⟨u, h c⟩ ⟨u, h c⟩) := Iff.rfl

/-- Diagonal energy formula `Q.activeMainPart.form u u = ⨆ c, c.partForm.form u u`. -/
theorem activeMainPart_form_self_eq (Q : DirichletForm μ) (u : Q.activeMainPart.domain) :
    Q.activeMainPart.form u u =
      ⨆ c : Q.Cutoff, c.partForm.form ⟨u.1, (Q.mem_activeMainPart_domain_iff.mp u.2).choose c⟩
        ⟨u.1, (Q.mem_activeMainPart_domain_iff.mp u.2).choose c⟩ := ampBilin_self Q u

/-- Net convergence `c.partForm.form u v → Q.activeMainPart.form u v` along `Q.Cutoff`. -/
theorem activeMainPart_form_eq (Q : DirichletForm μ) (u v : Q.activeMainPart.domain) :
    Tendsto (fun c : Q.Cutoff ↦ c.partForm.form
      ⟨u.1, (Q.mem_activeMainPart_domain_iff.mp u.2).choose c⟩
      ⟨v.1, (Q.mem_activeMainPart_domain_iff.mp v.2).choose c⟩)
      atTop (𝓝 (Q.activeMainPart.form u v)) := tendsto_ampBilin Q u v

/-- Order monotonicity (`[S18, Thm 3.6]`): `Q ≤ Q.activeMainPart`. -/
theorem le_activeMainPart (Q : DirichletForm μ) : Q ≤ Q.activeMainPart :=
  DirichletForm.le_iff.mpr ⟨fun _ hu ↦ (dom_le_ampDom Q ⟨_, hu⟩).1, fun u ↦ (dom_le_ampDom Q u).2⟩

private lemma mulLp_eq_self_ae_one {w ψ : Lp ℝ 2 μ} (hw0 : 0 ≤ w)
    (hψ_top : MemLp (ψ : X → ℝ) ⊤ μ) (hψ : ∀ᵐ x ∂μ, 0 < w x → ψ x = 1) :
    mulLpOfMemLpTop w ψ hψ_top = w := Lp.ext <| by
  filter_upwards [mulLpOfMemLpTop_coeFn w ψ hψ_top, (Lp.coeFn_nonneg w).mpr hw0, hψ]
    with _ h1 h2 h3
  rw [Pi.zero_apply] at h2; rw [h1]; rcases eq_or_lt_of_le h2 with h0 | hpos'
  · rw [← h0, zero_mul]
  · rw [h3 hpos', mul_one]

private lemma isAlgIdeal_amp (Q : DirichletForm μ) :
    IsAlgebraicIdeal Q.domain Q.activeMainPart.domain := by
  refine ⟨Q.le_activeMainPart.1, fun f hf g hg hf_top hg_top fg hfg ↦ ?_⟩
  have hnn {h : Lp ℝ 2 μ} (hh : h ∈ Q.domain) (hh0 : 0 ≤ h) (hh_top : MemLp (h : X → ℝ) ⊤ μ) :
      mulLpOfMemLpTop h g hg_top ∈ Q.domain := by
    let M : ℝ := (eLpNorm (h : X → ℝ) ⊤ μ).toReal + 1; have hpos : 0 < M := by positivity
    let c : Q.Cutoff := ⟨⟨M⁻¹ • h, Q.domain.smul_mem M⁻¹ hh⟩, smul_nonneg (inv_nonneg.mpr hpos.le)
      hh0, (Lp.coeFn_nonneg h |>.mpr hh0 |>.and (ae_abs_le_eLpNorm_top hh_top |>.and
        (Lp.coeFn_smul M⁻¹ h))).mono fun _ ⟨hx0, hxm, hsm⟩ ↦ by
        rw [Pi.zero_apply] at hx0; rw [abs_of_nonneg hx0] at hxm
        rw [Pi.one_apply, hsm, Pi.smul_apply, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)).trans_eq
          (inv_mul_cancel₀ hpos.ne')⟩
    have hg_pre := (Q.mem_partForm_domain_iff_of_memLp_top c.val c.nonneg c.le_one hg_top).mp
      ((Q.mem_activeMainPart_domain_iff.mp hg).choose c)
    have hc_top := memLp_top_of_nonneg_le_one c.nonneg c.le_one
    have heq : mulLpOfMemLpTop h g hg_top = M • mulLpOfMemLpTop g c.val.1 hc_top := Lp.ext <| by
      filter_upwards [mulLpOfMemLpTop_coeFn h g hg_top,
        Lp.coeFn_smul M (mulLpOfMemLpTop g c.val.1 hc_top),
        mulLpOfMemLpTop_coeFn g c.val.1 hc_top, Lp.coeFn_smul M⁻¹ h] with x h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; change _ = M * (g x * (M⁻¹ • h) x)
      rw [h4, Pi.smul_apply, smul_eq_mul]; field_simp [hpos.ne']
    rw [heq]; exact Q.domain.smul_mem M (mem_prePartDomain_iff.mp hg_pre).2
  rw [show fg = mulLpOfMemLpTop f g hg_top from Lp.ext <| (hfg.and (mulLpOfMemLpTop_coeFn f g
    hg_top)).mono fun _ ⟨hx, hy⟩ ↦ hx.trans hy.symm]; nth_rw 1 [lp_eq_pos_sub_neg f]
  rw [← mulLp_sub_left]; exact Q.domain.sub_mem (hnn (Q.posPart_mem_domain ⟨f, hf⟩) le_sup_right
    (memLp_top_sup_zero hf_top)) (hnn (Q.negPart_mem_domain ⟨f, hf⟩) le_sup_right
    (memLp_top_sup_zero (hf_top.neg.ae_eq (Lp.coeFn_neg f).symm)))

private lemma dom_amp_bdd (Q : DirichletForm μ) {a b : Lp ℝ 2 μ}
    (haQ : a ∈ Q.domain) (hbQ : b ∈ Q.domain) (haM : a ∈ Q.activeMainPart.domain)
    (hbM : b ∈ Q.activeMainPart.domain) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha_top : MemLp (a : X → ℝ) ⊤ μ) (hb_top : MemLp (b : X → ℝ) ⊤ μ) :
    Q.activeMainPart.form ⟨a, haM⟩ ⟨b, hbM⟩ ≤ Q.form ⟨a, haQ⟩ ⟨b, hbQ⟩ := by
  have hc (P : DirichletForm μ) (w : P.domain) (n : ℕ) := P.normal_contraction_mem_domain w
    (posShiftReal_zero n) (posShiftReal_lip n) (posShiftLp_coeFn n w.1)
  refine le_of_tendsto_of_tendsto (Q.activeMainPart.tendsto_form_bilin_of_le (tendsto_posShiftLp
    ha0) (tendsto_posShiftLp hb0) (fun n ↦ (hc _ ⟨a, haM⟩ n).2) (fun n ↦ (hc _ ⟨b, hbM⟩ n).2))
    (Q.tendsto_form_bilin_of_le (tendsto_posShiftLp ha0) (tendsto_posShiftLp hb0)
      (fun n ↦ (hc _ ⟨a, haQ⟩ n).2) (fun n ↦ (hc _ ⟨b, hbQ⟩ n).2)) (Eventually.of_forall fun n ↦ ?_)
  let an := posShiftLp n a; let bn := posShiftLp n b
  have han_top := memLp_top_posShiftLp n ha_top; have hbn_top := memLp_top_posShiftLp n hb_top
  have hcn_mem := (Q.normal_contraction_mem_domain (((n : ℝ) + 1) • (⟨a, haQ⟩ + ⟨b, hbQ⟩))
    unitCutoff_zero abs_unitCutoff_sub_le (unitCutoffLp_coeFn _)).1
  let cn : Q.Cutoff := ⟨⟨unitCutoffLp (((n : ℝ) + 1) • (a + b)), hcn_mem⟩,
    unitCutoffLp_nonneg _, unitCutoffLp_le_one _⟩
  refine le_of_tendsto (Q.activeMainPart_form_eq ⟨an, (hc _ ⟨a, haM⟩ n).1⟩
    ⟨bn, (hc _ ⟨b, hbM⟩ n).1⟩) (eventually_atTop.mpr ⟨cn, fun ψ hψ ↦ ?_⟩)
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hψ_ae : ∀ᵐ x ∂μ, (0 < an x ∨ 0 < bn x) → ψ.val.1 x = 1 := by
    filter_upwards [posShiftLp_coeFn n a, posShiftLp_coeFn n b, (Lp.coeFn_nonneg a).mpr ha0,
      (Lp.coeFn_nonneg b).mpr hb0, unitCutoffLp_coeFn (((n : ℝ) + 1) • (a + b)),
      Lp.coeFn_smul ((n : ℝ) + 1) (a + b), Lp.coeFn_add a b,
      (Lp.coeFn_le cn.val.1 ψ.val.1).mpr hψ, ψ.le_one]
      with x ha_ps hb_ps ha_nn hb_nn huc hsm hadd hcnψ hψ1 hab
    rw [Pi.zero_apply] at ha_nn hb_nn; rw [Pi.one_apply] at hψ1
    have hgt : 1 < (((n : ℝ) + 1) • (a + b)) x := by
      rw [hsm, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply]
      have hsum : 1 / ((n : ℝ) + 1) < a x + b x := by
        rcases hab with h | h <;> [rw [ha_ps] at h; rw [hb_ps] at h] <;>
          linarith [(lt_max_iff.mp h).resolve_right (lt_irrefl 0)]
      simpa [one_div, mul_inv_cancel₀ hnpos.ne'] using mul_lt_mul_of_pos_left hsum hnpos
    have h1 : cn.val.1 x = 1 := by
      change unitCutoffLp (((n : ℝ) + 1) • (a + b)) x = 1; rw [huc, unitCutoff_of_one_le hgt.le]
    exact le_antisymm hψ1 (h1 ▸ hcnψ)
  have hψ_top := memLp_top_of_nonneg_le_one ψ.nonneg ψ.le_one
  have hmul_a := mulLp_eq_self_ae_one (posShiftLp_nonneg n a) hψ_top
    (hψ_ae.mono fun _ h hx ↦ h (.inl hx))
  have hmul_b := mulLp_eq_self_ae_one (posShiftLp_nonneg n b) hψ_top
    (hψ_ae.mono fun _ h hx ↦ h (.inr hx))
  let hab_lp := mulLpOfMemLpTop an bn hbn_top
  have hmul_ab := mulLp_eq_self_ae_one (mulLp_nonneg (posShiftLp_nonneg n a)
      (posShiftLp_nonneg n b) hbn_top) hψ_top <| (mulLpOfMemLpTop_coeFn an bn hbn_top |>.and
      ((Lp.coeFn_nonneg an).mpr (posShiftLp_nonneg n a) |>.and hψ_ae)).mono
      fun _ ⟨h1, h2, h4⟩ hpos ↦ by
        rw [Pi.zero_apply] at h2; rw [h1] at hpos
        exact h4 (.inl (lt_of_le_of_ne h2 fun he ↦ by simp [← he] at hpos))
  have hab_D : hab_lp ∈ Q.domain := Q.mul_mem_of_memLp_top (hc _ ⟨a, haQ⟩ n).1
    (hc _ ⟨b, hbQ⟩ n).1 han_top hbn_top (mulLpOfMemLpTop_coeFn an bn hbn_top)
  have htail_nn : 0 ≤ Q.form ⟨hab_lp, hab_D⟩ ψ.val := by
    refine ge_of_tendsto (Q.tendsto_approxForm ⟨hab_lp, hab_D⟩ ψ.val) (Eventually.of_forall
      fun t ↦ ?_)
    rw [Q.approxForm_symm, approxForm_apply, L2.inner_def]
    refine mul_nonneg t.2.le (integral_nonneg_of_ae ?_)
    filter_upwards [Lp.coeFn_sub ψ.val.1 (t.1 • Q.resolvent t.2 ψ.val.1),
      (Q.resolvent_subMarkov t.2 (M := 1) ψ.nonneg ψ.le_one).2, mulLpOfMemLpTop_coeFn an bn hbn_top,
      (Lp.coeFn_nonneg an).mpr (posShiftLp_nonneg n a),
      (Lp.coeFn_nonneg bn).mpr (posShiftLp_nonneg n b), hψ_ae] with _ h1 h3 h4 h5 h6 h7
    rw [Pi.zero_apply] at h5 h6 ⊢; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, h1,
      Pi.sub_apply, h4]; rcases eq_or_lt_of_le h5 with h0 | hpos'
    · rw [← h0, zero_mul, zero_mul]
    · rw [h7 (.inl hpos')]; exact mul_nonneg (mul_nonneg h5 h6) (sub_nonneg.mpr h3)
  have ha_c := (Q.mem_activeMainPart_domain_iff.mp (hc _ ⟨a, haM⟩ n).1).choose ψ
  have hb_c := (Q.mem_activeMainPart_domain_iff.mp (hc _ ⟨b, hbM⟩ n).1).choose ψ
  have ha_pre := (Q.mem_partForm_domain_iff_of_memLp_top ψ.val ψ.nonneg ψ.le_one han_top).mp ha_c
  have hb_pre := (Q.mem_partForm_domain_iff_of_memLp_top ψ.val ψ.nonneg ψ.le_one hbn_top).mp hb_c
  rw [Cutoff.partForm_form ψ ha_c hb_c, Q.partForm_form_eq_of_memLp_top ψ.val ψ.nonneg ψ.le_one
    ha_c hb_c han_top hbn_top, Q.prePartForm_apply,
    show (⟨mulLpOfMemLpTop an ψ.val.1 hψ_top, (mem_prePartDomain_iff.mp ha_pre).2⟩ : Q.domain) =
      ⟨an, (hc _ ⟨a, haQ⟩ n).1⟩ from Subtype.ext hmul_a,
    show (⟨mulLpOfMemLpTop bn ψ.val.1 hψ_top, (mem_prePartDomain_iff.mp hb_pre).2⟩ : Q.domain) =
      ⟨bn, (hc _ ⟨b, hbQ⟩ n).1⟩ from Subtype.ext hmul_b,
    show (⟨mulLpOfMemLpTop hab_lp ψ.val.1 hψ_top, (mem_prePartDomain_iff.mp
      (Q.mul_mem_prePartDomain ha_pre hb_pre)).2⟩ : Q.domain) = ⟨hab_lp, hab_D⟩
      from Subtype.ext hmul_ab]; exact sub_le_self _ htail_nn

private lemma clamp_mem (P : DirichletForm μ) (u : P.domain) (n : ℕ) :
    ∃ h : clampLp (n : ℝ) n.cast_nonneg u.1 ∈ P.domain, P.form ⟨_, h⟩ ⟨_, h⟩ ≤ P.form u u :=
  P.normal_contraction_mem_domain u (clampReal_zero n.cast_nonneg) (clampReal_lip n)
    (clampLp_coeFn n.cast_nonneg u.1)

private lemma tendsto_form_clamp (P : DirichletForm μ) (u v : P.domain) :
    Tendsto (fun n : ℕ ↦ P.form ⟨_, (clamp_mem P u n).1⟩ ⟨_, (clamp_mem P v n).1⟩)
      atTop (𝓝 (P.form u v)) := P.tendsto_form_bilin_of_le (tendsto_clampLp u.1)
  (tendsto_clampLp v.1) (fun n ↦ (clamp_mem P u n).2) (fun n ↦ (clamp_mem P v n).2)

/-- Semigroup domination (`[S18, Thm 3.6 & 3.19]`): `Q.Dominates Q.activeMainPart`. -/
theorem dominates_activeMainPart (Q : DirichletForm μ) : Q.Dominates Q.activeMainPart :=
  (DirichletForm.dominates_iff_isAlgebraicIdeal Q Q.activeMainPart).mpr ⟨Q.isAlgIdeal_amp,
    fun u v hu hv hu0 hv0 ↦ le_of_tendsto_of_tendsto (tendsto_form_clamp Q.activeMainPart
      ⟨u.1, hu⟩ ⟨v.1, hv⟩) (tendsto_form_clamp Q u v) (Eventually.of_forall fun n ↦
      Q.dom_amp_bdd (clamp_mem Q u n).1 (clamp_mem Q v n).1
        (clamp_mem Q.activeMainPart ⟨u.1, hu⟩ n).1 (clamp_mem Q.activeMainPart ⟨v.1, hv⟩ n).1
        (clampLp_nonneg (Nat.cast_nonneg n) hu0) (clampLp_nonneg (Nat.cast_nonneg n) hv0)
        (memLp_top_clampLp (Nat.cast_nonneg n) u.1) (memLp_top_clampLp (Nat.cast_nonneg n) v.1))⟩

/-- Maximality (`[S18, Thm 3.6 & 3.19]`): if `Q.Dominates Q'`, then `Q' ≤ Q.activeMainPart`. -/
theorem le_activeMainPart_of_dominates {Q Q' : DirichletForm μ} (hdom : Q.Dominates Q') :
    Q' ≤ Q.activeMainPart := by
  have hle_c (c : Q.Cutoff) : Q' ≤ c.partForm :=
    dirichlet_le_of_bounded Q' (Q.partForm c.val c.nonneg c.le_one) fun f hf_top ↦
      have hf_pre : f.1 ∈ Q.prePartDomain c.val c.nonneg c.le_one :=
        Q.mem_prePartDomain_iff_bddAbove_approxPartForm.mpr ⟨hf_top, ⟨Q'.form f f, by
          rintro _ ⟨t, rfl⟩; exact (Q.approxPartForm_le_approxForm_of_dominates hdom c.val c.nonneg
            c.le_one t.2 f.1).trans (Q'.approxForm_le_form t.2 f)⟩⟩
      ⟨Q.prePartDomain_le_partForm_domain c.val c.nonneg c.le_one hf_pre, by
        rw [Q.partForm_form_eq_prePartForm c.val c.nonneg c.le_one ⟨f.1, hf_pre⟩ ⟨f.1, hf_pre⟩]
        exact le_of_tendsto_of_tendsto (Q.tendsto_approxPartForm c.val c.nonneg c.le_one
          ⟨f.1, hf_pre⟩ ⟨f.1, hf_pre⟩) (Q'.tendsto_approxForm f f) (Eventually.of_forall fun t ↦
          Q.approxPartForm_le_approxForm_of_dominates hdom c.val c.nonneg c.le_one t.2 f.1)⟩
  have hsub : Q'.domain ≤ Q.activeMainPart.domain := fun u hu ↦
    ⟨fun c ↦ (DirichletForm.le_iff.mp (hle_c c)).1 hu, ⟨Q'.form ⟨u, hu⟩ ⟨u, hu⟩, fun _ ⟨c, hc⟩ ↦
      hc ▸ (DirichletForm.le_iff.mp (hle_c c)).2 ⟨u, hu⟩⟩⟩
  refine DirichletForm.le_iff.mpr ⟨hsub, fun u ↦ ?_⟩
  rw [Q.activeMainPart_form_self_eq]; exact ciSup_le fun c ↦ (DirichletForm.le_iff.mp (hle_c c)).2 u

/-- The killing part `Q^{(k)}(u, v) = Q.form u v - Q.activeMainPart.form u v` on `Q.domain`. -/
def killingPart (Q : DirichletForm μ) : Q.domain →ₗ[ℝ] Q.domain →ₗ[ℝ] ℝ :=
  let ι : Q.domain →ₗ[ℝ] Q.activeMainPart.domain := Submodule.inclusion Q.le_activeMainPart.1
  Q.form - LinearMap.compl₂ (Q.activeMainPart.form.comp ι) ι

@[simp, grind =]
lemma killingPart_apply (Q : DirichletForm μ) (u v : Q.domain) : Q.killingPart u v = Q.form u v -
    Q.activeMainPart.form ⟨u.1, Q.le_activeMainPart.1 u.2⟩ ⟨v.1, Q.le_activeMainPart.1 v.2⟩ := by
  dsimp only [killingPart]; rfl

theorem killingPart_symm (Q : DirichletForm μ) (u v : Q.domain) :
    Q.killingPart u v = Q.killingPart v u := by
  simp only [killingPart_apply, Q.symm u v, Q.activeMainPart.symm]

/-- Positivity of `Q.killingPart` (`[S18, Lem 3.11]`). -/
theorem isPositiveForm_killingPart (Q : DirichletForm μ) : IsPositiveForm Q.killingPart :=
  fun u v hu hv ↦ sub_nonneg.mpr <| ((DirichletForm.dominates_iff_isOrderIdeal Q
    Q.activeMainPart).mp Q.dominates_activeMainPart).2 u v (Q.le_activeMainPart.1 u.2)
    (Q.le_activeMainPart.1 v.2) hu hv

private lemma killing_eq_zero_bdd_disj (Q : DirichletForm μ) {a b : Q.domain}
    (ha0 : 0 ≤ (a : Lp ℝ 2 μ)) (hb0 : 0 ≤ (b : Lp ℝ 2 μ)) (ha_top : MemLp (a.1 : X → ℝ) ⊤ μ)
    (hb_top : MemLp (b.1 : X → ℝ) ⊤ μ) (hab_d : ∀ᵐ x ∂μ, a.1 x * b.1 x = 0) :
    Q.killingPart a b = 0 := by
  refine le_antisymm ?_ (Q.isPositiveForm_killingPart a b ha0 hb0)
  rw [Q.killingPart_apply, sub_nonpos]
  refine ge_of_tendsto (Q.activeMainPart_form_eq ⟨a.1, Q.le_activeMainPart.1 a.2⟩
    ⟨b.1, Q.le_activeMainPart.1 b.2⟩) (Eventually.of_forall fun c ↦ ?_)
  have hc_top := memLp_top_of_nonneg_le_one c.nonneg c.le_one
  have haM := (Q.mem_activeMainPart_domain_iff.mp (Q.le_activeMainPart.1 a.2)).choose c
  have hbM := (Q.mem_activeMainPart_domain_iff.mp (Q.le_activeMainPart.1 b.2)).choose c
  have ha_pre := (Q.mem_partForm_domain_iff_of_memLp_top c.val c.nonneg c.le_one ha_top).mp haM
  have hb_pre := (Q.mem_partForm_domain_iff_of_memLp_top c.val c.nonneg c.le_one hb_top).mp hbM
  have h0 : mulLpOfMemLpTop (mulLpOfMemLpTop a.1 b.1 hb_top) c.val.1 hc_top = 0 := Lp.ext <| by
    filter_upwards [mulLpOfMemLpTop_coeFn (mulLpOfMemLpTop a.1 b.1 hb_top) c.val.1 hc_top,
      mulLpOfMemLpTop_coeFn a.1 b.1 hb_top, hab_d, Lp.coeFn_zero ℝ 2 μ] with _ h1 h2 h3 hz
    rw [h1, h2, h3, zero_mul, hz, Pi.zero_apply]
  let ac : Q.domain := ⟨mulLpOfMemLpTop a.1 c.val.1 hc_top, (mem_prePartDomain_iff.mp ha_pre).2⟩
  let bc : Q.domain := ⟨mulLpOfMemLpTop b.1 c.val.1 hc_top, (mem_prePartDomain_iff.mp hb_pre).2⟩
  have hrem {w : Lp ℝ 2 μ} (hw0 : 0 ≤ w) : 0 ≤ w - mulLpOfMemLpTop w c.val.1 hc_top :=
    (Lp.coeFn_nonneg _).mp <| by
      filter_upwards [Lp.coeFn_sub w _, mulLpOfMemLpTop_coeFn w c.val.1 hc_top,
        (Lp.coeFn_nonneg w).mpr hw0, c.le_one] with _ h1 h2 h3 h4
      rw [Pi.zero_apply, h1, Pi.sub_apply, h2]
      exact sub_nonneg.mpr (mul_le_of_le_one_right h3 h4)
  have h1 : Q.form (a - ac) b ≤ 0 := Q.form_nonpos_of_ae_mul_eq_zero _ _ (hrem ha0) hb0 <| by
    filter_upwards [Lp.coeFn_sub a.1 ac.1, mulLpOfMemLpTop_coeFn a.1 c.val.1 hc_top, hab_d] with
      x h1 h2 h3
    change (a.1 - ac.1) x * b.1 x = 0; rw [h1, Pi.sub_apply]; change (a.1 x - _) * _ = 0
    rw [h2]; linear_combination (1 - c.val.1 x) * h3
  have h2 : Q.form ac (b - bc) ≤ 0 := Q.form_nonpos_of_ae_mul_eq_zero _ _
      (mulLp_nonneg ha0 c.nonneg hc_top) (hrem hb0) <| by
    filter_upwards [Lp.coeFn_sub b.1 bc.1, mulLpOfMemLpTop_coeFn a.1 c.val.1 hc_top,
      mulLpOfMemLpTop_coeFn b.1 c.val.1 hc_top, hab_d] with x h1 h2 h3 h4
    change ac.1 x * (b.1 - bc.1) x = 0; rw [h1, Pi.sub_apply]; change _ * (b.1 x - _) = 0
    rw [h2, h3]; linear_combination c.val.1 x * (1 - c.val.1 x) * h4
  rw [Cutoff.partForm_form c haM hbM, Q.partForm_form_eq_of_memLp_top c.val c.nonneg c.le_one
    haM hbM ha_top hb_top, Q.prePartForm_apply, show (⟨_, (mem_prePartDomain_iff.mp
      (Q.mul_mem_prePartDomain ha_pre hb_pre)).2⟩ : Q.domain) = 0 from Subtype.ext h0,
    map_zero, LinearMap.zero_apply, sub_zero]
  change Q.form a b ≤ Q.form ac bc
  linarith [show Q.form a b - Q.form ac bc = Q.form (a - ac) b + Q.form ac (b - bc) by
    simp only [map_sub, LinearMap.sub_apply]; ring]

/-- Locality of `Q.killingPart` (`[S18, Lem 3.11 & Lem B.1]`). -/
theorem isLocalLpForm_killingPart (Q : DirichletForm μ) : IsLocalLpForm Q.killingPart := by
  have hnn {u v : Q.domain} (hu : 0 ≤ (u : Lp ℝ 2 μ)) (hv : 0 ≤ (v : Lp ℝ 2 μ))
      (hd : ∀ᵐ x ∂μ, (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x = 0) : Q.killingPart u v = 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ Q.killingPart ⟨_, (clamp_mem Q u n).1⟩
        ⟨_, (clamp_mem Q v n).1⟩) atTop (𝓝 (Q.killingPart u v)) := by
      simp_rw [Q.killingPart_apply]
      exact (tendsto_form_clamp Q u v).sub (tendsto_form_clamp Q.activeMainPart
        ⟨u.1, Q.le_activeMainPart.1 u.2⟩ ⟨v.1, Q.le_activeMainPart.1 v.2⟩)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (Q.killing_eq_zero_bdd_disj
      (clampLp_nonneg n.cast_nonneg hu) (clampLp_nonneg n.cast_nonneg hv)
      (memLp_top_clampLp n.cast_nonneg u.1) (memLp_top_clampLp n.cast_nonneg v.1) <|
      (clampLp_coeFn n.cast_nonneg u.1 |>.and (clampLp_coeFn n.cast_nonneg v.1 |>.and hd)).mono
        fun _ ⟨h1, h2, h3⟩ ↦ by rw [h1, h2]; rcases mul_eq_zero.mp h3 with h0 | h0 <;>
          simp [h0, clampReal_zero n.cast_nonneg]).symm)
  intro u v huv
  have hp (su sv : ℝ) (up' vp' : Q.domain) (hu' : up'.1 = (su • u.1) ⊔ 0)
      (hv' : vp'.1 = (sv • v.1) ⊔ 0) : Q.killingPart up' vp' = 0 := hnn (hu' ▸ le_sup_right)
    (hv' ▸ le_sup_right) <| (Lp.coeFn_sup (su • u.1) 0 |>.and (Lp.coeFn_sup (sv • v.1) 0
      |>.and (Lp.coeFn_smul su u.1 |>.and (Lp.coeFn_smul sv v.1 |>.and
      (Lp.coeFn_zero ℝ 2 μ |>.and huv))))).mono fun _ ⟨h1, h2, h3, h4, hz, h5⟩ ↦ by
      simp only [hu', hv', h1, h2, h3, h4, hz, Pi.sup_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]; rcases mul_eq_zero.mp h5 with h0 | h0 <;> simp [h0]
  rw [show u = ⟨u.1 ⊔ 0, Q.posPart_mem_domain u⟩ - ⟨(-u.1) ⊔ 0, Q.negPart_mem_domain u⟩ from
    Subtype.ext (lp_eq_pos_sub_neg u.1), show v = ⟨v.1 ⊔ 0, Q.posPart_mem_domain v⟩ -
    ⟨(-v.1) ⊔ 0, Q.negPart_mem_domain v⟩ from Subtype.ext (lp_eq_pos_sub_neg v.1)]
  simp only [map_sub, LinearMap.sub_apply]
  rw [hp 1 1 _ _ (by simp) (by simp), hp (-1) 1 _ _ (by simp) (by simp),
    hp 1 (-1) _ _ (by simp) (by simp), hp (-1) (-1) _ _ (by simp) (by simp)]; ring

/-- Monotonicity of `Q.killingPart`: `|u| ≤ |v| → Q.killingPart u u ≤ Q.killingPart v v`. -/
theorem isMonotoneLpForm_killingPart (Q : DirichletForm μ) : IsMonotoneLpForm Q.killingPart :=
  (isPositiveForm_and_isLocalLpForm_iff_isMonotoneLpForm Q.killingPart_symm Q.abs_mem_domain).mp
    ⟨Q.isPositiveForm_killingPart, Q.isLocalLpForm_killingPart⟩

/-- Predicate expressing that `Q` has zero killing part (`Q.killingPart = 0`). -/
@[expose] def HasZeroKillingPart (Q : DirichletForm μ) : Prop := Q.killingPart = 0

lemma hasZeroKillingPart_def (Q : DirichletForm μ) :
    Q.HasZeroKillingPart = (Q.killingPart = 0) := rfl

@[simp, grind =]
lemma hasZeroKillingPart_iff {Q : DirichletForm μ} :
    Q.HasZeroKillingPart ↔ Q.killingPart = 0 := Iff.rfl

/-- Characterization of `HasZeroKillingPart` by diagonal agreement `Q.activeMainPart = Q` on
`Q.domain`. -/
theorem hasZeroKillingPart_iff_form_eq {Q : DirichletForm μ} : Q.HasZeroKillingPart ↔
    ∀ u : Q.domain, Q.activeMainPart.form ⟨u.1, Q.le_activeMainPart.1 u.2⟩
      ⟨u.1, Q.le_activeMainPart.1 u.2⟩ = Q.form u u := ⟨fun h u ↦ by
  have h0 : Q.killingPart u u = 0 := by rw [hasZeroKillingPart_iff.mp h]; rfl
  rw [Q.killingPart_apply] at h0; linarith, fun h ↦ by
  ext u v; rw [LinearMap.zero_apply, LinearMap.zero_apply, form_polarization Q.killingPart_symm]
  simp only [Q.killingPart_apply, h _, sub_self, zero_div]⟩

end DirichletForm

section BoolWitnesses
open DirichletForm
private abbrev bMeas : Measure Bool := Measure.count

private lemma memLp_count_bool (f : Bool → ℝ) : MemLp f 2 bMeas :=
  (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite

private def mkBoolLp (f : Bool → ℝ) : Lp ℝ 2 bMeas := (memLp_count_bool f).toLp f

private lemma mkBoolLp_eval (f : Bool → ℝ) (b : Bool) : (mkBoolLp f) b = f b :=
  (Measure.ae_count_iff.mp ((memLp_count_bool f).coeFn_toLp)) b

private lemma memLp_top_count_bool (u : Lp ℝ 2 bMeas) : MemLp (u : Bool → ℝ) ⊤ bMeas :=
  memLp_top_of_bound (Lp.aestronglyMeasurable u) (max |u false| |u true|) <|
    Eventually.of_forall fun b ↦ by rw [Real.norm_eq_abs]; cases b <;> simp

/-- On `Bool`, the active main part of `DirichletForm.boolTwoPoint` is itself. -/
theorem boolTwoPoint_activeMainPart :
    DirichletForm.boolTwoPoint.activeMainPart = DirichletForm.boolTwoPoint := by
  let P := boolTwoPoint; let oneLp := mkBoolLp fun _ ↦ (1 : ℝ)
  refine le_antisymm ?_ P.le_activeMainPart
  let c1 : P.Cutoff := ⟨⟨oneLp, Submodule.mem_top⟩, (Lp.coeFn_nonneg _).mp <|
    Eventually.of_forall fun b ↦ by simp [oneLp, mkBoolLp_eval],
    Eventually.of_forall fun b ↦ by simp [oneLp, mkBoolLp_eval]⟩
  refine le_iff.mpr ⟨fun _ _ ↦ Submodule.mem_top, fun u ↦ ?_⟩
  have hm := (mem_activeMainPart_domain_iff (Q := P)).mp u.2
  have hu_top := memLp_top_count_bool u.1
  have hu_pre := (P.mem_partForm_domain_iff_of_memLp_top c1.val c1.nonneg c1.le_one hu_top).mp
    (hm.choose c1)
  have hkill : P.form ⟨mulLpOfMemLpTop (mulLpOfMemLpTop u.1 u.1 hu_top) c1.val.1
      (memLp_top_count_bool _), (mem_prePartDomain_iff.mp
        (mul_mem_prePartDomain hu_pre hu_pre)).2⟩ c1.val = 0 := by
    rw [boolTwoPoint_form_apply]; change _ * (oneLp true - oneLp false) = 0
    simp [oneLp, mkBoolLp_eval]
  have hl : (⟨mulLpOfMemLpTop u.1 c1.val.1 (memLp_top_count_bool _),
      (mem_prePartDomain_iff.mp hu_pre).2⟩ : P.domain) = ⟨u.1, Submodule.mem_top⟩ :=
    Subtype.ext <| Lp.ext <| (mulLpOfMemLpTop_coeFn u.1 c1.val.1 _).mono fun b hb ↦ by
      rw [hb]; change _ * oneLp b = _; simp [oneLp, mkBoolLp_eval]
  rw [← show c1.partForm.form ⟨u.1, hm.choose c1⟩ ⟨u.1, hm.choose c1⟩ =
      P.form ⟨u.1, Submodule.mem_top⟩ ⟨u.1, Submodule.mem_top⟩ by
    rw [Cutoff.partForm_form c1 (hm.choose c1) (hm.choose c1), P.partForm_form_eq_of_memLp_top
      c1.val c1.nonneg c1.le_one (hm.choose c1) (hm.choose c1) hu_top hu_top, prePartForm_apply,
      hkill, hl, sub_zero], P.activeMainPart_form_self_eq]
  exact le_ciSup hm.choose_spec c1

/-- `DirichletForm.boolTwoPoint` has zero killing part. -/
theorem hasZeroKillingPart_boolTwoPoint : DirichletForm.boolTwoPoint.HasZeroKillingPart :=
  hasZeroKillingPart_iff_form_eq.mpr fun u ↦ (fun h : ∀ hu,
    boolTwoPoint.activeMainPart.form ⟨u.1, hu⟩ ⟨u.1, hu⟩ = boolTwoPoint.form u u ↦ h _) <| by
    rw [boolTwoPoint_activeMainPart]; exact fun _ ↦ rfl

/-- On `Bool`, the active main part of `DirichletForm.boolPureKilling` is `DirichletForm.boolZero`.
-/
theorem boolPureKilling_activeMainPart :
    DirichletForm.boolPureKilling.activeMainPart = DirichletForm.boolZero :=
  le_antisymm (le_iff.mpr ⟨fun _ _ ↦ Submodule.mem_top, fun u ↦ by
    rw [boolZero_form_apply]; exact boolPureKilling.activeMainPart.nonneg u⟩)
    (boolPureKilling.le_activeMainPart_of_dominates <| (dominates_iff_isOrderIdeal _ _).mpr
      ⟨⟨fun _ _ ↦ Submodule.mem_top, fun _ _ _ hg _ ↦ hg⟩, fun u v _ _ hu hv ↦ by
        rw [← Lp.coeFn_nonneg] at hu hv
        have hb (w : Lp ℝ 2 bMeas) (hw : 0 ≤ᵐ[bMeas] (w : Bool → ℝ)) (b) : 0 ≤ w b := by
          simpa only [Pi.zero_apply] using Measure.ae_count_iff.mp hw b
        rw [boolZero_form_apply, boolPureKilling_form_apply]
        exact add_nonneg (mul_nonneg (hb _ hu false) (hb _ hv false))
          (mul_nonneg (hb _ hu true) (hb _ hv true))⟩)

/-- `DirichletForm.boolPureKilling` does not have zero killing part. -/
theorem not_hasZeroKillingPart_boolPureKilling :
    ¬ DirichletForm.boolPureKilling.HasZeroKillingPart := fun h ↦ by
  let one := mkBoolLp fun _ ↦ (1 : ℝ)
  have heq := (hasZeroKillingPart_iff_form_eq.mp h) ⟨one, Submodule.mem_top⟩
  have hz : ∀ hu : one ∈ boolPureKilling.activeMainPart.domain,
      boolPureKilling.activeMainPart.form ⟨one, hu⟩ ⟨one, hu⟩ = 0 := by
    suffices ∀ hu, boolPureKilling.activeMainPart.form ⟨one, hu⟩ ⟨one, hu⟩ =
        boolZero.form ⟨one, Submodule.mem_top⟩ ⟨one, Submodule.mem_top⟩ from
      fun hu ↦ (this hu).trans (boolZero_form_apply _ _)
    rw [boolPureKilling_activeMainPart]; exact fun _ ↦ rfl
  rw [hz _, boolPureKilling_form_apply] at heq
  simp [one, mkBoolLp_eval] at heq; norm_num at heq
end BoolWitnesses

end Analysis
