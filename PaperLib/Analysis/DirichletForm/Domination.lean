/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.OrderIdeal
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.InfiniteSum.Module
import PaperLib.Analysis.Semigroups.Approximation
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Resolvent.Basic

/-!
# Semigroup Domination of Dirichlet Forms (Ouhabaz and Schmidt Criteria)

Semigroup domination $Q \preceq_{\mathrm{dom}} Q'$ ($T_t f \le T'_t f$ for $t \ge 0$ and $f \ge 0$),
Ouhabaz's order-ideal domination criterion (`[Ouh96, Thm 3.7]`), Schmidt's algebraic-ideal
criterion (`[S18, Lem 2.2]`), antisymmetry and form-order consequences, and concrete
`[Nontrivial]` domination witnesses on `Bool`.

## Main declarations

* `Analysis.DirichletForm.Dominates`, `Analysis.DirichletForm.dominates_def`,
  `Analysis.DirichletForm.dominates_iff`, `Analysis.DirichletForm.Dominates.refl`,
  `Analysis.DirichletForm.Dominates.trans`, `Analysis.DirichletForm.Dominates.antisymm`,
  `Analysis.DirichletForm.Dominates.resolvent_le`, `Analysis.DirichletForm.domination_tfae`,
  `Analysis.DirichletForm.dominates_iff_isOrderIdeal`,
  `Analysis.DirichletForm.dominates_iff_isAlgebraicIdeal`,
  `Analysis.DirichletForm.Dominates.le_of_form_eq`: Ouhabaz's order-ideal domination criterion and
  Schmidt's algebraic-ideal criterion.
* `Analysis.boolPureKilling_dominates_boolTwoPoint`,
  `Analysis.not_boolPureKilling_le_boolTwoPoint`,
  `Analysis.not_boolTwoPoint_dominates_boolZero`: concrete `[Nontrivial]` witnesses on `Bool`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

section Domination

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace DirichletForm

/-- Semigroup domination: `Q.Dominates Q'` means `Q.semigroup t f ≤ Q'.semigroup t f` for all
`t ≥ 0` and `0 ≤ f` in `Lp ℝ 2 μ`. -/
@[expose] def Dominates (Q Q' : DirichletForm μ) : Prop :=
  ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → Q.semigroup t f ≤ Q'.semigroup t f

lemma dominates_def (Q Q' : DirichletForm μ) :
    Q.Dominates Q' = (∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → Q.semigroup t f ≤ Q'.semigroup t f) :=
  rfl

@[simp, grind =]
lemma dominates_iff {Q Q' : DirichletForm μ} :
    Q.Dominates Q' ↔ ∀ (t : ℝ≥0) (f : Lp ℝ 2 μ), 0 ≤ f → Q.semigroup t f ≤ Q'.semigroup t f :=
  Iff.rfl

theorem Dominates.refl (Q : DirichletForm μ) : Q.Dominates Q :=
  fun _ _ _ ↦ le_rfl

theorem Dominates.trans {Q₁ Q₂ Q₃ : DirichletForm μ}
    (h12 : Q₁.Dominates Q₂) (h23 : Q₂.Dominates Q₃) : Q₁.Dominates Q₃ :=
  fun t f hf ↦ (h12 t f hf).trans (h23 t f hf)

private lemma resolvent_eq_integral_semigroup (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β)
    (f : Lp ℝ 2 μ) :
    Q.resolvent hβ f =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(β * t)) • Q.semigroup.realOperator t f := by
  have hinj : Function.Injective (ofRealLpCLM (μ := μ)) := fun a b h ↦ by
    simpa only [reLpCLM_ofRealLpCLM] using congrArg reLpCLM h
  have hres_eq : Q.complexify.resolvent hβ (ofRealLpCLM f) =
      Q.complexify.semigroup.resolvent β hβ (ofRealLpCLM f) := by
    have hg := congrArg (fun T : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ ↦ T (ofRealLpCLM f))
      (Q.complexify.generator_resolvent_eq_resolvent hβ)
    rw [Q.complexify.semigroup.generator_resolvent_eq hβ] at hg
    exact hg.symm
  let S := Q.semigroup.toStronglyContinuousSemigroup
  let Sc := Q.complexify.semigroup.toStronglyContinuousSemigroup
  have hcomm := (ofRealLpCLM (μ := μ)).integral_comp_comm
    ((S.integrableOn_resolvent_integrand
      Q.semigroup.hasGrowthBound β (by simpa using hβ) f).integrable)
  apply hinj
  rw [Q.ofRealLpCLM_resolvent hβ f, hres_eq,
    TauCeti.Semigroups.ContractionSemigroup.resolvent_apply, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [map_smul]; congr 1
  change Sc.realOperator t (ofRealLpCLM f) = ofRealLpCLM (S.realOperator t f)
  by_cases ht : 0 ≤ t
  · let τ : ℝ≥0 := ⟨t, ht⟩
    have hc1 : Sc.realOperator t (ofRealLpCLM f) = Sc τ (ofRealLpCLM f) :=
      congrArg (fun T ↦ T (ofRealLpCLM f)) (Sc.realOperator_coe τ)
    have hc2 : S.realOperator t f = S τ f := congrArg (fun T ↦ T f) (S.realOperator_coe τ)
    rw [hc1, hc2, TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    exact (Q.ofRealLpCLM_semigroup τ f).symm
  · have hc1 : Sc.realOperator t (ofRealLpCLM f) = ofRealLpCLM f :=
      congrArg (fun T ↦ T (ofRealLpCLM f)) (Sc.realOperator_of_nonpos (le_of_not_ge ht))
    have hc2 : S.realOperator t f = f :=
      congrArg (fun T ↦ T f) (S.realOperator_of_nonpos (le_of_not_ge ht))
    rw [hc1, hc2]

private lemma generator_resolvent_eq (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β) :
    LinearPMap.resolvent Q.semigroup.toStronglyContinuousSemigroup.generator β =
      Q.resolvent hβ := by
  rw [Q.semigroup.generator_resolvent_eq hβ]
  ext1 f
  rw [TauCeti.Semigroups.ContractionSemigroup.resolvent_apply,
    Q.resolvent_eq_integral_semigroup hβ f]

/-- Semigroup domination implies resolvent domination for all `β > 0`. -/
theorem Dominates.resolvent_le {Q Q' : DirichletForm μ} (hdom : Q.Dominates Q')
    {β : ℝ} (hβ : 0 < β) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) :
    Q.resolvent hβ f ≤ Q'.resolvent hβ f := by
  rw [Q.resolvent_eq_integral_semigroup hβ f, Q'.resolvent_eq_integral_semigroup hβ f]
  let S := Q.semigroup.toStronglyContinuousSemigroup
  let S' := Q'.semigroup.toStronglyContinuousSemigroup
  have hi1 := (S.integrableOn_resolvent_integrand Q.semigroup.hasGrowthBound β
    (by simpa using hβ) f).integrable
  have hi2 := (S'.integrableOn_resolvent_integrand Q'.semigroup.hasGrowthBound β
    (by simpa using hβ) f).integrable
  rw [← sub_nonneg, ← integral_sub hi2 hi1]
  refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  dsimp only
  rw [Pi.zero_apply, sub_nonneg]
  have ht0 : 0 ≤ t := le_of_lt ht
  have h1 : S.realOperator t f = Q.semigroup ⟨t, ht0⟩ f :=
    congrArg (fun T ↦ T f) (S.realOperator_coe ⟨t, ht0⟩)
  have h2 : S'.realOperator t f = Q'.semigroup ⟨t, ht0⟩ f :=
    congrArg (fun T ↦ T f) (S'.realOperator_coe ⟨t, ht0⟩)
  change Real.exp (-(β * t)) • S.realOperator t f ≤
    Real.exp (-(β * t)) • S'.realOperator t f
  rw [h1, h2]
  exact smul_le_smul_of_nonneg_left (hdom ⟨t, ht0⟩ f hf) (Real.exp_pos _).le

private lemma eq_posPart_sub_negPart (u : Lp ℝ 2 μ) : u = (u ⊔ 0) - ((-u) ⊔ 0) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (u ⊔ 0) ((-u) ⊔ 0), Lp.coeFn_sup u 0, Lp.coeFn_sup (-u) 0,
    Lp.coeFn_neg u, Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3 h4 hz
  rw [h1, Pi.sub_apply, h2, h3, Pi.sup_apply, Pi.sup_apply, hz, Pi.zero_apply,
    h4, Pi.neg_apply]
  rcases le_total 0 (u x) with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

private lemma domination_imp_orderIdeal {Q Q' : DirichletForm μ} (hdom : Q.Dominates Q') :
    IsOrderIdeal Q.domain Q'.domain ∧
      ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
        0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) →
        Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v := by
  have happrox_le {β : ℝ} (hβ : 0 < β) {u v : Lp ℝ 2 μ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      Q'.approxForm hβ u v ≤ Q.approxForm hβ u v := by
    have hR : Q.resolvent hβ u ≤ Q'.resolvent hβ u := hdom.resolvent_le hβ hu
    have hin : inner ℝ (Q.resolvent hβ u) v ≤ inner ℝ (Q'.resolvent hβ u) v := by
      rw [← sub_nonneg, ← inner_sub_left, L2.inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards [(Lp.coeFn_le (Q.resolvent hβ u) (Q'.resolvent hβ u)).mpr hR,
        Lp.coeFn_sub (Q'.resolvent hβ u) (Q.resolvent hβ u),
        (Lp.coeFn_nonneg v).mpr hv] with x hRx hsub hvx
      rw [Pi.zero_apply] at hvx
      rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hsub, Pi.sub_apply]
      exact mul_nonneg hvx (sub_nonneg.mpr hRx)
    rw [approxForm_apply, approxForm_apply, inner_sub_left, inner_sub_left,
      inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hin hβ.le) _) hβ.le
  have hsub_dom : Q.domain ≤ Q'.domain := by
    have hnonneg_sub {v : Lp ℝ 2 μ} (hv : v ∈ Q.domain) (hv0 : 0 ≤ v) : v ∈ Q'.domain := by
      rw [Q'.mem_domain_iff_bddAbove_approxForm]
      exact ⟨Q.form ⟨v, hv⟩ ⟨v, hv⟩, by
        rintro _ ⟨t, rfl⟩
        exact (happrox_le t.2 hv0 hv0).trans (Q.approxForm_le_form t.2 ⟨v, hv⟩)⟩
    intro u hu
    rw [eq_posPart_sub_negPart u]
    exact Q'.domain.sub_mem
      (hnonneg_sub (Q.posPart_mem_domain ⟨u, hu⟩) le_sup_right)
      (hnonneg_sub (Q.negPart_mem_domain ⟨u, hu⟩) le_sup_right)
  have hform_le : ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
      0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v :=
    fun u v hu hv hu0 hv0 ↦ le_of_tendsto_of_tendsto
      (Q'.tendsto_approxForm ⟨u.1, hu⟩ ⟨v.1, hv⟩) (Q.tendsto_approxForm u v)
      (Eventually.of_forall fun t ↦ happrox_le t.2 hu0 hv0)
  have hnonneg_ideal : ∀ (φ h : Lp ℝ 2 μ), φ ∈ Q.domain → h ∈ Q'.domain →
      0 ≤ h → h ≤ φ → h ∈ Q.domain := by
    intro φ h hφ hh hh0 hhφ
    rw [Q.mem_domain_iff_bddAbove_approxForm]
    let M := Q.form ⟨φ, hφ⟩ ⟨φ, hφ⟩ + 2 * Real.sqrt (Q'.form ⟨h, hh⟩ ⟨h, hh⟩) *
      Real.sqrt (Q'.form ⟨φ - h, Q'.domain.sub_mem (hsub_dom hφ) hh⟩
        ⟨φ - h, Q'.domain.sub_mem (hsub_dom hφ) hh⟩)
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hφh : 0 ≤ φ - h := sub_nonneg.mpr hhφ
    have hexp : Q.approxForm t.2 φ φ =
        Q.approxForm t.2 h h + 2 * Q.approxForm t.2 h (φ - h) +
          Q.approxForm t.2 (φ - h) (φ - h) := by
      conv_lhs => rw [(add_sub_cancel h φ).symm]
      simp only [approxForm_apply, map_add, inner_sub_left, inner_add_left, inner_add_right,
        inner_smul_left, starRingEnd_apply, star_trivial,
        Q.inner_resolvent_comm t.2 h (φ - h), real_inner_comm (φ - h) h,
        real_inner_comm (Q.resolvent t.2 (φ - h)) h]; ring
    set a := Q'.approxForm t.2 h h
    set b := Q'.approxForm t.2 h (φ - h)
    set c := Q'.approxForm t.2 (φ - h) (φ - h)
    have ha0 : 0 ≤ a := Q'.approxForm_nonneg t.2 h
    have hc0 : 0 ≤ c := Q'.approxForm_nonneg t.2 (φ - h)
    have hcross : b ≤ Q.approxForm t.2 h (φ - h) := happrox_le t.2 hh0 hφh
    have hcs : |b| ≤ Real.sqrt a * Real.sqrt c := by
      have hquad (s : ℝ) : 0 ≤ a + 2 * s * b + s ^ 2 * c := by
        have hq := Q'.approxForm_nonneg t.2 (h + s • (φ - h))
        have hlin : Q'.approxForm t.2 (h + s • (φ - h)) (h + s • (φ - h)) =
            a + 2 * s * b + s ^ 2 * c := by
          simp only [a, b, c, approxForm_apply, map_add, map_smul, inner_sub_left, inner_add_left,
            inner_add_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
            Q'.inner_resolvent_comm t.2 h (φ - h), Q'.inner_resolvent_comm t.2 (φ - h) h,
            real_inner_comm (φ - h) h, real_inner_comm (Q'.resolvent t.2 (φ - h)) h]; ring
        linarith
      have hsq : b ^ 2 ≤ a * c := by
        by_cases hc : c = 0
        · by_contra hne
          have hb0 : b ≠ 0 := fun h0 ↦ hne (by rw [h0, hc]; norm_num)
          have ht := hquad (-(a + 1) / (2 * b))
          rw [hc, mul_zero, add_zero] at ht
          have hcancel : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by
            field_simp [mul_ne_zero two_ne_zero hb0]
          linarith
        · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
          have ht := hquad (-b / c)
          have hcancel : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = (a * c - b ^ 2) / c := by
            field_simp [hcpos.ne']; ring
          rw [hcancel] at ht
          have := mul_nonneg ht hcpos.le
          rw [div_mul_cancel₀ _ hcpos.ne'] at this; linarith
      have hsq' : |b| * |b| ≤ (Real.sqrt a * Real.sqrt c) * (Real.sqrt a * Real.sqrt c) := by
        calc |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
          _ ≤ a * c := hsq
          _ = (Real.sqrt a * Real.sqrt c) * (Real.sqrt a * Real.sqrt c) := by
            rw [mul_mul_mul_comm, Real.mul_self_sqrt ha0, Real.mul_self_sqrt hc0]
      by_contra hlt; push Not at hlt
      have := mul_self_lt_mul_self (by positivity) hlt; linarith
    have h1 : Q.approxForm t.2 φ φ ≤ Q.form ⟨φ, hφ⟩ ⟨φ, hφ⟩ := Q.approxForm_le_form t.2 ⟨φ, hφ⟩
    have habs_le := neg_abs_le b
    have hmul_le : Real.sqrt a * Real.sqrt c ≤ Real.sqrt (Q'.form ⟨h, hh⟩ ⟨h, hh⟩) *
        Real.sqrt (Q'.form ⟨φ - h, Q'.domain.sub_mem (hsub_dom hφ) hh⟩
          ⟨φ - h, Q'.domain.sub_mem (hsub_dom hφ) hh⟩) :=
      mul_le_mul (Real.sqrt_le_sqrt (Q'.approxForm_le_form t.2 ⟨h, hh⟩))
        (Real.sqrt_le_sqrt (Q'.approxForm_le_form t.2 ⟨φ - h, Q'.domain.sub_mem (hsub_dom hφ) hh⟩))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [Q.approxForm_nonneg t.2 (φ - h)]
  refine ⟨⟨hsub_dom, fun f hf g hg hle ↦ ?_⟩, hform_le⟩
  have habs_f : |f| ∈ Q.domain := Q.abs_mem_domain ⟨f, hf⟩
  have gp_mem : g ⊔ 0 ∈ Q.domain :=
    hnonneg_ideal |f| (g ⊔ 0) habs_f (Q'.posPart_mem_domain ⟨g, hg⟩) le_sup_right
      (le_trans (sup_le (le_abs_self g) (abs_nonneg g)) hle)
  have gn_mem : (-g) ⊔ 0 ∈ Q.domain :=
    hnonneg_ideal |f| ((-g) ⊔ 0) habs_f (Q'.negPart_mem_domain ⟨g, hg⟩) le_sup_right
      (le_trans (sup_le (neg_le_abs g) (abs_nonneg g)) hle)
  rw [eq_posPart_sub_negPart g]; exact Q.domain.sub_mem gp_mem gn_mem

private lemma algebraicIdeal_imp_orderIdeal {Q Q' : DirichletForm μ}
    (halg : IsAlgebraicIdeal Q.domain Q'.domain)
    (hform : ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
      0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) →
      Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v) :
    IsOrderIdeal Q.domain Q'.domain := by
  have huc (A : DirichletForm μ) (v : A.domain) :
      ∃ h : unitCutoffLp v.1 ∈ A.domain,
        A.form ⟨unitCutoffLp v.1, h⟩ ⟨unitCutoffLp v.1, h⟩ ≤ A.form v v :=
    A.normal_contraction_mem_domain v unitCutoff_zero abs_unitCutoff_sub_le (unitCutoffLp_coeFn v.1)
  have hnonneg_bdd : ∀ (u w : Lp ℝ 2 μ) (hu : u ∈ Q.domain) (hw : w ∈ Q'.domain),
      MemLp (u : X → ℝ) ⊤ μ → MemLp (w : X → ℝ) ⊤ μ →
      0 ≤ w → w ≤ u →
      ∃ hwD : w ∈ Q.domain,
        Q.form ⟨w, hwD⟩ ⟨w, hwD⟩ ≤ Q.form ⟨u, hu⟩ ⟨u, hu⟩ + Q'.form ⟨w, hw⟩ ⟨w, hw⟩ := by
    intro u w hu hw _ hw_top hw0 hwu
    let θ (n : ℕ) (x : ℝ) : ℝ := max (x - 1 / ((n : ℝ) + 1)) 0
    have hθ0 (n : ℕ) : θ n 0 = 0 := by
      dsimp only [θ]; rw [zero_sub, max_eq_right (neg_nonpos.mpr (by positivity))]
    have hθlip (n : ℕ) (x y : ℝ) : |θ n x - θ n y| ≤ |x - y| := by
      dsimp only [θ]
      set ε : ℝ := 1 / ((n : ℝ) + 1)
      rcases le_total (x - ε) 0 with hx | hx <;> rcases le_total (y - ε) 0 with hy | hy
      · simp [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_left hy, sub_sub_sub_cancel_right]
    have hθ_memLp (n : ℕ) : MemLp (fun x ↦ θ n (w x)) 2 μ := by
      refine MemLp.of_le_mul (c := 1) (Lp.memLp w)
        (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable w)) (Eventually.of_forall fun x ↦ ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa [hθ0 n] using hθlip n (w x) 0
    let wn (n : ℕ) : Lp ℝ 2 μ := (hθ_memLp n).toLp (fun x ↦ θ n (w x))
    have hwn_ae (n : ℕ) : (wn n : X → ℝ) =ᵐ[μ] fun x ↦ θ n (w x) := (hθ_memLp n).coeFn_toLp
    have hwn_Q' (n : ℕ) :
        ∃ hwn' : wn n ∈ Q'.domain, Q'.form ⟨wn n, hwn'⟩ ⟨wn n, hwn'⟩ ≤ Q'.form ⟨w, hw⟩ ⟨w, hw⟩ :=
      Q'.normal_contraction_mem_domain ⟨w, hw⟩ (hθ0 n) (hθlip n) (hwn_ae n)
    have hwn_top (n : ℕ) : MemLp (wn n : X → ℝ) ⊤ μ := by
      refine MemLp.of_le_mul (c := 1) hw_top (Lp.aestronglyMeasurable _) ?_
      filter_upwards [hwn_ae n] with x hx
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, hx]
      simpa [hθ0 n] using hθlip n (w x) 0
    have hwn_Q (n : ℕ) : wn n ∈ Q.domain := by
      let c : ℝ := (n : ℝ) + 1
      have hc : 0 < c := by positivity
      let η : Lp ℝ 2 μ := (2 : ℝ) • unitCutoffLp (c • u) - unitCutoffLp ((2 * c) • u)
      have hη_Q : η ∈ Q.domain :=
        Q.domain.sub_mem (Q.domain.smul_mem 2 (huc Q ⟨c • u, Q.domain.smul_mem c hu⟩).1)
          (huc Q ⟨(2 * c) • u, Q.domain.smul_mem (2 * c) hu⟩).1
      have hη_top : MemLp (η : X → ℝ) ⊤ μ := by
        refine memLp_top_of_bound (Lp.aestronglyMeasurable _) 3 ?_
        filter_upwards [Lp.coeFn_sub ((2 : ℝ) • unitCutoffLp (c • u)) (unitCutoffLp ((2 * c) • u)),
          Lp.coeFn_smul (2 : ℝ) (unitCutoffLp (c • u)), unitCutoffLp_coeFn (c • u),
          unitCutoffLp_coeFn ((2 * c) • u)] with x h1 h2 h3 h4
        rw [Real.norm_eq_abs, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
        have b1 := unitCutoff_nonneg ((c • u) x)
        have b2 := unitCutoff_le_one ((c • u) x)
        have b3 := unitCutoff_nonneg (((2 * c) • u) x)
        have b4 := unitCutoff_le_one (((2 * c) • u) x)
        rw [abs_le]; constructor <;> linarith
      have hprod_ae : (wn n : X → ℝ) =ᵐ[μ] fun x ↦ η x * (wn n) x := by
        filter_upwards [hwn_ae n, (Lp.coeFn_nonneg w).mpr hw0, (Lp.coeFn_le w u).mpr hwu,
          Lp.coeFn_sub ((2 : ℝ) • unitCutoffLp (c • u)) (unitCutoffLp ((2 * c) • u)),
          Lp.coeFn_smul (2 : ℝ) (unitCutoffLp (c • u)), unitCutoffLp_coeFn (c • u),
          unitCutoffLp_coeFn ((2 * c) • u), Lp.coeFn_smul c u, Lp.coeFn_smul (2 * c) u]
          with x hwnx hwx hwux h1 h2 h3 h4 h5 h6
        rw [Pi.zero_apply] at hwx
        rw [hwnx, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, h5, h6,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        dsimp only [θ]
        rcases le_total (w x) (1 / c) with hle | hgt
        · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
        · rcases lt_or_eq_of_le hgt with hlt | heq
          · have hu_gt : 1 / c < u x := hlt.trans_le hwux
            have hcu : 1 ≤ c * u x := by
              have hm := mul_lt_mul_of_pos_left hu_gt hc
              rw [mul_one_div_cancel hc.ne'] at hm
              exact hm.le
            have h2cu : 1 ≤ 2 * c * u x := by linarith
            rw [unitCutoff_of_one_le hcu, unitCutoff_of_one_le h2cu]; ring
          · rw [← heq, sub_self, max_eq_right le_rfl, mul_zero]
      exact halg.2 η hη_Q (wn n) (hwn_Q' n).1 hη_top (hwn_top n) (wn n) hprod_ae
    have hwn_energy (n : ℕ) :
        Q.form ⟨wn n, hwn_Q n⟩ ⟨wn n, hwn_Q n⟩ ≤
          Q.form ⟨u, hu⟩ ⟨u, hu⟩ + Q'.form ⟨w, hw⟩ ⟨w, hw⟩ := by
      have h0le : 0 ≤ wn n := by
        rw [← Lp.coeFn_nonneg]
        exact (hwn_ae n).mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact le_max_right _ _
      have hle_u : wn n ≤ u := by
        rw [← Lp.coeFn_le]
        filter_upwards [hwn_ae n, (Lp.coeFn_nonneg w).mpr hw0, (Lp.coeFn_le w u).mpr hwu]
          with x hx hwx hwux
        rw [Pi.zero_apply] at hwx
        rw [hx]; dsimp only [θ]
        exact max_le (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
          (hwx.trans hwux)
      let d : Q.domain := ⟨u, hu⟩ - ⟨wn n, hwn_Q n⟩
      let s : Q.domain := ⟨u, hu⟩ + ⟨wn n, hwn_Q n⟩
      have hd0 : 0 ≤ (d : Lp ℝ 2 μ) := sub_nonneg.mpr hle_u
      have hs0 : 0 ≤ (s : Lp ℝ 2 μ) := add_nonneg (h0le.trans hle_u) h0le
      have hf_ineq := hform d s (halg.1 d.2) (halg.1 s.2) hd0 hs0
      have hexpQ : Q.form d s =
          Q.form ⟨u, hu⟩ ⟨u, hu⟩ - Q.form ⟨wn n, hwn_Q n⟩ ⟨wn n, hwn_Q n⟩ := by
        dsimp only [d, s]
        simp only [map_sub, map_add, LinearMap.sub_apply, Q.symm ⟨u, hu⟩ ⟨wn n, hwn_Q n⟩]; ring
      have hexpQ' : Q'.form ⟨d.1, halg.1 d.2⟩ ⟨s.1, halg.1 s.2⟩ =
          Q'.form ⟨u, halg.1 hu⟩ ⟨u, halg.1 hu⟩ -
            Q'.form ⟨wn n, (hwn_Q' n).1⟩ ⟨wn n, (hwn_Q' n).1⟩ := by
        have hd' :
            (⟨d.1, halg.1 d.2⟩ : Q'.domain) = ⟨u, halg.1 hu⟩ - ⟨wn n, (hwn_Q' n).1⟩ := rfl
        have hs' :
            (⟨s.1, halg.1 s.2⟩ : Q'.domain) = ⟨u, halg.1 hu⟩ + ⟨wn n, (hwn_Q' n).1⟩ := rfl
        rw [hd', hs']
        simp only [map_sub, map_add, LinearMap.sub_apply,
          Q'.symm ⟨u, halg.1 hu⟩ ⟨wn n, (hwn_Q' n).1⟩]; ring
      rw [hexpQ, hexpQ'] at hf_ineq
      linarith [Q'.nonneg ⟨u, halg.1 hu⟩, (hwn_Q' n).2]
    have hwn_lim : Tendsto wn atTop (𝓝 w) := by
      rw [Metric.tendsto_atTop]
      have hall_sub := ae_all_iff.mpr fun n : ℕ ↦ Lp.coeFn_sub (wn n) w
      have hsq : Tendsto (fun n : ℕ ↦ ∫ x, (wn n - w) x ^ 2 ∂μ) atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence
          (F := fun n : ℕ ↦ ⇑(wn n - w) ^ 2) (fun x ↦ w x ^ 2)
          (fun n ↦ (Lp.aestronglyMeasurable (wn n - w)).pow 2)
          (Lp.memLp w).integrable_sq
          (fun n ↦ by
            filter_upwards [Lp.coeFn_sub (wn n) w, hwn_ae n, (Lp.coeFn_nonneg w).mpr hw0]
              with x h1 h2 hwx
            rw [Pi.zero_apply] at hwx
            rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), h1, Pi.sub_apply, h2]
            dsimp only [θ]
            have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
            rcases le_total (w x) (1 / ((n : ℝ) + 1)) with hle | hgt
            · rw [max_eq_right (sub_nonpos.mpr hle), zero_sub, neg_sq]
            · rw [max_eq_left (sub_nonneg.mpr hgt)]; nlinarith)
          (by
            filter_upwards [ae_all_iff.mpr hwn_ae, hall_sub, (Lp.coeFn_nonneg w).mpr hw0]
              with x hx hsubx hwx
            rw [Pi.zero_apply] at hwx
            have h1 :
                Tendsto (fun n : ℕ ↦ max (w x - 1 / ((n : ℝ) + 1)) 0 - w x) atTop (𝓝 0) := by
              have hsub : Tendsto (fun n : ℕ ↦ w x - 1 / ((n : ℝ) + 1)) atTop (𝓝 (w x)) := by
                simpa using tendsto_const_nhds.sub
                  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              simpa [max_eq_left hwx] using
                (hsub.max (tendsto_const_nhds (x := (0 : ℝ)))).sub
                  (tendsto_const_nhds (x := w x))
            have h2 : Tendsto (fun n : ℕ ↦ (wn n - w) x) atTop (𝓝 0) :=
              h1.congr fun n ↦ by rw [hsubx n, Pi.sub_apply, hx n]
            simpa using h2.pow 2)
        simpa only [Pi.pow_apply, integral_zero] using hdom
      intro ε hε
      rw [Metric.tendsto_atTop] at hsq
      obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnorm : ‖wn n - w‖ ^ 2 = ∫ x, (wn n - w) x ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← hnorm] at hlt
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (wn n - w)]
    have hbound (t : {β : ℝ // 0 < β}) :
        Q.approxForm t.2 w w ≤ Q.form ⟨u, hu⟩ ⟨u, hu⟩ + Q'.form ⟨w, hw⟩ ⟨w, hw⟩ := by
      have hcont : Tendsto (fun z : Lp ℝ 2 μ ↦ Q.approxForm t.2 z z) (𝓝 w)
          (𝓝 (Q.approxForm t.2 w w)) :=
        tendsto_const_nhds.mul (Tendsto.inner
          (tendsto_id.sub (t.1 • Q.resolvent t.2).continuous.continuousAt.tendsto) tendsto_id)
      exact le_of_tendsto (hcont.comp hwn_lim) (Eventually.of_forall fun n ↦
        (Q.approxForm_le_form t.2 ⟨wn n, hwn_Q n⟩).trans (hwn_energy n))
    have hw_mem : w ∈ Q.domain := by
      rw [Q.mem_domain_iff_bddAbove_approxForm]
      exact ⟨_, Set.forall_mem_range.mpr hbound⟩
    refine ⟨hw_mem, ?_⟩
    rw [Q.form_eq_iSup_approxForm ⟨w, hw_mem⟩]
    have : Nonempty {β : ℝ // 0 < β} := ⟨⟨1, one_pos⟩⟩
    exact ciSup_le hbound
  have hnonneg_all : ∀ (f g : Lp ℝ 2 μ), f ∈ Q.domain → g ∈ Q'.domain →
      0 ≤ g → g ≤ f → g ∈ Q.domain := by
    intro f g hf hg hg0 hgf
    let fn (n : ℕ) : Lp ℝ 2 μ := (n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)
    let gn (n : ℕ) : Lp ℝ 2 μ := (n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • g)
    have hscale_form (A : DirichletForm μ) (v : Lp ℝ 2 μ) (hv : v ∈ A.domain) (n : ℕ) :
        ∃ hvn : (n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • v) ∈ A.domain,
          A.form ⟨_, hvn⟩ ⟨_, hvn⟩ ≤ A.form ⟨v, hv⟩ ⟨v, hv⟩ := by
      have hc : 0 < (n : ℝ) + 1 := by positivity
      obtain ⟨hu1, h1⟩ := huc A ⟨(n + 1 : ℝ)⁻¹ • v, A.domain.smul_mem _ hv⟩
      refine ⟨A.domain.smul_mem _ hu1, ?_⟩
      change A.form ((n + 1 : ℝ) • ⟨unitCutoffLp ((n + 1 : ℝ)⁻¹ • v), hu1⟩)
        ((n + 1 : ℝ) • ⟨unitCutoffLp ((n + 1 : ℝ)⁻¹ • v), hu1⟩) ≤ _
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h2 : A.form ⟨(n + 1 : ℝ)⁻¹ • v, A.domain.smul_mem _ hv⟩
          ⟨(n + 1 : ℝ)⁻¹ • v, A.domain.smul_mem _ hv⟩ =
          ((n + 1 : ℝ)⁻¹) ^ 2 * A.form ⟨v, hv⟩ ⟨v, hv⟩ := by
        change A.form ((n + 1 : ℝ)⁻¹ • ⟨v, hv⟩) ((n + 1 : ℝ)⁻¹ • ⟨v, hv⟩) = _
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      have hmul :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans_eq h2) hc.le) hc.le
      have hid : ((n : ℝ) + 1) * (((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ ^ 2 * A.form ⟨v, hv⟩ ⟨v, hv⟩)) =
          A.form ⟨v, hv⟩ ⟨v, hv⟩ := by field_simp [hc.ne']
      linarith
    have hscale_top (v : Lp ℝ 2 μ) (n : ℕ) :
        MemLp (((n + 1 : ℝ) • unitCutoffLp ((n + 1 : ℝ)⁻¹ • v) : Lp ℝ 2 μ) : X → ℝ) ⊤ μ := by
      refine memLp_top_of_bound (Lp.aestronglyMeasurable _) ((n : ℝ) + 1) ?_
      filter_upwards [Lp.coeFn_smul (n + 1 : ℝ) (unitCutoffLp ((n + 1 : ℝ)⁻¹ • v)),
        unitCutoffLp_coeFn ((n + 1 : ℝ)⁻¹ • v)] with x h1 h2
      rw [Real.norm_eq_abs, h1, Pi.smul_apply, smul_eq_mul, h2, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_of_nonneg (unitCutoff_nonneg _)]
      exact mul_le_of_le_one_right (by positivity) (unitCutoff_le_one _)
    have hfn_Q := hscale_form Q f hf
    have hgn_Q' := hscale_form Q' g hg
    have hfn_top := hscale_top f
    have hgn_top := hscale_top g
    have hgn_le_fn (n : ℕ) : gn n ≤ fn n := by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_smul (n + 1 : ℝ) (unitCutoffLp ((n + 1 : ℝ)⁻¹ • g)),
        unitCutoffLp_coeFn ((n + 1 : ℝ)⁻¹ • g), Lp.coeFn_smul ((n + 1 : ℝ)⁻¹) g,
        Lp.coeFn_smul (n + 1 : ℝ) (unitCutoffLp ((n + 1 : ℝ)⁻¹ • f)),
        unitCutoffLp_coeFn ((n + 1 : ℝ)⁻¹ • f), Lp.coeFn_smul ((n + 1 : ℝ)⁻¹) f,
        (Lp.coeFn_le g f).mpr hgf] with x h1 h2 h3 h4 h5 h6 hlex
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul,
        h4, Pi.smul_apply, smul_eq_mul, h5, h6, Pi.smul_apply, smul_eq_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact min_le_min_right 1 (max_le_max_right 0
        (mul_le_mul_of_nonneg_left hlex (by positivity)))
    have hgn_nn (n : ℕ) : 0 ≤ gn n :=
      smul_nonneg (by positivity) (unitCutoffLp_nonneg _)
    have hgn_Q (n : ℕ) :=
      hnonneg_bdd (fn n) (gn n) (hfn_Q n).1 (hgn_Q' n).1 (hfn_top n) (hgn_top n)
        (hgn_nn n) (hgn_le_fn n)
    have hgn_lim : Tendsto gn atTop (𝓝 g) := by
      rw [Metric.tendsto_atTop]
      have hae_min (n : ℕ) : ∀ᵐ x ∂μ, (gn n - g) x = min (g x) ((n : ℝ) + 1) - g x := by
        filter_upwards [Lp.coeFn_sub (gn n) g,
          Lp.coeFn_smul (n + 1 : ℝ) (unitCutoffLp ((n + 1 : ℝ)⁻¹ • g)),
          unitCutoffLp_coeFn ((n + 1 : ℝ)⁻¹ • g), Lp.coeFn_smul ((n + 1 : ℝ)⁻¹) g,
          (Lp.coeFn_nonneg g).mpr hg0] with x hsub hsm1 huc hsm2 hx0
        rw [Pi.zero_apply] at hx0
        rw [hsub, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul, huc, hsm2,
          Pi.smul_apply, smul_eq_mul]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [unitCutoff_def, max_eq_left (mul_nonneg (inv_nonneg.mpr hpos.le) hx0),
          mul_min_of_nonneg _ _ hpos.le, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one]
      have hsq : Tendsto (fun n : ℕ ↦ ∫ x, (gn n - g) x ^ 2 ∂μ) atTop (𝓝 0) := by
        have hdom := tendsto_integral_of_dominated_convergence
          (F := fun n : ℕ ↦ ⇑(gn n - g) ^ 2) (fun x ↦ g x ^ 2)
          (fun n ↦ (Lp.aestronglyMeasurable (gn n - g)).pow 2)
          (Lp.memLp g).integrable_sq
          (fun n ↦ by
            filter_upwards [hae_min n, (Lp.coeFn_nonneg g).mpr hg0] with x hmin hx0
            rw [Pi.zero_apply] at hx0
            rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), hmin]
            have hbd : |min (g x) ((n : ℝ) + 1) - g x| ≤ |g x| := by
              rcases le_total (g x) ((n : ℝ) + 1) with hle | hle
              · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
              · rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonneg hx0]
                linarith
            nlinarith [sq_abs (min (g x) ((n : ℝ) + 1) - g x), sq_abs (g x),
              abs_nonneg (min (g x) ((n : ℝ) + 1) - g x), abs_nonneg (g x)])
          (by
            filter_upwards [ae_all_iff.mpr hae_min] with x hx
            refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (g x)) fun n hn ↦ ?_
            have hle : g x ≤ (n : ℝ) + 1 := (Nat.le_ceil (g x)).trans
              (by exact_mod_cast Nat.le_trans hn (Nat.le_succ n))
            rw [Pi.pow_apply, hx n, min_eq_left hle, sub_self, zero_pow two_ne_zero])
        simpa only [Pi.pow_apply, integral_zero] using hdom
      intro ε hε
      rw [Metric.tendsto_atTop] at hsq
      obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hnorm : ‖gn n - g‖ ^ 2 = ∫ x, (gn n - g) x ^ 2 ∂μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← hnorm] at hlt
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (gn n - g)]
    rw [Q.mem_domain_iff_bddAbove_approxForm]
    refine ⟨Q.form ⟨f, hf⟩ ⟨f, hf⟩ + Q'.form ⟨g, hg⟩ ⟨g, hg⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hcont : Tendsto (fun z : Lp ℝ 2 μ ↦ Q.approxForm t.2 z z) (𝓝 g)
        (𝓝 (Q.approxForm t.2 g g)) :=
      tendsto_const_nhds.mul (Tendsto.inner
        (tendsto_id.sub (t.1 • Q.resolvent t.2).continuous.continuousAt.tendsto) tendsto_id)
    refine le_of_tendsto (hcont.comp hgn_lim) (Eventually.of_forall fun n ↦ ?_)
    exact (Q.approxForm_le_form t.2 ⟨gn n, (hgn_Q n).1⟩).trans
      ((hgn_Q n).2.trans (add_le_add (hfn_Q n).2 (hgn_Q' n).2))
  refine ⟨halg.1, fun f hf g hg hle ↦ ?_⟩
  have habs_f : |f| ∈ Q.domain := Q.abs_mem_domain ⟨f, hf⟩
  have gp_mem : g ⊔ 0 ∈ Q.domain :=
    hnonneg_all |f| (g ⊔ 0) habs_f (Q'.posPart_mem_domain ⟨g, hg⟩) le_sup_right
      (le_trans (sup_le (le_abs_self g) (abs_nonneg g)) hle)
  have gn_mem : (-g) ⊔ 0 ∈ Q.domain :=
    hnonneg_all |f| ((-g) ⊔ 0) habs_f (Q'.negPart_mem_domain ⟨g, hg⟩) le_sup_right
      (le_trans (sup_le (neg_le_abs g) (abs_nonneg g)) hle)
  rw [eq_posPart_sub_negPart g]; exact Q.domain.sub_mem gp_mem gn_mem

private def wedgeProj (x y : ℝ) : ℝ × ℝ :=
  (max (min x ((x + y) / 2)) 0, max (max y ((x + y) / 2)) 0)

private lemma wedgeProj_mem (x y : ℝ) :
    0 ≤ (wedgeProj x y).1 ∧ (wedgeProj x y).1 ≤ (wedgeProj x y).2 := by
  dsimp only [wedgeProj]
  refine ⟨le_max_right _ 0, max_le_max_right 0 ?_⟩
  exact (min_le_right _ _).trans (le_max_right _ _)

private lemma wedgeProj_var (x y c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d) :
    (x - (wedgeProj x y).1) * (c - (wedgeProj x y).1) +
      (y - (wedgeProj x y).2) * (d - (wedgeProj x y).2) ≤ 0 := by
  dsimp only [wedgeProj]
  rcases le_total x y with hxy | hyx
  · have hxm : x ≤ (x + y) / 2 := by linarith
    have hym : (x + y) / 2 ≤ y := by linarith
    rw [min_eq_left hxm, max_eq_left hym]
    rcases le_total x 0 with hx0 | hx0
    · rw [max_eq_right hx0, sub_zero, sub_zero]
      rcases le_total y 0 with hy0 | hy0
      · rw [max_eq_right hy0, sub_zero]; nlinarith
      · rw [max_eq_left hy0]; nlinarith
    · rw [max_eq_left hx0, max_eq_left (hx0.trans hxy)]
      ring_nf; exact le_rfl
  · have hxm : (x + y) / 2 ≤ x := by linarith
    have hym : y ≤ (x + y) / 2 := by linarith
    rw [min_eq_right hxm, max_eq_right hym]
    rcases le_total ((x + y) / 2) 0 with hm | hm
    · rw [max_eq_right hm, sub_zero, sub_zero]
      nlinarith
    · rw [max_eq_left hm]
      have h1 : x - (x + y) / 2 = (x - y) / 2 := by ring
      have h2 : y - (x + y) / 2 = -(x - y) / 2 := by ring
      rw [h1, h2]
      nlinarith

private lemma wedgeProj_fst_bounds (x y : ℝ) :
    0 ≤ (wedgeProj x y).1 ∧ (wedgeProj x y).1 ≤ max x 0 := by
  dsimp only [wedgeProj]
  exact ⟨le_max_right _ 0, max_le_max_right 0 (min_le_left _ _)⟩

private lemma wedgeProj_snd_abs_le (x y : ℝ) :
    |(wedgeProj x y).2| ≤ |x| + |y| := by
  dsimp only [wedgeProj]
  rw [abs_of_nonneg (le_max_right _ 0)]
  refine max_le ?_ (add_nonneg (abs_nonneg x) (abs_nonneg y))
  refine max_le ((le_abs_self y).trans (le_add_of_nonneg_left (abs_nonneg x))) ?_
  have h1 : x ≤ |x| := le_abs_self x
  have h2 : y ≤ |y| := le_abs_self y
  have h3 : 0 ≤ |x| + |y| := add_nonneg (abs_nonneg x) (abs_nonneg y)
  linarith

private lemma wedgeProj_decomp_props (x y : ℝ) :
    let p := wedgeProj x y
    let d := max (x - p.1) 0
    let s₁ := x - p.1 - d
    let s₂ := y - p.2 + d
    0 ≤ -s₁ ∧ p.1 * (-s₁) = 0 ∧ 0 ≤ -s₂ ∧ p.2 * (-s₂) = 0 ∧ (p.2 - p.1) * d = 0 := by
  dsimp only [wedgeProj]
  rcases le_total x y with hxy | hyx
  · have hxm : x ≤ (x + y) / 2 := by linarith
    have hym : (x + y) / 2 ≤ y := by linarith
    rw [min_eq_left hxm, max_eq_left hym]
    rcases le_total x 0 with hx0 | hx0
    · rw [max_eq_right hx0, sub_zero, max_eq_right hx0, add_zero, zero_mul]
      rcases le_total y 0 with hy0 | hy0
      · rw [max_eq_right hy0, zero_mul]; exact ⟨by linarith, rfl, by linarith, rfl, mul_zero _⟩
      · rw [max_eq_left hy0, sub_self, neg_zero, mul_zero]
        exact ⟨by linarith, rfl, le_rfl, rfl, by ring⟩
    · rw [max_eq_left hx0, max_eq_left (hx0.trans hxy), sub_self, sub_self,
        max_eq_left le_rfl, sub_self, zero_add, neg_zero, mul_zero, mul_zero, mul_zero]
      exact ⟨le_rfl, rfl, le_rfl, rfl, rfl⟩
  · have hxm : (x + y) / 2 ≤ x := by linarith
    have hym : y ≤ (x + y) / 2 := by linarith
    rw [min_eq_right hxm, max_eq_right hym]
    rcases le_total ((x + y) / 2) 0 with hm | hm
    · rw [max_eq_right hm, sub_zero, sub_zero, zero_mul, zero_mul, sub_self, zero_mul]
      rcases le_total x 0 with hx0 | hx0
      · rw [max_eq_right hx0, add_zero]; exact ⟨by linarith, rfl, by linarith, rfl, rfl⟩
      · rw [max_eq_left hx0]; exact ⟨by linarith, rfl, by linarith, rfl, rfl⟩
    · rw [max_eq_left hm, max_eq_left (by linarith : 0 ≤ x - (x + y) / 2)]
      refine ⟨by linarith, ?_, by linarith, ?_, by ring⟩
      · ring
      · ring

private def pairDomain (Q Q' : DirichletForm μ) :
    Submodule ℂ (WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) where
  carrier :=
    {p | (WithLp.ofLp p).1 ∈ Q.complexify.domain ∧ (WithLp.ofLp p).2 ∈ Q'.complexify.domain}
  zero_mem' := ⟨Q.complexify.domain.zero_mem, Q'.complexify.domain.zero_mem⟩
  add_mem' hp hq := ⟨Q.complexify.domain.add_mem hp.1 hq.1, Q'.complexify.domain.add_mem hp.2 hq.2⟩
  smul_mem' c _ hp := ⟨Q.complexify.domain.smul_mem c hp.1, Q'.complexify.domain.smul_mem c hp.2⟩

private def pairForm (Q Q' : DirichletForm μ) (p q : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ))
    (hp : (WithLp.ofLp p).1 ∈ Q.complexify.domain ∧ (WithLp.ofLp p).2 ∈ Q'.complexify.domain)
    (hq : (WithLp.ofLp q).1 ∈ Q.complexify.domain ∧ (WithLp.ofLp q).2 ∈ Q'.complexify.domain) : ℂ :=
  Q.complexify.form ⟨(WithLp.ofLp p).1, hp.1⟩ ⟨(WithLp.ofLp q).1, hq.1⟩ +
    Q'.complexify.form ⟨(WithLp.ofLp p).2, hp.2⟩ ⟨(WithLp.ofLp q).2, hq.2⟩

private def pairLin (Q Q' : DirichletForm μ) (p : pairDomain Q Q') : pairDomain Q Q' →ₗ⋆[ℂ] ℂ where
  toFun q := pairForm Q Q' p.1 q.1 p.2 q.2
  map_add' q₁ q₂ := by
    have h1 : (⟨(WithLp.ofLp (q₁ + q₂).1).1, (q₁ + q₂).2.1⟩ : Q.complexify.domain) =
        ⟨(WithLp.ofLp q₁.1).1, q₁.2.1⟩ + ⟨(WithLp.ofLp q₂.1).1, q₂.2.1⟩ := Subtype.ext rfl
    have h2 : (⟨(WithLp.ofLp (q₁ + q₂).1).2, (q₁ + q₂).2.2⟩ : Q'.complexify.domain) =
        ⟨(WithLp.ofLp q₁.1).2, q₁.2.2⟩ + ⟨(WithLp.ofLp q₂.1).2, q₂.2.2⟩ := Subtype.ext rfl
    dsimp only [pairForm]; rw [h1, h2, map_add, map_add]; exact add_add_add_comm _ _ _ _
  map_smul' c q := by
    have h1 : (⟨(WithLp.ofLp (c • q).1).1, (c • q).2.1⟩ : Q.complexify.domain) =
        c • ⟨(WithLp.ofLp q.1).1, q.2.1⟩ := Subtype.ext rfl
    have h2 : (⟨(WithLp.ofLp (c • q).1).2, (c • q).2.2⟩ : Q'.complexify.domain) =
        c • ⟨(WithLp.ofLp q.1).2, q.2.2⟩ := Subtype.ext rfl
    dsimp only [pairForm, RingHom.id_apply]
    rw [h1, h2, map_smulₛₗ, map_smulₛₗ]; exact (mul_add _ _ _).symm

private def pairBilin (Q Q' : DirichletForm μ) :
    pairDomain Q Q' →ₗ[ℂ] pairDomain Q Q' →ₗ⋆[ℂ] ℂ where
  toFun := pairLin Q Q'
  map_add' p₁ p₂ := LinearMap.ext fun q ↦ by
    change pairForm Q Q' (p₁ + p₂).1 q.1 (p₁ + p₂).2 q.2 =
      pairForm Q Q' p₁.1 q.1 p₁.2 q.2 + pairForm Q Q' p₂.1 q.1 p₂.2 q.2
    have h1 : (⟨(WithLp.ofLp (p₁ + p₂).1).1, (p₁ + p₂).2.1⟩ : Q.complexify.domain) =
        ⟨(WithLp.ofLp p₁.1).1, p₁.2.1⟩ + ⟨(WithLp.ofLp p₂.1).1, p₂.2.1⟩ := Subtype.ext rfl
    have h2 : (⟨(WithLp.ofLp (p₁ + p₂).1).2, (p₁ + p₂).2.2⟩ : Q'.complexify.domain) =
        ⟨(WithLp.ofLp p₁.1).2, p₁.2.2⟩ + ⟨(WithLp.ofLp p₂.1).2, p₂.2.2⟩ := Subtype.ext rfl
    dsimp only [pairForm]; rw [h1, h2, map_add, map_add]; exact add_add_add_comm _ _ _ _
  map_smul' c p := LinearMap.ext fun q ↦ by
    change pairForm Q Q' (c • p).1 q.1 (c • p).2 q.2 = c * pairForm Q Q' p.1 q.1 p.2 q.2
    have h1 : (⟨(WithLp.ofLp (c • p).1).1, (c • p).2.1⟩ : Q.complexify.domain) =
        c • ⟨(WithLp.ofLp p.1).1, p.2.1⟩ := Subtype.ext rfl
    have h2 : (⟨(WithLp.ofLp (c • p).1).2, (c • p).2.2⟩ : Q'.complexify.domain) =
        c • ⟨(WithLp.ofLp p.1).2, p.2.2⟩ := Subtype.ext rfl
    dsimp only [pairForm]; rw [h1, h2, map_smul, map_smul]; exact (mul_add _ _ _).symm

private lemma pairBilin_apply (Q Q' : DirichletForm μ) (p q : pairDomain Q Q') :
    pairBilin Q Q' p q = pairForm Q Q' p.1 q.1 p.2 q.2 := rfl

private def pairClosedAccretiveForm (Q Q' : DirichletForm μ) :
    PaperLib.SectorialForm.ClosedAccretiveForm (WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) where
  domain := pairDomain Q Q'
  dense_domain p := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, huD, hu⟩ := Metric.mem_closure_iff.mp
      (Q.complexify.dense_domain (WithLp.ofLp p).1) (ε / 2) (half_pos hε)
    obtain ⟨v, hvD, hv⟩ := Metric.mem_closure_iff.mp
      (Q'.complexify.dense_domain (WithLp.ofLp p).2) (ε / 2) (half_pos hε)
    refine ⟨WithLp.toLp 2 (u, v), ⟨huD, hvD⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at hu hv ⊢
    have hsq : ‖WithLp.toLp 2 (u, v) - p‖ ^ 2 =
        ‖u - (WithLp.ofLp p).1‖ ^ 2 + ‖v - (WithLp.ofLp p).2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hnorm : ‖WithLp.toLp 2 (u, v) - p‖ ≤
        ‖u - (WithLp.ofLp p).1‖ + ‖v - (WithLp.ofLp p).2‖ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (u, v) - p),
        norm_nonneg (u - (WithLp.ofLp p).1), norm_nonneg (v - (WithLp.ofLp p).2)]
    linarith
  form := pairBilin Q Q'
  accretive p := by
    rw [pairBilin_apply]
    dsimp only [pairForm]
    rw [Complex.add_re]
    exact add_nonneg (Q.complexify.accretive _) (Q'.complexify.accretive _)
  continuityConst := 1
  continuityConst_pos := one_pos
  continuous_bound p q := by
    rw [one_mul, pairBilin_apply]
    dsimp only [pairForm]
    set a₁ := (Q.complexify.form ⟨(WithLp.ofLp p.1).1, p.2.1⟩
      ⟨(WithLp.ofLp p.1).1, p.2.1⟩).re + ‖(WithLp.ofLp p.1).1‖ ^ 2
    set a₂ := (Q'.complexify.form ⟨(WithLp.ofLp p.1).2, p.2.2⟩
      ⟨(WithLp.ofLp p.1).2, p.2.2⟩).re + ‖(WithLp.ofLp p.1).2‖ ^ 2
    set b₁ := (Q.complexify.form ⟨(WithLp.ofLp q.1).1, q.2.1⟩
      ⟨(WithLp.ofLp q.1).1, q.2.1⟩).re + ‖(WithLp.ofLp q.1).1‖ ^ 2
    set b₂ := (Q'.complexify.form ⟨(WithLp.ofLp q.1).2, q.2.2⟩
      ⟨(WithLp.ofLp q.1).2, q.2.2⟩).re + ‖(WithLp.ofLp q.1).2‖ ^ 2
    have ha₁ : 0 ≤ a₁ := add_nonneg (Q.complexify.accretive _) (sq_nonneg _)
    have ha₂ : 0 ≤ a₂ := add_nonneg (Q'.complexify.accretive _) (sq_nonneg _)
    have hb₁ : 0 ≤ b₁ := add_nonneg (Q.complexify.accretive _) (sq_nonneg _)
    have hb₂ : 0 ≤ b₂ := add_nonneg (Q'.complexify.accretive _) (sq_nonneg _)
    have hc1 := Q.complexify.continuous_bound ⟨(WithLp.ofLp p.1).1, p.2.1⟩
      ⟨(WithLp.ofLp q.1).1, q.2.1⟩
    have hc2 := Q'.complexify.continuous_bound ⟨(WithLp.ofLp p.1).2, p.2.2⟩
      ⟨(WithLp.ofLp q.1).2, q.2.2⟩
    have hcc1 : Q.complexify.continuityConst = 1 := rfl
    have hcc2 : Q'.complexify.continuityConst = 1 := rfl
    rw [hcc1, one_mul] at hc1; rw [hcc2, one_mul] at hc2
    have hcs : Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂ ≤
        Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂) := by
      have hsq : (Real.sqrt a₁ * Real.sqrt b₁ + Real.sqrt a₂ * Real.sqrt b₂) ^ 2 ≤
          (Real.sqrt (a₁ + a₂) * Real.sqrt (b₁ + b₂)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg ha₁ ha₂), Real.sq_sqrt (add_nonneg hb₁ hb₂)]
        nlinarith [Real.sq_sqrt ha₁, Real.sq_sqrt hb₁, Real.sq_sqrt ha₂, Real.sq_sqrt hb₂,
          sq_nonneg (Real.sqrt a₁ * Real.sqrt b₂ - Real.sqrt a₂ * Real.sqrt b₁),
          Real.sqrt_nonneg a₁, Real.sqrt_nonneg b₁, Real.sqrt_nonneg a₂, Real.sqrt_nonneg b₂]
      by_contra hlt; push Not at hlt
      have := mul_self_lt_mul_self (by positivity) hlt
      rw [← sq, ← sq] at this; linarith
    have hprod_norm (z : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) :
        ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
    have heq1 : (Q.complexify.form ⟨(WithLp.ofLp p.1).1, p.2.1⟩
          ⟨(WithLp.ofLp p.1).1, p.2.1⟩).re +
        (Q'.complexify.form ⟨(WithLp.ofLp p.1).2, p.2.2⟩
          ⟨(WithLp.ofLp p.1).2, p.2.2⟩).re + ‖p.1‖ ^ 2 = a₁ + a₂ := by
      rw [hprod_norm p.1]; dsimp only [a₁, a₂]; ring
    have heq2 : (Q.complexify.form ⟨(WithLp.ofLp q.1).1, q.2.1⟩
          ⟨(WithLp.ofLp q.1).1, q.2.1⟩).re +
        (Q'.complexify.form ⟨(WithLp.ofLp q.1).2, q.2.2⟩
          ⟨(WithLp.ofLp q.1).2, q.2.2⟩).re + ‖q.1‖ ^ 2 = b₁ + b₂ := by
      rw [hprod_norm q.1]; dsimp only [b₁, b₂]; ring
    rw [pairBilin_apply, pairBilin_apply]
    dsimp only [pairForm]
    rw [Complex.add_re, Complex.add_re, heq1, heq2]
    exact (norm_add_le _ _).trans ((add_le_add hc1 hc2).trans hcs)
  isClosed_form u hu := by
    have hsplit (w : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) (hw1 : (WithLp.ofLp w).1 ∈ Q.complexify.domain)
        (hw2 : (WithLp.ofLp w).2 ∈ Q'.complexify.domain) :
        (pairForm Q Q' w w ⟨hw1, hw2⟩ ⟨hw1, hw2⟩).re + ‖w‖ ^ 2 =
          ((Q.complexify.form ⟨(WithLp.ofLp w).1, hw1⟩ ⟨(WithLp.ofLp w).1, hw1⟩).re +
            ‖(WithLp.ofLp w).1‖ ^ 2) +
          ((Q'.complexify.form ⟨(WithLp.ofLp w).2, hw2⟩ ⟨(WithLp.ofLp w).2, hw2⟩).re +
            ‖(WithLp.ofLp w).2‖ ^ 2) := by
      have hn : ‖w‖ ^ 2 = ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      dsimp only [pairForm]; rw [Complex.add_re, hn]; ring
    let s₁ (n : ℕ) : Q.complexify.domain := ⟨(WithLp.ofLp (u n).1).1, (u n).2.1⟩
    let s₂ (n : ℕ) : Q'.complexify.domain := ⟨(WithLp.ofLp (u n).1).2, (u n).2.2⟩
    obtain ⟨v₁, hv₁⟩ := Q.complexify.isClosed_form s₁ fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      rw [pairBilin_apply, hsplit (u m - u n).1 (u m - u n).2.1 (u m - u n).2.2] at h
      exact lt_of_le_of_lt
        (le_add_of_nonneg_right (add_nonneg (Q'.complexify.accretive _) (sq_nonneg _))) h
    obtain ⟨v₂, hv₂⟩ := Q'.complexify.isClosed_form s₂ fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu ε hε; refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h := hN m hm n hn
      rw [pairBilin_apply, hsplit (u m - u n).1 (u m - u n).2.1 (u m - u n).2.2] at h
      exact lt_of_le_of_lt
        (le_add_of_nonneg_left (add_nonneg (Q.complexify.accretive _) (sq_nonneg _))) h
    let v : pairDomain Q Q' := ⟨WithLp.toLp 2 (v₁.1, v₂.1), ⟨v₁.2, v₂.2⟩⟩
    refine ⟨v, fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hv₁ (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hv₂ (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hc1 : (⟨(WithLp.ofLp (u n - v).1).1, (u n - v).2.1⟩ : Q.complexify.domain) =
        s₁ n - v₁ := Subtype.ext rfl
    have hc2 : (⟨(WithLp.ofLp (u n - v).1).2, (u n - v).2.2⟩ : Q'.complexify.domain) =
        s₂ n - v₂ := Subtype.ext rfl
    have hn1 : ((WithLp.ofLp (u n - v).1).1 : Lp ℂ 2 μ) = (s₁ n - v₁ : Q.complexify.domain) := rfl
    have hn2 : ((WithLp.ofLp (u n - v).1).2 : Lp ℂ 2 μ) = (s₂ n - v₂ : Q'.complexify.domain) := rfl
    rw [pairBilin_apply, hsplit (u n - v).1 (u n - v).2.1 (u n - v).2.2, hc1, hc2, hn1, hn2]
    linarith [hN₁ n ((le_max_left _ _).trans hn), hN₂ n ((le_max_right _ _).trans hn)]

private lemma mem_pairDomain_iff {Q Q' : DirichletForm μ}
    {p : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)} :
    p ∈ (pairClosedAccretiveForm Q Q').domain ↔
      (WithLp.ofLp p).1 ∈ Q.complexify.domain ∧ (WithLp.ofLp p).2 ∈ Q'.complexify.domain :=
  Iff.rfl

private lemma pairClosedAccretiveForm_form_apply (Q Q' : DirichletForm μ)
    (p q : (pairClosedAccretiveForm Q Q').domain) :
    (pairClosedAccretiveForm Q Q').form p q =
      Q.complexify.form ⟨(WithLp.ofLp p.1).1, p.2.1⟩ ⟨(WithLp.ofLp q.1).1, q.2.1⟩ +
        Q'.complexify.form ⟨(WithLp.ofLp p.1).2, p.2.2⟩ ⟨(WithLp.ofLp q.1).2, q.2.2⟩ :=
  rfl

private def wedgeSet (μ : Measure X) : Set (WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) :=
  {p | imLpCLM (WithLp.ofLp p).1 = 0 ∧ imLpCLM (WithLp.ofLp p).2 = 0 ∧
    0 ≤ reLpCLM (WithLp.ofLp p).1 ∧ reLpCLM (WithLp.ofLp p).1 ≤ reLpCLM (WithLp.ofLp p).2}

private lemma nonempty_wedgeSet (μ : Measure X) : (wedgeSet μ).Nonempty := ⟨0, by simp [wedgeSet]⟩

private lemma isClosed_wedgeSet (μ : Measure X) : IsClosed (wedgeSet μ) := by
  let H := WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)
  have hf1 : Continuous fun p : H ↦ (WithLp.ofLp p).1 :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hxy ↦ by
      rw [dist_eq_norm] at hxy ⊢
      have hsq : ‖(WithLp.ofLp y).1 - (WithLp.ofLp x).1‖ ^ 2 ≤ ‖y - x‖ ^ 2 :=
        (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (WithLp.prod_norm_sq_eq_of_L2 (y - x)).symm
      nlinarith [norm_nonneg ((WithLp.ofLp y).1 - (WithLp.ofLp x).1), norm_nonneg (y - x)]⟩
  have hf2 : Continuous fun p : H ↦ (WithLp.ofLp p).2 :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hxy ↦ by
      rw [dist_eq_norm] at hxy ⊢
      have hsq : ‖(WithLp.ofLp y).2 - (WithLp.ofLp x).2‖ ^ 2 ≤ ‖y - x‖ ^ 2 :=
        (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (WithLp.prod_norm_sq_eq_of_L2 (y - x)).symm
      nlinarith [norm_nonneg ((WithLp.ofLp y).2 - (WithLp.ofLp x).2), norm_nonneg (y - x)]⟩
  dsimp only [wedgeSet]
  rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
  exact (isClosed_eq (imLpCLM.continuous.comp hf1) continuous_const).inter
    ((isClosed_eq (imLpCLM.continuous.comp hf2) continuous_const).inter
      ((isClosed_le continuous_const (reLpCLM.continuous.comp hf1)).inter
        (isClosed_le (reLpCLM.continuous.comp hf1) (reLpCLM.continuous.comp hf2))))

private lemma convex_wedgeSet (μ : Measure X) :
    @Convex ℝ (WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) _ _ _
      NormedSpace.complexToReal.toModule.toSMul (wedgeSet μ) := by
  intro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb _
  have hre1 : reLpCLM ((a : ℂ) • (WithLp.ofLp x).1 + (b : ℂ) • (WithLp.ofLp y).1) =
      a • reLpCLM (WithLp.ofLp x).1 + b • reLpCLM (WithLp.ofLp y).1 := by
    rw [map_add, reLpCLM_smul_complex, reLpCLM_smul_complex, hx1, hy1]; simp
  have hre2 : reLpCLM ((a : ℂ) • (WithLp.ofLp x).2 + (b : ℂ) • (WithLp.ofLp y).2) =
      a • reLpCLM (WithLp.ofLp x).2 + b • reLpCLM (WithLp.ofLp y).2 := by
    rw [map_add, reLpCLM_smul_complex, reLpCLM_smul_complex, hx2, hy2]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change imLpCLM ((a : ℂ) • (WithLp.ofLp x).1 + (b : ℂ) • (WithLp.ofLp y).1) = 0
    rw [map_add, imLpCLM_smul_complex, imLpCLM_smul_complex, hx1, hy1]; simp
  · change imLpCLM ((a : ℂ) • (WithLp.ofLp x).2 + (b : ℂ) • (WithLp.ofLp y).2) = 0
    rw [map_add, imLpCLM_smul_complex, imLpCLM_smul_complex, hx2, hy2]; simp
  · change 0 ≤ reLpCLM ((a : ℂ) • (WithLp.ofLp x).1 + (b : ℂ) • (WithLp.ofLp y).1)
    rw [hre1]; exact add_nonneg (smul_nonneg ha hx3) (smul_nonneg hb hy3)
  · change reLpCLM ((a : ℂ) • (WithLp.ofLp x).1 + (b : ℂ) • (WithLp.ofLp y).1) ≤
      reLpCLM ((a : ℂ) • (WithLp.ofLp x).2 + (b : ℂ) • (WithLp.ofLp y).2)
    rw [hre1, hre2]; exact add_le_add (smul_le_smul_of_nonneg_left hx4 ha)
      (smul_le_smul_of_nonneg_left hy4 hb)

private lemma wedgeProj_aestronglyMeasurable (u₀ v₀ : Lp ℝ 2 μ) :
    AEStronglyMeasurable (fun x ↦ wedgeProj (u₀ x) (v₀ x)) μ :=
  (((continuous_fst.min ((continuous_fst.add continuous_snd).div_const 2)).max
    continuous_const).prodMk
    ((continuous_snd.max ((continuous_fst.add continuous_snd).div_const 2)).max
      continuous_const)).comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable u₀).prodMk (Lp.aestronglyMeasurable v₀))

private lemma wedgeProj_fst_memLp (u₀ v₀ : Lp ℝ 2 μ) :
    MemLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).1) 2 μ := by
  refine MemLp.of_le_mul (c := 1) (Lp.memLp (u₀ ⊔ 0))
    (continuous_fst.comp_aestronglyMeasurable (wedgeProj_aestronglyMeasurable u₀ v₀)) ?_
  filter_upwards [Lp.coeFn_sup u₀ 0, Lp.coeFn_zero ℝ 2 μ] with x hs hz
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, hs, Pi.sup_apply, hz, Pi.zero_apply]
  obtain ⟨h1, h2⟩ := wedgeProj_fst_bounds (u₀ x) (v₀ x)
  rw [abs_of_nonneg h1, abs_of_nonneg (le_max_right _ _)]
  exact h2

private lemma wedgeProj_snd_memLp (u₀ v₀ : Lp ℝ 2 μ) :
    MemLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).2) 2 μ := by
  refine MemLp.of_le_mul (c := 1) ((Lp.memLp u₀).abs.add (Lp.memLp v₀).abs)
    (continuous_snd.comp_aestronglyMeasurable (wedgeProj_aestronglyMeasurable u₀ v₀))
    (Eventually.of_forall fun x ↦ ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply, Pi.abs_apply,
    abs_of_nonneg (a := |u₀ x| + |v₀ x|) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  exact wedgeProj_snd_abs_le (u₀ x) (v₀ x)

private lemma wedgeProjLp_eq_convexProj (z : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)) :
    let u₀ := reLpCLM (WithLp.ofLp z).1
    let v₀ := reLpCLM (WithLp.ofLp z).2
    let p₁ := (wedgeProj_fst_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).1)
    let p₂ := (wedgeProj_snd_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).2)
    WithLp.toLp 2 (ofRealLpCLM p₁, ofRealLpCLM p₂) =
      PaperLib.SectorialForm.convexProj (nonempty_wedgeSet μ) (isClosed_wedgeSet μ)
        (convex_wedgeSet μ) z := by
  intro u₀ v₀ p₁ p₂
  refine (PaperLib.SectorialForm.eq_convexProj_iff _ _ _).mpr ⟨?_, fun w ⟨hw1, hw2, hw3, hw4⟩ ↦ ?_⟩
  · refine ⟨imLpCLM_ofRealLpCLM p₁, imLpCLM_ofRealLpCLM p₂, ?_, ?_⟩
    · rw [reLpCLM_ofRealLpCLM, ← Lp.coeFn_nonneg]
      filter_upwards [(wedgeProj_fst_memLp u₀ v₀).coeFn_toLp] with x hx
      rw [Pi.zero_apply, hx]; exact (wedgeProj_mem (u₀ x) (v₀ x)).1
    · rw [reLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM, ← Lp.coeFn_le]
      filter_upwards [(wedgeProj_fst_memLp u₀ v₀).coeFn_toLp,
        (wedgeProj_snd_memLp u₀ v₀).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]; exact (wedgeProj_mem (u₀ x) (v₀ x)).2
  · let P : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ) := WithLp.toLp 2 (ofRealLpCLM p₁, ofRealLpCLM p₂)
    change (⟪z - P, w - P⟫_ℂ).re ≤ 0
    rw [(WithLp.toLp_ofLp 2 (z - P)).symm, (WithLp.toLp_ofLp 2 (w - P)).symm,
      WithLp.prod_inner_apply]
    have hi1 : (⟪(WithLp.ofLp z).1 - ofRealLpCLM p₁,
        (WithLp.ofLp w).1 - ofRealLpCLM p₁⟫_ℂ).re =
        inner ℝ (u₀ - p₁) (reLpCLM (WithLp.ofLp w).1 - p₁) := by
      rw [inner_re_im, map_sub, map_sub, map_sub, map_sub, reLpCLM_ofRealLpCLM,
        imLpCLM_ofRealLpCLM, hw1]; simp [u₀]
    have hi2 : (⟪(WithLp.ofLp z).2 - ofRealLpCLM p₂,
        (WithLp.ofLp w).2 - ofRealLpCLM p₂⟫_ℂ).re =
        inner ℝ (v₀ - p₂) (reLpCLM (WithLp.ofLp w).2 - p₂) := by
      rw [inner_re_im, map_sub, map_sub, map_sub, map_sub, reLpCLM_ofRealLpCLM,
        imLpCLM_ofRealLpCLM, hw2]; simp [v₀]
    have hP1' : (WithLp.ofLp P).1 = ofRealLpCLM p₁ := rfl
    have hP2' : (WithLp.ofLp P).2 = ofRealLpCLM p₂ := rfl
    rw [Complex.add_re, WithLp.ofLp_sub 2, WithLp.ofLp_sub 2,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub, hP1', hP2', hi1, hi2,
      L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_nonpos_of_ae ?_
    filter_upwards [Lp.coeFn_sub u₀ p₁, Lp.coeFn_sub (reLpCLM (WithLp.ofLp w).1) p₁,
      Lp.coeFn_sub v₀ p₂, Lp.coeFn_sub (reLpCLM (WithLp.ofLp w).2) p₂,
      (wedgeProj_fst_memLp u₀ v₀).coeFn_toLp, (wedgeProj_snd_memLp u₀ v₀).coeFn_toLp,
      (Lp.coeFn_nonneg _).mpr hw3, (Lp.coeFn_le _ _).mpr hw4]
      with x h1 h2 h3 h4 hp1x hp2x hw3x hw4x
    rw [Pi.zero_apply] at hw3x
    rw [RCLike.inner_apply, RCLike.inner_apply, h1, h2, h3, h4, Pi.sub_apply, Pi.sub_apply,
      Pi.sub_apply, Pi.sub_apply, hp1x, hp2x, starRingEnd_apply, star_trivial,
      starRingEnd_apply, star_trivial,
      mul_comm _ (u₀ x - (wedgeProj (u₀ x) (v₀ x)).1),
      mul_comm _ (v₀ x - (wedgeProj (u₀ x) (v₀ x)).2)]
    exact wedgeProj_var (u₀ x) (v₀ x) (reLpCLM (WithLp.ofLp w).1 x)
      (reLpCLM (WithLp.ofLp w).2 x) hw3x hw4x

private lemma wedgeProjLp_mem_domain {Q Q' : DirichletForm μ}
    (hord : IsOrderIdeal Q.domain Q'.domain) {u₀ v₀ : Lp ℝ 2 μ}
    (hu₀_Q : u₀ ∈ Q.domain) (hv₀_Q' : v₀ ∈ Q'.domain) :
    (wedgeProj_fst_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).1) ∈ Q.domain ∧
      (wedgeProj_snd_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).2) ∈ Q'.domain := by
  let p₁ := (wedgeProj_fst_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).1)
  let p₂ := (wedgeProj_snd_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).2)
  have hm_mem : (1 / 2 : ℝ) • (u₀ + v₀) ∈ Q'.domain :=
    Q'.domain.smul_mem _ (Q'.domain.add_mem (hord.1 hu₀_Q) hv₀_Q')
  have hp1_Q' : p₁ ∈ Q'.domain := by
    have hmin_eq : u₀ ⊓ ((1 / 2 : ℝ) • (u₀ + v₀)) =
        (1 / 2 : ℝ) • (u₀ + ((1 / 2 : ℝ) • (u₀ + v₀)) - |u₀ - (1 / 2 : ℝ) • (u₀ + v₀)|) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_inf u₀ ((1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_smul (1 / 2 : ℝ) (u₀ + ((1 / 2 : ℝ) • (u₀ + v₀)) - |u₀ - (1 / 2 : ℝ) • (u₀ + v₀)|),
        Lp.coeFn_sub (u₀ + ((1 / 2 : ℝ) • (u₀ + v₀))) |u₀ - (1 / 2 : ℝ) • (u₀ + v₀)|,
        Lp.coeFn_add u₀ ((1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_abs (u₀ - (1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_sub u₀ ((1 / 2 : ℝ) • (u₀ + v₀))] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.inf_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply,
        h4, Pi.add_apply, h5, h6, Pi.sub_apply]
      rcases le_total (u₀ x) (((1 / 2 : ℝ) • (u₀ + v₀)) x) with hle | hgt
      · rw [min_eq_left hle, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hgt, abs_of_nonneg (by linarith)]; ring
    have hmin_Q' : u₀ ⊓ ((1 / 2 : ℝ) • (u₀ + v₀)) ∈ Q'.domain := by
      rw [hmin_eq]
      exact Q'.domain.smul_mem _ (Q'.domain.sub_mem (Q'.domain.add_mem (hord.1 hu₀_Q) hm_mem)
        (Q'.abs_mem_domain ⟨u₀ - (1 / 2 : ℝ) • (u₀ + v₀), Q'.domain.sub_mem (hord.1 hu₀_Q) hm_mem⟩))
    have hp1_eq : p₁ = (u₀ ⊓ ((1 / 2 : ℝ) • (u₀ + v₀))) ⊔ 0 := by
      apply Lp.ext
      filter_upwards [(wedgeProj_fst_memLp u₀ v₀).coeFn_toLp,
        Lp.coeFn_sup (u₀ ⊓ ((1 / 2 : ℝ) • (u₀ + v₀))) 0,
        Lp.coeFn_inf u₀ ((1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_smul (1 / 2 : ℝ) (u₀ + v₀), Lp.coeFn_add u₀ v₀,
        Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3 h4 h5 hz
      rw [h1, h2, Pi.sup_apply, h3, Pi.inf_apply, h4, Pi.smul_apply, smul_eq_mul,
        h5, Pi.add_apply, hz, Pi.zero_apply]
      dsimp only [wedgeProj]; ring_nf
    rw [hp1_eq]; exact Q'.posPart_mem_domain ⟨_, hmin_Q'⟩
  have hp1_Q : p₁ ∈ Q.domain := by
    have habs_le : |p₁| ≤ |u₀ ⊔ 0| := by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_abs p₁, Lp.coeFn_abs (u₀ ⊔ 0),
        (wedgeProj_fst_memLp u₀ v₀).coeFn_toLp,
        Lp.coeFn_sup u₀ 0, Lp.coeFn_zero ℝ 2 μ] with x ha1 ha2 hp1x hs hz
      rw [ha1, ha2, hp1x, hs, Pi.sup_apply, hz, Pi.zero_apply]
      obtain ⟨h1, h2⟩ := wedgeProj_fst_bounds (u₀ x) (v₀ x)
      rw [abs_of_nonneg h1, abs_of_nonneg (le_max_right _ _)]
      exact h2
    exact hord.2 (u₀ ⊔ 0) (Q.posPart_mem_domain ⟨u₀, hu₀_Q⟩) p₁ hp1_Q' habs_le
  have hp2_Q' : p₂ ∈ Q'.domain := by
    have hmax_eq : v₀ ⊔ ((1 / 2 : ℝ) • (u₀ + v₀)) =
        (1 / 2 : ℝ) • (v₀ + ((1 / 2 : ℝ) • (u₀ + v₀)) + |v₀ - (1 / 2 : ℝ) • (u₀ + v₀)|) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sup v₀ ((1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_smul (1 / 2 : ℝ) (v₀ + ((1 / 2 : ℝ) • (u₀ + v₀)) + |v₀ - (1 / 2 : ℝ) • (u₀ + v₀)|),
        Lp.coeFn_add (v₀ + ((1 / 2 : ℝ) • (u₀ + v₀))) |v₀ - (1 / 2 : ℝ) • (u₀ + v₀)|,
        Lp.coeFn_add v₀ ((1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_abs (v₀ - (1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_sub v₀ ((1 / 2 : ℝ) • (u₀ + v₀))] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.sup_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply,
        h4, Pi.add_apply, h5, h6, Pi.sub_apply]
      rcases le_total (v₀ x) (((1 / 2 : ℝ) • (u₀ + v₀)) x) with hle | hgt
      · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left hgt, abs_of_nonneg (by linarith)]; ring
    have hmax_Q' : v₀ ⊔ ((1 / 2 : ℝ) • (u₀ + v₀)) ∈ Q'.domain := by
      rw [hmax_eq]
      exact Q'.domain.smul_mem _ (Q'.domain.add_mem (Q'.domain.add_mem hv₀_Q' hm_mem)
        (Q'.abs_mem_domain ⟨v₀ - (1 / 2 : ℝ) • (u₀ + v₀), Q'.domain.sub_mem hv₀_Q' hm_mem⟩))
    have hp2_eq : p₂ = (v₀ ⊔ ((1 / 2 : ℝ) • (u₀ + v₀))) ⊔ 0 := by
      apply Lp.ext
      filter_upwards [(wedgeProj_snd_memLp u₀ v₀).coeFn_toLp,
        Lp.coeFn_sup (v₀ ⊔ ((1 / 2 : ℝ) • (u₀ + v₀))) 0,
        Lp.coeFn_sup v₀ ((1 / 2 : ℝ) • (u₀ + v₀)),
        Lp.coeFn_smul (1 / 2 : ℝ) (u₀ + v₀), Lp.coeFn_add u₀ v₀,
        Lp.coeFn_zero ℝ 2 μ] with x h1 h2 h3 h4 h5 hz
      rw [h1, h2, Pi.sup_apply, h3, Pi.sup_apply, h4, Pi.smul_apply, smul_eq_mul,
        h5, Pi.add_apply, hz, Pi.zero_apply]
      dsimp only [wedgeProj]; ring_nf
    rw [hp2_eq]; exact Q'.posPart_mem_domain ⟨_, hmax_Q'⟩
  exact ⟨hp1_Q, hp2_Q'⟩

private lemma wedgeProj_form_ineq {Q Q' : DirichletForm μ}
    (hord : IsOrderIdeal Q.domain Q'.domain)
    (hform : ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
      0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) →
      Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v)
    {u₀ v₀ : Lp ℝ 2 μ} (hu₀_Q : u₀ ∈ Q.domain) (hv₀_Q' : v₀ ∈ Q'.domain) :
    let p₁ := (wedgeProj_fst_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).1)
    let p₂ := (wedgeProj_snd_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).2)
    have hp := wedgeProjLp_mem_domain hord hu₀_Q hv₀_Q'
    0 ≤ Q.form ⟨p₁, hp.1⟩ ⟨u₀ - p₁, Q.domain.sub_mem hu₀_Q hp.1⟩ +
      Q'.form ⟨p₂, hp.2⟩ ⟨v₀ - p₂, Q'.domain.sub_mem hv₀_Q' hp.2⟩ := by
  intro p₁ p₂ hp
  let d : Lp ℝ 2 μ := (u₀ - p₁) ⊔ 0
  have hd_Q : d ∈ Q.domain := Q.posPart_mem_domain ⟨u₀ - p₁, Q.domain.sub_mem hu₀_Q hp.1⟩
  let s₁ : Lp ℝ 2 μ := u₀ - p₁ - d
  have hs₁_Q : s₁ ∈ Q.domain := Q.domain.sub_mem (Q.domain.sub_mem hu₀_Q hp.1) hd_Q
  let s₂ : Lp ℝ 2 μ := v₀ - p₂ + d
  have hs₂_Q' : s₂ ∈ Q'.domain := Q'.domain.add_mem (Q'.domain.sub_mem hv₀_Q' hp.2) (hord.1 hd_Q)
  have hp1_nn : 0 ≤ p₁ := (Lp.coeFn_nonneg p₁).mp
    ((wedgeProj_fst_memLp u₀ v₀).coeFn_toLp.mono fun _ hx ↦ by
      rw [Pi.zero_apply, hx]; exact (wedgeProj_mem _ _).1)
  have hp2_nn : 0 ≤ p₂ := (Lp.coeFn_nonneg p₂).mp
    ((wedgeProj_snd_memLp u₀ v₀).coeFn_toLp.mono fun _ hx ↦ by
      rw [Pi.zero_apply, hx]; exact (wedgeProj_mem _ _).1.trans (wedgeProj_mem _ _).2)
  have hd_nn : 0 ≤ d := le_sup_right
  have hprops : ∀ᵐ x ∂μ,
      0 ≤ (-s₁) x ∧ p₁ x * (-s₁) x = 0 ∧ 0 ≤ (-s₂) x ∧ p₂ x * (-s₂) x = 0 ∧
        (p₂ - p₁) x * d x = 0 := by
    filter_upwards [(wedgeProj_fst_memLp u₀ v₀).coeFn_toLp,
      (wedgeProj_snd_memLp u₀ v₀).coeFn_toLp,
      Lp.coeFn_sup (u₀ - p₁) 0, Lp.coeFn_sub u₀ p₁,
      Lp.coeFn_neg s₁, Lp.coeFn_sub (u₀ - p₁) d,
      Lp.coeFn_neg s₂, Lp.coeFn_add (v₀ - p₂) d, Lp.coeFn_sub v₀ p₂,
      Lp.coeFn_sub p₂ p₁, Lp.coeFn_zero ℝ 2 μ]
      with x hp1x hp2x hsup hsubu hns1 hsubs1 hns2 hadds2 hsubv hsubp hz
    rw [Pi.zero_apply] at hz
    rw [hns1, Pi.neg_apply, hsubs1, Pi.sub_apply, hsup, Pi.sup_apply, hsubu, Pi.sub_apply,
      hz, hp1x, hns2, Pi.neg_apply, hadds2, Pi.add_apply, hsubv, Pi.sub_apply, hsup,
      Pi.sup_apply, hsubu, Pi.sub_apply, hz, hp1x, hp2x, hsubp, Pi.sub_apply, hp1x, hp2x]
    exact wedgeProj_decomp_props (u₀ x) (v₀ x)
  have ht1 : 0 ≤ Q.form ⟨p₁, hp.1⟩ ⟨s₁, hs₁_Q⟩ := by
    have h := Q.form_nonpos_of_ae_mul_eq_zero ⟨p₁, hp.1⟩ (-⟨s₁, hs₁_Q⟩) hp1_nn
      ((Lp.coeFn_nonneg (-s₁)).mp (hprops.mono fun _ h ↦ by rw [Pi.zero_apply]; exact h.1))
      (hprops.mono fun _ h ↦ h.2.1)
    rw [map_neg] at h; linarith
  have ht2 : 0 ≤ Q'.form ⟨p₂, hp.2⟩ ⟨s₂, hs₂_Q'⟩ := by
    have h := Q'.form_nonpos_of_ae_mul_eq_zero ⟨p₂, hp.2⟩ (-⟨s₂, hs₂_Q'⟩) hp2_nn
      ((Lp.coeFn_nonneg (-s₂)).mp (hprops.mono fun _ h ↦ by rw [Pi.zero_apply]; exact h.2.2.1))
      (hprops.mono fun _ h ↦ h.2.2.2.1)
    rw [map_neg] at h; linarith
  have ht3 : 0 ≤ Q.form ⟨p₁, hp.1⟩ ⟨d, hd_Q⟩ - Q'.form ⟨p₂, hp.2⟩ ⟨d, hord.1 hd_Q⟩ := by
    have hf1 := hform ⟨p₁, hp.1⟩ ⟨d, hd_Q⟩ (hord.1 hp.1) (hord.1 hd_Q) hp1_nn hd_nn
    have hf2 := Q'.form_nonpos_of_ae_mul_eq_zero (⟨p₂, hp.2⟩ - ⟨p₁, hord.1 hp.1⟩)
      ⟨d, hord.1 hd_Q⟩
      (sub_nonneg.mpr ((Lp.coeFn_le p₁ p₂).mp (by
        filter_upwards [(wedgeProj_fst_memLp u₀ v₀).coeFn_toLp,
          (wedgeProj_snd_memLp u₀ v₀).coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2]; exact (wedgeProj_mem (u₀ x) (v₀ x)).2)))
      hd_nn (hprops.mono fun _ h ↦ h.2.2.2.2)
    rw [map_sub, LinearMap.sub_apply] at hf2; linarith
  have hdecomp1 : (⟨u₀ - p₁, Q.domain.sub_mem hu₀_Q hp.1⟩ : Q.domain) =
      ⟨d, hd_Q⟩ + ⟨s₁, hs₁_Q⟩ :=
    Subtype.ext (by change u₀ - p₁ = d + (u₀ - p₁ - d); abel)
  have hdecomp2 : (⟨v₀ - p₂, Q'.domain.sub_mem hv₀_Q' hp.2⟩ : Q'.domain) =
      -⟨d, hord.1 hd_Q⟩ + ⟨s₂, hs₂_Q'⟩ :=
    Subtype.ext (by change v₀ - p₂ = -d + (v₀ - p₂ + d); abel)
  rw [hdecomp1, hdecomp2, map_add, map_add, map_neg]; linarith

private lemma pairClosedAccretiveForm_re_form_ofReal_left {Q Q' : DirichletForm μ}
    {p₁ p₂ : Lp ℝ 2 μ} (hp1_Q : p₁ ∈ Q.domain) (hp2_Q' : p₂ ∈ Q'.domain)
    {r₁ r₂ : Lp ℂ 2 μ} (hr1_Q : r₁ ∈ Q.complexify.domain) (hr2_Q' : r₂ ∈ Q'.complexify.domain) :
    let P := WithLp.toLp 2 (ofRealLpCLM p₁, ofRealLpCLM p₂)
    let R := WithLp.toLp 2 (r₁, r₂)
    ∃ (hP : P ∈ (pairClosedAccretiveForm Q Q').domain)
      (hR : R ∈ (pairClosedAccretiveForm Q Q').domain),
      ((pairClosedAccretiveForm Q Q').form ⟨P, hP⟩ ⟨R, hR⟩).re =
        Q.form ⟨p₁, hp1_Q⟩ ⟨reLpCLM r₁, hr1_Q.1⟩ +
          Q'.form ⟨p₂, hp2_Q'⟩ ⟨reLpCLM r₂, hr2_Q'.1⟩ := by
  intro P R
  have hP1 : (WithLp.ofLp P).1 ∈ Q.complexify.domain :=
    (Q.mem_complexify_domain _).mpr ⟨by rwa [reLpCLM_ofRealLpCLM],
      by rw [imLpCLM_ofRealLpCLM]; exact Q.domain.zero_mem⟩
  have hP2 : (WithLp.ofLp P).2 ∈ Q'.complexify.domain :=
    (Q'.mem_complexify_domain _).mpr ⟨by rwa [reLpCLM_ofRealLpCLM],
      by rw [imLpCLM_ofRealLpCLM]; exact Q'.domain.zero_mem⟩
  refine ⟨⟨hP1, hP2⟩, ⟨hr1_Q, hr2_Q'⟩, ?_⟩
  rw [pairClosedAccretiveForm_form_apply, Complex.add_re]
  have h1 : (Q.complexify.form ⟨(WithLp.ofLp P).1, hP1⟩ ⟨(WithLp.ofLp R).1, hr1_Q⟩).re =
      Q.form ⟨p₁, hp1_Q⟩ ⟨reLpCLM r₁, hr1_Q.1⟩ := by
    rw [Q.complexify_form_apply,
      show (⟨reLpCLM (WithLp.ofLp P).1, hP1.1⟩ : Q.domain) = ⟨p₁, hp1_Q⟩ from
        Subtype.ext (reLpCLM_ofRealLpCLM p₁),
      show (⟨imLpCLM (WithLp.ofLp P).1, hP1.2⟩ : Q.domain) = 0 from
        Subtype.ext (imLpCLM_ofRealLpCLM p₁),
      show (⟨reLpCLM (WithLp.ofLp R).1, hr1_Q.1⟩ : Q.domain) = ⟨reLpCLM r₁, hr1_Q.1⟩ from rfl,
      map_zero, LinearMap.zero_apply, add_zero, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (Q'.complexify.form ⟨(WithLp.ofLp P).2, hP2⟩ ⟨(WithLp.ofLp R).2, hr2_Q'⟩).re =
      Q'.form ⟨p₂, hp2_Q'⟩ ⟨reLpCLM r₂, hr2_Q'.1⟩ := by
    rw [Q'.complexify_form_apply,
      show (⟨reLpCLM (WithLp.ofLp P).2, hP2.1⟩ : Q'.domain) = ⟨p₂, hp2_Q'⟩ from
        Subtype.ext (reLpCLM_ofRealLpCLM p₂),
      show (⟨imLpCLM (WithLp.ofLp P).2, hP2.2⟩ : Q'.domain) = 0 from
        Subtype.ext (imLpCLM_ofRealLpCLM p₂),
      show (⟨reLpCLM (WithLp.ofLp R).2, hr2_Q'.1⟩ : Q'.domain) = ⟨reLpCLM r₂, hr2_Q'.1⟩ from rfl,
      map_zero, LinearMap.zero_apply, add_zero, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h1, h2]

private lemma pairClosedAccretiveForm_mapsTo_smul_resolvent {Q Q' : DirichletForm μ}
    (hord : IsOrderIdeal Q.domain Q'.domain)
    (hform : ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
      0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) →
      Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v)
    (β : ℝ) (hβ : 0 < β) :
    MapsTo ((β : ℂ) • (pairClosedAccretiveForm Q Q').resolvent hβ) (wedgeSet μ) (wedgeSet μ) := by
  refine ((pairClosedAccretiveForm Q Q').mapsTo_smul_resolvent_iff_re_form_nonneg
    (nonempty_wedgeSet μ) (isClosed_wedgeSet μ) (convex_wedgeSet μ)).mpr (fun u ↦ ?_) β hβ
  let u₀ : Lp ℝ 2 μ := reLpCLM (WithLp.ofLp u.1).1
  let v₀ : Lp ℝ 2 μ := reLpCLM (WithLp.ofLp u.1).2
  have hu_dom := mem_pairDomain_iff.mp u.2
  obtain ⟨hp1_Q, hp2_Q'⟩ := wedgeProjLp_mem_domain hord hu_dom.1.1 hu_dom.2.1
  let p₁ : Lp ℝ 2 μ := (wedgeProj_fst_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).1)
  let p₂ : Lp ℝ 2 μ := (wedgeProj_snd_memLp u₀ v₀).toLp (fun x ↦ (wedgeProj (u₀ x) (v₀ x)).2)
  let P := WithLp.toLp 2 (ofRealLpCLM p₁, ofRealLpCLM p₂)
  have hP1c : ofRealLpCLM p₁ ∈ Q.complexify.domain :=
    (Q.mem_complexify_domain _).mpr ⟨by rwa [reLpCLM_ofRealLpCLM],
      by rw [imLpCLM_ofRealLpCLM]; exact Q.domain.zero_mem⟩
  have hP2c : ofRealLpCLM p₂ ∈ Q'.complexify.domain :=
    (Q'.mem_complexify_domain _).mpr ⟨by rwa [reLpCLM_ofRealLpCLM],
      by rw [imLpCLM_ofRealLpCLM]; exact Q'.domain.zero_mem⟩
  have hr1_Q : (WithLp.ofLp u.1).1 - ofRealLpCLM p₁ ∈ Q.complexify.domain :=
    Q.complexify.domain.sub_mem hu_dom.1 hP1c
  have hr2_Q' : (WithLp.ofLp u.1).2 - ofRealLpCLM p₂ ∈ Q'.complexify.domain :=
    Q'.complexify.domain.sub_mem hu_dom.2 hP2c
  obtain ⟨hP_dom, hR_dom, hform_eq⟩ :=
    pairClosedAccretiveForm_re_form_ofReal_left hp1_Q hp2_Q' hr1_Q hr2_Q'
  have hR_eq : (⟨WithLp.toLp 2 ((WithLp.ofLp u.1).1 - ofRealLpCLM p₁,
      (WithLp.ofLp u.1).2 - ofRealLpCLM p₂), hR_dom⟩ :
      (pairClosedAccretiveForm Q Q').domain) = u - ⟨P, hP_dom⟩ := Subtype.ext rfl
  rw [hR_eq] at hform_eq
  have hP_proj : PaperLib.SectorialForm.convexProj (nonempty_wedgeSet μ) (isClosed_wedgeSet μ)
      (convex_wedgeSet μ) u.1 = P := (wedgeProjLp_eq_convexProj u.1).symm
  refine ⟨hP_proj.symm ▸ hP_dom, ?_⟩
  have hsub_eq : (⟨PaperLib.SectorialForm.convexProj (nonempty_wedgeSet μ) (isClosed_wedgeSet μ)
      (convex_wedgeSet μ) u.1, hP_proj.symm ▸ hP_dom⟩ :
      (pairClosedAccretiveForm Q Q').domain) = ⟨P, hP_dom⟩ := Subtype.ext hP_proj
  rw [hsub_eq, hform_eq]
  have hre1 : (⟨reLpCLM ((WithLp.ofLp u.1).1 - ofRealLpCLM p₁), hr1_Q.1⟩ : Q.domain) =
      ⟨u₀ - p₁, Q.domain.sub_mem hu_dom.1.1 hp1_Q⟩ :=
    Subtype.ext (by dsimp only; rw [map_sub, reLpCLM_ofRealLpCLM])
  have hre2 : (⟨reLpCLM ((WithLp.ofLp u.1).2 - ofRealLpCLM p₂), hr2_Q'.1⟩ : Q'.domain) =
      ⟨v₀ - p₂, Q'.domain.sub_mem hu_dom.2.1 hp2_Q'⟩ :=
    Subtype.ext (by dsimp only; rw [map_sub, reLpCLM_ofRealLpCLM])
  have hgoal_eq := wedgeProj_form_ineq hord hform hu_dom.1.1 hu_dom.2.1
  change 0 ≤ Q.form ⟨p₁, hp1_Q⟩ _ + Q'.form ⟨p₂, hp2_Q'⟩ _ at hgoal_eq
  rw [← hre1, ← hre2] at hgoal_eq
  exact hgoal_eq

private lemma orderIdeal_imp_domination {Q Q' : DirichletForm μ}
    (hord : IsOrderIdeal Q.domain Q'.domain)
    (hform : ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
      0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) →
      Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v) :
    Q.Dominates Q' := by
  let H := WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)
  have hres_le : ∀ {β : ℝ} (hβ : 0 < β) {f : Lp ℝ 2 μ}, 0 ≤ f →
      Q.resolvent hβ f ≤ Q'.resolvent hβ f := by
    intro β hβ f hf
    let x : H := WithLp.toLp 2 (ofRealLpCLM f, ofRealLpCLM f)
    have hxC : x ∈ wedgeSet μ := ⟨imLpCLM_ofRealLpCLM f, imLpCLM_ofRealLpCLM f,
      by rwa [reLpCLM_ofRealLpCLM], by rw [reLpCLM_ofRealLpCLM]⟩
    have hres_x : (pairClosedAccretiveForm Q Q').resolvent hβ x =
        WithLp.toLp 2 (ofRealLpCLM (Q.resolvent hβ f), ofRealLpCLM (Q'.resolvent hβ f)) := by
      let w : H :=
        WithLp.toLp 2 (ofRealLpCLM (Q.resolvent hβ f), ofRealLpCLM (Q'.resolvent hβ f))
      have hwD : w ∈ (pairClosedAccretiveForm Q Q').domain := mem_pairDomain_iff.mpr
        ⟨(Q.mem_complexify_domain _).mpr
            ⟨by rw [reLpCLM_ofRealLpCLM]; exact Q.resolvent_mem_domain hβ f,
             by rw [imLpCLM_ofRealLpCLM]; exact Q.domain.zero_mem⟩,
         (Q'.mem_complexify_domain _).mpr
            ⟨by rw [reLpCLM_ofRealLpCLM]; exact Q'.resolvent_mem_domain hβ f,
             by rw [imLpCLM_ofRealLpCLM]; exact Q'.domain.zero_mem⟩⟩
      have hvar_w (ψ : (pairClosedAccretiveForm Q Q').domain) :
          (pairClosedAccretiveForm Q Q').form ⟨w, hwD⟩ ψ + (β : ℂ) * ⟪(ψ : H), w⟫_ℂ =
            ⟪(ψ : H), x⟫_ℂ := by
        have hw_mem := mem_pairDomain_iff.mp hwD
        have hψ_mem := mem_pairDomain_iff.mp ψ.2
        have h1 := Q.complexify.form_resolvent_add_smul_inner hβ (ofRealLpCLM f)
          ⟨(WithLp.ofLp ψ.1).1, hψ_mem.1⟩
        have h2 := Q'.complexify.form_resolvent_add_smul_inner hβ (ofRealLpCLM f)
          ⟨(WithLp.ofLp ψ.1).2, hψ_mem.2⟩
        have hc1 : (⟨Q.complexify.resolvent hβ (ofRealLpCLM f),
            Q.complexify.resolvent_mem_domain hβ (ofRealLpCLM f)⟩ : Q.complexify.domain) =
            ⟨ofRealLpCLM (Q.resolvent hβ f), hw_mem.1⟩ :=
          Subtype.ext (Q.ofRealLpCLM_resolvent hβ f).symm
        have hc2 : (⟨Q'.complexify.resolvent hβ (ofRealLpCLM f),
            Q'.complexify.resolvent_mem_domain hβ (ofRealLpCLM f)⟩ : Q'.complexify.domain) =
            ⟨ofRealLpCLM (Q'.resolvent hβ f), hw_mem.2⟩ :=
          Subtype.ext (Q'.ofRealLpCLM_resolvent hβ f).symm
        rw [hc1] at h1; rw [hc2] at h2
        rw [pairClosedAccretiveForm_form_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply,
          congrArg (inner (𝕜 := ℂ) (WithLp.ofLp ψ.1).1) (Q.ofRealLpCLM_resolvent hβ f),
          congrArg (inner (𝕜 := ℂ) (WithLp.ofLp ψ.1).2) (Q'.ofRealLpCLM_resolvent hβ f)]
        linear_combination h1 + h2
      let r : (pairClosedAccretiveForm Q Q').domain :=
        ⟨(pairClosedAccretiveForm Q Q').resolvent hβ x,
          (pairClosedAccretiveForm Q Q').resolvent_mem_domain hβ x⟩
      let diff : (pairClosedAccretiveForm Q Q').domain := ⟨w, hwD⟩ - r
      have hdiff := congrArg Complex.re
        (sub_eq_zero.mpr ((hvar_w diff).trans
          ((pairClosedAccretiveForm Q Q').form_resolvent_add_smul_inner hβ x diff).symm))
      have hform_diff : (pairClosedAccretiveForm Q Q').form diff diff =
          (pairClosedAccretiveForm Q Q').form ⟨w, hwD⟩ diff -
            (pairClosedAccretiveForm Q Q').form r diff := by
        have hm := map_sub (pairClosedAccretiveForm Q Q').form ⟨w, hwD⟩ r
        exact LinearMap.congr_fun hm diff |>.trans (LinearMap.sub_apply _ _ diff)
      have hinner_diff : ⟪(diff : H), (diff : H)⟫_ℂ = ⟪(diff : H), w⟫_ℂ - ⟪(diff : H), r⟫_ℂ := by
        have hcoe : (diff : H) = w - (r : H) := rfl
        conv_lhs => rw [hcoe]
        exact inner_sub_right _ _ _
      have hdiff' : ((pairClosedAccretiveForm Q Q').form diff diff +
          (β : ℂ) * ⟪(diff : H), (diff : H)⟫_ℂ).re = 0 := by
        rw [hform_diff, hinner_diff]; convert hdiff using 2; ring
      have hinner_self : ⟪(diff : H), (diff : H)⟫_ℂ = ((‖(diff : H)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hinner_self, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hdiff'
      have hnorm0 : ‖(diff : H)‖ = 0 := by
        have hsq : ‖(diff : H)‖ ^ 2 ≤ 0 := by
          nlinarith [(pairClosedAccretiveForm Q Q').accretive diff]
        exact le_antisymm (by nlinarith [norm_nonneg (diff : H)]) (norm_nonneg _)
      exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    have hmem := pairClosedAccretiveForm_mapsTo_smul_resolvent hord hform β hβ hxC
    rw [Set.mem_ofPred_eq, smul_apply, hres_x] at hmem
    have hle := hmem.2.2.2
    change reLpCLM ((β : ℂ) • ofRealLpCLM (Q.resolvent hβ f)) ≤
      reLpCLM ((β : ℂ) • ofRealLpCLM (Q'.resolvent hβ f)) at hle
    rw [reLpCLM_smul_complex, reLpCLM_smul_complex, Complex.ofReal_re, Complex.ofReal_im,
      zero_smul, zero_smul, sub_zero, sub_zero, reLpCLM_ofRealLpCLM, reLpCLM_ofRealLpCLM] at hle
    exact (smul_le_smul_iff_of_pos_left hβ).mp hle
  intro t f hf
  have hexp_eq (A : DirichletForm μ) (μn : ℝ) (hμn : 0 < μn) :
      NormedSpace.exp ((t : ℝ) •
        LinearPMap.yosidaApproximation A.semigroup.toStronglyContinuousSemigroup.generator μn) f =
        Real.exp (-((t : ℝ) * μn)) • NormedSpace.exp (((t : ℝ) * μn ^ 2) • A.resolvent hμn) f := by
    rw [TauCeti.Semigroups.exp_yosidaApproximation, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, NormedSpace.exp_real_smul_one, smul_apply,
      one_apply_eq_self, generator_resolvent_eq A hμn]
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
  let S := Q.semigroup.toStronglyContinuousSemigroup
  let S' := Q'.semigroup.toStronglyContinuousSemigroup
  refine le_of_tendsto_of_tendsto
    ((S.tendsto_exp_yosidaApproximation_generator t f).comp hnat)
    ((S'.tendsto_exp_yosidaApproximation_generator t f).comp hnat)
    (Eventually.of_forall fun n ↦ ?_)
  set μn : ℝ := (n : ℝ) + 1
  have hμn : 0 < μn := by positivity
  rw [Function.comp_apply, Function.comp_apply, hexp_eq Q μn hμn, hexp_eq Q' μn hμn]
  refine smul_le_smul_of_nonneg_left ?_ (Real.exp_pos _).le
  set s : ℝ := (t : ℝ) * μn ^ 2
  have hs : 0 ≤ s := by positivity
  have hs1 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (s • Q.resolvent hμn)).map
    (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f) (ContinuousLinearMap.continuous _)
  have hs2 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (s • Q'.resolvent hμn)).map
    (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f) (ContinuousLinearMap.continuous _)
  have hpow : ∀ k : ℕ, 0 ≤ ((s • Q.resolvent hμn) ^ k) f ∧
      ((s • Q.resolvent hμn) ^ k) f ≤ ((s • Q'.resolvent hμn) ^ k) f := fun k ↦ by
    induction k with
    | zero => simp [hf]
    | succ k ih =>
        rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_apply]
        refine ⟨smul_nonneg hs (Q.resolvent_nonneg hμn ih.1), ?_⟩
        refine smul_le_smul_of_nonneg_left ?_ hs
        calc Q.resolvent hμn (((s • Q.resolvent hμn) ^ k) f)
            ≤ Q.resolvent hμn (((s • Q'.resolvent hμn) ^ k) f) := by
              have hsub := Q.resolvent_nonneg hμn (sub_nonneg.mpr ih.2)
              rw [map_sub, sub_nonneg] at hsub; exact hsub
          _ ≤ Q'.resolvent hμn (((s • Q'.resolvent hμn) ^ k) f) := hres_le hμn (ih.1.trans ih.2)
  change (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f) (NormedSpace.exp (s • Q.resolvent hμn)) ≤
    (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) f) (NormedSpace.exp (s • Q'.resolvent hμn))
  refine le_of_tendsto_of_tendsto hs1.tendsto_sum_nat hs2.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ Finset.sum_le_sum fun k _ ↦ ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, NormedSpace.expSeries_apply_eq,
    smul_apply]
  exact smul_le_smul_of_nonneg_left (hpow k).2 (inv_nonneg.mpr (Nat.cast_nonneg k.factorial))

/-- **Ouhabaz's Domination Criterion (`[Ouh96, Thm 3.7]`) and Schmidt's Algebraic Ideal Criterion
(`[S18, Lem 2.2]`)**: equivalence of semigroup domination, order-ideal + form inequality, and
algebraic-ideal + form inequality on `Lp ℝ 2 μ`. -/
theorem domination_tfae (Q Q' : DirichletForm μ) :
    List.TFAE [
      Q.Dominates Q',
      IsOrderIdeal Q.domain Q'.domain ∧
        ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
          0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v,
      IsAlgebraicIdeal Q.domain Q'.domain ∧
        ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
          0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v
    ] := by
  tfae_have 1 → 2 := domination_imp_orderIdeal
  tfae_have 2 → 3 := fun h ↦ ⟨isAlgebraicIdeal_of_isOrderIdeal_domain h.1, h.2⟩
  tfae_have 3 → 2 := fun h ↦ ⟨algebraicIdeal_imp_orderIdeal h.1 h.2, h.2⟩
  tfae_have 2 → 1 := fun h ↦ orderIdeal_imp_domination h.1 h.2
  tfae_finish

/-- Characterization of semigroup domination via order ideals (`[Ouh96, Thm 3.7]`). -/
theorem dominates_iff_isOrderIdeal (Q Q' : DirichletForm μ) :
    Q.Dominates Q' ↔
      IsOrderIdeal Q.domain Q'.domain ∧
        ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
          0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v :=
  (domination_tfae Q Q').out 1 2

/-- Characterization of semigroup domination via algebraic ideals (`[S18, Lem 2.2]`). -/
theorem dominates_iff_isAlgebraicIdeal (Q Q' : DirichletForm μ) :
    Q.Dominates Q' ↔
      IsAlgebraicIdeal Q.domain Q'.domain ∧
        ∀ (u v : Q.domain) (hu : u.1 ∈ Q'.domain) (hv : v.1 ∈ Q'.domain),
          0 ≤ (u : Lp ℝ 2 μ) → 0 ≤ (v : Lp ℝ 2 μ) → Q'.form ⟨u.1, hu⟩ ⟨v.1, hv⟩ ≤ Q.form u v :=
  (domination_tfae Q Q').out 1 3

/-- Mutual domination implies equality of Dirichlet forms:
`Q.Dominates Q' → Q'.Dominates Q → Q = Q'`. -/
theorem Dominates.antisymm {Q Q' : DirichletForm μ} (h1 : Q.Dominates Q') (h2 : Q'.Dominates Q) :
    Q = Q' := by
  have hle_of_dom : ∀ (A B : DirichletForm μ), A.Dominates B → B.Dominates A → A ≤ B := by
    intro A B hAB hBA
    obtain ⟨hord1, hform1⟩ := (dominates_iff_isOrderIdeal A B).mp hAB
    obtain ⟨_, hform2⟩ := (dominates_iff_isOrderIdeal B A).mp hBA
    refine ⟨hord1.1, fun u ↦ ?_⟩
    let up : A.domain := ⟨u.1 ⊔ 0, A.posPart_mem_domain u⟩
    let un : A.domain := ⟨(-u.1) ⊔ 0, A.negPart_mem_domain u⟩
    have hu_eq : u = up - un := Subtype.ext (eq_posPart_sub_negPart u.1)
    have hform_eq (x y : A.domain) (hx0 : 0 ≤ (x : Lp ℝ 2 μ)) (hy0 : 0 ≤ (y : Lp ℝ 2 μ)) :
        B.form ⟨x.1, hord1.1 x.2⟩ ⟨y.1, hord1.1 y.2⟩ = A.form x y :=
      le_antisymm (hform1 x y (hord1.1 x.2) (hord1.1 y.2) hx0 hy0)
        (hform2 ⟨x.1, hord1.1 x.2⟩ ⟨y.1, hord1.1 y.2⟩ x.2 y.2 hx0 hy0)
    have hpp := hform_eq up up le_sup_right le_sup_right
    have hnn := hform_eq un un le_sup_right le_sup_right
    have hpn := hform_eq up un le_sup_right le_sup_right
    have hu_eq' : (⟨u.1, hord1.1 u.2⟩ : B.domain) = ⟨up.1, hord1.1 up.2⟩ - ⟨un.1, hord1.1 un.2⟩ :=
      Subtype.ext (congrArg (fun x : A.domain ↦ (x : Lp ℝ 2 μ)) hu_eq)
    rw [hu_eq', hu_eq]
    simp only [map_sub, LinearMap.sub_apply, A.symm un up, B.symm ⟨un.1, hord1.1 un.2⟩ _]
    linarith
  exact le_antisymm (hle_of_dom Q Q' h1 h2) (hle_of_dom Q' Q h2 h1)

/-- When `Q.Dominates Q'` and `Q'` agrees with `Q` on `Q.domain`, we have `Q ≤ Q'` in the natural
order on Dirichlet forms. -/
theorem Dominates.le_of_form_eq {Q Q' : DirichletForm μ} (hdom : Q.Dominates Q')
    (heq : ∀ (u : Q.domain) (hu : u.1 ∈ Q'.domain), Q'.form ⟨u.1, hu⟩ ⟨u.1, hu⟩ = Q.form u u) :
    Q ≤ Q' := ⟨((dominates_iff_isOrderIdeal Q Q').mp hdom).1.1, fun u ↦ (heq u _).le⟩

end DirichletForm

section BoolWitnesses

private def mkBoolLpDom (f : Bool → ℝ) : DirichletForm.boolTwoPoint.domain :=
  ⟨((memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr
    Integrable.of_finite).toLp f, Submodule.mem_top⟩

private lemma mkBoolLpDom_eval (f : Bool → ℝ) (b : Bool) : ((mkBoolLpDom f).1) b = f b :=
  (Measure.ae_count_iff.mp <| ((memLp_two_iff_integrable_sq
    (Measurable.aestronglyMeasurable (by fun_prop))).mpr Integrable.of_finite).coeFn_toLp) b

private lemma mkBoolLpDom_nonneg {f : Bool → ℝ} (hf : ∀ b, 0 ≤ f b) :
    0 ≤ ((mkBoolLpDom f) : Lp ℝ 2 (Measure.count : Measure Bool)) :=
  (Lp.coeFn_nonneg _).mp <| Eventually.of_forall fun b ↦ by
    rw [Pi.zero_apply, mkBoolLpDom_eval]; exact hf b

/-- Positive domination witness on `[Nontrivial]` `Bool`. -/
theorem boolPureKilling_dominates_boolTwoPoint :
    DirichletForm.boolPureKilling.Dominates DirichletForm.boolTwoPoint := by
  rw [DirichletForm.dominates_iff_isOrderIdeal]
  refine ⟨⟨le_rfl, fun _ _ _ hg _ ↦ hg⟩, fun u v _ _ hu hv ↦ ?_⟩
  rw [← Lp.coeFn_nonneg] at hu hv
  have hu' (b : Bool) : 0 ≤ u.1 b := by
    simpa only [Pi.zero_apply] using Measure.ae_count_iff.mp hu b
  have hv' (b : Bool) : 0 ≤ v.1 b := by
    simpa only [Pi.zero_apply] using Measure.ae_count_iff.mp hv b
  rw [DirichletForm.boolTwoPoint_form_apply, DirichletForm.boolPureKilling_form_apply]
  nlinarith [hu' false, hu' true, hv' false, hv' true]

/-- Separation witness on `Bool`: domination does not imply form inequality. -/
theorem not_boolPureKilling_le_boolTwoPoint :
    ¬ (DirichletForm.boolPureKilling ≤ DirichletForm.boolTwoPoint) := by
  rintro ⟨_, hle⟩
  have hE := hle ⟨(mkBoolLpDom (fun b ↦ if b then 1 else -1)).1, Submodule.mem_top⟩
  rw [DirichletForm.boolTwoPoint_form_apply, DirichletForm.boolPureKilling_form_apply] at hE
  simp only [mkBoolLpDom_eval] at hE; norm_num at hE

/-- Negative domination witness on `Bool`. -/
theorem not_boolTwoPoint_dominates_boolZero :
    ¬ (DirichletForm.boolTwoPoint.Dominates DirichletForm.boolZero) := by
  rw [DirichletForm.dominates_iff_isOrderIdeal]
  rintro ⟨_, hform⟩
  have hE := hform (mkBoolLpDom (fun b ↦ if b then 0 else 1))
    (mkBoolLpDom (fun b ↦ if b then 1 else 0)) Submodule.mem_top Submodule.mem_top
    (mkBoolLpDom_nonneg fun b ↦ by cases b <;> norm_num)
    (mkBoolLpDom_nonneg fun b ↦ by cases b <;> norm_num)
  rw [DirichletForm.boolZero_form_apply, DirichletForm.boolTwoPoint_form_apply,
    mkBoolLpDom_eval, mkBoolLpDom_eval, mkBoolLpDom_eval, mkBoolLpDom_eval] at hE; norm_num at hE

end BoolWitnesses
end Domination
end Analysis
