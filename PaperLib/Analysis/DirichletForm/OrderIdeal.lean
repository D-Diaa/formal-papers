/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.AlgebraProperty

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Order Ideals, Algebraic Ideals, and Lattice Stability of Dirichlet Forms

Order ideals and algebraic ideals in real $L^2(\mu; \mathbb{R})$ spaces, normal contraction and
lattice stability ($u^+, u^-, |u| \in D(Q)$ with energy contraction), nonpositivity
$\mathcal{E}(u, v) \le 0$ on disjointly supported nonnegative functions, and the passage from
order ideals to algebraic ideals between Dirichlet form domains.

## Main declarations

* `Analysis.IsOrderIdeal`, `Analysis.isOrderIdeal_def`, `Analysis.isOrderIdeal_iff`,
  `Analysis.IsOrderIdeal.refl`, `Analysis.IsOrderIdeal.trans`: order ideals in
  $L^2(\mu; \mathbb{R})$.
* `Analysis.IsAlgebraicIdeal`, `Analysis.isAlgebraicIdeal_def`, `Analysis.isAlgebraicIdeal_iff`,
  `Analysis.DirichletForm.isAlgebraicIdeal_self`: algebraic ideals in $L^2(\mu; \mathbb{R})$.
* `Analysis.DirichletForm.posPart_mem_domain`, `Analysis.DirichletForm.posPart_form_le`,
  `Analysis.DirichletForm.negPart_mem_domain`, `Analysis.DirichletForm.abs_mem_domain`,
  `Analysis.DirichletForm.abs_form_le`, `Analysis.DirichletForm.form_nonpos_of_ae_mul_eq_zero`,
  `Analysis.DirichletForm.isAlgebraicIdeal_of_isOrderIdeal_domain`: lattice stability,
  disjoint-support nonpositivity, and order-to-algebraic ideal implication for Dirichlet forms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

section IdealsAndLattice

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A submodule `U ≤ V` of `Lp ℝ 2 μ` is an **order ideal** in `V` if `f ∈ U`, `g ∈ V`, and
`|g| ≤ |f|` imply `g ∈ U`. -/
@[expose] def IsOrderIdeal (U V : Submodule ℝ (Lp ℝ 2 μ)) : Prop :=
  U ≤ V ∧ ∀ f ∈ U, ∀ g ∈ V, |g| ≤ |f| → g ∈ U

lemma isOrderIdeal_def (U V : Submodule ℝ (Lp ℝ 2 μ)) :
    IsOrderIdeal U V = (U ≤ V ∧ ∀ f ∈ U, ∀ g ∈ V, |g| ≤ |f| → g ∈ U) := rfl

@[simp, grind =]
lemma isOrderIdeal_iff {U V : Submodule ℝ (Lp ℝ 2 μ)} :
    IsOrderIdeal U V ↔ U ≤ V ∧ ∀ f ∈ U, ∀ g ∈ V, |g| ≤ |f| → g ∈ U := Iff.rfl

theorem IsOrderIdeal.refl (U : Submodule ℝ (Lp ℝ 2 μ)) : IsOrderIdeal U U :=
  ⟨le_rfl, fun _ _ _ hg _ ↦ hg⟩

theorem IsOrderIdeal.trans {U V W : Submodule ℝ (Lp ℝ 2 μ)}
    (hUV : IsOrderIdeal U V) (hVW : IsOrderIdeal V W) : IsOrderIdeal U W :=
  ⟨hUV.1.trans hVW.1, fun f hf g hg hle ↦ hUV.2 f hf g (hVW.2 f (hUV.1 hf) g hg hle) hle⟩

/-- A submodule `U ≤ V` of `Lp ℝ 2 μ` is an **algebraic ideal** in `V` if for all bounded
`f ∈ U ∩ L^∞(μ)` and `g ∈ V ∩ L^∞(μ)`, their pointwise product belongs to `U`. -/
@[expose] def IsAlgebraicIdeal (U V : Submodule ℝ (Lp ℝ 2 μ)) : Prop :=
  U ≤ V ∧ ∀ f ∈ U, ∀ g ∈ V, MemLp (f : X → ℝ) ⊤ μ → MemLp (g : X → ℝ) ⊤ μ →
    ∀ fg : Lp ℝ 2 μ, (fg : X → ℝ) =ᵐ[μ] (fun x ↦ f x * g x) → fg ∈ U

lemma isAlgebraicIdeal_def (U V : Submodule ℝ (Lp ℝ 2 μ)) :
    IsAlgebraicIdeal U V =
      (U ≤ V ∧ ∀ f ∈ U, ∀ g ∈ V, MemLp (f : X → ℝ) ⊤ μ → MemLp (g : X → ℝ) ⊤ μ →
        ∀ fg : Lp ℝ 2 μ, (fg : X → ℝ) =ᵐ[μ] (fun x ↦ f x * g x) → fg ∈ U) := rfl

@[simp, grind =]
lemma isAlgebraicIdeal_iff {U V : Submodule ℝ (Lp ℝ 2 μ)} :
    IsAlgebraicIdeal U V ↔
      U ≤ V ∧ ∀ f ∈ U, ∀ g ∈ V, MemLp (f : X → ℝ) ⊤ μ → MemLp (g : X → ℝ) ⊤ μ →
        ∀ fg : Lp ℝ 2 μ, (fg : X → ℝ) =ᵐ[μ] (fun x ↦ f x * g x) → fg ∈ U := Iff.rfl

private lemma ae_abs_le_eLpNorm_top {f : X → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [Real.eNorm_eq_ofReal_abs, ← eLpNorm_exponent_top] at hx
  · have htr := ENNReal.toReal_mono hf.eLpNorm_ne_top hx
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at htr
  · exact hf.aestronglyMeasurable

namespace DirichletForm

/-- Every Dirichlet form domain is an algebraic ideal in itself (`[FOT11, Thm 1.4.2]`). -/
theorem isAlgebraicIdeal_self (Q : DirichletForm μ) :
    IsAlgebraicIdeal Q.domain Q.domain :=
  ⟨le_rfl, fun _ hf _ hg hft hgt _ hfg ↦ Q.mul_mem_of_memLp_top hf hg hft hgt hfg⟩

/-- Normal contraction property (`[FOT11, Thm 1.4.1]`): if `φ : ℝ → ℝ` satisfies `φ 0 = 0` and
`|φ x - φ y| ≤ |x - y|`, then `φ ∘ u ∈ Q.domain` and `Q(φ ∘ u, φ ∘ u) ≤ Q(u, u)`. -/
theorem normal_contraction_mem_domain (Q : DirichletForm μ) (u : Q.domain)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφlip : ∀ x y : ℝ, |φ x - φ y| ≤ |x - y|)
    {v : Lp ℝ 2 μ} (hv : (v : X → ℝ) =ᵐ[μ] fun x ↦ φ ((u : Lp ℝ 2 μ) x)) :
    ∃ hvD : v ∈ Q.domain, Q.form ⟨v, hvD⟩ ⟨v, hvD⟩ ≤ Q.form u u := by
  have happrox (t : {β : ℝ // 0 < β}) : Q.approxForm t.2 v v ≤ Q.approxForm t.2 u.1 u.1 := by
    let s := SimpleFunc.approxOn (u.1 : X → ℝ) (Lp.stronglyMeasurable u.1).measurable
      (Set.range (u.1 : X → ℝ) ∪ {0}) 0 (Or.inr rfl)
    have hs_mem (n : ℕ) : MemLp (s n) 2 μ :=
      SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable u.1).measurable (Lp.memLp u.1) n
    have hs_lim : Tendsto (fun n ↦ (hs_mem n).toLp (s n)) atTop (𝓝 u.1) := by
      have ht0 := SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (Lp.stronglyMeasurable u.1).measurable (Lp.memLp u.1)
      rwa [Lp.toLp_coeFn] at ht0
    let ps (n : ℕ) : SimpleFunc X ℝ := (s n).map φ
    have hps_mem (n : ℕ) : MemLp (ps n) 2 μ := by
      refine MemLp.of_le_mul (c := 1) (hs_mem n) (ps n).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      change |φ (s n x)| ≤ |s n x|
      simpa [hφ0] using hφlip (s n x) 0
    have hps_lim : Tendsto (fun n ↦ (hps_mem n).toLp (ps n)) atTop (𝓝 v) := by
      rw [Metric.tendsto_atTop] at hs_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hs_lim ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      rw [dist_eq_norm, Lp.norm_def] at h1 ⊢
      have hle : eLpNorm (((hps_mem n).toLp (ps n) - v : Lp ℝ 2 μ) : X → ℝ) 2 μ ≤
          eLpNorm (((hs_mem n).toLp (s n) - u.1 : Lp ℝ 2 μ) : X → ℝ) 2 μ := by
        refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
        filter_upwards [Lp.coeFn_sub ((hps_mem n).toLp (ps n)) v, (hps_mem n).coeFn_toLp, hv,
          Lp.coeFn_sub ((hs_mem n).toLp (s n)) u.1, (hs_mem n).coeFn_toLp]
          with x h1' h2' h3' h4' h5'
        rw [h1', Pi.sub_apply, h2', h3', h4', Pi.sub_apply, h5',
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact hφlip (s n x) (u.1 x)
      exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle).trans_lt h1
    have hcont (w : Lp ℝ 2 μ) :
        Tendsto (fun z : Lp ℝ 2 μ ↦ Q.approxForm t.2 z z) (𝓝 w) (𝓝 (Q.approxForm t.2 w w)) :=
      tendsto_const_nhds.mul (Tendsto.inner
        (tendsto_id.sub (t.1 • Q.resolvent t.2).continuous.continuousAt.tendsto) tendsto_id)
    refine le_of_tendsto_of_tendsto ((hcont v).comp hps_lim) ((hcont u.1).comp hs_lim)
      (Eventually.of_forall fun n ↦ ?_)
    classical
    set sn := s n
    set S := sn.range.erase 0
    let E : S → Set X := fun c ↦ sn ⁻¹' {c.1}
    have hEm (c : S) : MeasurableSet (E c) := sn.measurableSet_preimage {c.1}
    have hEf (c : S) : μ (E c) < ⊤ :=
      sn.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) (hs_mem n) c.1
        (Finset.mem_erase.mp c.2).1
    have hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun i j hij ↦ by
      dsimp only; rw [Set.disjoint_left]
      intro x hxi hxj; exact hij (Subtype.ext (hxi.symm.trans hxj))
    let χ : S → Lp ℝ 2 μ := fun c ↦ indicatorConstLp 2 (hEm c) (hEf c).ne (1 : ℝ)
    have hχ_ae (c : S) : (χ c : X → ℝ) =ᵐ[μ] (E c).indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hχ_nn (c : S) : 0 ≤ χ c := by
      rw [← Lp.coeFn_nonneg]
      exact (hχ_ae c).mono fun _ hx ↦ by
        rw [Pi.zero_apply, hx]; exact Set.indicator_nonneg (by simp) _
    have hsum_le : (∑ c : S, χ c : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ) := by
      have hae : (∑ c : S, χ c : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ c : S, (χ c : X → ℝ) x := by
        induction (Finset.univ : Finset S) using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
            rw [hx, Pi.zero_apply]
        | @insert a s' ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (χ a) (∑ c ∈ s', χ c), ih] with x hadd hih
            rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      have hall := ae_all_iff.mpr hχ_ae
      filter_upwards [hae, hall] with x hx hc
      rw [hx, Pi.one_apply]; simp_rw [hc]
      by_cases hmem : ∃ c₀ : S, x ∈ E c₀
      · obtain ⟨c₀, hc₀⟩ := hmem
        rw [Finset.sum_eq_single c₀]
        · simp [hc₀]
        · intro c _ hcne
          have : x ∉ E c := fun h ↦ Set.disjoint_left.mp (hEdisj hcne) h hc₀
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · push Not at hmem; simp [hmem]
    have hsn_eq : (hs_mem n).toLp sn = ∑ c : S, c.1 • χ c := by
      apply Lp.ext
      have hall : ∀ᵐ x ∂μ, ∀ c : S,
          ((c.1 • χ c : Lp ℝ 2 μ) : X → ℝ) x = c.1 * (E c).indicator (fun _ ↦ 1) x :=
        ae_all_iff.mpr fun c : S ↦ by
          filter_upwards [Lp.coeFn_smul c.1 (χ c), hχ_ae c] with x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      have hsum_ae :
          (∑ c : S, c.1 • χ c : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ c : S, (c.1 • χ c) x := by
        induction (Finset.univ : Finset S) using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
            rw [hx, Pi.zero_apply]
        | @insert a s' ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (a.1 • χ a) (∑ c ∈ s', c.1 • χ c), ih] with x hadd hih
            rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      filter_upwards [(hs_mem n).coeFn_toLp, hsum_ae, hall] with x h1 h2 h3
      rw [h1, h2]; simp_rw [h3]
      change sn x = _
      by_cases h0 : sn x = 0
      · rw [h0, Finset.sum_eq_zero]
        intro c _
        have : x ∉ E c := fun hx ↦ (Finset.mem_erase.mp c.2).1 (hx.symm.trans h0)
        simp [this]
      · have hmem : sn x ∈ S := Finset.mem_erase.mpr ⟨h0, sn.mem_range_self x⟩
        rw [Finset.sum_eq_single ⟨sn x, hmem⟩]
        · simp [E]
        · intro c _ hcne; have : x ∉ E c := fun hx ↦ hcne (Subtype.ext hx.symm); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hpsn_eq : (hps_mem n).toLp (ps n) = ∑ c : S, φ c.1 • χ c := by
      apply Lp.ext
      have hall : ∀ᵐ x ∂μ, ∀ c : S,
          ((φ c.1 • χ c : Lp ℝ 2 μ) : X → ℝ) x = φ c.1 * (E c).indicator (fun _ ↦ 1) x :=
        ae_all_iff.mpr fun c : S ↦ by
          filter_upwards [Lp.coeFn_smul (φ c.1) (χ c), hχ_ae c] with x h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      have hsum_ae :
          (∑ c : S, φ c.1 • χ c : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ c : S, (φ c.1 • χ c) x := by
        induction (Finset.univ : Finset S) using Finset.induction_on with
        | empty =>
            simp only [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
            rw [hx, Pi.zero_apply]
        | @insert a s' ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (φ a.1 • χ a) (∑ c ∈ s', φ c.1 • χ c), ih]
              with x hadd hih
            rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      filter_upwards [(hps_mem n).coeFn_toLp, hsum_ae, hall] with x h1 h2 h3
      rw [h1, h2]; simp_rw [h3]
      change φ (sn x) = _
      by_cases h0 : sn x = 0
      · rw [h0, hφ0, Finset.sum_eq_zero]
        intro c _
        have : x ∉ E c := fun hx ↦ (Finset.mem_erase.mp c.2).1 (hx.symm.trans h0)
        simp [this]
      · have hmem : sn x ∈ S := Finset.mem_erase.mpr ⟨h0, sn.mem_range_self x⟩
        rw [Finset.sum_eq_single ⟨sn x, hmem⟩]
        · simp [E]
        · intro c _ hcne; have : x ∉ E c := fun hx ↦ hcne (Subtype.ext hx.symm); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    let T := t.1 • Q.resolvent t.2
    let a (i j : S) : ℝ := inner ℝ (T (χ i)) (χ j)
    let m (i : S) : ℝ := inner ℝ (χ i) (χ i)
    let r (i : S) : ℝ := m i - ∑ j : S, a i j
    have ha_symm (i j : S) : a i j = a j i := by
      dsimp only [a, T]
      simp only [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
      rw [Q.inner_resolvent_comm t.2 (χ j) (χ i), real_inner_comm]
    have ha_nn (i j : S) : 0 ≤ a i j := by
      dsimp only [a, T]; rw [L2.inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards
        [(Lp.coeFn_nonneg _).mpr (smul_nonneg t.2.le (Q.resolvent_nonneg t.2 (hχ_nn i))),
        (Lp.coeFn_nonneg _).mpr (hχ_nn j)] with x h1 h2
      rw [Pi.zero_apply] at h1 h2; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
      exact mul_nonneg h2 h1
    have hr_nn (i : S) : 0 ≤ r i := by
      dsimp only [r, a, m]
      have hTsymm : ∀ u w : Lp ℝ 2 μ, inner ℝ (T u) w = inner ℝ u (T w) := fun u w ↦ by
        simp only [T, smul_apply, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial, Q.inner_resolvent_comm t.2 u w]
      rw [← inner_sum, hTsymm, L2.inner_def, L2.inner_def]
      refine sub_nonneg.mpr
        (integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_)
      have hsub := (Q.resolvent_subMarkov t.2 (Finset.sum_nonneg fun c _ ↦ hχ_nn c) hsum_le).2
      filter_upwards [(Lp.coeFn_nonneg _).mpr (hχ_nn i), hχ_ae i, hsub] with x h1 hχi h2
      rw [Pi.zero_apply] at h1
      rw [RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      by_cases hxE : x ∈ E i
      · have hxi : (χ i : X → ℝ) x = 1 := by simp [hχi, hxE]
        rw [hxi, mul_one, mul_one]
        exact h2
      · have hxi : (χ i : X → ℝ) x = 0 := by simp [hχi, hxE]
        simp [hxi]
    have horth (i j : S) (hij : i ≠ j) : inner ℝ (χ i) (χ j) = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hχ_ae i, hχ_ae j] with x hi hj
      rw [RCLike.inner_apply, hi, hj, starRingEnd_apply, star_trivial]
      by_cases hxi : x ∈ E i
      · have hxj : x ∉ E j := fun h ↦ Set.disjoint_left.mp (hEdisj hij) hxi h; simp [hxj]
      · simp [hxi]
    have hquad (c : S → ℝ) :
        inner ℝ ((∑ i : S, c i • χ i) - T (∑ i : S, c i • χ i)) (∑ i : S, c i • χ i) =
          (1 / 2) * ∑ i : S, ∑ j : S, a i j * (c i - c j) ^ 2 + ∑ i : S, r i * c i ^ 2 := by
      have h1 : inner ℝ (∑ i : S, c i • χ i) (∑ j : S, c j • χ j) = ∑ i : S, m i * c i ^ 2 := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
          dsimp only [m]; ring
        · intro j _ hji
          rw [inner_smul_left, inner_smul_right, horth i j hji.symm, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 : inner ℝ (T (∑ i : S, c i • χ i)) (∑ j : S, c j • χ j) =
          ∑ i : S, ∑ j : S, a i j * c i * c j := by
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        dsimp only [a]; ring
      have h3 : ∑ i : S, ∑ j : S, a i j * (c i - c j) ^ 2 =
          2 * ∑ i : S, (∑ j : S, a i j) * c i ^ 2 - 2 * ∑ i : S, ∑ j : S, a i j * c i * c j := by
        have hexp : ∀ i j : S, a i j * (c i - c j) ^ 2 =
            a i j * c i ^ 2 + a i j * c j ^ 2 - 2 * (a i j * c i * c j) := fun i j ↦ by ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hswap : ∑ i : S, ∑ j : S, a i j * c j ^ 2 = ∑ i : S, (∑ j : S, a i j) * c i ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by rw [ha_symm j i]
        have hdiag : ∑ i : S, ∑ j : S, a i j * c i ^ 2 = ∑ i : S, (∑ j : S, a i j) * c i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
        rw [hdiag, hswap]; simp_rw [← Finset.mul_sum]; ring
      rw [inner_sub_left, h1, h2, h3]
      dsimp only [r]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
    dsimp only [Function.comp_apply]
    rw [approxForm_apply, approxForm_apply, hpsn_eq, hsn_eq]
    change t.1 * inner ℝ ((∑ i : S, φ i.1 • χ i) - T (∑ i : S, φ i.1 • χ i))
        (∑ i : S, φ i.1 • χ i) ≤
      t.1 * inner ℝ ((∑ i : S, i.1 • χ i) - T (∑ i : S, i.1 • χ i)) (∑ i : S, i.1 • χ i)
    rw [hquad (fun i ↦ φ i.1), hquad (fun i ↦ i.1)]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) t.2.le
    · refine mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ?_ (ha_nn i j)) (by norm_num)
      have hlip := hφlip i.1 j.1
      nlinarith [sq_abs (φ i.1 - φ j.1), sq_abs (i.1 - j.1),
        abs_nonneg (φ i.1 - φ j.1), abs_nonneg (i.1 - j.1)]
    · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hr_nn i)
      have hlip : |φ i.1| ≤ |i.1| := by simpa [hφ0] using hφlip i.1 0
      nlinarith [sq_abs (φ i.1), sq_abs i.1, abs_nonneg (φ i.1), abs_nonneg i.1]
  have hvD : v ∈ Q.domain := by
    rw [Q.mem_domain_iff_bddAbove_approxForm]
    refine ⟨Q.form u u, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (happrox t).trans (Q.approxForm_le_form t.2 u)
  refine ⟨hvD, ?_⟩
  rw [Q.form_eq_iSup_approxForm ⟨v, hvD⟩]
  have : Nonempty {β : ℝ // 0 < β} := ⟨⟨1, one_pos⟩⟩
  exact ciSup_le fun t ↦ (happrox t).trans (Q.approxForm_le_form t.2 u)

private lemma max_zero_lip (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · simp [max_eq_right hx, max_eq_right hy]
  · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hx, max_eq_left hy]

private lemma coeFn_sup_zero (u : Lp ℝ 2 μ) :
    ((u ⊔ 0 : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x ↦ max (u x) 0 := by
  filter_upwards [Lp.coeFn_sup u 0, Lp.coeFn_zero ℝ 2 μ] with x hs hz
  rw [hs, Pi.sup_apply, hz, Pi.zero_apply]

/-- Positive part stability: `(u : Lp ℝ 2 μ) ⊔ 0 ∈ Q.domain` for every `u ∈ Q.domain`. -/
theorem posPart_mem_domain (Q : DirichletForm μ) (u : Q.domain) :
    (u : Lp ℝ 2 μ) ⊔ 0 ∈ Q.domain :=
  (Q.normal_contraction_mem_domain u (φ := fun x ↦ max x 0) (by simp) max_zero_lip
    (coeFn_sup_zero u.1)).1

/-- Energy contraction for the positive part: `Q.form (u ⊔ 0) (u ⊔ 0) ≤ Q.form u u`. -/
theorem posPart_form_le (Q : DirichletForm μ) (u : Q.domain) :
    Q.form ⟨(u : Lp ℝ 2 μ) ⊔ 0, Q.posPart_mem_domain u⟩
      ⟨(u : Lp ℝ 2 μ) ⊔ 0, Q.posPart_mem_domain u⟩ ≤ Q.form u u :=
  (Q.normal_contraction_mem_domain u (φ := fun x ↦ max x 0) (by simp) max_zero_lip
    (coeFn_sup_zero u.1)).2

/-- Negative part stability: `(-(u : Lp ℝ 2 μ)) ⊔ 0 ∈ Q.domain` for every `u ∈ Q.domain`. -/
theorem negPart_mem_domain (Q : DirichletForm μ) (u : Q.domain) :
    (-(u : Lp ℝ 2 μ)) ⊔ 0 ∈ Q.domain := by
  simpa using Q.posPart_mem_domain (-u)

/-- Modulus stability: `|(u : Lp ℝ 2 μ)| ∈ Q.domain` for every `u ∈ Q.domain`. -/
theorem abs_mem_domain (Q : DirichletForm μ) (u : Q.domain) :
    |(u : Lp ℝ 2 μ)| ∈ Q.domain :=
  (Q.normal_contraction_mem_domain u (φ := abs) abs_zero
    (fun x y : ℝ ↦ abs_abs_sub_abs_le_abs_sub x y)
    (Lp.coeFn_abs (u : Lp ℝ 2 μ))).1

/-- Energy contraction for the modulus: `Q.form |u| |u| ≤ Q.form u u`. -/
theorem abs_form_le (Q : DirichletForm μ) (u : Q.domain) :
    Q.form ⟨|(u : Lp ℝ 2 μ)|, Q.abs_mem_domain u⟩
      ⟨|(u : Lp ℝ 2 μ)|, Q.abs_mem_domain u⟩ ≤ Q.form u u :=
  (Q.normal_contraction_mem_domain u (φ := abs) abs_zero
    (fun x y : ℝ ↦ abs_abs_sub_abs_le_abs_sub x y)
    (Lp.coeFn_abs (u : Lp ℝ 2 μ))).2

/-- Nonpositivity on disjointly supported nonnegative functions: if `u, v ∈ Q.domain` satisfy
`0 ≤ u`, `0 ≤ v`, and `u * v = 0` almost everywhere, then `Q.form u v ≤ 0`. -/
theorem form_nonpos_of_ae_mul_eq_zero (Q : DirichletForm μ) (u v : Q.domain)
    (hu : 0 ≤ (u : Lp ℝ 2 μ)) (hv : 0 ≤ (v : Lp ℝ 2 μ))
    (hdisj : ∀ᵐ x ∂μ, (u : Lp ℝ 2 μ) x * (v : Lp ℝ 2 μ) x = 0) :
    Q.form u v ≤ 0 := by
  have hpos_eq : ((u - v : Q.domain) : Lp ℝ 2 μ) ⊔ 0 = (u : Lp ℝ 2 μ) := by
    change (u.1 - v.1) ⊔ 0 = u.1
    apply Lp.ext
    filter_upwards [Lp.coeFn_sup (u.1 - v.1) 0,
      Lp.coeFn_sub u.1 v.1, Lp.coeFn_zero ℝ 2 μ,
      (Lp.coeFn_nonneg u.1).mpr hu, (Lp.coeFn_nonneg v.1).mpr hv, hdisj]
      with x hs hsub hz hux hvx hd
    rw [Pi.zero_apply] at hux hvx
    rw [hs, Pi.sup_apply, hsub, Pi.sub_apply, hz, Pi.zero_apply]
    rcases mul_eq_zero.mp hd with hu0 | hv0
    · rw [hu0, zero_sub, max_eq_right (neg_nonpos.mpr hvx)]
    · rw [hv0, sub_zero, max_eq_left hux]
  have hle := Q.posPart_form_le (u - v)
  have hsub_eq :
      (⟨((u - v : Q.domain) : Lp ℝ 2 μ) ⊔ 0, Q.posPart_mem_domain (u - v)⟩ : Q.domain) = u :=
    Subtype.ext hpos_eq
  rw [hsub_eq] at hle
  have hexp : Q.form (u - v) (u - v) = Q.form u u - 2 * Q.form u v + Q.form v v := by
    simp only [map_sub, LinearMap.sub_apply, Q.symm v u]; ring
  rw [hexp] at hle
  by_contra hgt
  rw [not_le] at hgt
  let ε : ℝ := Q.form u v / (Q.form v v + 1)
  have hε : 0 < ε := div_pos hgt (by linarith [Q.nonneg v])
  have hle' := Q.posPart_form_le (u - ε • v)
  have hpos_eq' : ((u - ε • v : Q.domain) : Lp ℝ 2 μ) ⊔ 0 = (u : Lp ℝ 2 μ) := by
    change (u.1 - ε • v.1) ⊔ 0 = u.1
    apply Lp.ext
    filter_upwards [Lp.coeFn_sup (u.1 - ε • v.1) 0,
      Lp.coeFn_sub u.1 (ε • v.1),
      Lp.coeFn_smul ε v.1, Lp.coeFn_zero ℝ 2 μ, (Lp.coeFn_nonneg u.1).mpr hu,
      (Lp.coeFn_nonneg v.1).mpr hv, hdisj] with x hs hsub hsm hz hux hvx hd
    rw [Pi.zero_apply] at hux hvx
    rw [hs, Pi.sup_apply, hsub, Pi.sub_apply, hsm, Pi.smul_apply, smul_eq_mul,
      hz, Pi.zero_apply]
    rcases mul_eq_zero.mp hd with hu0 | hv0
    · rw [hu0, zero_sub, max_eq_right (neg_nonpos.mpr (mul_nonneg hε.le hvx))]
    · rw [hv0, mul_zero, sub_zero, max_eq_left hux]
  have hsub_eq' :
      (⟨((u - ε • v : Q.domain) : Lp ℝ 2 μ) ⊔ 0,
        Q.posPart_mem_domain (u - ε • v)⟩ : Q.domain) = u :=
    Subtype.ext hpos_eq'
  rw [hsub_eq'] at hle'
  have hexp' : Q.form (u - ε • v) (u - ε • v) =
      Q.form u u - 2 * ε * Q.form u v + ε ^ 2 * Q.form v v := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      Q.symm v u]; ring
  rw [hexp'] at hle'
  have hcalc : ε * Q.form v v < Q.form u v := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [Q.nonneg v])]
    nlinarith
  nlinarith

/-- Every order ideal between Dirichlet form domains is an algebraic ideal. -/
theorem isAlgebraicIdeal_of_isOrderIdeal_domain {Q Q' : DirichletForm μ}
    (hord : IsOrderIdeal Q.domain Q'.domain) : IsAlgebraicIdeal Q.domain Q'.domain := by
  refine ⟨hord.1, fun f hf g hg hf_top hg_top fg hfg ↦ ?_⟩
  have hfg_Q' : fg ∈ Q'.domain :=
    Q'.mul_mem_of_memLp_top (hord.1 hf) hg hf_top hg_top hfg
  let M := (eLpNorm (g : X → ℝ) ⊤ μ).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hle : |fg| ≤ |M • f| := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_abs fg, Lp.coeFn_abs (M • f), Lp.coeFn_smul M f, hfg,
      ae_abs_le_eLpNorm_top hg_top] with x ha1 ha2 hsm hfgx hgx
    rw [ha1, ha2, hsm, Pi.smul_apply, smul_eq_mul, hfgx, abs_mul, abs_mul,
      abs_of_nonneg hM, mul_comm]
    exact mul_le_mul_of_nonneg_right hgx (abs_nonneg _)
  exact hord.2 (M • f) (Q.domain.smul_mem M hf) fg hfg_Q' hle

end DirichletForm

end IdealsAndLattice

end Analysis
