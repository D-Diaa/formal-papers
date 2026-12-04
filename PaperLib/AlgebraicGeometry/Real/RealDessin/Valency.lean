module

public import PaperLib.AlgebraicGeometry.Real.RealDessin.Branches

import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Topology.ClusterSet
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Proper

/-!
# Split Real Rational Maps: Branch Endpoints, Saturation at Infinity, and Disk Complements

Endpoint, saturation-at-infinity, and complement-topology theory for regular split real rational
maps $\varphi(z) = c \prod_{k \in \iota} (a_k + b_k z)^{\lambda_k}$ with $|\iota| \ge 2$ whose
finite non-special critical points are all real:

* Two-endpoint and simple-arc characterization of every upper-half-plane branch component, affine
  arc extraction between finite real vertices, and exclusion of a projective non-special critical
  point at $\infty$ when $|\iota| - 2$ finite real non-special critical points already exist.
* Homeomorphism of every connected component of $\mathbb{CP}^1 \setminus \Gamma$ with the open
  unit disk $\mathbb{D}$.

## Main declarations

* `RealDessin.SplitRatMap.exists_endpoints_of_mem_upperBranchComponents`
* `RealDessin.SplitRatMap.exists_affine_arc_of_upperPairBranchSet`
* `RealDessin.SplitRatMap.not_isProjNonSpecialCritPoint_infty_of_ncard_real_crit_eq`
* `RealDessin.SplitRatMap.nonempty_homeomorph_ball_of_connectedComponentIn_compl_dessinSet`
-/

public section

open Filter Set Topology
open scoped ComplexConjugate OnePoint Polynomial unitInterval

namespace RealDessin

/-! ### Branch endpoints, affine arcs, and saturation at infinity -/

section BranchEndpoints

namespace SplitRatMap

variable {ι : Type*} [Fintype ι]

private lemma tendsto_ratio_one_sub_atTop :
    Tendsto (fun t : ℝ ↦ (1 - t) / t) (𝓝[Set.Ioo (0 : ℝ) 1] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hM : 0 < max M 0 + 2 := by positivity
  let δ : ℝ := (max M 0 + 2)⁻¹
  have hδ : 0 < δ := by positivity
  filter_upwards [inter_mem_nhdsWithin (Set.Ioo (0 : ℝ) 1) (Metric.ball_mem_nhds 0 hδ)] with t ht
  have ht0 : 0 < t := ht.1.1
  have htlt : t < δ := by
    have hball := Metric.mem_ball.mp ht.2
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0] at hball; exact hball
  have h1 : 1 / δ < 1 / t := one_div_lt_one_div_of_lt ht0 htlt
  have h2 : max M 0 + 2 = 1 / δ := by simp [δ]
  have h3 : (1 - t) / t = 1 / t - 1 := by field_simp
  have hMle : M ≤ max M 0 := le_max_left M 0
  linarith

private lemma exists_interval_param_of_open_ordConnected {J : Set ℝ} (hJ_ne : J.Nonempty)
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hJ_sign : J ⊆ Set.Ioi 0 ∨ J ⊆ Set.Iio 0) :
    ∃ (τ : ℝ → ℝ) (a b : OnePoint ℂ), a ≠ b ∧ a ∈ realProjLine ∧ b ∈ realProjLine ∧
      ContinuousOn τ (Set.Ioo 0 1) ∧ Set.InjOn τ (Set.Ioo 0 1) ∧
      τ '' Set.Ioo 0 1 = J ∧
      Tendsto (fun t ↦ ((τ t : ℂ) : OnePoint ℂ)) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 a) ∧
      Tendsto (fun t ↦ ((τ t : ℂ) : OnePoint ℂ)) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 b) ∧
      (∀ y ∈ J, ((y : ℂ) : OnePoint ℂ) ≠ a ∧ ((y : ℂ) : OnePoint ℂ) ≠ b) := by
  have hcoe_atTop : ∀ {f : ℝ → ℝ} {l : Filter ℝ}, Tendsto (fun t ↦ |f t|) l atTop →
      Tendsto (fun t ↦ ((f t : ℂ) : OnePoint ℂ)) l (𝓝 ∞) := fun {f l} hf ↦ by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    simpa [Complex.norm_real] using hf
  by_cases hbb : BddBelow J
  · by_cases hba : BddAbove J
    · set a₀ := sInf J; set b₀ := sSup J
      have hJ_eq : J = Set.Ioo a₀ b₀ := subset_antisymm
        (fun x hx ↦ ⟨lt_of_le_of_ne (csInf_le hbb hx) (fun h ↦ by
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open x hx
            have hlt : x - ε / 2 ∈ J := hball (by
              rw [Metric.mem_ball, Real.dist_eq,
                show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
              linarith)
            linarith [csInf_le hbb hlt]),
          lt_of_le_of_ne (le_csSup hba hx) (fun h ↦ by
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open x hx
            have hgt : x + ε / 2 ∈ J := hball (by
              rw [Metric.mem_ball, Real.dist_eq,
                show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (half_pos hε)]
              linarith)
            linarith [le_csSup hba hgt])⟩)
        (fun x ⟨hax, hxb⟩ ↦ by
          obtain ⟨y₁, hy₁, hy₁x⟩ := exists_lt_of_csInf_lt hJ_ne hax
          obtain ⟨y₂, hy₂, hxy₂⟩ := exists_lt_of_lt_csSup hJ_ne hxb
          exact hJ_ord.out hy₁ hy₂ ⟨hy₁x.le, hxy₂.le⟩)
      have hab : a₀ < b₀ := by rcases hJ_ne with ⟨x, hx⟩; rw [hJ_eq] at hx; linarith [hx.1, hx.2]
      let τ : ℝ → ℝ := fun t ↦ a₀ + t * (b₀ - a₀)
      refine ⟨τ, ((a₀ : ℂ) : OnePoint ℂ), ((b₀ : ℂ) : OnePoint ℂ),
        fun h ↦ hab.ne (Complex.ofReal_injective (OnePoint.coe_injective h)),
        by simp, by simp, (continuous_const.add (continuous_id.mul continuous_const)).continuousOn,
        fun s _ t _ hst ↦ mul_right_cancel₀ (sub_pos.mpr hab).ne' (add_left_cancel hst), ?_,
        ?_, ?_, fun y hy ↦ by
          rw [hJ_eq] at hy
          exact ⟨fun h ↦ hy.1.ne' (Complex.ofReal_injective (OnePoint.coe_injective h)),
            fun h ↦ hy.2.ne (Complex.ofReal_injective (OnePoint.coe_injective h))⟩⟩
      · ext y; rw [hJ_eq]; constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          exact ⟨by dsimp [τ]; nlinarith, by dsimp [τ]; nlinarith⟩
        · rintro ⟨h1, h2⟩
          refine ⟨(y - a₀) / (b₀ - a₀), ⟨div_pos (sub_pos.mpr h1) (sub_pos.mpr hab),
            (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right h2 a₀)⟩, ?_⟩
          dsimp [τ]; field_simp [sub_pos.mpr hab |>.ne']; ring
      · have hcont : Continuous (fun t : ℝ ↦ ((τ t : ℂ) : OnePoint ℂ)) :=
          OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
            (continuous_const.add (continuous_id.mul continuous_const)))
        have h0 : ((τ 0 : ℂ) : OnePoint ℂ) = ((a₀ : ℂ) : OnePoint ℂ) := by simp [τ]
        exact h0 ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      · have hcont : Continuous (fun t : ℝ ↦ ((τ t : ℂ) : OnePoint ℂ)) :=
          OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
            (continuous_const.add (continuous_id.mul continuous_const)))
        have h1 : ((τ 1 : ℂ) : OnePoint ℂ) = ((b₀ : ℂ) : OnePoint ℂ) := by simp [τ]
        exact h1 ▸ (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    · set a₀ := sInf J
      have hJ_eq : J = Set.Ioi a₀ := subset_antisymm
        (fun x hx ↦ lt_of_le_of_ne (csInf_le hbb hx) (fun h ↦ by
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open x hx
          have hlt : x - ε / 2 ∈ J := hball (by
            rw [Metric.mem_ball, Real.dist_eq,
              show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
            linarith)
          linarith [csInf_le hbb hlt]))
        (fun x hax ↦ by
          obtain ⟨y₁, hy₁, hy₁x⟩ := exists_lt_of_csInf_lt hJ_ne hax
          obtain ⟨y₂, hy₂, hxy₂⟩ := not_bddAbove_iff.mp hba x
          exact hJ_ord.out hy₁ hy₂ ⟨hy₁x.le, hxy₂.le⟩)
      let τ : ℝ → ℝ := fun t ↦ a₀ + t / (1 - t)
      have hswap : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝[Set.Ioo (0 : ℝ) 1] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have h10 : (1 : ℝ) - 1 = 0 := sub_self 1
            have hc : ContinuousAt (fun t : ℝ ↦ 1 - t) 1 := continuousAt_const.sub continuousAt_id
            exact h10 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      have htend_inf : Tendsto (fun t ↦ ((τ t : ℂ) : OnePoint ℂ))
          (𝓝[Set.Ioo (0 : ℝ) 1] 1) (𝓝 ∞) := by
        apply hcoe_atTop
        have h1 : Tendsto (fun t : ℝ ↦ t / (1 - t)) (𝓝[Set.Ioo (0 : ℝ) 1] 1) atTop := by
          have := tendsto_ratio_one_sub_atTop.comp hswap
          refine this.congr fun t ↦ ?_; simp [Function.comp_apply]
        have h2 := tendsto_atTop_add_const_left _ a₀ h1
        refine Filter.tendsto_atTop_mono (fun t ↦ le_abs_self (τ t)) h2
      refine ⟨τ, ((a₀ : ℂ) : OnePoint ℂ), ∞, OnePoint.coe_ne_infty _, by simp,
        infty_mem_realProjLine,
        continuousOn_const.add (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ sub_ne_zero.mpr ht.2.ne'),
        fun s hs t ht hst ↦ by
          have h1 : s / (1 - s) = t / (1 - t) := add_left_cancel hst
          have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
          have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
          rw [div_eq_div_iff hs1 ht1] at h1; linarith,
        ?_, ?_, htend_inf, fun y hy ↦ by
          rw [hJ_eq] at hy
          exact ⟨fun h ↦ hy.ne' (Complex.ofReal_injective (OnePoint.coe_injective h)),
            OnePoint.coe_ne_infty _⟩⟩
      · ext y; rw [hJ_eq]; constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          rw [Set.mem_Ioi]; dsimp [τ]; linarith [div_pos ht0 (sub_pos.mpr ht1)]
        · intro hy
          have hpos : 0 < y - a₀ := sub_pos.mpr hy
          refine ⟨(y - a₀) / (1 + (y - a₀)), ⟨by positivity,
            (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
          dsimp [τ]; field_simp [(show 1 + (y - a₀) ≠ 0 by positivity),
            (show 1 - (y - a₀) / (1 + (y - a₀)) ≠ 0 by
              rw [show 1 - (y - a₀) / (1 + (y - a₀)) = 1 / (1 + (y - a₀)) by field_simp; ring]
              positivity)]; ring
      · have hcont : ContinuousAt (fun t : ℝ ↦ ((τ t : ℂ) : OnePoint ℂ)) 0 :=
          OnePoint.continuous_coe.continuousAt.comp <|
            Complex.continuous_ofReal.continuousAt.comp <|
              continuousAt_const.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
                (by norm_num))
        simpa [τ] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hba : BddAbove J := by
      by_contra hna
      obtain ⟨y₁, hy₁, hy₁0⟩ := not_bddBelow_iff.mp hbb 0
      obtain ⟨y₂, hy₂, h0y₂⟩ := not_bddAbove_iff.mp hna 0
      have h0J : (0 : ℝ) ∈ J := hJ_ord.out hy₁ hy₂ ⟨hy₁0.le, h0y₂.le⟩
      rcases hJ_sign with hpos | hneg
      · exact lt_irrefl 0 (hpos h0J)
      · exact lt_irrefl 0 (hneg h0J)
    set b₀ := sSup J
    have hJ_eq : J = Set.Iio b₀ := subset_antisymm
      (fun x hx ↦ lt_of_le_of_ne (le_csSup hba hx) (fun h ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open x hx
        have hgt : x + ε / 2 ∈ J := hball (by
          rw [Metric.mem_ball, Real.dist_eq,
            show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (half_pos hε)]
          linarith)
        linarith [le_csSup hba hgt]))
      (fun x hxb ↦ by
        obtain ⟨y₁, hy₁, hy₁x⟩ := not_bddBelow_iff.mp hbb x
        obtain ⟨y₂, hy₂, hxy₂⟩ := exists_lt_of_lt_csSup hJ_ne hxb
        exact hJ_ord.out hy₁ hy₂ ⟨hy₁x.le, hxy₂.le⟩)
    let τ : ℝ → ℝ := fun t ↦ b₀ - (1 - t) / t
    have htend0 : Tendsto (fun t ↦ ((τ t : ℂ) : OnePoint ℂ))
        (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 ∞) := by
      apply hcoe_atTop
      have h1 := tendsto_atTop_add_const_left _ (-b₀) tendsto_ratio_one_sub_atTop
      refine Filter.tendsto_atTop_mono (fun t ↦ ?_) h1
      have habs : |-b₀ + (1 - t) / t| = |τ t| := by rw [← abs_neg]; congr 1; dsimp [τ]; ring
      rw [← habs]; exact le_abs_self _
    refine ⟨τ, ∞, ((b₀ : ℂ) : OnePoint ℂ), OnePoint.infty_ne_coe _, infty_mem_realProjLine,
      by simp,
      continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).div continuousOn_id
        fun t ht ↦ ht.1.ne'),
      fun s hs t ht hst ↦ by
        have h1 : (1 - s) / s = (1 - t) / t := by linarith
        rw [div_eq_div_iff hs.1.ne' ht.1.ne'] at h1; linarith,
      ?_, htend0, ?_, fun y hy ↦ by
        rw [hJ_eq] at hy
        exact ⟨OnePoint.coe_ne_infty _,
          fun h ↦ hy.ne (Complex.ofReal_injective (OnePoint.coe_injective h))⟩⟩
    · ext y; rw [hJ_eq]; constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        rw [Set.mem_Iio]; dsimp [τ]; linarith [div_pos (sub_pos.mpr ht1) ht0]
      · intro hy
        have hpos : 0 < b₀ - y := sub_pos.mpr hy
        refine ⟨1 / (1 + (b₀ - y)), ⟨by positivity,
          (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
        dsimp [τ]; field_simp [(show 1 + (b₀ - y) ≠ 0 by positivity)]; ring
    · have hcont : ContinuousAt (fun t : ℝ ↦ ((τ t : ℂ) : OnePoint ℂ)) 1 :=
        OnePoint.continuous_coe.continuousAt.comp <| Complex.continuous_ofReal.continuousAt.comp <|
          continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).div continuousAt_id
            one_ne_zero)
      simpa [τ] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Every upper-half-plane branch component $B$ has exactly two distinct real projective endpoints
$p \neq q$ in $\overline{B} \cap \mathbb{RP}^1$, each either a special point or a projective
non-special critical point, and is parametrized by a simple upper branch arc $\gamma$ from $p$
to $q$. -/
theorem exists_endpoints_of_mem_upperBranchComponents {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {B : Set ℂ} (hB : B ∈ φ.upperBranchComponents) :
    ∃ (p q : OnePoint ℝ) (γ : C(unitInterval, OnePoint ℂ)),
      p ≠ q ∧ φ.IsUpperBranchArc p q γ ∧
      (∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 → ∃ z ∈ B, γ t = (z : OnePoint ℂ)) ∧
      (((↑) : ℂ → OnePoint ℂ) '' B =
        γ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1}) ∧
      (closure ((↑) '' B : Set (OnePoint ℂ)) ∩ realProjLine =
        {embedRealProj p, embedRealProj q}) ∧
      ((∃ k : ι, p = φ.projRoot k) ∨ φ.IsProjNonSpecialCritPoint p) ∧
      ((∃ k : ι, q = φ.projRoot k) ∨ φ.IsProjNonSpecialCritPoint q) := by
  classical
  obtain ⟨J, e, hJ_ne, hJ_open, hJ_ord, hJ_sign, he, hre_eq⟩ :=
    exists_homeomorph_interval_of_mem_upperBranchComponents hφ hreal hB
  obtain ⟨τ, a, b, hab, ha_real, hb_real, hτ_cont, hτ_inj, hτ_img, hτ0, hτ1, hJ_ne_ab⟩ :=
    exists_interval_param_of_open_ordConnected hJ_ne hJ_open hJ_ord hJ_sign
  let γ₀ : ℝ → OnePoint ℂ := fun t ↦
    if ht : t ∈ Set.Ioo (0 : ℝ) 1 then
      ((e.symm ⟨τ t, hτ_img ▸ ⟨t, ht, rfl⟩⟩).1 : OnePoint ℂ)
    else ∞
  have hγ₀_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ z ∈ B, γ₀ t = (z : OnePoint ℂ) ∧
      φ.evalProj (γ₀ t) = ((τ t : ℂ) : OnePoint ℂ) := fun t ht ↦ by
    set u := e.symm ⟨τ t, hτ_img ▸ ⟨t, ht, rfl⟩⟩
    refine ⟨u.1, u.2, by simp only [γ₀, ht, dite_true, u], ?_⟩
    simp only [γ₀, ht, dite_true]
    rw [evalProj_coe_of_im_ne_zero hφ
      ((mem_upperDessinSet_iff φ u.1).mp
        (subset_upperDessinSet_of_mem_upperBranchComponents hB u.2)).1.ne',
      hre_eq u.1 u.2, ← he u, e.apply_symm_apply]
  have hγ₀_cont : ContinuousOn γ₀ (Set.Ioo (0 : ℝ) 1) := by
    let f : Set.Ioo (0 : ℝ) 1 → J := fun t ↦ ⟨τ t.1, hτ_img ▸ ⟨t.1, t.2, rfl⟩⟩
    have hf : Continuous f := (continuousOn_iff_continuous_domRestrict.mp hτ_cont).subtype_mk _
    have hcomp : Continuous (fun t : Set.Ioo (0 : ℝ) 1 ↦ ((e.symm (f t)).1 : OnePoint ℂ)) :=
      OnePoint.continuous_coe.comp (continuous_subtype_val.comp (e.symm.continuous.comp hf))
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_)
    exact hcomp.congr fun t ↦ by simp only [Set.domRestrict_apply, γ₀, t.2, dite_true, f]
  have hγ₀_img : γ₀ '' Set.Ioo (0 : ℝ) 1 = ((↑) : ℂ → OnePoint ℂ) '' B := by
    ext P; constructor
    · rintro ⟨t, ht, rfl⟩; obtain ⟨z, hzB, hEq, _⟩ := hγ₀_mem t ht; exact ⟨z, hzB, hEq.symm⟩
    · rintro ⟨z, hzB, rfl⟩
      have hy : (e ⟨z, hzB⟩ : ℝ) ∈ τ '' Set.Ioo 0 1 := hτ_img.symm ▸ (e ⟨z, hzB⟩).2
      rcases hy with ⟨t, ht, hτt⟩
      refine ⟨t, ht, ?_⟩
      simp only [γ₀, ht, dite_true]
      have hJeq : (⟨τ t, hτ_img ▸ ⟨t, ht, rfl⟩⟩ : J) = e ⟨z, hzB⟩ := Subtype.ext hτt
      rw [hJeq, e.symm_apply_apply]
  have hγ₀_inj : Set.InjOn γ₀ (Set.Ioo (0 : ℝ) 1) := fun s hs t ht hst ↦ by
    obtain ⟨_, _, _, hs_ev⟩ := hγ₀_mem s hs
    obtain ⟨_, _, _, ht_ev⟩ := hγ₀_mem t ht
    rw [hst] at hs_ev
    exact hτ_inj hs ht (Complex.ofReal_injective (OnePoint.coe_injective (hs_ev.symm.trans ht_ev)))
  have hend : ∀ (w : ℝ) (v : OnePoint ℂ), (w = 0 ∨ w = 1) → v ∈ realProjLine →
      (∀ y ∈ J, ((y : ℂ) : OnePoint ℂ) ≠ v) →
      Tendsto (fun t ↦ ((τ t : ℂ) : OnePoint ℂ)) (𝓝[Set.Ioo (0 : ℝ) 1] w) (𝓝 v) →
      ∃ p : OnePoint ℝ, Tendsto γ₀ (𝓝[Set.Ioo (0 : ℝ) 1] w) (𝓝 (embedRealProj p)) ∧
        φ.evalProj (embedRealProj p) = v := by
    intro w v hw hv_real hJ_ne_v htv
    have hw_cl : w ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; rcases hw with rfl | rfl <;> simp
    have hcl_sub : TauCeti.clusterSetOn γ₀ (Set.Ioo (0 : ℝ) 1) w ⊆ φ.evalProj ⁻¹' {v} := by
      intro P hP
      have hmap : MapClusterPt (φ.evalProj P) (𝓝[Set.Ioo (0 : ℝ) 1] w) (φ.evalProj ∘ γ₀) :=
        ((TauCeti.mem_clusterSetOn_iff.mp hP).map (φ.continuous_evalProj hφ).continuousAt
          tendsto_map)
      have hev_eq : (φ.evalProj ∘ γ₀) =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] w]
          fun t ↦ ((τ t : ℂ) : OnePoint ℂ) :=
        eventually_nhdsWithin_of_forall fun t ht ↦ by
          obtain ⟨_, _, _, h⟩ := hγ₀_mem t ht
          exact h
      have htv' : Tendsto (φ.evalProj ∘ γ₀) (𝓝[Set.Ioo (0 : ℝ) 1] w) (𝓝 v) :=
        htv.congr' hev_eq.symm
      have : (𝓝 (φ.evalProj P) ⊓ map (φ.evalProj ∘ γ₀) (𝓝[Set.Ioo (0 : ℝ) 1] w)).NeBot :=
        hmap.clusterPt
      exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
        (tendsto_nhds_unique (f := id) (tendsto_id.mono_left inf_le_left)
          (tendsto_id.mono_left (inf_le_right.trans htv'))))
    have hpreconn : IsPreconnected (TauCeti.clusterSetOn γ₀ (Set.Ioo (0 : ℝ) 1) w) :=
      TauCeti.isPreconnected_clusterSetOn isCompact_univ (Set.mapsTo_univ _ _) hγ₀_cont <|
        TauCeti.isPreconnectedApproachAt_of_isPreconnected_inter_ball zero_lt_one fun r _ _ ↦
          ((convex_Ioo (0 : ℝ) 1).inter (convex_ball w r)).isPreconnected
    have hsubsing : (TauCeti.clusterSetOn γ₀ (Set.Ioo (0 : ℝ) 1) w).Subsingleton := by
      have hfin : (TauCeti.clusterSetOn γ₀ (Set.Ioo (0 : ℝ) 1) w).Finite :=
        (finite_preimage_evalProj_singleton hφ hm v).subset hcl_sub
      intro x hx y hy
      by_contra hne
      have hclx : IsClosed ({x} : Set (OnePoint ℂ)) := isClosed_singleton
      have hcly : IsClosed (TauCeti.clusterSetOn γ₀ (Set.Ioo (0 : ℝ) 1) w \ {x}) :=
        (hfin.sdiff (t := {x})).isClosed
      have hdisj : Disjoint ({x} : Set (OnePoint ℂ))
          (TauCeti.clusterSetOn γ₀ (Set.Ioo (0 : ℝ) 1) w \ {x}) :=
        Set.disjoint_singleton_left.mpr (fun h ↦ h.2 rfl)
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hpreconn) _ _ hclx hcly
        (fun z hz ↦ if hzx : z = x then Or.inl hzx else Or.inr ⟨hz, hzx⟩)
        (by rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.inter_empty]) with hsub1 | hsub2
      · exact hne (hsub1 hy).symm
      · exact (hsub2 hx).2 rfl
    obtain ⟨P, hP_tend⟩ := TauCeti.exists_tendsto_of_clusterSetOn_subsingleton isCompact_univ
      (Set.mapsTo_univ _ _) hw_cl hsubsing
    have hP_mem : P ∈ TauCeti.clusterSetOn γ₀ (Set.Ioo (0 : ℝ) 1) w := by
      rw [TauCeti.clusterSetOn_eq_singleton_of_tendsto hw_cl hP_tend]; rfl
    have hP_ev : φ.evalProj P = v := hcl_sub hP_mem
    have hP_real : P ∈ realProjLine := by
      induction P using OnePoint.rec with
      | infty => exact infty_mem_realProjLine
      | coe z =>
        rw [coe_mem_realProjLine_iff]
        by_contra him_ne
        have him_pos : 0 < z.im := by
          have hclB : (z : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' B) :=
            hγ₀_img ▸ TauCeti.clusterSetOn_subset_closure_image hP_mem
          have hge : 0 ≤ z.im := by
            by_contra hlt; push Not at hlt
            obtain ⟨_, hL, ⟨u, huB, hu_eq⟩⟩ := mem_closure_iff.mp hclB lowerHalfProj
              isOpen_lowerHalfProj ((coe_mem_lowerHalfProj_iff z).mpr hlt)
            rw [← hu_eq, coe_mem_lowerHalfProj_iff] at hL
            linarith [((mem_upperDessinSet_iff φ u).mp
              (subset_upperDessinSet_of_mem_upperBranchComponents hB huB)).1]
          exact lt_of_le_of_ne hge (Ne.symm him_ne)
        have hz_up : z ∈ φ.upperDessinSet :=
          (mem_upperDessinSet_iff φ z).mpr ⟨him_pos, (mem_dessinSet_iff φ _).mpr (hP_ev ▸ hv_real)⟩
        obtain ⟨loc, δ, hδ, hsrc, hsub_up, hloc_eq, htgt, _⟩ :=
          local_inverse_evalComplex_upperDessin hφ hreal hz_up
        have hre_z : φ.evalComplex z = ((φ.evalComplex z).re : ℂ) := by
          have h1 := (mem_dessinSet_iff φ _).mp ((mem_upperDessinSet_iff φ z).mp hz_up).2
          rw [evalProj_coe_of_im_ne_zero hφ him_pos.ne', coe_mem_realProjLine_iff] at h1
          exact Complex.ext (by simp) (by simp [h1])
        rw [hre_z] at htgt
        obtain ⟨hcont_loc, hg_loc⟩ := real_section_of_local_inverse hφ hsub_up hloc_eq htgt
        have hclB : (z : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' B) :=
          hγ₀_img ▸ TauCeti.clusterSetOn_subset_closure_image hP_mem
        obtain ⟨_, ⟨u, hu_src, rfl⟩, ⟨w', hw'B, hwu⟩⟩ := mem_closure_iff.mp hclB _
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ loc.open_source) ⟨z, hsrc, rfl⟩
        have huB : u ∈ B := OnePoint.coe_injective hwu ▸ hw'B
        have hloc_img_sub : (fun t : ℝ ↦ loc.symm (t : ℂ)) '' Metric.ball (φ.evalComplex z).re δ ⊆
            φ.upperDessinSet := by rintro _ ⟨t, ht, rfl⟩; exact (hg_loc t ht).1
        have hconn_loc : IsPreconnected
            ((fun t : ℝ ↦ loc.symm (t : ℂ)) '' Metric.ball (φ.evalComplex z).re δ) :=
          (convex_ball _ _).isPreconnected.image _ hcont_loc
        have hu_mem : u ∈ (fun t : ℝ ↦ loc.symm (t : ℂ)) '' Metric.ball (φ.evalComplex z).re δ := by
          have hu_re := hre_eq u huB
          have htgt_u : loc u ∈ Metric.ball ((φ.evalComplex z).re : ℂ) δ :=
            htgt ▸ loc.map_source hu_src
          rw [hloc_eq u hu_src, hu_re, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
            Complex.norm_real] at htgt_u
          exact ⟨(φ.evalComplex u).re, Metric.mem_ball.mpr htgt_u, by
            dsimp only; rw [← hu_re, ← hloc_eq u hu_src, loc.left_inv hu_src]⟩
        have hz_mem : z ∈ (fun t : ℝ ↦ loc.symm (t : ℂ)) '' Metric.ball (φ.evalComplex z).re δ :=
          ⟨(φ.evalComplex z).re, Metric.mem_ball_self hδ, by
            dsimp only; rw [← hre_z, ← hloc_eq z hsrc, loc.left_inv hsrc]⟩
        rcases (mem_upperBranchComponents_iff φ B).mp hB with ⟨z₀, hz₀, hB_eq⟩
        have hzB : z ∈ B := by
          rw [hB_eq] at huB ⊢
          have hsubB := hconn_loc.subset_connectedComponentIn hu_mem hloc_img_sub
          rw [connectedComponentIn_eq huB]; exact hsubB hz_mem
        have hv_eq : ((e ⟨z, hzB⟩ : ℝ) : ℂ) = φ.evalComplex z := by
          rw [he ⟨z, hzB⟩, ← hre_z]
        exact (hJ_ne_v (e ⟨z, hzB⟩).1 (e ⟨z, hzB⟩).2) <| by
          rw [hv_eq, ← evalProj_coe_of_im_ne_zero hφ him_pos.ne', hP_ev]
    rw [realProjLine_def] at hP_real
    obtain ⟨p, rfl⟩ := hP_real
    exact ⟨p, hP_tend, hP_ev⟩
  obtain ⟨p, hp_tend, hp_ev⟩ := hend 0 a (Or.inl rfl) ha_real (fun y hy ↦ (hJ_ne_ab y hy).1) hτ0
  obtain ⟨q, hq_tend, hq_ev⟩ := hend 1 b (Or.inr rfl) hb_real (fun y hy ↦ (hJ_ne_ab y hy).2) hτ1
  have hpq : p ≠ q := fun h ↦ hab (hp_ev.symm.trans (h ▸ hq_ev))
  have hcl_Ioo : closure (Set.Ioo (0 : ℝ) 1) = Set.Icc 0 1 := closure_Ioo zero_ne_one
  have hfront : frontier (Set.Ioo (0 : ℝ) 1) = {0, 1} := by
    rw [frontier, hcl_Ioo, interior_Ioo]; ext x; simp only [Set.mem_sdiff, Set.mem_Icc,
      Set.mem_Ioo, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hnot⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right; by_contra hx1
        exact hnot ⟨lt_of_le_of_ne h0 (Ne.symm hx0), lt_of_le_of_ne h1 hx1⟩
    · rintro (rfl | rfl) <;> constructor <;> simp
  obtain ⟨g, hg_cont, hg_eq⟩ := TauCeti.exists_continuousOn_closure_eqOn hγ₀_cont isCompact_univ
    (Set.mapsTo_univ _ _) fun w hw ↦ by
      rw [hfront] at hw
      rcases hw with rfl | rfl
      · rw [TauCeti.clusterSetOn_eq_singleton_of_tendsto (by rw [hcl_Ioo]; simp) hp_tend]
        exact Set.subsingleton_singleton
      · rw [TauCeti.clusterSetOn_eq_singleton_of_tendsto (by rw [hcl_Ioo]; simp) hq_tend]
        exact Set.subsingleton_singleton
  have hg0 : g 0 = embedRealProj p := by
    have : (𝓝[Set.Ioo (0 : ℝ) 1] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [hcl_Ioo]; simp)
    have h1 := (hg_cont 0 (by rw [hcl_Ioo]; simp)).mono_left (nhdsWithin_mono 0 subset_closure)
    exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hg_eq)) hp_tend
  have hg1 : g 1 = embedRealProj q := by
    have : (𝓝[Set.Ioo (0 : ℝ) 1] 1).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [hcl_Ioo]; simp)
    have h1 := (hg_cont 1 (by rw [hcl_Ioo]; simp)).mono_left (nhdsWithin_mono 1 subset_closure)
    exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hg_eq)) hq_tend
  let γ : C(unitInterval, OnePoint ℂ) :=
    ⟨fun t ↦ g t.1, continuousOn_iff_continuous_domRestrict.mp (by rwa [hcl_Ioo] at hg_cont)⟩
  have hγ_int : ∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 →
      ∃ z ∈ B, γ t = (z : OnePoint ℂ) := fun t ht0 ht1 ↦ by
    obtain ⟨z, hzB, hEq, _⟩ := hγ₀_mem t.1 ⟨ht0, ht1⟩
    exact ⟨z, hzB, (hg_eq ⟨ht0, ht1⟩).trans hEq⟩
  have hγ_inj : Function.Injective γ := fun s t hst ↦ by
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs0 <;> rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
    · linarith
    · have hgs : γ s = embedRealProj p := by
        change g s.1 = embedRealProj p; rw [← hs0, hg0]
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · exact Subtype.ext (hs0.symm.trans ht0)
      · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · exfalso; apply hpq; apply embedRealProj_injective
          have hgt : γ t = embedRealProj q := by change g t.1 = embedRealProj q; rw [ht1, hg1]
          exact hgs.symm.trans (hst.trans hgt)
        · exfalso; obtain ⟨z, hzB, hzt⟩ := hγ_int t ht0 ht1
          have hreal_z : (z : OnePoint ℂ) ∈ realProjLine :=
            hzt ▸ hst ▸ hgs ▸ embedRealProj_mem_realProjLine p
          rw [coe_mem_realProjLine_iff] at hreal_z
          exact ((mem_upperDessinSet_iff φ z).mp
            (subset_upperDessinSet_of_mem_upperBranchComponents hB hzB)).1.ne' hreal_z
    · have hgs : γ s = embedRealProj q := by
        change g s.1 = embedRealProj q; rw [hs1, hg1]
      rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · exfalso; apply hpq; apply embedRealProj_injective
        have hgt : γ t = embedRealProj p := by change g t.1 = embedRealProj p; rw [← ht0, hg0]
        exact hgt.symm.trans (hst.symm.trans hgs)
      · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · exact Subtype.ext (hs1.trans ht1.symm)
        · exfalso; obtain ⟨z, hzB, hzt⟩ := hγ_int t ht0 ht1
          have hreal_z : (z : OnePoint ℂ) ∈ realProjLine :=
            hzt ▸ hst ▸ hgs ▸ embedRealProj_mem_realProjLine q
          rw [coe_mem_realProjLine_iff] at hreal_z
          exact ((mem_upperDessinSet_iff φ z).mp
            (subset_upperDessinSet_of_mem_upperBranchComponents hB hzB)).1.ne' hreal_z
    · rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · exfalso; obtain ⟨z, hzB, hzs⟩ := hγ_int s hs0 hs1
        have hgt : γ t = embedRealProj p := by change g t.1 = embedRealProj p; rw [← ht0, hg0]
        have hreal_z : (z : OnePoint ℂ) ∈ realProjLine :=
          hzs ▸ hst.symm ▸ hgt ▸ embedRealProj_mem_realProjLine p
        rw [coe_mem_realProjLine_iff] at hreal_z
        exact ((mem_upperDessinSet_iff φ z).mp
          (subset_upperDessinSet_of_mem_upperBranchComponents hB hzB)).1.ne' hreal_z
      · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · exfalso; obtain ⟨z, hzB, hzs⟩ := hγ_int s hs0 hs1
          have hgt : γ t = embedRealProj q := by change g t.1 = embedRealProj q; rw [ht1, hg1]
          have hreal_z : (z : OnePoint ℂ) ∈ realProjLine :=
            hzs ▸ hst.symm ▸ hgt ▸ embedRealProj_mem_realProjLine q
          rw [coe_mem_realProjLine_iff] at hreal_z
          exact ((mem_upperDessinSet_iff φ z).mp
            (subset_upperDessinSet_of_mem_upperBranchComponents hB hzB)).1.ne' hreal_z
        · exact Subtype.ext <| hγ₀_inj ⟨hs0, hs1⟩ ⟨ht0, ht1⟩ <|
            (hg_eq ⟨hs0, hs1⟩).symm.trans (hst.trans (hg_eq ⟨ht0, ht1⟩))
  have himg_eq : ((↑) : ℂ → OnePoint ℂ) '' B =
      γ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} := by
    rw [← hγ₀_img]; ext P; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1.le, ht.2.le⟩, ht, hg_eq ht⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨t.1, ht, (hg_eq ht).symm⟩
  have hcl_eq : closure (((↑) : ℂ → OnePoint ℂ) '' B) =
      ((↑) : ℂ → OnePoint ℂ) '' B ∪ {embedRealProj p, embedRealProj q} := by
    rw [← hγ₀_img, TauCeti.closure_image_eq_image_union_biUnion_clusterSetOn
      (hcl_Ioo ▸ isCompact_Icc) hγ₀_cont, hfront, Set.biUnion_pair,
      TauCeti.clusterSetOn_eq_singleton_of_tendsto (by rw [hcl_Ioo]; simp) hp_tend,
      TauCeti.clusterSetOn_eq_singleton_of_tendsto (by rw [hcl_Ioo]; simp) hq_tend,
      Set.singleton_union]
  have hcl_inter : closure (((↑) : ℂ → OnePoint ℂ) '' B) ∩ realProjLine =
      {embedRealProj p, embedRealProj q} := by
    rw [hcl_eq]; ext P; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨z, hzB, rfl⟩ | hpair, hPreal⟩
      · rw [coe_mem_realProjLine_iff] at hPreal
        exact (((mem_upperDessinSet_iff φ z).mp
          (subset_upperDessinSet_of_mem_upperBranchComponents hB hzB)).1.ne' hPreal).elim
      · exact hpair
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), embedRealProj_mem_realProjLine p⟩
      · exact ⟨Or.inr (Or.inr rfl), embedRealProj_mem_realProjLine q⟩
  have hvertex : ∀ r : OnePoint ℝ, B ∈ φ.incidentUpperComponents r →
      (∃ k : ι, r = φ.projRoot k) ∨ φ.IsProjNonSpecialCritPoint r := fun r hr ↦ by
    by_contra hnot; push Not at hnot
    have hemp := incidentUpperComponents_eq_empty_of_not_special_not_crit hφ hnot.1 hnot.2
    rw [hemp] at hr; exact hr
  have hp_inc : B ∈ φ.incidentUpperComponents p :=
    (mem_incidentUpperComponents_iff φ p B).mpr ⟨hB, hcl_eq ▸ Or.inr (Set.mem_insert _ _)⟩
  have hq_inc : B ∈ φ.incidentUpperComponents q :=
    (mem_incidentUpperComponents_iff φ q B).mpr ⟨hB, hcl_eq ▸ Or.inr (Set.mem_insert_of_mem _ rfl)⟩
  exact ⟨p, q, γ, hpq, (isUpperBranchArc_iff φ p q γ).mpr ⟨hγ_inj, hg0, hg1, fun t ht0 ht1 ↦ by
      obtain ⟨z, hzB, hzt⟩ := hγ_int t ht0 ht1
      exact ⟨z, subset_upperDessinSet_of_mem_upperBranchComponents hB hzB, hzt⟩⟩,
    hγ_int, himg_eq, hcl_inter, hvertex p hp_inc, hvertex q hq_inc⟩

/-- Affine arc extraction for an upper-half-plane branch component joining two finite real
vertices $u, v \in \mathbb{R}$. -/
theorem exists_affine_arc_of_upperPairBranchSet {φ : SplitRatMap ι} (hφ : φ.IsRegular)
    (hm : 2 ≤ Fintype.card ι) (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {u v : ℝ} {B : Set ℂ} (hB : B ∈ φ.upperPairBranchSet (u : OnePoint ℝ) (v : OnePoint ℝ)) :
    ∃ γ : C(unitInterval, ℂ),
      Function.Injective γ ∧ γ 0 = (u : ℂ) ∧ γ 1 = (v : ℂ) ∧
      (∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ B) ∧
      B = γ '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} := by
  rcases (mem_upperPairBranchSet_iff φ _ _ B).mp hB with ⟨huv_ne, hu_inc, hv_inc⟩
  rw [mem_incidentUpperComponents_iff] at hu_inc hv_inc
  obtain ⟨p, q, γP, hpq, hγP_arc, hγP_int, hγP_img, hcl_inter, _, _⟩ :=
    exists_endpoints_of_mem_upperBranchComponents hφ hm hreal hu_inc.1
  rcases (isUpperBranchArc_iff φ p q γP).mp hγP_arc with ⟨hγP_inj, hγP_0, hγP_1, _⟩
  have hu_mem : embedRealProj (u : OnePoint ℝ) ∈ ({embedRealProj p, embedRealProj q} : Set _) :=
    hcl_inter ▸ ⟨hu_inc.2, embedRealProj_mem_realProjLine _⟩
  have hv_mem : embedRealProj (v : OnePoint ℝ) ∈ ({embedRealProj p, embedRealProj q} : Set _) :=
    hcl_inter ▸ ⟨hv_inc.2, embedRealProj_mem_realProjLine _⟩
  have hγ_dir : ∃ γ' : C(unitInterval, OnePoint ℂ),
      Function.Injective γ' ∧ γ' 0 = ((u : ℂ) : OnePoint ℂ) ∧ γ' 1 = ((v : ℂ) : OnePoint ℂ) ∧
      (∀ t : unitInterval, (0 : ℝ) < (t : ℝ) → (t : ℝ) < 1 → ∃ z ∈ B, γ' t = (z : OnePoint ℂ)) ∧
      (((↑) : ℂ → OnePoint ℂ) '' B =
        γ' '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1}) := by
    rcases hu_mem with hup | huq <;> rcases hv_mem with hvp | hvq
    · exact (huv_ne (embedRealProj_injective (hup.trans hvp.symm))).elim
    · exact ⟨γP, hγP_inj, hγP_0.trans (hup.symm.trans (embedRealProj_coe u)),
        hγP_1.trans (hvq.symm.trans (embedRealProj_coe v)), hγP_int, hγP_img⟩
    · let γ' := γP.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
      refine ⟨γ', hγP_inj.comp (Function.Involutive.injective unitInterval.symm_symm),
        by simpa [γ'] using hγP_1.trans (huq.symm.trans (embedRealProj_coe u)),
        by simpa [γ'] using hγP_0.trans (hvp.symm.trans (embedRealProj_coe v)),
        fun t ht0 ht1 ↦ hγP_int (unitInterval.symm t)
          (by rw [unitInterval.coe_symm_eq]; linarith) (by rw [unitInterval.coe_symm_eq]; linarith),
        ?_⟩
      rw [hγP_img]; ext P; constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨unitInterval.symm t, ⟨by rw [unitInterval.coe_symm_eq]; linarith,
          by rw [unitInterval.coe_symm_eq]; linarith⟩, by simp [γ']⟩
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        exact ⟨unitInterval.symm t, ⟨by rw [unitInterval.coe_symm_eq]; linarith,
          by rw [unitInterval.coe_symm_eq]; linarith⟩, rfl⟩
    · exact (huv_ne (embedRealProj_injective (huq.trans hvq.symm))).elim
  obtain ⟨γ', hγ'_inj, hγ'0, hγ'1, hγ'_int, hγ'_img⟩ := hγ_dir
  have hne_inf : ∀ t : unitInterval, γ' t ≠ ∞ := fun t ↦ by
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · rw [show t = 0 from Subtype.ext ht0.symm, hγ'0]; exact OnePoint.coe_ne_infty _
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · rw [show t = 1 from Subtype.ext ht1, hγ'1]; exact OnePoint.coe_ne_infty _
      · obtain ⟨z, _, hzt⟩ := hγ'_int t ht0 ht1; rw [hzt]; exact OnePoint.coe_ne_infty _
  let γfun : unitInterval → ℂ := fun t ↦
    Option.get (γ' t) (Option.isSome_iff_ne_none.mpr (hne_inf t))
  have hγ_coe : ∀ t : unitInterval, (γfun t : OnePoint ℂ) = γ' t := fun t ↦ Option.some_get _
  have hγ_cont : Continuous γfun :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
      (by simpa [Function.comp_def, hγ_coe] using γ'.continuous)
  refine ⟨⟨γfun, hγ_cont⟩,
    fun s t hst ↦ hγ'_inj (by rw [← hγ_coe, ← hγ_coe]; exact congr_arg _ hst),
    OnePoint.coe_injective ((hγ_coe 0).trans hγ'0),
    OnePoint.coe_injective ((hγ_coe 1).trans hγ'1),
    fun t ht0 ht1 ↦ by
      obtain ⟨z, hzB, hzt⟩ := hγ'_int t ht0 ht1
      change γfun t ∈ B
      rwa [show γfun t = z from OnePoint.coe_injective ((hγ_coe t).trans hzt)],
    ?_⟩
  ext z; constructor
  · intro hzB
    have hmem : (z : OnePoint ℂ) ∈ γ' '' {t : unitInterval | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1} :=
      hγ'_img ▸ ⟨z, hzB, rfl⟩
    rcases hmem with ⟨t, ht, hzt⟩
    exact ⟨t, ht, OnePoint.coe_injective ((hγ_coe t).trans hzt)⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    obtain ⟨z, hzB, hzt⟩ := hγ'_int t ht0 ht1
    change γfun t ∈ B
    rwa [show γfun t = z from OnePoint.coe_injective ((hγ_coe t).trans hzt)]

/-- When a regular split real rational map already attains the maximum $|\iota| - 2$ finite real
non-special critical points, $\infty$ cannot be a projective non-special critical point. -/
theorem not_isProjNonSpecialCritPoint_infty_of_ncard_real_crit_eq {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι) {S : Set ℝ}
    (hS_crit : ∀ x ∈ S, φ.IsNonSpecialCritPoint (x : ℂ)) (hS_card : S.ncard = Fintype.card ι - 2) :
    ¬ φ.IsProjNonSpecialCritPoint ∞ := by
  intro hinf
  have hS_fin : S.Finite :=
    ((finite_nonSpecialCritPoint hφ hm).preimage Complex.ofReal_injective.injOn).subset hS_crit
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r ∉ S := by
    by_contra hall; push Not at hall
    have huniv : S = Set.univ := Set.eq_univ_of_forall hall
    rw [huniv] at hS_fin
    exact Set.infinite_univ hS_fin
  let M : GL (Fin 2) ℝ :=
    ⟨Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => r | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0,
      Matrix.of fun i j : Fin 2 ↦
        match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => r,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  let ψ := φ.mobiusPullback M
  have hψ : ψ.IsRegular := hφ.mobiusPullback M
  have hM0 : mobiusActionReal M ((0 : ℝ) : OnePoint ℝ) = ∞ := by
    rw [mobiusActionReal_coe_of_eq_zero]; simp [M]
  have h0_crit : ψ.IsNonSpecialCritPoint (0 : ℂ) := by
    have h1 := (isProjNonSpecialCritPoint_mobiusPullback_iff hφ M ((0 : ℝ) : OnePoint ℝ)).mpr
      (hM0.symm ▸ hinf)
    rwa [isProjNonSpecialCritPoint_coe, Complex.ofReal_zero] at h1
  let f : ℝ → ℂ := fun x ↦ ((-1 / (x - r) : ℝ) : ℂ)
  have hf_ne0 : ∀ x ∈ S, f x ≠ 0 := fun x hx h0 ↦ by
    have hxr : x - r ≠ 0 := sub_ne_zero.mpr (fun h ↦ hr (h ▸ hx))
    have hreal0 : (-1 : ℝ) / (x - r) = 0 := Complex.ofReal_injective (by simpa [f] using h0)
    exact one_ne_zero (neg_eq_zero.mp ((div_eq_zero_iff.mp hreal0).resolve_right hxr))
  have hf_inj : Set.InjOn f S := fun x hx y hy hxy ↦ by
    have hxr : x - r ≠ 0 := sub_ne_zero.mpr (fun h ↦ hr (h ▸ hx))
    have hyr : y - r ≠ 0 := sub_ne_zero.mpr (fun h ↦ hr (h ▸ hy))
    have hreq : (-1 : ℝ) / (x - r) = (-1 : ℝ) / (y - r) := Complex.ofReal_injective hxy
    rw [div_eq_div_iff hxr hyr] at hreq
    linarith
  have hf_crit : ∀ x ∈ S, ψ.IsNonSpecialCritPoint (f x) := fun x hx ↦ by
    have hxr : x - r ≠ 0 := sub_ne_zero.mpr (fun h ↦ hr (h ▸ hx))
    have hden : M.1 1 0 * (-1 / (x - r)) + M.1 1 1 ≠ 0 := by
      simp only [M, Matrix.of_apply, one_mul, add_zero, ne_eq, div_eq_zero_iff,
        neg_eq_zero, one_ne_zero, false_or]
      exact hxr
    have hact : mobiusActionReal M (((-1 / (x - r) : ℝ) : OnePoint ℝ)) = (x : OnePoint ℝ) := by
      rw [mobiusActionReal_coe_of_ne_zero hden]
      congr 1
      simp only [M, Matrix.of_apply, one_mul, add_zero]
      field_simp [hxr]
      ring
    have h1 := (isProjNonSpecialCritPoint_mobiusPullback_iff hφ M
      (((-1 / (x - r) : ℝ) : OnePoint ℝ))).mpr (by
        rw [hact, isProjNonSpecialCritPoint_coe]; exact hS_crit x hx)
    rwa [isProjNonSpecialCritPoint_coe] at h1
  have hsub : insert (0 : ℂ) (f '' S) ⊆ {z : ℂ | ψ.IsNonSpecialCritPoint z} := by
    rintro z (rfl | ⟨x, hx, rfl⟩)
    · exact h0_crit
    · exact hf_crit x hx
  have h0_notMem : (0 : ℂ) ∉ f '' S := by
    rintro ⟨x, hx, hx0⟩; exact hf_ne0 x hx hx0
  have hcard_ins : (insert (0 : ℂ) (f '' S)).ncard = Fintype.card ι - 2 + 1 := by
    rw [Set.ncard_insert_of_notMem h0_notMem (hS_fin.image f), hf_inj.ncard_image, hS_card]
  have hle := Set.ncard_le_ncard hsub (finite_nonSpecialCritPoint hψ hm)
  have hbound := ncard_nonSpecialCritPoint_le hψ hm
  omega

end SplitRatMap

end BranchEndpoints

/-! ### Homeomorphism of complementary regions with the open unit disk -/

section ComplementDisks

namespace SplitRatMap

variable {ι : Type*} [Fintype ι]

/-- Every connected component of $\mathbb{CP}^1 \setminus \Gamma$ for a regular split real
rational map with $|\iota| \ge 2$ whose finite non-special critical points are all real is
homeomorphic to the open unit disk $B(0, 1) \subset \mathbb{C}$. -/
theorem nonempty_homeomorph_ball_of_connectedComponentIn_compl_dessinSet {φ : SplitRatMap ι}
    (hφ : φ.IsRegular) (hm : 2 ≤ Fintype.card ι)
    (hreal : ∀ z : ℂ, φ.IsNonSpecialCritPoint z → z.im = 0)
    {p₀ : OnePoint ℂ} (hp₀ : p₀ ∈ φ.dessinSetᶜ) :
    Nonempty ((connectedComponentIn φ.dessinSetᶜ p₀ : Set (OnePoint ℂ)) ≃ₜ
      Metric.ball (0 : ℂ) 1) := by
  have : LocallyConnectedSpace (OnePoint ℂ) := locallyConnectedSpace_onePointComplex
  let U : Set (OnePoint ℂ) := connectedComponentIn φ.dessinSetᶜ p₀
  have hopen_compl : IsOpen φ.dessinSetᶜ := (isClosed_dessinSet hφ).isOpen_compl
  have hopen_U : IsOpen U := hopen_compl.connectedComponentIn
  have hsub_compl : U ⊆ φ.dessinSetᶜ := connectedComponentIn_subset _ _
  have himg_or := image_evalProj_connectedComponentIn_eq_upper_or_lower hφ hm hp₀
  have hball_of_half : ∀ (T : Set (OnePoint ℂ)) (eT : T ≃ₜ Metric.ball (0 : ℂ) 1),
      φ.evalProj '' U = T → Nonempty (U ≃ₜ Metric.ball (0 : ℂ) 1) := by
    intro T eT hUT
    let f : U → Metric.ball (0 : ℂ) 1 := fun u ↦ eT ⟨φ.evalProj u.1, hUT ▸ ⟨u.1, u.2, rfl⟩⟩
    have hf_cont : Continuous f := eT.continuous.comp <|
      ((φ.continuous_evalProj hφ).comp continuous_subtype_val).subtype_mk _
    have hloc_eval : IsLocalHomeomorphOn φ.evalProj U := by
      refine IsLocalHomeomorphOn.mk φ.evalProj U fun p hpU ↦ ?_
      have hp_not_real : p ∉ realProjLine := fun hpr ↦
        hsub_compl hpU (realProjLine_subset_dessinSet φ hpr)
      induction p using OnePoint.rec with
      | infty => exact (hp_not_real infty_mem_realProjLine).elim
      | coe z =>
        have hzim : z.im ≠ 0 := fun h0 ↦ hp_not_real ((coe_mem_realProjLine_iff z).mpr h0)
        have hfac : ∀ k : ι, φ.factorEval k z ≠ 0 := factorEval_ne_zero_of_im_ne_zero hφ hzim
        have hd : deriv φ.evalComplex z ≠ 0 := fun hd0 ↦
          hzim (hreal z ((isNonSpecialCritPoint_iff φ z).mpr ⟨hfac, hd0⟩))
        have hana : AnalyticAt ℂ φ.evalComplex z := φ.analyticAt_evalComplex hfac
        let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd)
        have hL : fderiv ℂ φ.evalComplex z = (L : ℂ →L[ℂ] ℂ) := by
          ext; simp [L, hana.hasStrictDerivAt.hasDerivAt.hasFDerivAt.fderiv]
        obtain ⟨e₀, he₀_coe, hz_src, he₀_sub, _, _⟩ :=
          hana.exists_openPartialHomeomorph hL
            ((isOpen_ne.preimage Complex.continuous_im).mem_nhds hzim)
        let eCoe := OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph ((↑) : ℂ → OnePoint ℂ)
        let eP : OpenPartialHomeomorph (OnePoint ℂ) (OnePoint ℂ) :=
          eCoe.symm.trans (e₀.trans eCoe)
        have heCoe_symm : ∀ w : ℂ, eCoe.symm (w : OnePoint ℂ) = w := fun w ↦
          OnePoint.isOpenEmbedding_coe.toOpenPartialHomeomorph_left_inv ((↑) : ℂ → OnePoint ℂ)
        have hz_eP : (z : OnePoint ℂ) ∈ eP.source := by
          refine ⟨⟨z, Set.mem_univ z, rfl⟩, ?_, ?_⟩
          · change eCoe.symm (z : OnePoint ℂ) ∈ e₀.source
            rw [heCoe_symm]; exact hz_src
          · exact Set.mem_univ _
        refine ⟨eP, hz_eP, fun q hq ↦ ?_⟩
        obtain ⟨⟨w, _, rfl⟩, hw_src, _⟩ := hq
        have hw_src' : w ∈ e₀.source := by
          change eCoe.symm (w : OnePoint ℂ) ∈ e₀.source at hw_src
          rwa [heCoe_symm] at hw_src
        have hwim : w.im ≠ 0 := he₀_sub hw_src'
        rw [evalProj_coe_of_im_ne_zero hφ hwim]
        change (φ.evalComplex w : OnePoint ℂ) = (e₀ (eCoe.symm (w : OnePoint ℂ)) : OnePoint ℂ)
        rw [heCoe_symm, he₀_coe]
    have hf_loc : IsLocalHomeomorph f := by
      have h1 : IsLocalHomeomorph (fun u : U ↦ (⟨φ.evalProj u.1, hUT ▸ ⟨u.1, u.2, rfl⟩⟩ : T)) := by
        refine IsLocalHomeomorph.of_comp (g := Subtype.val) ?_
          (IsOpen.isOpenEmbedding_subtypeVal ?_).isLocalHomeomorph
          (((φ.continuous_evalProj hφ).comp continuous_subtype_val).subtype_mk _)
        · exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr <|
            hloc_eval.comp hopen_U.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
              fun u _ ↦ u.2
        · rcases himg_or with hU | hL
          · rw [← hUT, hU]; exact isOpen_upperHalfProj
          · rw [← hUT, hL]; exact isOpen_lowerHalfProj
      exact eT.isLocalHomeomorph.comp h1
    have hf_compact : ∀ K ⊆ (Set.univ : Set (Metric.ball (0 : ℂ) 1)),
        IsCompact K → IsCompact (f ⁻¹' K) := fun K _ hK ↦ by
      let K' : Set (OnePoint ℂ) := Subtype.val '' (eT.symm '' K)
      have hK'_comp : IsCompact K' := (hK.image eT.symm.continuous).image continuous_subtype_val
      have hK'_sub : K' ⊆ realProjLineᶜ := by
        rintro _ ⟨⟨p, hpT⟩, _, rfl⟩
        rcases himg_or with hU | hL
        · rw [← hUT, hU] at hpT
          intro hpr
          induction p using OnePoint.rec with
          | infty => exact infty_notMem_upperHalfProj hpT
          | coe z =>
            exact ((coe_mem_upperHalfProj_iff z).mp hpT).ne'
              ((coe_mem_realProjLine_iff z).mp hpr)
        · rw [← hUT, hL] at hpT
          intro hpr
          induction p using OnePoint.rec with
          | infty => exact infty_notMem_lowerHalfProj hpT
          | coe z =>
            exact ((coe_mem_lowerHalfProj_iff z).mp hpT).ne
              ((coe_mem_realProjLine_iff z).mp hpr)
      have hpre_eq : Subtype.val '' (f ⁻¹' K) = U ∩ φ.evalProj ⁻¹' K' := by
        ext p; constructor
        · rintro ⟨⟨p, hpU⟩, hpK, rfl⟩
          refine ⟨hpU, ⟨⟨φ.evalProj p, hUT ▸ ⟨p, hpU, rfl⟩⟩, ⟨f ⟨p, hpU⟩, hpK, ?_⟩, rfl⟩⟩
          exact eT.symm_apply_apply _
        · rintro ⟨hpU, hpK'⟩
          refine ⟨⟨p, hpU⟩, ?_, rfl⟩
          rcases hpK' with ⟨y, ⟨w, hwK, rfl⟩, hy⟩
          have hEq : (⟨φ.evalProj p, hUT ▸ ⟨p, hpU, rfl⟩⟩ : T) = eT.symm w := Subtype.ext hy.symm
          change eT ⟨φ.evalProj p, hUT ▸ ⟨p, hpU, rfl⟩⟩ ∈ K
          rw [hEq, eT.apply_symm_apply]; exact hwK
      have hclosed : IsClosed (U ∩ φ.evalProj ⁻¹' K') := by
        rw [← closure_subset_iff_isClosed]
        intro q hq
        have hq_clU : q ∈ closure U := (closure_mono Set.inter_subset_left) hq
        have hq_K' : q ∈ φ.evalProj ⁻¹' K' :=
          (hK'_comp.isClosed.preimage (φ.continuous_evalProj hφ)).closure_subset_iff.mpr
            Set.inter_subset_right hq
        have hq_compl : q ∈ φ.dessinSetᶜ := fun hq_des ↦
          hK'_sub hq_K' ((mem_dessinSet_iff φ q).mp hq_des)
        refine ⟨?_, hq_K'⟩
        have hopen_q : IsOpen (connectedComponentIn φ.dessinSetᶜ q) :=
          hopen_compl.connectedComponentIn
        obtain ⟨r, hrq, hrU⟩ :=
          mem_closure_iff.mp hq_clU _ hopen_q (mem_connectedComponentIn hq_compl)
        have hEq := (connectedComponentIn_eq hrU).trans (connectedComponentIn_eq hrq).symm
        change q ∈ connectedComponentIn φ.dessinSetᶜ p₀
        rw [hEq]; exact mem_connectedComponentIn hq_compl
      rw [IsEmbedding.subtypeVal.isCompact_iff, hpre_eq]
      exact hclosed.isCompact
    have : LocallyCompactSpace (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.locallyCompactSpace
    have hcov : IsCoveringMap f :=
      isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
        IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
          hf_loc.isLocalHomeomorphOn hf_compact
    let u₀ : U := ⟨p₀, mem_connectedComponentIn hp₀⟩
    obtain ⟨F, ⟨hFu₀, hfF⟩, _⟩ := hcov.existsUnique_continuousMap_lifts_of_convex
      (convex_ball (0 : ℂ) 1) (ContinuousMap.id _) (f u₀) u₀ rfl
    have hFf : ∀ u : U, F (f u) = u := by
      have hclopen : IsClopen {u : U | F (f u) = u} := by
        refine ⟨isClosed_eq (F.continuous.comp hf_cont) continuous_id, ?_⟩
        rw [isOpen_iff_mem_nhds]
        intro u hu
        obtain ⟨e, hue, hfe⟩ := hf_loc u
        have hFu_mem : (F ∘ f) u ∈ e.source := by
          change F (f u) ∈ e.source
          rw [Set.mem_ofPred_eq] at hu
          rwa [hu]
        have hU_mem : e.source ∩ (F ∘ f) ⁻¹' e.source ∈ 𝓝 u :=
          Filter.inter_mem (e.open_source.mem_nhds hue)
            ((F.continuous.comp hf_cont).continuousAt.preimage_mem_nhds
              (e.open_source.mem_nhds hFu_mem))
        refine Filter.mem_of_superset hU_mem fun w ⟨hw1, hw2⟩ ↦ ?_
        have hfeq : f (F (f w)) = f w := congr_fun hfF (f w)
        exact e.injOn hw2 hw1 (by rw [← hfe]; exact hfeq)
      have _ : PreconnectedSpace U :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
      have huniv := (isClopen_iff.mp hclopen).resolve_left (Set.Nonempty.ne_empty ⟨u₀, hFu₀⟩)
      intro u
      have hu : u ∈ {v : U | F (f v) = v} := by rw [huniv]; trivial
      exact hu
    exact ⟨⟨⟨f, F, hFf, fun y ↦ congr_fun hfF y⟩, hf_cont, F.continuous⟩⟩
  have heU : upperHalfProj ≃ₜ Metric.ball (0 : ℂ) 1 := by
    have hne_inf : ∀ p : upperHalfProj, p.1 ≠ ∞ := fun p h ↦
      infty_notMem_upperHalfProj (h ▸ p.2)
    let invF : upperHalfProj → upperHalfSet := fun p ↦
      ⟨Option.get p.1 (Option.isSome_iff_ne_none.mpr (hne_inf p)), by
        rcases p with ⟨q, hq⟩
        induction q using OnePoint.rec with
        | infty => exact (infty_notMem_upperHalfProj hq).elim
        | coe z => exact (mem_upperHalfSet_iff z).mpr ((coe_mem_upperHalfProj_iff z).mp hq)⟩
    have hinv_coe : ∀ p : upperHalfProj, ((invF p : ℂ) : OnePoint ℂ) = p.1 := fun p ↦
      Option.some_get _
    let e₁ : upperHalfSet ≃ₜ upperHalfProj :=
      { toFun := fun z ↦ ⟨(z.1 : OnePoint ℂ),
          (coe_mem_upperHalfProj_iff z.1).mpr ((mem_upperHalfSet_iff z.1).mp z.2)⟩
        invFun := invF
        left_inv := fun z ↦ Subtype.ext rfl
        right_inv := fun p ↦ Subtype.ext (hinv_coe p)
        continuous_toFun :=
          (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          rw [continuous_induced_rng]
          refine OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr ?_
          simpa [Function.comp_def, hinv_coe] using continuous_subtype_val }
    exact e₁.symm.trans cayleyHomeomorph
  rcases himg_or with hU | hL
  · exact hball_of_half upperHalfProj heU hU
  · have hconj_img : conjProjHomeomorph '' upperHalfProj = lowerHalfProj := by
      ext p; constructor
      · rintro ⟨q, hq, rfl⟩
        induction q using OnePoint.rec with
        | infty => exact (infty_notMem_upperHalfProj hq).elim
        | coe z =>
          rw [conjProjHomeomorph_apply, conjProj_coe, coe_mem_lowerHalfProj_iff, Complex.conj_im]
          linarith [(coe_mem_upperHalfProj_iff z).mp hq]
      · intro hp
        induction p using OnePoint.rec with
        | infty => exact (infty_notMem_lowerHalfProj hp).elim
        | coe z =>
          refine ⟨((conj z : ℂ) : OnePoint ℂ), ?_,
            by rw [conjProjHomeomorph_apply, conjProj_coe, starRingEnd_self_apply]⟩
          rw [coe_mem_upperHalfProj_iff, Complex.conj_im]
          linarith [(coe_mem_lowerHalfProj_iff z).mp hp]
    let eL : lowerHalfProj ≃ₜ Metric.ball (0 : ℂ) 1 :=
      ((conjProjHomeomorph.image upperHalfProj).trans
        (Homeomorph.setCongr hconj_img)).symm.trans heU
    exact hball_of_half lowerHalfProj eL hL

end SplitRatMap

end ComplementDisks

end RealDessin
