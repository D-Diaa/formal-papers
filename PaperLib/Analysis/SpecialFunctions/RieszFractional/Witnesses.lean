module

public import PaperLib.Analysis.SpecialFunctions.RieszFractional.Duality

/-!
# Concrete Bump and Boundary-Truncation Singularity Witnesses

Provides explicit non-vacuity and sharpness witnesses for the Riesz–Caputo and
Riesz–Riemann–Liouville fractional calculus operators:

- `MeasureTheory.rieszRiemannLiouvilleDeriv_bump_witness_neg`: on $[0, 4]$ with horizon
  $l_f = 1$, the compactly supported $C^2$ bump function $v(t) = (t - \frac{3}{2})^3
  (\frac{5}{2} - t)^3$ on $[\frac{3}{2}, \frac{5}{2}]$ satisfies
  $\int_0^4 v(x)\,(D_{\mathrm{RRL}, 1, 1}^\alpha D_{1, 1}^\alpha v)(x)\,\mathrm{d}x < 0$ for
  every $\alpha < 1$, witnessing strict negative definiteness on nonconstant compactly supported
  states;
- `MeasureTheory.rieszTruncatedAdjointIntegral_const_ge_log`: under boundary-truncated horizons
  $l_A(x) = \min(l_f, x)$ and $l_B(x) = \min(l_f, L - x)$ ($0 < \alpha < 1$, $0 < l_f$,
  $2 l_f < L$), the adjoint of $1$ satisfies
  $\bigl(\mathcal{T}_{\alpha, L}^{l_A, l_B} 1\bigr)(s) \ge \frac{1 - \alpha}{2}\log\frac{l_f}{s}$
  for every $s \in (0, l_f)$;
- `MeasureTheory.tendsto_rieszTruncatedAdjointIntegral_nhdsGT_zero`: logarithmic blow-up
  $\lim_{s \to 0^+}
  \bigl(\mathcal{T}_{\alpha, L}^{\min(l_f, \cdot), \min(l_f, L - \cdot)} 1\bigr)(s) = +\infty$,
  explaining why horizon truncation near domain endpoints induces an integrable
  logarithmic boundary singularity in the formal adjoint.

## Main declarations

- `MeasureTheory.rieszRiemannLiouvilleDeriv_bump_witness_neg`
- `MeasureTheory.rieszTruncatedAdjointIntegral_const_ge_log`
- `MeasureTheory.tendsto_rieszTruncatedAdjointIntegral_nhdsGT_zero`
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MeasureTheory

private noncomputable def bumpPoly (t : ℝ) : ℝ :=
  (t - 3 / 2) ^ 3 * (5 / 2 - t) ^ 3

private noncomputable def bumpPolyD1 (t : ℝ) : ℝ :=
  3 * (t - 3 / 2) ^ 2 * (5 / 2 - t) ^ 2 * (4 - 2 * t)

private noncomputable def bumpPolyD2 (t : ℝ) : ℝ :=
  6 * (t - 3 / 2) * (5 / 2 - t) ^ 3 - 18 * (t - 3 / 2) ^ 2 * (5 / 2 - t) ^ 2 +
    6 * (t - 3 / 2) ^ 3 * (5 / 2 - t)

private lemma hasDerivAt_bumpPoly (t : ℝ) : HasDerivAt bumpPoly (bumpPolyD1 t) t := by
  have h1 := ((hasDerivAt_id' t).sub_const (3 / 2 : ℝ)).pow 3
  have h2 := ((hasDerivAt_id' t).const_sub (5 / 2 : ℝ)).pow 3
  refine (h1.mul h2).congr_deriv ?_
  dsimp [bumpPolyD1]; ring

private lemma hasDerivAt_bumpPolyD1 (t : ℝ) : HasDerivAt bumpPolyD1 (bumpPolyD2 t) t := by
  have heq : bumpPolyD1 = fun s : ℝ ↦
      3 * (s - 3 / 2) ^ 2 * (5 / 2 - s) ^ 3 - 3 * (s - 3 / 2) ^ 3 * (5 / 2 - s) ^ 2 := by
    ext s; dsimp [bumpPolyD1]; ring
  rw [heq]
  have h1 := (((hasDerivAt_id' t).sub_const (3 / 2 : ℝ)).pow 2).const_mul (3 : ℝ)
  have h2 := ((hasDerivAt_id' t).const_sub (5 / 2 : ℝ)).pow 3
  have h3 := (((hasDerivAt_id' t).sub_const (3 / 2 : ℝ)).pow 3).const_mul (3 : ℝ)
  have h4 := ((hasDerivAt_id' t).const_sub (5 / 2 : ℝ)).pow 2
  refine ((h1.mul h2).sub (h3.mul h4)).congr_deriv ?_
  dsimp [bumpPolyD2]; ring

private lemma continuous_if_Icc {a b : ℝ} (hab : a ≤ b) {p : ℝ → ℝ} (hp : Continuous p)
    (hpa : p a = 0) (hpb : p b = 0) :
    Continuous (fun t ↦ if t ∈ Icc a b then p t else 0) := by
  refine continuousOn_univ.mp ?_
  have h1 : ContinuousOn (fun t ↦ if t ∈ Icc a b then p t else 0) (Icc a b) :=
    hp.continuousOn.congr fun t ht ↦ by simp [ht]
  have h2 : ContinuousOn (fun t ↦ if t ∈ Icc a b then p t else 0) (Iic a) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t (ht : t ≤ a) ↦ by
      by_cases h : t ∈ Icc a b
      · simp [le_antisymm ht h.1, hpa]
      · simp [h]
  have h3 : ContinuousOn (fun t ↦ if t ∈ Icc a b then p t else 0) (Ici b) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun t (ht : b ≤ t) ↦ by
      by_cases h : t ∈ Icc a b
      · simp [le_antisymm h.2 ht, hpb]
      · simp [h]
  have hunion1 : (Iic a ∪ Icc a b : Set ℝ) = Iic b := by
    ext t; simp only [mem_union, mem_Iic, mem_Icc]; constructor <;> intro h
    · rcases h with h | h
      · exact h.trans hab
      · exact h.2
    · rcases le_or_gt t a with hta | hta
      · exact Or.inl hta
      · exact Or.inr ⟨hta.le, h⟩
  have hleft : ContinuousOn (fun t ↦ if t ∈ Icc a b then p t else 0) (Iic b) := by
    rw [← hunion1]; exact h2.union_of_isClosed h1 isClosed_Iic isClosed_Icc
  have hunion2 : (Iic b ∪ Ici b : Set ℝ) = univ := by
    ext t; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total t b
  rw [← hunion2]
  exact hleft.union_of_isClosed h3 isClosed_Iic isClosed_Ici

private lemma hasDerivAt_if_Icc_vanish_endpoints {a b : ℝ} (hab : a < b) {p p' : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t) (hpa : p a = 0) (hpb : p b = 0)
    (hp'a : p' a = 0) (hp'b : p' b = 0) (x : ℝ) :
    HasDerivAt (fun t ↦ if t ∈ Icc a b then p t else 0)
      (if x ∈ Icc a b then p' x else 0) x := by
  let f : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then p t else 0
  let f' : ℝ → ℝ := fun t ↦ if t ∈ Icc a b then p' t else 0
  change HasDerivAt f (f' x) x
  rcases lt_trichotomy x a with hxa | rfl | hxa
  · have hev : f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (Iio_mem_nhds hxa) fun t (ht : t < a) ↦ by
      simp [f, not_le_of_gt ht]
    refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp [f']; split_ifs with h
    · exact absurd h (fun h ↦ not_lt_of_ge h.1 hxa)
    · rfl
  · simp only [f', left_mem_Icc, hab.le, ↓reduceIte, hp'a]
    have hL : HasDerivWithinAt f 0 (Iic x) x := by
      have hev : f =ᶠ[𝓝[≤] x] 0 :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : t ≤ x) ↦ by
          dsimp [f]; split_ifs with h
          · rw [le_antisymm ht h.1, hpa]
          · rfl
      exact (hasDerivWithinAt_const x _ 0).congr_of_eventuallyEq hev (by simp [f, hpa])
    have hR : HasDerivWithinAt f 0 (Ici x) x := by
      have hev : f =ᶠ[𝓝[≥] x] p := Filter.eventually_of_mem
        (Ico_mem_nhdsGE hab) fun t ht ↦ by simp [f, ht.1, ht.2.le]
      have hpx := (hp x).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [f, hab.le, hpa])
      rwa [hp'a] at hpx
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
    exact hL.union hR
  · rcases lt_trichotomy x b with hxb | rfl | hxb
    · have hev : f =ᶠ[𝓝 x] p := Filter.eventually_of_mem (Ioo_mem_nhds hxa hxb) fun s hs ↦ by
        simp [f, hs.1.le, hs.2.le]
      exact ((hp x).congr_of_eventuallyEq hev).congr_deriv (by simp [f', hxa.le, hxb.le])
    · simp only [f', right_mem_Icc, hab.le, ↓reduceIte, hp'b]
      have hL : HasDerivWithinAt f 0 (Iic x) x := by
        have hev : f =ᶠ[𝓝[≤] x] p := Filter.eventually_of_mem
          (Ioc_mem_nhdsLE hxa) fun t ht ↦ by simp [f, ht.1.le, ht.2]
        have hpx := (hp x).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [f, hab.le, hpb])
        rwa [hp'b] at hpx
      have hR : HasDerivWithinAt f 0 (Ici x) x := by
        have hev : f =ᶠ[𝓝[≥] x] 0 :=
          Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : x ≤ t) ↦ by
            dsimp [f]; split_ifs with h
            · rw [le_antisymm h.2 ht, hpb]
            · rfl
        exact (hasDerivWithinAt_const x _ 0).congr_of_eventuallyEq hev (by simp [f, hpb])
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact hL.union hR
    · have hev : f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (Ioi_mem_nhds hxb) fun t (ht : b < t) ↦ by
        simp [f, not_le_of_gt ht]
      refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).congr_deriv ?_
      dsimp [f']; split_ifs with h
      · exact absurd h (fun h ↦ not_lt_of_ge h.2 hxb)
      · rfl

/-- **Strict negativity bump witness**: on $[0, 4]$ with horizon $l_f = 1$, the $C^2$ bump
function $v(t) = (t - \frac{3}{2})^3 (\frac{5}{2} - t)^3$ on $[\frac{3}{2}, \frac{5}{2}]$
(extended by $0$) satisfies $\int_0^4 v(x)\,(D_{\mathrm{RRL}, 1, 1}^\alpha D_{1, 1}^\alpha v)(x)\,
\mathrm{d}x < 0$ for every $\alpha < 1$. -/
theorem rieszRiemannLiouvilleDeriv_bump_witness_neg {α : ℝ} (hα : α < 1) :
    let v : ℝ → ℝ := fun t ↦ if t ∈ Icc (3 / 2 : ℝ) (5 / 2) then
      (t - 3 / 2) ^ 3 * (5 / 2 - t) ^ 3 else 0
    ∫ x in (0 : ℝ)..4,
        v x * rieszRiemannLiouvilleDeriv α 1 1 (rieszCaputoDeriv α 1 1 v) x < 0 := by
  intro v
  let v₁ : ℝ → ℝ := fun t ↦ if t ∈ Icc (3 / 2 : ℝ) (5 / 2) then bumpPolyD1 t else 0
  let v₂ : ℝ → ℝ := fun t ↦ if t ∈ Icc (3 / 2 : ℝ) (5 / 2) then bumpPolyD2 t else 0
  have hv_deriv : ∀ x, HasDerivAt v (v₁ x) x := fun x ↦
    hasDerivAt_if_Icc_vanish_endpoints (by norm_num) hasDerivAt_bumpPoly
      (by simp [bumpPoly]) (by simp [bumpPoly]) (by simp [bumpPolyD1]) (by simp [bumpPolyD1]) x
  have hv1_deriv : ∀ x, HasDerivAt v₁ (v₂ x) x := fun x ↦
    hasDerivAt_if_Icc_vanish_endpoints (by norm_num) hasDerivAt_bumpPolyD1
      (by simp [bumpPolyD1]) (by simp [bumpPolyD1]) (by simp [bumpPolyD2])
      (by simp [bumpPolyD2]) x
  have hv2_cont : Continuous v₂ := by
    refine continuous_if_Icc (by norm_num) ?_ (by simp [bumpPolyD2]) (by simp [bumpPolyD2])
    change Continuous (fun t : ℝ ↦
      6 * (t - 3 / 2) * (5 / 2 - t) ^ 3 - 18 * (t - 3 / 2) ^ 2 * (5 / 2 - t) ^ 2 +
        6 * (t - 3 / 2) ^ 3 * (5 / 2 - t))
    fun_prop
  have hv1_c1 : ContDiff ℝ 1 v₁ :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hv1_deriv x).differentiableAt, by
      rw [show deriv v₁ = v₂ from funext fun x ↦ (hv1_deriv x).deriv]; exact hv2_cont⟩
  have hv_c2 : ContDiff ℝ 2 v := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hv_deriv x).differentiableAt, fun h ↦ by simp at h, ?_⟩
    rwa [show deriv v = v₁ from funext fun x ↦ (hv_deriv x).deriv]
  have hv_supp : ∀ x ∉ Ioo (1 : ℝ) (4 - 1), v x = 0 := fun x hx ↦ by
    simp only [v]
    split_ifs with h
    · exact False.elim (hx ⟨by linarith [h.1], by linarith [h.2]⟩)
    · rfl
  rw [integral_mul_rieszRiemannLiouvilleDeriv_eq_neg hα zero_lt_one (by norm_num)
    hv_c2 (hv_c2.of_le one_le_two) hv_supp, neg_lt_zero]
  let w : ℝ → ℝ := fun x ↦ rieszCaputoDeriv α 1 1 v x
  have hw_cont : Continuous w := continuous_rieszCaputoDeriv hα zero_le_one zero_le_one
    (hv_c2.of_le one_le_two)
  have hw1_pos : 0 < w 1 := by
    dsimp [w]
    rw [rieszCaputoDeriv_eq_integral hα]
    simp only [smul_eq_mul]
    have hL0 : ∫ s in Ioo (1 - 1 : ℝ) 1, (1 - s) ^ (-α) * deriv v s = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [(hv_deriv s).deriv]
      have hsnot : s ∉ Icc (3 / 2 : ℝ) (5 / 2) := fun h ↦ by linarith [hs.2, h.1]
      have hds : v₁ s = 0 := by
        dsimp [v₁]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hsnot
      rw [hds, mul_zero]
    have hR_pos : 0 < ∫ s in Ioo (1 : ℝ) (1 + 1), (s - 1) ^ (-α) * deriv v s := by
      have heq_on : EqOn (fun s ↦ (s - 1) ^ (-α) * deriv v s)
          (fun s ↦ (s - 1) ^ (-α) * v₁ s) (Ioo 1 (1 + 1)) := fun s _ ↦ by
        dsimp only
        rw [(hv_deriv s).deriv]
      have hsplit : ∫ s in Ioo (1 : ℝ) (1 + 1), (s - 1) ^ (-α) * v₁ s =
          ∫ s in Ioo (3 / 2 : ℝ) 2, (s - 1) ^ (-α) * bumpPolyD1 s := by
        have hsub : Ioo (3 / 2 : ℝ) 2 ⊆ Ioo 1 (1 + 1) :=
          Ioo_subset_Ioo (by norm_num) (by norm_num)
        have heq_ind : (Ioo (1 : ℝ) (1 + 1)).indicator (fun s ↦ (s - 1) ^ (-α) * v₁ s) =
            (Ioo (3 / 2 : ℝ) 2).indicator (fun s ↦ (s - 1) ^ (-α) * bumpPolyD1 s) := by
          ext s
          simp only [Set.indicator_apply]
          dsimp only [v₁]
          by_cases hs : s ∈ Ioo (3 / 2 : ℝ) 2
          · have h1 : s ∈ Icc (3 / 2 : ℝ) (5 / 2) := ⟨hs.1.le, by linarith [hs.2]⟩
            simp [hs, hsub hs, h1]
          · by_cases hs1 : s ∈ Ioo (1 : ℝ) (1 + 1)
            · by_cases hs2 : s ∈ Icc (3 / 2 : ℝ) (5 / 2)
              · have h_eq : s = 3 / 2 := by
                  by_contra hne
                  exact hs ⟨lt_of_le_of_ne hs2.1 (Ne.symm hne), by linarith [hs1.2]⟩
                simp [h_eq, bumpPolyD1]
              · simp [hs2, hs]
            · simp [hs1, hs]
        rw [← integral_indicator measurableSet_Ioo, heq_ind,
          integral_indicator measurableSet_Ioo]
      rw [setIntegral_congr_fun measurableSet_Ioo heq_on, hsplit,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
      refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
      · refine ContinuousOn.mul ?_ ?_
        · exact ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun s hs ↦
            Or.inl (by linarith [hs.1])
        · change ContinuousOn (fun t : ℝ ↦
            3 * (t - 3 / 2) ^ 2 * (5 / 2 - t) ^ 2 * (4 - 2 * t)) _
          fun_prop
      · intro s hs
        have hs1 : 0 < (s - 1) ^ (-α) := Real.rpow_pos_of_pos (by linarith [hs.1]) _
        have hbd1 : 0 ≤ bumpPolyD1 s := by
          dsimp [bumpPolyD1]
          have h42 : 0 ≤ 4 - 2 * s := by linarith [hs.2]
          positivity
        exact mul_nonneg hs1.le hbd1
      · refine ⟨7 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
        have hs1 : 0 < ((7 / 4 : ℝ) - 1) ^ (-α) := Real.rpow_pos_of_pos (by norm_num) _
        have hbd1 : 0 < bumpPolyD1 (7 / 4) := by dsimp [bumpPolyD1]; norm_num
        exact mul_pos hs1 hbd1
    rw [hL0, mul_zero, zero_add, Real.one_rpow, one_mul]
    exact mul_pos (div_pos (sub_pos.mpr hα) zero_lt_two) hR_pos
  refine intervalIntegral.integral_pos (by norm_num)
    (hw_cont.mul hw_cont).continuousOn (fun x _ ↦ mul_self_nonneg _) ?_
  exact ⟨1, ⟨by norm_num, by norm_num⟩, mul_pos hw1_pos hw1_pos⟩

/-- **Logarithmic boundary-truncation singularity**: for $0 < \alpha < 1$, $0 < l_f$, $2 l_f < L$,
and truncated horizons $l_A(x) = \min(l_f, x)$ and $l_B(x) = \min(l_f, L - x)$, the adjoint
integral of $N \equiv 1$ satisfies
$\bigl(\mathcal{T}_{\alpha, L}^{l_A, l_B} 1\bigr)(s) \ge \frac{1 - \alpha}{2}\log\frac{l_f}{s}$
for every $s \in (0, l_f)$. -/
theorem rieszTruncatedAdjointIntegral_const_ge_log {α lf L s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L) (hs : s ∈ Ioo 0 lf) :
    ((1 - α) / 2) * Real.log (lf / s) ≤
      rieszTruncatedAdjointIntegral α L (fun x ↦ min lf x) (fun x ↦ min lf (L - x))
        (fun _ ↦ 1) s := by
  let lA : ℝ → ℝ := fun x ↦ min lf x
  let lB : ℝ → ℝ := fun x ↦ min lf (L - x)
  rw [rieszTruncatedAdjointIntegral_def]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sub_pos.mpr hα1).le zero_lt_two.le)
  have hR_nonneg : 0 ≤ ∫ x in Ioo 0 s,
      (if s < x + lB x then (lB x) ^ (α - 1) * (s - x) ^ (-α) * 1 else 0) := by
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    split_ifs with h
    · have hlB0 : 0 ≤ lB x := le_min hlf.le (by linarith [hx.2, hs.2])
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlB0 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _).le) zero_le_one
    · exact le_rfl
  suffices hL_ge : Real.log (lf / s) ≤ ∫ x in Ioo s L,
      (if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * 1 else 0) by
    linarith
  let fL : ℝ → ℝ := fun x ↦ if x - lA x < s then (lA x) ^ (α - 1) * (x - s) ^ (-α) * 1 else 0
  have hfL_nonneg : ∀ x ∈ Ioo s L, 0 ≤ fL x := fun x hx ↦ by
    dsimp [fL]
    split_ifs with h
    · have hlA0 : 0 ≤ lA x := le_min hlf.le (hs.1.le.trans hx.1.le)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlA0 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _).le) zero_le_one
    · exact le_rfl
  have hfL_int : IntegrableOn fL (Ioo s L) := by
    have hs_pos : 0 < s := hs.1
    have hbound : IntegrableOn (fun x ↦ s ^ (α - 1) * (x - s) ^ (-α)) (Ioo s L) := by
      have h0 : IntegrableOn (fun x ↦ (x - s) ^ (-α)) (Ioo s L) := by
        have hint := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L - s)
          (r := -α) (by linarith)).comp_sub_right s
        rw [zero_add, sub_add_cancel] at hint
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [hs.2])).mp hint
      exact h0.const_mul (s ^ (α - 1))
    have hmeas : AEStronglyMeasurable fL (volume.restrict (Ioo s L)) := by
      have hlA_cont : Continuous lA := continuous_const.min continuous_id
      have hm1 : Measurable fun x ↦ x - lA x := measurable_id.sub hlA_cont.measurable
      have hm_body : Measurable fun x ↦ (lA x) ^ (α - 1) * (x - s) ^ (-α) * 1 :=
        ((hlA_cont.measurable.pow_const (α - 1)).mul
          ((measurable_id.sub measurable_const).pow_const (-α))).mul measurable_const
      exact (Measurable.ite (measurableSet_lt hm1 measurable_const) hm_body
        measurable_const).aestronglyMeasurable
    refine hbound.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (hfL_nonneg x hx)]
    dsimp [fL]
    split_ifs with h
    · have hlA_ge : s ≤ lA x := le_min hs.2.le hx.1.le
      have hrpow : (lA x) ^ (α - 1) ≤ s ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos hs_pos hlA_ge (by linarith)
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _).le
    · exact mul_nonneg (Real.rpow_pos_of_pos hs_pos _).le
        (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _).le
  have hsub : Ioo s lf ⊆ Ioo s L := Ioo_subset_Ioo_right (by linarith)
  have hmono_set : ∫ x in Ioo s lf, fL x ≤ ∫ x in Ioo s L, fL x :=
    setIntegral_mono_set hfL_int
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ hfL_nonneg x hx) hsub.eventuallySubset
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo s lf) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mp
      ((continuousOn_inv₀.mono fun x hx h0 ↦ by
        rw [mem_singleton_iff] at h0; subst h0
        rw [uIcc_of_le hs.2.le] at hx; linarith [hs.1, hx.1]).intervalIntegrable)
  have hinv_le : ∫ x in Ioo s lf, x⁻¹ ≤ ∫ x in Ioo s lf, fL x := by
    refine setIntegral_mono_on hinv_int (hfL_int.mono_set hsub) measurableSet_Ioo fun x hx ↦ ?_
    have hlA_eq : lA x = x := min_eq_right hx.2.le
    have hfL_eq : fL x = x ^ (α - 1) * (x - s) ^ (-α) := by simp [fL, hlA_eq, hs.1]
    rw [hfL_eq]
    have hx_pos : 0 < x := hs.1.trans hx.1
    have hxs_pos : 0 < x - s := sub_pos.mpr hx.1
    have hrpow : x ^ (-α) ≤ (x - s) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hxs_pos (by linarith [hs.1]) (by linarith)
    calc x⁻¹ = x ^ (-1 : ℝ) := (Real.rpow_neg_one x).symm
      _ = x ^ (α - 1) * x ^ (-α) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
      _ ≤ x ^ (α - 1) * (x - s) ^ (-α) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_pos_of_pos hx_pos _).le
  have hlog_eq : ∫ x in Ioo s lf, (x : ℝ)⁻¹ = Real.log (lf / s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2.le,
      integral_inv_of_pos hs.1 hlf]
  exact hlog_eq.symm.trans_le (hinv_le.trans hmono_set)

/-- **Divergence of the truncated boundary-adjoint integral as $s \to 0^+$**: for $0 < \alpha < 1$,
$0 < l_f$, and $2 l_f < L$,
$\lim_{s \to 0^+} \bigl(\mathcal{T}_{\alpha, L}^{\min(l_f, \cdot), \min(l_f, L - \cdot)} 1\bigr)(s)
= +\infty$. -/
theorem tendsto_rieszTruncatedAdjointIntegral_nhdsGT_zero {α lf L : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlf : 0 < lf) (hL : 2 * lf < L) :
    Tendsto (fun s ↦ rieszTruncatedAdjointIntegral α L
      (fun x ↦ min lf x) (fun x ↦ min lf (L - x)) (fun _ ↦ 1) s) (𝓝[>] 0) atTop := by
  have hlog : Tendsto (fun s : ℝ ↦ ((1 - α) / 2) * Real.log (lf / s)) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro M
    let c : ℝ := (1 - α) / 2
    have hc : 0 < c := div_pos (sub_pos.mpr hα1) zero_lt_two
    have hpos : 0 < lf * Real.exp (-M / c) := mul_pos hlf (Real.exp_pos _)
    filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
    have hlog_ge : M / c ≤ Real.log (lf / s) := by
      rw [← Real.exp_le_exp, Real.exp_log (div_pos hlf hs.1), le_div_iff₀ hs.1]
      calc Real.exp (M / c) * s ≤ Real.exp (M / c) * (lf * Real.exp (-M / c)) := by
            gcongr; exact hs.2.le
        _ = lf * (Real.exp (M / c) * Real.exp (-M / c)) := by ring
        _ = lf := by rw [← Real.exp_add, show M / c + -M / c = 0 by ring, Real.exp_zero, mul_one]
    calc M = c * (M / c) := by field_simp [hc.ne']
      _ ≤ c * Real.log (lf / s) := mul_le_mul_of_nonneg_left hlog_ge hc.le
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT hlf] with s hs
  exact rieszTruncatedAdjointIntegral_const_ge_log hα0 hα1 hlf hL hs

end MeasureTheory
