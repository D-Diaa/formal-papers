module

public import PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Basic

/-!
# Canonical De Bruijn Conjugates and Asymptotic Quantile Inversion

This module establishes existence of canonical Borel measurable de Bruijn conjugates
(Bingham, Goldie, and Teugels, *Regular Variation*, Theorem 1.5.13) and asymptotic quantile
inversion for regularly varying tails (Proposition 1.5.15), building on
`PaperLib.Analysis.Asymptotics.DeBruijnConjugate.Basic`:

1. **Canonical construction and existence (`Asymptotics.deBruijnConjugate`)**: explicit
   construction via the monotone Karamata integral surrogate
   $G_L(t) = \mathbf{1}_{t > T} \int_T^t \max(L(s), 0)\,\mathrm{d}s$ and its generalized inverse
   $L^\#(x) = G_L^{\leftarrow}(x) / x$, establishing Borel measurability of `deBruijnConjugate L`
   and Bingham--Goldie--Teugels Theorem 1.5.13
   (`IsSlowlyVarying.isDeBruijnConjugate_deBruijnConjugate` and
   `IsSlowlyVarying.exists_isDeBruijnConjugate`).
2. **Asymptotic quantile inversion (Bingham--Goldie--Teugels Proposition 1.5.15)**: for $k > 0$,
   slowly varying $\ell_1$, conjugate $L^\#$ of $x \mapsto \ell_1(x)^{-1/k}$, and $y > 0$,
   both the continuous limit
   $t \, \ell_1(y t^{1/k} L^\#(t^{1/k})) \, (y t^{1/k} L^\#(t^{1/k}))^{-k} \to y^{-k}$
   (`Asymptotics.IsSlowlyVarying.tendsto_mul_rpow_deBruijnConjugate`) and its discrete
   natural-number specialization
   (`Asymptotics.IsSlowlyVarying.tendsto_nat_mul_rpow_deBruijnConjugate`).

## Main declarations

- `Asymptotics.deBruijnThreshold`, `Asymptotics.deBruijnThreshold_pos`,
  `Asymptotics.deBruijnThreshold_locallyIntegrableOn`, `Asymptotics.deBruijnThreshold_isEquivalent`,
  `Asymptotics.deBruijnIntegral`, `Asymptotics.deBruijnIntegral_threshold`,
  `Asymptotics.monotone_deBruijnIntegral`, `Asymptotics.measurable_deBruijnIntegral`,
  `Asymptotics.IsSlowlyVarying.isEquivalent_deBruijnIntegral`,
  `Asymptotics.IsSlowlyVarying.isRegularlyVarying_deBruijnIntegral`,
  `Asymptotics.deBruijnConjugate`, `Asymptotics.deBruijnConjugate_def`,
  `Asymptotics.deBruijnConjugate_zero`, `Asymptotics.measurable_deBruijnConjugate`,
  `Asymptotics.IsSlowlyVarying.isDeBruijnConjugate_deBruijnConjugate`,
  `Asymptotics.IsSlowlyVarying.exists_isDeBruijnConjugate`,
  `Asymptotics.IsDeBruijnConjugate.isEquivalent_deBruijnConjugate`,
  `Asymptotics.IsSlowlyVarying.tendsto_rpow_mul_deBruijnConjugate`,
  `Asymptotics.IsSlowlyVarying.tendsto_rpow_neg_mul_deBruijnConjugate`.
- `Asymptotics.IsSlowlyVarying.tendsto_mul_rpow_deBruijnConjugate_of_tendsto`,
  `Asymptotics.IsSlowlyVarying.tendsto_mul_rpow_deBruijnConjugate`,
  `Asymptotics.IsSlowlyVarying.tendsto_nat_mul_rpow_deBruijnConjugate_of_tendsto`,
  `Asymptotics.IsSlowlyVarying.tendsto_nat_mul_rpow_deBruijnConjugate`,
  `Asymptotics.IsSlowlyVarying.tendsto_mul_rpow_canonical_deBruijnConjugate`,
  `Asymptotics.IsSlowlyVarying.tendsto_nat_mul_rpow_canonical_deBruijnConjugate`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Asymptotics

/-! ### 1. Explicit Construction and Existence (Bingham--Goldie--Teugels Theorem 1.5.13) -/

/-- Karamata integration threshold $T > 0$ associated with a Borel measurable slowly varying
function $L$ for the monotone integral surrogate `deBruijnIntegral L` (totalized to $1$
otherwise). -/
noncomputable def deBruijnThreshold (L : ℝ → ℝ) : ℝ := by
  classical
  exact if h : IsSlowlyVarying L ∧ Measurable L then
    Classical.choose
      ((h.1.congr (h.1.eventually_pos.mono fun _ hs ↦
        (max_eq_left hs.le).symm)).exists_isEquivalent_integral_rpow_mul
        (h.2.max measurable_const) (by norm_num : (-1 : ℝ) < 0))
  else 1

/-- Positivity of `deBruijnThreshold L` for Borel measurable slowly varying $L$. -/
theorem deBruijnThreshold_pos {L : ℝ → ℝ} (hL : IsSlowlyVarying L) (hmeas : Measurable L) :
    0 < deBruijnThreshold L := by
  classical
  have h : IsSlowlyVarying L ∧ Measurable L := ⟨hL, hmeas⟩
  rw [deBruijnThreshold, dite_eq_left h]
  exact (Classical.choose_spec
    ((hL.congr (hL.eventually_pos.mono fun _ hs ↦
      (max_eq_left hs.le).symm)).exists_isEquivalent_integral_rpow_mul
      (hmeas.max measurable_const) (by norm_num : (-1 : ℝ) < 0))).1

/-- Local integrability of $t \mapsto \max(L(t), 0)$ on $[T, \infty)$ above $T =$
`deBruijnThreshold L`. -/
theorem deBruijnThreshold_locallyIntegrableOn {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) :
    LocallyIntegrableOn (fun t ↦ max (L t) 0) (Ici (deBruijnThreshold L)) volume := by
  classical
  have h : IsSlowlyVarying L ∧ Measurable L := ⟨hL, hmeas⟩
  have hspec := (Classical.choose_spec
    ((hL.congr (hL.eventually_pos.mono fun _ hs ↦
      (max_eq_left hs.le).symm)).exists_isEquivalent_integral_rpow_mul
      (hmeas.max measurable_const) (by norm_num : (-1 : ℝ) < 0))).2.1
  rw [deBruijnThreshold, dite_eq_left h]
  simpa only [Real.rpow_zero, one_mul] using hspec

/-- Karamata asymptotic equivalence $\int_T^x \max(L(t), 0)\,\mathrm{d}t \sim x L(x)$ above
$T =$ `deBruijnThreshold L`. -/
theorem deBruijnThreshold_isEquivalent {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) :
    (fun x ↦ ∫ t in (deBruijnThreshold L)..x, max (L t) 0) ~[atTop] (fun x ↦ x * L x) := by
  classical
  have h : IsSlowlyVarying L ∧ Measurable L := ⟨hL, hmeas⟩
  have hspec := (Classical.choose_spec
    ((hL.congr (hL.eventually_pos.mono fun _ hs ↦
      (max_eq_left hs.le).symm)).exists_isEquivalent_integral_rpow_mul
      (hmeas.max measurable_const) (by norm_num : (-1 : ℝ) < 0))).2.2
  rw [deBruijnThreshold, dite_eq_left h]
  have h1 : ∀ T : ℝ, (fun x ↦ ∫ t in T..x, max (L t) 0) =
      (fun x ↦ ∫ t in T..x, t ^ (0 : ℝ) * max (L t) 0) := fun T ↦ by
    ext x; simp only [Real.rpow_zero, one_mul]
  rw [h1 _]
  refine hspec.congr_right ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), hL.eventually_pos] with x _ hxL
  rw [zero_add, Real.rpow_one, div_one, max_eq_left hxL.le]

/-- Monotone regularly varying integral surrogate
$G_L(t) = \mathbf{1}_{t > T} \int_T^t \max(L(s), 0)\,\mathrm{d}s$ associated with a Borel
measurable slowly varying function $L$ (totalized to $0$ otherwise). -/
noncomputable def deBruijnIntegral (L : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if IsSlowlyVarying L ∧ Measurable L then
    if t ≤ deBruijnThreshold L then 0 else ∫ s in (deBruijnThreshold L)..t, max (L s) 0
  else 0

/-- Totalization guard: when `L` is not Borel measurable slowly varying,
`deBruijnIntegral L t = 0`. -/
lemma deBruijnIntegral_eq_zero_of_not {L : ℝ → ℝ} (h : ¬ (IsSlowlyVarying L ∧ Measurable L))
    (t : ℝ) : deBruijnIntegral L t = 0 := by
  classical
  rw [deBruijnIntegral, ite_eq_right_iff]
  intro hc
  exact (h hc).elim

/-- Below or at `deBruijnThreshold L`, `deBruijnIntegral L t = 0`. -/
lemma deBruijnIntegral_eq_zero_of_le {L : ℝ → ℝ} {t : ℝ} (ht : t ≤ deBruijnThreshold L) :
    deBruijnIntegral L t = 0 := by
  classical
  by_cases h : IsSlowlyVarying L ∧ Measurable L
  · rw [deBruijnIntegral, ite_eq_left h, ite_eq_left ht]
  · exact deBruijnIntegral_eq_zero_of_not h t

/-- At `deBruijnThreshold L`, `deBruijnIntegral L` vanishes. -/
@[simp, grind =]
lemma deBruijnIntegral_threshold (L : ℝ → ℝ) :
    deBruijnIntegral L (deBruijnThreshold L) = 0 :=
  deBruijnIntegral_eq_zero_of_le le_rfl

/-- Strictly above `deBruijnThreshold L`, `deBruijnIntegral L t` equals
$\int_T^t \max(L(s), 0)\,\mathrm{d}s$. -/
lemma deBruijnIntegral_eq_integral_of_gt {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {t : ℝ} (ht : deBruijnThreshold L < t) :
    deBruijnIntegral L t = ∫ s in (deBruijnThreshold L)..t, max (L s) 0 := by
  classical
  rw [deBruijnIntegral, ite_eq_left ⟨hL, hmeas⟩, ite_eq_right (not_le.mpr ht)]

/-- Global monotonicity of `deBruijnIntegral L` on $\mathbb{R}$. -/
theorem monotone_deBruijnIntegral (L : ℝ → ℝ) : Monotone (deBruijnIntegral L) := by
  by_cases h : IsSlowlyVarying L ∧ Measurable L
  · obtain ⟨hL, hmeas⟩ := h
    have hloc := deBruijnThreshold_locallyIntegrableOn hL hmeas
    intro a b hab
    rcases le_or_gt b (deBruijnThreshold L) with hbT | hbT
    · rw [deBruijnIntegral_eq_zero_of_le (hab.trans hbT), deBruijnIntegral_eq_zero_of_le hbT]
    · rw [deBruijnIntegral_eq_integral_of_gt hL hmeas hbT]
      rcases le_or_gt a (deBruijnThreshold L) with haT | haT
      · rw [deBruijnIntegral_eq_zero_of_le haT]
        exact intervalIntegral.integral_nonneg hbT.le fun s _ ↦ le_max_right (L s) 0
      · rw [deBruijnIntegral_eq_integral_of_gt hL hmeas haT]
        have hint₁ : IntervalIntegrable (fun s ↦ max (L s) 0) volume (deBruijnThreshold L) a :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le haT.le).mpr
            (hloc.integrableOn_compact_subset (fun s hs ↦ hs.1) isCompact_Icc)
        have hint₂ : IntervalIntegrable (fun s ↦ max (L s) 0) volume a b :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
            (hloc.integrableOn_compact_subset (fun s hs ↦ haT.le.trans hs.1) isCompact_Icc)
        rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
        have hnn : (0 : ℝ) ≤ ∫ s in a..b, max (L s) 0 :=
          intervalIntegral.integral_nonneg hab fun s _ ↦ le_max_right (L s) 0
        linarith
  · intro a b _
    rw [deBruijnIntegral_eq_zero_of_not h a, deBruijnIntegral_eq_zero_of_not h b]

/-- Borel measurability of `deBruijnIntegral L`. -/
theorem measurable_deBruijnIntegral (L : ℝ → ℝ) : Measurable (deBruijnIntegral L) :=
  (monotone_deBruijnIntegral L).measurable

/-- Asymptotic equivalence `deBruijnIntegral L ~[atTop] (fun x ↦ x * L x)` for Borel measurable
slowly varying $L$. -/
theorem IsSlowlyVarying.isEquivalent_deBruijnIntegral {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : deBruijnIntegral L ~[atTop] (fun x ↦ x * L x) := by
  refine (deBruijnThreshold_isEquivalent hL hmeas).congr_left ?_
  filter_upwards [eventually_gt_atTop (deBruijnThreshold L)] with x hx
  exact (deBruijnIntegral_eq_integral_of_gt hL hmeas hx).symm

/-- Regular variation of index $1$ for `deBruijnIntegral L` when $L$ is Borel measurable and
slowly varying. -/
theorem IsSlowlyVarying.isRegularlyVarying_deBruijnIntegral {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : IsRegularlyVarying (deBruijnIntegral L) 1 := by
  have hrv : IsRegularlyVarying (fun x ↦ x * L x) 1 :=
    (hL.rpow_mul 1).congr
      ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by dsimp only; rw [Real.rpow_one])
  exact hrv.of_isEquivalent (hL.isEquivalent_deBruijnIntegral hmeas)

/-- Canonical de Bruijn conjugate $L^\#(x) = G_L^{\leftarrow}(x) / x$ of a Borel measurable slowly
varying function $L$, where $G_L = \text{deBruijnIntegral } L$ (totalized to $0$ otherwise). -/
noncomputable def deBruijnConjugate (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  generalizedInverse (deBruijnIntegral L) x / x

/-- Definitional unfolding of `deBruijnConjugate L x`. -/
lemma deBruijnConjugate_def (L : ℝ → ℝ) (x : ℝ) :
    deBruijnConjugate L x = generalizedInverse (deBruijnIntegral L) x / x := rfl

/-- Evaluation of `deBruijnConjugate L` at `0`. -/
@[simp, grind =]
lemma deBruijnConjugate_zero (L : ℝ → ℝ) : deBruijnConjugate L 0 = 0 := by
  rw [deBruijnConjugate_def, div_zero]

private lemma generalizedInverse_const_zero (x : ℝ) :
    generalizedInverse (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
  rw [generalizedInverse_def]
  by_cases hx : x ≤ 0
  · have hset : {t : ℝ | 0 < t ∧ x ≤ (0 : ℝ)} = Ioi 0 := by
      ext t; simp [hx]
    rw [hset]
    exact le_antisymm
      (le_of_forall_pos_lt_add fun ε hε ↦ by
        have hlt : sInf (Ioi (0 : ℝ)) ≤ ε / 2 :=
          csInf_le ⟨0, fun _ ht ↦ ht.le⟩ (half_pos hε)
        linarith)
      (le_csInf nonempty_Ioi fun _ ht ↦ ht.le)
  · have hset : {t : ℝ | 0 < t ∧ x ≤ (0 : ℝ)} = ∅ := by
      ext t; simp [not_le.mp hx]
    rw [hset, Real.sInf_empty]

/-- Totalization guard: when `L` is not Borel measurable slowly varying,
`deBruijnConjugate L x = 0`. -/
lemma deBruijnConjugate_eq_zero_of_not {L : ℝ → ℝ} (h : ¬ (IsSlowlyVarying L ∧ Measurable L))
    (x : ℝ) : deBruijnConjugate L x = 0 := by
  have hG : deBruijnIntegral L = fun _ ↦ 0 := funext (deBruijnIntegral_eq_zero_of_not h)
  rw [deBruijnConjugate_def, hG, generalizedInverse_const_zero, zero_div]

/-- Borel measurability of `deBruijnConjugate L` for every `L : ℝ → ℝ`. -/
theorem measurable_deBruijnConjugate (L : ℝ → ℝ) : Measurable (deBruijnConjugate L) := by
  by_cases h : IsSlowlyVarying L ∧ Measurable L
  · obtain ⟨hL, hmeas⟩ := h
    have hG_top : Tendsto (deBruijnIntegral L) atTop atTop :=
      (hL.isEquivalent_deBruijnIntegral hmeas).symm.tendsto_atTop
        ((hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr'
          ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by dsimp only; rw [Real.rpow_one]))
    have hmono_inv : Monotone (generalizedInverse (deBruijnIntegral L)) := fun y₁ y₂ hy ↦ by
      rw [generalizedInverse_def, generalizedInverse_def]
      obtain ⟨t, ht0, hyt⟩ :=
        (eventually_gt_atTop (0 : ℝ) |>.and (hG_top.eventually_ge_atTop y₂)).exists
      exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.le⟩ ⟨t, ht0, hyt⟩
        (fun _ hx ↦ ⟨hx.1, hy.trans hx.2⟩)
    change Measurable (fun x ↦ generalizedInverse (deBruijnIntegral L) x / x)
    exact hmono_inv.measurable.div measurable_id
  · have h0 : deBruijnConjugate L = fun _ ↦ 0 := funext (deBruijnConjugate_eq_zero_of_not h)
    rw [h0]
    exact measurable_const

/-- Canonical de Bruijn conjugate existence (Bingham--Goldie--Teugels Theorem 1.5.13): for every
Borel measurable slowly varying function $L$, `deBruijnConjugate L` is a de Bruijn conjugate of
$L$. -/
theorem IsSlowlyVarying.isDeBruijnConjugate_deBruijnConjugate {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hmeas : Measurable L) :
    IsDeBruijnConjugate L (deBruijnConjugate L) := by
  let G : ℝ → ℝ := deBruijnIntegral L
  let g : ℝ → ℝ := generalizedInverse G
  have hG_eq : G ~[atTop] (fun x ↦ x * L x) := hL.isEquivalent_deBruijnIntegral hmeas
  have hG_rv : IsRegularlyVarying G 1 := hL.isRegularlyVarying_deBruijnIntegral hmeas
  have hG_meas : Measurable G := measurable_deBruijnIntegral L
  have hG_inv : IsAsymptoticInverseAtTop G g :=
    hG_rv.isAsymptoticInverseAtTop_generalizedInverse zero_lt_one
      ((monotone_deBruijnIntegral L).monotoneOn _)
  obtain ⟨hg_top, hGg⟩ := isAsymptoticInverseAtTop_iff.mp hG_inv
  have hg_rv : IsRegularlyVarying g 1 := by
    simpa only [one_div_one] using
      hG_rv.isRegularlyVarying_of_comp_isEquivalent_id hG_meas zero_lt_one hG_inv
  have hLSharp_sv : IsSlowlyVarying (deBruijnConjugate L) := by
    refine (isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hg_rv).congr ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [deBruijnConjugate_def, Real.rpow_neg hx.le, Real.rpow_one, inv_mul_eq_div]
  have hlim₂ : Tendsto (fun x ↦ deBruijnConjugate L x * L (x * deBruijnConjugate L x))
      atTop (𝓝 1) := by
    have hcomp : (fun x ↦ g x * L (g x)) ~[atTop] id :=
      (hG_eq.symm.comp_tendsto hg_top).trans hGg
    have hq := (isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).mp hcomp
    refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [Pi.div_apply, id_eq]
    rw [deBruijnConjugate_def, mul_div_cancel₀ _ hx.ne', div_mul_eq_mul_div]
  have hlim₁ : Tendsto (fun x ↦ L x * deBruijnConjugate L (x * L x)) atTop (𝓝 1) := by
    let f : ℝ → ℝ := fun x ↦ x * L x
    have hf_top : Tendsto f atTop atTop :=
      (hL.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by rw [Real.rpow_one])
    have hG_comp : (fun x ↦ G (g (f x))) ~[atTop] G :=
      (hGg.comp_tendsto hf_top).trans hG_eq.symm
    have hgf_eq : (fun x ↦ g (f x)) ~[atTop] id :=
      hG_rv.isEquivalent_of_comp_isEquivalent hG_meas one_ne_zero
        (hg_top.comp hf_top) tendsto_id hG_comp
    have hq := (isEquivalent_iff_tendsto_one
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx ↦ hx.ne')).mp hgf_eq
    refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).and hL.eventually_pos |>.mono
      fun x ⟨hx, hxL⟩ ↦ ?_)
    dsimp only [Pi.div_apply, f, g, G, id_eq]
    rw [deBruijnConjugate_def]
    field_simp [hx.ne', hxL.ne']
  exact ⟨hL, hLSharp_sv, hlim₁, hlim₂⟩

/-- Existence of a de Bruijn conjugate (Bingham--Goldie--Teugels Theorem 1.5.13): every Borel
measurable slowly varying function $L$ admits a de Bruijn conjugate $L^\#$. -/
theorem IsSlowlyVarying.exists_isDeBruijnConjugate {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) : ∃ LSharp, IsDeBruijnConjugate L LSharp :=
  ⟨deBruijnConjugate L, hL.isDeBruijnConjugate_deBruijnConjugate hmeas⟩

/-- Uniqueness comparison against the canonical conjugate: any Borel measurable de Bruijn
conjugate $L^\#$ of a Borel measurable slowly varying function $L$ satisfies
$L^\# \sim$ `deBruijnConjugate L` as $x \to +\infty$. -/
theorem IsDeBruijnConjugate.isEquivalent_deBruijnConjugate {L LSharp : ℝ → ℝ}
    (h : IsDeBruijnConjugate L LSharp) (hmeasL : Measurable L) (hmeasS : Measurable LSharp) :
    LSharp ~[atTop] deBruijnConjugate L :=
  h.unique (h.isSlowlyVarying_left.isDeBruijnConjugate_deBruijnConjugate hmeasL)
    hmeasL hmeasS (measurable_deBruijnConjugate L)

/-- Polynomial growth of the canonical de Bruijn conjugate `deBruijnConjugate L`:
$x^\varepsilon L^\#(x) \to +\infty$ for every $\varepsilon > 0$. -/
theorem IsSlowlyVarying.tendsto_rpow_mul_deBruijnConjugate {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ ε * deBruijnConjugate L x) atTop atTop :=
  (hL.isDeBruijnConjugate_deBruijnConjugate hmeas).tendsto_rpow_mul_atTop
    (measurable_deBruijnConjugate L) hε

/-- Polynomial decay of the canonical de Bruijn conjugate `deBruijnConjugate L`:
$x^{-\varepsilon} L^\#(x) \to 0$ for every $\varepsilon > 0$. -/
theorem IsSlowlyVarying.tendsto_rpow_neg_mul_deBruijnConjugate {L : ℝ → ℝ} (hL : IsSlowlyVarying L)
    (hmeas : Measurable L) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ ↦ x ^ (-ε) * deBruijnConjugate L x) atTop (𝓝 0) :=
  (hL.isDeBruijnConjugate_deBruijnConjugate hmeas).tendsto_rpow_neg_mul_nhds_zero
    (measurable_deBruijnConjugate L) hε

/-! ### 2. Asymptotic Quantile Inversion (Bingham--Goldie--Teugels Proposition 1.5.15) -/

/-- Bingham--Goldie--Teugels Proposition 1.5.15 (real-parameter asymptotic quantile inversion,
divergence-hypothesized form): for $k > 0$, slowly varying $\ell_1$, de Bruijn conjugate
$L^\#$ of $x \mapsto \ell_1(x)^{-1/k}$ satisfying $x L^\#(x) \to +\infty$, and $y > 0$,
$$
  t\,\ell_1\bigl(y t^{1/k} L^\#(t^{1/k})\bigr)\,\bigl(y t^{1/k} L^\#(t^{1/k})\bigr)^{-k}
  \longrightarrow y^{-k} \qquad (t \to +\infty).
$$ -/
theorem IsSlowlyVarying.tendsto_mul_rpow_deBruijnConjugate_of_tendsto {ℓ₁ LSharp : ℝ → ℝ}
    {k y : ℝ} (hℓ₁ : IsSlowlyVarying ℓ₁) (hk : 0 < k)
    (hconj : IsDeBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) LSharp)
    (htop : Tendsto (fun x ↦ x * LSharp x) atTop atTop) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ t * ℓ₁ (y * t ^ (1 / k) * LSharp (t ^ (1 / k))) *
      (y * t ^ (1 / k) * LSharp (t ^ (1 / k))) ^ (-k)) atTop (𝓝 (y ^ (-k))) := by
  let u : ℝ → ℝ := fun t ↦ t ^ (1 / k)
  let s : ℝ → ℝ := fun t ↦ u t * LSharp (u t)
  have hu_top : Tendsto u atTop atTop := tendsto_rpow_atTop (one_div_pos.mpr hk)
  have hs_top : Tendsto s atTop atTop := htop.comp hu_top
  have hratio_ℓ₁ : Tendsto (fun t ↦ ℓ₁ (y * s t) / ℓ₁ (s t)) atTop (𝓝 1) :=
    (hℓ₁.tendsto_div hy).comp hs_top
  have hconj_lim : Tendsto (fun t ↦ LSharp (u t) * (ℓ₁ (s t)) ^ (-1 / k)) atTop (𝓝 1) :=
    hconj.2.2.2.comp hu_top
  have hpow_lim :
      Tendsto (fun t ↦ (LSharp (u t) * (ℓ₁ (s t)) ^ (-1 / k)) ^ (-k)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hconj_lim.rpow_const (p := -k) (Or.inl one_ne_zero)
  have hprod :
      Tendsto (fun t ↦ y ^ (-k) * (ℓ₁ (y * s t) / ℓ₁ (s t)) *
        (LSharp (u t) * (ℓ₁ (s t)) ^ (-1 / k)) ^ (-k)) atTop (𝓝 (y ^ (-k))) := by
    simpa only [mul_one] using ((tendsto_const_nhds (x := y ^ (-k))).mul hratio_ℓ₁).mul hpow_lim
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hu_top.eventually hconj.isSlowlyVarying_right.1,
    hs_top.eventually (eventually_gt_atTop (0 : ℝ)), hs_top.eventually hℓ₁.1]
    with t ht hLu hs_pos hℓ₁s
  have hu_pos : 0 < u t := Real.rpow_pos_of_pos ht _
  have hrpow_id : (LSharp (u t) * (ℓ₁ (s t)) ^ (-1 / k)) ^ (-k) =
      LSharp (u t) ^ (-k) * ℓ₁ (s t) := by
    rw [Real.mul_rpow hLu.le (Real.rpow_nonneg hℓ₁s.le _), ← Real.rpow_mul hℓ₁s.le,
      show (-1 / k) * (-k) = 1 by field_simp [hk.ne'], Real.rpow_one]
  have hs_rpow : (y * s t) ^ (-k) = y ^ (-k) * t⁻¹ * (LSharp (u t)) ^ (-k) := by
    rw [Real.mul_rpow hy.le hs_pos.le, Real.mul_rpow hu_pos.le hLu.le,
      ← Real.rpow_mul ht.le, show (1 / k) * (-k) = -1 by field_simp [hk.ne'],
      Real.rpow_neg_one]
    ring
  have hys_eq : y * t ^ (1 / k) * LSharp (t ^ (1 / k)) = y * s t := by
    dsimp only [s, u]; ring
  rw [hys_eq, hrpow_id, hs_rpow]
  field_simp [ht.ne', hℓ₁s.ne']

/-- Bingham--Goldie--Teugels Proposition 1.5.15 (real-parameter asymptotic quantile inversion):
for $k > 0$, slowly varying $\ell_1$, Borel measurable de Bruijn conjugate $L^\#$ of
$x \mapsto \ell_1(x)^{-1/k}$, and $y > 0$,
$$
  t\,\ell_1\bigl(y t^{1/k} L^\#(t^{1/k})\bigr)\,\bigl(y t^{1/k} L^\#(t^{1/k})\bigr)^{-k}
  \longrightarrow y^{-k} \qquad (t \to +\infty).
$$ -/
theorem IsSlowlyVarying.tendsto_mul_rpow_deBruijnConjugate {ℓ₁ LSharp : ℝ → ℝ} {k y : ℝ}
    (hℓ₁ : IsSlowlyVarying ℓ₁) (hk : 0 < k)
    (hconj : IsDeBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) LSharp)
    (hmeas : Measurable LSharp) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ t * ℓ₁ (y * t ^ (1 / k) * LSharp (t ^ (1 / k))) *
      (y * t ^ (1 / k) * LSharp (t ^ (1 / k))) ^ (-k)) atTop (𝓝 (y ^ (-k))) :=
  hℓ₁.tendsto_mul_rpow_deBruijnConjugate_of_tendsto hk hconj
    ((hconj.isSlowlyVarying_right.tendsto_rpow_mul_atTop hmeas zero_lt_one).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by dsimp only; rw [Real.rpow_one])) hy

/-- Discrete sequence form of Bingham--Goldie--Teugels Proposition 1.5.15 (divergence-hypothesized):
along $t = n \in \mathbb{N}$ as $n \to \infty$. -/
theorem IsSlowlyVarying.tendsto_nat_mul_rpow_deBruijnConjugate_of_tendsto {ℓ₁ LSharp : ℝ → ℝ}
    {k y : ℝ} (hℓ₁ : IsSlowlyVarying ℓ₁) (hk : 0 < k)
    (hconj : IsDeBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) LSharp)
    (htop : Tendsto (fun x ↦ x * LSharp x) atTop atTop) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ℓ₁ (y * (n : ℝ) ^ (1 / k) * LSharp ((n : ℝ) ^ (1 / k))) *
      (y * (n : ℝ) ^ (1 / k) * LSharp ((n : ℝ) ^ (1 / k))) ^ (-k)) atTop (𝓝 (y ^ (-k))) :=
  (hℓ₁.tendsto_mul_rpow_deBruijnConjugate_of_tendsto hk hconj htop hy).comp
    tendsto_natCast_atTop_atTop

/-- Discrete sequence form of Bingham--Goldie--Teugels Proposition 1.5.15: for $k > 0$, slowly
varying $\ell_1$, Borel measurable de Bruijn conjugate $L^\#$ of $x \mapsto \ell_1(x)^{-1/k}$, and
$y > 0$,
$$
  n\,\ell_1\bigl(y n^{1/k} L^\#(n^{1/k})\bigr)\,\bigl(y n^{1/k} L^\#(n^{1/k})\bigr)^{-k}
  \longrightarrow y^{-k} \qquad (n \to \infty).
$$ -/
theorem IsSlowlyVarying.tendsto_nat_mul_rpow_deBruijnConjugate {ℓ₁ LSharp : ℝ → ℝ} {k y : ℝ}
    (hℓ₁ : IsSlowlyVarying ℓ₁) (hk : 0 < k)
    (hconj : IsDeBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) LSharp)
    (hmeas : Measurable LSharp) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ℓ₁ (y * (n : ℝ) ^ (1 / k) * LSharp ((n : ℝ) ^ (1 / k))) *
      (y * (n : ℝ) ^ (1 / k) * LSharp ((n : ℝ) ^ (1 / k))) ^ (-k)) atTop (𝓝 (y ^ (-k))) :=
  (hℓ₁.tendsto_mul_rpow_deBruijnConjugate hk hconj hmeas hy).comp tendsto_natCast_atTop_atTop

/-- Canonical de Bruijn conjugate specialization of Bingham--Goldie--Teugels Proposition 1.5.15
for Borel measurable slowly varying $\ell_1$. -/
theorem IsSlowlyVarying.tendsto_mul_rpow_canonical_deBruijnConjugate {ℓ₁ : ℝ → ℝ} {k y : ℝ}
    (hℓ₁ : IsSlowlyVarying ℓ₁) (hmeas : Measurable ℓ₁) (hk : 0 < k) (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ t * ℓ₁ (y * t ^ (1 / k) *
      deBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) (t ^ (1 / k))) *
      (y * t ^ (1 / k) * deBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) (t ^ (1 / k))) ^ (-k))
      atTop (𝓝 (y ^ (-k))) := by
  let L : ℝ → ℝ := fun x ↦ (ℓ₁ x) ^ (-1 / k)
  exact hℓ₁.tendsto_mul_rpow_deBruijnConjugate hk
    ((hℓ₁.rpow_const (-1 / k)).isDeBruijnConjugate_deBruijnConjugate (hmeas.pow_const (-1 / k)))
    (measurable_deBruijnConjugate L) hy

/-- Discrete sequence form of Bingham--Goldie--Teugels Proposition 1.5.15 using the canonical
de Bruijn conjugate `deBruijnConjugate`. -/
theorem IsSlowlyVarying.tendsto_nat_mul_rpow_canonical_deBruijnConjugate {ℓ₁ : ℝ → ℝ} {k y : ℝ}
    (hℓ₁ : IsSlowlyVarying ℓ₁) (hmeas : Measurable ℓ₁) (hk : 0 < k) (hy : 0 < y) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ℓ₁ (y * (n : ℝ) ^ (1 / k) *
      deBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) ((n : ℝ) ^ (1 / k))) *
      (y * (n : ℝ) ^ (1 / k) *
        deBruijnConjugate (fun x ↦ (ℓ₁ x) ^ (-1 / k)) ((n : ℝ) ^ (1 / k))) ^ (-k))
      atTop (𝓝 (y ^ (-k))) :=
  (hℓ₁.tendsto_mul_rpow_canonical_deBruijnConjugate hmeas hk hy).comp tendsto_natCast_atTop_atTop

end Asymptotics
