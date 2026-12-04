module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCauchyTrace
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Denjoy $L^2$ Boundary Trace Algebra, Ahlfors Functions, and Residue Pairing

Building on `PaperLib.Analysis.CoronaCauchyBeltrami.DenjoyCauchyTrace`, this module proves:

- Uniqueness, complement equality, modulus inheritance, existence for $H^\infty(\mathbb{C}
  \setminus E)$, and algebraic closure (constants, addition, scalar multiplication, subtraction,
  multiplication, and Schwarz reflection) for `Complex.Denjoy.HasL2BoundaryValues`.
- The Ahlfors function `Complex.Denjoy.ahlforsFn` with its global bound `‖ahlforsFn K z‖ ≤ 1`,
  holomorphicity, infinity residue `z * ahlforsFn K z → -volume.real K / 4`, harmonic-measure
  lower bound (`Complex.Denjoy.ahlforsFn_lower_at_zeta`), far decay
  (`Complex.Denjoy.ahlforsFn_far_decay`), and boundary cube estimate
  (`Complex.Denjoy.ahlforsFn_cube_boundary_le`).
- The rectangle Cauchy residue boundary pairing (`Complex.Denjoy.cauchy_residue_boundary_pairing`).

## Main declarations

- `Complex.Denjoy.hasL2BoundaryValues_unique`, `Complex.Denjoy.hasL2BoundaryValues_ae_eq_compl`,
  `Complex.Denjoy.hasL2BoundaryValues_ae_norm_le`, `Complex.Denjoy.exists_Hinfty_boundary_values`.
- `Complex.Denjoy.hasL2BoundaryValues_const`, `Complex.Denjoy.HasL2BoundaryValues.congr_ae`,
  `Complex.Denjoy.hasL2BoundaryValues_add`, `Complex.Denjoy.hasL2BoundaryValues_smul`,
  `Complex.Denjoy.hasL2BoundaryValues_sub`, `Complex.Denjoy.hasL2BoundaryValues_mul`,
  `Complex.Denjoy.hasL2BoundaryValues_conjReflect`.
- `Complex.Denjoy.ahlforsFn`, `Complex.Denjoy.ahlforsFn_def`, `Complex.Denjoy.ahlforsFn_empty`.
- `Complex.Denjoy.norm_ahlforsFn_le_one`, `Complex.Denjoy.differentiableOn_ahlforsFn`,
  `Complex.Denjoy.isBoundedHolomorphicOn_ahlforsFn`,
  `Complex.Denjoy.tendsto_mul_ahlforsFn_cocompact`, `Complex.Denjoy.ahlforsFn_lower_at_zeta`,
  `Complex.Denjoy.ahlforsFn_far_decay`, `Complex.Denjoy.ahlforsFn_cube_boundary_le`.
- `Complex.Denjoy.cauchy_residue_boundary_pairing`.
-/

open MeasureTheory Filter Topology Set Metric Complex
open PaperLib.Analysis.Complex
open scoped ENNReal NNReal

namespace Complex.Denjoy

public section

noncomputable section

/-- Ahlfors function $A_K(z) = \frac{\exp(\frac{1}{2}\int_K (t - z)^{-1}\,dt) - 1}
{\exp(\frac{1}{2}\int_K (t - z)^{-1}\,dt) + 1}$ associated with a compact set $K \subset
\mathbb{R}$. -/
def ahlforsFn (K : Set ℝ) (z : ℂ) : ℂ :=
  (Complex.exp ((1 / 2 : ℂ) * ∫ t in K, ((t : ℂ) - z)⁻¹) - 1) /
    (Complex.exp ((1 / 2 : ℂ) * ∫ t in K, ((t : ℂ) - z)⁻¹) + 1)

/-- Equational lemma for `ahlforsFn`. -/
lemma ahlforsFn_def (K : Set ℝ) (z : ℂ) :
    ahlforsFn K z =
      (Complex.exp ((1 / 2 : ℂ) * ∫ t in K, ((t : ℂ) - z)⁻¹) - 1) /
        (Complex.exp ((1 / 2 : ℂ) * ∫ t in K, ((t : ℂ) - z)⁻¹) + 1) := by rfl

/-- The Ahlfors function of the empty set vanishes identically. -/
@[simp]
theorem ahlforsFn_empty (z : ℂ) : ahlforsFn ∅ z = 0 := by
  simp [ahlforsFn]

end

end

/-! ### Section 1: $L^2$ boundary trace properties and algebraic closure -/

private lemma isOpen_compl_ofReal {E : Set ℝ} (hE : IsCompact E) :
    IsOpen (Complex.ofReal '' E)ᶜ :=
  (hE.image Complex.continuous_ofReal).isClosed.isOpen_compl

private lemma mem_compl_ofReal_im_ne {E : Set ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ (Complex.ofReal '' E)ᶜ := by
  rintro ⟨t, _, rfl⟩; exact hz (by simp)

private lemma integrableOn_div_sub_of_mem_compl {E : Set ℝ} (hE : IsCompact E) {φ : ℝ → ℂ}
    (hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ)) {z : ℂ}
    (hz : z ∈ (Complex.ofReal '' E)ᶜ) :
    IntegrableOn (fun t : ℝ ↦ φ t / ((t : ℂ) - z)) E volume := by
  have hfin : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
  have hφ : IntegrableOn φ E volume :=
    ((memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).1 hmem).integrable one_le_two
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_compl_ofReal hE) z hz
  have hdist : ∀ t ∈ E, δ ≤ ‖(t : ℂ) - z‖ := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt) ⟨t, ht, rfl⟩
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ φ t / ((t : ℂ) - z)) (volume.restrict E) :=
    (hφ.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.measurable.sub measurable_const).inv.aestronglyMeasurable)).congr
      (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (hφ.norm.const_mul δ⁻¹).mono' hm
    ((ae_restrict_iff' hE.measurableSet).2 (.of_forall fun t ht ↦ ?_))
  rw [norm_div, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hdist t ht)) (norm_nonneg _)

private lemma invSucc_pos (n : ℕ) : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity

private lemma tendsto_invSucc_nhdsGT :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall invSucc_pos)

public section

/-- Almost-everywhere uniqueness of $L^2$ boundary values. -/
theorem hasL2BoundaryValues_unique {E : Set ℝ} (hE : IsCompact E) {H : ℂ → ℂ}
    {H_plus H_minus H_plus' H_minus' : ℝ → ℂ}
    (h1 : HasL2BoundaryValues E H H_plus H_minus)
    (h2 : HasL2BoundaryValues E H H_plus' H_minus') :
    H_plus =ᵐ[volume] H_plus' ∧ H_minus =ᵐ[volume] H_minus' := by
  obtain ⟨ns₁, hns₁, hp₁, hm₁⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE h1
    invSucc_pos tendsto_invSucc_nhdsGT
  obtain ⟨ns₂, hns₂, hp₂, hm₂⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE h2
    (fun k ↦ invSucc_pos (ns₁ k)) (tendsto_invSucc_nhdsGT.comp hns₁.tendsto_atTop)
  refine ⟨?_, ?_⟩
  · filter_upwards [hp₁, hp₂] with x hx₁ hx₂
    exact tendsto_nhds_unique (hx₁.comp hns₂.tendsto_atTop) hx₂
  · filter_upwards [hm₁, hm₂] with x hx₁ hx₂
    exact tendsto_nhds_unique (hx₁.comp hns₂.tendsto_atTop) hx₂

/-- Upper and lower boundary values agree almost everywhere on $E^c$. -/
theorem hasL2BoundaryValues_ae_eq_compl {E : Set ℝ} (hE : IsCompact E) {H : ℂ → ℂ}
    {H_plus H_minus : ℝ → ℂ} (hH : HasL2BoundaryValues E H H_plus H_minus) :
    ∀ᵐ x ∂(volume.restrict Eᶜ), H_plus x = H_minus x := by
  obtain ⟨c, φ, hmem, _, hplus, hminus⟩ := (hasL2BoundaryValues_def E H H_plus H_minus).1 hH
  refine (ae_restrict_iff' hE.measurableSet.compl).2 ?_
  filter_upwards [hplus, hminus] with x hp hm hx
  rw [hp, hm, Set.indicator_of_notMem hx]; ring

/-- If $\|H(z)\| \le M$ on $\mathbb{C} \setminus E$, then its $L^2$ boundary values satisfy
$\|H_\pm(x)\| \le M$ almost everywhere on $\mathbb{R}$. -/
theorem hasL2BoundaryValues_ae_norm_le {E : Set ℝ} (hE : IsCompact E) {H : ℂ → ℂ}
    {H_plus H_minus : ℝ → ℂ} {M : ℝ} (hH : HasL2BoundaryValues E H H_plus H_minus)
    (hHM : ∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖H z‖ ≤ M) :
    ∀ᵐ x ∂(volume : Measure ℝ), ‖H_plus x‖ ≤ M ∧ ‖H_minus x‖ ≤ M := by
  obtain ⟨ns, _, hp, hm⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hH
    invSucc_pos tendsto_invSucc_nhdsGT
  filter_upwards [hp, hm] with x hxp hxm
  exact ⟨le_of_tendsto hxp.norm (.of_forall fun k ↦
      hHM _ (mem_compl_ofReal_im_ne (by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, zero_add, Complex.ofReal_re]
        exact (invSucc_pos (ns k)).ne'))),
    le_of_tendsto hxm.norm (.of_forall fun k ↦
      hHM _ (mem_compl_ofReal_im_ne (by
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, zero_sub, Complex.ofReal_re,
          neg_ne_zero]
        exact (invSucc_pos (ns k)).ne')))⟩

/-- Every $H \in H^\infty(\mathbb{C} \setminus E)$ with modulus bound $M \ge 0$ admits strongly
measurable upper and lower $L^2$ boundary values bounded everywhere by $M$. -/
theorem exists_Hinfty_boundary_values {E : Set ℝ} (hE : IsCompact E) {H : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hH : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H)
    (hHM : ∀ z ∈ (Complex.ofReal '' E)ᶜ, ‖H z‖ ≤ M) :
    ∃ (H_plus H_minus : ℝ → ℂ),
      StronglyMeasurable H_plus ∧ StronglyMeasurable H_minus ∧
      HasL2BoundaryValues E H H_plus H_minus ∧
      ∀ x : ℝ, ‖H_plus x‖ ≤ M ∧ ‖H_minus x‖ ≤ M := by
  obtain ⟨c, φ, _, hφ_sm, _, hφ_bd, hrep⟩ := exists_bounded_cauchy_rep hE hM hH hHM
  have hmem : MemLp (E.indicator φ) 2 (volume : Measure ℝ) := by
    refine (memLp_indicator_iff_restrict hE.measurableSet.nullMeasurableSet).2 ?_
    have hfinE : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top⟩
    exact MemLp.of_bound hφ_sm.aestronglyMeasurable (2 * M) (.of_forall hφ_bd)
  let raw_p : ℝ → ℂ := fun x ↦
    c + (1 / 2 : ℂ) * E.indicator φ x + (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x
  let raw_m : ℝ → ℂ := fun x ↦
    c - (1 / 2 : ℂ) * E.indicator φ x + (Complex.I / 2) * hilbertTransform1D (hmem.toLp _) x
  have hraw_bv : HasL2BoundaryValues E H raw_p raw_m :=
    (hasL2BoundaryValues_def ..).2
      ⟨c, φ, hmem, hrep, .of_forall fun _ ↦ rfl, .of_forall fun _ ↦ rfl⟩
  have hraw_le := hasL2BoundaryValues_ae_norm_le hE hraw_bv hHM
  have hR_sm : AEStronglyMeasurable (hilbertTransform1D (hmem.toLp _) : ℝ → ℂ) volume :=
    Lp.aestronglyMeasurable _
  have hRp_sm : AEStronglyMeasurable raw_p volume :=
    (aestronglyMeasurable_const.add
      (aestronglyMeasurable_const.mul (hφ_sm.indicator hE.measurableSet).aestronglyMeasurable)).add
      (aestronglyMeasurable_const.mul hR_sm)
  have hRm_sm : AEStronglyMeasurable raw_m volume :=
    (aestronglyMeasurable_const.sub
      (aestronglyMeasurable_const.mul (hφ_sm.indicator hE.measurableSet).aestronglyMeasurable)).add
      (aestronglyMeasurable_const.mul hR_sm)
  let mp : ℝ → ℂ := hRp_sm.mk raw_p
  let mm : ℝ → ℂ := hRm_sm.mk raw_m
  let H_plus : ℝ → ℂ := fun x ↦ if ‖mp x‖ ≤ M then mp x else 0
  let H_minus : ℝ → ℂ := fun x ↦ if ‖mm x‖ ≤ M then mm x else 0
  have hHp_sm : StronglyMeasurable H_plus :=
    hRp_sm.stronglyMeasurable_mk.ite
      (measurableSet_le hRp_sm.stronglyMeasurable_mk.norm.measurable measurable_const)
      stronglyMeasurable_const
  have hHm_sm : StronglyMeasurable H_minus :=
    hRm_sm.stronglyMeasurable_mk.ite
      (measurableSet_le hRm_sm.stronglyMeasurable_mk.norm.measurable measurable_const)
      stronglyMeasurable_const
  have hHp_ae : H_plus =ᵐ[volume] raw_p := by
    filter_upwards [hRp_sm.ae_eq_mk, hraw_le] with x hx hle
    dsimp only [H_plus]
    rw [show mp x = raw_p x from hx.symm, ite_eq_left_iff.2 fun h ↦ (h hle.1).elim]
  have hHm_ae : H_minus =ᵐ[volume] raw_m := by
    filter_upwards [hRm_sm.ae_eq_mk, hraw_le] with x hx hle
    dsimp only [H_minus]
    rw [show mm x = raw_m x from hx.symm, ite_eq_left_iff.2 fun h ↦ (h hle.2).elim]
  refine ⟨H_plus, H_minus, hHp_sm, hHm_sm,
    (hasL2BoundaryValues_def ..).2 ⟨c, φ, hmem, hrep, hHp_ae, hHm_ae⟩, fun x ↦ ⟨?_, ?_⟩⟩
  · dsimp [H_plus]; split_ifs with h <;> [exact h; simpa using hM]
  · dsimp [H_minus]; split_ifs with h <;> [exact h; simpa using hM]

/-- Constant functions have constant $L^2$ boundary values. -/
theorem hasL2BoundaryValues_const (E : Set ℝ) (c : ℂ) :
    HasL2BoundaryValues E (fun _ ↦ c) (fun _ ↦ c) (fun _ ↦ c) := by
  have hmem : MemLp (E.indicator (0 : ℝ → ℂ)) 2 (volume : Measure ℝ) := by
    simp
  have hzero : hmem.toLp _ = 0 := Lp.ext (hmem.coeFn_toLp.trans (by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx; rw [hx]; simp))
  have hR0 : hilbertTransform1D (hmem.toLp _) = 0 := by
    rw [hzero, hilbertTransform1D_def, map_zero]
  refine (hasL2BoundaryValues_def ..).2 ⟨c, 0, hmem, fun z _ ↦ by simp, ?_, ?_⟩ <;>
    (filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx
     rw [hR0, hx]; simp)

/-- `HasL2BoundaryValues` is invariant under almost-everywhere equality of the boundary traces. -/
theorem HasL2BoundaryValues.congr_ae {E : Set ℝ} {H : ℂ → ℂ}
    {H_plus H_minus H_plus' H_minus' : ℝ → ℂ} (hH : HasL2BoundaryValues E H H_plus H_minus)
    (hp : H_plus =ᵐ[volume] H_plus') (hm : H_minus =ᵐ[volume] H_minus') :
    HasL2BoundaryValues E H H_plus' H_minus' := by
  obtain ⟨c, φ, hmem, hrep, h1, h2⟩ := (hasL2BoundaryValues_def ..).1 hH
  exact (hasL2BoundaryValues_def ..).2 ⟨c, φ, hmem, hrep, hp.symm.trans h1, hm.symm.trans h2⟩

/-- `HasL2BoundaryValues` is preserved under pointwise addition. -/
theorem hasL2BoundaryValues_add {E : Set ℝ} (hE : IsCompact E) {H₁ H₂ : ℂ → ℂ}
    {H₁p H₁m H₂p H₂m : ℝ → ℂ}
    (h1 : HasL2BoundaryValues E H₁ H₁p H₁m) (h2 : HasL2BoundaryValues E H₂ H₂p H₂m) :
    HasL2BoundaryValues E (fun z ↦ H₁ z + H₂ z) (fun x ↦ H₁p x + H₂p x) (fun x ↦ H₁m x + H₂m x) :=
  by
  obtain ⟨c₁, φ₁, hm₁, hr₁, hp₁, hm1⟩ := (hasL2BoundaryValues_def ..).1 h1
  obtain ⟨c₂, φ₂, hm₂, hr₂, hp₂, hm2⟩ := (hasL2BoundaryValues_def ..).1 h2
  have hmem : MemLp (E.indicator (fun t ↦ φ₁ t + φ₂ t)) 2 (volume : Measure ℝ) :=
    (hm₁.add hm₂).ae_eq (.of_forall fun t ↦ by by_cases ht : t ∈ E <;> simp [ht])
  have htoLp : hmem.toLp _ = hm₁.toLp _ + hm₂.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [hmem.coeFn_toLp, Lp.coeFn_add (hm₁.toLp _) (hm₂.toLp _),
      hm₁.coeFn_toLp, hm₂.coeFn_toLp] with x h0 ha h1' h2'
    rw [h0, ha, Pi.add_apply, h1', h2']; by_cases hx : x ∈ E <;> simp [hx]
  have hRadd : hilbertTransform1D (hmem.toLp _) =
      hilbertTransform1D (hm₁.toLp _) + hilbertTransform1D (hm₂.toLp _) := by
    rw [htoLp, hilbertTransform1D_def, map_add]
  refine (hasL2BoundaryValues_def ..).2 ⟨c₁ + c₂, fun t ↦ φ₁ t + φ₂ t, hmem, fun z hz ↦ ?_, ?_, ?_⟩
  · have hi1 := integrableOn_div_sub_of_mem_compl hE hm₁ hz
    have hi2 := integrableOn_div_sub_of_mem_compl hE hm₂ hz
    rw [hr₁ z hz, hr₂ z hz, cauchyE_def, cauchyE_def, cauchyE_def]
    have hadd : ∫ t in E, (φ₁ t + φ₂ t) / ((t : ℂ) - z) =
        (∫ t in E, φ₁ t / ((t : ℂ) - z)) + ∫ t in E, φ₂ t / ((t : ℂ) - z) := by
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (.of_forall fun t ↦ by ring)
    rw [hadd]; ring
  · filter_upwards [hp₁, hp₂,
      Lp.coeFn_add (hilbertTransform1D (hm₁.toLp _)) (hilbertTransform1D (hm₂.toLp _))]
      with x h1' h2' hR
    rw [h1', h2', hRadd, hR, Pi.add_apply]; by_cases hx : x ∈ E <;> simp [hx] <;> ring
  · filter_upwards [hm1, hm2,
      Lp.coeFn_add (hilbertTransform1D (hm₁.toLp _)) (hilbertTransform1D (hm₂.toLp _))]
      with x h1' h2' hR
    rw [h1', h2', hRadd, hR, Pi.add_apply]; by_cases hx : x ∈ E <;> simp [hx] <;> ring

/-- `HasL2BoundaryValues` is preserved under complex scalar multiplication. -/
theorem hasL2BoundaryValues_smul {E : Set ℝ} (a : ℂ) {H : ℂ → ℂ} {Hp Hm : ℝ → ℂ}
    (hH : HasL2BoundaryValues E H Hp Hm) :
    HasL2BoundaryValues E (fun z ↦ a * H z) (fun x ↦ a * Hp x) (fun x ↦ a * Hm x) := by
  obtain ⟨c, φ, hm, hr, hp, hmin⟩ := (hasL2BoundaryValues_def ..).1 hH
  have hmem : MemLp (E.indicator (fun t ↦ a * φ t)) 2 (volume : Measure ℝ) :=
    (hm.const_mul a).ae_eq (.of_forall fun t ↦ by by_cases ht : t ∈ E <;> simp [ht])
  have htoLp : hmem.toLp _ = a • hm.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul a (hm.toLp _), hm.coeFn_toLp] with x h0 hs h1
    rw [h0, hs, Pi.smul_apply, smul_eq_mul, h1]; by_cases hx : x ∈ E <;> simp [hx]
  have hRsmul : hilbertTransform1D (hmem.toLp _) = a • hilbertTransform1D (hm.toLp _) := by
    rw [htoLp, hilbertTransform1D_def, map_smul]
  refine (hasL2BoundaryValues_def ..).2 ⟨a * c, fun t ↦ a * φ t, hmem, fun z hz ↦ ?_, ?_, ?_⟩
  · rw [hr z hz, cauchyE_def, cauchyE_def]
    have hmul : ∫ t in E, (a * φ t) / ((t : ℂ) - z) = a * ∫ t in E, φ t / ((t : ℂ) - z) := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun t ↦ by ring)
    rw [hmul]; ring
  · filter_upwards [hp, Lp.coeFn_smul a (hilbertTransform1D (hm.toLp _))] with x h1 hR
    rw [h1, hRsmul, hR, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ E <;> simp [hx] <;> ring
  · filter_upwards [hmin, Lp.coeFn_smul a (hilbertTransform1D (hm.toLp _))] with x h1 hR
    rw [h1, hRsmul, hR, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ E <;> simp [hx] <;> ring

/-- `HasL2BoundaryValues` is preserved under pointwise subtraction. -/
theorem hasL2BoundaryValues_sub {E : Set ℝ} (hE : IsCompact E) {H₁ H₂ : ℂ → ℂ}
    {H₁p H₁m H₂p H₂m : ℝ → ℂ}
    (h1 : HasL2BoundaryValues E H₁ H₁p H₁m) (h2 : HasL2BoundaryValues E H₂ H₂p H₂m) :
    HasL2BoundaryValues E (fun z ↦ H₁ z - H₂ z) (fun x ↦ H₁p x - H₂p x) (fun x ↦ H₁m x - H₂m x) :=
  by
  simpa only [sub_eq_add_neg, neg_one_mul] using
    hasL2BoundaryValues_add hE h1 (hasL2BoundaryValues_smul (-1 : ℂ) h2)

/-- `HasL2BoundaryValues` is preserved under pointwise multiplication of $H^\infty$ functions. -/
theorem hasL2BoundaryValues_mul {E : Set ℝ} (hE : IsCompact E) {H₁ H₂ : ℂ → ℂ}
    {H₁p H₁m H₂p H₂m : ℝ → ℂ}
    (hH₁ : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H₁)
    (hH₂ : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H₂)
    (hbv₁ : HasL2BoundaryValues E H₁ H₁p H₁m) (hbv₂ : HasL2BoundaryValues E H₂ H₂p H₂m) :
    HasL2BoundaryValues E (fun z ↦ H₁ z * H₂ z) (fun x ↦ H₁p x * H₂p x) (fun x ↦ H₁m x * H₂m x) :=
  by
  have hprod : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ (fun z ↦ H₁ z * H₂ z) := hH₁.mul hH₂
  obtain ⟨M, hM, hMb⟩ := hprod.exists_norm_le
  obtain ⟨Pp, Pm, _, _, hPbv, _⟩ := exists_Hinfty_boundary_values hE hM hprod hMb
  obtain ⟨ns₁, hns₁, hp₁, hm₁⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hbv₁
    invSucc_pos tendsto_invSucc_nhdsGT
  obtain ⟨ns₂, hns₂, hp₂, hm₂⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hbv₂
    (fun k ↦ invSucc_pos (ns₁ k)) (tendsto_invSucc_nhdsGT.comp hns₁.tendsto_atTop)
  obtain ⟨ns₃, hns₃, hp₃, hm₃⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hPbv
    (fun k ↦ invSucc_pos (ns₁ (ns₂ k)))
    ((tendsto_invSucc_nhdsGT.comp hns₁.tendsto_atTop).comp hns₂.tendsto_atTop)
  refine hPbv.congr_ae ?_ ?_
  · filter_upwards [hp₁, hp₂, hp₃] with x h1 h2 h3
    exact tendsto_nhds_unique h3
      (((h1.comp hns₂.tendsto_atTop).comp hns₃.tendsto_atTop).mul (h2.comp hns₃.tendsto_atTop))
  · filter_upwards [hm₁, hm₂, hm₃] with x h1 h2 h3
    exact tendsto_nhds_unique h3
      (((h1.comp hns₂.tendsto_atTop).comp hns₃.tendsto_atTop).mul (h2.comp hns₃.tendsto_atTop))

/-- `HasL2BoundaryValues` under Schwarz conjugate reflection
$H^\#(z) = \overline{H(\overline{z})}$ swaps upper and lower conjugated traces. -/
theorem hasL2BoundaryValues_conjReflect {E : Set ℝ} (hE : IsCompact E) {H : ℂ → ℂ}
    {Hp Hm : ℝ → ℂ} (hH : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H)
    (hbv : HasL2BoundaryValues E H Hp Hm) :
    HasL2BoundaryValues E (fun z ↦ starRingEnd ℂ (H (starRingEnd ℂ z)))
      (fun x ↦ starRingEnd ℂ (Hm x)) (fun x ↦ starRingEnd ℂ (Hp x)) := by
  have hmem_conj : ∀ {z : ℂ}, z ∈ (Complex.ofReal '' E)ᶜ →
      starRingEnd ℂ z ∈ (Complex.ofReal '' E)ᶜ := fun hz ⟨t, ht, htz⟩ ↦
    hz ⟨t, ht, by simpa using congrArg (starRingEnd ℂ) htz⟩
  obtain ⟨M, hM, hMb⟩ := hH.exists_norm_le
  have hrefl : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ
      (fun z ↦ starRingEnd ℂ (H (starRingEnd ℂ z))) := by
    refine ⟨fun z hz ↦ ?_, M, hM, fun z hz ↦ by
      simpa [RCLike.norm_conj] using hMb (starRingEnd ℂ z) (hmem_conj hz)⟩
    have hd : DifferentiableAt ℂ H (starRingEnd ℂ z) :=
      hH.differentiableOn.differentiableAt ((isOpen_compl_ofReal hE).mem_nhds (hmem_conj hz))
    exact (differentiableAt_conj_conj_iff.2 (by simpa using hd)).differentiableWithinAt
  obtain ⟨Rp, Rm, _, _, hRbv, _⟩ := exists_Hinfty_boundary_values hE hM hrefl fun z hz ↦ by
    simpa [RCLike.norm_conj] using hMb (starRingEnd ℂ z) (hmem_conj hz)
  obtain ⟨ns₁, hns₁, hp₁, hm₁⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hbv
    invSucc_pos tendsto_invSucc_nhdsGT
  obtain ⟨ns₂, hns₂, hp₂, hm₂⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hRbv
    (fun k ↦ invSucc_pos (ns₁ k)) (tendsto_invSucc_nhdsGT.comp hns₁.tendsto_atTop)
  refine hRbv.congr_ae ?_ ?_
  · filter_upwards [hm₁, hp₂] with x h1 h2
    have hconj := (Complex.continuous_conj.continuousAt.tendsto.comp
      (h1.comp hns₂.tendsto_atTop))
    refine tendsto_nhds_unique h2 (hconj.congr fun k ↦ ?_)
    dsimp only [Function.comp_apply]; congr 2; apply Complex.ext <;> simp
  · filter_upwards [hp₁, hm₂] with x h1 h2
    have hconj := (Complex.continuous_conj.continuousAt.tendsto.comp
      (h1.comp hns₂.tendsto_atTop))
    refine tendsto_nhds_unique h2 (hconj.congr fun k ↦ ?_)
    dsimp only [Function.comp_apply]; congr 2; apply Complex.ext <;> simp

end

/-! ### Section 2: Ahlfors function properties and quantitative estimates -/

private lemma integrableOn_inv_sub_of_bound {K : Set ℝ} (hK : IsCompact K) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hdist : ∀ t ∈ K, r ≤ ‖(t : ℂ) - z‖) :
    IntegrableOn (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) K volume := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) (volume.restrict K) :=
    (Complex.continuous_ofReal.measurable.sub measurable_const).inv.aestronglyMeasurable
  refine ((integrableOn_const hK.measure_lt_top.ne : IntegrableOn (fun _ : ℝ ↦ r⁻¹) K volume)).mono'
    hm ((ae_restrict_iff' hK.measurableSet).2 (.of_forall fun t ht ↦ ?_))
  rw [norm_inv]; exact inv_anti₀ hr (hdist t ht)

private lemma im_inv_ofReal_sub (t : ℝ) (z : ℂ) :
    (((t : ℂ) - z)⁻¹).im = z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  ring

private lemma re_inv_ofReal_sub (t : ℝ) (z : ℂ) :
    (((t : ℂ) - z)⁻¹).re = (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
  ring

private lemma ahlforsExponent_eq_cauchyE (K : Set ℝ) (z : ℂ) :
    (1 / 2 : ℂ) * (∫ t in K, ((t : ℂ) - z)⁻¹) =
      (Real.pi * Complex.I) * cauchyE K (fun _ ↦ 1) z := by
  rw [cauchyE_def, ← mul_assoc]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : (Real.pi * Complex.I) * (1 / (2 * Real.pi * Complex.I)) = (1 / 2 : ℂ) := by
    field_simp [hpi, Complex.I_ne_zero]
  rw [h1]; congr 1; exact integral_congr_ae (.of_forall fun _ ↦ by simp)

private lemma ahlforsExponent_im_bounds {K : Set ℝ} (hK : IsCompact K) (z : ℂ) :
    |((1 / 2 : ℂ) * ∫ t in K, ((t : ℂ) - z)⁻¹).im| ≤ Real.pi / 2 := by
  have hhalf : ∀ w : ℂ, ((1 / 2 : ℂ) * w).im = (1 / 2) * w.im := fun w ↦ by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  rw [hhalf]
  rcases lt_trichotomy 0 z.im with hz | hz | hz
  · have hint := integrableOn_inv_sub_of_bound hK hz fun t _ ↦ by
      simpa [Complex.sub_im, abs_of_pos hz] using Complex.abs_im_le_norm ((t : ℂ) - z)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simp only [Complex.imCLM_apply]
    have heq : ∫ t in K, (((t : ℂ) - z)⁻¹).im = Real.pi * harmonicMeasureUHP K z := by
      rw [harmonicMeasureUHP_def, ← integral_const_mul]
      refine setIntegral_congr_fun hK.measurableSet fun t _ ↦ ?_
      rw [im_inv_ofReal_sub, poissonKernelUHP_def]
      have hsq : (t - z.re) ^ 2 + z.im ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by ring
      rw [hsq]; field_simp
    rw [heq, abs_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg Real.pi_pos.le (harmonicMeasureUHP_nonneg K hz)))]
    nlinarith [harmonicMeasureUHP_le_one K hz, Real.pi_pos]
  · by_cases hint : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) - z)⁻¹) K volume
    · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
      simp only [Complex.imCLM_apply]
      have h0 : ∫ t in K, (((t : ℂ) - z)⁻¹).im = 0 :=
        integral_eq_zero_of_ae (.of_forall fun t ↦ by
          dsimp only; rw [im_inv_ofReal_sub, ← hz, zero_div]; rfl)
      rw [h0, mul_zero, abs_zero]; positivity
    · rw [integral_undef hint, Complex.zero_im, mul_zero, abs_zero]; positivity
  · have hzc : 0 < (starRingEnd ℂ z).im := by simp [hz]
    have hint := integrableOn_inv_sub_of_bound hK (neg_pos.2 hz) fun t _ ↦ by
      simpa [Complex.sub_im, abs_of_neg hz] using Complex.abs_im_le_norm ((t : ℂ) - z)
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simp only [Complex.imCLM_apply]
    have heq : ∫ t in K, (((t : ℂ) - z)⁻¹).im =
        -(Real.pi * harmonicMeasureUHP K (starRingEnd ℂ z)) := by
      rw [harmonicMeasureUHP_def, ← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun hK.measurableSet fun t _ ↦ ?_
      rw [im_inv_ofReal_sub, poissonKernelUHP_def]
      simp only [Complex.conj_re, Complex.conj_im, neg_sq]
      have hsq : (t - z.re) ^ 2 + z.im ^ 2 = (z.re - t) ^ 2 + z.im ^ 2 := by ring
      rw [hsq]; field_simp
    rw [heq, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (by positivity)
      (mul_nonneg Real.pi_pos.le (harmonicMeasureUHP_nonneg K hzc)))]
    nlinarith [harmonicMeasureUHP_le_one K hzc, Real.pi_pos]

private lemma exp_re_nonneg_of_abs_im_le {u : ℂ} (hu : |u.im| ≤ Real.pi / 2) :
    0 ≤ (Complex.exp u).re := by
  rw [Complex.exp_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.1 hu))

private lemma cayley_norm_le_one_of_re_nonneg {w : ℂ} (hw : 0 ≤ w.re) :
    w + 1 ≠ 0 ∧ ‖(w - 1) / (w + 1)‖ ≤ 1 := by
  have hne : w + 1 ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.2 hne), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.add_re, Complex.add_im, add_zero]
  nlinarith

public section

/-- Global modulus bound $\|A_K(z)\| \le 1$ for the Ahlfors function of any compact
$K \subset \mathbb{R}$. -/
theorem norm_ahlforsFn_le_one {K : Set ℝ} (hK : IsCompact K) (z : ℂ) :
    ‖ahlforsFn K z‖ ≤ 1 := by
  rw [ahlforsFn_def]
  exact (cayley_norm_le_one_of_re_nonneg
    (exp_re_nonneg_of_abs_im_le (ahlforsExponent_im_bounds hK z))).2

/-- The Ahlfors function `ahlforsFn K` is holomorphic on $\mathbb{C} \setminus K$. -/
theorem differentiableOn_ahlforsFn {K : Set ℝ} (hK : IsCompact K) :
    DifferentiableOn ℂ (ahlforsFn K) (Complex.ofReal '' K)ᶜ := by
  have hg : DifferentiableOn ℂ (fun z : ℂ ↦ (1 / 2 : ℂ) * ∫ t in K, ((t : ℂ) - z)⁻¹)
      (Complex.ofReal '' K)ᶜ := by
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) K volume :=
      integrableOn_const hK.measure_lt_top.ne
    exact ((differentiableOn_cauchyE hK h1).const_mul (Real.pi * Complex.I)).congr fun z _ ↦
      ahlforsExponent_eq_cauchyE K z
  have hexp := hg.cexp
  refine ((hexp.sub (differentiableOn_const 1)).div (hexp.add (differentiableOn_const 1))
    fun z _ ↦ (cayley_norm_le_one_of_re_nonneg
      (exp_re_nonneg_of_abs_im_le (ahlforsExponent_im_bounds hK z))).1).congr fun z _ ↦ rfl

/-- The Ahlfors function `ahlforsFn K` belongs to $H^\infty(\mathbb{C} \setminus K)$. -/
theorem isBoundedHolomorphicOn_ahlforsFn {K : Set ℝ} (hK : IsCompact K) :
    IsBoundedHolomorphicOn (Complex.ofReal '' K)ᶜ (ahlforsFn K) :=
  ⟨differentiableOn_ahlforsFn hK, 1, zero_le_one, fun z _ ↦ norm_ahlforsFn_le_one hK z⟩

/-- Residue at infinity of the Ahlfors function:
$z \cdot A_K(z) \to -\frac{|K|}{4}$ as $z \to \infty$. -/
theorem tendsto_mul_ahlforsFn_cocompact {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun z : ℂ ↦ z * ahlforsFn K z) (cocompact ℂ) (𝓝 (-((volume.real K / 4 : ℝ) : ℂ))) := by
  set g : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * ∫ t in K, ((t : ℂ) - z)⁻¹
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) K volume :=
    integrableOn_const hK.measure_lt_top.ne
  have hg0 : Tendsto g (cocompact ℂ) (𝓝 0) := by
    have h := (tendsto_cauchyE_cocompact hK h1_int).const_mul (Real.pi * Complex.I)
    rw [mul_zero] at h
    exact h.congr fun z ↦ (ahlforsExponent_eq_cauchyE K z).symm
  have hzg : Tendsto (fun z : ℂ ↦ z * g z) (cocompact ℂ) (𝓝 (-((volume.real K / 2 : ℝ) : ℂ))) := by
    have h := (tendsto_mul_cauchyE_cocompact hK h1_int).const_mul (Real.pi * Complex.I)
    have hval : (Real.pi * Complex.I) *
        (-(1 / (2 * Real.pi * Complex.I)) * ∫ _ in K, (1 : ℂ)) =
        -((volume.real K / 2 : ℝ) : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, mul_one]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast; field_simp [hpi, Complex.I_ne_zero]
    rw [hval] at h
    exact h.congr fun z ↦ by dsimp only [g]; rw [ahlforsExponent_eq_cauchyE K z]; ring
  have hdslope_lim : Tendsto (fun z : ℂ ↦ dslope Complex.exp 0 (g z)) (cocompact ℂ) (𝓝 1) := by
    have hcont : ContinuousAt (dslope Complex.exp 0) 0 :=
      ((Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ))).2
        Complex.differentiable_exp.differentiableOn).continuousOn.continuousAt Filter.univ_mem
    have hval : dslope Complex.exp 0 0 = 1 := by simp [dslope_same]
    exact hval ▸ hcont.tendsto.comp hg0
  have hden_lim : Tendsto (fun z : ℂ ↦ Complex.exp (g z) + 1) (cocompact ℂ) (𝓝 2) := by
    have h := (Complex.continuous_exp.continuousAt.tendsto.comp hg0).add
      (tendsto_const_nhds (x := (1 : ℂ)))
    simpa [Complex.exp_zero, one_add_one_eq_two] using h
  have hlim := ((hzg.mul hdslope_lim).div hden_lim (by norm_num : (2 : ℂ) ≠ 0))
  have htarget : -((volume.real K / 2 : ℝ) : ℂ) * 1 / 2 = -((volume.real K / 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [htarget] at hlim
  refine hlim.congr fun z ↦ ?_
  rw [Pi.div_apply, ahlforsFn_def]
  have hexp_sub : Complex.exp (g z) - 1 = g z * dslope Complex.exp 0 (g z) := by
    simpa [Complex.exp_zero, smul_eq_mul] using (sub_smul_dslope Complex.exp 0 (g z)).symm
  dsimp only [g] at hexp_sub ⊢
  rw [hexp_sub]; ring

/-- Lower bound for the Ahlfors function at a basepoint $\zeta \in \mathbb{C}_+$ with
$\omega(E, \zeta) \ge \varepsilon_1$. -/
theorem ahlforsFn_lower_at_zeta {E : Set ℝ} (hE : IsCompact E) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hε₁_lt : ε₁ < 1) {ζ : ℂ} (hζ : 0 < ζ.im) (hω : ε₁ ≤ harmonicMeasureUHP E ζ) :
    ε₁ / (2 * (1 + Real.exp (2 / (Real.pi * ε₁)))) ≤
      ‖ahlforsFn (E ∩ Set.Icc (ζ.re - (4 / (Real.pi * ε₁)) * ζ.im)
        (ζ.re + (4 / (Real.pi * ε₁)) * ζ.im)) ζ‖ := by
  set L : ℝ := 4 / (Real.pi * ε₁)
  have hL : 0 < L := by positivity
  set Bζ : Set ℝ := Set.Icc (ζ.re - L * ζ.im) (ζ.re + L * ζ.im)
  set Kζ : Set ℝ := E ∩ Bζ
  have hKζ : IsCompact Kζ := hE.inter_right isClosed_Icc
  have hint := integrableOn_inv_sub_of_bound hKζ hζ fun t _ ↦ by
    simpa [Complex.sub_im, abs_of_pos hζ] using Complex.abs_im_le_norm ((t : ℂ) - ζ)
  set u : ℂ := (1 / 2 : ℂ) * ∫ t in Kζ, ((t : ℂ) - ζ)⁻¹
  have htail : ∫ t in Bζᶜ, poissonKernelUHP ζ t ≤ ε₁ / 2 := by
    have h1 := poissonKernelUHP_tail_bound hζ hL
    have h2 : 2 / (Real.pi * L) = ε₁ / 2 := by dsimp [L]; field_simp; ring
    linarith
  have hωK : ε₁ / 2 ≤ harmonicMeasureUHP Kζ ζ := by
    have hsplit : harmonicMeasureUHP E ζ =
        harmonicMeasureUHP Kζ ζ + ∫ t in E \ Bζ, poissonKernelUHP ζ t := by
      rw [harmonicMeasureUHP_def, harmonicMeasureUHP_def]
      have hun : E = Kζ ∪ (E \ Bζ) := (inter_union_sdiff E Bζ).symm
      have hdisj : Disjoint Kζ (E \ Bζ) := disjoint_iff_inter_eq_empty.2 (by ext t; simp [Kζ])
      conv_lhs => rw [hun]
      exact setIntegral_union hdisj (hE.measurableSet.diff measurableSet_Icc)
        (integrable_poissonKernelUHP hζ).integrableOn
        (integrable_poissonKernelUHP hζ).integrableOn
    have hdiff : ∫ t in E \ Bζ, poissonKernelUHP ζ t ≤ ε₁ / 2 :=
      (setIntegral_mono_set (integrable_poissonKernelUHP hζ).integrableOn
        (.of_forall fun t ↦ poissonKernelUHP_nonneg hζ t)
        (.of_forall fun _ (ht : _ ∈ E \ Bζ) ↦ ht.2)).trans htail
    linarith
  have hu_im : u.im = (Real.pi / 2) * harmonicMeasureUHP Kζ ζ := by
    dsimp [u]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint,
      harmonicMeasureUHP_def, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun hKζ.measurableSet fun t _ ↦ ?_
    rw [Complex.imCLM_apply, im_inv_ofReal_sub, poissonKernelUHP_def]
    have hsq : (t - ζ.re) ^ 2 + ζ.im ^ 2 = (ζ.re - t) ^ 2 + ζ.im ^ 2 := by ring
    rw [hsq]; field_simp
  have hu_im_ge : Real.pi * ε₁ / 4 ≤ u.im := by rw [hu_im]; nlinarith [Real.pi_pos]
  have hu_im_le : u.im ≤ Real.pi / 2 := by
    rw [hu_im]; nlinarith [harmonicMeasureUHP_le_one Kζ hζ, Real.pi_pos]
  have hu_re_le : |u.re| ≤ 2 / (Real.pi * ε₁) := by
    have hre : u.re = (1 / 2) * ∫ t in Kζ, (t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2) := by
      dsimp [u]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
      congr 1; exact setIntegral_congr_fun hKζ.measurableSet fun t _ ↦ re_inv_ofReal_sub t ζ
    have hint_re : IntegrableOn (fun t : ℝ ↦ (t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)) Kζ volume :=
      (Complex.reCLM.integrable_comp hint).congr (.of_forall fun t ↦ re_inv_ofReal_sub t ζ)
    have hvol : volume.real Kζ ≤ 2 * L * ζ.im := by
      have hB : volume Bζ = ENNReal.ofReal (2 * L * ζ.im) := by
        dsimp [Bζ]; rw [Real.volume_Icc]; congr 1; ring
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hB ▸ measure_mono inter_subset_right)
    rw [hre, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2) * |∫ t in Kζ, (t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)|
        = (1 / 2) * ‖∫ t in Kζ, (t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)‖ := by
          rw [Real.norm_eq_abs]
      _ ≤ (1 / 2) * ∫ t in Kζ, ‖(t - ζ.re) / ((t - ζ.re) ^ 2 + ζ.im ^ 2)‖ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ ≤ (1 / 2) * ∫ _ in Kζ, (1 / (2 * ζ.im)) := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_re.norm (integrableOn_const hKζ.measure_lt_top.ne)
              hKζ.measurableSet fun t _ ↦ ?_) (by positivity)
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (t - ζ.re) ^ 2 + ζ.im ^ 2),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (|t - ζ.re| - ζ.im), sq_abs (t - ζ.re)]
      _ = (1 / 2) * (volume.real Kζ * (1 / (2 * ζ.im))) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (1 / 2) * ((2 * L * ζ.im) * (1 / (2 * ζ.im))) := by gcongr
      _ = 2 / (Real.pi * ε₁) := by dsimp [L]; field_simp; ring
  have hsin : ε₁ / 2 ≤ Real.sin u.im := by
    have h1 := Real.mul_le_sin (by linarith [mul_pos Real.pi_pos hε₁]) hu_im_le
    calc ε₁ / 2 = 2 / Real.pi * (Real.pi * ε₁ / 4) := by field_simp; ring
      _ ≤ 2 / Real.pi * u.im := by gcongr
      _ ≤ Real.sin u.im := h1
  have hbound : ∀ v : ℂ, 0 ≤ v.re → v.re ≤ 2 / (Real.pi * ε₁) → ε₁ / 2 ≤ |Real.sin v.im| →
      ε₁ / (2 * (1 + Real.exp (2 / (Real.pi * ε₁)))) ≤
        ‖(Complex.exp v - 1) / (Complex.exp v + 1)‖ := fun v hv0 hvM hvsin ↦ by
    have hnum : ε₁ / 2 ≤ ‖Complex.exp v - 1‖ := by
      have h1 := Complex.abs_im_le_norm (Complex.exp v - 1)
      simp only [Complex.sub_im, Complex.exp_im, Complex.one_im, sub_zero, abs_mul,
        abs_of_pos (Real.exp_pos _)] at h1
      have hexp1 : 1 ≤ Real.exp v.re := Real.one_le_exp hv0
      calc ε₁ / 2 ≤ 1 * |Real.sin v.im| := by linarith
        _ ≤ Real.exp v.re * |Real.sin v.im| := by gcongr
        _ ≤ ‖Complex.exp v - 1‖ := h1
    have hden : ‖Complex.exp v + 1‖ ≤ 1 + Real.exp (2 / (Real.pi * ε₁)) := by
      have h1 := norm_add_le (Complex.exp v) 1
      rw [Complex.norm_exp, norm_one] at h1
      linarith [Real.exp_le_exp.2 hvM]
    have hden_pos : 0 < ‖Complex.exp v + 1‖ := norm_pos_iff.2 fun h0 ↦ by
      have h2 : Complex.exp v = -1 := eq_neg_of_add_eq_zero_left h0
      have h3 : (Complex.exp v).im = 0 := by rw [h2]; simp
      rw [Complex.exp_im] at h3
      have hsin0 : Real.sin v.im = 0 := (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'
      rw [hsin0, abs_zero] at hvsin; linarith
    rw [norm_div]
    calc ε₁ / (2 * (1 + Real.exp (2 / (Real.pi * ε₁))))
        = (ε₁ / 2) / (1 + Real.exp (2 / (Real.pi * ε₁))) := by rw [div_div]
      _ ≤ ‖Complex.exp v - 1‖ / ‖Complex.exp v + 1‖ :=
          div_le_div₀ (by positivity) hnum hden_pos hden
  rw [ahlforsFn_def]
  change ε₁ / (2 * (1 + Real.exp (2 / (Real.pi * ε₁)))) ≤
    ‖(Complex.exp u - 1) / (Complex.exp u + 1)‖
  by_cases hre0 : 0 ≤ u.re
  · exact hbound u hre0 (by rwa [abs_of_nonneg hre0] at hu_re_le) (hsin.trans (le_abs_self _))
  · have hneg : (Complex.exp u - 1) / (Complex.exp u + 1) =
        -((Complex.exp (-u) - 1) / (Complex.exp (-u) + 1)) := by
      have he : Complex.exp u ≠ 0 := Complex.exp_ne_zero u
      have hp1 : Complex.exp u + 1 ≠ 0 :=
        (cayley_norm_le_one_of_re_nonneg (exp_re_nonneg_of_abs_im_le
          (ahlforsExponent_im_bounds hKζ ζ))).1
      have hp2 : Complex.exp (-u) + 1 ≠ 0 := by
        rw [Complex.exp_neg]; intro h0
        apply hp1
        have hmul := congrArg (Complex.exp u * ·) h0
        rw [mul_add, mul_inv_cancel₀ he, mul_one, mul_zero] at hmul
        exact add_comm (Complex.exp u) 1 ▸ hmul
      have hp1' : 1 + Complex.exp u ≠ 0 := by rwa [add_comm]
      rw [Complex.exp_neg]; field_simp [he, hp1, hp1', hp2]; ring
    rw [hneg, norm_neg]
    refine hbound (-u) (by simp only [Complex.neg_re, neg_nonneg]; linarith) ?_ ?_
    · rw [Complex.neg_re]; rwa [abs_of_neg (not_le.1 hre0)] at hu_re_le
    · rw [Complex.neg_im, Real.sin_neg, abs_neg]; exact hsin.trans (le_abs_self _)

/-- Far-field decay of the localized Ahlfors function `ahlforsFn K_ζ`. -/
theorem ahlforsFn_far_decay {E : Set ℝ} (hE : IsCompact E) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    {ζ : ℂ} (hζ : 0 < ζ.im) {z : ℂ}
    (hz : 2 * (4 / (Real.pi * ε₁)) * ζ.im ≤ ‖z - (ζ.re : ℂ)‖) :
    ‖ahlforsFn (E ∩ Set.Icc (ζ.re - (4 / (Real.pi * ε₁)) * ζ.im)
        (ζ.re + (4 / (Real.pi * ε₁)) * ζ.im)) z‖ ≤
      (2 * Real.exp 1 * (4 / (Real.pi * ε₁)) * ζ.im) / ‖z - (ζ.re : ℂ)‖ := by
  set L : ℝ := 4 / (Real.pi * ε₁)
  have hL : 0 < L := by positivity
  set Bζ : Set ℝ := Set.Icc (ζ.re - L * ζ.im) (ζ.re + L * ζ.im)
  set Kζ : Set ℝ := E ∩ Bζ
  have hKζ : IsCompact Kζ := hE.inter_right isClosed_Icc
  set d : ℝ := ‖z - (ζ.re : ℂ)‖
  have hz' : 2 * L * ζ.im ≤ d := hz
  have hd_pos : 0 < d := by linarith [mul_pos (mul_pos two_pos hL) hζ]
  have hdist : ∀ t ∈ Kζ, d / 2 ≤ ‖(t : ℂ) - z‖ := fun t ht ↦ by
    have htB : |t - ζ.re| ≤ L * ζ.im := abs_le.2 ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    have h1 := norm_sub_norm_le (z - (ζ.re : ℂ)) ((t : ℂ) - (ζ.re : ℂ))
    rw [sub_sub_sub_cancel_right, norm_sub_rev z (t : ℂ),
      show (t : ℂ) - (ζ.re : ℂ) = ((t - ζ.re : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, show ‖z - (ζ.re : ℂ)‖ = d from rfl] at h1
    linarith
  have hint := integrableOn_inv_sub_of_bound hKζ (half_pos hd_pos) hdist
  set u : ℂ := (1 / 2 : ℂ) * ∫ t in Kζ, ((t : ℂ) - z)⁻¹
  have hvol : volume.real Kζ ≤ 2 * L * ζ.im := by
    have hB : volume Bζ = ENNReal.ofReal (2 * L * ζ.im) := by
      dsimp [Bζ]; rw [Real.volume_Icc]; congr 1; ring
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hB ▸ measure_mono inter_subset_right)
  have hu_le : ‖u‖ ≤ (2 * L * ζ.im) / d := by
    dsimp [u]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    calc (1 / 2 : ℝ) * ‖∫ t in Kζ, ((t : ℂ) - z)⁻¹‖
        ≤ (1 / 2 : ℝ) * ∫ t in Kζ, ‖((t : ℂ) - z)⁻¹‖ := by
          gcongr; exact norm_integral_le_integral_norm _
      _ ≤ (1 / 2 : ℝ) * ∫ _ in Kζ, (d / 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint.norm (integrableOn_const hKζ.measure_lt_top.ne)
              hKζ.measurableSet fun t ht ↦ ?_) (by positivity)
          rw [norm_inv]; exact inv_anti₀ (half_pos hd_pos) (hdist t ht)
      _ = (1 / 2 : ℝ) * (volume.real Kζ * (d / 2)⁻¹) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (1 / 2 : ℝ) * ((2 * L * ζ.im) * (d / 2)⁻¹) := by gcongr
      _ = (2 * L * ζ.im) / d := by field_simp
  have hu1 : ‖u‖ ≤ 1 := hu_le.trans ((div_le_one hd_pos).2 hz)
  have hden : 1 ≤ ‖Complex.exp u + 1‖ := by
    have hre := exp_re_nonneg_of_abs_im_le (ahlforsExponent_im_bounds hKζ z)
    have h1 := Complex.abs_re_le_norm (Complex.exp u + 1)
    simp only [Complex.add_re, Complex.one_re,
      abs_of_nonneg (by linarith : 0 ≤ (Complex.exp u).re + 1)] at h1
    linarith
  have hnum : ‖Complex.exp u - 1‖ ≤ Real.exp 1 * ‖u‖ :=
    (Complex.norm_exp_sub_one_le hu1).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (norm_nonneg u))
  rw [ahlforsFn_def, norm_div]
  calc ‖Complex.exp u - 1‖ / ‖Complex.exp u + 1‖
      ≤ (Real.exp 1 * ‖u‖) / 1 := div_le_div₀ (by positivity) hnum zero_lt_one hden
    _ = Real.exp 1 * ‖u‖ := div_one _
    _ ≤ Real.exp 1 * ((2 * L * ζ.im) / d) := by gcongr
    _ = (2 * Real.exp 1 * L * ζ.im) / d := by ring

/-- Boundary cube estimate for the localized Ahlfors function: there exists $C_3(\varepsilon_1) > 0$
such that $\|A_\pm(x)\|^3 / \|x - \zeta\| \le C_3 (\mathrm{Im}\,\zeta / \|x - \zeta\|)^2
P_\zeta(x)$ for a.e. $x \in \mathbb{R}$. -/
theorem ahlforsFn_cube_boundary_le {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_lt : ε₁ < 1) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (E : Set ℝ), IsCompact E → ∀ (ζ : ℂ), 0 < ζ.im →
        ∀ (A_plus A_minus : ℝ → ℂ),
          HasL2BoundaryValues E
            (ahlforsFn (E ∩ Set.Icc (ζ.re - (4 / (Real.pi * ε₁)) * ζ.im)
              (ζ.re + (4 / (Real.pi * ε₁)) * ζ.im))) A_plus A_minus →
          ∀ᵐ x ∂(volume : Measure ℝ),
            ‖A_plus x‖ ^ 3 / ‖(x : ℂ) - ζ‖ ≤
              C₃ * (ζ.im / ‖(x : ℂ) - ζ‖) ^ 2 * poissonKernelUHP ζ x ∧
            ‖A_minus x‖ ^ 3 / ‖(x : ℂ) - ζ‖ ≤
              C₃ * (ζ.im / ‖(x : ℂ) - ζ‖) ^ 2 * poissonKernelUHP ζ x := by
  set L : ℝ := 4 / (Real.pi * ε₁)
  have hL : 0 < L := by positivity
  set C' : ℝ := max (2 * L + 1) (4 * Real.exp 1 * L)
  have hC' : 0 < C' := lt_of_lt_of_le (by positivity : 0 < 2 * L + 1) (le_max_left _ _)
  refine ⟨Real.pi * C' ^ 3, by positivity, fun E hE ζ hζ A_plus A_minus hbv ↦ ?_⟩
  set Kζ : Set ℝ := E ∩ Set.Icc (ζ.re - L * ζ.im) (ζ.re + L * ζ.im)
  have hKζ : IsCompact Kζ := hE.inter_right isClosed_Icc
  let y : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hy_pos : ∀ n, 0 < y n := fun _ ↦ by positivity
  have hy_lim : Tendsto y atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hy_pos)
  obtain ⟨ns, _, hp, hm⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hbv hy_pos hy_lim
  have hpt : ∀ (x : ℝ) (v : ℂ) (s : ℝ),
      Tendsto (fun k : ℕ ↦ ahlforsFn Kζ ((x : ℂ) + (s * y (ns k) : ℂ) * I)) atTop (𝓝 v) →
      ‖v‖ ^ 3 / ‖(x : ℂ) - ζ‖ ≤
        (Real.pi * C' ^ 3) * (ζ.im / ‖(x : ℂ) - ζ‖) ^ 2 * poissonKernelUHP ζ x := fun x v s hlim ↦
    by
    have hxz_pos : 0 < ‖(x : ℂ) - ζ‖ := by
      have h1 := Complex.abs_im_le_norm ((x : ℂ) - ζ)
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hζ] at h1
      linarith
    have hxz_tri : ‖(x : ℂ) - ζ‖ ≤ |x - ζ.re| + ζ.im := by
      have h := norm_add_le (((x - ζ.re : ℝ) : ℂ)) (((-ζ.im : ℝ) : ℂ) * I)
      rw [show ((x - ζ.re : ℝ) : ℂ) + ((-ζ.im : ℝ) : ℂ) * I = (x : ℂ) - ζ by
        apply Complex.ext <;> simp, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos hζ] at h
      exact h
    have hnorm_v : ‖v‖ ≤ C' * (ζ.im / ‖(x : ℂ) - ζ‖) := by
      by_cases hnear : |x - ζ.re| ≤ 2 * L * ζ.im
      · have hv1 : ‖v‖ ≤ 1 :=
          le_of_tendsto hlim.norm (.of_forall fun _ ↦ norm_ahlforsFn_le_one hKζ _)
        have hxz_le : ‖(x : ℂ) - ζ‖ ≤ (2 * L + 1) * ζ.im := by linarith
        calc ‖v‖ ≤ 1 := hv1
          _ = ‖(x : ℂ) - ζ‖ / ‖(x : ℂ) - ζ‖ := (div_self hxz_pos.ne').symm
          _ ≤ ((2 * L + 1) * ζ.im) / ‖(x : ℂ) - ζ‖ := by gcongr
          _ ≤ (C' * ζ.im) / ‖(x : ℂ) - ζ‖ := by gcongr; exact le_max_left _ _
          _ = C' * (ζ.im / ‖(x : ℂ) - ζ‖) := by ring
      · push Not at hnear
        have hv_far : ‖v‖ ≤ (2 * Real.exp 1 * L * ζ.im) / |x - ζ.re| := by
          refine le_of_tendsto hlim.norm (.of_forall fun k ↦ ?_)
          have hre_le : |x - ζ.re| ≤ ‖((x : ℂ) + (s * y (ns k) : ℂ) * I) - (ζ.re : ℂ)‖ := by
            simpa [Complex.sub_re, Complex.add_re] using
              Complex.abs_re_le_norm (((x : ℂ) + (s * y (ns k) : ℂ) * I) - (ζ.re : ℂ))
          exact (ahlforsFn_far_decay hE hε₁ hζ (hnear.le.trans hre_le)).trans
            (div_le_div_of_nonneg_left (by positivity)
              (by linarith [mul_pos (mul_pos two_pos hL) hζ]) hre_le)
        have hL1 : 1 < L := by
          dsimp [L]; rw [one_lt_div (by positivity)]; nlinarith [Real.pi_lt_four]
        have h2L : 2 * ζ.im < 2 * L * ζ.im := by nlinarith
        calc ‖v‖ ≤ (2 * Real.exp 1 * L * ζ.im) / |x - ζ.re| := hv_far
          _ ≤ (2 * Real.exp 1 * L * ζ.im) / (‖(x : ℂ) - ζ‖ / 2) := by gcongr; linarith
          _ = (4 * Real.exp 1 * L) * (ζ.im / ‖(x : ℂ) - ζ‖) := by field_simp; ring
          _ ≤ C' * (ζ.im / ‖(x : ℂ) - ζ‖) := by gcongr; exact le_max_right _ _
    have hsq : (ζ.re - x) ^ 2 + ζ.im ^ 2 = ‖(x : ℂ) - ζ‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
      ring
    rw [poissonKernelUHP_def, hsq]
    calc ‖v‖ ^ 3 / ‖(x : ℂ) - ζ‖
        ≤ (C' * (ζ.im / ‖(x : ℂ) - ζ‖)) ^ 3 / ‖(x : ℂ) - ζ‖ := by gcongr
      _ = (Real.pi * C' ^ 3) * (ζ.im / ‖(x : ℂ) - ζ‖) ^ 2 *
            (1 / Real.pi * (ζ.im / ‖(x : ℂ) - ζ‖ ^ 2)) := by
          field_simp [Real.pi_ne_zero, hxz_pos.ne']
  filter_upwards [hp, hm] with x hxp hxm
  refine ⟨hpt x (A_plus x) 1 (by simpa using hxp), hpt x (A_minus x) (-1) ?_⟩
  simpa [sub_eq_add_neg, neg_mul] using hxm

/-! ### Section 3: Rectangle Cauchy residue boundary pairing -/

/-- Rectangle Cauchy residue pairing on real Denjoy domains: if $H \in H^\infty(\mathbb{C}
\setminus E)$ and $K(z) = K_1(z) + (z - \zeta)^{-1}$ with $K_1 \in H^\infty(\mathbb{C}
\setminus E)$ and $K(z) = O(1/|z|^2)$ as $z \to \infty$ ($\mathrm{Im}\,\zeta > 0$), then
$2\pi i H(\zeta) = \int_E (H_+(x) K_+(x) - H_-(x) K_-(x))\,dx$. -/
theorem cauchy_residue_boundary_pairing {E : Set ℝ} (hE : IsCompact E) {ζ : ℂ} (hζ : 0 < ζ.im)
    {H K K₁ : ℂ → ℂ} {H_plus H_minus K₁_plus K₁_minus : ℝ → ℂ}
    (hH : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ H)
    (hH_bv : HasL2BoundaryValues E H H_plus H_minus)
    (hK₁ : IsBoundedHolomorphicOn (Complex.ofReal '' E)ᶜ K₁)
    (hK₁_bv : HasL2BoundaryValues E K₁ K₁_plus K₁_minus)
    (hK_eq : ∀ z ∈ (Complex.ofReal '' E)ᶜ, z ≠ ζ → K z = K₁ z + (z - ζ)⁻¹)
    (hK_decay : ∃ C_K R_K : ℝ, ∀ z : ℂ, R_K ≤ ‖z‖ → ‖K z‖ ≤ C_K / ‖z‖ ^ 2) :
    2 * Real.pi * Complex.I * H ζ =
      ∫ x in E, (H_plus x * (K₁_plus x + ((x : ℂ) - ζ)⁻¹) -
        H_minus x * (K₁_minus x + ((x : ℂ) - ζ)⁻¹)) := by
  obtain ⟨M_H, hM_H, hHM⟩ := hH.exists_norm_le
  obtain ⟨M_K, hM_K, hKM⟩ := hK₁.exists_norm_le
  obtain ⟨C_K, R_K, hCK⟩ := hK_decay
  obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall (0 : ℝ)
  set A : ℝ := max R 0 + 1
  have hA : 0 < A := by dsimp [A]; linarith [le_max_right R 0]
  have hEA : E ⊆ Set.Ioo (-A) A := fun t ht ↦ abs_lt.1 <| by
    have htR : |t| ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR ht
    dsimp [A]; linarith [le_max_left R 0]
  set G : ℂ → ℂ := fun w ↦ H w * K₁ w + dslope H ζ w
  have hG_diff : DifferentiableOn ℂ G (Complex.ofReal '' E)ᶜ :=
    (hH.differentiableOn.mul hK₁.differentiableOn).add
      ((Complex.differentiableOn_dslope
        ((isOpen_compl_ofReal hE).mem_nhds (mem_compl_ofReal_im_ne hζ.ne'))).2 hH.differentiableOn)
  have hG_eq : ∀ w ∈ (Complex.ofReal '' E)ᶜ, w ≠ ζ →
      G w = H w * K w - H ζ * (w - ζ)⁻¹ := fun w hw hne ↦ by
    dsimp [G]; rw [hK_eq w hw hne, dslope_of_ne _ hne, slope_def_field]; ring
  have hwHK : Tendsto (fun w : ℂ ↦ w * (H w * K w)) (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    set B : ℝ := max (max R_K 1) (M_H * max C_K 0 / δ + 1)
    have hEc : IsCompact (Complex.ofReal '' E ∪ Metric.closedBall (0 : ℂ) B) :=
      (hE.image Complex.continuous_ofReal).union (isCompact_closedBall 0 B)
    refine mem_cocompact.2 ⟨_, hEc, fun w hw ↦ ?_⟩
    have hwE : w ∈ (Complex.ofReal '' E)ᶜ := fun hm ↦ hw (Or.inl hm)
    have hwB : B < ‖w‖ := by
      have h := Metric.mem_closedBall.not.1 (fun hm ↦ hw (Or.inr hm))
      rw [dist_zero_right] at h; exact not_le.1 h
    have hw_pos : 0 < ‖w‖ := by
      linarith [le_max_right R_K 1, le_max_left (max R_K 1) (M_H * max C_K 0 / δ + 1)]
    have hw_RK : R_K ≤ ‖w‖ := by
      linarith [le_max_left R_K 1, le_max_left (max R_K 1) (M_H * max C_K 0 / δ + 1)]
    have hCK_le : ‖K w‖ ≤ max C_K 0 / ‖w‖ ^ 2 :=
      (hCK w hw_RK).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    change dist (w * (H w * K w)) 0 < δ
    rw [dist_zero_right, norm_mul, norm_mul]
    calc ‖w‖ * (‖H w‖ * ‖K w‖)
        ≤ ‖w‖ * (M_H * (max C_K 0 / ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hHM w hwE) hCK_le (norm_nonneg _) hM_H)
            (norm_nonneg _)
      _ = M_H * max C_K 0 / ‖w‖ := by field_simp [hw_pos.ne']
      _ < δ := by
          rw [div_lt_iff₀ hw_pos]
          have hB2 : M_H * max C_K 0 / δ < ‖w‖ :=
            lt_of_le_of_lt (by linarith [le_max_right (max R_K 1) (M_H * max C_K 0 / δ + 1)]) hwB
          linarith [(div_lt_iff₀ hδ).1 hB2]
  have hw_div_sub : Tendsto (fun w : ℂ ↦ w * (w - ζ)⁻¹) (cocompact ℂ) (𝓝 1) := by
    have hinv : Tendsto (fun w : ℂ ↦ w⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
    have hden : Tendsto (fun w : ℂ ↦ (1 : ℂ) - ζ * w⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul ζ)
    have h1 := hden.inv₀ one_ne_zero; rw [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [((isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).union
        (isCompact_singleton : IsCompact ({ζ} : Set ℂ))).compl_mem_cocompact] with w hw
    have hw0 : w ≠ 0 := fun h ↦ hw (Or.inl h)
    have hwζ : w - ζ ≠ 0 := sub_ne_zero.2 fun h ↦ hw (Or.inr h)
    field_simp [hw0, hwζ]
  have hwG : Tendsto (fun w : ℂ ↦ w * G w) (cocompact ℂ) (𝓝 (-H ζ)) := by
    have h := hwHK.sub (hw_div_sub.const_mul (H ζ))
    rw [mul_one, zero_sub] at h
    refine h.congr' ?_
    filter_upwards [((hE.image Complex.continuous_ofReal).union
        (isCompact_singleton : IsCompact ({ζ} : Set ℂ))).compl_mem_cocompact] with w hw
    rw [hG_eq w (fun hm ↦ hw (Or.inl hm)) (fun hm ↦ hw (Or.inr hm))]; ring
  have hG0 : Tendsto G (cocompact ℂ) (𝓝 0) := by
    have hinv : Tendsto (fun w : ℂ ↦ w⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
    have h := hinv.mul hwG; rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [(isCompact_singleton : IsCompact ({(0 : ℂ)} : Set ℂ)).compl_mem_cocompact]
      with w hw
    rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  set Gp : ℝ → ℂ := fun x ↦ H_plus x * K₁_plus x + (H_plus x - H ζ) / ((x : ℂ) - ζ)
  set Gm : ℝ → ℂ := fun x ↦ H_minus x * K₁_minus x + (H_minus x - H ζ) / ((x : ℂ) - ζ)
  let y₀ : ℕ → ℝ := fun n ↦ min (ζ.im / 2) (1 / ((n : ℝ) + 1))
  have hy₀_pos : ∀ n, 0 < y₀ n := fun _ ↦ lt_min (half_pos hζ) (by positivity)
  have hy₀_lim : Tendsto y₀ atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall hy₀_pos)
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine h1.congr' ?_
    filter_upwards [h1.eventually (gt_mem_nhds (half_pos hζ))] with n hn
    exact (min_eq_right hn.le).symm
  obtain ⟨ns₁, hns₁, hHp_s, hHm_s⟩ :=
    exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hH_bv hy₀_pos hy₀_lim
  obtain ⟨ns₂, hns₂, hKp_s, hKm_s⟩ := exists_seq_ae_tendsto_of_hasL2BoundaryValues hE hK₁_bv
    (fun k ↦ hy₀_pos (ns₁ k)) (hy₀_lim.comp hns₁.tendsto_atTop)
  set ε : ℕ → ℝ := fun k ↦ y₀ (ns₁ (ns₂ k))
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ hy₀_pos _
  have hε_le : ∀ k, ε k ≤ ζ.im / 2 := fun k ↦ min_le_left _ _
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    ((hy₀_lim.comp hns₁.tendsto_atTop).comp hns₂.tendsto_atTop).mono_right nhdsWithin_le_nhds
  have hH_ae_bd := hasL2BoundaryValues_ae_norm_le hE hH_bv hHM
  have hK_ae_bd := hasL2BoundaryValues_ae_norm_le hE hK₁_bv hKM
  have hH_sm : AEStronglyMeasurable H_plus volume ∧ AEStronglyMeasurable H_minus volume := by
    obtain ⟨c, φ, hm, _, hp, hmin⟩ := (hasL2BoundaryValues_def ..).1 hH_bv
    have h1 : AEStronglyMeasurable (fun x ↦ c + (1 / 2 : ℂ) * E.indicator φ x +
        (Complex.I / 2) * hilbertTransform1D (hm.toLp _) x) volume :=
      (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hm.aestronglyMeasurable)).add
        (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _))
    have h2 : AEStronglyMeasurable (fun x ↦ c - (1 / 2 : ℂ) * E.indicator φ x +
        (Complex.I / 2) * hilbertTransform1D (hm.toLp _) x) volume :=
      (aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul hm.aestronglyMeasurable)).add
        (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _))
    exact ⟨h1.congr (hp.mono fun _ h ↦ h.symm), h2.congr (hmin.mono fun _ h ↦ h.symm)⟩
  have hK_sm : AEStronglyMeasurable K₁_plus volume ∧ AEStronglyMeasurable K₁_minus volume := by
    obtain ⟨c, φ, hm, _, hp, hmin⟩ := (hasL2BoundaryValues_def ..).1 hK₁_bv
    have h1 : AEStronglyMeasurable (fun x ↦ c + (1 / 2 : ℂ) * E.indicator φ x +
        (Complex.I / 2) * hilbertTransform1D (hm.toLp _) x) volume :=
      (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hm.aestronglyMeasurable)).add
        (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _))
    have h2 : AEStronglyMeasurable (fun x ↦ c - (1 / 2 : ℂ) * E.indicator φ x +
        (Complex.I / 2) * hilbertTransform1D (hm.toLp _) x) volume :=
      (aestronglyMeasurable_const.sub (aestronglyMeasurable_const.mul hm.aestronglyMeasurable)).add
        (aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _))
    exact ⟨h1.congr (hp.mono fun _ h ↦ h.symm), h2.congr (hmin.mono fun _ h ↦ h.symm)⟩
  set B_G : ℝ := M_H * M_K + 4 * M_H / ζ.im
  have hG_bd_side : ∀ (s : ℝ) (k : ℕ) (x : ℝ), |s| = 1 →
      ‖G ((x : ℂ) + (s * ε k : ℂ) * I)‖ ≤ B_G := fun s k x hs ↦ by
    have hw : (x : ℂ) + (s * ε k : ℂ) * I ∈ (Complex.ofReal '' E)ᶜ :=
      mem_compl_ofReal_im_ne (by
        have hs0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hs; norm_num at hs
        simp [mul_ne_zero hs0 (hε_pos k).ne'])
    have hdist : ζ.im / 2 ≤ ‖(x : ℂ) + (s * ε k : ℂ) * I - ζ‖ := by
      have h1 := Complex.abs_im_le_norm ((x : ℂ) + (s * ε k : ℂ) * I - ζ)
      rw [show ((x : ℂ) + (s * ε k : ℂ) * I - ζ).im = s * ε k - ζ.im by simp] at h1
      have h2 : |s * ε k| ≤ ζ.im / 2 := by
        rw [abs_mul, hs, one_mul, abs_of_pos (hε_pos k)]; exact hε_le k
      have h3 := abs_sub_abs_le_abs_sub ζ.im (s * ε k); rw [abs_sub_comm] at h3
      rw [abs_of_pos hζ] at h3; linarith
    have hne : (x : ℂ) + (s * ε k : ℂ) * I ≠ ζ := fun h0 ↦ by
      rw [h0, sub_self, norm_zero] at hdist; linarith
    dsimp only [G]; rw [dslope_of_ne _ hne, slope_def_field]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul (hHM _ hw) (hKM _ hw) (norm_nonneg _) hM_H
    · rw [norm_div]
      refine (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans
        (add_le_add (hHM _ hw) (hHM ζ (mem_compl_ofReal_im_ne hζ.ne'))))
        (half_pos hζ) hdist).trans_eq ?_
      field_simp [hζ.ne']; ring
  have hGp_ae_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc (-A) A)), ‖Gp x‖ ≤ B_G := by
    filter_upwards [hH_ae_bd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
      hK_ae_bd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)] with x hxh hxk
    dsimp only [Gp]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hxh.1 hxk.1 (norm_nonneg _) hM_H
    · rw [norm_div]
      have hxz : ζ.im ≤ ‖(x : ℂ) - ζ‖ := by
        simpa [Complex.sub_im, abs_of_pos hζ] using Complex.abs_im_le_norm ((x : ℂ) - ζ)
      refine (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans
        (add_le_add hxh.1 (hHM ζ (mem_compl_ofReal_im_ne hζ.ne')))) hζ hxz).trans ?_
      gcongr; linarith
  have hGm_ae_bd : ∀ᵐ x ∂(volume.restrict (Set.Icc (-A) A)), ‖Gm x‖ ≤ B_G := by
    filter_upwards [hH_ae_bd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
      hK_ae_bd.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)] with x hxh hxk
    dsimp only [Gm]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul hxh.2 hxk.2 (norm_nonneg _) hM_H
    · rw [norm_div]
      have hxz : ζ.im ≤ ‖(x : ℂ) - ζ‖ := by
        simpa [Complex.sub_im, abs_of_pos hζ] using Complex.abs_im_le_norm ((x : ℂ) - ζ)
      refine (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans
        (add_le_add hxh.2 (hHM ζ (mem_compl_ofReal_im_ne hζ.ne')))) hζ hxz).trans ?_
      gcongr; linarith
  have hGp_int : IntegrableOn Gp (Set.Icc (-A) A) volume := by
    have hmeas : AEStronglyMeasurable Gp volume :=
      (hH_sm.1.mul hK_sm.1).add (((hH_sm.1.sub aestronglyMeasurable_const).mul
        (Complex.continuous_ofReal.measurable.sub measurable_const).inv.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
    exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) :
        IntegrableOn (fun _ : ℝ ↦ B_G) (Set.Icc (-A) A) volume).mono' hmeas.restrict hGp_ae_bd
  have hGm_int : IntegrableOn Gm (Set.Icc (-A) A) volume := by
    have hmeas : AEStronglyMeasurable Gm volume :=
      (hH_sm.2.mul hK_sm.2).add (((hH_sm.2.sub aestronglyMeasurable_const).mul
        (Complex.continuous_ofReal.measurable.sub measurable_const).inv.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
    exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) :
        IntegrableOn (fun _ : ℝ ↦ B_G) (Set.Icc (-A) A) volume).mono' hmeas.restrict hGm_ae_bd
  have hL1_side : ∀ (s : ℝ) (hs : |s| = 1) (Gs : ℝ → ℂ),
      IntegrableOn Gs (Set.Icc (-A) A) volume →
      (∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (-A) A)), ‖Gs x‖ ≤ B_G) →
      (∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (-A) A)),
        Tendsto (fun k ↦ G ((x : ℂ) + (s * ε k : ℂ) * I)) atTop (𝓝 (Gs x))) →
      Tendsto (fun k ↦ ∫ x in Set.Icc (-A) A,
        ‖G ((x : ℂ) + (s * ε k : ℂ) * I) - Gs x‖) atTop (𝓝 0) := fun s hs Gs hGs_int hGs_bd hlim ↦
    by
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; norm_num at hs
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Icc (-A) A)) (fun _ ↦ 2 * B_G)
      (fun k ↦ by
        have hc : ContinuousOn (fun x : ℝ ↦ G ((x : ℂ) + (s * ε k : ℂ) * I)) (Set.Icc (-A) A) :=
          hG_diff.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
            fun _ _ ↦ mem_compl_ofReal_im_ne (by simp [mul_ne_zero hs0 (hε_pos k).ne'])
        exact ((hc.aestronglyMeasurable measurableSet_Icc).sub hGs_int.aestronglyMeasurable).norm)
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (fun k ↦ by
        filter_upwards [hGs_bd] with x hx
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (by linarith [hG_bd_side s k x hs]))
      (by filter_upwards [hlim] with x hx; simpa using (hx.sub_const (Gs x)).norm)
    simpa using h
  have hG_rep : ∀ w ∈ (Complex.ofReal '' E)ᶜ, G w = cauchyE E (fun x ↦ Gp x - Gm x) w := by
    refine eq_cauchyE_of_tendsto_L1_seq hE hA hEA hG_diff hG0 hGp_int hGm_int ?_
      hε_pos hε_lim ?_ ?_
    · filter_upwards [(hasL2BoundaryValues_ae_eq_compl hE hH_bv).filter_mono
          (MeasureTheory.ae_mono (Measure.restrict_mono (s := Set.Icc (-A) A \ E) (s' := Eᶜ)
            (fun _ hx ↦ hx.2) le_rfl)),
        (hasL2BoundaryValues_ae_eq_compl hE hK₁_bv).filter_mono
          (MeasureTheory.ae_mono (Measure.restrict_mono (s := Set.Icc (-A) A \ E) (s' := Eᶜ)
            (fun _ hx ↦ hx.2) le_rfl))]
        with x hh hk
      simp [Gp, Gm, hh, hk]
    · have h := hL1_side 1 (by norm_num) Gp hGp_int hGp_ae_bd (by
        filter_upwards [hHp_s.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
          hKp_s.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)] with x hxh hxk
        have harg : Tendsto (fun k : ℕ ↦ ((x : ℂ) + (ε k : ℂ) * I) - ζ)
            atTop (𝓝 ((x : ℂ) - ζ)) := by
          have h1 : Tendsto (fun k : ℕ ↦ (ε k : ℂ) * I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).mul_const I
          simpa using (tendsto_const_nhds.add h1).sub_const ζ
        have hne_lim : (x : ℂ) - ζ ≠ 0 := fun h0 ↦ hζ.ne' (by simpa using congrArg Complex.im h0)
        have hlim := ((hxh.comp hns₂.tendsto_atTop).mul hxk).add
          (((hxh.comp hns₂.tendsto_atTop).sub_const (H ζ)).div harg hne_lim)
        refine hlim.congr fun k ↦ ?_
        have hne_k : (x : ℂ) + (ε k : ℂ) * I ≠ ζ := fun h0 ↦ by
          have him := congrArg Complex.im h0; simp at him; linarith [hε_le k]
        simp only [G, Pi.div_apply, Complex.ofReal_one, one_mul, dslope_of_ne _ hne_k,
          slope_def_field, Function.comp_apply, ε])
      simpa using h
    · have h := hL1_side (-1) (by norm_num) Gm hGm_int hGm_ae_bd (by
        filter_upwards [hHm_s.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self),
          hKm_s.filter_mono (MeasureTheory.ae_mono Measure.restrict_le_self)] with x hxh hxk
        have harg : Tendsto (fun k : ℕ ↦ ((x : ℂ) - (ε k : ℂ) * I) - ζ)
            atTop (𝓝 ((x : ℂ) - ζ)) := by
          have h1 : Tendsto (fun k : ℕ ↦ (ε k : ℂ) * I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim).mul_const I
          simpa using (tendsto_const_nhds.sub h1).sub_const ζ
        have hne_lim : (x : ℂ) - ζ ≠ 0 := fun h0 ↦ hζ.ne' (by simpa using congrArg Complex.im h0)
        have hlim := ((hxh.comp hns₂.tendsto_atTop).mul hxk).add
          (((hxh.comp hns₂.tendsto_atTop).sub_const (H ζ)).div harg hne_lim)
        refine hlim.congr fun k ↦ ?_
        have harg_eq : (x : ℂ) + ((-1 : ℝ) * ε k : ℂ) * I = (x : ℂ) - (ε k : ℂ) * I := by
          push_cast; ring
        have hne_k : (x : ℂ) - (ε k : ℂ) * I ≠ ζ := fun h0 ↦ by
          have him := congrArg Complex.im h0; simp at him; linarith [hε_pos k]
        simp only [G, Pi.div_apply, harg_eq, dslope_of_ne _ hne_k, slope_def_field,
          Function.comp_apply, ε])
      refine h.congr fun k ↦ integral_congr_ae (.of_forall fun x ↦ ?_)
      have harg_eq : (x : ℂ) + ((-1 : ℝ) * ε k : ℂ) * I = (x : ℂ) - (ε k : ℂ) * I := by
        push_cast; ring
      rw [harg_eq]
  have hdiff_intE : IntegrableOn (fun x ↦ Gp x - Gm x) E volume :=
    (hGp_int.sub hGm_int).mono_set (hEA.trans Set.Ioo_subset_Icc_self)
  have hR_lim : Tendsto (fun w : ℂ ↦ w * G w) (cocompact ℂ)
      (𝓝 (-(1 / (2 * Real.pi * Complex.I)) * ∫ x in E, (Gp x - Gm x))) := by
    refine (tendsto_mul_cauchyE_cocompact hE hdiff_intE).congr' ?_
    filter_upwards [(hE.image Complex.continuous_ofReal).compl_mem_cocompact] with w hw
    rw [hG_rep w hw]
  have hEq := tendsto_nhds_unique hwG hR_lim
  have hcancel : ∫ x in E, (Gp x - Gm x) =
      ∫ x in E, (H_plus x * (K₁_plus x + ((x : ℂ) - ζ)⁻¹) -
        H_minus x * (K₁_minus x + ((x : ℂ) - ζ)⁻¹)) :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp [Gp, Gm]; ring)
  rw [hcancel] at hEq
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  calc 2 * Real.pi * Complex.I * H ζ
      = -(2 * Real.pi * Complex.I) * (-H ζ) := by ring
    _ = -(2 * Real.pi * Complex.I) * (-(1 / (2 * Real.pi * Complex.I)) *
          ∫ x in E, (H_plus x * (K₁_plus x + ((x : ℂ) - ζ)⁻¹) -
            H_minus x * (K₁_minus x + ((x : ℂ) - ζ)⁻¹))) := by rw [hEq]
    _ = ∫ x in E, (H_plus x * (K₁_plus x + ((x : ℂ) - ζ)⁻¹) -
          H_minus x * (K₁_minus x + ((x : ℂ) - ζ)⁻¹)) := by field_simp [h2pi_ne]

end

end Complex.Denjoy
