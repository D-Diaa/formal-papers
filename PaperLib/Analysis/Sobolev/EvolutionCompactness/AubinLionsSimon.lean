module

public import PaperLib.Analysis.Bochner.EvolutionSobolev.WeakTimeDerivative
public import PaperLib.Analysis.Sobolev.AubinLions
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

import PaperLib.Analysis.BochnerCompactness.IntervalEquicontinuity
import PaperLib.Analysis.BochnerCompactness.KolmogorovRiesz
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Ehrling's Lemma, Simon's Compactness Theorems, and the Aubin--Lions Lemma

For a Banach triple `X ⋐ B ↪ Y` consisting of a compact linear operator `i : X →L[ℝ] B` and an
injective continuous linear operator `j : B →L[ℝ] Y`, this module establishes the full
Aubin--Lions--Simon compactness hierarchy on a finite time interval `(a, b) ⊂ ℝ` under standard
Lean axioms:

1. **Ehrling / J.-L. Lions interpolative inequality**: pointwise (`ehrling_interpolative_ineq`)
   and integrated `L^p` (`ehrling_interpolative_ineq_eLpNorm`) for all `1 ≤ p ≤ ∞`.
2. **Time-shift equicontinuity (`IsShiftEquicontinuousOn`)**: uniform `L^p` translation modulus on
   `(a, b - h)` as `h → 0⁺`.
3. **Jacques Simon's (1987) optimal compactness theorems**:
   - `simon_lp_compactness_of_shift_tight`: relative compactness in `L^p((a, b); B)` (`1 ≤ p < ∞`)
     via Ehrling's inequality, interval zero-extension equicontinuity, and Kolmogorov--Riesz.
   - `simon_continuous_compactness_of_shift_tight`: existence and relative compactness in
     `C([a, b], B)` for `p = ∞` via affine Steklov averaging and Arzelà--Ascoli.
4. **Classical Aubin--Lions lemmas**:
   - `aubin_lions_w1p_lq_compact`: compactness in `L^p((a, b); B)` for `1 ≤ p < ∞`, `1 ≤ q ≤ ∞`.
   - `aubin_lions_linfty_lq_compact`: compactness in `C([a, b], B)` for `p = ∞`, `1 < q ≤ ∞`.
5. **Non-vacuity and sharpness witnesses**:
   - `exists_nontrivial_aubin_lions_l2_witness`: concrete infinite-dimensional witness on
     `L^2(ℝ)` with a nontrivial compact orthogonal projection and nonzero weak time derivative.
   - `not_isCompact_closure_shift_tight_id_L2`: sharpness counterexample showing compactness of
     `i : X →L[ℝ] B` cannot be dropped even for zero-derivative families on `L^2(ℝ)`.

## Main declarations

- `Analysis.EvolutionCompactness.ehrling_interpolative_ineq`
- `Analysis.EvolutionCompactness.ehrling_interpolative_ineq_eLpNorm`
- `Analysis.EvolutionCompactness.IsShiftEquicontinuousOn`
- `Analysis.EvolutionCompactness.simon_lp_compactness_of_shift_tight`
- `Analysis.EvolutionCompactness.simon_continuous_compactness_of_shift_tight`
- `Analysis.EvolutionCompactness.aubin_lions_w1p_lq_compact`
- `Analysis.EvolutionCompactness.aubin_lions_linfty_lq_compact`
- `Analysis.EvolutionCompactness.exists_nontrivial_aubin_lions_l2_witness`
- `Analysis.EvolutionCompactness.not_isCompact_closure_shift_tight_id_L2`
-/

public section

namespace Analysis.EvolutionCompactness

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ## Section 1: Ehrling / J.-L. Lions Interpolative Inequality -/

section Ehrling

variable {X B Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma eLpNorm_comp_le_of_pointwise
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {i : X →L[ℝ] B} {j : B →L[ℝ] Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ε C : ℝ} (hε : 0 ≤ ε) (hC0 : 0 ≤ C)
    (hC : ∀ x : X, ‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖)
    {f : α → X} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun t ↦ i (f t)) p μ ≤
      ENNReal.ofReal ε * eLpNorm f p μ +
        ENNReal.ofReal C * eLpNorm (fun t ↦ j (i (f t))) p μ := by
  have hji : AEStronglyMeasurable (fun t ↦ j (i (f t))) μ :=
    (j.continuous.comp i.continuous).comp_aestronglyMeasurable hf
  calc eLpNorm (fun t ↦ i (f t)) p μ
      ≤ eLpNorm (fun t ↦ ε * ‖f t‖ + C * ‖j (i (f t))‖) p μ :=
        eLpNorm_mono_real (i.continuous.comp_aestronglyMeasurable hf) fun t ↦ hC (f t)
    _ ≤ eLpNorm (ε • fun t ↦ ‖f t‖) p μ + eLpNorm (C • fun t ↦ ‖j (i (f t))‖) p μ :=
        eLpNorm_add_le Fact.out
    _ = ENNReal.ofReal ε * eLpNorm f p μ +
          ENNReal.ofReal C * eLpNorm (fun t ↦ j (i (f t))) p μ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hε, eLpNorm_norm f hf,
          eLpNorm_const_smul, Real.eNorm_eq_ofReal hC0, eLpNorm_norm _ hji]

/-- **Ehrling / J.-L. Lions interpolative inequality.** If `i : X →L[ℝ] B` is a compact linear
operator and `j : B →L[ℝ] Y` is an injective continuous linear operator, then for every `ε > 0`
there exists `C ≥ 0` such that `‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖` for all `x : X`. -/
theorem ehrling_interpolative_ineq
    {i : X →L[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖ :=
  hi.exists_norm_le_mul_norm_add_mul_norm (i := i.toLinearMap) hj hε

/-- **Integrated `L^p` Ehrling inequality (`1 ≤ p ≤ ∞`).** On any measure space `(α, μ)`, if
`i : X →L[ℝ] B` is compact and `j : B →L[ℝ] Y` is injective, then for every `ε > 0` there exists
`C ≥ 0` such that every `μ`-a.e. strongly measurable `f : α → X` satisfies
`eLpNorm (i ∘ f) p μ ≤ ofReal ε * eLpNorm f p μ + ofReal C * eLpNorm (j ∘ i ∘ f) p μ`. -/
theorem ehrling_interpolative_ineq_eLpNorm
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {i : X →L[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : α → X, AEStronglyMeasurable f μ →
      eLpNorm (fun t ↦ i (f t)) p μ ≤
        ENNReal.ofReal ε * eLpNorm f p μ +
          ENNReal.ofReal C * eLpNorm (fun t ↦ j (i (f t))) p μ := by
  obtain ⟨C, hC0, hC⟩ := ehrling_interpolative_ineq hi hj hε
  exact ⟨C, hC0, fun _ hf ↦ eLpNorm_comp_le_of_pointwise hε.le hC0 hC hf⟩

end Ehrling

/-! ## Section 2: Shift Equicontinuity Predicate -/

section ShiftEquicontinuity

/-- Uniform `L^p` time-shift equicontinuity on `(a, b)`: as `h → 0⁺`, the `L^p((a, b - h); Y)`
norm of `t ↦ g (t + h) - g t` tends to `0` uniformly over `g ∈ G`. -/
def IsShiftEquicontinuousOn (a b : ℝ) (p : ℝ≥0∞) {Y : Type*} [NormedAddCommGroup Y]
    (G : Set (ℝ → Y)) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ g ∈ G,
    eLpNorm (fun t ↦ g (t + h) - g t) p (volume.restrict (Ioo a (b - h))) < ENNReal.ofReal ε

/-- Definitional unfolding of `IsShiftEquicontinuousOn`. -/
theorem isShiftEquicontinuousOn_def (a b : ℝ) (p : ℝ≥0∞) {Y : Type*} [NormedAddCommGroup Y]
    (G : Set (ℝ → Y)) :
    IsShiftEquicontinuousOn a b p G ↔
      ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ g ∈ G,
        eLpNorm (fun t ↦ g (t + h) - g t) p (volume.restrict (Ioo a (b - h))) <
          ENNReal.ofReal ε :=
  Iff.rfl

/-- The empty family is shift-equicontinuous on every interval. -/
@[simp]
theorem isShiftEquicontinuousOn_empty (a b : ℝ) (p : ℝ≥0∞) {Y : Type*} [NormedAddCommGroup Y] :
    IsShiftEquicontinuousOn a b p (∅ : Set (ℝ → Y)) :=
  fun _ _ ↦ ⟨1, one_pos, fun _ _ _ hg ↦ hg.elim⟩

/-- Shift equicontinuity is monotone with respect to subsets. -/
theorem IsShiftEquicontinuousOn.subset {a b : ℝ} {p : ℝ≥0∞} {Y : Type*} [NormedAddCommGroup Y]
    {G₁ G₂ : Set (ℝ → Y)} (hG₂ : IsShiftEquicontinuousOn a b p G₂) (hsub : G₁ ⊆ G₂) :
    IsShiftEquicontinuousOn a b p G₁ := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := hG₂ ε hε
  exact ⟨δ, hδ, fun r hr g hg ↦ h r hr g (hsub hg)⟩

/-- Shift equicontinuity is closed under binary unions. -/
theorem IsShiftEquicontinuousOn.union {a b : ℝ} {p : ℝ≥0∞} {Y : Type*} [NormedAddCommGroup Y]
    {G₁ G₂ : Set (ℝ → Y)} (hG₁ : IsShiftEquicontinuousOn a b p G₁)
    (hG₂ : IsShiftEquicontinuousOn a b p G₂) :
    IsShiftEquicontinuousOn a b p (G₁ ∪ G₂) := fun ε hε ↦ by
  obtain ⟨δ₁, hδ₁, h₁⟩ := hG₁ ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := hG₂ ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h hh g hg ↦ ?_⟩
  rcases hg with hg | hg
  · exact h₁ h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_left _ _)⟩ g hg
  · exact h₂ h ⟨hh.1, lt_of_lt_of_le hh.2 (min_le_right _ _)⟩ g hg

end ShiftEquicontinuity

/-! ## Section 3: Private Translation, Hölder, Ehrling-Shift, and Steklov Helpers -/

section PrivateHelpers

private lemma measurePreserving_add_Ioo (c d s : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t + s)
      (volume.restrict (Ioo (c - s) (d - s))) (volume.restrict (Ioo c d)) := by
  have hpre : (fun t : ℝ ↦ t + s) ⁻¹' Ioo c d = Ioo (c - s) (d - s) := by
    ext t; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hpre]
  exact (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage measurableSet_Ioo

private lemma measurePreserving_add_right_Ioo (a b h : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t + h)
      (volume.restrict (Ioo a (b - h))) (volume.restrict (Ioo (a + h) b)) := by
  simpa [add_sub_cancel_right] using measurePreserving_add_Ioo (a + h) b h

private lemma measurePreserving_add_const_Ioo (a b : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + a)
      (volume.restrict (Ioo 0 (b - a))) (volume.restrict (Ioo a b)) := by
  simpa [sub_self] using measurePreserving_add_Ioo a b a

private lemma measurePreserving_sub_const_Ioo (a b : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ t - a)
      (volume.restrict (Ioo a b)) (volume.restrict (Ioo 0 (b - a))) := by
  simpa [sub_eq_add_neg, add_comm] using measurePreserving_add_Ioo 0 (b - a) (-a)

private lemma aestronglyMeasurable_shift_sub {E : Type*} [NormedAddCommGroup E]
    {a b h : ℝ} (hh : 0 < h) {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable (fun t ↦ f (t + h) - f t) (volume.restrict (Ioo a (b - h))) := by
  have h1 : AEStronglyMeasurable f (volume.restrict (Ioo (a + h) b)) :=
    hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo (by linarith) le_rfl) le_rfl)
  have h2 : AEStronglyMeasurable f (volume.restrict (Ioo a (b - h))) :=
    hf.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (by linarith)) le_rfl)
  exact (h1.comp_measurePreserving (measurePreserving_add_right_Ioo a b h)).sub h2

private lemma ae_shift_sub_congr {E : Type*} [Sub E] {a b h : ℝ} (hh : 0 < h) {f g : ℝ → E}
    (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) :
    (fun t ↦ f (t + h) - f t) =ᵐ[volume.restrict (Ioo a (b - h))] fun t ↦ g (t + h) - g t := by
  filter_upwards
    [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (by linarith)) le_rfl) hfg,
      (measurePreserving_add_right_Ioo a b h).quasiMeasurePreserving.ae
        (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (by linarith) le_rfl) le_rfl) hfg)]
    with t ht1 ht2
  rw [ht1, ht2]

private lemma eLpNorm_one_le_of_memLp {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) {q : ℝ≥0∞} [Fact (1 ≤ q)] {f : ℝ → E}
    (hf : MemLp f q (volume.restrict (Ioo a b))) :
    eLpNorm f 1 (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((b - a) ^ (1 - q.toReal⁻¹) *
        (eLpNorm f q (volume.restrict (Ioo a b))).toReal) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  calc eLpNorm f 1 (volume.restrict (Ioo a b))
      ≤ eLpNorm f q (volume.restrict (Ioo a b)) *
          ((volume.restrict (Ioo a b)) univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : (1 : ℝ≥0∞) ≤ q) hf.aestronglyMeasurable
    _ = ENNReal.ofReal (eLpNorm f q (volume.restrict (Ioo a b))).toReal *
          ENNReal.ofReal ((b - a) ^ (1 - q.toReal⁻¹)) := by
        rw [ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
        simp only [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_one, one_div,
          inv_one, ← ENNReal.ofReal_rpow_of_pos hba]
    _ = ENNReal.ofReal ((b - a) ^ (1 - q.toReal⁻¹) *
          (eLpNorm f q (volume.restrict (Ioo a b))).toReal) := by
        rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]

private lemma norm_inv_smul_setIntegral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set ℝ} [IsFiniteMeasure (volume.restrict I)] {h C : ℝ} (hh : 0 < h)
    (hvol : volume.real I = h) {g : ℝ → E} (hg : IntegrableOn g I volume)
    (hae : ∀ᵐ x ∂volume.restrict I, ‖g x‖ ≤ C) :
    ‖h⁻¹ • ∫ x in I, g x ∂volume‖ ≤ C := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  have h1 : ‖∫ x in I, g x ∂volume‖ ≤ C * h :=
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae hg.norm (integrable_const _) hae).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, hvol, mul_comm])
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hh.le)).trans_eq (by field_simp [hh.ne'])

private lemma eLpNorm_shift_sub_le_two_mul {X : Type*} [NormedAddCommGroup X]
    {a b h : ℝ} (hh : 0 < h) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp X p (volume.restrict (Ioo a b))) :
    eLpNorm (fun t ↦ u (t + h) - u t) p (volume.restrict (Ioo a (b - h))) ≤
      2 * eLpNorm u p (volume.restrict (Ioo a b)) := by
  have hsub2 : Ioo (a + h) b ⊆ Ioo a b := fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hleft : eLpNorm (fun t ↦ u (t + h)) p (volume.restrict (Ioo a (b - h))) ≤
      eLpNorm u p (volume.restrict (Ioo a b)) := by
    rw [show (fun t ↦ u (t + h)) = u ∘ (fun t ↦ t + h) from rfl,
      eLpNorm_comp_measurePreserving
        ((Lp.aestronglyMeasurable u).mono_measure (Measure.restrict_mono hsub2 le_rfl))
        (measurePreserving_add_right_Ioo a b h)]
    exact eLpNorm_mono_measure u (Measure.restrict_mono hsub2 le_rfl)
  calc eLpNorm (fun t ↦ u (t + h) - u t) p (volume.restrict (Ioo a (b - h)))
      ≤ eLpNorm (fun t ↦ u (t + h)) p (volume.restrict (Ioo a (b - h))) +
          eLpNorm u p (volume.restrict (Ioo a (b - h))) := eLpNorm_sub_le Fact.out
    _ ≤ eLpNorm u p (volume.restrict (Ioo a b)) + eLpNorm u p (volume.restrict (Ioo a b)) :=
        add_le_add hleft (eLpNorm_mono_measure u
          (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (by linarith)) le_rfl))
    _ = 2 * eLpNorm u p (volume.restrict (Ioo a b)) := (two_mul _).symm

/-- Ehrling upgrade from `Y`-shift equicontinuity + `L^p(X)` boundedness to `B`-shift
equicontinuity, valid for all `1 ≤ p ≤ ∞`. -/
private lemma shift_equicontinuous_in_B_of_Y
    {X B Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {i : X →L[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j)
    {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Set (Lp X p (volume.restrict (Ioo a b)))}
    (hF_bdd : Bornology.IsBounded F)
    (hF_shift : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ u ∈ F,
      eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) p
        (volume.restrict (Ioo a (b - h))) < ENNReal.ofReal ε) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ u ∈ F,
      eLpNorm (fun t ↦ i (u (t + h)) - i (u t)) p
        (volume.restrict (Ioo a (b - h))) < ENNReal.ofReal ε := by
  obtain ⟨M, hM⟩ := hF_bdd.subset_closedBall 0
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by positivity
  have hM'_bound : ∀ u ∈ F, eLpNorm u p (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal M' := by
    intro u hu
    have hnorm : ‖u‖ ≤ M' :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hu : ‖u‖ ≤ M).trans
        ((le_max_left M 0).trans (by linarith))
    rw [Lp.norm_def] at hnorm
    rw [← ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hnorm
  intro ε hε
  let η : ℝ := ε / (4 * M')
  obtain ⟨C, hC0, hC⟩ := ehrling_interpolative_ineq hi hj (by positivity : 0 < η)
  obtain ⟨δ, hδ, hshift⟩ := hF_shift (ε / (2 * (C + 1))) (by positivity)
  refine ⟨δ, hδ, fun h hh u hu ↦ ?_⟩
  have hehr := eLpNorm_comp_le_of_pointwise (p := p) (by positivity) hC0 hC
    (aestronglyMeasurable_shift_sub hh.1 (Lp.aestronglyMeasurable u))
  simp only [map_sub] at hehr
  have hterm1 : ENNReal.ofReal η *
      eLpNorm (fun t ↦ u (t + h) - u t) p (volume.restrict (Ioo a (b - h))) ≤
      ENNReal.ofReal (ε / 2) := by
    calc ENNReal.ofReal η *
            eLpNorm (fun t ↦ u (t + h) - u t) p (volume.restrict (Ioo a (b - h)))
        ≤ ENNReal.ofReal η * (2 * ENNReal.ofReal M') := by
          gcongr
          exact (eLpNorm_shift_sub_le_two_mul hh.1 u).trans (by gcongr; exact hM'_bound u hu)
      _ = ENNReal.ofReal (η * (2 * M')) := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (ε / 2) := by congr 1; simp only [η]; field_simp; ring
  have hterm2 : ENNReal.ofReal C *
      eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) p (volume.restrict (Ioo a (b - h))) <
      ENNReal.ofReal (ε / 2) := by
    rcases eq_or_lt_of_le hC0 with rfl | hCpos
    · simp [ENNReal.ofReal_pos.mpr (half_pos hε)]
    · calc ENNReal.ofReal C *
              eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) p
                (volume.restrict (Ioo a (b - h)))
          < ENNReal.ofReal C * ENNReal.ofReal (ε / (2 * (C + 1))) :=
            ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hCpos).ne'
              ENNReal.ofReal_ne_top (hshift h hh u hu)
        _ = ENNReal.ofReal (C * (ε / (2 * (C + 1)))) := (ENNReal.ofReal_mul hC0).symm
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal <| by
            have hC1 : 0 < C + 1 := by linarith
            rw [show C * (ε / (2 * (C + 1))) = (C / (C + 1)) * (ε / 2) by field_simp]
            nlinarith [(div_le_one hC1).mpr (by linarith : C ≤ C + 1)]
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact lt_of_le_of_lt hehr (hsum ▸ ENNReal.add_lt_add_of_le_of_lt
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hterm1) hterm1 hterm2)

/-- For `f` a.e. strongly measurable on `(a, b)` with uniform `L^∞` shift bound `≤ ε` for all
`h ∈ (0, δ)`, we have `‖f x - f y‖ ≤ ε` for a.e. `(x, y) ∈ (a, b) × (a, b)` with `|x - y| < δ`.
-/
private lemma ae_prod_norm_sub_le_of_essSup_shift {B : Type*} [NormedAddCommGroup B]
    {a b δ ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → B}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hshift : ∀ h ∈ Ioo 0 δ,
      eLpNorm (fun t ↦ f (t + h) - f t) ⊤ (volume.restrict (Ioo a (b - h))) ≤
        ENNReal.ofReal ε) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)),
      |p.1 - p.2| < δ → ‖f p.1 - f p.2‖ ≤ ε := by
  let f₀ : ℝ → B := hf.mk f
  have hf₀_ae : f =ᵐ[volume.restrict (Ioo a b)] f₀ := hf.ae_eq_mk
  let E : Set (ℝ × ℝ) :=
    {p | p.1 ∈ Ioo a b ∧ p.2 ∈ Ioo a b ∧ p.2 < p.1 ∧ p.1 - p.2 < δ ∧ ε < ‖f₀ p.1 - f₀ p.2‖}
  have hE_meas : MeasurableSet E :=
    (measurableSet_Ioo.preimage measurable_fst).inter <|
      (measurableSet_Ioo.preimage measurable_snd).inter <|
        (measurableSet_lt measurable_snd measurable_fst).inter <|
          (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const).inter <|
            measurableSet_lt measurable_const
              ((hf.stronglyMeasurable_mk.comp_measurable measurable_fst).sub
                (hf.stronglyMeasurable_mk.comp_measurable measurable_snd)).norm.measurable
  have hbad_half : ∀ᵐ p : ℝ × ℝ ∂(volume : Measure ℝ).prod (volume : Measure ℝ), p ∉ E := by
    rw [ae_iff, show {p : ℝ × ℝ | ¬ p ∉ E} = E by ext p; simp]
    have hind_meas : Measurable (E.indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
      measurable_const.indicator hE_meas
    have hcomp_meas :
        Measurable (fun p : ℝ × ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1 + p.2, p.1)) :=
      hind_meas.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)
    have hzero : ∫⁻ p : ℝ × ℝ, E.indicator 1 p ∂((volume : Measure ℝ).prod volume) = 0 := by
      rw [lintegral_prod_symm _ hind_meas.aemeasurable]
      simp_rw [fun y : ℝ ↦ (by simpa [add_comm] using (lintegral_add_left_eq_self
        (fun h : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (h, y)) y).symm :
        ∫⁻ x : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂volume =
          ∫⁻ h : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y + h, y) ∂volume)]
      rw [← lintegral_prod (fun p : ℝ × ℝ ↦ E.indicator 1 (p.1 + p.2, p.1)) hcomp_meas.aemeasurable,
        lintegral_prod_symm _ hcomp_meas.aemeasurable]
      refine (lintegral_eq_zero_iff (by fun_prop)).mpr (Eventually.of_forall fun h ↦ ?_)
      dsimp only [Pi.zero_apply]
      by_cases hh : h ∈ Ioo 0 δ
      · have hae_all : ∀ᵐ y ∂volume.restrict (Ioo a (b - h)), ‖f₀ (y + h) - f₀ y‖ ≤ ε := by
          filter_upwards [ae_shift_sub_congr hh.1 hf₀_ae,
            ae_le_eLpNormEssSup (f := fun t ↦ f (t + h) - f t)
              (μ := volume.restrict (Ioo a (b - h)))] with y h1 hy
          have hle : ‖f (y + h) - f y‖ₑ ≤ ENNReal.ofReal ε :=
            hy.trans
              ((eLpNorm_exponent_top (aestronglyMeasurable_shift_sub hh.1 hf)).symm.trans_le
                (hshift h hh))
          rw [← h1]; rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε] at hle
        rw [ae_restrict_iff' measurableSet_Ioo] at hae_all
        refine (lintegral_eq_zero_iff (by fun_prop)).mpr (hae_all.mono fun y hy ↦ ?_)
        dsimp only [Pi.zero_apply]
        apply indicator_of_notMem
        rintro ⟨hyh, hyab, _, _, hgt⟩
        exact not_le_of_gt hgt (hy ⟨hyab.1, by linarith [hyh.2]⟩)
      · refine (lintegral_eq_zero_iff (by fun_prop)).mpr (Eventually.of_forall fun _ ↦ ?_)
        dsimp only [Pi.zero_apply]
        apply indicator_of_notMem
        rintro ⟨_, _, hlt, hltδ, _⟩
        exact hh ⟨by linarith, by linarith⟩
    simpa [lintegral_indicator hE_meas] using hzero
  have hprod_ae := (Measure.quasiMeasurePreserving_fst.ae hf₀_ae).and
    (Measure.quasiMeasurePreserving_snd.ae hf₀_ae)
  rw [Measure.prod_restrict] at hprod_ae ⊢
  filter_upwards [hprod_ae, ae_restrict_of_ae hbad_half,
    ae_restrict_of_ae (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hbad_half),
    ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
      with ⟨x, y⟩ ⟨hp1, hp2⟩ h1 h2 ⟨ha1, ha2⟩ hlt
  dsimp only [Prod.swap] at hp1 hp2 h1 h2 ha1 ha2 hlt ⊢
  rw [hp1, hp2]
  by_contra hgt; push Not at hgt
  rcases lt_trichotomy x y with hlt12 | rfl | hgt12
  · exact h2 ⟨ha2, ha1, hlt12, by rw [abs_lt] at hlt; linarith, by rwa [norm_sub_rev]⟩
  · rw [sub_self, norm_zero] at hgt; linarith
  · exact h1 ⟨ha1, ha2, hgt12, by rw [abs_lt] at hlt; linarith, hgt⟩

/-- Affine-shifted Steklov average on `[a, b]` with window width `h ∈ (0, b - a)`. -/
private noncomputable def affineSteklov {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (a b h : ℝ) (f : ℝ → B) (t : ℝ) : B :=
  h⁻¹ • ∫ r in (a + (1 - h / (b - a)) * (t - a))..(a + (1 - h / (b - a)) * (t - a) + h), f r

private lemma affineSteklov_endpoints {a b h t : ℝ} (hab : a < b) (hh0 : 0 < h) (hhb : h < b - a)
    (ht : t ∈ Icc a b) :
    let α := a + (1 - h / (b - a)) * (t - a)
    a ≤ α ∧ α ≤ t ∧ t ≤ α + h ∧ α + h ≤ b := by
  dsimp only
  have hba : 0 < b - a := sub_pos.mpr hab
  have hq0 : 0 ≤ h / (b - a) := div_nonneg hh0.le hba.le
  have hq1 : h / (b - a) ≤ 1 := (div_le_one hba).mpr hhb.le
  have ht2 : t - a ≤ b - a := sub_le_sub_right ht.2 a
  have hprod : (h / (b - a)) * (t - a) ≤ h :=
    (mul_le_mul_of_nonneg_left ht2 hq0).trans_eq (div_mul_cancel₀ h hba.ne')
  have hprod2 : (1 - h / (b - a)) * (t - a) ≤ b - a - h :=
    (mul_le_mul_of_nonneg_left ht2 (by linarith)).trans_eq (by field_simp [hba.ne'])
  exact ⟨by nlinarith [sub_nonneg.mpr ht.1], by nlinarith [sub_nonneg.mpr ht.1],
    by nlinarith, by linarith⟩

private lemma continuousOn_affineSteklov {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a b h : ℝ} (hab : a < b) (hh0 : 0 < h) (hhb : h < b - a) {f : ℝ → B}
    (hf : IntegrableOn f (Ioo a b) volume) :
    ContinuousOn (affineSteklov a b h f) (Icc a b) := by
  have hf_Icc : IntegrableOn f (Icc a b) volume := hf.congr_set_ae Ioo_ae_eq_Icc.symm
  have hprim : ContinuousOn (fun y : ℝ ↦ ∫ r in a..y, f r) (Icc a b) :=
    uIcc_of_le hab.le ▸
      intervalIntegral.continuousOn_primitive_interval (by rwa [uIcc_of_le hab.le])
  let α : ℝ → ℝ := fun t ↦ a + (1 - h / (b - a)) * (t - a)
  have hdiff : ContinuousOn (fun t ↦ h⁻¹ • ((∫ r in a..(α t + h), f r) - ∫ r in a..(α t), f r))
      (Icc a b) :=
    continuousOn_const.smul
      ((hprim.comp (by fun_prop) fun t ht ↦ by
          have ⟨h1, _, _, h4⟩ := affineSteklov_endpoints hab hh0 hhb ht
          exact ⟨by linarith, h4⟩).sub
       (hprim.comp (by fun_prop) fun t ht ↦ by
          have ⟨h1, _, _, h4⟩ := affineSteklov_endpoints hab hh0 hhb ht
          exact ⟨h1, by linarith⟩))
  refine hdiff.congr fun t ht ↦ ?_
  have ⟨h1, _, _, h4⟩ := affineSteklov_endpoints hab hh0 hhb ht
  have hint1 : IntervalIntegrable f volume a (α t) :=
    (hf_Icc.mono_set (by
      rw [uIcc_of_le h1]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
  have hint2 : IntervalIntegrable f volume (α t) (α t + h) :=
    (hf_Icc.mono_set (by
      rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc h1 h4)).intervalIntegrable
  simp only [affineSteklov, α]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]

private lemma norm_affineSteklov_sub_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {a b h₁ h₂ δ ε t₁ t₂ : ℝ} (hab : a < b)
    (hh₁ : 0 < h₁) (hh₁b : h₁ < b - a) (hh₂ : 0 < h₂) (hh₂b : h₂ < b - a)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hclose : h₁ + |t₁ - t₂| + h₂ < δ)
    {f : ℝ → B} (hf : IntegrableOn f (Ioo a b) volume)
    (hae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b)),
      |p.1 - p.2| < δ → ‖f p.1 - f p.2‖ ≤ ε) :
    ‖affineSteklov a b h₁ f t₁ - affineSteklov a b h₂ f t₂‖ ≤ ε := by
  let α₁ := a + (1 - h₁ / (b - a)) * (t₁ - a)
  let α₂ := a + (1 - h₂ / (b - a)) * (t₂ - a)
  have ⟨hα₁a, hα₁t, htα₁, hα₁b⟩ := affineSteklov_endpoints hab hh₁ hh₁b ht₁
  have ⟨hα₂a, hα₂t, htα₂, hα₂b⟩ := affineSteklov_endpoints hab hh₂ hh₂b ht₂
  let I₁ := Ioc α₁ (α₁ + h₁); let I₂ := Ioc α₂ (α₂ + h₂)
  have hI₁_sub : I₁ ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hα₁a hα₁b)
  have hI₂_sub : I₂ ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hα₂a hα₂b)
  have hf_Icc : IntegrableOn f (Icc a b) volume := hf.congr_set_ae Ioo_ae_eq_Icc.symm
  have hf₁ : IntegrableOn f I₁ volume := hf_Icc.mono_set hI₁_sub
  have hf₂ : IntegrableOn f I₂ volume := hf_Icc.mono_set hI₂_sub
  have hvol₁ : volume.real I₁ = h₁ := by
    rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left]
  have hvol₂ : volume.real I₂ = h₂ := by
    rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left]
  have : IsFiniteMeasure (volume.restrict I₁) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict I₂) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 - f p.2)
      ((volume.restrict I₁).prod (volume.restrict I₂)) := (hf₁.comp_fst _).sub (hf₂.comp_snd _)
  have hrew : affineSteklov a b h₁ f t₁ - affineSteklov a b h₂ f t₂ =
      (h₁ * h₂)⁻¹ • ∫ p, (f p.1 - f p.2) ∂((volume.restrict I₁).prod (volume.restrict I₂)) := by
    rw [integral_prod _ hprod_int]
    simp_rw [integral_sub (integrable_const _) hf₂, setIntegral_const, hvol₂]
    have hf₁_smul : IntegrableOn (fun x ↦ h₂ • f x) I₁ volume := hf₁.smul h₂
    rw [integral_sub hf₁_smul (integrable_const _), integral_smul, setIntegral_const, hvol₁]
    simp only [affineSteklov]
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), smul_sub, smul_smul, smul_smul]
    congr 1 <;> (congr 1; field_simp [hh₁.ne', hh₂.ne'])
  rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hI₁_ae : volume.restrict I₁ ≤ volume.restrict (Ioo a b) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact Measure.restrict_mono hI₁_sub le_rfl
  have hI₂_ae : volume.restrict I₂ ≤ volume.restrict (Ioo a b) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact Measure.restrict_mono hI₂_sub le_rfl
  have hae_sub : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict I₁).prod (volume.restrict I₂)),
      ‖f p.1 - f p.2‖ ≤ ε := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict I₁).prod (volume.restrict I₂)), p ∈ I₁ ×ˢ I₂ := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [ae_mono (Measure.prod_mono hI₁_ae hI₂_ae) hae, hmem] with p hp ⟨hp1, hp2⟩
    refine hp (lt_of_le_of_lt ?_ hclose)
    have hd1 : |p.1 - t₁| ≤ h₁ := abs_le.mpr ⟨by linarith [hp1.1, htα₁], by linarith [hp1.2, hα₁t]⟩
    have hd2 : |t₂ - p.2| ≤ h₂ := abs_le.mpr ⟨by linarith [hp2.2, hα₂t], by linarith [hp2.1, htα₂]⟩
    calc |p.1 - p.2| = |(p.1 - t₁) + (t₁ - t₂) + (t₂ - p.2)| := by ring_nf
      _ ≤ |(p.1 - t₁) + (t₁ - t₂)| + |t₂ - p.2| := abs_add_le _ _
      _ ≤ |p.1 - t₁| + |t₁ - t₂| + |t₂ - p.2| := by gcongr; exact abs_add_le _ _
      _ ≤ h₁ + |t₁ - t₂| + h₂ := by linarith
  have hprod_vol : ((volume.restrict I₁).prod (volume.restrict I₂)).real univ = h₁ * h₂ := by
    rw [measureReal_def, ← univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      ← measureReal_def, ← measureReal_def, hvol₁, hvol₂]
  have hbound : ‖∫ p, (f p.1 - f p.2) ∂((volume.restrict I₁).prod (volume.restrict I₂))‖ ≤
      ε * (h₁ * h₂) :=
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae hprod_int.norm (integrable_const ε) hae_sub).trans_eq
        (by rw [integral_const, smul_eq_mul, hprod_vol, mul_comm])
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
    (by field_simp [hh₁.ne', hh₂.ne'])

end PrivateHelpers

/-! ## Section 4: Jacques Simon's (1987) Compactness Theorems -/

section SimonCompactness

variable {X B Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Jacques Simon's (1987) `L^p(a, b; B)` compactness theorem (`1 ≤ p < ∞`).**
For a Banach triple `X ⋐ B ↪ Y` (compact `i : X →L[ℝ] B`, injective `j : B →L[ℝ] Y`) and
`1 ≤ p < ∞`, if `F ⊆ L^p((a, b); X)` is bounded and the shifted differences
`t ↦ j (i (u (t + h))) - j (i (u t))` tend to `0` in `L^p((a, b - h); Y)` uniformly over `u ∈ F`
as `h → 0⁺`, then `(i.compLpL p (volume.restrict (Ioo a b))) '' F` is relatively compact in
`L^p((a, b); B)`. -/
theorem simon_lp_compactness_of_shift_tight
    {i : X →L[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j)
    {a b : ℝ} (hab : a < b)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {F : Set (Lp X p (volume.restrict (Ioo a b)))}
    (hF_bdd : Bornology.IsBounded F)
    (hF_shift : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ u ∈ F,
      eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) p
        (volume.restrict (Ioo a (b - h))) < ENNReal.ofReal ε) :
    IsCompact (closure ((i.compLpL p (volume.restrict (Ioo a b))) '' F)) := by
  let μ_ab : Measure ℝ := volume.restrict (Ioo a b)
  let T : ℝ := b - a
  have hT : 0 < T := sub_pos.mpr hab
  let μ_0T : Measure ℝ := volume.restrict (Ioo 0 T)
  let G : Set (Lp B p μ_ab) := (i.compLpL p μ_ab) '' F
  have hB_shift := shift_equicontinuous_in_B_of_Y hi hj hF_bdd hF_shift
  have hφ : MeasurePreserving (fun s : ℝ ↦ s + a) μ_0T μ_ab := measurePreserving_add_const_Ioo a b
  have hψ : MeasurePreserving (fun t : ℝ ↦ t - a) μ_ab μ_0T := measurePreserving_sub_const_Ioo a b
  have hφψ : (fun s : ℝ ↦ s + a) ∘ (fun t : ℝ ↦ t - a) =ᵐ[μ_ab] id :=
    Eventually.of_forall fun t ↦ sub_add_cancel t a
  let E_shift : Lp B p μ_ab ≃ₗᵢ[ℝ] Lp B p μ_0T := Lp.compMeasurePreservingₗᵢEquiv ℝ hφ hψ hφψ
  let G₀ : Set (Lp B p μ_0T) := E_shift '' G
  have hG₀_bdd : Bornology.IsBounded G₀ :=
    E_shift.isometry.lipschitzWith.isBounded_image
      ((i.compLpL p μ_ab).lipschitzWith.isBounded_image hF_bdd)
  have hE_ae : ∀ u : Lp X p μ_ab,
      (E_shift (i.compLpL p μ_ab u) : ℝ → B) =ᵐ[μ_0T] fun s ↦ i (u (s + a)) := fun u ↦
    (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hφ hψ hφψ _).trans
      (hφ.quasiMeasurePreserving.ae (ContinuousLinearMap.coeFn_compLpL i u))
  have hG₀_eq : IsIntervalLpEquicontinuous G₀ := by
    rw [isIntervalLpEquicontinuous_def]
    intro ε hε; obtain ⟨δ, hδ, hshift⟩ := hB_shift ε hε
    refine ⟨δ, hδ, fun h hh0 hhδ g hg ↦ ?_⟩
    rcases hg with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hmp_0a : MeasurePreserving (fun s : ℝ ↦ s + a)
        (volume.restrict (Ioo 0 (T - h))) (volume.restrict (Ioo a (b - h))) := by
      simpa [T, sub_self, sub_right_comm] using measurePreserving_add_Ioo a (b - h) a
    have hdiff_ae : (fun s ↦ (E_shift (i.compLpL p μ_ab u)) (s + h) -
        (E_shift (i.compLpL p μ_ab u)) s) =ᵐ[volume.restrict (Ioo 0 (T - h))]
        fun s ↦ i (u (s + a + h)) - i (u (s + a)) :=
      (ae_shift_sub_congr hh0 (hE_ae u)).mono fun s hs ↦ by simpa [add_right_comm] using hs
    rw [eLpNorm_congr_ae hdiff_ae]
    simpa [Function.comp_def] using (eLpNorm_comp_measurePreserving (p := p)
      (aestronglyMeasurable_shift_sub hh0
        (i.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)))
      hmp_0a).trans_lt (hshift h ⟨hh0, hhδ⟩ u hu)
  let K₀ : Set (Lp B p (volume : Measure ℝ)) := extendByZeroIoo T p '' G₀
  have hK₀_mean : IsTotallyBoundedInMean K₀ := by
    rw [isTotallyBoundedInMean_def]
    intro s _ hs_meas
    obtain ⟨M, hM⟩ := hF_bdd.subset_closedBall 0
    let M' : ℝ := max M 0
    let R : ℝ := T ^ (1 - p.toReal⁻¹) * M'
    refine ((hi.isCompact_closure_image_closedBall R).totallyBounded.subset
      subset_closure).subset ?_
    rintro _ ⟨_, ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have : IsFiniteMeasure μ_ab := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    have hu_int_0T : Integrable (fun x ↦ u (x + a)) μ_0T :=
      hφ.integrable_comp_of_integrable ((Lp.memLp u).integrable Fact.out)
    have hu_int_inter : IntegrableOn (fun x ↦ u (x + a)) (s ∩ Ioo 0 T) volume :=
      hu_int_0T.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    refine ⟨∫ x in s ∩ Ioo 0 T, u (x + a) ∂volume, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have h12 : ‖∫ x in s ∩ Ioo 0 T, u (x + a) ∂volume‖ ≤ ∫ t in Ioo a b, ‖u t‖ ∂volume :=
        ((norm_integral_le_integral_norm _).trans <|
          setIntegral_mono_set hu_int_0T.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
            inter_subset_right.eventuallySubset).trans_eq
          (hφ.integral_comp (measurableEmbedding_addRight a) (fun t ↦ ‖u t‖))
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNorm_one_le_of_memLp hab (Lp.memLp u))
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
        ← integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
        ← Lp.norm_def, ENNReal.toReal_ofReal (by positivity)] at hle
      have hM'u : ‖u‖ ≤ M' :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hu : ‖u‖ ≤ M).trans
          (le_max_left M 0)
      exact h12.trans (hle.trans (mul_le_mul_of_nonneg_left hM'u (by positivity)))
    · dsimp only
      rw [setIntegral_congr_ae hs_meas ((coeFn_extendByZeroIoo _).mono fun _ hx _ ↦ hx),
        setIntegral_indicator measurableSet_Ioo,
        integral_congr_ae (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (hE_ae u)),
        ContinuousLinearMap.integral_comp_comm i hu_int_inter]
      rfl
  have hK₀_tb : TotallyBounded K₀ := (totallyBounded_Lp_iff hp K₀).2
    ⟨isLpEquivanishing_extendByZeroIoo hp G₀,
      hG₀_eq.isLpEquicontinuous_extendByZeroIoo hp hG₀_bdd, hK₀_mean⟩
  have hG_tb : TotallyBounded G :=
    (totallyBounded_image_iff E_shift.isometry.isUniformInducing).mp
      ((totallyBounded_image_iff (extendByZeroIoo T p).isometry.isUniformInducing).mp hK₀_tb)
  exact isCompact_iff_totallyBounded_isComplete.2 ⟨hG_tb.closure, isClosed_closure.isComplete⟩

/-- **Jacques Simon's (1987) `C([a, b]; B)` compactness theorem (`p = ∞`).**
For a Banach triple `X ⋐ B ↪ Y` (compact `i : X →L[ℝ] B`, injective `j : B →L[ℝ] Y`) and a
bounded family `F ⊆ L^∞((a, b); X)` whose shifted differences `t ↦ j (i (u (t + h))) - j (i (u t))`
tend to `0` in `L^∞((a, b - h); Y)` uniformly over `u ∈ F` as `h → 0⁺`:
1. every `u ∈ F` admits a continuous representative `w : C(Icc a b, B)` satisfying
   `(fun t ↦ i (u t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t)`; and
2. the set `W` of all such continuous representatives has compact closure in `C(Icc a b, B)`. -/
theorem simon_continuous_compactness_of_shift_tight
    {i : X →L[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j)
    {a b : ℝ} (hab : a < b)
    {F : Set (Lp X ⊤ (volume.restrict (Ioo a b)))}
    (hF_bdd : Bornology.IsBounded F)
    (hF_shift : ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo 0 δ, ∀ u ∈ F,
      eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) ⊤
        (volume.restrict (Ioo a (b - h))) < ENNReal.ofReal ε) :
    (∀ u ∈ F, ∃ w : C(Icc a b, B),
      (fun t ↦ i (u t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t)) ∧
    IsCompact (closure {w : C(Icc a b, B) | ∃ u ∈ F,
      (fun t ↦ i (u t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t)}) := by
  let μ_ab : Measure ℝ := volume.restrict (Ioo a b)
  have : IsFiniteMeasure μ_ab := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hB_shift := shift_equicontinuous_in_B_of_Y hi hj hF_bdd hF_shift
  obtain ⟨M, hM⟩ := hF_bdd.subset_closedBall 0
  let M' : ℝ := max M 0
  have hM'_ae : ∀ u ∈ F, ∀ᵐ t ∂μ_ab, ‖u t‖ ≤ M' := fun u hu ↦ by
    have hnorm : ‖u‖ ≤ M' :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hu : ‖u‖ ≤ M).trans
        (le_max_left M 0)
    filter_upwards [ae_le_eLpNormEssSup (f := (u : ℝ → X)) (μ := μ_ab)] with t ht
    have hle : ‖u t‖ₑ ≤ ENNReal.ofReal M' :=
      ht.trans <| (eLpNorm_exponent_top (Lp.aestronglyMeasurable u)).symm.trans_le <| by
        rw [← ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne, ← Lp.norm_def]
        exact ENNReal.ofReal_le_ofReal hnorm
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (le_max_right M 0)] at hle
  have h2d : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ F,
      ∀ᵐ p : ℝ × ℝ ∂μ_ab.prod μ_ab, |p.1 - p.2| < δ → ‖i (u p.1) - i (u p.2)‖ ≤ ε := by
    intro ε hε; obtain ⟨δ, hδ, hshift⟩ := hB_shift ε hε
    exact ⟨δ, hδ, fun u hu ↦ ae_prod_norm_sub_le_of_essSup_shift hε.le
      (i.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
      (fun h hh ↦ (hshift h hh u hu).le)⟩
  have hexists : ∀ u ∈ F, ∃ w : C(Icc a b, B),
      ((fun t ↦ i (u t)) =ᵐ[μ_ab] fun t ↦ w (projIcc a b hab.le t)) ∧
      (∀ t : Icc a b, w t ∈ closure (i '' Metric.closedBall (0 : X) M')) ∧
      (∀ ε > 0, ∀ δ > 0,
        (∀ᵐ p : ℝ × ℝ ∂μ_ab.prod μ_ab, |p.1 - p.2| < δ → ‖i (u p.1) - i (u p.2)‖ ≤ ε) →
        ∀ s t : Icc a b, |(s : ℝ) - (t : ℝ)| < δ / 3 → ‖w s - w t‖ ≤ ε) := by
    intro u hu
    let f : ℝ → B := fun t ↦ i (u t)
    have hu_int : IntegrableOn (u : ℝ → X) (Ioo a b) volume := (Lp.memLp u).integrable Fact.out
    have hf_int : IntegrableOn f (Ioo a b) volume := i.integrable_comp hu_int
    let hseq : ℕ → ℝ := fun n ↦ (b - a) / (n + 2 : ℝ)
    have hh_pos : ∀ n, 0 < hseq n := fun n ↦ div_pos (sub_pos.mpr hab) (by positivity)
    have hh_lt : ∀ n, hseq n < b - a := fun n ↦
      div_lt_self (sub_pos.mpr hab) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hh_tendsto : Tendsto hseq atTop (𝓝 0) := by
      simpa [hseq] using tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    let S : ℕ → C(Icc a b, B) := fun n ↦
      ⟨fun t ↦ affineSteklov a b (hseq n) f t,
        (continuousOn_affineSteklov hab (hh_pos n) (hh_lt n) hf_int).comp_continuous
          continuous_subtype_val (fun t ↦ t.2)⟩
    have hS_cauchy : CauchySeq S := by
      rw [Metric.cauchySeq_iff]
      intro ε hε; obtain ⟨δ, hδ, h2d_u⟩ := h2d (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hh_tendsto.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      refine (?_ : ‖S m - S n‖ ≤ ε / 2).trans_lt (half_lt_self hε)
      rw [ContinuousMap.norm_le _ (half_pos hε).le]
      intro t
      exact norm_affineSteklov_sub_le hab (hh_pos m) (hh_lt m) (hh_pos n) (hh_lt n) t.2 t.2
        (by have := hN m hm; have := hN n hn; simp only [sub_self, abs_zero, add_zero]; linarith)
        hf_int (h2d_u u hu)
    obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hS_cauchy
    have hw_pt : ∀ t : Icc a b, Tendsto (fun n ↦ S n t) atTop (𝓝 (w t)) := fun t ↦
      ((continuous_eval_const t).tendsto w).comp hw_lim
    let win : ℕ → ℝ → Set ℝ := fun n t ↦
      let α := a + (1 - hseq n / (b - a)) * (t - a); Ioc α (α + hseq n)
    have hwin : ∀ n (t : Icc a b), win n t ⊆ Icc a b ∧ volume.real (win n t) = hseq n ∧
        volume.restrict (win n t) ≤ μ_ab ∧ IsFiniteMeasure (volume.restrict (win n t)) := by
      intro n t
      have ⟨hαa, _, _, hαb⟩ := affineSteklov_endpoints hab (hh_pos n) (hh_lt n) t.2
      have hsub : win n t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc hαa hαb)
      refine ⟨hsub,
        by rw [Real.volume_real_Ioc_of_le (by linarith [hh_pos n]), add_sub_cancel_left],
        ?_, isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne⟩
      rw [show μ_ab = volume.restrict (Icc a b) from Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact Measure.restrict_mono hsub le_rfl
    refine ⟨w, ?_, ?_, ?_⟩
    · have hcount : ∀ᵐ t ∂μ_ab, ∀ k : ℕ,
          ∃ δ > 0, ∀ᵐ x ∂μ_ab, |x - t| < δ → ‖f x - f t‖ ≤ 1 / (k + 1 : ℝ) := by
        rw [ae_all_iff]; intro k
        obtain ⟨δ, hδ, h2d_k⟩ := h2d (1 / (k + 1 : ℝ)) (by positivity)
        filter_upwards [Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (h2d_k u hu))] with t ht
        exact ⟨δ, hδ, ht.mono fun x hx hlt ↦ hx (by simpa using hlt)⟩
      filter_upwards [hcount, ae_restrict_mem measurableSet_Ioo] with t ht htab
      have ht_Icc : t ∈ Icc a b := Ioo_subset_Icc_self htab
      rw [projIcc_of_mem hab.le ht_Icc]
      have hlim_ft : Tendsto (fun n ↦ S n ⟨t, ht_Icc⟩) atTop (𝓝 (f t)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨δ, hδ, htx⟩ := ht k
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hh_tendsto.eventually (gt_mem_nhds hδ))
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨hsub, hvol, hle, _⟩ := hwin n ⟨t, ht_Icc⟩
        have ⟨_, hαt, htα, _⟩ := affineSteklov_endpoints hab (hh_pos n) (hh_lt n) ht_Icc
        have hf_I : IntegrableOn f (win n t) volume :=
          (hf_int.congr_set_ae Ioo_ae_eq_Icc.symm).mono_set hsub
        have hdiff_eq : S n ⟨t, ht_Icc⟩ - f t =
            (hseq n)⁻¹ • ∫ x in win n t, (f x - f t) ∂volume := by
          simp only [S, ContinuousMap.coe_mk, affineSteklov, win]
          rw [intervalIntegral.integral_of_le (by linarith [hh_pos n]),
            integral_sub hf_I (integrable_const _), setIntegral_const, hvol,
            smul_sub, inv_smul_smul₀ (hh_pos n).ne']
        rw [dist_eq_norm, hdiff_eq]
        refine (norm_inv_smul_setIntegral_le (hh_pos n) hvol (hf_I.sub (integrable_const _))
          ?_).trans_lt hk
        filter_upwards [ae_mono hle htx, ae_restrict_mem measurableSet_Ioc] with x hx hxI
        exact hx ((abs_le.mpr ⟨by linarith [hxI.1, htα], by linarith [hxI.2, hαt]⟩).trans_lt
          (hN n hn))
      exact tendsto_nhds_unique hlim_ft (hw_pt ⟨t, ht_Icc⟩)
    · intro t
      refine mem_closure_of_tendsto (hw_pt t) (Eventually.of_forall fun n ↦ ?_)
      obtain ⟨hsub, hvol, hle, _⟩ := hwin n t
      have hu_I : IntegrableOn (u : ℝ → X) (win n t) volume :=
        (hu_int.congr_set_ae Ioo_ae_eq_Icc.symm).mono_set hsub
      refine ⟨(hseq n)⁻¹ • ∫ r in win n t, u r ∂volume, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_inv_smul_setIntegral_le (hh_pos n) hvol hu_I (ae_mono hle (hM'_ae u hu))
      · simp only [S, ContinuousMap.coe_mk, affineSteklov, f, win]
        rw [intervalIntegral.integral_of_le (by linarith [hh_pos n]), map_smul,
          ContinuousLinearMap.integral_comp_comm i hu_I]
    · intro ε _ δ hδ h2d_u s t hst
      refine le_of_tendsto ((hw_pt s).sub (hw_pt t)).norm ?_
      filter_upwards [hh_tendsto.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))] with n hn
      exact norm_affineSteklov_sub_le hab (hh_pos n) (hh_lt n) (hh_pos n) (hh_lt n)
        s.2 t.2 (by linarith) hf_int h2d_u
  refine ⟨fun u hu ↦ let ⟨w, hwae, _, _⟩ := hexists u hu; ⟨w, hwae⟩, ?_⟩
  let W : Set C(Icc a b, B) := {w | ∃ u ∈ F,
    (fun t ↦ i (u t)) =ᵐ[μ_ab] fun t ↦ w (projIcc a b hab.le t)}
  have hW_uniq : ∀ w₁ w₂ : C(Icc a b, B),
      ((fun t ↦ w₁ (projIcc a b hab.le t)) =ᵐ[μ_ab] fun t ↦ w₂ (projIcc a b hab.le t)) →
      w₁ = w₂ := fun w₁ w₂ hae ↦ by
    ext t
    have h := Analysis.EvolutionSobolev.eqOn_of_continuousOn_of_ae_eq hab
      (w₁.continuous.comp continuous_projIcc).continuousOn
      (w₂.continuous.comp continuous_projIcc).continuousOn hae t.2
    simpa only [Function.comp_apply, projIcc_of_mem hab.le t.2] using h
  have hequi : Equicontinuous (fun (w : W) ↦ ⇑(w : C(Icc a b, B))) := fun t ↦ by
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, h2d_all⟩ := h2d (ε / 2) (half_pos hε)
    refine ⟨δ / 3, by positivity, fun s hst w ↦ ?_⟩
    obtain ⟨u, hu, hwae⟩ := w.2; obtain ⟨w₀, hw₀ae, -, hw₀mod⟩ := hexists u hu
    rw [hW_uniq w.1 w₀ (hwae.symm.trans hw₀ae), dist_eq_norm, norm_sub_rev]
    exact (hw₀mod (ε / 2) (half_pos hε) δ hδ (h2d_all u hu) s t
      (by simpa [Subtype.dist_eq, Real.dist_eq] using hst)).trans_lt (half_lt_self hε)
  have htb : ∀ t ∈ (univ : Set (Icc a b)),
      TotallyBounded ((fun w : C(Icc a b, B) ↦ w t) '' W) := fun t _ ↦ by
    refine (hi.isCompact_closure_image_closedBall M').totallyBounded.subset ?_
    rintro _ ⟨w, ⟨u, hu, hwae⟩, rfl⟩
    obtain ⟨w₀, hw₀ae, hw₀mem, -⟩ := hexists u hu
    rw [hW_uniq w w₀ (hwae.symm.trans hw₀ae)]; exact hw₀mem t
  exact ArzelaAscoli.isCompact_closure_of_equicontinuous_of_totallyBounded dense_univ hequi htb

end SimonCompactness

/-! ## Section 5: Classical Aubin--Lions Compactness Theorems -/

section AubinLions

variable {X B Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Tonelli `L^p` bound for sliding `L^1` integrals on `(a, b)`. -/
private lemma eLpNorm_sliding_integral_le {Z : Type*} [NormedAddCommGroup Z]
    {a b h : ℝ} (hh : 0 < h) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {g : ℝ → Z} (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b))) :
    (∫⁻ t in Ioo a (b - h), (∫⁻ r in Ioc t (t + h), ‖g r‖ₑ ∂volume) ^ p.toReal ∂volume) ^
        (1 / p.toReal) ≤
      (ENNReal.ofReal h) ^ (1 / p.toReal) * eLpNorm g 1 (volume.restrict (Ioo a b)) := by
  let φ : ℝ → ℝ≥0∞ := fun r ↦ ‖hg.mk g r‖ₑ
  have hφ_meas : Measurable φ := hg.stronglyMeasurable_mk.eNorm
  let J : ℝ≥0∞ := ∫⁻ r in Ioo a b, φ r ∂volume
  have hJ_eq : J = eLpNorm g 1 (volume.restrict (Ioo a b)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hg]
    exact (lintegral_congr_ae (hg.ae_eq_mk.mono fun r hr ↦ by rw [hr])).symm
  have hp1 : (1 : ℝ) ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
  by_cases hJtop : J = ⊤
  · rw [← hJ_eq, hJtop, ENNReal.mul_top
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hh) ENNReal.ofReal_ne_top).ne']; exact le_top
  have hsub_Ioc : ∀ t ∈ Ioo a (b - h), Ioc t (t + h) ⊆ Ioo a b := fun _ ht _ hr ↦
    ⟨lt_trans ht.1 hr.1, by linarith [hr.2, ht.2]⟩
  have htonelli : ∫⁻ t in Ioo a (b - h), ∫⁻ r in Ioc t (t + h), φ r ∂volume ∂volume ≤
      ENNReal.ofReal h * J := by
    let S : Set (ℝ × ℝ) := {q | q.1 < q.2 ∧ q.2 ≤ q.1 + h}
    have hS_meas : MeasurableSet S := (measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    have hF_meas : Measurable (fun q : ℝ × ℝ ↦ S.indicator (fun q ↦ φ q.2) q) :=
      (hφ_meas.comp measurable_snd).indicator hS_meas
    have hlhs : ∫⁻ t in Ioo a (b - h), ∫⁻ r in Ioc t (t + h), φ r ∂volume ∂volume =
        ∫⁻ t in Ioo a (b - h), ∫⁻ r in Ioo a b, S.indicator (fun q ↦ φ q.2) (t, r) ∂volume
          ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioc,
        ← setLIntegral_eq_of_support_subset (s := Ioo a b) fun r hr ↦ by
          simp only [Function.mem_support, indicator_apply_ne_zero] at hr
          exact hsub_Ioc t ht hr.1]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
      by_cases hr : r ∈ Ioc t (t + h)
      · simp [indicator_of_mem hr, indicator_of_mem (show (t, r) ∈ S from ⟨hr.1, hr.2⟩)]
      · simp [indicator_of_notMem hr,
          indicator_of_notMem (show (t, r) ∉ S from fun h ↦ hr ⟨h.1, h.2⟩)]
    rw [hlhs, lintegral_lintegral_swap hF_meas.aemeasurable]
    calc ∫⁻ r in Ioo a b, ∫⁻ t in Ioo a (b - h), S.indicator (fun q ↦ φ q.2) (t, r) ∂volume ∂volume
        ≤ ∫⁻ r in Ioo a b, ∫⁻ t in Ico (r - h) r, φ r ∂volume ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioo fun r _ ↦
            (lintegral_mono' Measure.restrict_le_self le_rfl).trans_eq ?_
          rw [← lintegral_indicator measurableSet_Ico]
          refine lintegral_congr fun t ↦ ?_
          by_cases ht : t ∈ Ico (r - h) r
          · simp [indicator_of_mem ht,
              indicator_of_mem (show (t, r) ∈ S from ⟨ht.2, by linarith [ht.1]⟩)]
          · simp [indicator_of_notMem ht, indicator_of_notMem
              (show (t, r) ∉ S from fun hm ↦ ht ⟨by linarith [hm.2], hm.1⟩)]
      _ = ∫⁻ r in Ioo a b, φ r * ENNReal.ofReal h ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ by
            rw [setLIntegral_const, Real.volume_Ico, sub_sub_cancel]
      _ = ENNReal.ofReal h * J := by rw [lintegral_mul_const _ hφ_meas, mul_comm]
  have hmain : ∫⁻ t in Ioo a (b - h), (∫⁻ r in Ioc t (t + h), ‖g r‖ₑ ∂volume) ^ p.toReal ∂volume ≤
      ENNReal.ofReal h * J ^ p.toReal := by
    have hsplit : p.toReal = (p.toReal - 1) + 1 := by ring
    calc ∫⁻ t in Ioo a (b - h), (∫⁻ r in Ioc t (t + h), ‖g r‖ₑ ∂volume) ^ p.toReal ∂volume
        = ∫⁻ t in Ioo a (b - h), (∫⁻ r in Ioc t (t + h), φ r ∂volume) ^ p.toReal ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            congr 1
            exact lintegral_congr_ae (ae_mono (Measure.restrict_mono (hsub_Ioc t ht) le_rfl)
              (hg.ae_eq_mk.mono fun r hr ↦ by dsimp only [φ]; rw [hr]))
      _ ≤ ∫⁻ t in Ioo a (b - h), J ^ (p.toReal - 1) * ∫⁻ r in Ioc t (t + h), φ r ∂volume ∂volume :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            have hle : ∫⁻ r in Ioc t (t + h), φ r ∂volume ≤ J := lintegral_mono_set (hsub_Ioc t ht)
            conv_lhs => rw [hsplit]
            rw [ENNReal.rpow_add_of_nonneg (p.toReal - 1) 1 (by linarith) zero_le_one,
              ENNReal.rpow_one]; gcongr
      _ = J ^ (p.toReal - 1) * ∫⁻ t in Ioo a (b - h), ∫⁻ r in Ioc t (t + h), φ r ∂volume ∂volume :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hJtop)
      _ ≤ J ^ (p.toReal - 1) * (ENNReal.ofReal h * J) := by gcongr
      _ = ENNReal.ofReal h * (J ^ (p.toReal - 1) * J) := by ring
      _ = ENNReal.ofReal h * J ^ p.toReal := by
          congr 1; conv_rhs => rw [hsplit]
          rw [ENNReal.rpow_add_of_nonneg (p.toReal - 1) 1 (by linarith) zero_le_one,
            ENNReal.rpow_one]
  calc (∫⁻ t in Ioo a (b - h), (∫⁻ r in Ioc t (t + h), ‖g r‖ₑ ∂volume) ^ p.toReal ∂volume) ^
          (1 / p.toReal)
      ≤ (ENNReal.ofReal h * J ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hmain (by positivity)
    _ = (ENNReal.ofReal h) ^ (1 / p.toReal) * eLpNorm g 1 (volume.restrict (Ioo a b)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, hJ_eq]

/-- **Classical Aubin--Lions compactness theorem (`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`).**
For a Banach triple `X ⋐ B ↪ Y` (compact `i : X →L[ℝ] B`, injective `j : B →L[ℝ] Y`), if
`F ⊆ L^p((a, b); X)` is bounded and every `u ∈ F` admits a weak time derivative
`u' ∈ L^q((a, b); Y)` with uniformly bounded `L^q` norm, then
`(i.compLpL p (volume.restrict (Ioo a b))) '' F` is relatively compact in `L^p((a, b); B)`. -/
theorem aubin_lions_w1p_lq_compact
    {i : X →L[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j)
    {a b : ℝ} (hab : a < b)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) [Fact (1 ≤ q)]
    {F : Set (Lp X p (volume.restrict (Ioo a b)))}
    (hF_bdd : Bornology.IsBounded F)
    (hF_deriv : ∃ M ≥ 0, ∀ u ∈ F, ∃ u' : ℝ → Y,
      Analysis.EvolutionSobolev.HasWeakTimeDerivOn (fun t ↦ j (i (u t))) u' a b ∧
      MemLp u' q (volume.restrict (Ioo a b)) ∧
      (eLpNorm u' q (volume.restrict (Ioo a b))).toReal ≤ M) :
    IsCompact (closure ((i.compLpL p (volume.restrict (Ioo a b))) '' F)) := by
  obtain ⟨M, hM0, hderiv⟩ := hF_deriv
  have hba : 0 < b - a := sub_pos.mpr hab
  let C₁ : ℝ := (b - a) ^ (1 - q.toReal⁻¹) * M
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine simon_lp_compactness_of_shift_tight hi hj hab hp hF_bdd fun ε hε ↦ ?_
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one <| by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp).mpr (Fact.out : (1 : ℝ≥0∞) ≤ p)
  let δ : ℝ := (ε / (2 * (C₁ + 1))) ^ p.toReal
  refine ⟨δ, by positivity, fun h hh u hu ↦ ?_⟩
  obtain ⟨u', hu'_wd, hu'_mem, hu'_norm⟩ := hderiv u hu
  obtain ⟨v, -, hv_ae, hv_ftc, -⟩ :=
    Analysis.EvolutionSobolev.exists_holderContinuous_rep_of_memLp hu'_wd hu'_mem
  have hae_diff : ∀ᵐ t ∂volume.restrict (Ioo a (b - h)),
      ‖j (i (u (t + h))) - j (i (u t))‖ₑ ≤ ∫⁻ r in Ioc t (t + h), ‖u' r‖ₑ ∂volume := by
    filter_upwards [ae_shift_sub_congr hh.1 hv_ae, ae_restrict_mem measurableSet_Ioo] with t ht htab
    rw [ht, hv_ftc t ⟨htab.1.le, by linarith [htab.2, hh.1]⟩ (t + h)
      ⟨by linarith [htab.1, hh.1], by linarith [htab.2]⟩,
      intervalIntegral.integral_of_le (by linarith [hh.1])]
    exact eNorm_integral_le_lintegral_eNorm _
  have hL1_bound : eLpNorm u' 1 (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal C₁ :=
    (eLpNorm_one_le_of_memLp hab hu'_mem).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu'_norm (by positivity)))
  have hnorm_le : eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) p
      (volume.restrict (Ioo a (b - h))) ≤
      (ENNReal.ofReal h) ^ (1 / p.toReal) * eLpNorm u' 1 (volume.restrict (Ioo a b)) := by
    have hjiu : AEStronglyMeasurable (fun t ↦ j (i (u t))) (volume.restrict (Ioo a b)) :=
      (j.continuous.comp i.continuous).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    rw [eLpNorm_eq_eLpNorm' hp0 hp (aestronglyMeasurable_shift_sub hh.1 hjiu),
      eLpNorm'_eq_lintegral_eNorm]
    exact (ENNReal.rpow_le_rpow
      (lintegral_mono_ae (hae_diff.mono fun _ ht ↦ ENNReal.rpow_le_rpow ht hp_pos.le))
      (by positivity)).trans (eLpNorm_sliding_integral_le hh.1 hp hu'_mem.aestronglyMeasurable)
  have h1_pos : (0 : ℝ) < C₁ + 1 := by linarith
  calc eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) p (volume.restrict (Ioo a (b - h)))
      ≤ (ENNReal.ofReal h) ^ (1 / p.toReal) * ENNReal.ofReal C₁ :=
        hnorm_le.trans (by gcongr)
    _ = ENNReal.ofReal (h ^ (1 / p.toReal) * C₁) := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hh.1.le _), ENNReal.ofReal_rpow_of_pos hh.1]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 <| by
        have hh_rpow : h ^ (1 / p.toReal) < ε / (2 * (C₁ + 1)) :=
          (Real.rpow_lt_rpow hh.1.le hh.2 (by positivity)).trans_eq <| by
            simp only [δ]; rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne',
              Real.rpow_one]
        calc h ^ (1 / p.toReal) * C₁
            ≤ h ^ (1 / p.toReal) * (C₁ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hh.1.le _)
          _ < (ε / (2 * (C₁ + 1))) * (C₁ + 1) := mul_lt_mul_of_pos_right hh_rpow h1_pos
          _ = ε / 2 := by field_simp [h1_pos.ne']
          _ < ε := half_lt_self hε

/-- **Classical Aubin--Lions `C([a, b]; B)` compactness theorem (`p = ∞`, `1 < q ≤ ∞`).**
For a Banach triple `X ⋐ B ↪ Y` (compact `i : X →L[ℝ] B`, injective `j : B →L[ℝ] Y`) and
`1 < q ≤ ∞`, if `F ⊆ L^∞((a, b); X)` is bounded and every `u ∈ F` admits a weak time derivative
`u' ∈ L^q((a, b); Y)` with uniformly bounded `L^q` norm, then every `u ∈ F` admits a continuous
representative in `C(Icc a b, B)` and the family of continuous representatives has compact closure
in `C(Icc a b, B)`. -/
theorem aubin_lions_linfty_lq_compact
    {i : X →L[ℝ] B} (hi : IsCompactOperator i)
    {j : B →L[ℝ] Y} (hj : Function.Injective j)
    {a b : ℝ} (hab : a < b)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
    {F : Set (Lp X ⊤ (volume.restrict (Ioo a b)))}
    (hF_bdd : Bornology.IsBounded F)
    (hF_deriv : ∃ M ≥ 0, ∀ u ∈ F, ∃ u' : ℝ → Y,
      Analysis.EvolutionSobolev.HasWeakTimeDerivOn (fun t ↦ j (i (u t))) u' a b ∧
      MemLp u' q (volume.restrict (Ioo a b)) ∧
      (eLpNorm u' q (volume.restrict (Ioo a b))).toReal ≤ M) :
    (∀ u ∈ F, ∃ w : C(Icc a b, B),
      (fun t ↦ i (u t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t)) ∧
    IsCompact (closure {w : C(Icc a b, B) | ∃ u ∈ F,
      (fun t ↦ i (u t)) =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t)}) := by
  obtain ⟨M, hM0, hderiv⟩ := hF_deriv
  let θ : ℝ := 1 - q.toReal⁻¹
  have hθ : 0 < θ := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp [θ]
    · have hq1 : (1 : ℝ) < q.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq
      dsimp only [θ]; linarith [inv_lt_one_of_one_lt₀ hq1]
  refine simon_continuous_compactness_of_shift_tight hi hj hab hF_bdd fun ε hε ↦ ?_
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  let δ : ℝ := (ε / (2 * (M + 1))) ^ θ⁻¹
  refine ⟨δ, by positivity, fun h hh u hu ↦ ?_⟩
  obtain ⟨u', hu'_wd, hu'_mem, hu'_norm⟩ := hderiv u hu
  obtain ⟨v, -, hv_ae, -, hv_holder⟩ :=
    Analysis.EvolutionSobolev.exists_holderContinuous_rep_of_memLp hu'_wd hu'_mem
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a (b - h)),
      ‖j (i (u (t + h))) - j (i (u t))‖ ≤ h ^ θ * M := by
    filter_upwards [ae_shift_sub_congr hh.1 hv_ae, ae_restrict_mem measurableSet_Ioo] with t ht htab
    rw [ht]
    have hstep := hv_holder t ⟨htab.1.le, by linarith [htab.2, hh.1]⟩ (t + h)
      ⟨by linarith [htab.1, hh.1], by linarith [htab.2]⟩
    rw [add_sub_cancel_left, abs_of_pos hh.1] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left hu'_norm (Real.rpow_nonneg hh.1.le _))
  have heLp_le : eLpNorm (fun t ↦ j (i (u (t + h))) - j (i (u t))) ⊤
      (volume.restrict (Ioo a (b - h))) ≤ ENNReal.ofReal (h ^ θ * M) := by
    have hjiu : AEStronglyMeasurable (fun t ↦ j (i (u t))) (volume.restrict (Ioo a b)) :=
      (j.continuous.comp i.continuous).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    rw [eLpNorm_exponent_top (aestronglyMeasurable_shift_sub hh.1 hjiu)]
    exact eLpNormEssSup_le_of_ae_bound hbound
  refine heLp_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 ?_)
  have hh_rpow : h ^ θ < ε / (2 * (M + 1)) :=
    (Real.rpow_lt_rpow hh.1.le hh.2 hθ).trans_eq <| by
      simp only [δ]; rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ.ne', Real.rpow_one]
  calc h ^ θ * M ≤ h ^ θ * (M + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hh.1.le _)
    _ < (ε / (2 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right hh_rpow hM1
    _ = ε / 2 := by field_simp [hM1.ne']
    _ < ε := half_lt_self hε

end AubinLions

/-! ## Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma exists_nontrivial_aubin_lions_of_compact_ne_zero
    {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {i : X →L[ℝ] B} (hi : IsCompactOperator i) {x₀ : X} (hix₀ : i x₀ ≠ 0) :
    ∃ F : Set (Lp X 2 (volume.restrict (Ioo (0 : ℝ) 1))),
      Bornology.IsBounded F ∧
      (∃ u ∈ F, ∃ u' : ℝ → B,
        Analysis.EvolutionSobolev.HasWeakTimeDerivOn (fun t ↦ i (u t)) u' 0 1 ∧
        eLpNorm u' 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≠ 0) ∧
      IsCompact (closure ((i.compLpL 2 (volume.restrict (Ioo (0 : ℝ) 1))) '' F)) := by
  let μ01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hvol1 : μ01 univ = 1 := by simp [μ01, Real.volume_Ioo]
  have hμ0 : μ01 ≠ 0 := fun h ↦ by
    rw [h, FunLike.coe_zero, Pi.zero_apply] at hvol1; exact zero_ne_one hvol1
  have : IsFiniteMeasure μ01 := isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hmem_ramp : ∀ c : ℝ, MemLp (fun t : ℝ ↦ (c * t) • x₀) 2 μ01 := fun c ↦
    MemLp.of_bound
      ((continuous_const.mul continuous_id).smul continuous_const).aestronglyMeasurable
      (|c| * ‖x₀‖) <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht1 (abs_nonneg c))
          (norm_nonneg x₀)).trans_eq (by ring)
  let uRamp : ℝ → Lp X 2 μ01 := fun c ↦ (hmem_ramp c).toLp (fun t : ℝ ↦ (c * t) • x₀)
  let F := uRamp '' Icc 0 1
  have hF_bdd : Bornology.IsBounded F := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨‖x₀‖, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Lp.norm_def]
    have hle : eLpNorm (uRamp c) 2 μ01 ≤ ENNReal.ofReal ‖x₀‖ := by
      rw [eLpNorm_congr_ae (hmem_ramp c).coeFn_toLp]
      refine (eLpNorm_le_of_ae_bound (hmem_ramp c).aestronglyMeasurable (C := ‖x₀‖) ?_).trans
        (by rw [hvol1, ENNReal.one_rpow, one_mul])
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.1, abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [hc.1, hc.2, ht.1, ht.2] : c * t ≤ 1)
        (norm_nonneg x₀)).trans_eq (one_mul _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg _))
  have hu_wd : ∀ c ∈ Icc (0 : ℝ) 1,
      Analysis.EvolutionSobolev.HasWeakTimeDerivOn
        (fun t ↦ i ((uRamp c) t)) (fun _ ↦ c • i x₀) 0 1 := fun c _ ↦
    (Analysis.EvolutionSobolev.hasWeakTimeDerivOn_ramp (c • i x₀) 0 1).congr_ae <| by
      filter_upwards [(hmem_ramp c).coeFn_toLp] with t ht
      rw [ht, map_smul, smul_smul, mul_comm]
  have hcomp : IsCompact (closure ((i.compLpL 2 μ01) '' F)) := by
    refine aubin_lions_w1p_lq_compact hi (j := ContinuousLinearMap.id ℝ B) Function.injective_id
      (by norm_num : (0 : ℝ) < 1) ENNReal.ofNat_ne_top (q := 2) hF_bdd ⟨‖i x₀‖, norm_nonneg _, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨fun _ ↦ c • i x₀, by simpa using hu_wd c hc, memLp_const _, ?_⟩
    rw [eLpNorm_const _ (by norm_num) hμ0, hvol1, ENNReal.one_rpow, mul_one,
      ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hc.2
  refine ⟨F, hF_bdd, ⟨uRamp 1, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩, fun _ ↦ i x₀,
    by simpa using hu_wd 1 ⟨by norm_num, le_rfl⟩, ?_⟩, hcomp⟩
  rw [eLpNorm_const _ (by norm_num) hμ0, hvol1, ENNReal.one_rpow, mul_one]
  exact (eNorm_pos.mpr hix₀).ne'

/-- **Non-vacuity witness on the infinite-dimensional Hilbert space `L^2(ℝ)`.**
On `H = L^2(ℝ)` equipped with a nontrivial compact orthogonal projection `i : H →L[ℝ] H`, there
exists a bounded family `F ⊆ L^2((0, 1); H)` containing a genuinely time-dependent trajectory with
nonzero weak time derivative in `L^2((0, 1); H)`, to which `aubin_lions_w1p_lq_compact` applies and
yields compactness of the closure of its image in `L^2((0, 1); H)`. -/
theorem exists_nontrivial_aubin_lions_l2_witness :
    let H := Lp ℝ 2 (volume : Measure ℝ)
    ∃ i : H →L[ℝ] H, IsCompactOperator i ∧ i ≠ 0 ∧
      ∃ F : Set (Lp H 2 (volume.restrict (Ioo (0 : ℝ) 1))),
        Bornology.IsBounded F ∧
        (∃ u ∈ F, ∃ u' : ℝ → H,
          Analysis.EvolutionSobolev.HasWeakTimeDerivOn (fun t ↦ i (u t)) u' 0 1 ∧
          eLpNorm u' 2 (volume.restrict (Ioo (0 : ℝ) 1)) ≠ 0) ∧
        IsCompact (closure ((i.compLpL 2 (volume.restrict (Ioo (0 : ℝ) 1))) '' F)) := by
  let H := Lp ℝ 2 (volume : Measure ℝ)
  let e₀ : H := indicatorConstLp 2 measurableSet_Ioo
    (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1)).ne (1 : ℝ)
  let i : H →L[ℝ] H :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₀).comp (innerSL ℝ e₀)
  have hi_comp : IsCompactOperator i := by
    dsimp only [i]
    rw [ContinuousLinearMap.coe_comp]
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ e₀)).clm_comp _
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ≥0∞) ≤ eLpNorm e₀ 2 (volume : Measure ℝ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _),
        eLpNorm'_eq_lintegral_eNorm]
      have hcell : (1 : ℝ≥0∞) ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ‖e₀ x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume := by
        have hae : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1),
            ‖e₀ x‖ₑ ^ (2 : ℝ≥0∞).toReal = 1 := by
          filter_upwards [ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2)
            (hs := measurableSet_Ioo) (hμs := measure_Ioo_lt_top.ne) (c := (1 : ℝ))),
            ae_restrict_mem measurableSet_Ioo] with x hx hxmem
          rw [hx, indicator_of_mem hxmem, eNorm_one, ENNReal.one_rpow]
        rw [lintegral_congr_ae hae, setLIntegral_const, one_mul, Real.volume_Ioo]; simp
      calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) := by rw [ENNReal.one_rpow]
        _ ≤ _ := ENNReal.rpow_le_rpow
            (hcell.trans (lintegral_mono' Measure.restrict_le_self le_rfl)) (by norm_num)
    have hzero : eLpNorm e₀ 2 (volume : Measure ℝ) = 0 := by
      rw [h0]; exact eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 volume) |>.trans eLpNorm_zero
    exact absurd (h1.trans_eq hzero) (by norm_num)
  have hie₀_ne : i e₀ ≠ 0 := by
    change (inner ℝ e₀ e₀) • e₀ ≠ 0
    rw [real_inner_self_eq_norm_sq]
    exact smul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr he₀_ne)) he₀_ne
  exact ⟨i, hi_comp, fun h ↦ hie₀_ne (by rw [h, zero_apply]),
    exists_nontrivial_aubin_lions_of_compact_ne_zero hi_comp hie₀_ne⟩

/-- **Sharpness counterexample: compactness of `i : X →L[ℝ] B` is essential.**
When `X = B = Y = L^2(ℝ)` and `i = j = id` (not compact), the bounded family of time-independent
trajectories `u_n(t) = 1_{(n, n + 1)}` on `(0, 1)` has identically zero weak time derivative and
zero time-shift norm, yet fails relative compactness in `L^p((0, 1); L^2(ℝ))` for every
`1 ≤ p ≤ ∞`. -/
theorem not_isCompact_closure_shift_tight_id_L2
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    let H := Lp ℝ 2 (volume : Measure ℝ)
    let idH : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
    ∃ F : Set (Lp H p (volume.restrict (Ioo (0 : ℝ) 1))),
      Bornology.IsBounded F ∧
      (∀ u ∈ F, Analysis.EvolutionSobolev.HasWeakTimeDerivOn
        (fun t ↦ idH (idH (u t))) (fun _ ↦ (0 : H)) 0 1) ∧
      IsShiftEquicontinuousOn 0 1 p ((fun u : Lp H p (volume.restrict (Ioo (0 : ℝ) 1)) ↦
        fun t ↦ idH (idH (u t))) '' F) ∧
      ¬ IsCompact (closure ((idH.compLpL p (volume.restrict (Ioo (0 : ℝ) 1))) '' F)) := by
  let H := Lp ℝ 2 (volume : Measure ℝ)
  let idH : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  let μ01 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hvol1 : μ01 univ = 1 := by simp [μ01, Real.volume_Ioo]
  have hμ0 : μ01 ≠ 0 := fun h ↦ by
    rw [h, FunLike.coe_zero, Pi.zero_apply] at hvol1; exact zero_ne_one hvol1
  have hvol01 : μ01 (Ioo (0 : ℝ) 1) ≠ ∞ := by
    rw [Measure.restrict_apply_self]; exact measure_Ioo_lt_top.ne
  let cell : ℕ → Set ℝ := fun n ↦ Ioo (n : ℝ) ((n : ℝ) + 1)
  have hfin : ∀ n : ℕ, (volume : Measure ℝ) (cell n) ≠ ∞ := fun _ ↦ measure_Ioo_lt_top.ne
  let e : ℕ → H := fun n ↦ indicatorConstLp 2 measurableSet_Ioo (hfin n) (1 : ℝ)
  have he_norm : ∀ n : ℕ, ‖e n‖ ≤ 1 := fun n ↦ norm_indicatorConstLp_le.trans_eq (by
    rw [Real.volume_real_Ioo_of_le (by linarith), add_sub_cancel_left, Real.one_rpow, norm_one,
      mul_one])
  have he_sep : ∀ m n : ℕ, m < n → 1 ≤ ‖e m - e n‖ := fun m n hmn ↦ by
    have hge1 : (1 : ℝ≥0∞) ≤ eLpNorm (e m - e n) 2 (volume : Measure ℝ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _),
        eLpNorm'_eq_lintegral_eNorm]
      have hcell : (1 : ℝ≥0∞) ≤ ∫⁻ x in cell m, ‖(e m - e n) x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂volume := by
        have hae : ∀ᵐ x ∂(volume : Measure ℝ).restrict (cell m),
            ‖(e m - e n) x‖ₑ ^ (2 : ℝ≥0∞).toReal = 1 := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (e m) (e n)),
            ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
              (hμs := hfin m) (c := (1 : ℝ))),
            ae_restrict_of_ae (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioo)
              (hμs := hfin n) (c := (1 : ℝ))),
            ae_restrict_mem measurableSet_Ioo] with x hdiff hm hn hxm
          have hxn : x ∉ cell n := fun hxn ↦ by
            have hmn1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hmn
            linarith [hxm.2, hxn.1]
          rw [hdiff, Pi.sub_apply, hm, hn, indicator_of_mem hxm, indicator_of_notMem hxn,
            sub_zero, eNorm_one, ENNReal.one_rpow]
        rw [lintegral_congr_ae hae, setLIntegral_const, one_mul, Real.volume_Ioo]; simp
      calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) := by rw [ENNReal.one_rpow]
        _ ≤ _ := ENNReal.rpow_le_rpow
            (hcell.trans (lintegral_mono' Measure.restrict_le_self le_rfl)) (by norm_num)
    rw [Lp.norm_def]
    simpa using ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne hge1
  let u : ℕ → Lp H p μ01 := fun n ↦ indicatorConstLp p measurableSet_Ioo hvol01 (e n)
  have hu_ae : ∀ n : ℕ, (u n : ℝ → H) =ᵐ[μ01] fun _ ↦ e n := fun n ↦ by
    filter_upwards [indicatorConstLp_coeFn (p := p) (μ := μ01) (hs := measurableSet_Ioo)
      (hμs := hvol01) (c := e n), ae_restrict_mem measurableSet_Ioo] with t ht htmem
    rw [ht, indicator_of_mem htmem]
  refine ⟨Set.range u, ?_, ?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hvol01_real : μ01.real (Ioo (0 : ℝ) 1) = 1 := by
      rw [measureReal_def, Measure.restrict_apply_self, Real.volume_Ioo]; norm_num
    calc ‖u n‖ ≤ ‖e n‖ * μ01.real (Ioo (0 : ℝ) 1) ^ (1 / p.toReal) := norm_indicatorConstLp_le
      _ ≤ 1 * 1 ^ (1 / p.toReal) := by
          rw [hvol01_real]; exact mul_le_mul_of_nonneg_right (he_norm n) (by positivity)
      _ = 1 := by simp
  · rintro _ ⟨n, rfl⟩
    exact (Analysis.EvolutionSobolev.hasWeakTimeDerivOn_const (e n) 0 1).congr_ae (hu_ae n).symm
  · rw [isShiftEquicontinuousOn_def]
    intro ε hε; refine ⟨1, one_pos, ?_⟩
    rintro h hh _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hae_zero : (fun t ↦ idH (idH ((u n) (t + h))) - idH (idH ((u n) t))) =ᵐ[
        volume.restrict (Ioo 0 (1 - h))] (0 : ℝ → H) :=
      (ae_shift_sub_congr hh.1 (hu_ae n)).mono fun _ ht ↦ by simpa [idH] using ht
    rw [eLpNorm_congr_ae hae_zero, eLpNorm_zero]; exact ENNReal.ofReal_pos.mpr hε
  · intro hcomp
    obtain ⟨_, -, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (1 / 2) (by norm_num)
    have hdist : dist (idH.compLpL p μ01 (u (φ N))) (idH.compLpL p μ01 (u (φ (N + 1)))) < 1 / 2 :=
      hN N le_rfl (N + 1) (Nat.le_succ N)
    have hdiff_ae : ((idH.compLpL p μ01 (u (φ N)) - idH.compLpL p μ01 (u (φ (N + 1))) :
        Lp H p μ01) : ℝ → H) =ᵐ[μ01] fun _ ↦ e (φ N) - e (φ (N + 1)) := by
      filter_upwards [Lp.coeFn_sub (idH.compLpL p μ01 (u (φ N)))
          (idH.compLpL p μ01 (u (φ (N + 1)))),
        ContinuousLinearMap.coeFn_compLpL idH (u (φ N)),
        ContinuousLinearMap.coeFn_compLpL idH (u (φ (N + 1))),
        hu_ae (φ N), hu_ae (φ (N + 1))] with _ hsub h1 h2 h3 h4
      rw [hsub, Pi.sub_apply, h1, h2, h3, h4]; rfl
    have hnorm_ge : 1 ≤ ‖idH.compLpL p μ01 (u (φ N)) - idH.compLpL p μ01 (u (φ (N + 1)))‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae hdiff_ae,
        eLpNorm_const _ (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hμ0,
        hvol1, ENNReal.one_rpow, mul_one, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
      exact he_sep (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N))
    rw [dist_eq_norm] at hdist; linarith

end Witnesses

end Analysis.EvolutionCompactness

end
