module

public import PaperLib.Analysis.OrliczSobolev.ModularCalculus
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.MeasureTheory.Integral.RieszPotential

/-!
# Fractional Orlicz–Sobolev Spaces $W^{s,\Phi}(\Omega)$ and $C^1$ Total Modular Functionals

Fractional Gagliardo–Orlicz–Sobolev spaces `FractionalOrliczSobolev s Φ Ω` ($W^{s,\Phi}(\Omega)$)
on domains `Ω ⊆ E` in a finite-dimensional real inner product space `E`, singular kernel measures,
Banach completeness, separability, Clarkson uniform convexity and Milman–Pettis reflexivity, weak
sequential compactness with modular lower semicontinuity, sharp Simonenko modular–norm comparisons,
Lipschitz truncations, smooth cutoff inclusions, and $C^1$ Fréchet differentiability of the total
modular `fractionalOrliczTotalModular`. All declarations in this module are proved under standard
Lean axioms.

## Main declarations
* `fractionalKernelMeasure`, `fractionalDiffQuotient`, `fractionalOrliczModular`,
  `fractionalOrliczSeminorm`, `fractionalOrliczTotalModular`, `MemFractionalOrliczSobolev`,
  `FractionalOrliczSobolev`, `FractionalOrliczSobolev.toProdOrliczLI`,
  `FractionalOrliczSobolev.instCompleteSpace`,
  `FractionalOrliczSobolev.separableSpace_of_satisfiesDelta2`.
* `FractionalOrliczSobolev.l2JetSubmodule`, `FractionalOrliczSobolev.equivL2JetSubmodule`,
  `FractionalOrliczSobolev.uniformConvexSpace_l2JetSubmodule`,
  `FractionalOrliczSobolev.surjective_inclusionInDoubleDual`,
  `FractionalOrliczSobolev.exists_subseq_weak_tendsto`.
* `simonenkoLower_fractionalOrliczSeminorm_le_modular`,
  `fractionalOrliczModular_le_simonenkoUpper_seminorm`,
  `FractionalOrliczSobolev.totalModular_bounds_of_norm_le_one`,
  `FractionalOrliczSobolev.totalModular_bounds_of_one_le_norm`,
  `FractionalOrliczSobolev.absSpace`, `FractionalOrliczSobolev.posPart`,
  `FractionalOrliczSobolev.maxSpace`, `FractionalOrliczSobolev.epsSubPosPart`,
  `memFractionalOrliczSobolev_of_contDiff`, `FractionalOrliczSobolev.exists_cutoff_ball`,
  `FractionalOrliczSobolev.exists_totalModular_lt_norm_rpow`.
* `FractionalOrliczSobolev.hasFDerivAt_totalModular`,
  `FractionalOrliczSobolev.contDiff_totalModular`,
  `FractionalOrliczSobolev.fderiv_totalModular_apply`.
-/

@[expose] public noncomputable section
open Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace
namespace MeasureTheory

private lemma memOrlicz_mono_measure {α : Type*} [MeasurableSpace α] {Φ : ℝ≥0 → ℝ≥0∞}
    {μ₁ μ₂ : Measure α} (hμ : μ₁ ≤ μ₂) {g : α → ℝ} (hg : MemOrlicz Φ g μ₂) : MemOrlicz Φ g μ₁ :=
  memOrlicz_iff.2 ⟨hg.aestronglyMeasurable.mono_measure hμ, (by
    rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
      iInf₂_le_of_le c hc (iInf_le _ ((lintegral_mono' hμ le_rfl).trans hint)) :
    eLuxemburgNorm Φ g μ₁ ≤ eLuxemburgNorm Φ g μ₂).trans_lt hg.eLuxemburgNorm_lt_top⟩

private lemma two_rpow_one_sub_mul_add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) : 2 ^ (1 - p) * (a + b) ^ p ≤ a ^ p + b ^ p := by
  have hc := (convexOn_rpow hp).2 (mem_Ici.2 ha) (mem_Ici.2 hb)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * a + 1 / 2 * b = (a + b) * (2 : ℝ)⁻¹ by ring] at hc
  rw [Real.mul_rpow (add_nonneg ha hb) (by positivity), Real.inv_rpow zero_le_two] at hc
  have h2 : (2 : ℝ) ^ (1 - p) * 2 ^ p = 2 := by
    rw [← Real.rpow_add zero_lt_two, sub_add_cancel, Real.rpow_one]
  have hcancel : (2 : ℝ) ^ p * ((a + b) ^ p * (2 ^ p)⁻¹) = (a + b) ^ p := by
    rw [mul_left_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two p).ne', mul_one]
  calc 2 ^ (1 - p) * (a + b) ^ p
      = (2 ^ (1 - p) * 2 ^ p) * ((a + b) ^ p * (2 ^ p)⁻¹) := by rw [mul_assoc, hcancel]
    _ = 2 * ((a + b) ^ p * (2 ^ p)⁻¹) := by rw [h2]
    _ ≤ 2 * (1 / 2 * a ^ p + 1 / 2 * b ^ p) := mul_le_mul_of_nonneg_left hc zero_le_two
    _ = a ^ p + b ^ p := by ring

private lemma rpow_add_rpow_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p + b ^ p ≤ (a + b) ^ p := by
  have hpart : ∀ {x : ℝ}, 0 ≤ x → x ≤ a + b → x ^ p ≤ x * (a + b) ^ (p - 1) := fun {x} hx hle ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ by simp [← h, Real.zero_rpow (by linarith : p ≠ 0)])
      fun hx_pos ↦ by
        rw [show x ^ p = x * x ^ (p - 1) by
          rw [← Real.rpow_one_add' hx_pos.le (by linarith), add_sub_cancel]]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx_pos.le hle (sub_nonneg.2 hp)) hx
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · simp [le_antisymm (by linarith) ha, le_antisymm (by linarith) hb,
      Real.zero_rpow (by linarith : p ≠ 0)]
  · exact (add_le_add (hpart ha (le_add_of_nonneg_right hb))
      (hpart hb (le_add_of_nonneg_left ha))).trans_eq <| by
        rw [← add_mul, ← Real.rpow_one_add' hpos.le (by linarith), add_sub_cancel]

section FractionalOrliczSobolevTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable (E) in
/-- The singular Gagliardo kernel measure `|x - y|^{-N} dx dy` on `Ω × Ω`, where
`N = Module.finrank ℝ E`. -/
def fractionalKernelMeasure (Ω : Set E) : Measure (E × E) :=
  ((volume.restrict Ω).prod (volume.restrict Ω)).withDensity
    (fun z ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ)))

variable (E) in
/-- Definitional formula for `fractionalKernelMeasure`. -/
theorem fractionalKernelMeasure_def (Ω : Set E) :
    fractionalKernelMeasure E Ω = ((volume.restrict Ω).prod (volume.restrict Ω)).withDensity
      (fun z ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ))) := rfl

private lemma measurable_fractionalKernelDensity :
    Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ)) :=
  ((continuous_fst.sub continuous_snd).eNorm.measurable).pow_const _

/-- In positive dimension (`[Nontrivial E]`), the diagonal `{z | z.1 = z.2}` is a null set for
`fractionalKernelMeasure E Ω`. -/
theorem fractionalKernelMeasure_diagonal_eq_zero [Nontrivial E] (Ω : Set E) :
    fractionalKernelMeasure E Ω {z : E × E | z.1 = z.2} = 0 :=
  withDensity_absolutelyContinuous _ _ <| nonpos_iff_eq_zero.1 <|
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self (diagonal E)).trans_eq <|
      by rw [Measure.prod_apply isClosed_diagonal.measurableSet]
         simp only [Set.preimage, Set.mem_diagonal_iff,
           show ∀ x : E, {y : E | x = y} = {x} from fun x ↦ by ext y; simp [eq_comm],
           measure_singleton, lintegral_zero]

/-- Domain monotonicity of `fractionalKernelMeasure`. -/
theorem fractionalKernelMeasure_mono {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) :
    fractionalKernelMeasure E Ω₁ ≤ fractionalKernelMeasure E Ω₂ :=
  Measure.le_iff.2 fun s hs ↦ by
    rw [fractionalKernelMeasure_def, fractionalKernelMeasure_def, withDensity_apply _ hs,
      withDensity_apply _ hs]
    exact lintegral_mono' (Measure.restrict_mono subset_rfl (Measure.prod_mono
      (Measure.restrict_mono hΩ le_rfl) (Measure.restrict_mono hΩ le_rfl))) le_rfl

/-- `fractionalKernelMeasure E Ω` is `σ`-finite for every subset `Ω ⊆ E`. -/
instance instSigmaFiniteFractionalKernelMeasure (Ω : Set E) :
    SigmaFinite (fractionalKernelMeasure E Ω) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [show fractionalKernelMeasure E Ω = (volume.restrict Ω).prod (volume.restrict Ω) by
      rw [fractionalKernelMeasure_def, Module.finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero]
      simp_rw [ENNReal.rpow_zero]; exact withDensity_one]; infer_instance
  · let μ₀ : Measure (E × E) := (volume.restrict Ω).prod (volume.restrict Ω)
    let B : ℕ → Set (E × E) := fun k ↦ spanningSets μ₀ k ∩ {z | 1 / ((k : ℝ) + 1) ≤ ‖z.1 - z.2‖}
    have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ (measurableSet_spanningSets μ₀ k).inter
      (measurableSet_le measurable_const ((continuous_fst.sub continuous_snd).norm.measurable))
    refine ⟨⟨⟨fun k ↦ {z | z.1 = z.2} ∪ B k, fun _ ↦ trivial, fun k ↦ ?_, ?_⟩⟩⟩
    · refine lt_of_le_of_lt (measure_union_le _ (B k)) ?_
      rw [fractionalKernelMeasure_diagonal_eq_zero Ω, zero_add, fractionalKernelMeasure_def,
        withDensity_apply _ (hB_meas k)]
      set N : ℝ := (Module.finrank ℝ E : ℝ); let C : ℝ≥0∞ := ENNReal.ofReal (((k : ℝ) + 1) ^ N)
      have hbd : ∀ z ∈ B k, ‖z.1 - z.2‖ₑ ^ (-N) ≤ C := fun z hz ↦ by
        have hk : 0 < (k : ℝ) + 1 := by positivity
        have hr : 0 < ‖z.1 - z.2‖ := lt_of_lt_of_le (one_div_pos.2 hk) hz.2
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr, Real.rpow_neg hr.le,
          ← Real.inv_rpow hr.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (inv_nonneg.2 hr.le)
          (by simpa using inv_anti₀ (one_div_pos.2 hk) hz.2) (Nat.cast_nonneg _))
      exact ((setLIntegral_mono' (hB_meas k) hbd).trans_eq (setLIntegral_const (B k) C)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ₀ k)))
    · ext z; simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hdiag : z.1 = z.2; · exact ⟨0, Or.inl hdiag⟩
      obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 ((iUnion_spanningSets μ₀).symm ▸ mem_univ z)
      obtain ⟨k₂, hk₂⟩ := exists_nat_one_div_lt (norm_pos_iff.2 (sub_ne_zero.2 hdiag))
      exact ⟨max k₁ k₂, Or.inr ⟨monotone_spanningSets μ₀ (le_max_left _ _) hk₁,
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_right k₁ k₂) 1)).trans hk₂.le⟩⟩

/-- The `s`-fractional difference quotient `(u z.1 - u z.2) / ‖z.1 - z.2‖ ^ s` on `F × F`. -/
def fractionalDiffQuotient {F : Type*} [NormedAddCommGroup F] (s : ℝ) (u : F → ℝ)
    (z : F × F) : ℝ := (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ s

theorem fractionalDiffQuotient_def {F : Type*} [NormedAddCommGroup F] (s : ℝ) (u : F → ℝ) :
    fractionalDiffQuotient s u = fun z : F × F ↦ (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ s := rfl

@[simp, grind =] theorem fractionalDiffQuotient_apply {F : Type*} [NormedAddCommGroup F]
    (s : ℝ) (u : F → ℝ) (z : F × F) :
    fractionalDiffQuotient s u z = (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ s := rfl

theorem fractionalDiffQuotient_diag {F : Type*} [NormedAddCommGroup F] (s : ℝ)
    (u : F → ℝ) (x : F) : fractionalDiffQuotient s u (x, x) = 0 := by simp

@[simp] theorem fractionalDiffQuotient_zero {F : Type*} [NormedAddCommGroup F] (s : ℝ) :
    fractionalDiffQuotient s (0 : F → ℝ) = 0 := by ext z; simp

@[simp] theorem fractionalDiffQuotient_const {F : Type*} [NormedAddCommGroup F] (s : ℝ) (c : ℝ) :
    fractionalDiffQuotient s (fun _ : F ↦ c) = 0 := by ext z; simp

theorem fractionalDiffQuotient_add {F : Type*} [NormedAddCommGroup F] (s : ℝ) (u v : F → ℝ) :
    fractionalDiffQuotient s (u + v) = fractionalDiffQuotient s u + fractionalDiffQuotient s v := by
  ext z; simp only [fractionalDiffQuotient_apply, Pi.add_apply]; ring

theorem fractionalDiffQuotient_neg {F : Type*} [NormedAddCommGroup F] (s : ℝ) (u : F → ℝ) :
    fractionalDiffQuotient s (-u) = -fractionalDiffQuotient s u := by
  ext z; simp only [fractionalDiffQuotient_apply, Pi.neg_apply]; ring

theorem fractionalDiffQuotient_sub {F : Type*} [NormedAddCommGroup F] (s : ℝ) (u v : F → ℝ) :
    fractionalDiffQuotient s (u - v) = fractionalDiffQuotient s u - fractionalDiffQuotient s v := by
  ext z; simp only [fractionalDiffQuotient_apply, Pi.sub_apply]; ring

theorem fractionalDiffQuotient_smul {F : Type*} [NormedAddCommGroup F] (s : ℝ) (c : ℝ)
    (u : F → ℝ) : fractionalDiffQuotient s (c • u) = c • fractionalDiffQuotient s u := by
  ext z; simp only [fractionalDiffQuotient_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise Lipschitz contraction for `fractionalDiffQuotient`. -/
theorem abs_fractionalDiffQuotient_comp_le {F : Type*} [NormedAddCommGroup F] (s : ℝ)
    {f : ℝ → ℝ} {K : ℝ} (hf : ∀ a b, |f a - f b| ≤ K * |a - b|) (u : F → ℝ) (z : F × F) :
    |fractionalDiffQuotient s (f ∘ u) z| ≤ K * |fractionalDiffQuotient s u z| := by
  simp only [fractionalDiffQuotient_apply, Function.comp_apply, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (z.1 - z.2)) s)]
  by_cases h0 : ‖z.1 - z.2‖ ^ s = 0
  · have hz : z.1 = z.2 := by
      by_contra hne; exact (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) s).ne' h0
    simp [hz]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf (u z.1) (u z.2)) (Real.rpow_nonneg (norm_nonneg _) s)

private lemma aestronglyMeasurable_fractionalDiffQuotient_prod {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    AEStronglyMeasurable (fractionalDiffQuotient s u)
      ((volume.restrict Ω).prod (volume.restrict Ω)) := by
  rw [show fractionalDiffQuotient s u = fun z ↦ (u z.1 - u z.2) * (‖z.1 - z.2‖ ^ s)⁻¹ by
    ext z; simp [div_eq_mul_inv]]
  exact ((hu.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (ν := volume.restrict Ω))).sub
    (hu.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)))).mul
    ((((continuous_fst.sub continuous_snd).norm.measurable).pow_const s).inv.aestronglyMeasurable)

/-- `AEStronglyMeasurable` transfer from `volume.restrict Ω` to `fractionalKernelMeasure E Ω`. -/
theorem aestronglyMeasurable_fractionalDiffQuotient {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω)) :
    AEStronglyMeasurable (fractionalDiffQuotient s u) (fractionalKernelMeasure E Ω) :=
  (aestronglyMeasurable_fractionalDiffQuotient_prod hu).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- Almost-everywhere congruence of `fractionalDiffQuotient` with respect to
`fractionalKernelMeasure E Ω` (valid in every dimension, including `dim E = 0`). -/
theorem fractionalDiffQuotient_congr_ae {s : ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    fractionalDiffQuotient s u =ᵐ[fractionalKernelMeasure E Ω] fractionalDiffQuotient s v :=
  ((((Measure.quasiMeasurePreserving_fst (ν := volume.restrict Ω)).ae_eq_comp h).and
    ((Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)).ae_eq_comp h)).mono
    fun z ⟨h1, h2⟩ ↦ by
      dsimp only [Function.comp_apply] at h1 h2; simp only [fractionalDiffQuotient_apply, h1, h2]
    ).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Fractional Gagliardo–Orlicz modular
`∫ z, Φ |fractionalDiffQuotient s u z| ∂(fractionalKernelMeasure E Ω)`. -/
def fractionalOrliczModular (s : ℝ) (Φ : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) : ℝ :=
  ∫ z, Φ |fractionalDiffQuotient s u z| ∂(fractionalKernelMeasure E Ω)

theorem fractionalOrliczModular_def (s : ℝ) (Φ : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) :
    fractionalOrliczModular s Φ Ω u =
      ∫ z, Φ |fractionalDiffQuotient s u z| ∂(fractionalKernelMeasure E Ω) := rfl

theorem fractionalOrliczModular_congr_ae {s : ℝ} {Φ : ℝ → ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    fractionalOrliczModular s Φ Ω u = fractionalOrliczModular s Φ Ω v :=
  integral_congr_ae ((fractionalDiffQuotient_congr_ae h).mono fun _ hz ↦ by dsimp only; rw [hz])

/-- Fractional Luxemburg–Gagliardo seminorm `[u]_{s,Φ,Ω}`. -/
def fractionalOrliczSeminorm (s : ℝ) (Φ : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) : ℝ :=
  luxemburgNorm Φ (fractionalDiffQuotient s u) (fractionalKernelMeasure E Ω)

theorem fractionalOrliczSeminorm_def (s : ℝ) (Φ : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) :
    fractionalOrliczSeminorm s Φ Ω u =
      luxemburgNorm Φ (fractionalDiffQuotient s u) (fractionalKernelMeasure E Ω) := rfl

theorem fractionalOrliczSeminorm_congr_ae {s : ℝ} {Φ : ℝ → ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    fractionalOrliczSeminorm s Φ Ω u = fractionalOrliczSeminorm s Φ Ω v := by
  rw [fractionalOrliczSeminorm_def, fractionalOrliczSeminorm_def, luxemburgNorm_def,
    luxemburgNorm_def, eLuxemburgNorm_congr_ae (fractionalDiffQuotient_congr_ae h)]

/-- Total fractional Orlicz–Sobolev modular
`fractionalOrliczModular s Φ Ω u + ∫ x in Ω, Φ |u x|`. -/
def fractionalOrliczTotalModular (s : ℝ) (Φ : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) : ℝ :=
  fractionalOrliczModular s Φ Ω u + ∫ x in Ω, Φ |u x|

theorem fractionalOrliczTotalModular_def (s : ℝ) (Φ : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) :
    fractionalOrliczTotalModular s Φ Ω u =
      fractionalOrliczModular s Φ Ω u + ∫ x in Ω, Φ |u x| := rfl

theorem fractionalOrliczTotalModular_congr_ae {s : ℝ} {Φ : ℝ → ℝ} {Ω : Set E} {u v : E → ℝ}
    (h : u =ᵐ[volume.restrict Ω] v) :
    fractionalOrliczTotalModular s Φ Ω u = fractionalOrliczTotalModular s Φ Ω v := by
  rw [fractionalOrliczTotalModular_def, fractionalOrliczTotalModular_def,
    fractionalOrliczModular_congr_ae h,
    integral_congr_ae (h.mono fun _ hx ↦ congrArg (fun t ↦ Φ |t|) hx)]

/-- Lower Simonenko comparison between `fractionalOrliczSeminorm` and `fractionalOrliczModular`. -/
theorem simonenkoLower_fractionalOrliczSeminorm_le_modular {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {φm φp : ℝ} (hφm : 0 < φm) (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp) {Ω : Set E}
    {u : E → ℝ} (hu : MemOrlicz (toYoungFunction Φ) (fractionalDiffQuotient s u)
      (fractionalKernelMeasure E Ω)) :
    simonenkoLower φm φp (fractionalOrliczSeminorm s Φ Ω u) ≤ fractionalOrliczModular s Φ Ω u := by
  rw [fractionalOrliczSeminorm_def, fractionalOrliczModular_def]
  simpa only [Real.norm_eq_abs] using simonenkoLower_luxemburgNorm_le_integral hΦ hφm hφmp hsc hu

/-- Upper Simonenko comparison between `fractionalOrliczModular` and `fractionalOrliczSeminorm`. -/
theorem fractionalOrliczModular_le_simonenkoUpper_seminorm {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {φm φp : ℝ} (hφm : 0 < φm) (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp) {Ω : Set E}
    {u : E → ℝ} (hu : MemOrlicz (toYoungFunction Φ) (fractionalDiffQuotient s u)
      (fractionalKernelMeasure E Ω)) :
    fractionalOrliczModular s Φ Ω u ≤ simonenkoUpper φm φp (fractionalOrliczSeminorm s Φ Ω u) := by
  rw [fractionalOrliczSeminorm_def, fractionalOrliczModular_def]
  simpa only [Real.norm_eq_abs] using integral_le_simonenkoUpper_luxemburgNorm hΦ hφm hφmp hsc hu

/-- Two-sided power comparison for `fractionalOrliczModular` when `[u]_{s,Φ,Ω} ≤ 1`. -/
theorem fractionalOrliczModular_bounds_of_seminorm_le_one {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {φm φp : ℝ} (hφm : 0 < φm) (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp) {Ω : Set E}
    {u : E → ℝ} (hu : MemOrlicz (toYoungFunction Φ) (fractionalDiffQuotient s u)
      (fractionalKernelMeasure E Ω)) (hle : fractionalOrliczSeminorm s Φ Ω u ≤ 1) :
    fractionalOrliczSeminorm s Φ Ω u ^ φp ≤ fractionalOrliczModular s Φ Ω u ∧
      fractionalOrliczModular s Φ Ω u ≤ fractionalOrliczSeminorm s Φ Ω u ^ φm :=
  ⟨simonenkoLower_of_le_one hφm hφmp (luxemburgNorm_nonneg _ _ _) hle ▸
      simonenkoLower_fractionalOrliczSeminorm_le_modular hΦ hφm hφmp hsc hu,
    (fractionalOrliczModular_le_simonenkoUpper_seminorm hΦ hφm hφmp hsc hu).trans_eq
      (simonenkoUpper_of_le_one hφm hφmp (luxemburgNorm_nonneg _ _ _) hle)⟩

/-- Two-sided power comparison for `fractionalOrliczModular` when `1 ≤ [u]_{s,Φ,Ω}`. -/
theorem fractionalOrliczModular_bounds_of_one_le_seminorm {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {φm φp : ℝ} (hφm : 0 < φm) (hφmp : φm ≤ φp) (hsc : HasScalingBounds Φ φm φp) {Ω : Set E}
    {u : E → ℝ} (hu : MemOrlicz (toYoungFunction Φ) (fractionalDiffQuotient s u)
      (fractionalKernelMeasure E Ω)) (hge : 1 ≤ fractionalOrliczSeminorm s Φ Ω u) :
    fractionalOrliczSeminorm s Φ Ω u ^ φm ≤ fractionalOrliczModular s Φ Ω u ∧
      fractionalOrliczModular s Φ Ω u ≤ fractionalOrliczSeminorm s Φ Ω u ^ φp :=
  ⟨simonenkoLower_of_one_le hφmp hge ▸
      simonenkoLower_fractionalOrliczSeminorm_le_modular hΦ hφm hφmp hsc hu,
    (fractionalOrliczModular_le_simonenkoUpper_seminorm hΦ hφm hφmp hsc hu).trans_eq
      (simonenkoUpper_of_one_le hφmp hge)⟩

/-- Membership in the fractional Orlicz–Sobolev class $W^{s,\Phi}(\Omega)$. -/
def MemFractionalOrliczSobolev (s : ℝ) (Φ : ℝ → ℝ) (Ω : Set E) (u : E → ℝ) : Prop :=
  MemOrlicz (toYoungFunction Φ) u (volume.restrict Ω) ∧
    MemOrlicz (toYoungFunction Φ) (fractionalDiffQuotient s u) (fractionalKernelMeasure E Ω)

@[simp, grind =] theorem memFractionalOrliczSobolev_iff {s : ℝ} {Φ : ℝ → ℝ} {Ω : Set E}
    {u : E → ℝ} : MemFractionalOrliczSobolev s Φ Ω u ↔
    MemOrlicz (toYoungFunction Φ) u (volume.restrict Ω) ∧
      MemOrlicz (toYoungFunction Φ) (fractionalDiffQuotient s u) (fractionalKernelMeasure E Ω) :=
  Iff.rfl

theorem MemFractionalOrliczSobolev.congr_ae {s : ℝ} {Φ : ℝ → ℝ} {Ω : Set E} {u v : E → ℝ}
    (hu : MemFractionalOrliczSobolev s Φ Ω u) (h : u =ᵐ[volume.restrict Ω] v) :
    MemFractionalOrliczSobolev s Φ Ω v :=
  ⟨hu.1.congr_ae h, hu.2.congr_ae (fractionalDiffQuotient_congr_ae h)⟩

theorem MemFractionalOrliczSobolev.mono_set {s : ℝ} {Φ : ℝ → ℝ} {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂)
    {u : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω₂ u) :
    MemFractionalOrliczSobolev s Φ Ω₁ u :=
  ⟨memOrlicz_mono_measure (Measure.restrict_mono hΩ le_rfl) hu.1,
    memOrlicz_mono_measure (fractionalKernelMeasure_mono hΩ) hu.2⟩

theorem MemFractionalOrliczSobolev.zero {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (s : ℝ) (Ω : Set E) :
    MemFractionalOrliczSobolev s Φ Ω (0 : E → ℝ) :=
  ⟨MemOrlicz.zero hΦ.isYoungFunction _, by
    simpa [fractionalDiffQuotient_zero] using MemOrlicz.zero hΦ.isYoungFunction _⟩

theorem MemFractionalOrliczSobolev.add {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {s : ℝ} {Ω : Set E}
    {u v : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω u)
    (hv : MemFractionalOrliczSobolev s Φ Ω v) : MemFractionalOrliczSobolev s Φ Ω (u + v) :=
  ⟨hu.1.add hΦ.isYoungFunction hv.1, by
    rw [fractionalDiffQuotient_add]; exact hu.2.add hΦ.isYoungFunction hv.2⟩

theorem MemFractionalOrliczSobolev.neg {Φ : ℝ → ℝ} {s : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : MemFractionalOrliczSobolev s Φ Ω u) : MemFractionalOrliczSobolev s Φ Ω (-u) :=
  ⟨hu.1.neg, by rw [fractionalDiffQuotient_neg]; exact hu.2.neg⟩

theorem MemFractionalOrliczSobolev.sub {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {s : ℝ} {Ω : Set E}
    {u v : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω u)
    (hv : MemFractionalOrliczSobolev s Φ Ω v) : MemFractionalOrliczSobolev s Φ Ω (u - v) :=
  ⟨hu.1.sub hΦ.isYoungFunction hv.1, by
    rw [fractionalDiffQuotient_sub]; exact hu.2.sub hΦ.isYoungFunction hv.2⟩

theorem MemFractionalOrliczSobolev.const_smul {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {s : ℝ}
    {Ω : Set E} (c : ℝ) {u : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω u) :
    MemFractionalOrliczSobolev s Φ Ω (c • u) :=
  ⟨hu.1.const_smul hΦ.isYoungFunction c, by
    rw [fractionalDiffQuotient_smul]; exact hu.2.const_smul hΦ.isYoungFunction c⟩

/-- Existential scaling characterization of `MemFractionalOrliczSobolev`. -/
theorem memFractionalOrliczSobolev_iff_exists_lintegral_lt_top {s : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) {Ω : Set E} {u : E → ℝ} :
    MemFractionalOrliczSobolev s Φ Ω u ↔ MemOrlicz (toYoungFunction Φ) u (volume.restrict Ω) ∧
      ∃ lam > (0 : ℝ), ∫⁻ z, ENNReal.ofReal (Φ (lam * |fractionalDiffQuotient s u z|))
        ∂(fractionalKernelMeasure E Ω) < ∞ := by
  refine and_congr_right fun hu ↦ ?_
  have hmeas := aestronglyMeasurable_fractionalDiffQuotient (s := s) hu.aestronglyMeasurable
  rw [memOrlicz_iff, and_iff_right hmeas]; constructor
  · intro hlt
    let c : ℝ≥0 := (eLuxemburgNorm (toYoungFunction Φ)
      (fractionalDiffQuotient s u) (fractionalKernelMeasure E Ω)).toNNReal + 1
    have hc : 0 < c := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    have hint := (eLuxemburgNorm_le_coe_iff hΦ.isYoungFunction hmeas hc).1 <| by
      rw [← ENNReal.coe_toNNReal hlt.ne, ENNReal.coe_le_coe]
      exact le_add_of_nonneg_right zero_le_one
    refine ⟨(c : ℝ)⁻¹, inv_pos.2 (NNReal.coe_pos.2 hc),
      (lintegral_congr fun z ↦ ?_).trans_lt (hint.trans_lt ENNReal.one_lt_top)⟩
    rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, div_eq_inv_mul]
  · rintro ⟨lam, hlam, hlt⟩
    have hsm : eLuxemburgNorm (toYoungFunction Φ) (lam • fractionalDiffQuotient s u)
        (fractionalKernelMeasure E Ω) < ∞ :=
      eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.isYoungFunction <| by
        rw [orliczModular_def]; refine (lintegral_congr fun z ↦ ?_).trans_lt hlt
        rw [toYoungFunction_apply, Pi.smul_apply, smul_eq_mul, nnNorm_mul, NNReal.coe_mul,
          coe_nnNorm, coe_nnNorm, Real.norm_of_nonneg hlam.le, Real.norm_eq_abs]
    rw [eLuxemburgNorm_const_smul hΦ.isYoungFunction] at hsm
    have hne : ‖lam‖ₑ ≠ 0 := eNorm_ne_zero.2 hlam.ne'
    have hmul := ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hne)) hsm
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hne eNorm_ne_top, one_mul] at hmul

/-- Global `Δ₂` characterization of `MemFractionalOrliczSobolev` for every `lam > 0`. -/
theorem memFractionalOrliczSobolev_iff_forall_lintegral_lt_top {s : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsNFunction Φ) (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {Ω : Set E} {u : E → ℝ} :
    MemFractionalOrliczSobolev s Φ Ω u ↔ MemOrlicz (toYoungFunction Φ) u (volume.restrict Ω) ∧
      ∀ lam > (0 : ℝ), ∫⁻ z, ENNReal.ofReal (Φ (lam * |fractionalDiffQuotient s u z|))
        ∂(fractionalKernelMeasure E Ω) < ∞ := by
  rw [memFractionalOrliczSobolev_iff_exists_lintegral_lt_top hΦ]
  refine and_congr_right fun hu ↦
    ⟨fun hex lam hlam ↦ ?_, fun hall ↦ ⟨1, zero_lt_one, hall 1 zero_lt_one⟩⟩
  have hmem := (memFractionalOrliczSobolev_iff_exists_lintegral_lt_top hΦ).2 ⟨hu, hex⟩
  let c : ℝ≥0 := ⟨lam⁻¹, (inv_pos.2 hlam).le⟩
  have hlt := (eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦ.isYoungFunction hΔ2
    hmem.2.aestronglyMeasurable).1 hmem.2.eLuxemburgNorm_lt_top c (inv_pos.2 hlam)
  refine (lintegral_congr fun z ↦ ?_).trans_lt hlt
  rw [toYoungFunction_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    show (c : ℝ) = lam⁻¹ from rfl, div_inv_eq_mul, mul_comm]

/-- **Bounded Lipschitz functions on bounded measurable sets belong to
`MemFractionalOrliczSobolev`** for every `s ∈ (0, 1)` and every $N$-function `Φ`. -/
theorem memFractionalOrliczSobolev_of_lipschitzOn {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hs0 : 0 < s) (hs1 : s < 1) {K : ℝ≥0} {B : ℝ} {u : E → ℝ}
    (hu_bdd : ∀ x ∈ Ω, |u x| ≤ B) (hu_lip : LipschitzOnWith K u Ω) :
    MemFractionalOrliczSobolev s Φ Ω u := by
  have hu_meas : AEStronglyMeasurable u (volume.restrict Ω) :=
    hu_lip.continuousOn.aestronglyMeasurable hΩ_meas
  have hu_mem : MemOrlicz (toYoungFunction Φ) u (volume.restrict Ω) :=
    memOrlicz_iff.2 ⟨hu_meas, eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.isYoungFunction <| by
      rw [orliczModular_def]
      refine ((lintegral_mono_ae <| (ae_restrict_mem hΩ_meas).mono fun x hx ↦ by
        rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (hΦ.strictMonoOn_Ici.monotoneOn (abs_nonneg _)
          (le_max_right B 0) ((hu_bdd x hx).trans (le_max_left B 0)))).trans_eq
        (lintegral_const _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top))⟩
  refine ⟨hu_mem, memOrlicz_iff.2 ⟨aestronglyMeasurable_fractionalDiffQuotient hu_meas,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.isYoungFunction ?_⟩⟩
  rw [orliczModular_def]
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · simp only [show ∀ z : E × E, toYoungFunction Φ ‖fractionalDiffQuotient s u z‖₊ = 0 from
      fun z ↦ by rw [show z = (z.1, z.1) from Prod.ext rfl (Subsingleton.elim z.2 z.1),
        fractionalDiffQuotient_diag, nnNorm_zero, hΦ.isYoungFunction.map_zero],
      lintegral_zero, ENNReal.zero_lt_top]
  · obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : E)
    let D : ℝ := max (2 * R₀) 1; let M : ℝ := (K : ℝ) * D ^ (1 - s) + 1
    have hM_pos : 0 < M := by positivity
    let C₀ : ℝ := (K : ℝ) * Φ M / M
    have hC₀_nn : 0 ≤ C₀ := div_nonneg (mul_nonneg K.coe_nonneg (hΦ.nonneg M)) hM_pos.le
    set N : ℝ := (Module.finrank ℝ E : ℝ)
    have hN1 : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_le_of_lt Module.finrank_pos
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    let κ : ℝ := (1 - s) / N
    have hκ0 : 0 < κ := div_pos (sub_pos.2 hs1) hN_pos
    have hκ1 : κ ≤ 1 := (div_le_one hN_pos).2 (by linarith)
    have hexp : N * (κ - 1) = 1 - s - N := by
      dsimp [κ]; rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne', mul_one]
    have hΦ_meas : AEMeasurable (fun z ↦ toYoungFunction Φ ‖fractionalDiffQuotient s u z‖₊)
        ((volume.restrict Ω).prod (volume.restrict Ω)) :=
      hΦ.isYoungFunction.measurable.comp_aemeasurable
        (aestronglyMeasurable_fractionalDiffQuotient_prod hu_meas).nnNorm.aemeasurable
    rw [fractionalKernelMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      measurable_fractionalKernelDensity.aemeasurable hΦ_meas]
    have hmem_prod : ∀ᵐ z ∂(volume.restrict Ω).prod (volume.restrict Ω), z ∈ Ω ×ˢ Ω :=
      ((Measure.quasiMeasurePreserving_fst (ν := volume.restrict Ω)).tendsto_ae.eventually
        (ae_restrict_mem hΩ_meas)).and
      ((Measure.quasiMeasurePreserving_snd (μ := volume.restrict Ω)).tendsto_ae.eventually
        (ae_restrict_mem hΩ_meas))
    have hpt : ∀ᵐ z ∂(volume.restrict Ω).prod (volume.restrict Ω),
        (‖z.1 - z.2‖ₑ ^ (-N) * toYoungFunction Φ ‖fractionalDiffQuotient s u z‖₊) ≤
          ENNReal.ofReal C₀ * ‖z.1 - z.2‖ₑ ^ (N * (κ - 1)) := by
      filter_upwards [hmem_prod] with ⟨x, y⟩ ⟨hx, hy⟩
      by_cases hxy : x = y
      · subst hxy; simp [toYoungFunction_apply, hΦ.map_zero]
      · have hr_pos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        have hr_le : ‖x - y‖ ≤ D := (norm_sub_le x y).trans
          ((by linarith [mem_ball_zero_iff.1 (hR₀ hx), mem_ball_zero_iff.1 (hR₀ hy)] :
            ‖x‖ + ‖y‖ ≤ 2 * R₀).trans (le_max_left _ _))
        have hdq_le : |fractionalDiffQuotient s u (x, y)| ≤ (K : ℝ) * ‖x - y‖ ^ (1 - s) := by
          rw [fractionalDiffQuotient_apply, abs_div, abs_of_nonneg (Real.rpow_nonneg hr_pos.le s),
            div_le_iff₀ (Real.rpow_pos_of_pos hr_pos s), mul_assoc, ← Real.rpow_add hr_pos,
            sub_add_cancel, Real.rpow_one]
          simpa [Real.dist_eq, dist_eq_norm] using hu_lip.dist_le_mul x hx y hy
        have hKM_le : (K : ℝ) * ‖x - y‖ ^ (1 - s) ≤ M := by
          dsimp [M]; linarith [mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr_pos.le hr_le (sub_pos.2 hs1).le) K.coe_nonneg]
        have hΦ_bd : Φ |fractionalDiffQuotient s u (x, y)| ≤ C₀ * ‖x - y‖ ^ (1 - s) :=
          (hΦ.strictMonoOn_Ici.monotoneOn (abs_nonneg _)
            (mul_nonneg K.coe_nonneg (Real.rpow_nonneg hr_pos.le _)) hdq_le).trans
            ((hΦ.le_div_mul_of_le (mul_nonneg K.coe_nonneg (Real.rpow_nonneg hr_pos.le _))
              hKM_le hM_pos).trans_eq (by dsimp [C₀]; ring))
        dsimp only; rw [toYoungFunction_apply, coe_nnNorm, Real.norm_eq_abs]
        refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hΦ_bd) _).trans_eq ?_
        rw [ENNReal.ofReal_mul hC₀_nn, ← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr_pos,
          ENNReal.ofReal_rpow_of_pos hr_pos, ← mul_assoc,
          mul_comm (ENNReal.ofReal (‖x - y‖ ^ (-N))), mul_assoc,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_add hr_pos,
          show -N + (1 - s) = N * (κ - 1) by linarith [hexp]]
    refine (lintegral_mono_ae hpt).trans_lt ?_
    have hker : Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ (N * (κ - 1)) :=
      ((continuous_fst.sub continuous_snd).eNorm.measurable).pow_const _
    rw [lintegral_const_mul _ hker, lintegral_prod _ hker.aemeasurable]
    let K₁ : ℝ≥0∞ := ENNReal.ofReal (κ⁻¹ * volume.real (Metric.ball (0 : E) 1) ^ (1 - κ)) *
      volume Ω ^ κ
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (((lintegral_mono fun x ↦
      TauCeti.setLIntegral_enorm_sub_rpow_le hκ0 hκ1 hΩ_meas x).trans_eq
        (lintegral_const K₁)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hκ0.le hΩ_bdd.measure_lt_top.ne))
        (by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top)))

/-- **Smooth $C^1$ (hence $C^2$ and $C^\infty$) functions belong to `MemFractionalOrliczSobolev`**
on every bounded measurable domain `Ω ⊆ E` for `0 < s < 1`. -/
theorem memFractionalOrliczSobolev_of_contDiff {s : ℝ} {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {Ω : Set E} (hΩ_meas : MeasurableSet Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hs0 : 0 < s) (hs1 : s < 1) {n : WithTop ℕ∞} (hn : 1 ≤ n) {u : E → ℝ}
    (hu : ContDiff ℝ n u) : MemFractionalOrliczSobolev s Φ Ω u := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le hn
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : E)
  let B : Set E := Metric.closedBall (0 : E) (max R₀ 0)
  have hΩB : Ω ⊆ B := hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) (max R₀ 0)).exists_bound_of_continuousOn
    hu1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) (max R₀ 0)).exists_bound_of_continuousOn
    (contDiff_one_iff_fderiv.1 hu1).2.continuousOn
  have hlipB : LipschitzOnWith ⟨max M₂ 0, le_max_right _ _⟩ u B :=
    (convex_closedBall (0 : E) (max R₀ 0)).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ ↦ (contDiff_one_iff_fderiv.1 hu1).1 x)
      (fun x hx ↦ NNReal.coe_le_coe.1 <| by
        rw [coe_nnNorm]; exact (hM₂ x hx).trans (le_max_left _ 0))
  exact memFractionalOrliczSobolev_of_lipschitzOn hΦ hΩ_meas hΩ_bdd hs0 hs1
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hM₁ x (hΩB hx)) (hlipB.mono hΩB)

/-- The quotient **fractional Orlicz–Sobolev Banach space** `FractionalOrliczSobolev s Φ Ω`
($W^{s,\Phi}(\Omega)$). -/
structure FractionalOrliczSobolev (s : ℝ) (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] (Ω : Set E) where
  /-- Underlying `OrliczSpace ℝ Φ (volume.restrict Ω)` equivalence class. -/
  toOrlicz : OrliczSpace ℝ Φ (volume.restrict Ω)
  /-- Membership of the `s`-fractional difference quotient in `OrliczSpace`. -/
  memOrlicz_diffQuotient :
    MemOrlicz (toYoungFunction Φ) (fractionalDiffQuotient s toOrlicz) (fractionalKernelMeasure E Ω)

/-- Canonical embedding of a `MemFractionalOrliczSobolev` function into
`FractionalOrliczSobolev s Φ Ω`. -/
def MemFractionalOrliczSobolev.toSpace {s : ℝ} {Φ : ℝ → ℝ} [Fact (IsNFunction Φ)] {Ω : Set E}
    {u : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω u) : FractionalOrliczSobolev s Φ Ω where
  toOrlicz := hu.1.toOrliczSpace u
  memOrlicz_diffQuotient :=
    hu.2.congr_ae (fractionalDiffQuotient_congr_ae (OrliczSpace.coeFn_toOrliczSpace hu.1).symm)

namespace FractionalOrliczSobolev
variable {s : ℝ} {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] {Ω : Set E}
instance instCoeFun : CoeFun (FractionalOrliczSobolev s Φ Ω) (fun _ ↦ E → ℝ) := ⟨fun u ↦ u.toOrlicz⟩

theorem toOrlicz_injective : Function.Injective (toOrlicz : FractionalOrliczSobolev s Φ Ω →
    OrliczSpace ℝ Φ (volume.restrict Ω)) := by rintro ⟨_, _⟩ ⟨_, _⟩ rfl; rfl

@[ext] theorem ext {u v : FractionalOrliczSobolev s Φ Ω}
    (h : (u : E → ℝ) =ᵐ[volume.restrict Ω] v) : u = v := toOrlicz_injective (OrliczSpace.ext h)

theorem memFractionalOrliczSobolev (u : FractionalOrliczSobolev s Φ Ω) :
    MemFractionalOrliczSobolev s Φ Ω u :=
  ⟨OrliczSpace.memOrlicz u.toOrlicz, u.memOrlicz_diffQuotient⟩

theorem coeFn_toSpace {u : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω u) :
    (hu.toSpace : E → ℝ) =ᵐ[volume.restrict Ω] u := OrliczSpace.coeFn_toOrliczSpace hu.1

@[simp] theorem toOrlicz_toSpace {u : E → ℝ} (hu : MemFractionalOrliczSobolev s Φ Ω u) :
    hu.toSpace.toOrlicz = hu.1.toOrliczSpace u := rfl

instance instZero : Zero (FractionalOrliczSobolev s Φ Ω) :=
  ⟨(MemFractionalOrliczSobolev.zero hΦ.out s Ω).toSpace⟩

instance instAdd : Add (FractionalOrliczSobolev s Φ Ω) :=
  ⟨fun u v ↦ ((memFractionalOrliczSobolev u).add hΦ.out (memFractionalOrliczSobolev v)).toSpace⟩

instance instNeg : Neg (FractionalOrliczSobolev s Φ Ω) :=
  ⟨fun u ↦ (memFractionalOrliczSobolev u).neg.toSpace⟩

instance instSub : Sub (FractionalOrliczSobolev s Φ Ω) :=
  ⟨fun u v ↦ ((memFractionalOrliczSobolev u).sub hΦ.out (memFractionalOrliczSobolev v)).toSpace⟩

instance instSMul : SMul ℝ (FractionalOrliczSobolev s Φ Ω) :=
  ⟨fun c u ↦ ((memFractionalOrliczSobolev u).const_smul hΦ.out c).toSpace⟩

instance instNSMul : SMul ℕ (FractionalOrliczSobolev s Φ Ω) := ⟨fun n u ↦ (n : ℝ) • u⟩

instance instZSMul : SMul ℤ (FractionalOrliczSobolev s Φ Ω) := ⟨fun z u ↦ (z : ℝ) • u⟩

@[simp] theorem toOrlicz_zero : (0 : FractionalOrliczSobolev s Φ Ω).toOrlicz = 0 :=
  OrliczSpace.ext ((coeFn_toSpace _).trans OrliczSpace.coeFn_zero.symm)

@[simp] theorem toOrlicz_add (u v : FractionalOrliczSobolev s Φ Ω) :
    (u + v).toOrlicz = u.toOrlicz + v.toOrlicz :=
  OrliczSpace.ext ((coeFn_toSpace _).trans (OrliczSpace.coeFn_add u.toOrlicz v.toOrlicz).symm)

@[simp] theorem toOrlicz_neg (u : FractionalOrliczSobolev s Φ Ω) : (-u).toOrlicz = -u.toOrlicz :=
  OrliczSpace.ext ((coeFn_toSpace _).trans (OrliczSpace.coeFn_neg u.toOrlicz).symm)

@[simp] theorem toOrlicz_sub (u v : FractionalOrliczSobolev s Φ Ω) :
    (u - v).toOrlicz = u.toOrlicz - v.toOrlicz :=
  OrliczSpace.ext ((coeFn_toSpace _).trans (OrliczSpace.coeFn_sub u.toOrlicz v.toOrlicz).symm)

@[simp] theorem toOrlicz_smul (c : ℝ) (u : FractionalOrliczSobolev s Φ Ω) :
    (c • u).toOrlicz = c • u.toOrlicz :=
  OrliczSpace.ext ((coeFn_toSpace _).trans (OrliczSpace.coeFn_smul c u.toOrlicz).symm)

instance instAddCommGroup : AddCommGroup (FractionalOrliczSobolev s Φ Ω) :=
  toOrlicz_injective.addCommGroup toOrlicz toOrlicz_zero toOrlicz_add toOrlicz_neg toOrlicz_sub
    (fun u n ↦ by change ((n : ℝ) • u).toOrlicz = _; rw [toOrlicz_smul, Nat.cast_smul_eq_nsmul])
    (fun u z ↦ by change ((z : ℝ) • u).toOrlicz = _; rw [toOrlicz_smul, Int.cast_smul_eq_zsmul])

instance instModule : Module ℝ (FractionalOrliczSobolev s Φ Ω) :=
  toOrlicz_injective.module ℝ ⟨⟨toOrlicz, toOrlicz_zero⟩, toOrlicz_add⟩ toOrlicz_smul

theorem coeFn_zero : ⇑(0 : FractionalOrliczSobolev s Φ Ω) =ᵐ[volume.restrict Ω] 0 :=
  OrliczSpace.coeFn_zero (E := ℝ) (Φ := Φ) (μ := volume.restrict Ω)

theorem coeFn_add (u v : FractionalOrliczSobolev s Φ Ω) : ⇑(u + v) =ᵐ[volume.restrict Ω] u + v := by
  show ⇑(u + v).toOrlicz =ᵐ[_] ⇑u.toOrlicz + ⇑v.toOrlicz; rw [toOrlicz_add]
  exact OrliczSpace.coeFn_add u.toOrlicz v.toOrlicz

theorem coeFn_neg (u : FractionalOrliczSobolev s Φ Ω) : ⇑(-u) =ᵐ[volume.restrict Ω] -u := by
  show ⇑(-u).toOrlicz =ᵐ[_] -⇑u.toOrlicz; rw [toOrlicz_neg]
  exact OrliczSpace.coeFn_neg u.toOrlicz

theorem coeFn_sub (u v : FractionalOrliczSobolev s Φ Ω) : ⇑(u - v) =ᵐ[volume.restrict Ω] u - v := by
  show ⇑(u - v).toOrlicz =ᵐ[_] ⇑u.toOrlicz - ⇑v.toOrlicz; rw [toOrlicz_sub]
  exact OrliczSpace.coeFn_sub u.toOrlicz v.toOrlicz

theorem coeFn_smul (c : ℝ) (u : FractionalOrliczSobolev s Φ Ω) :
    ⇑(c • u) =ᵐ[volume.restrict Ω] c • ⇑u := by
  show ⇑(c • u).toOrlicz =ᵐ[_] c • ⇑u.toOrlicz; rw [toOrlicz_smul]
  exact OrliczSpace.coeFn_smul c u.toOrlicz

/-- Linear map sending `u ∈ FractionalOrliczSobolev s Φ Ω` to its difference quotient in
`OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω)`. -/
def diffQuotientₗ :
    FractionalOrliczSobolev s Φ Ω →ₗ[ℝ] OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω) where
  toFun u := u.memOrlicz_diffQuotient.toOrliczSpace (fractionalDiffQuotient s u)
  map_add' u v := OrliczSpace.ext <| by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace (u + v).memOrlicz_diffQuotient,
      fractionalDiffQuotient_congr_ae (s := s) (coeFn_add u v),
      OrliczSpace.coeFn_add (u.memOrlicz_diffQuotient.toOrliczSpace (fractionalDiffQuotient s u))
        (v.memOrlicz_diffQuotient.toOrliczSpace (fractionalDiffQuotient s v)),
      OrliczSpace.coeFn_toOrliczSpace u.memOrlicz_diffQuotient,
      OrliczSpace.coeFn_toOrliczSpace v.memOrlicz_diffQuotient] with z h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, h4, h5, fractionalDiffQuotient_add, Pi.add_apply]
  map_smul' c u := OrliczSpace.ext <| by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace (c • u).memOrlicz_diffQuotient,
      fractionalDiffQuotient_congr_ae (s := s) (coeFn_smul c u),
      OrliczSpace.coeFn_smul c
        (u.memOrlicz_diffQuotient.toOrliczSpace (fractionalDiffQuotient s u)),
      OrliczSpace.coeFn_toOrliczSpace u.memOrlicz_diffQuotient] with z h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, h4, fractionalDiffQuotient_smul, Pi.smul_apply]

theorem coeFn_diffQuotientₗ (u : FractionalOrliczSobolev s Φ Ω) :
    ⇑(diffQuotientₗ u) =ᵐ[fractionalKernelMeasure E Ω] fractionalDiffQuotient s u :=
  OrliczSpace.coeFn_toOrliczSpace u.memOrlicz_diffQuotient

@[simp] theorem norm_diffQuotientₗ (u : FractionalOrliczSobolev s Φ Ω) :
    ‖diffQuotientₗ u‖ = fractionalOrliczSeminorm s Φ Ω u :=
  OrliczSpace.norm_toOrliczSpace u.memOrlicz_diffQuotient

instance instNorm : Norm (FractionalOrliczSobolev s Φ Ω) :=
  ⟨fun u ↦ ‖u.toOrlicz‖ + fractionalOrliczSeminorm s Φ Ω u⟩

theorem norm_def (u : FractionalOrliczSobolev s Φ Ω) :
    ‖u‖ = ‖u.toOrlicz‖ + fractionalOrliczSeminorm s Φ Ω u := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (FractionalOrliczSobolev s Φ Ω) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := (norm : FractionalOrliczSobolev s Φ Ω → ℝ)
      map_zero' := by
        rw [norm_def, ← norm_diffQuotientₗ, map_zero, toOrlicz_zero]
        simp only [norm_zero, add_zero]
      neg' := fun u ↦ by
        rw [norm_def, norm_def, ← norm_diffQuotientₗ, ← norm_diffQuotientₗ, map_neg, toOrlicz_neg,
          norm_neg, norm_neg]
      add_le' := fun u v ↦ by
        rw [norm_def, norm_def, norm_def, ← norm_diffQuotientₗ, ← norm_diffQuotientₗ,
          ← norm_diffQuotientₗ, map_add, toOrlicz_add]
        linarith [norm_add_le u.toOrlicz v.toOrlicz,
          norm_add_le (diffQuotientₗ u) (diffQuotientₗ v)]
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        rw [norm_def, ← norm_diffQuotientₗ] at hu
        exact toOrlicz_injective (norm_eq_zero.1 (by
          linarith [norm_nonneg u.toOrlicz, norm_nonneg (diffQuotientₗ u)])) }

instance instNormedSpace : NormedSpace ℝ (FractionalOrliczSobolev s Φ Ω) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, ← norm_diffQuotientₗ, ← norm_diffQuotientₗ, map_smul, toOrlicz_smul,
      norm_smul, norm_smul, mul_add]

/-- Linear map sending `u ∈ FractionalOrliczSobolev s Φ Ω` to `u.toOrlicz`. -/
def toOrliczₗ : FractionalOrliczSobolev s Φ Ω →ₗ[ℝ] OrliczSpace ℝ Φ (volume.restrict Ω) where
  toFun := toOrlicz; map_add' := toOrlicz_add
  map_smul' c u := by rw [RingHom.id_apply]; exact toOrlicz_smul c u

/-- Continuous linear map sending `u ∈ FractionalOrliczSobolev s Φ Ω` to `u.toOrlicz`. -/
def toOrliczCLM : FractionalOrliczSobolev s Φ Ω →L[ℝ] OrliczSpace ℝ Φ (volume.restrict Ω) :=
  LinearMap.mkContinuous toOrliczₗ 1 fun u ↦ by
    change ‖u.toOrlicz‖ ≤ 1 * ‖u‖
    rw [one_mul, norm_def, ← norm_diffQuotientₗ]; linarith [norm_nonneg (diffQuotientₗ u)]

@[simp, grind =] theorem toOrliczCLM_apply (u : FractionalOrliczSobolev s Φ Ω) :
    toOrliczCLM u = u.toOrlicz := rfl

/-- Continuous linear map sending `u ∈ FractionalOrliczSobolev s Φ Ω` to `diffQuotientₗ u`. -/
def diffQuotientCLM :
    FractionalOrliczSobolev s Φ Ω →L[ℝ] OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω) :=
  LinearMap.mkContinuous diffQuotientₗ 1 fun u ↦ by
    rw [one_mul, norm_diffQuotientₗ, norm_def]; linarith [norm_nonneg u.toOrlicz]

@[simp, grind =] theorem diffQuotientCLM_apply (u : FractionalOrliczSobolev s Φ Ω) :
    diffQuotientCLM u = diffQuotientₗ u := rfl

/-- Canonical linear isometric embedding of `FractionalOrliczSobolev s Φ Ω` into the `ℓ¹` product
`WithLp 1 (OrliczSpace ℝ Φ (volume.restrict Ω) × OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))`. -/
def toProdOrliczLI : FractionalOrliczSobolev s Φ Ω →ₗᵢ[ℝ]
    WithLp 1 (OrliczSpace ℝ Φ (volume.restrict Ω) ×
      OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω)) where
  toLinearMap := (WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toLinearEquiv.toLinearMap.comp
    ((toOrliczCLM (s := s) (Φ := Φ) (Ω := Ω)).toLinearMap.prod diffQuotientₗ)
  norm_map' u := by simp [WithLp.prod_norm_eq_of_L1, norm_def]

@[simp, grind =] theorem toProdOrliczLI_fst (u : FractionalOrliczSobolev s Φ Ω) :
    (toProdOrliczLI u).fst = u.toOrlicz := rfl

@[simp, grind =] theorem toProdOrliczLI_snd (u : FractionalOrliczSobolev s Φ Ω) :
    (toProdOrliczLI u).snd = diffQuotientₗ u := rfl

/-- The image of `toProdOrliczLI` is closed in the `ℓ¹`-product of Orlicz spaces (unconditionally,
without assuming `Δ₂`). -/
theorem isClosed_range_toProdOrliczLI :
    IsClosed (Set.range (toProdOrliczLI (s := s) (Φ := Φ) (Ω := Ω))) := by
  rw [← isSeqClosed_iff_isClosed]; intro x p hx hp; choose u hu using hx
  obtain ⟨ns₁, _, hns₁, _, _, hae₁, _, _⟩ := OrliczSpace.exists_subseq_ae_tendsto_and_dominated
    ((((WithLp.fstL 1 ℝ _ _).continuous.tendsto p).comp hp).congr fun n ↦ by
      rw [Function.comp_apply, ← hu n])
  obtain ⟨ns₂, _, hns₂, _, _, hae₂, _, _⟩ := OrliczSpace.exists_subseq_ae_tendsto_and_dominated
    (((((WithLp.sndL 1 ℝ _ _).continuous.tendsto p).comp hp).congr fun n ↦ by
      rw [Function.comp_apply, ← hu n]).comp hns₁.tendsto_atTop)
  have hae_u : ∀ᵐ a ∂volume.restrict Ω, Tendsto (fun k ↦ u (ns₁ (ns₂ k)) a) atTop (𝓝 (p.fst a)) :=
    hae₁.mono fun a ha ↦ ha.comp hns₂.tendsto_atTop
  have hae_dq : ∀ᵐ z ∂fractionalKernelMeasure E Ω, Tendsto
      (fun k ↦ fractionalDiffQuotient s (u (ns₁ (ns₂ k))) z) atTop
        (𝓝 (fractionalDiffQuotient s p.fst z)) :=
    ((((Measure.quasiMeasurePreserving_fst (ν := volume.restrict Ω)).tendsto_ae.eventually
      hae_u).and ((Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict Ω)).tendsto_ae.eventually hae_u)).mono fun z ⟨hz1, hz2⟩ ↦ by
      by_cases hdiag : z.1 = z.2
      · obtain ⟨x, y⟩ := z; dsimp at hdiag; subst hdiag; simp
      · exact (hz1.sub hz2).div_const _).filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hae_eq : fractionalDiffQuotient s p.fst =ᵐ[fractionalKernelMeasure E Ω] p.snd := by
    filter_upwards [hae_dq, hae₂, ae_all_iff.2 fun k ↦ coeFn_diffQuotientₗ (u (ns₁ (ns₂ k)))]
      with z h1 h2 h3
    exact tendsto_nhds_unique h1 (h2.congr fun k ↦ h3 k)
  let u₀ : FractionalOrliczSobolev s Φ Ω :=
    ⟨p.fst, (OrliczSpace.memOrlicz p.snd).congr_ae hae_eq.symm⟩
  exact ⟨u₀, (WithLp.ext_iff 1).2
    (Prod.ext rfl (OrliczSpace.ext ((coeFn_diffQuotientₗ u₀).trans hae_eq)))⟩

/-- **Unconditional Banach completeness of `FractionalOrliczSobolev s Φ Ω`** (without `Δ₂`). -/
instance instCompleteSpace : CompleteSpace (FractionalOrliczSobolev s Φ Ω) :=
  (completeSpace_iff_isComplete_range
    (toProdOrliczLI (s := s) (Φ := Φ) (Ω := Ω)).isometry.isUniformInducing).2
    isClosed_range_toProdOrliczLI.isComplete

/-- **Separability of `FractionalOrliczSobolev s Φ Ω`** under global `Δ₂`. -/
theorem separableSpace_of_satisfiesDelta2 (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) :
    TopologicalSpace.SeparableSpace (FractionalOrliczSobolev s Φ Ω) := by
  have : SeparableSpace (OrliczSpace ℝ Φ (volume.restrict Ω)) :=
    OrliczSpace.separableSpace_of_satisfiesDelta2 hΔ2
  have : SeparableSpace (OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω)) :=
    OrliczSpace.separableSpace_of_satisfiesDelta2 hΔ2
  let e := (WithLp.prodContinuousLinearEquiv 1 ℝ
    (OrliczSpace ℝ Φ (volume.restrict Ω)) (OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))).symm
  have : SeparableSpace (WithLp 1 (OrliczSpace ℝ Φ (volume.restrict Ω) ×
      OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))) :=
    e.surjective.denseRange.separableSpace e.continuous
  have : SecondCountableTopology (WithLp 1 (OrliczSpace ℝ Φ (volume.restrict Ω) ×
      OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))) := UniformSpace.secondCountable_of_separable _
  exact (toProdOrliczLI (s := s) (Φ := Φ) (Ω := Ω)).isometry.isEmbedding.separableSpace

variable (s Φ Ω) in
/-- Closed jet submodule inside the `ℓ²`-product of Orlicz spaces carrying the equivalent
product norm `√(‖u.toOrlicz‖^2 + [u]_{s,Φ,Ω}^2)`. -/
def l2JetSubmodule :
    Submodule ℝ (WithLp 2 (OrliczSpace ℝ Φ (volume.restrict Ω) ×
      OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))) :=
  ((toProdOrliczLI (s := s) (Φ := Φ) (Ω := Ω)).toLinearMap.range).map
    (((WithLp.prodContinuousLinearEquiv 1 ℝ _ _).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm).toLinearEquiv.toLinearMap)

/-- Topological closedness of `l2JetSubmodule s Φ Ω`. -/
theorem isClosed_l2JetSubmodule :
    IsClosed (l2JetSubmodule s Φ Ω : Set (WithLp 2 (OrliczSpace ℝ Φ (volume.restrict Ω) ×
      OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω)))) :=
  (((WithLp.prodContinuousLinearEquiv 1 ℝ (OrliczSpace ℝ Φ (volume.restrict Ω))
    (OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm).toHomeomorph.isClosed_image).2
    isClosed_range_toProdOrliczLI

variable (s Φ Ω) in
/-- Continuous linear equivalence between `FractionalOrliczSobolev s Φ Ω` and `l2JetSubmodule`. -/
def equivL2JetSubmodule : FractionalOrliczSobolev s Φ Ω ≃L[ℝ] l2JetSubmodule s Φ Ω := by
  let e12 := (WithLp.prodContinuousLinearEquiv 1 ℝ (OrliczSpace ℝ Φ (volume.restrict Ω))
    (OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
  exact (toProdOrliczLI (s := s) (Φ := Φ) (Ω := Ω)).equivRange.toContinuousLinearEquiv.trans <|
    ContinuousLinearEquiv.equivOfInverse
      ((e12.toContinuousLinearMap.comp (Submodule.subtypeL _)).codRestrict
        (l2JetSubmodule s Φ Ω) fun y ↦ ⟨y.1, y.2, rfl⟩)
      ((e12.symm.toContinuousLinearMap.comp (Submodule.subtypeL _)).codRestrict _ fun z ↦ by
        rcases z.2 with ⟨w, hw, hwz⟩
        have hwz' : e12 w = z.1 := hwz
        exact (by rw [← hwz', e12.symm_apply_apply] : w = e12.symm z.1) ▸ hw)
      (fun y ↦ Subtype.ext (e12.symm_apply_apply y.1))
      (fun z ↦ Subtype.ext (e12.apply_symm_apply z.1))

/-- Uniform convexity of `l2JetSubmodule s Φ Ω` under Simonenko scaling (`1 < φm ≤ φp`) and
convexity of `t ↦ Φ (√t)`. -/
theorem uniformConvexSpace_l2JetSubmodule {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) (hconv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ Φ (Real.sqrt t))) :
    UniformConvexSpace (l2JetSubmodule s Φ Ω) := by
  have : UniformConvexSpace (OrliczSpace ℝ Φ (volume.restrict Ω)) :=
    OrliczSpace.uniformConvexSpace hφm hφmp hsc hconv
  have : UniformConvexSpace (OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω)) :=
    OrliczSpace.uniformConvexSpace hφm hφmp hsc hconv
  have : UniformConvexSpace (WithLp 2 (OrliczSpace ℝ Φ (volume.restrict Ω) ×
      OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))) :=
    OrliczSpace.uniformConvexSpace_withLp_two_prod
  exact Submodule.uniformConvexSpace _

/-- **Milman–Pettis reflexivity of `FractionalOrliczSobolev s Φ Ω`** under Simonenko scaling
(`1 < φm ≤ φp`) and convexity of `t ↦ Φ (√t)` on `[0, ∞)`. -/
theorem surjective_inclusionInDoubleDual {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) (hconv : ConvexOn ℝ (Set.Ici 0) (fun t ↦ Φ (Real.sqrt t))) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (FractionalOrliczSobolev s Φ Ω)) := by
  have : UniformConvexSpace (l2JetSubmodule s Φ Ω) :=
    uniformConvexSpace_l2JetSubmodule hφm hφmp hsc hconv
  have : CompleteSpace (l2JetSubmodule s Φ Ω) := completeSpace_coe_iff_isComplete.2
    (isClosed_l2JetSubmodule (s := s) (Φ := Φ) (Ω := Ω)).isComplete
  exact (equivL2JetSubmodule s Φ Ω).surjective_inclusionInDoubleDual_iff.2
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

/-- **Weak sequential compactness and modular lower semicontinuity** in
`FractionalOrliczSobolev s Φ Ω` under two-sided Simonenko scaling (`1 < φm ≤ φp`), without assuming
convexity of `t ↦ Φ (√t)`. -/
theorem exists_subseq_weak_tendsto {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) {u : ℕ → FractionalOrliczSobolev s Φ Ω}
    (hbdd : ∃ R, ∀ n, ‖u n‖ ≤ R) :
    ∃ (ns : ℕ → ℕ) (uStar : FractionalOrliczSobolev s Φ Ω), StrictMono ns ∧
      (∀ L : StrongDual ℝ (FractionalOrliczSobolev s Φ Ω),
        Tendsto (fun k ↦ L (u (ns k))) atTop (𝓝 (L uStar))) ∧
      fractionalOrliczTotalModular s Φ Ω uStar ≤
        Filter.liminf (fun k ↦ fractionalOrliczTotalModular s Φ Ω (u (ns k))) atTop := by
  have hφm0 : 0 < φm := lt_trans zero_lt_one hφm
  have hΔ2 : SatisfiesDelta2 (toYoungFunction Φ) := hsc.satisfiesDelta2 hΦ.out hφmp
  have hΔ2c : SatisfiesDelta2 (toYoungFunction (nComplement Φ)) :=
    (hsc.hasScalingBounds_nComplement hΦ.out hφm hφmp).satisfiesDelta2 hΦ.out.nComplement
      (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
  obtain ⟨R₀, hR₀⟩ := hbdd; let R : ℝ := max R₀ 1; have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hb₁_le : ∀ n, ‖(u n).toOrlicz‖ ≤ R := fun n ↦ by
    have h := norm_def (u n); rw [← norm_diffQuotientₗ] at h
    linarith [norm_nonneg (diffQuotientₗ (u n)), (hR₀ n).trans (le_max_left R₀ 1)]
  have hb₂_le : ∀ n, ‖diffQuotientₗ (u n)‖ ≤ R := fun n ↦ by
    have h := norm_def (u n); rw [← norm_diffQuotientₗ] at h
    linarith [norm_nonneg (u n).toOrlicz, (hR₀ n).trans (le_max_left R₀ 1)]
  obtain ⟨ns₁, u₀, hns₁, hw₁⟩ :=
    OrliczSpace.exists_subseq_weakStar_tendsto_of_delta2 hΔ2c ⟨R, hb₁_le⟩
  obtain ⟨ns₂, w₀, hns₂, hw₂⟩ :=
    OrliczSpace.exists_subseq_weakStar_tendsto_of_delta2 hΔ2c ⟨R, fun k ↦ hb₂_le (ns₁ k)⟩
  let ns : ℕ → ℕ := ns₁ ∘ ns₂
  have hw₁' : ∀ v₁ : OrliczSpace ℝ (nComplement Φ) (volume.restrict Ω),
      Tendsto (fun k ↦ ∫ x, ⟪(u (ns k)).toOrlicz x, v₁ x⟫ ∂volume.restrict Ω) atTop
        (𝓝 (∫ x, ⟪u₀ x, v₁ x⟫ ∂volume.restrict Ω)) := fun v₁ ↦ (hw₁ v₁).comp hns₂.tendsto_atTop
  let P := WithLp 1 (OrliczSpace ℝ Φ (volume.restrict Ω) ×
    OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))
  let eP := WithLp.prodContinuousLinearEquiv 1 ℝ
    (OrliczSpace ℝ Φ (volume.restrict Ω)) (OrliczSpace ℝ Φ (fractionalKernelMeasure E Ω))
  let p₀ : P := eP.symm (u₀, w₀)
  have hp_weak : ∀ Λ : StrongDual ℝ P,
      Tendsto (fun k ↦ Λ (toProdOrliczLI (u (ns k)))) atTop (𝓝 (Λ p₀)) := fun Λ ↦ by
    let Λ₁ := Λ.comp (eP.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _))
    let Λ₂ := Λ.comp (eP.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _))
    obtain ⟨v₁, hv₁⟩ := OrliczSpace.exists_orliczPairing_eq_of_delta2 hΔ2 Λ₁
    obtain ⟨v₂, hv₂⟩ := OrliczSpace.exists_orliczPairing_eq_of_delta2 hΔ2 Λ₂
    have hdecomp : ∀ p : P, Λ p = Λ₁ p.fst + Λ₂ p.snd := fun p ↦
      (congrArg Λ (show p = eP.symm (p.fst, 0) + eP.symm (0, p.snd) by
        rw [← map_add]; apply (WithLp.ext_iff 1).2; ext <;> simp [eP])).trans (map_add Λ _ _)
    rw [show Λ p₀ = (∫ x, ⟪u₀ x, v₁ x⟫ ∂volume.restrict Ω) +
      ∫ z, ⟪w₀ z, v₂ z⟫ ∂fractionalKernelMeasure E Ω by rw [hdecomp p₀, ← hv₁, ← hv₂]; rfl]
    exact ((hw₁' v₁).add (hw₂ v₂)).congr fun k ↦ by
      rw [hdecomp (toProdOrliczLI (u (ns k))), toProdOrliczLI_fst, toProdOrliczLI_snd, hv₁, hv₂]
      rfl
  let S : Submodule ℝ P := (toProdOrliczLI (s := s) (Φ := Φ) (Ω := Ω)).toLinearMap.range
  have hp₀_mem : p₀ ∈ S := by
    by_contra hp₀_not
    obtain ⟨Λ, hΛ0, hΛ1⟩ :=
      Submodule.exists_dual_forall_mem_eq_zero_eq_one isClosed_range_toProdOrliczLI hp₀_not
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun k ↦ (hΛ0 _ ⟨u (ns k), rfl⟩).symm) (hΛ1 ▸ hp_weak Λ)
    norm_num at h01
  obtain ⟨uStar, huStar_eq⟩ := hp₀_mem; have huStar_eq' : toProdOrliczLI uStar = p₀ := huStar_eq
  have huStar_fst : uStar.toOrlicz = u₀ := by simpa [p₀, eP] using congrArg WithLp.fst huStar_eq'
  have huStar_snd : diffQuotientₗ uStar = w₀ := by
    simpa [p₀, eP] using congrArg WithLp.snd huStar_eq'
  refine ⟨ns, uStar, hns₁.comp hns₂, fun L ↦ ?_, ?_⟩
  · let eS := (toProdOrliczLI (s := s) (Φ := Φ) (Ω := Ω)).equivRange.toContinuousLinearEquiv
    obtain ⟨Λ, hΛ, _⟩ := exists_extension_norm_eq S (L.comp eS.symm.toContinuousLinearMap)
    have hL_eq : ∀ v : FractionalOrliczSobolev s Φ Ω, L v = Λ (toProdOrliczLI v) := fun v ↦
      ((hΛ ⟨toProdOrliczLI v, v, rfl⟩).trans (congrArg L (eS.symm_apply_apply v))).symm
    rw [hL_eq uStar, huStar_eq']; exact (hp_weak Λ).congr fun k ↦ (hL_eq (u (ns k))).symm
  · have hbd1 : ∀ k, ∫ x, Φ ‖(u (ns k)).toOrlicz x‖ ∂volume.restrict Ω ≤ R ^ φp :=
      fun k ↦ OrliczSpace.integral_orlicz_le_rpow_of_norm_le hφm0 hφmp hsc hR_ge1 (hb₁_le (ns k))
    have hbd2 : ∀ k, ∫ z, Φ ‖diffQuotientₗ (u (ns k)) z‖ ∂fractionalKernelMeasure E Ω ≤ R ^ φp :=
      fun k ↦ OrliczSpace.integral_orlicz_le_rpow_of_norm_le hφm0 hφmp hsc hR_ge1 (hb₂_le (ns k))
    have hlsc1 := (OrliczSpace.integral_le_liminf_of_weakStar
      (u := fun k ↦ (u (ns k)).toOrlicz) (u₀ := uStar.toOrlicz)
      (fun v ↦ by rw [huStar_fst]; exact hw₁' v.1)
      (fun k ↦ OrliczSpace.integrable_comp_norm_of_delta2 hΦ.out hΔ2
        (OrliczSpace.memOrlicz _)) hbd1).2
    have hlsc2 := (OrliczSpace.integral_le_liminf_of_weakStar
      (u := fun k ↦ diffQuotientₗ (u (ns k))) (u₀ := diffQuotientₗ uStar)
      (fun v ↦ by rw [huStar_snd]; exact hw₂ v.1)
      (fun k ↦ OrliczSpace.integrable_comp_norm_of_delta2 hΦ.out hΔ2
        (OrliczSpace.memOrlicz _)) hbd2).2
    have hmod_eq : ∀ v : FractionalOrliczSobolev s Φ Ω,
        ∫ z, Φ ‖diffQuotientₗ v z‖ ∂fractionalKernelMeasure E Ω =
          fractionalOrliczModular s Φ Ω v := fun v ↦
      integral_congr_ae ((coeFn_diffQuotientₗ v).mono fun z hz ↦ by
        simp only [Real.norm_eq_abs]; rw [hz])
    simp_rw [hmod_eq] at hlsc2 hbd2; simp_rw [Real.norm_eq_abs] at hlsc1 hbd1
    rw [fractionalOrliczTotalModular_def]
    exact (add_le_add hlsc2 hlsc1).trans (le_liminf_add
      (isBoundedUnder_of ⟨0, fun _ ↦ integral_nonneg fun _ ↦ hΦ.out.nonneg _⟩)
      (isBoundedUnder_of ⟨R ^ φp, hbd2⟩)
      (isBoundedUnder_of ⟨0, fun _ ↦ integral_nonneg fun _ ↦ hΦ.out.nonneg _⟩)
      (isCoboundedUnder_ge_of_le atTop hbd1))

/-- **Sharp total modular bounds on the unit ball `‖u‖ ≤ 1`**:
`2 ^ (1 - φp) * ‖u‖ ^ φp ≤ fractionalOrliczTotalModular s Φ Ω u ≤ ‖u‖ ^ φm`. -/
theorem totalModular_bounds_of_norm_le_one {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) (u : FractionalOrliczSobolev s Φ Ω) (hu : ‖u‖ ≤ 1) :
    2 ^ (1 - φp) * ‖u‖ ^ φp ≤ fractionalOrliczTotalModular s Φ Ω u ∧
      fractionalOrliczTotalModular s Φ Ω u ≤ ‖u‖ ^ φm := by
  have hφm0 : 0 < φm := lt_trans zero_lt_one hφm
  set a := ‖u.toOrlicz‖; set b := fractionalOrliczSeminorm s Φ Ω u
  have ha0 : 0 ≤ a := norm_nonneg _; have hb0 : 0 ≤ b := luxemburgNorm_nonneg _ _ _
  have hab : a + b = ‖u‖ := (norm_def u).symm
  have hu_low := simonenkoLower_luxemburgNorm_le_integral hΦ.out hφm0 hφmp hsc
    (OrliczSpace.memOrlicz u.toOrlicz)
  have hu_up := integral_le_simonenkoUpper_luxemburgNorm hΦ.out hφm0 hφmp hsc
    (OrliczSpace.memOrlicz u.toOrlicz)
  rw [← OrliczSpace.norm_def, simonenkoLower_of_le_one hφm0 hφmp ha0 (by linarith)] at hu_low
  rw [← OrliczSpace.norm_def, simonenkoUpper_of_le_one hφm0 hφmp ha0 (by linarith)] at hu_up
  simp only [Real.norm_eq_abs] at hu_low hu_up
  obtain ⟨hdq_low, hdq_up⟩ := fractionalOrliczModular_bounds_of_seminorm_le_one hΦ.out hφm0 hφmp
    hsc u.memOrlicz_diffQuotient (by linarith)
  rw [fractionalOrliczTotalModular_def, ← hab]
  exact ⟨(two_rpow_one_sub_mul_add_rpow_le ha0 hb0 (hφm.le.trans hφmp)).trans (by linarith),
    (by linarith : _ ≤ a ^ φm + b ^ φm).trans (rpow_add_rpow_le_add_rpow ha0 hb0 hφm.le)⟩

/-- **Sharp total modular bounds outside the unit ball `1 ≤ ‖u‖`**:
`min (2 ^ (-φm)) (2 ^ (1 - φp)) * ‖u‖ ^ φm ≤ fractionalOrliczTotalModular s Φ Ω u ≤ 2 * ‖u‖ ^ φp`.
-/
theorem totalModular_bounds_of_one_le_norm {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsc : HasScalingBounds Φ φm φp) (u : FractionalOrliczSobolev s Φ Ω) (hu : 1 ≤ ‖u‖) :
    min (2 ^ (-φm)) (2 ^ (1 - φp)) * ‖u‖ ^ φm ≤ fractionalOrliczTotalModular s Φ Ω u ∧
      fractionalOrliczTotalModular s Φ Ω u ≤ 2 * ‖u‖ ^ φp := by
  have hφm0 : 0 < φm := lt_trans zero_lt_one hφm
  have hφp0 : 0 < φp := lt_of_lt_of_le hφm0 hφmp
  set a := ‖u.toOrlicz‖; set b := fractionalOrliczSeminorm s Φ Ω u
  have ha0 : 0 ≤ a := norm_nonneg _; have hb0 : 0 ≤ b := luxemburgNorm_nonneg _ _ _
  have hab : a + b = ‖u‖ := (norm_def u).symm
  have hu_low := simonenkoLower_luxemburgNorm_le_integral hΦ.out hφm0 hφmp hsc
    (OrliczSpace.memOrlicz u.toOrlicz)
  have hu_up := integral_le_simonenkoUpper_luxemburgNorm hΦ.out hφm0 hφmp hsc
    (OrliczSpace.memOrlicz u.toOrlicz)
  rw [← OrliczSpace.norm_def] at hu_low hu_up; simp only [Real.norm_eq_abs] at hu_low hu_up
  have hdq_low := simonenkoLower_fractionalOrliczSeminorm_le_modular hΦ.out hφm0 hφmp hsc
    u.memOrlicz_diffQuotient
  have hdq_up := fractionalOrliczModular_le_simonenkoUpper_seminorm hΦ.out hφm0 hφmp hsc
    u.memOrlicz_diffQuotient
  have hup_part : ∀ {x : ℝ}, 0 ≤ x → x ≤ ‖u‖ → simonenkoUpper φm φp x ≤ ‖u‖ ^ φp :=
    fun {x} hx hl ↦ by
      rcases le_or_gt x 1 with h1 | h1
      · rw [simonenkoUpper_of_le_one hφm0 hφmp hx h1]
        exact (Real.rpow_le_one hx h1 hφm0.le).trans (Real.one_le_rpow hu hφp0.le)
      · rw [simonenkoUpper_of_one_le hφmp h1.le]; exact Real.rpow_le_rpow hx hl hφp0.le
  rw [fractionalOrliczTotalModular_def]
  refine ⟨?_, by linarith [hup_part ha0 (by linarith), hup_part hb0 (by linarith)]⟩
  rcases lt_or_ge (max a b) 1 with hm1 | hm1
  · rw [simonenkoLower_of_le_one hφm0 hφmp ha0 ((le_max_left a b).trans hm1.le)] at hu_low
    rw [simonenkoLower_of_le_one hφm0 hφmp hb0 ((le_max_right a b).trans hm1.le)] at hdq_low
    exact ((mul_le_mul (min_le_right _ _) (Real.rpow_le_rpow_of_exponent_le hu hφmp)
      (Real.rpow_nonneg (by positivity) _) (by positivity)).trans
      (hab ▸ two_rpow_one_sub_mul_add_rpow_le ha0 hb0 (hφm.le.trans hφmp))).trans (by linarith)
  · have hhalf : ‖u‖ / 2 ≤ max a b := by
      rcases le_total a b with h | h <;> [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith
    have hpow := Real.rpow_le_rpow (by positivity) hhalf hφm0.le
    rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two] at hpow
    have hmin : min (2 ^ (-φm)) (2 ^ (1 - φp)) * ‖u‖ ^ φm ≤ (max a b) ^ φm :=
      (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (by positivity) _)).trans hpow
    rcases le_total a b with h | h
    · rw [max_eq_right h] at hm1 hmin; rw [simonenkoLower_of_one_le hφmp hm1] at hdq_low
      linarith [integral_nonneg (μ := volume.restrict Ω)
        (f := fun x ↦ Φ |u x|) fun x ↦ hΦ.out.nonneg |u x|]
    · rw [max_eq_left h] at hm1 hmin; rw [simonenkoLower_of_one_le hφmp hm1] at hu_low
      rw [fractionalOrliczModular_def]
      linarith [integral_nonneg (μ := fractionalKernelMeasure E Ω)
        (f := fun z ↦ Φ |fractionalDiffQuotient s u z|) fun z ↦ hΦ.out.nonneg _]

private lemma nnnorm_compContraction_le {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hlip : ∀ a b, |f a - f b| ≤ |a - b|) (u : FractionalOrliczSobolev s Φ Ω) :
    (∀ x, ‖f (u x)‖₊ ≤ ‖u x‖₊) ∧
      ∀ z, ‖fractionalDiffQuotient s (f ∘ u) z‖₊ ≤ ‖fractionalDiffQuotient s u z‖₊ :=
  ⟨fun x ↦ NNReal.coe_le_coe.1 (by simpa [hf0, coe_nnNorm, Real.norm_eq_abs] using hlip (u x) 0),
    fun z ↦ NNReal.coe_le_coe.1 <| by
      have h := abs_fractionalDiffQuotient_comp_le s (f := f) (K := 1)
        (fun a b ↦ by rw [one_mul]; exact hlip a b) u z
      rw [one_mul] at h; rwa [coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs]⟩

/-- Membership of `f ∘ u` in `MemFractionalOrliczSobolev s Φ Ω` for any `1`-Lipschitz contraction
`f : ℝ → ℝ` fixing `0`. -/
theorem memFractionalOrliczSobolev_compContraction (f : ℝ → ℝ) (hf0 : f 0 = 0)
    (hlip : ∀ a b, |f a - f b| ≤ |a - b|) (u : FractionalOrliczSobolev s Φ Ω) :
    MemFractionalOrliczSobolev s Φ Ω (f ∘ ⇑u) := by
  obtain ⟨hf_le, hdq_le⟩ := nnnorm_compContraction_le hf0 hlip u
  have hlip1 : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq, one_mul] using hlip a b
  have hm1 : MemOrlicz (toYoungFunction Φ) (f ∘ u) (volume.restrict Ω) :=
    memOrlicz_iff.2 ⟨hlip1.continuous.comp_aestronglyMeasurable
      (OrliczSpace.aestronglyMeasurable u.toOrlicz),
      (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone <|
        Eventually.of_forall hf_le).trans_lt (OrliczSpace.eLuxemburgNorm_lt_top u.toOrlicz)⟩
  exact ⟨hm1, memOrlicz_iff.2 ⟨aestronglyMeasurable_fractionalDiffQuotient hm1.aestronglyMeasurable,
    (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone <|
      Eventually.of_forall hdq_le).trans_lt u.memOrlicz_diffQuotient.eLuxemburgNorm_lt_top⟩⟩

/-- Composition of `u : FractionalOrliczSobolev s Φ Ω` with a `1`-Lipschitz scalar contraction
fixing `0`. -/
def compContraction (f : ℝ → ℝ) (hf0 : f 0 = 0) (hlip : ∀ a b, |f a - f b| ≤ |a - b|)
    (u : FractionalOrliczSobolev s Φ Ω) : FractionalOrliczSobolev s Φ Ω :=
  (memFractionalOrliczSobolev_compContraction f hf0 hlip u).toSpace

theorem coeFn_compContraction (f : ℝ → ℝ) (hf0 : f 0 = 0) (hlip : ∀ a b, |f a - f b| ≤ |a - b|)
    (u : FractionalOrliczSobolev s Φ Ω) :
    ⇑(compContraction f hf0 hlip u) =ᵐ[volume.restrict Ω] f ∘ ⇑u :=
  coeFn_toSpace (memFractionalOrliczSobolev_compContraction f hf0 hlip u)

theorem norm_compContraction_le (f : ℝ → ℝ) (hf0 : f 0 = 0) (hlip : ∀ a b, |f a - f b| ≤ |a - b|)
    (u : FractionalOrliczSobolev s Φ Ω) : ‖compContraction f hf0 hlip u‖ ≤ ‖u‖ := by
  obtain ⟨hf_le, hdq_le⟩ := nnnorm_compContraction_le hf0 hlip u
  have h1 : ‖(compContraction f hf0 hlip u).toOrlicz‖ ≤ ‖u.toOrlicz‖ := by
    rw [OrliczSpace.norm_def, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def,
      eLuxemburgNorm_congr_ae (coeFn_compContraction f hf0 hlip u)]
    exact ENNReal.toReal_mono (OrliczSpace.eLuxemburgNorm_ne_top u.toOrlicz)
      (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone <| Eventually.of_forall hf_le)
  have h2 : fractionalOrliczSeminorm s Φ Ω (compContraction f hf0 hlip u) ≤
      fractionalOrliczSeminorm s Φ Ω u := by
    rw [fractionalOrliczSeminorm_congr_ae (coeFn_compContraction f hf0 hlip u),
      fractionalOrliczSeminorm_def, fractionalOrliczSeminorm_def, luxemburgNorm_def,
      luxemburgNorm_def]
    exact ENNReal.toReal_mono u.memOrlicz_diffQuotient.eLuxemburgNorm_lt_top.ne
      (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone <| Eventually.of_forall hdq_le)
  rw [norm_def, norm_def]; linarith

/-- Absolute-value operator `u ↦ |u|` on `FractionalOrliczSobolev s Φ Ω`. -/
def absSpace (u : FractionalOrliczSobolev s Φ Ω) : FractionalOrliczSobolev s Φ Ω :=
  compContraction abs abs_zero
    (fun a b ↦ by simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le a b) u

theorem coeFn_absSpace (u : FractionalOrliczSobolev s Φ Ω) :
    ⇑(absSpace u) =ᵐ[volume.restrict Ω] fun x ↦ |u x| := coeFn_compContraction _ _ _ u

theorem norm_absSpace_le (u : FractionalOrliczSobolev s Φ Ω) : ‖absSpace u‖ ≤ ‖u‖ :=
  norm_compContraction_le _ _ _ u

/-- Total modular contraction under `u ↦ |u|` (assuming global `Δ₂` so both modulars are finite). -/
theorem totalModular_absSpace_le (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    (u : FractionalOrliczSobolev s Φ Ω) :
    fractionalOrliczTotalModular s Φ Ω (absSpace u) ≤ fractionalOrliczTotalModular s Φ Ω u := by
  rw [fractionalOrliczTotalModular_congr_ae (coeFn_absSpace u), fractionalOrliczTotalModular_def,
    fractionalOrliczTotalModular_def, show (∫ x in Ω, Φ (|(|u x|)|)) = ∫ x in Ω, Φ |u x| by
      simp_rw [abs_abs], add_le_add_iff_right, fractionalOrliczModular_def,
    fractionalOrliczModular_def]
  have hi1 := (OrliczSpace.integrable_comp_norm_of_delta2 hΦ.out hΔ2
    (absSpace u).memOrlicz_diffQuotient).congr
    ((fractionalDiffQuotient_congr_ae (coeFn_absSpace u)).mono fun z hz ↦ by
      simp only [Real.norm_eq_abs]; rw [hz])
  have hi2 := OrliczSpace.integrable_comp_norm_of_delta2 hΦ.out hΔ2 u.memOrlicz_diffQuotient
  simp only [Real.norm_eq_abs] at hi2
  refine integral_mono hi1 hi2 fun z ↦ hΦ.out.strictMonoOn_Ici.monotoneOn (abs_nonneg _)
    (abs_nonneg _) ?_
  have h := abs_fractionalDiffQuotient_comp_le s (f := abs) (K := 1)
    (fun a b ↦ by simpa [Real.norm_eq_abs, one_mul] using abs_norm_sub_norm_le a b) u z
  rwa [one_mul] at h

/-- Positive-part truncation `u ↦ u⁺ = max 0 u` on `FractionalOrliczSobolev s Φ Ω`. -/
def posPart (u : FractionalOrliczSobolev s Φ Ω) : FractionalOrliczSobolev s Φ Ω :=
  compContraction (max 0) (max_self 0)
    (fun a b ↦ by cases le_total 0 a <;> cases le_total 0 b <;>
      simp only [max_eq_left, max_eq_right, *] <;> rw [abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_abs_le (a - b)]) u

theorem coeFn_posPart (u : FractionalOrliczSobolev s Φ Ω) :
    ⇑(posPart u) =ᵐ[volume.restrict Ω] fun x ↦ max 0 (u x) := coeFn_compContraction _ _ _ u

theorem norm_posPart_le (u : FractionalOrliczSobolev s Φ Ω) : ‖posPart u‖ ≤ ‖u‖ :=
  norm_compContraction_le _ _ _ u

/-- Pointwise maximum `maxSpace u v = u + (v - u)⁺` on `FractionalOrliczSobolev s Φ Ω`. -/
def maxSpace (u v : FractionalOrliczSobolev s Φ Ω) : FractionalOrliczSobolev s Φ Ω :=
  u + posPart (v - u)

theorem coeFn_maxSpace (u v : FractionalOrliczSobolev s Φ Ω) :
    ⇑(maxSpace u v) =ᵐ[volume.restrict Ω] fun x ↦ max (u x) (v x) := by
  filter_upwards [coeFn_add u (posPart (v - u)), coeFn_posPart (v - u), coeFn_sub v u]
    with x h1 h2 h3
  change (u + posPart (v - u)) x = max (u x) (v x); rw [h1, Pi.add_apply, h2, h3, Pi.sub_apply]
  rcases le_total (u x) (v x) with hle | hle
  · rw [max_eq_right (sub_nonneg.2 hle), max_eq_right hle, add_sub_cancel]
  · rw [max_eq_left (sub_nonpos.2 hle), max_eq_left hle, add_zero]

/-- Membership of a constant function on a bounded domain `Ω` in `MemFractionalOrliczSobolev`. -/
theorem memFractionalOrliczSobolev_const (hΩ : Bornology.IsBounded Ω) (c : ℝ) :
    MemFractionalOrliczSobolev s Φ Ω (fun _ : E ↦ c) :=
  ⟨memOrlicz_iff.2 ⟨aestronglyMeasurable_const,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ.out.isYoungFunction <| by
      rw [orliczModular_def, lintegral_const, Measure.restrict_apply_univ, toYoungFunction_apply]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ.measure_lt_top⟩,
    by rw [fractionalDiffQuotient_const]; exact MemOrlicz.zero hΦ.out.isYoungFunction _⟩

/-- Constant function in `FractionalOrliczSobolev s Φ Ω` on a bounded set `Ω`. -/
def constSpace (hΩ : Bornology.IsBounded Ω) (c : ℝ) : FractionalOrliczSobolev s Φ Ω :=
  (memFractionalOrliczSobolev_const (s := s) (Φ := Φ) hΩ c).toSpace

theorem coeFn_constSpace (hΩ : Bornology.IsBounded Ω) (c : ℝ) :
    ⇑(constSpace (s := s) (Φ := Φ) hΩ c) =ᵐ[volume.restrict Ω] fun _ ↦ c :=
  coeFn_toSpace (memFractionalOrliczSobolev_const (s := s) (Φ := Φ) hΩ c)

/-- Upper barrier truncation `(ε - u)⁺ = max 0 (ε - u)` on a bounded domain `Ω`. -/
def epsSubPosPart (hΩ : Bornology.IsBounded Ω) (ε : ℝ)
    (u : FractionalOrliczSobolev s Φ Ω) : FractionalOrliczSobolev s Φ Ω :=
  posPart (constSpace hΩ ε - u)

theorem coeFn_epsSubPosPart (hΩ : Bornology.IsBounded Ω) (ε : ℝ)
    (u : FractionalOrliczSobolev s Φ Ω) :
    ⇑(epsSubPosPart hΩ ε u) =ᵐ[volume.restrict Ω] fun x ↦ max 0 (ε - u x) := by
  filter_upwards [coeFn_posPart (constSpace hΩ ε - u), coeFn_sub (constSpace hΩ ε) u,
    coeFn_constSpace (s := s) (Φ := Φ) hΩ ε] with x h1 h2 h3
  change (posPart (constSpace hΩ ε - u)) x = _; rw [h1, h2, Pi.sub_apply, h3]

/-- **Smooth ball cutoff in `FractionalOrliczSobolev s Φ Ω`**: around every point `x₀ ∈ Ω` of a
bounded open domain `Ω` (`0 < s < 1`), there exist `R > 0` with `ball x₀ (2 * R) ⊆ Ω` and
`φ ∈ FractionalOrliczSobolev s Φ Ω` taking values in `[0, 1]`, equal to `1` a.e. on `ball x₀ R`
and `0` a.e. on `Ω \ ball x₀ (2 * R)`. -/
theorem exists_cutoff_ball (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hs0 : 0 < s) (hs1 : s < 1) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∃ (R : ℝ) (φ : FractionalOrliczSobolev s Φ Ω), 0 < R ∧ Metric.ball x₀ (2 * R) ⊆ Ω ∧
      (∀ᵐ x ∂volume.restrict Ω, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball x₀ R), φ x = 1) ∧
      (∀ᵐ x ∂volume.restrict (Ω \ Metric.ball x₀ (2 * R)), φ x = 0) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hΩ_open x₀ hx₀
  let R : ℝ := r / 2; have hR_pos : 0 < R := half_pos hr_pos
  have h2R : Metric.ball x₀ (2 * R) ⊆ Ω := by simpa [R, mul_div_cancel₀ r two_ne_zero] using hr_sub
  have : HasContDiffBump E := hasContDiffBump_of_innerProductSpace E
  let f : ContDiffBump x₀ := ⟨R, 2 * R, hR_pos, by linarith⟩
  have hf_mem := memFractionalOrliczSobolev_of_contDiff hΦ.out hΩ_open.measurableSet hΩ_bdd
    hs0 hs1 le_rfl (f.contDiff (n := 1))
  let φ : FractionalOrliczSobolev s Φ Ω := hf_mem.toSpace
  have hφ_ae : (φ : E → ℝ) =ᵐ[volume.restrict Ω] f := coeFn_toSpace hf_mem
  refine ⟨R, φ, hR_pos, h2R, hφ_ae.mono fun x hx ↦ ⟨hx ▸ f.nonneg, hx ▸ f.le_one⟩, ?_, ?_⟩
  · filter_upwards
      [ae_mono (Measure.restrict_mono ((Metric.ball_subset_ball (by linarith)).trans h2R) le_rfl)
        hφ_ae, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hmem
    rw [hx]; exact f.one_of_mem_closedBall (Metric.ball_subset_closedBall hmem)
  · filter_upwards [ae_mono (Measure.restrict_mono sdiff_subset le_rfl) hφ_ae,
      ae_restrict_mem (hΩ_open.measurableSet.diff Metric.isOpen_ball.measurableSet)] with x hx hmem
    rw [hx]; exact f.zero_of_le_dist (not_lt.1 (mt Metric.mem_ball.2 hmem.2))

/-- **Sharpness of the dimensional prefactor in `totalModular_bounds`**: for any `[Nontrivial E]`,
`0 < s < 1`, `1 < p`, and `HasScalingBounds Φ p p`, nonconstant linear profiles on `ball 0 1`
strictly violate `‖u‖ ^ p ≤ fractionalOrliczTotalModular s Φ (ball 0 1) u` in both regimes
`0 < ‖u‖ ≤ 1` and `1 ≤ ‖u‖`. -/
theorem exists_totalModular_lt_norm_rpow [Nontrivial E] (hs0 : 0 < s) (hs1 : s < 1)
    {p : ℝ} (hp : 1 < p) (hsc : HasScalingBounds Φ p p) :
    ∃ u₁ u₂ : FractionalOrliczSobolev s Φ (Metric.ball (0 : E) 1),
      0 < ‖u₁‖ ∧ ‖u₁‖ ≤ 1 ∧
        fractionalOrliczTotalModular s Φ (Metric.ball 0 1) u₁ < ‖u₁‖ ^ p ∧
      1 ≤ ‖u₂‖ ∧
        fractionalOrliczTotalModular s Φ (Metric.ball 0 1) u₂ < ‖u₂‖ ^ p := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  let B₀ : Set E := Metric.ball (0 : E) 1
  have hex_mod : ∀ v : FractionalOrliczSobolev s Φ B₀,
      fractionalOrliczTotalModular s Φ B₀ v =
        fractionalOrliczSeminorm s Φ B₀ v ^ p + ‖v.toOrlicz‖ ^ p := fun v ↦ by
    have h1 := le_antisymm
      ((fractionalOrliczModular_le_simonenkoUpper_seminorm hΦ.out hp0 le_rfl hsc
        v.memOrlicz_diffQuotient).trans_eq (by simp [simonenkoUpper_def]))
      ((by simp [simonenkoLower_def] : fractionalOrliczSeminorm s Φ B₀ v ^ p =
          simonenkoLower p p (fractionalOrliczSeminorm s Φ B₀ v)) ▸
        simonenkoLower_fractionalOrliczSeminorm_le_modular hΦ.out hp0 le_rfl hsc
          v.memOrlicz_diffQuotient)
    have h2 := le_antisymm
      ((integral_le_simonenkoUpper_luxemburgNorm hΦ.out hp0 le_rfl hsc
        (OrliczSpace.memOrlicz v.toOrlicz)).trans_eq
        (by simp [simonenkoUpper_def, ← OrliczSpace.norm_def]))
      ((by simp [simonenkoLower_def] : ‖v.toOrlicz‖ ^ p = simonenkoLower p p ‖v.toOrlicz‖) ▸
        simonenkoLower_luxemburgNorm_le_integral hΦ.out hp0 le_rfl hsc
          (OrliczSpace.memOrlicz v.toOrlicz))
    simp only [Real.norm_eq_abs] at h2; rw [fractionalOrliczTotalModular_def, h1, h2]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); let e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  let f : E → ℝ := innerSL ℝ e₀
  have hf_mem := memFractionalOrliczSobolev_of_contDiff hΦ.out
    (Metric.isOpen_ball (x := (0 : E)) (ε := 1)).measurableSet
    (Metric.isBounded_ball (x := (0 : E)) (r := 1)) hs0 hs1 le_rfl (innerSL ℝ e₀).contDiff
  let u₀ : FractionalOrliczSobolev s Φ B₀ := hf_mem.toSpace
  have hball_sub : ∀ {r : ℝ}, 0 < r → r < 1 / 2 → Metric.ball ((1 / 2 : ℝ) • e₀) r ⊆ B₀ :=
    fun {r} _ hr x hx ↦ mem_ball_zero_iff.2 <| by
      have hx' := dist_eq_norm x ((1 / 2 : ℝ) • e₀) ▸ Metric.mem_ball.1 hx
      have hle := norm_le_insert' x ((1 / 2 : ℝ) • e₀)
      rw [norm_smul, he₀] at hle; norm_num at hx' hle; linarith
  have hf_gt : ∀ {r : ℝ}, 0 < r → r < 1 / 2 →
      ∀ x ∈ Metric.ball ((1 / 2 : ℝ) • e₀) r, 1 / 2 - r < f x := fun {r} _ _ x hx ↦ by
    have hx' := dist_eq_norm x ((1 / 2 : ℝ) • e₀) ▸ Metric.mem_ball.1 hx
    have hval : f x = 1 / 2 + ⟪e₀, x - (1 / 2 : ℝ) • e₀⟫ := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀]
      change ⟪e₀, x⟫ = _; ring
    have hcs := abs_real_inner_le_norm e₀ (x - (1 / 2 : ℝ) • e₀)
    rw [he₀, one_mul] at hcs; linarith [abs_le.1 hcs]
  have ha_pos : 0 < ‖u₀.toOrlicz‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
    have hae0 : f =ᵐ[volume.restrict B₀] 0 :=
      (coeFn_toSpace hf_mem).symm.trans ((norm_eq_zero.1 h0.symm) ▸ OrliczSpace.coeFn_zero)
    have hzero : volume (Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 4)) = 0 := nonpos_iff_eq_zero.1 <| by
      rw [← Measure.restrict_eq_self _ (hball_sub (by norm_num) (by norm_num))]
      exact (measure_mono fun x hx ↦
        (by linarith [hf_gt (by norm_num) (by norm_num) x hx] : f x ≠ 0)).trans_eq (ae_iff.1 hae0)
    exact (Metric.measure_ball_pos volume ((1 / 2 : ℝ) • e₀) (by norm_num)).ne' hzero
  have hb_pos : 0 < fractionalOrliczSeminorm s Φ B₀ u₀ := by
    rw [← norm_diffQuotientₗ]; refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
    have hdq0 : fractionalDiffQuotient s f =ᵐ[fractionalKernelMeasure E B₀] 0 :=
      (fractionalDiffQuotient_congr_ae (coeFn_toSpace hf_mem)).symm.trans
        ((coeFn_diffQuotientₗ u₀).symm.trans ((norm_eq_zero.1 h0.symm) ▸ OrliczSpace.coeFn_zero))
    let B₁ : Set E := Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 8)
    let B₂ : Set E := Metric.ball (0 : E) (1 / 8)
    have hprod_nz : ∀ z ∈ B₁ ×ˢ B₂, fractionalDiffQuotient s f z ≠ 0 ∧ ‖z.1 - z.2‖ ≤ 1 := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hfx : 3 / 8 < f x := by linarith [hf_gt (by norm_num) (by norm_num) x hx]
      have hcs := abs_real_inner_le_norm e₀ y; rw [he₀, one_mul] at hcs
      have hfy : f y < 1 / 8 := by
        change ⟪e₀, y⟫ < _; linarith [abs_le.1 hcs, mem_ball_zero_iff.1 hy]
      have hxy : x ≠ y := fun h ↦ by subst h; linarith
      have hx' := dist_eq_norm x ((1 / 2 : ℝ) • e₀) ▸ Metric.mem_ball.1 hx
      have hxn := norm_le_insert' x ((1 / 2 : ℝ) • e₀)
      rw [norm_smul, he₀] at hxn; norm_num at hx' hxn
      exact ⟨div_ne_zero (by linarith)
        (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) s).ne',
        by linarith [norm_sub_le x y, mem_ball_zero_iff.1 hy]⟩
    have hm_zero : fractionalKernelMeasure E B₀ (B₁ ×ˢ B₂) = 0 :=
      measure_mono_null (fun z hz ↦ (hprod_nz z hz).1) (ae_iff.1 hdq0)
    have hmp : MeasurableSet (B₁ ×ˢ B₂) :=
      Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
    rw [fractionalKernelMeasure_def, withDensity_apply _ hmp] at hm_zero
    have hden_ge1 : ∀ z ∈ B₁ ×ˢ B₂, (1 : ℝ≥0∞) ≤ ‖z.1 - z.2‖ₑ ^ (-(Module.finrank ℝ E : ℝ)) :=
      fun z hz ↦ by
        have hr_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by
          have hpair : z = (z.1, z.1) := Prod.ext rfl h.symm
          have hne := (hprod_nz z hz).1
          rw [hpair, fractionalDiffQuotient_diag] at hne; exact hne rfl)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hr_pos, Real.rpow_neg hr_pos.le,
          ENNReal.one_le_ofReal]
        simpa using inv_anti₀ (Real.rpow_pos_of_pos hr_pos _)
          (Real.rpow_le_one hr_pos.le (hprod_nz z hz).2 (Nat.cast_nonneg _))
    have hprod_pos : 0 < ((volume.restrict B₀).prod (volume.restrict B₀)) (B₁ ×ˢ B₂) := by
      rw [Measure.prod_prod, Measure.restrict_eq_self _ (hball_sub (by norm_num) (by norm_num)),
        Measure.restrict_eq_self _ (Metric.ball_subset_ball (by norm_num))]
      exact ENNReal.mul_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
        (Metric.measure_ball_pos volume _ (by norm_num)).ne'
    exact hprod_pos.not_ge (setLIntegral_one (B₁ ×ˢ B₂) ▸
      (setLIntegral_mono' hmp hden_ge1).trans_eq hm_zero)
  have hstrict : ∀ {c : ℝ}, 0 < c →
      fractionalOrliczTotalModular s Φ (Metric.ball 0 1) (⇑(c • u₀)) < ‖c • u₀‖ ^ p :=
    fun {c} hc ↦ by
      set v : FractionalOrliczSobolev s Φ B₀ := c • u₀
      set a := ‖v.toOrlicz‖; set b := fractionalOrliczSeminorm s Φ B₀ (⇑v)
      have ha : 0 < a := by
        dsimp [a, v]; rw [toOrlicz_smul, norm_smul, Real.norm_of_nonneg hc.le]; positivity
      have hb : 0 < b := by
        dsimp [b, v]
        rw [← norm_diffQuotientₗ (c • u₀), map_smul, norm_smul, Real.norm_of_nonneg hc.le,
          norm_diffQuotientₗ]; positivity
      have hlt : ∀ {x : ℝ}, 0 < x → x < a + b → x ^ p < x * (a + b) ^ (p - 1) := fun {x} hx hl ↦ by
        rw [show x ^ p = x * x ^ (p - 1) by
          rw [← Real.rpow_one_add' hx.le (by linarith), add_sub_cancel]]
        exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hl (sub_pos.2 hp)) hx
      rw [hex_mod v, norm_def v]
      calc b ^ p + a ^ p < a * (a + b) ^ (p - 1) + b * (a + b) ^ (p - 1) := by
            linarith [hlt ha (by linarith), hlt hb (by linarith)]
        _ = (a + b) ^ p := by
          rw [← add_mul, ← Real.rpow_one_add' (by positivity) (by linarith), add_sub_cancel]
  have hu₀_pos : 0 < ‖u₀‖ := by rw [norm_def]; linarith
  let c₁ : ℝ := (2 * ‖u₀‖)⁻¹; let c₂ : ℝ := 2 * ‖u₀‖⁻¹
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hn₁ : ‖c₁ • u₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc₁.le]; dsimp [c₁]; field_simp [hu₀_pos.ne']
  have hn₂ : ‖c₂ • u₀‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc₂.le]; dsimp [c₂]; field_simp [hu₀_pos.ne']
  exact ⟨c₁ • u₀, c₂ • u₀, by linarith, by linarith, hstrict hc₁, by linarith, hstrict hc₂⟩

private lemma totalModular_eq_modularFunctional_sum (u : FractionalOrliczSobolev s Φ Ω) :
    fractionalOrliczTotalModular s Φ Ω u =
      OrliczSpace.modularFunctional Φ (fractionalKernelMeasure E Ω) (diffQuotientCLM u) +
        OrliczSpace.modularFunctional Φ (volume.restrict Ω) (toOrliczCLM u) := by
  rw [fractionalOrliczTotalModular_def, fractionalOrliczModular_def,
    OrliczSpace.modularFunctional_def, OrliczSpace.modularFunctional_def, diffQuotientCLM_apply,
    toOrliczCLM_apply]
  congr 1; exact (integral_congr_ae ((coeFn_diffQuotientₗ u).mono fun z hz ↦ by rw [hz])).symm

/-- **Fréchet differentiability of `fractionalOrliczTotalModular`** on
`FractionalOrliczSobolev s Φ Ω`. -/
theorem hasFDerivAt_totalModular {a : ℝ → ℝ} (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u : FractionalOrliczSobolev s Φ Ω) :
    HasFDerivAt (fun w : FractionalOrliczSobolev s Φ Ω ↦ fractionalOrliczTotalModular s Φ Ω w)
      (((OrliczSpace.orliczPairing (E := ℝ) (Φ := Φ) (μ := fractionalKernelMeasure E Ω)).flip
          (OrliczSpace.nemytskii ha hΦ_eq hφm hφmp hsim (diffQuotientCLM u))).comp diffQuotientCLM +
        ((OrliczSpace.orliczPairing (E := ℝ) (Φ := Φ) (μ := volume.restrict Ω)).flip
          (OrliczSpace.nemytskii ha hΦ_eq hφm hφmp hsim (toOrliczCLM u))).comp toOrliczCLM) u := by
  rw [show (fun w : FractionalOrliczSobolev s Φ Ω ↦ fractionalOrliczTotalModular s Φ Ω w) =
    fun w ↦ OrliczSpace.modularFunctional Φ (fractionalKernelMeasure E Ω) (diffQuotientCLM w) +
      OrliczSpace.modularFunctional Φ (volume.restrict Ω) (toOrliczCLM w) from
      funext totalModular_eq_modularFunctional_sum]
  exact ((OrliczSpace.hasFDerivAt_modularFunctional ha hΦ_eq hφm hφmp hsim
    (diffQuotientCLM u)).comp u diffQuotientCLM.hasFDerivAt).add
    ((OrliczSpace.hasFDerivAt_modularFunctional ha hΦ_eq hφm hφmp hsim
      (toOrliczCLM u)).comp u toOrliczCLM.hasFDerivAt)

/-- **$C^1$ Fréchet smoothness of `fractionalOrliczTotalModular`** on
`FractionalOrliczSobolev s Φ Ω`. -/
theorem contDiff_totalModular {a : ℝ → ℝ} (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) :
    ContDiff ℝ 1
      (fun w : FractionalOrliczSobolev s Φ Ω ↦ fractionalOrliczTotalModular s Φ Ω w) := by
  rw [show (fun w : FractionalOrliczSobolev s Φ Ω ↦ fractionalOrliczTotalModular s Φ Ω w) =
    (OrliczSpace.modularFunctional Φ (fractionalKernelMeasure E Ω) ∘ diffQuotientCLM) +
      (OrliczSpace.modularFunctional Φ (volume.restrict Ω) ∘ toOrliczCLM) from
      funext totalModular_eq_modularFunctional_sum]
  exact ((OrliczSpace.contDiff_modularFunctional ha hΦ_eq hφm hφmp hsim).comp
    diffQuotientCLM.contDiff).add
    ((OrliczSpace.contDiff_modularFunctional ha hΦ_eq hφm hφmp hsim).comp toOrliczCLM.contDiff)

/-- **Explicit integral formula for the Fréchet derivative of `fractionalOrliczTotalModular`**. -/
theorem fderiv_totalModular_apply {a : ℝ → ℝ} (ha : IsNFunctionDensity a)
    (hΦ_eq : Φ = nFunctionOfDensity a) {φm φp : ℝ} (hφm : 1 < φm) (hφmp : φm ≤ φp)
    (hsim : HasSimonenkoBounds a Φ φm φp) (u v : FractionalOrliczSobolev s Φ Ω) :
    fderiv ℝ (fun w : FractionalOrliczSobolev s Φ Ω ↦ fractionalOrliczTotalModular s Φ Ω w) u v =
      (∫ z, (fractionalDiffQuotient s u z * a |fractionalDiffQuotient s u z|) *
          fractionalDiffQuotient s v z ∂fractionalKernelMeasure E Ω) +
        ∫ x in Ω, (u x * a |u x|) * v x := by
  rw [(hasFDerivAt_totalModular ha hΦ_eq hφm hφmp hsim u).fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
    OrliczSpace.orliczPairing_apply, OrliczSpace.orliczPairing_apply]
  congr 1
  · exact integral_congr_ae <| by
      filter_upwards [OrliczSpace.coeFn_nemytskii ha hΦ_eq hφm hφmp hsim (diffQuotientCLM u),
        coeFn_diffQuotientₗ u, coeFn_diffQuotientₗ v] with z hnem hu hv
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hnem,
        diffQuotientCLM_apply, diffQuotientCLM_apply, hu, hv]
  · exact integral_congr_ae <| by
      filter_upwards
        [OrliczSpace.coeFn_nemytskii ha hΦ_eq hφm hφmp hsim (toOrliczCLM u)] with x hnem
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, hnem,
        toOrliczCLM_apply, toOrliczCLM_apply]

end FractionalOrliczSobolev
end FractionalOrliczSobolevTheory
end MeasureTheory
