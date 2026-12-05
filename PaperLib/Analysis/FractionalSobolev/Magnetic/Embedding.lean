module

public import PaperLib.Analysis.FractionalSobolev.Magnetic.DirichletSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Principal Eigenvalue, Non-Magnetic Equivalence, and Compact Dirichlet Embeddings

For a finite-dimensional real inner product space `E` of dimension `n = Module.finrank ℝ E` with
Lebesgue measure `volume`, domain `Ω : Set E`, fractional order `0 < s < 1`, and magnetic vector
potential `A : E → E`, this module develops the spectral, equivalence, and embedding theory of
`PaperLib.MagneticSobolev.MagneticFracDirichlet Ω s A` (`X_{0, A}(Ω)`):

1. **Principal Dirichlet eigenvalue (`firstEigenvalue`)**:
   `λ₁(Ω, s, A) = sInf {‖u‖² / ‖u.toLp‖² | u ≠ 0}` is strictly positive on bounded `Ω` when
   `Nontrivial (MagneticFracDirichlet Ω s A)` (`firstEigenvalue_pos`), satisfies
   `firstEigenvalue Ω s A * ‖u.toLp‖² ≤ ‖u‖²` (`firstEigenvalue_mul_norm_toLp_sq_le`), and obeys
   `firstEigenvalue Ω s 0 ≤ firstEigenvalue Ω s A` (`firstEigenvalue_zero_le`).
2. **Non-magnetic equivalence and smooth compactly supported lifting**:
   when `Ω` is bounded and `PaperLib.MeasureTheory.LocallyEssBounded A volume`, comparing magnetic
   and non-magnetic Gagliardo integrands yields continuous projections `reSobolevCLM`,
   `imSobolevCLM` into `zeroOutsideSubmodule E s Ω`, the converse lift `ofRealZeroOutsideMag`,
   two-sided norm equivalence `exists_norm_sq_equiv_re_im_sobolev`, smooth compact support lifting
   `ofCompactSupport`, and `nontrivial_of_isOpen_nonempty` on nonempty open bounded sets.
3. **Continuous & compact Sobolev embeddings, dominated subsequence, and principal eigenfunction**:
   for `2 * s < dim E` on bounded `Ω`:
   - Continuous embedding `toLpQCLM` into `Lp ℂ (ENNReal.ofReal q) (volume.restrict Ω)` for
     `1 ≤ q ≤ 2^*_s` and arbitrary `A : E → E`.
   - Under `PaperLib.MeasureTheory.LocallyEssBounded A volume` and `1 ≤ q < 2^*_s`: weak-to-strong
     convergence `tendsto_toLpQCLM_of_weak`, compactness `isCompactOperator_toLpQCLM`, simultaneous
     multi-exponent dominated subsequence `exists_weak_and_strong_lp_subseq`, and principal
     eigenfunction attainment `exists_principalEigenfunction`.
   - On `Ω = Set.univ`, translation non-compactness `exists_bounded_not_compact_univ`.

## Main declarations

* `PaperLib.MagneticSobolev.MagneticFracDirichlet.firstEigenvalue`, `.firstEigenvalue_def`,
  `.firstEigenvalue_pos`,
  `.firstEigenvalue_mul_norm_toLp_sq_le`, `.norm_toLp_le_inv_sqrt_firstEigenvalue_mul_norm`,
  `.norm_restrictL2_le_inv_sqrt_firstEigenvalue_mul_norm`, `.firstEigenvalue_zero_le`.
* `PaperLib.MagneticSobolev.MagneticFracDirichlet.reSobolevCLM`, `.reSobolevCLM_toLp`,
  `.reSobolevCLM_mem_zeroOutsideSubmodule`, `.imSobolevCLM`, `.imSobolevCLM_toLp`,
  `.imSobolevCLM_mem_zeroOutsideSubmodule`, `.ofRealZeroOutsideMag`, `.ofRealZeroOutsideMag_toLp`,
  `.exists_norm_sq_equiv_re_im_sobolev`, `.ofCompactSupport`, `.ofCompactSupport_toLp_ae`,
  `.nontrivial_of_isOpen_nonempty`.
* `PaperLib.MagneticSobolev.MagneticFracDirichlet.nontrivial_of_two_mul_lt_finrank`, `.toLpQCLM`,
  `.coeFn_toLpQCLM`,
  `.tendsto_toLpQCLM_of_weak`, `.isCompactOperator_toLpQCLM`, `.exists_weak_and_strong_lp_subseq`,
  `.exists_principalEigenfunction`, `.exists_bounded_not_compact_univ`.
-/

public section

noncomputable section

namespace PaperLib.MagneticSobolev.MagneticFracDirichlet

open Filter _root_.MeasureTheory Metric Set TopologicalSpace TauCeti
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private theorem norm_toLp_pos_of_ne_zero {Ω : Set E} {s : ℝ} {A : E → E}
    {u : MagneticFracDirichlet Ω s A} (hu : u ≠ 0) : 0 < ‖u.toLp‖ :=
  norm_pos_iff.mpr fun h0 ↦ hu (toLp_injective (h0.trans toLp_zero.symm))

private theorem ofReal_lp_norm_sq_eq {F : Type*} [NormedAddCommGroup F]
    (g : Lp F 2 (volume : Measure E)) : ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ x : E, ‖g x‖ₑ ^ 2 := by
  have heq : eLpNorm g 2 (volume : Measure E) ^ 2 = ∫⁻ x : E, ‖g x‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g)]
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g), heq]

/-! ### Part 1: Principal Magnetic Fractional Dirichlet Eigenvalue -/

section FirstEigenvalue

variable [Nontrivial E]

/-- The principal Dirichlet eigenvalue `λ₁(Ω, s, A)` of `(-Δ)_A^s` on `X_{0, A}(Ω)`, defined as
the infimum of the Rayleigh quotient `‖u‖ ^ 2 / ‖u.toLp‖ ^ 2` over nonzero `u`. -/
def firstEigenvalue (Ω : Set E) (s : ℝ) (A : E → E) : ℝ :=
  sInf ((fun u : MagneticFracDirichlet Ω s A ↦ ‖u‖ ^ 2 / ‖u.toLp‖ ^ 2) '' {u | u ≠ 0})

/-- Definitional formula for `MagneticFracDirichlet.firstEigenvalue`. -/
theorem firstEigenvalue_def (Ω : Set E) (s : ℝ) (A : E → E) :
    firstEigenvalue Ω s A =
      sInf ((fun u : MagneticFracDirichlet Ω s A ↦ ‖u‖ ^ 2 / ‖u.toLp‖ ^ 2) '' {u | u ≠ 0}) := by
  rfl

private theorem bddBelow_rayleigh (Ω : Set E) (s : ℝ) (A : E → E) :
    BddBelow ((fun u : MagneticFracDirichlet Ω s A ↦ ‖u‖ ^ 2 / ‖u.toLp‖ ^ 2) '' {u | u ≠ 0}) :=
  ⟨0, by rintro _ ⟨u, -, rfl⟩; positivity⟩

/-- **Positivity of the principal eigenvalue**: when `E` is nontrivial, `0 < s < 1`, `Ω` is
bounded, and `MagneticFracDirichlet Ω s A` is nontrivial, `0 < firstEigenvalue Ω s A`. -/
theorem firstEigenvalue_pos {Ω : Set E} {s : ℝ} {A : E → E} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω) [Nontrivial (MagneticFracDirichlet Ω s A)] :
    0 < firstEigenvalue Ω s A := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_toLp_sq_le_norm_sq hs₀ hs₁ hΩ
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : MagneticFracDirichlet Ω s A)
  refine lt_of_lt_of_le (inv_pos.mpr hC_pos) ?_
  rw [firstEigenvalue_def]; refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [le_div_iff₀ (sq_pos_of_pos (norm_toLp_pos_of_ne_zero hu))]
  calc C⁻¹ * ‖u.toLp‖ ^ 2 ≤ C⁻¹ * (C * ‖u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hC A u) (inv_nonneg.mpr hC_pos.le)
    _ = ‖u‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]

/-- **Sharp Rayleigh lower bound**: for every `u : MagneticFracDirichlet Ω s A`,
`firstEigenvalue Ω s A * ‖u.toLp‖ ^ 2 ≤ ‖u‖ ^ 2`. -/
theorem firstEigenvalue_mul_norm_toLp_sq_le {Ω : Set E} {s : ℝ} {A : E → E}
    (u : MagneticFracDirichlet Ω s A) : firstEigenvalue Ω s A * ‖u.toLp‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (le_div_iff₀ (sq_pos_of_pos (norm_toLp_pos_of_ne_zero hu))).mp
      (csInf_le (bddBelow_rayleigh Ω s A) ⟨u, hu, rfl⟩)

/-- Optimal Poincaré norm bound `‖u.toLp‖ ≤ (Real.sqrt (firstEigenvalue Ω s A))⁻¹ * ‖u‖`. -/
theorem norm_toLp_le_inv_sqrt_firstEigenvalue_mul_norm {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    [Nontrivial (MagneticFracDirichlet Ω s A)] (u : MagneticFracDirichlet Ω s A) :
    ‖u.toLp‖ ≤ (Real.sqrt (firstEigenvalue Ω s A))⁻¹ * ‖u‖ := by
  have hlam : 0 < firstEigenvalue Ω s A := firstEigenvalue_pos hs₀ hs₁ hΩ
  refine le_of_sq_le_sq ?_ (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg u))
  rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le]
  calc ‖u.toLp‖ ^ 2 = (firstEigenvalue Ω s A)⁻¹ * (firstEigenvalue Ω s A * ‖u.toLp‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]
    _ ≤ (firstEigenvalue Ω s A)⁻¹ * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (firstEigenvalue_mul_norm_toLp_sq_le u) (inv_nonneg.mpr hlam.le)

/-- Restricted `L²(Ω; ℂ)` form of the optimal Poincaré norm bound. -/
theorem norm_restrictL2_le_inv_sqrt_firstEigenvalue_mul_norm {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    [Nontrivial (MagneticFracDirichlet Ω s A)] (u : MagneticFracDirichlet Ω s A) :
    ‖u.restrictL2‖ ≤ (Real.sqrt (firstEigenvalue Ω s A))⁻¹ * ‖u‖ := by
  rw [norm_restrictL2]; exact norm_toLp_le_inv_sqrt_firstEigenvalue_mul_norm hs₀ hs₁ hΩ u

/-- **Diamagnetic spectral lower bound**: `firstEigenvalue Ω s 0 ≤ firstEigenvalue Ω s A`. -/
theorem firstEigenvalue_zero_le {Ω : Set E} {s : ℝ} {A : E → E} (hs₀ : 0 < s) (hs₁ : s < 1)
    [Nontrivial (MagneticFracDirichlet Ω s A)] :
    firstEigenvalue Ω s (0 : E → E) ≤ firstEigenvalue Ω s A := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : MagneticFracDirichlet Ω s A)
  rw [firstEigenvalue_def Ω s A]; refine le_csInf ⟨_, ⟨u₀, hu₀, rfl⟩⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  set v : MagneticFracDirichlet Ω s (0 : E → E) := u.absDirichlet hs₀ hs₁
  have hv_ne : v ≠ 0 := fun h0 ↦ hu <| toLp_injective <| norm_eq_zero.mp <| by
    have hvn : ‖v.toLp‖ = ‖u.toLp‖ := norm_absDirichlet_toLp hs₀ hs₁ u
    rw [← hvn, h0, toLp_zero, norm_zero]
  refine (csInf_le (bddBelow_rayleigh Ω s (0 : E → E)) ⟨v, hv_ne, rfl⟩).trans ?_
  change ‖v‖ ^ 2 / ‖v.toLp‖ ^ 2 ≤ ‖u‖ ^ 2 / ‖u.toLp‖ ^ 2
  rw [norm_absDirichlet_toLp hs₀ hs₁ u]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg v) (norm_absDirichlet_le hs₀ hs₁ u) 2) (sq_nonneg _)
end FirstEigenvalue

/-! ### Part 2: Non-Magnetic Equivalence and Smooth Compact Support Lifting -/

section NonMagneticEquivalence
private theorem norm_compLp_le_of_opNorm_le_one (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure E)) : ‖L.compLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [L.coeFn_compLp f] with x hx
  rw [hx]; exact (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

private theorem memLp_magneticDiffFun_of_lintegral_lt_top {s : ℝ} {A : E → E}
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) {f : Lp ℂ 2 (volume : Measure E)}
    (hlt : (∫⁻ p : E × E,
        ‖f p.1 - magneticPhase A p.1 p.2 * f p.2‖ₑ ^ 2 /
          ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
      ∂((volume : Measure E).prod (volume : Measure E))) < ⊤) :
    MemLp (magneticDiffFun s A f) 2 ((volume : Measure E).prod (volume : Measure E)) := by
  have hmeas := aestronglyMeasurable_magneticDiffFun s hA.aestronglyMeasurable
    (Lp.aestronglyMeasurable f)
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  have hpt : ∀ p : E × E, ‖magneticDiffFun s A f p‖ₑ ^ 2 =
      ‖f p.1 - magneticPhase A p.1 p.2 * f p.2‖ₑ ^ 2 /
        ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := fun ⟨x, y⟩ ↦ by
    dsimp only; by_cases hxy : x = y
    · subst hxy; simp [magneticDiffFun_diag]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hden : 0 < ‖x - y‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) := Real.rpow_pos_of_pos hpos _
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_magneticDiffFun_sq s A f hxy,
        ← ofReal_norm (x - y), ENNReal.ofReal_rpow_of_pos hpos,
        ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hden) ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hden.le, mul_div_cancel₀ _ hden.ne',
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hpt]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne

private theorem lintegral_zeroPot_shift_eq {s : ℝ} {η : E → ℂ} (hη_meas : Measurable η)
    (v : E) {g : Lp ℂ 2 (volume : Measure E)} (hg : (g : E → ℂ) =ᵐ[volume] fun x ↦ η (x - v)) :
    (∫⁻ p : E × E,
        ‖g p.1 - magneticPhase (0 : E → E) p.1 p.2 * g p.2‖ₑ ^ 2 /
          ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
      ∂((volume : Measure E).prod (volume : Measure E))) =
      ∫⁻ p : E × E, ‖η p.1 - η p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set μ₂ := (volume : Measure E).prod (volume : Measure E)
  rw [show (∫⁻ p : E × E, ‖g p.1 - magneticPhase (0 : E → E) p.1 p.2 * g p.2‖ₑ ^ 2 /
        ‖p.1 - p.2‖ₑ ^ α ∂μ₂) =
      ∫⁻ p : E × E, ‖η (p.1 - v) - η (p.2 - v)‖ₑ ^ 2 / ‖(p.1 - v) - (p.2 - v)‖ₑ ^ α ∂μ₂ from
    lintegral_congr_ae <| by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hg,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hg] with p hp1 hp2
      simp only [Function.comp_apply] at hp1 hp2
      rw [hp1, hp2, magneticPhase_zero_pot, one_mul, sub_sub_sub_cancel_right]]
  exact ((measurePreserving_sub_right volume v).prod
    (measurePreserving_sub_right volume v)).lintegral_comp
    ((((hη_meas.comp measurable_fst).sub (hη_meas.comp measurable_snd)).eNorm.pow_const 2).div
      ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const α))

variable [Nontrivial E]
private theorem ae_prod_ne :
    ∀ᵐ p : E × E ∂((volume : Measure E).prod (volume : Measure E)), p.1 ≠ p.2 := by
  have h0 : ∀ᵐ h : E ∂(volume : Measure E), h ≠ 0 := by rw [ae_iff]; simp
  simpa [sub_ne_zero] using (quasiMeasurePreserving_sub (volume : Measure E) volume).ae h0

private theorem two_mul_add_enorm_sq {z w : ℂ} :
    ‖z + w‖ₑ ^ 2 ≤ 2 * ‖z‖ₑ ^ 2 + 2 * ‖w‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := norm_add_le z w
  nlinarith [sq_nonneg (‖z‖ - ‖w‖), norm_nonneg z, norm_nonneg w, norm_nonneg (z + w)]

private theorem lintegral_phase_diff_on_ball_prod_le {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) :
    ∃ (R : ℝ) (K : ℝ), 0 < R ∧ Ω ⊆ ball (0 : E) R ∧ 0 ≤ K ∧
      ∀ (f : Lp ℂ 2 (volume : Measure E)),
        ∫⁻ p in ball (0 : E) R ×ˢ ball (0 : E) R,
            ‖(1 - magneticPhase A p.1 p.2) * f p.2‖ₑ ^ 2 /
              ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
          ∂((volume : Measure E).prod (volume : Measure E)) ≤
          ENNReal.ofReal K * ENNReal.ofReal (‖f‖ ^ 2) := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_ball (0 : E)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  obtain ⟨M, _, hM_prod⟩ := ae_norm_one_sub_magneticPhase_le_on_ball_prod hA R
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set β : ℝ := 2 - α
  have hβ : -(Module.finrank ℝ E : ℝ) < β := by dsimp only [β, α]; linarith
  set I₀ : ℝ := (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) *
    ((2 * R) ^ ((Module.finrank ℝ E : ℝ) + β) / ((Module.finrank ℝ E : ℝ) + β))
  have hI₀_nn : 0 ≤ I₀ := by
    have : 0 < (Module.finrank ℝ E : ℝ) + β := by linarith
    have : 0 ≤ (2 * R) ^ ((Module.finrank ℝ E : ℝ) + β) := Real.rpow_nonneg (by positivity) _
    positivity
  refine ⟨R, M ^ 2 * I₀, hR_pos, hR₀.trans (ball_subset_ball (le_max_left R₀ 1)),
    mul_nonneg (sq_nonneg M) hI₀_nn, fun f ↦ ?_⟩
  have hstep1 :
      ∫⁻ p in ball (0 : E) R ×ˢ ball (0 : E) R,
          ‖(1 - magneticPhase A p.1 p.2) * f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α
        ∂((volume : Measure E).prod (volume : Measure E)) ≤
      ∫⁻ p in ball (0 : E) R ×ˢ ball (0 : E) R,
          ENNReal.ofReal (M ^ 2) * (‖p.1 - p.2‖ₑ ^ β * ‖f p.2‖ₑ ^ 2)
        ∂((volume : Measure E).prod (volume : Measure E)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hM_prod, ae_restrict_of_ae (ae_prod_ne (E := E))] with p hpM hpne
    have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpne)
    have hden : 0 < ‖p.1 - p.2‖ ^ α := Real.rpow_pos_of_pos hpos α
    have hbound : ‖(1 - magneticPhase A p.1 p.2) * f p.2‖ₑ ^ 2 ≤
        ENNReal.ofReal (M ^ 2) * ‖p.1 - p.2‖ₑ ^ 2 * ‖f p.2‖ₑ ^ 2 := by
      rw [eNorm_mul, mul_pow]; gcongr
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg M), ← mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hpM 2)
    have hpow_div : ‖p.1 - p.2‖ₑ ^ (2 : ℕ) / ‖p.1 - p.2‖ₑ ^ α = ‖p.1 - p.2‖ₑ ^ β := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_rpow_of_pos hpos, ENNReal.ofReal_rpow_of_pos hpos]
      refine ((ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hden)
        ENNReal.ofReal_ne_top).mpr ?_).symm
      rw [← ENNReal.ofReal_mul hden.le, ← Real.rpow_add hpos,
        show α + β = (2 : ℝ) by dsimp only [β]; ring, Real.rpow_two]
    calc _ ≤ (ENNReal.ofReal (M ^ 2) * ‖p.1 - p.2‖ₑ ^ 2 * ‖f p.2‖ₑ ^ 2) / ‖p.1 - p.2‖ₑ ^ α :=
            ENNReal.div_le_div_right hbound _
      _ = ENNReal.ofReal (M ^ 2) * ((‖p.1 - p.2‖ₑ ^ (2 : ℕ) / ‖p.1 - p.2‖ₑ ^ α) *
            ‖f p.2‖ₑ ^ 2) := by simp only [div_eq_mul_inv]; ring
      _ = ENNReal.ofReal (M ^ 2) * (‖p.1 - p.2‖ₑ ^ β * ‖f p.2‖ₑ ^ 2) := by rw [hpow_div]
  have hmeas_g : AEMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ β * ‖f p.2‖ₑ ^ 2)
      (((volume : Measure E).restrict (ball (0 : E) R)).prod
        ((volume : Measure E).restrict (ball (0 : E) R))) :=
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const β).aemeasurable.mul
      (((Lp.aestronglyMeasurable f).restrict.aemeasurable.comp_snd.eNorm).pow_const 2)
  have hton :
      ∫⁻ y in ball (0 : E) R, ∫⁻ x in ball (0 : E) R, ‖x - y‖ₑ ^ β * ‖f y‖ₑ ^ 2 ≤
      ENNReal.ofReal I₀ * ∫⁻ y : E, ‖f y‖ₑ ^ 2 := by
    calc ∫⁻ y in ball (0 : E) R, ∫⁻ x in ball (0 : E) R, ‖x - y‖ₑ ^ β * ‖f y‖ₑ ^ 2
        ≤ ∫⁻ y in ball (0 : E) R, ENNReal.ofReal I₀ * ‖f y‖ₑ ^ 2 :=
          setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦ by
            rw [lintegral_mul_const' _ _ (by simp)]
            refine mul_le_mul_of_nonneg_right ?_ zero_le
            have hsub : ball (0 : E) R ⊆ closedBall y (2 * R) := fun x hx ↦ by
              rw [mem_closedBall, dist_eq_norm]
              linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy, norm_sub_le x y]
            calc ∫⁻ x in ball (0 : E) R, ‖x - y‖ₑ ^ β
                ≤ ∫⁻ x in closedBall y (2 * R), ‖x - y‖ₑ ^ β := lintegral_mono_set hsub
              _ = ∫⁻ x in closedBall y (2 * R), ‖y - x‖ₑ ^ β := lintegral_congr fun x ↦ by
                    rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]
              _ = ENNReal.ofReal I₀ := setLIntegral_closedBall_enorm_sub_rpow hβ (by positivity) y
      _ = ENNReal.ofReal I₀ * ∫⁻ y in ball (0 : E) R, ‖f y‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal I₀ * ∫⁻ y : E, ‖f y‖ₑ ^ 2 :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le
  calc _ ≤ ENNReal.ofReal (M ^ 2) * ∫⁻ p in ball (0 : E) R ×ˢ ball (0 : E) R,
          ‖p.1 - p.2‖ₑ ^ β * ‖f p.2‖ₑ ^ 2 ∂((volume : Measure E).prod (volume : Measure E)) :=
        hstep1.trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal (M ^ 2) *
          ∫⁻ y in ball (0 : E) R, ∫⁻ x in ball (0 : E) R, ‖x - y‖ₑ ^ β * ‖f y‖ₑ ^ 2 := by
        rw [← Measure.prod_restrict, lintegral_prod_symm _ hmeas_g]
    _ ≤ ENNReal.ofReal (M ^ 2) * (ENNReal.ofReal I₀ * ∫⁻ y : E, ‖f y‖ₑ ^ 2) :=
        mul_le_mul_of_nonneg_left hton zero_le
    _ = ENNReal.ofReal (M ^ 2 * I₀) * ENNReal.ofReal (‖f‖ ^ 2) := by
        rw [← ofReal_lp_norm_sq_eq f, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg M)]

private theorem lintegral_mag_nonmag_both {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : Lp ℂ 2 (volume : Measure E)),
      (∀ᵐ x ∂(volume : Measure E), x ∉ Ω → f x = 0) →
      (∫⁻ p : E × E,
          ‖f p.1 - f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E))) ≤
        2 * (∫⁻ p : E × E,
          ‖f p.1 - magneticPhase A p.1 p.2 * f p.2‖ₑ ^ 2 /
            ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E))) +
        ENNReal.ofReal K * ENNReal.ofReal (‖f‖ ^ 2) ∧
      (∫⁻ p : E × E,
          ‖f p.1 - magneticPhase A p.1 p.2 * f p.2‖ₑ ^ 2 /
            ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E))) ≤
        2 * (∫⁻ p : E × E,
          ‖f p.1 - f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E))) +
        ENNReal.ofReal K * ENNReal.ofReal (‖f‖ ^ 2) := by
  obtain ⟨R, K₀, _, hΩ_ball, _, hK₀⟩ := lintegral_phase_diff_on_ball_prod_le (A := A) hs₁ hΩ hA
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  set B₂ : Set (E × E) := ball (0 : E) R ×ˢ ball (0 : E) R
  have hB₂_meas : MeasurableSet B₂ := (isOpen_ball.prod isOpen_ball).measurableSet
  refine ⟨2 * K₀, by positivity, fun f hf_zero ↦ ?_⟩
  set μ₂ := (volume : Measure E).prod (volume : Measure E)
  set F₀ : E × E → ℝ≥0∞ := fun p ↦ ‖f p.1 - f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α
  set Fₐ : E × E → ℝ≥0∞ := fun p ↦
    ‖f p.1 - magneticPhase A p.1 p.2 * f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α
  set D : E × E → ℝ≥0∞ := fun p ↦
    ‖(1 - magneticPhase A p.1 p.2) * f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α
  have hf_ball : ∀ᵐ x ∂(volume : Measure E), x ∉ ball (0 : E) R → f x = 0 :=
    hf_zero.mono fun x hx hxB ↦ hx fun hxΩ ↦ hxB (hΩ_ball hxΩ)
  have hcompl : ∫⁻ p in B₂ᶜ, F₀ p ∂μ₂ = ∫⁻ p in B₂ᶜ, Fₐ p ∂μ₂ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hB₂_meas.compl,
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hf_ball),
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae hf_ball)] with p hpB h1 h2
    have hnot : p.1 ∉ ball (0 : E) R ∨ p.2 ∉ ball (0 : E) R := by
      by_contra h; push Not at h; exact hpB h
    rcases hnot with hp1 | hp2
    · simp only [F₀, Fₐ, h1 hp1, zero_sub, eNorm_neg, eNorm_mul]
      rw [← ofReal_norm (magneticPhase A p.1 p.2), norm_magneticPhase, ENNReal.ofReal_one, one_mul]
    · simp only [F₀, Fₐ, h2 hp2, mul_zero, sub_zero]
  have hf1 := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E)) (ν := (volume : Measure E)))
  have hf2 := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E)) (ν := (volume : Measure E)))
  have hden_m : AEMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ α) μ₂ :=
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const α).aemeasurable
  have hstep : ∀ {X Y : E × E → ℝ≥0∞}, AEMeasurable Y (μ₂.restrict B₂) →
      (∫⁻ p in B₂ᶜ, X p ∂μ₂ = ∫⁻ p in B₂ᶜ, Y p ∂μ₂) → (∀ p, X p ≤ 2 * Y p + 2 * D p) →
      (∫⁻ p, X p ∂μ₂) ≤ 2 * (∫⁻ p, Y p ∂μ₂) +
        ENNReal.ofReal (2 * K₀) * ENNReal.ofReal (‖f‖ ^ 2) := fun {X Y} hYm hEq hpt ↦ by
    have hinner : ∫⁻ p in B₂, X p ∂μ₂ ≤ 2 * (∫⁻ p in B₂, Y p ∂μ₂) + 2 * (∫⁻ p in B₂, D p ∂μ₂) :=
      (lintegral_mono hpt).trans_eq <| by
        rw [lintegral_add_left' (hYm.const_mul 2), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    have hD_le : 2 * (∫⁻ p in B₂, D p ∂μ₂) ≤
        ENNReal.ofReal (2 * K₀) * ENNReal.ofReal (‖f‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left (hK₀ f) zero_le).trans_eq <| by
        rw [← mul_assoc, ENNReal.ofReal_mul zero_le_two]; norm_num
    have hY_le : ∫⁻ p in B₂ᶜ, Y p ∂μ₂ ≤ 2 * ∫⁻ p in B₂ᶜ, Y p ∂μ₂ := by
      rw [two_mul]; exact le_self_add
    rw [← lintegral_add_compl X hB₂_meas, ← lintegral_add_compl Y hB₂_meas, hEq]
    calc (∫⁻ p in B₂, X p ∂μ₂) + ∫⁻ p in B₂ᶜ, Y p ∂μ₂
        ≤ (2 * (∫⁻ p in B₂, Y p ∂μ₂) + 2 * (∫⁻ p in B₂, D p ∂μ₂)) +
            2 * ∫⁻ p in B₂ᶜ, Y p ∂μ₂ := add_le_add hinner hY_le
      _ = 2 * ((∫⁻ p in B₂, Y p ∂μ₂) + ∫⁻ p in B₂ᶜ, Y p ∂μ₂) + 2 * (∫⁻ p in B₂, D p ∂μ₂) := by
          ring
      _ ≤ 2 * ((∫⁻ p in B₂, Y p ∂μ₂) + ∫⁻ p in B₂ᶜ, Y p ∂μ₂) +
            ENNReal.ofReal (2 * K₀) * ENNReal.ofReal (‖f‖ ^ 2) := add_le_add_right hD_le _
  refine ⟨hstep (((hf1.sub ((aestronglyMeasurable_magneticPhase hA.aestronglyMeasurable).mul
      hf2)).eNorm.pow_const 2).div hden_m).restrict hcompl fun p ↦ ?_,
    hstep ((((hf1.sub hf2).eNorm.pow_const 2).div hden_m).restrict) hcompl.symm fun p ↦ ?_⟩
  · have htri := two_mul_add_enorm_sq (z := f p.1 - magneticPhase A p.1 p.2 * f p.2)
      (w := -((1 - magneticPhase A p.1 p.2) * f p.2))
    rw [show f p.1 - magneticPhase A p.1 p.2 * f p.2 + -((1 - magneticPhase A p.1 p.2) * f p.2) =
      f p.1 - f p.2 by ring, eNorm_neg] at htri
    simp only [D, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right htri zero_le).trans_eq (by ring)
  · have htri := two_mul_add_enorm_sq (z := f p.1 - f p.2)
      (w := (1 - magneticPhase A p.1 p.2) * f p.2)
    rw [show f p.1 - f p.2 + (1 - magneticPhase A p.1 p.2) * f p.2 =
      f p.1 - magneticPhase A p.1 p.2 * f p.2 by ring] at htri
    simp only [D, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right htri zero_le).trans_eq (by ring)

private theorem gagliardoLIntegral_eq_lintegral_div (s : ℝ)
    (v : Lp ℝ 2 (volume : Measure E)) :
    RealFracSobolev.gagliardoLIntegral s v =
      ∫⁻ p : E × E,
        ‖v p.1 - v p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E)) := by
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hmv : AEMeasurable v volume := (Lp.aestronglyMeasurable v).aemeasurable
  have hm_prod : AEMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2)
      ((volume : Measure E).prod volume) :=
    ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const (-α)).aemeasurable.mul
      (((hmv.comp_fst.sub hmv.comp_snd).eNorm).pow_const 2)
  have hm_shear : AEMeasurable
      (Function.uncurry fun h x : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2)
      ((volume : Measure E).prod volume) :=
    (measurable_fst.eNorm.pow_const (-α)).aemeasurable.mul
      (((hmv.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_swap _ _)).sub
        hmv.comp_snd).eNorm.pow_const 2)
  have hzero_ae : ∀ᵐ h : E ∂volume, h ≠ 0 := by rw [ae_iff]; simp
  calc RealFracSobolev.gagliardoLIntegral s v
      = ∫⁻ h : E, ∫⁻ x : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 := by
          rw [RealFracSobolev.gagliardoLIntegral_def]
          exact lintegral_congr_ae (hzero_ae.mono fun h hh ↦ by
            dsimp only; rw [← lintegral_const_mul' _ _ (by simp [eNorm_ne_zero.mpr hh])])
    _ = ∫⁻ x : E, ∫⁻ h : E, ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2 :=
          lintegral_lintegral_swap hm_shear
    _ = ∫⁻ x : E, ∫⁻ y : E, ‖x - y‖ₑ ^ (-α) * ‖v x - v y‖ₑ ^ 2 := lintegral_congr fun x ↦ by
          rw [← lintegral_sub_right_eq_self (μ := (volume : Measure E))
            (fun h : E ↦ ‖h‖ₑ ^ (-α) * ‖v (x + h) - v x‖ₑ ^ 2) x]
          exact lintegral_congr fun y ↦ by
            rw [add_sub_cancel,
              show ‖y - x‖ₑ = ‖x - y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev],
              show ‖v y - v x‖ₑ = ‖v x - v y‖ₑ by rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]]
    _ = ∫⁻ p : E × E, ‖p.1 - p.2‖ₑ ^ (-α) * ‖v p.1 - v p.2‖ₑ ^ 2
          ∂((volume : Measure E).prod (volume : Measure E)) := (lintegral_prod _ hm_prod).symm
    _ = _ := lintegral_congr fun p ↦ by
          rw [div_eq_mul_inv, mul_comm _ (‖p.1 - p.2‖ₑ ^ α)⁻¹, ← ENNReal.rpow_neg]

private theorem mem_sobolev_of_gagliardoLIntegral_lt_top {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {v : Lp ℝ 2 (volume : Measure E)} (hgag : RealFracSobolev.gagliardoLIntegral s v < ⊤) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) := by
  rw [RealFracSobolev.memSobolev_iff_memLp_rpow_smul_fourier hs₀.le]
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp v)
  have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ) volume :=
    ((continuous_const.mul continuous_norm).rpow_const
      (fun _ ↦ Or.inr hs₀.le)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable F)
  rw [RealFracSobolev.gagliardoLIntegral_eq_mul_fourier hs₀ hs₁ v] at hgag
  have hfour_lt :
      (∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ := by
    have h1 : (RealFracSobolev.gagliardoConst E s)⁻¹ *
        (RealFracSobolev.gagliardoConst E s *
          ∫⁻ ξ : E, ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (RealFracSobolev.gagliardoConst_pos (E := E) s))
        hgag
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (RealFracSobolev.gagliardoConst_pos (E := E) s).ne'
      (RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁), one_mul] at h1
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  have hpt : ∀ ξ : E, ‖((2 * π * ‖ξ‖) ^ s : ℝ) • F ξ‖ₑ ^ 2 =
      ENNReal.ofReal ((2 * π * ‖ξ‖) ^ (2 * s)) * ‖F ξ‖ₑ ^ 2 := fun ξ ↦ by
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) s),
      ← ENNReal.ofReal_pow (Real.rpow_nonneg (by positivity) s), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2]
  simp_rw [hpt]; exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfour_lt.ne

private theorem exists_nonmag_gagliardo_bound {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : MagneticFracDirichlet Ω s A,
      (∫⁻ p : E × E,
          ‖u.toLp p.1 - u.toLp p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E))) ≤
        ENNReal.ofReal C * ENNReal.ofReal (‖u‖ ^ 2) := by
  obtain ⟨K, hK_nn, hK⟩ := lintegral_mag_nonmag_both (Ω := Ω) (A := A) hs₁ hΩ hA
  obtain ⟨C_P, hCP_pos, hCP⟩ := exists_norm_toLp_sq_le_norm_sq hs₀ hs₁ hΩ
  refine ⟨2 + K * C_P, by positivity, fun u ↦ ?_⟩
  have h1 := (hK u.toLp u.ae_zero_outside).1; rw [← ofReal_norm_sq_eq_lintegral u] at h1
  calc _ ≤ 2 * ENNReal.ofReal (‖u‖ ^ 2) + ENNReal.ofReal K * ENNReal.ofReal (‖u.toLp‖ ^ 2) := h1
    _ ≤ 2 * ENNReal.ofReal (‖u‖ ^ 2) +
          ENNReal.ofReal K * ENNReal.ofReal (C_P * ‖u‖ ^ 2) := by gcongr; exact hCP A u
    _ = ENNReal.ofReal (2 + K * C_P) * ENNReal.ofReal (‖u‖ ^ 2) := by
        rw [ENNReal.ofReal_mul hCP_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul hK_nn,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← add_mul,
          ← ENNReal.ofReal_add zero_le_two (mul_nonneg hK_nn hCP_pos.le)]

private theorem gagliardoLIntegral_compLp_le {Ω : Set E} {s : ℝ} {A : E → E}
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u : MagneticFracDirichlet Ω s A) :
    RealFracSobolev.gagliardoLIntegral s (L.compLp u.toLp) ≤
      ∫⁻ p : E × E,
        ‖u.toLp p.1 - u.toLp p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
        ∂((volume : Measure E).prod (volume : Measure E)) := by
  rw [gagliardoLIntegral_eq_lintegral_div]; refine lintegral_mono_ae ?_
  have hc := L.coeFn_compLp u.toLp
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hc,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hc] with p hp1 hp2
  simp only [Function.comp_apply] at hp1 hp2
  rw [hp1, hp2, ← map_sub]; gcongr; rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL))

private def compSobolevCLM {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    MagneticFracDirichlet Ω s A →L[ℝ] RealFracSobolev E s :=
  let hspec := exists_nonmag_gagliardo_bound (Ω := Ω) (A := A) hs₀ hs₁ hΩ hA
  let hpoin := exists_norm_toLp_sq_le_norm_sq (E := E) hs₀ hs₁ hΩ
  let gC : ℝ := (RealFracSobolev.gagliardoConst E s).toReal
  have hgC_pos : 0 < gC := ENNReal.toReal_pos
    (RealFracSobolev.gagliardoConst_pos (E := E) s).ne'
    (RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁)
  let mkW : MagneticFracDirichlet Ω s A → RealFracSobolev E s := fun u ↦
    ⟨L.compLp u.toLp, mem_sobolev_of_gagliardoLIntegral_lt_top hs₀ hs₁
      ((gagliardoLIntegral_compLp_le L hL u).trans_lt ((hspec.choose_spec.2 u).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)))⟩
  LinearMap.mkContinuous
    { toFun := mkW
      map_add' := fun u v ↦ RealFracSobolev.ext
        ((L.compLpL 2 (volume : Measure E)).map_add u.toLp v.toLp)
      map_smul' := fun c u ↦ RealFracSobolev.ext
        ((L.compLpL 2 (volume : Measure E)).map_smul c u.toLp) }
    (Real.sqrt (hspec.choose / gC + hpoin.choose))
    (fun u ↦ by
      have hgag : ENNReal.ofReal (gC * (mkW u).fracSeminormSq) ≤
          ENNReal.ofReal (hspec.choose * ‖u‖ ^ 2) := by
        rw [ENNReal.ofReal_mul hgC_pos.le,
          ENNReal.ofReal_toReal (RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁),
          ← RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ (mkW u),
          ENNReal.ofReal_mul hspec.choose_spec.1.le]
        exact (gagliardoLIntegral_compLp_le L hL u).trans (hspec.choose_spec.2 u)
      have hsemi : (mkW u).fracSeminormSq ≤ (hspec.choose / gC) * ‖u‖ ^ 2 := by
        have hreal := (ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg hspec.choose_spec.1.le (sq_nonneg _))).mp hgag
        rw [div_mul_eq_mul_div, le_div_iff₀ hgC_pos]; linarith
      have hl2 : ‖(mkW u).toLp‖ ^ 2 ≤ hpoin.choose * ‖u‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_compLp_le_of_opNorm_le_one L hL u.toLp) 2).trans
          (hpoin.choose_spec.2 A u)
      change ‖mkW u‖ ≤ Real.sqrt (hspec.choose / gC + hpoin.choose) * ‖u‖
      refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
      rw [RealFracSobolev.norm_sq_eq, mul_pow,
        Real.sq_sqrt (add_nonneg (div_nonneg hspec.choose_spec.1.le hgC_pos.le)
          hpoin.choose_spec.1.le)]
      nlinarith)

/-- Continuous real-linear real-part projection
`MagneticFracDirichlet Ω s A →L[ℝ] RealFracSobolev E s` when `0 < s < 1`, `Ω` is bounded, and
`A` is locally essentially bounded. -/
def reSobolevCLM {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) :
    MagneticFracDirichlet Ω s A →L[ℝ] RealFracSobolev E s :=
  compSobolevCLM hs₀ hs₁ hΩ hA Complex.reCLM Complex.reCLM_norm.le

@[simp] theorem reSobolevCLM_toLp {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) (u : MagneticFracDirichlet Ω s A) :
    (reSobolevCLM hs₀ hs₁ hΩ hA u).toLp = Complex.reCLM.compLp u.toLp := by rfl

/-- `reSobolevCLM` lands in `RealFracSobolev.zeroOutsideSubmodule E s Ω`. -/
theorem reSobolevCLM_mem_zeroOutsideSubmodule {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) (u : MagneticFracDirichlet Ω s A) :
    reSobolevCLM hs₀ hs₁ hΩ hA u ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω := by
  rw [RealFracSobolev.mem_zeroOutsideSubmodule_iff, reSobolevCLM_toLp]
  filter_upwards [Complex.reCLM.coeFn_compLp u.toLp, u.ae_zero_outside] with x hx h0 hxΩ
  rw [hx, h0 hxΩ, map_zero]

/-- Continuous real-linear imaginary-part projection
`MagneticFracDirichlet Ω s A →L[ℝ] RealFracSobolev E s` when `0 < s < 1`, `Ω` is bounded, and
`A` is locally essentially bounded. -/
def imSobolevCLM {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) :
    MagneticFracDirichlet Ω s A →L[ℝ] RealFracSobolev E s :=
  compSobolevCLM hs₀ hs₁ hΩ hA Complex.imCLM Complex.imCLM_norm.le

@[simp] theorem imSobolevCLM_toLp {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) (u : MagneticFracDirichlet Ω s A) :
    (imSobolevCLM hs₀ hs₁ hΩ hA u).toLp = Complex.imCLM.compLp u.toLp := by rfl

/-- `imSobolevCLM` lands in `RealFracSobolev.zeroOutsideSubmodule E s Ω`. -/
theorem imSobolevCLM_mem_zeroOutsideSubmodule {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) (u : MagneticFracDirichlet Ω s A) :
    imSobolevCLM hs₀ hs₁ hΩ hA u ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω := by
  rw [RealFracSobolev.mem_zeroOutsideSubmodule_iff, imSobolevCLM_toLp]
  filter_upwards [Complex.imCLM.coeFn_compLp u.toLp, u.ae_zero_outside] with x hx h0 hxΩ
  rw [hx, h0 hxΩ, map_zero]

/-- Canonical embedding of `w ∈ zeroOutsideSubmodule E s Ω` into `MagneticFracDirichlet Ω s A`
when `0 < s < 1`, `Ω` is bounded, and `A` is locally essentially bounded. -/
def ofRealZeroOutsideMag {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    {w : RealFracSobolev E s} (hw : w ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω) :
    MagneticFracDirichlet Ω s A where
  toLp := Complex.ofRealCLM.compLp w.toLp
  ae_zero_outside := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp w.toLp,
      RealFracSobolev.mem_zeroOutsideSubmodule_iff.mp hw] with x hc hw0 hxΩ
    rw [hc, Complex.ofRealCLM_apply, hw0 hxΩ, Complex.ofReal_zero]
  memLp_diff := by
    obtain ⟨K, _, hK⟩ := lintegral_mag_nonmag_both (Ω := Ω) (A := A) hs₁ hΩ hA
    set u₀ := ofRealZeroOutside hs₀ hs₁ hw
    have hu₀ : u₀.toLp = Complex.ofRealCLM.compLp w.toLp := ofRealZeroOutside_toLp hs₀ hs₁ hw
    refine memLp_magneticDiffFun_of_lintegral_lt_top hA ?_
    rw [← hu₀]; refine (hK u₀.toLp u₀.ae_zero_outside).2.trans_lt ?_
    have h0 : (∫⁻ p : E × E,
        ‖u₀.toLp p.1 - u₀.toLp p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
      ∂((volume : Measure E).prod (volume : Measure E))) = ENNReal.ofReal (‖u₀‖ ^ 2) := by
      rw [ofReal_norm_sq_eq_lintegral u₀]; simp [magneticPhase_zero_pot]
    rw [h0]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top ENNReal.ofReal_lt_top,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

@[simp] theorem ofRealZeroOutsideMag_toLp {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    {w : RealFracSobolev E s} (hw : w ∈ RealFracSobolev.zeroOutsideSubmodule E s Ω) :
    (ofRealZeroOutsideMag hs₀ hs₁ hΩ hA hw).toLp = Complex.ofRealCLM.compLp w.toLp := by rfl

/-- **Two-sided non-magnetic norm equivalence**: on a bounded set `Ω` with `0 < s < 1` and
`A ∈ L^∞_{\mathrm{loc}}(E; E)`, the squared `X_{0, A}(Ω)` norm is equivalent to
`‖reSobolevCLM u‖ ^ 2 + ‖imSobolevCLM u‖ ^ 2`. -/
theorem exists_norm_sq_equiv_re_im_sobolev {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : MagneticFracDirichlet Ω s A,
      c₁ * (‖reSobolevCLM hs₀ hs₁ hΩ hA u‖ ^ 2 + ‖imSobolevCLM hs₀ hs₁ hΩ hA u‖ ^ 2) ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ c₂ * (‖reSobolevCLM hs₀ hs₁ hΩ hA u‖ ^ 2 + ‖imSobolevCLM hs₀ hs₁ hΩ hA u‖ ^ 2) := by
  let Rop := reSobolevCLM (Ω := Ω) (s := s) (A := A) hs₀ hs₁ hΩ hA
  let Iop := imSobolevCLM (Ω := Ω) (s := s) (A := A) hs₀ hs₁ hΩ hA
  set M₁ : ℝ := ‖Rop‖ ^ 2 + ‖Iop‖ ^ 2 + 1
  have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨K, hK_nn, hK⟩ := lintegral_mag_nonmag_both (Ω := Ω) (A := A) hs₁ hΩ hA
  set gC : ℝ := (RealFracSobolev.gagliardoConst E s).toReal
  have hgC_pos : 0 < gC := ENNReal.toReal_pos
    (RealFracSobolev.gagliardoConst_pos (E := E) s).ne'
    (RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁)
  set c₂ : ℝ := max (2 * gC) K + 1
  refine ⟨M₁⁻¹, inv_pos.mpr hM₁_pos, c₂, by positivity, fun u ↦ ⟨?_, ?_⟩⟩
  · have h1 : ‖Rop u‖ ^ 2 ≤ ‖Rop‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Rop.le_opNorm u) 2
    have h2 : ‖Iop u‖ ^ 2 ≤ ‖Iop‖ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Iop.le_opNorm u) 2
    calc M₁⁻¹ * (‖Rop u‖ ^ 2 + ‖Iop u‖ ^ 2)
        ≤ M₁⁻¹ * (M₁ * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left
          (by dsimp only [M₁]; nlinarith [sq_nonneg ‖u‖]) (inv_nonneg.mpr hM₁_pos.le)
      _ = ‖u‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hM₁_pos.ne', one_mul]
  · set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
    have hnonmag_split :
        (∫⁻ p : E × E, ‖u.toLp p.1 - u.toLp p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α
          ∂((volume : Measure E).prod (volume : Measure E))) =
        RealFracSobolev.gagliardoLIntegral s (Rop u).toLp +
          RealFracSobolev.gagliardoLIntegral s (Iop u).toLp := by
      rw [gagliardoLIntegral_eq_lintegral_div, gagliardoLIntegral_eq_lintegral_div]
      have hm_re : AEMeasurable (fun p : E × E ↦
          ‖(Rop u).toLp p.1 - (Rop u).toLp p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α)
          ((volume : Measure E).prod (volume : Measure E)) :=
        ((((Lp.aestronglyMeasurable (Rop u).toLp).aemeasurable.comp_fst.sub
          (Lp.aestronglyMeasurable (Rop u).toLp).aemeasurable.comp_snd).eNorm.pow_const 2).div
          ((continuous_fst.sub continuous_snd).measurable.eNorm.pow_const α).aemeasurable)
      change _ = (∫⁻ p : E × E,
          ‖(Rop u).toLp p.1 - (Rop u).toLp p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α ∂(volume.prod volume)) +
          ∫⁻ p : E × E,
            ‖(Iop u).toLp p.1 - (Iop u).toLp p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ α ∂(volume.prod volume)
      rw [← lintegral_add_left' hm_re]; refine lintegral_congr_ae ?_
      have hre := Complex.reCLM.coeFn_compLp u.toLp
      have him := Complex.imCLM.coeFn_compLp u.toLp
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hre,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hre,
        Measure.quasiMeasurePreserving_fst.ae_eq_comp him,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp him] with p hr1 hr2 hi1 hi2
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hr1 hr2 hi1 hi2
      rw [← ENNReal.add_div]; congr 1
      change ‖u.toLp p.1 - u.toLp p.2‖ₑ ^ 2 =
        ‖(Complex.reCLM.compLp u.toLp) p.1 - (Complex.reCLM.compLp u.toLp) p.2‖ₑ ^ 2 +
          ‖(Complex.imCLM.compLp u.toLp) p.1 - (Complex.imCLM.compLp u.toLp) p.2‖ₑ ^ 2
      rw [hr1, hr2, hi1, hi2, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Real.norm_eq_abs, sq]
    have hl2_split : ‖u.toLp‖ ^ 2 = ‖(Rop u).toLp‖ ^ 2 + ‖(Iop u).toLp‖ ^ 2 := by
      rw [← ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ofReal_lp_norm_sq_eq u.toLp,
        ofReal_lp_norm_sq_eq (Rop u).toLp, ofReal_lp_norm_sq_eq (Iop u).toLp,
        ← lintegral_add_left' ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)]
      refine lintegral_congr_ae ?_
      filter_upwards [Complex.reCLM.coeFn_compLp u.toLp, Complex.imCLM.coeFn_compLp u.toLp]
        with x hrx hix
      change ‖u.toLp x‖ₑ ^ 2 =
        ‖(Complex.reCLM.compLp u.toLp) x‖ₑ ^ 2 + ‖(Complex.imCLM.compLp u.toLp) x‖ₑ ^ 2
      rw [hrx, hix, Complex.reCLM_apply, Complex.imCLM_apply, ← ofReal_norm, ← ofReal_norm,
        ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Real.norm_eq_abs, sq]
    have hs_nn : 0 ≤ (Rop u).fracSeminormSq + (Iop u).fracSeminormSq :=
      add_nonneg (RealFracSobolev.fracSeminormSq_nonneg _) (RealFracSobolev.fracSeminormSq_nonneg _)
    have hl_nn : 0 ≤ ‖(Rop u).toLp‖ ^ 2 + ‖(Iop u).toLp‖ ^ 2 := by positivity
    have hbound_enn : ENNReal.ofReal (‖u‖ ^ 2) ≤
        ENNReal.ofReal (2 * gC * ((Rop u).fracSeminormSq + (Iop u).fracSeminormSq) +
          K * (‖(Rop u).toLp‖ ^ 2 + ‖(Iop u).toLp‖ ^ 2)) := by
      rw [ofReal_norm_sq_eq_lintegral u]
      refine (hK u.toLp u.ae_zero_outside).2.trans ?_
      rw [hnonmag_split, RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ (Rop u),
        RealFracSobolev.gagliardoLIntegral_eq_mul_fracSeminormSq hs₀ hs₁ (Iop u),
        ← mul_add, ← ENNReal.ofReal_toReal (RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁),
        ← ENNReal.ofReal_add (RealFracSobolev.fracSeminormSq_nonneg _)
          (RealFracSobolev.fracSeminormSq_nonneg _), hl2_split, ← ENNReal.ofReal_mul hK_nn,
        show (2 : ℝ≥0∞) * (ENNReal.ofReal gC * ENNReal.ofReal ((Rop u).fracSeminormSq +
          (Iop u).fracSeminormSq)) = ENNReal.ofReal (2 * gC * ((Rop u).fracSeminormSq +
          (Iop u).fracSeminormSq)) from by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)],
        ← ENNReal.ofReal_add (mul_nonneg (by positivity) hs_nn) (mul_nonneg hK_nn hl_nn)]
    have hbound_real := (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg (by positivity) hs_nn) (mul_nonneg hK_nn hl_nn))).mp hbound_enn
    rw [RealFracSobolev.norm_sq_eq (Rop u), RealFracSobolev.norm_sq_eq (Iop u)]
    have : 2 * gC ≤ c₂ := (le_max_left _ _).trans (by linarith)
    have : K ≤ c₂ := (le_max_right _ _).trans (by linarith)
    nlinarith

/-- Smooth (`C¹`) compactly supported complex functions with `tsupport φ ⊆ Ω` lift into
`MagneticFracDirichlet Ω s A` whenever `0 < s < 1`, `Ω` is bounded, and
`LocallyEssBounded A volume`. -/
def ofCompactSupport {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    {φ : E → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    MagneticFracDirichlet Ω s A where
  toLp := (hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ
  ae_zero_outside := by
    filter_upwards [(hφ.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp] with x hx hxΩ
    rw [hx]; exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hxΩ (hsupp hmem)
  memLp_diff := by
    set f : Lp ℂ 2 (volume : Measure E) := (hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ
    have hf_ae : (f : E → ℂ) =ᵐ[volume] φ :=
      (hφ.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp
    have hf_zero : ∀ᵐ x ∂(volume : Measure E), x ∉ Ω → f x = 0 :=
      hf_ae.mono fun x hx hxΩ ↦ by
        rw [hx]; exact image_eq_zero_of_notMem_tsupport (fun h ↦ hxΩ (hsupp h))
    obtain ⟨K, _, hK⟩ := lintegral_mag_nonmag_both (Ω := Ω) (A := A) hs₁ hΩ hA
    have hre := memFractionalDirichletDomain_of_contDiff_of_hasCompactSupport
      (ν := (volume : Measure E)) (α := 2 * s) (by linarith) (by linarith) one_ne_zero
      (Complex.reCLM.contDiff.comp hφ) (hc.comp_left Complex.zero_re)
    have him := memFractionalDirichletDomain_of_contDiff_of_hasCompactSupport
      (ν := (volume : Measure E)) (α := 2 * s) (by linarith) (by linarith) one_ne_zero
      (Complex.imCLM.contDiff.comp hφ) (hc.comp_left Complex.zero_im)
    have hnonmag_lt :
        (∫⁻ p : E × E,
            ‖f p.1 - f p.2‖ₑ ^ 2 / ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
          ∂((volume : Measure E).prod (volume : Measure E))) < ⊤ := by
      have hfin := (hasFiniteIntegral_iff_ofReal (.of_forall fun p : E × E ↦
        add_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
          (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))).mp
        (hre.2.add him.2).hasFiniteIntegral
      refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hfin
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hf_ae,
        Measure.quasiMeasurePreserving_snd.ae_eq_comp hf_ae, ae_prod_ne (E := E)]
        with p hp1 hp2 hpne
      simp only [Function.comp_apply] at hp1 hp2
      have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpne)
      have hden : 0 < ‖p.1 - p.2‖ ^ ((Module.finrank ℝ E : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos hpos _
      rw [hp1, hp2, ← add_div, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ofReal_norm (p.1 - p.2), ENNReal.ofReal_rpow_of_pos hpos]
      refine ((ENNReal.eq_div_iff (ENNReal.ofReal_ne_zero_iff.mpr hden)
        ENNReal.ofReal_ne_top).mpr ?_).symm
      rw [← ENNReal.ofReal_mul hden.le, mul_div_cancel₀ _ hden.ne']
      congr 1; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    exact memLp_magneticDiffFun_of_lintegral_lt_top hA ((hK f hf_zero).2.trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofNat_ne_top.lt_top hnonmag_lt,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩))

/-- Almost-everywhere representative of `MagneticFracDirichlet.ofCompactSupport`. -/
theorem ofCompactSupport_toLp_ae {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    {φ : E → ℂ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    (ofCompactSupport (A := A) hs₀ hs₁ hΩ hA hφ hc hsupp).toLp =ᵐ[volume] φ :=
  (hφ.continuous.memLp_of_hasCompactSupport hc).coeFn_toLp

/-- Every nonempty open bounded set `Ω ⊆ E` supports a nontrivial magnetic Dirichlet space
`MagneticFracDirichlet Ω s A` whenever `0 < s < 1` and `LocallyEssBounded A volume`. -/
theorem nontrivial_of_isOpen_nonempty {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hΩ : Bornology.IsBounded Ω)
    (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume) (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    Nontrivial (MagneticFracDirichlet Ω s A) := by
  obtain ⟨w, hw_mem, hw_ne⟩ :=
    RealFracSobolev.exists_nonzero_mem_zeroOutsideSubmodule (s := s) hopen hne
  refine ⟨⟨ofRealZeroOutsideMag hs₀ hs₁ hΩ hA hw_mem, 0, fun h0 ↦ hw_ne ?_⟩⟩
  have hn : ‖w.toLp‖ = 0 := by
    rw [← norm_ofRealZeroOutside_toLp hs₀ hs₁ hw_mem, ofRealZeroOutside_toLp,
      ← ofRealZeroOutsideMag_toLp hs₀ hs₁ hΩ hA hw_mem, h0, toLp_zero, norm_zero]
  exact RealFracSobolev.toLp_injective (norm_eq_zero.mp hn)
end NonMagneticEquivalence

/-! ### Part 3: Continuous & Compact Sobolev Embeddings and Principal Eigenfunction -/

section SubcriticalHelpers

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- When `0 < s` and `2 * s < dim E`, the ambient space `E` is nontrivial. -/
theorem nontrivial_of_two_mul_lt_finrank {s : ℝ} (hs₀ : 0 < s)
    (hN : 2 * s < (Module.finrank ℝ E : ℝ)) : Nontrivial E := by
  have hpos : 0 < Module.finrank ℝ E := by
    have hreal : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by linarith
    exact_mod_cast hreal
  exact Module.nontrivial_of_finrank_pos hpos

private theorem tendsto_eLpNorm_ball_of_weak_real {s r : ℝ} (hs₀ : 0 < s)
    (hN : 2 * s < (Module.finrank ℝ E : ℝ)) (hr2 : 2 ≤ r) (hr_lt : r < RealFracSobolev.critExp E s)
    (R : ℝ) {w : ℕ → RealFracSobolev E s} {w₀ : RealFracSobolev E s}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (RealFracSobolev E s) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) w₀))) :
    Tendsto (fun k ↦ (eLpNorm ((w k - w₀).toLp : E → ℝ) (ENNReal.ofReal r)
      ((volume : Measure E).restrict (ball (0 : E) R))).toReal) atTop (𝓝 0) := by
  have hr_pos : 0 < r := by linarith
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hr_toR : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr_pos.le
  have hint := RealFracSobolev.tendsto_setIntegral_abs_sub_rpow_zero_of_measure_lt_top
    hs₀ hN hr2 hr_lt isOpen_ball.measurableSet (measure_ball_lt_top (x := (0 : E)) (r := R)) hw
  have hpow : Tendsto (fun k ↦
      (∫ x in ball (0 : E) R, |(w k).toLp x - w₀.toLp x| ^ r) ^ r⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (inv_pos.mpr hr_pos).ne'] using
      (Real.continuous_rpow_const (inv_pos.mpr hr_pos).le).continuousAt.tendsto.comp hint
  refine hpow.congr fun k ↦ ?_
  set μB := (volume : Measure E).restrict (ball (0 : E) R)
  set f : E → ℝ := fun x ↦ (w k).toLp x - w₀.toLp x
  have hae : ((w k - w₀).toLp : E → ℝ) =ᵐ[μB] f :=
    ae_restrict_of_ae (RealFracSobolev.toLp_sub (w k) w₀ ▸ Lp.coeFn_sub (w k).toLp w₀.toLp)
  have hmem : MemLp f (ENNReal.ofReal r) μB :=
    ((RealFracSobolev.memLp_of_le_critExp hs₀ hN hr2 hr_lt.le (w k - w₀)).restrict _).ae_eq hae
  have hint_f : Integrable (fun x ↦ |f x| ^ r) μB := by
    simpa only [hr_toR, Real.norm_eq_abs] using hmem.integrable_norm_rpow hr0 ENNReal.ofReal_ne_top
  have heq : (eLpNorm f (ENNReal.ofReal r) μB).toReal ^ r = ∫ x in ball (0 : E) R, |f x| ^ r := by
    rw [ENNReal.toReal_rpow, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top
      hmem.aestronglyMeasurable, hr_toR, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr_pos.ne',
      ENNReal.rpow_one]
    have hlin : (∫⁻ x in ball (0 : E) R, ‖f x‖ₑ ^ r) =
        ∫⁻ x in ball (0 : E) R, ENNReal.ofReal (|f x| ^ r) :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hint_f (.of_forall fun _ ↦ by positivity),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]
  rw [eLpNorm_congr_ae hae, ← heq, ← Real.rpow_mul ENNReal.toReal_nonneg,
    mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]

private theorem tsum_lt_top_of_tail_geom {a : ℕ → ℝ≥0∞} (m : ℕ)
    (hhead : ∀ k < m, a k < ⊤) (htail : ∀ k ≥ m, a k ≤ (2⁻¹ : ℝ≥0∞) ^ k) :
    (∑' k : ℕ, a k) < ⊤ := by
  have h2_lt : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
    exact ENNReal.inv_lt_top.mpr (by norm_num)
  rw [tsum_eq_iSup_sum]
  refine lt_of_le_of_lt (iSup_le fun s ↦ ?_)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun k hk ↦
      hhead k (Finset.mem_range.mp hk), h2_lt⟩)
  classical
  rw [← Finset.filter_union_filter_not_eq (· < m) s,
    Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
  exact add_le_add
    (Finset.sum_le_sum_of_subset fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
    ((Finset.sum_le_sum fun k hk ↦ htail k (not_lt.mp (Finset.mem_filter.mp hk).2)).trans
      (sum_le_tsum _))
end SubcriticalHelpers

section SubcriticalEmbeddings

variable [Nontrivial E]
private theorem exists_eLpNorm_restrict_le_mul_norm {Ω : Set E} {s q : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) (hq1 : 1 ≤ q) (hq : q ≤ RealFracSobolev.critExp E s) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : MagneticFracDirichlet Ω s A,
      eLpNorm u.toLp (ENNReal.ofReal q) ((volume : Measure E).restrict Ω) ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := by
  obtain ⟨S_crit, hS_pos, hS⟩ :=
    RealFracSobolev.exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hs₀ hN
  have hgC_pos : 0 < (RealFracSobolev.gagliardoConst E s).toReal :=
    ENNReal.toReal_pos (RealFracSobolev.gagliardoConst_pos (E := E) s).ne'
      (RealFracSobolev.gagliardoConst_ne_top hs₀ hs₁)
  have hq_pos : 0 < q := by linarith
  have hcrit_pos : 0 < RealFracSobolev.critExp E s := RealFracSobolev.critExp_pos hs₀ hN
  have hexp_nn : 0 ≤ 1 / q - 1 / RealFracSobolev.critExp E s :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hq)
  set C₀ : ℝ := Real.sqrt (S_crit / (RealFracSobolev.gagliardoConst E s).toReal)
  have hC₀_pos : 0 < C₀ := Real.sqrt_pos.mpr (div_pos hS_pos hgC_pos)
  set fac : ℝ := (volume Ω).toReal ^ (1 / q - 1 / RealFracSobolev.critExp E s) + 1
  refine ⟨C₀ * fac, mul_pos hC₀_pos (by positivity), fun u ↦ ?_⟩
  set w : RealFracSobolev E s := u.absSobolev hs₀ hs₁
  have hcrit_bound : eLpNorm u.toLp (RealFracSobolev.critExpENN E s) (volume : Measure E) ≤
      ENNReal.ofReal C₀ * ENNReal.ofReal ‖u‖ := by
    have hnorm_eq : eLpNorm u.toLp (RealFracSobolev.critExpENN E s) (volume : Measure E) =
        eLpNorm w.toLp (RealFracSobolev.critExpENN E s) (volume : Measure E) :=
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
        ((u.absSobolev_toLp_ae hs₀ hs₁).mono fun x hx ↦ by
          rw [hx, Real.norm_of_nonneg (norm_nonneg _)])
    rw [hnorm_eq]
    have hsq : (eLpNorm w.toLp (RealFracSobolev.critExpENN E s) (volume : Measure E)).toReal ^ 2 ≤
        (C₀ * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hS_pos hgC_pos).le]
      have h3 : w.fracSeminormSq ≤ ‖u‖ ^ 2 / (RealFracSobolev.gagliardoConst E s).toReal :=
        (le_div_iff₀ hgC_pos).mpr (by linarith [u.mul_fracSeminormSq_absSobolev_le hs₀ hs₁])
      calc _ ≤ S_crit * (‖u‖ ^ 2 / (RealFracSobolev.gagliardoConst E s).toReal) :=
            (hS w).trans (mul_le_mul_of_nonneg_left h3 hS_pos.le)
        _ = S_crit / (RealFracSobolev.gagliardoConst E s).toReal * ‖u‖ ^ 2 := by ring
    rw [← ENNReal.ofReal_toReal (RealFracSobolev.memLp_critExp hs₀ hN w).eLpNorm_ne_top,
      ← ENNReal.ofReal_mul hC₀_pos.le]
    exact ENNReal.ofReal_le_ofReal (le_of_sq_le_sq hsq (mul_nonneg hC₀_pos.le (norm_nonneg u)))
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := (volume : Measure E).restrict Ω) (f := (u.toLp : E → ℂ))
    (p := ENNReal.ofReal q) (q := RealFracSobolev.critExpENN E s)
    (by rw [RealFracSobolev.critExpENN_def]; exact ENNReal.ofReal_le_ofReal hq)
    (Lp.aestronglyMeasurable u.toLp).restrict
  simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq_pos.le,
    RealFracSobolev.critExpENN_def, ENNReal.toReal_ofReal hcrit_pos.le] at hholder
  rw [← RealFracSobolev.critExpENN_def] at hholder
  have hvol_le : volume Ω ^ (1 / q - 1 / RealFracSobolev.critExp E s) ≤ ENNReal.ofReal fac := by
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hexp_nn hΩ.measure_lt_top.ne),
      ← ENNReal.toReal_rpow]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [fac]; linarith)
  calc eLpNorm u.toLp (ENNReal.ofReal q) ((volume : Measure E).restrict Ω)
      ≤ eLpNorm u.toLp (RealFracSobolev.critExpENN E s) ((volume : Measure E).restrict Ω) *
          volume Ω ^ (1 / q - 1 / RealFracSobolev.critExp E s) := hholder
    _ ≤ (ENNReal.ofReal C₀ * ENNReal.ofReal ‖u‖) * ENNReal.ofReal fac := by
        gcongr; exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hcrit_bound
    _ = ENNReal.ofReal (C₀ * fac) * ENNReal.ofReal ‖u‖ := by
        rw [ENNReal.ofReal_mul hC₀_pos.le]; ring

private theorem memLp_restrict_of_le_critExp {Ω : Set E} {s q : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) (hq1 : 1 ≤ q) (hq : q ≤ RealFracSobolev.critExp E s)
    (u : MagneticFracDirichlet Ω s A) :
    MemLp u.toLp (ENNReal.ofReal q) ((volume : Measure E).restrict Ω) := by
  obtain ⟨C, _, hC⟩ := exists_eLpNorm_restrict_le_mul_norm (A := A) hs₀ hs₁ hN hΩ hq1 hq
  exact memLp_iff.mpr <|
    (hC u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- **Continuous `L^q(Ω; ℂ)` Sobolev embedding** (`1 ≤ q ≤ 2^*_s`, requiring no local boundedness
assumption on the magnetic potential `A`). -/
def toLpQCLM {Ω : Set E} {s q : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ RealFracSobolev.critExp E s) :
    MagneticFracDirichlet Ω s A →L[ℝ] Lp ℂ (ENNReal.ofReal q) ((volume : Measure E).restrict Ω) :=
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
  let hspec := exists_eLpNorm_restrict_le_mul_norm (Ω := Ω) (A := A) hs₀ hs₁ hN hΩ hq1 hq
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq u).toLp u.toLp
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [(memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq (u + v)).coeFn_toLp,
          Lp.coeFn_add ((memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq u).toLp u.toLp)
            ((memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq v).toLp v.toLp),
          (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq u).coeFn_toLp,
          (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq v).coeFn_toLp,
          ae_restrict_of_ae (Lp.coeFn_add u.toLp v.toLp)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, toLp_add, h5, Pi.add_apply]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [(memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq u).toLp u.toLp),
          (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq u).coeFn_toLp,
          ae_restrict_of_ae (Lp.coeFn_smul c u.toLp)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, toLp_smul, h4, Pi.smul_apply] }
    hspec.choose
    (fun u ↦ by
      change ‖(memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq u).toLp u.toLp‖ ≤
        hspec.choose * ‖u‖
      rw [Lp.norm_def,
        eLpNorm_congr_ae (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ hq1 hq u).coeFn_toLp]
      have h := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hspec.choose_spec.2 u)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hspec.choose_spec.1.le,
        ENNReal.toReal_ofReal (norm_nonneg u)] at h)

/-- Almost-everywhere representative of `MagneticFracDirichlet.toLpQCLM` on `Ω`. -/
theorem coeFn_toLpQCLM {Ω : Set E} {s q : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) [Fact (1 ≤ ENNReal.ofReal q)]
    (hq : q ≤ RealFracSobolev.critExp E s) (u : MagneticFracDirichlet Ω s A) :
    toLpQCLM hs₀ hs₁ hN hΩ hq u =ᵐ[(volume : Measure E).restrict Ω] u.toLp :=
  (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ (ENNReal.one_le_ofReal.mp Fact.out) hq u).coeFn_toLp

private theorem tendsto_toWeakSpace_of_tendsto_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : ℕ → H} {v : H}
    (h : ∀ z : H, Tendsto (fun k ↦ ⟪z, u k⟫_ℝ) atTop (𝓝 ⟪z, v⟫_ℝ)) :
    Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H v)) := by
  rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
  let z : H := (InnerProductSpace.toDual ℝ H).symm f
  have hfz : ∀ x : H, f x = ⟪z, x⟫_ℝ := fun x ↦ by
    simpa only [z, InnerProductSpace.toDual_apply_apply] using
      (DFunLike.congr_fun ((InnerProductSpace.toDual ℝ H).apply_symm_apply f) x).symm
  simpa only [hfz] using h z

/-- **Weak-to-strong subcritical Rellich--Kondrachov convergence** (`1 ≤ q < 2^*_s`): on a bounded
set `Ω` with `0 < s < 1`, `2 * s < dim E`, and `LocallyEssBounded A volume`, weak convergence in
`MagneticFracDirichlet Ω s A` implies strong convergence of `toLpQCLM` in `L^q(Ω; ℂ)`. -/
theorem tendsto_toLpQCLM_of_weak {Ω : Set E} {s q : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : q < RealFracSobolev.critExp E s)
    {u : ℕ → MagneticFracDirichlet Ω s A} {v : MagneticFracDirichlet Ω s A}
    (hw : ∀ z : MagneticFracDirichlet Ω s A,
      Tendsto (fun k ↦ ⟪z, u k⟫_ℝ) atTop (𝓝 ⟪z, v⟫_ℝ)) :
    Tendsto (fun k ↦ toLpQCLM hs₀ hs₁ hN hΩ hq.le (u k)) atTop
      (𝓝 (toLpQCLM hs₀ hs₁ hN hΩ hq.le v)) := by
  let : Fact (0 < s) := ⟨hs₀⟩; let : Fact (s < 1) := ⟨hs₁⟩
  let : Fact (Bornology.IsBounded Ω) := ⟨hΩ⟩
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.mp Fact.out
  have hq_pos : 0 < q := by linarith
  have hw_weak := tendsto_toWeakSpace_of_tendsto_inner hw
  let Rop := reSobolevCLM (Ω := Ω) (s := s) (A := A) hs₀ hs₁ hΩ hA
  let Iop := imSobolevCLM (Ω := Ω) (s := s) (A := A) hs₀ hs₁ hΩ hA
  have hwk_comp : ∀ (T : MagneticFracDirichlet Ω s A →L[ℝ] RealFracSobolev E s),
      Tendsto (fun k ↦ toWeakSpace ℝ (RealFracSobolev E s) (T (u k))) atTop
        (𝓝 (toWeakSpace ℝ (RealFracSobolev E s) (T v))) := fun T ↦ by
    rw [tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro f
    simpa only [ContinuousLinearMap.comp_apply] using
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak) (f.comp T)
  set r : ℝ := max 2 q
  have hr2 : 2 ≤ r := le_max_left 2 q
  have hr_pos : 0 < r := by linarith
  have hqr : q ≤ r := le_max_right 2 q
  have hr_lt : r < RealFracSobolev.critExp E s :=
    max_lt (RealFracSobolev.two_lt_critExp hs₀ hN) hq
  obtain ⟨R, hΩ_ball⟩ := hΩ.subset_ball (0 : E)
  set μB := (volume : Measure E).restrict (ball (0 : E) R)
  have hre_norm := tendsto_eLpNorm_ball_of_weak_real hs₀ hN hr2 hr_lt R (hwk_comp Rop)
  have him_norm := tendsto_eLpNorm_ball_of_weak_real hs₀ hN hr2 hr_lt R (hwk_comp Iop)
  set fac : ℝ := (volume Ω).toReal ^ (1 / q - 1 / r)
  have hexp_nn : 0 ≤ 1 / q - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hq_pos hqr)
  have hle : ∀ k : ℕ,
      ‖toLpQCLM hs₀ hs₁ hN hΩ hq.le (u k) - toLpQCLM hs₀ hs₁ hN hΩ hq.le v‖ ≤
        fac * ((eLpNorm ((Rop (u k) - Rop v).toLp : E → ℝ) (ENNReal.ofReal r) μB).toReal +
          (eLpNorm ((Iop (u k) - Iop v).toLp : E → ℝ) (ENNReal.ofReal r) μB).toReal) := fun k ↦ by
    set d := u k - v
    rw [← map_sub, Lp.norm_def, eLpNorm_congr_ae (coeFn_toLpQCLM hs₀ hs₁ hN hΩ hq.le d)]
    have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (μ := (volume : Measure E).restrict Ω) (f := (d.toLp : E → ℂ))
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal r)
      (ENNReal.ofReal_le_ofReal hqr) (Lp.aestronglyMeasurable d.toLp).restrict
    simp only [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq_pos.le,
      ENNReal.toReal_ofReal hr_pos.le] at hholder
    have hsplit_r : eLpNorm d.toLp (ENNReal.ofReal r) μB ≤
        eLpNorm ((Rop d).toLp : E → ℝ) (ENNReal.ofReal r) μB +
          eLpNorm ((Iop d).toLp : E → ℝ) (ENNReal.ofReal r) μB := by
      have hae_d : (d.toLp : E → ℂ) =ᵐ[μB]
          (fun x ↦ (((Rop d).toLp x : ℝ) : ℂ)) +
            fun x ↦ Complex.I * (((Iop d).toLp x : ℝ) : ℂ) := by
        filter_upwards [ae_restrict_of_ae (Complex.reCLM.coeFn_compLp d.toLp),
          ae_restrict_of_ae (Complex.imCLM.coeFn_compLp d.toLp)] with x hrx hix
        change d.toLp x = (((Complex.reCLM.compLp d.toLp) x : ℝ) : ℂ) +
          Complex.I * (((Complex.imCLM.compLp d.toLp) x : ℝ) : ℂ)
        rw [hrx, hix, Complex.reCLM_apply, Complex.imCLM_apply, mul_comm Complex.I]
        exact (Complex.re_add_im (d.toLp x)).symm
      rw [eLpNorm_congr_ae hae_d]
      have hm1 : AEStronglyMeasurable (fun x : E ↦ (((Rop d).toLp x : ℝ) : ℂ)) μB :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _).restrict
      have hm2 : AEStronglyMeasurable (fun x : E ↦ Complex.I * (((Iop d).toLp x : ℝ) : ℂ)) μB :=
        (continuous_const.mul Complex.continuous_ofReal).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _).restrict
      have h1r : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (eLpNorm_add_le h1r).trans (add_le_add
        (le_of_eq (eLpNorm_congr_norm_ae hm1 (Lp.aestronglyMeasurable _).restrict
          (.of_forall fun x ↦ by simp)))
        (le_of_eq (eLpNorm_congr_norm_ae hm2 (Lp.aestronglyMeasurable _).restrict
          (.of_forall fun x ↦ by simp))))
    have hre_fin : eLpNorm ((Rop d).toLp : E → ℝ) (ENNReal.ofReal r) μB ≠ ⊤ :=
      ((RealFracSobolev.memLp_of_le_critExp hs₀ hN hr2 hr_lt.le (Rop d)).restrict _).eLpNorm_ne_top
    have him_fin : eLpNorm ((Iop d).toLp : E → ℝ) (ENNReal.ofReal r) μB ≠ ⊤ :=
      ((RealFracSobolev.memLp_of_le_critExp hs₀ hN hr2 hr_lt.le (Iop d)).restrict _).eLpNorm_ne_top
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hre_fin, him_fin⟩)
        (ENNReal.rpow_ne_top_of_nonneg hexp_nn hΩ.measure_lt_top.ne))
      (hholder.trans (mul_le_mul_of_nonneg_right
        ((eLpNorm_mono_measure _ (Measure.restrict_mono hΩ_ball le_rfl)).trans hsplit_r) zero_le))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add hre_fin him_fin, ← ENNReal.toReal_rpow,
      mul_comm, map_sub Rop, map_sub Iop] at hreal
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
    (by simpa only [add_zero, mul_zero] using (hre_norm.add him_norm).const_mul fac)

private theorem isCompactOperator_of_weak_to_strong {H F : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : H →L[ℝ] F}
    (hJ : ∀ {u : ℕ → H} {v : H},
      Tendsto (fun k ↦ toWeakSpace ℝ H (u k)) atTop (𝓝 (toWeakSpace ℝ H v)) →
      Tendsto (fun k ↦ J (u k)) atTop (𝓝 (J v))) : IsCompactOperator J := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one).mpr ?_
  have hw_sub : ∀ {u : ℕ → H}, (∀ k, u k ∈ closedBall (0 : H) 1) →
      ∃ (v : H) (φ : ℕ → ℕ), StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (u (φ k))) atTop (𝓝 (toWeakSpace ℝ H v)) := by
    intro u hu
    have hcmp : IsCompact (toWeakSpace ℝ H '' closedBall (0 : H) 1) :=
      isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_innerProductSpace 0 1
    obtain ⟨_, ⟨v, _, rfl⟩, φ, hφ, hlim⟩ := isSeqCompact_toWeakSpace_of_isCompact hcmp
      (x := fun k ↦ toWeakSpace ℝ H (u k)) (fun k ↦ ⟨u k, hu k, rfl⟩)
    exact ⟨v, φ, hφ, hlim⟩
  have hw_closed : IsClosed (toWeakSpace ℝ H '' closedBall (0 : H) 1) := by
    have hc := (convex_closedBall (0 : H) 1).toWeakSpace_closure ℝ
    rw [isClosed_closedBall.closure_eq] at hc; rw [hc]; exact isClosed_closure
  have hclosed : IsClosed ((J : _ → _) '' closedBall 0 1) := by
    refine IsSeqClosed.isClosed fun y y₀ hy hlim ↦ ?_
    choose u hu_ball huy using hy; obtain ⟨v, φ, hφ, hu_weak⟩ := hw_sub hu_ball
    have heq : J v = y₀ := tendsto_nhds_unique (hJ hu_weak)
      ((hlim.comp hφ.tendsto_atTop).congr fun k ↦ (huy (φ k)).symm)
    obtain ⟨_, hw_mem, hw_eq⟩ := hw_closed.mem_of_tendsto hu_weak
      (.of_forall fun k ↦ mem_image_of_mem _ (hu_ball (φ k)))
    exact ⟨v, ((toWeakSpace ℝ _).injective hw_eq) ▸ hw_mem, heq⟩
  change IsCompact (closure ((J : _ → _) '' closedBall 0 1))
  rw [hclosed.closure_eq]; refine IsSeqCompact.isCompact fun y hy ↦ ?_
  have hy' := hy; choose u hu_ball huy using hy'; obtain ⟨v, φ, hφ, hu_weak⟩ := hw_sub hu_ball
  have hJu : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (J v)) := (hJ hu_weak).congr fun k ↦ huy (φ k)
  exact ⟨J v, hclosed.mem_of_tendsto hJu (.of_forall fun k ↦ hy (φ k)), φ, hφ, hJu⟩

/-- **Compact Rellich--Kondrachov embedding** (`1 ≤ q < 2^*_s`): on a bounded set `Ω` with
`0 < s < 1`, `2 * s < dim E`, and `LocallyEssBounded A volume`, the embedding
`toLpQCLM : MagneticFracDirichlet Ω s A →L[ℝ] Lp ℂ (ENNReal.ofReal q) (volume.restrict Ω)` is a
compact operator. -/
theorem isCompactOperator_toLpQCLM {Ω : Set E} {s q : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    [Fact (1 ≤ ENNReal.ofReal q)] (hq : q < RealFracSobolev.critExp E s) :
    IsCompactOperator (toLpQCLM (A := A) hs₀ hs₁ hN hΩ hq.le) := by
  let : Fact (0 < s) := ⟨hs₀⟩; let : Fact (s < 1) := ⟨hs₁⟩
  let : Fact (Bornology.IsBounded Ω) := ⟨hΩ⟩
  refine isCompactOperator_of_weak_to_strong fun {u v} hw ↦
    tendsto_toLpQCLM_of_weak hs₀ hs₁ hN hΩ hA hq fun z ↦ ?_
  simpa only [innerSL_apply_apply] using
    (tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ z)

private theorem eLpNorm_tsum_le_tsum_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℕ → α → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ) :
    eLpNorm (fun x ↦ ∑' k : ℕ, g k x) p μ ≤ ∑' k : ℕ, eLpNorm (g k) p μ := by
  refine eLpNorm_ennreal_le_of_ae_tendsto (u := atTop)
    (fun N ↦ (Finset.range N).aemeasurable_fun_sum fun k _ ↦ hg k)
    (.of_forall fun x ↦ ENNReal.tendsto_nat_tsum fun k ↦ g k x) (.of_forall fun N ↦ ?_)
  have hsum : (fun x ↦ ∑ k ∈ Finset.range N, g k x) = ∑ k ∈ Finset.range N, g k := by ext x; simp
  rw [hsum]; exact (eLpNorm_sum_le hp).trans (sum_le_tsum _)

/-- **Simultaneous multi-exponent dominated subsequence**: every norm-bounded sequence in
`MagneticFracDirichlet Ω s A` (`0 < s < 1`, `2 * s < dim E`, bounded `Ω`, locally essentially
bounded `A`) admits a strictly increasing subsequence `φ`, a limit `v`, and a nonnegative
dominating function `w ∈ ⋂_{1 ≤ q < 2^*_s} L^q(Ω)` such that `u ∘ φ ⇀ v` weakly in `X_{0, A}(Ω)`,
`toLpQCLM (u ∘ φ) → toLpQCLM v` strongly in `L^q(Ω)` for every `1 ≤ q < 2^*_s`,
`(u (φ k)).toLp x → v.toLp x` almost everywhere on `Ω`, and `‖(u (φ k)).toLp x‖ ≤ w x` for every
`k` and almost every `x ∈ Ω`. -/
theorem exists_weak_and_strong_lp_subseq {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    {u : ℕ → MagneticFracDirichlet Ω s A} {M : ℝ} (hM : ∀ k, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : MagneticFracDirichlet Ω s A) (w : E → ℝ),
      StrictMono φ ∧
      (∀ z : MagneticFracDirichlet Ω s A, Tendsto (fun k ↦ ⟪z, u (φ k)⟫_ℝ) atTop (𝓝 ⟪z, v⟫_ℝ)) ∧
      (∀ (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] (hq : q < RealFracSobolev.critExp E s),
        Tendsto (fun k ↦ toLpQCLM hs₀ hs₁ hN hΩ hq.le (u (φ k))) atTop
          (𝓝 (toLpQCLM hs₀ hs₁ hN hΩ hq.le v))) ∧
      (∀ᵐ x ∂(volume : Measure E).restrict Ω,
        Tendsto (fun k ↦ (u (φ k)).toLp x) atTop (𝓝 (v.toLp x))) ∧
      (∀ q : ℝ, 1 ≤ q → q < RealFracSobolev.critExp E s →
        MemLp w (ENNReal.ofReal q) ((volume : Measure E).restrict Ω)) ∧
      (∀ k : ℕ, ∀ᵐ x ∂(volume : Measure E).restrict Ω, ‖(u (φ k)).toLp x‖ ≤ w x) := by
  obtain ⟨ψ, hψ, v, _, _, hw_ψ⟩ := exists_weak_tendsto_subseq hs₀ hs₁ hΩ hM
  set qstar : ℝ := RealFracSobolev.critExp E s
  have h2_lt : 2 < qstar := RealFracSobolev.two_lt_critExp hs₀ hN
  set qseq : ℕ → ℝ := fun m ↦ qstar - (qstar - 1) / ((m : ℝ) + 2)
  have hqseq_ge1 : ∀ m : ℕ, 1 ≤ qseq m := fun m ↦ by
    dsimp only [qseq]
    linarith [div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ qstar - 1) zero_lt_two
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (2 : ℝ) ≤ (m : ℝ) + 2)]
  have hqseq_lt : ∀ m : ℕ, qseq m < qstar := fun m ↦ by
    dsimp only [qseq]
    linarith [div_pos (by linarith : 0 < qstar - 1) (by positivity : 0 < (m : ℝ) + 2)]
  have hqseq_fact : ∀ m : ℕ, Fact (1 ≤ ENNReal.ofReal (qseq m)) := fun m ↦
    ⟨ENNReal.one_le_ofReal.mpr (hqseq_ge1 m)⟩
  set μΩ := (volume : Measure E).restrict Ω
  have hconv_m : ∀ m : ℕ,
      Tendsto (fun n ↦ eLpNorm ((u (ψ n) - v).toLp : E → ℂ) (ENNReal.ofReal (qseq m)) μΩ)
        atTop (𝓝 0) := fun m ↦ by
    let : Fact (1 ≤ ENNReal.ofReal (qseq m)) := hqseq_fact m
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal
        ‖toLpQCLM hs₀ hs₁ hN hΩ (hqseq_lt m).le (u (ψ n)) -
          toLpQCLM hs₀ hs₁ hN hΩ (hqseq_lt m).le v‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_iff_norm_sub_tendsto_zero.mp
          (tendsto_toLpQCLM_of_weak hs₀ hs₁ hN hΩ hA (hqseq_lt m) hw_ψ))
    refine hofReal.congr fun n ↦ ?_
    rw [← map_sub, Lp.norm_def,
      eLpNorm_congr_ae (coeFn_toLpQCLM hs₀ hs₁ hN hΩ (hqseq_lt m).le (u (ψ n) - v)),
      ENNReal.ofReal_toReal
        (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ (hqseq_ge1 m) (hqseq_lt m).le _).eLpNorm_ne_top]
  have hev_k : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ m ∈ Finset.range (k + 1),
      eLpNorm ((u (ψ n) - v).toLp : E → ℂ) (ENNReal.ofReal (qseq m)) μΩ ≤
        (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    rw [eventually_all_finset]; intro m _
    exact ((tendsto_order.mp (hconv_m m)).2 _
      (ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k)).mono fun _ hn ↦ hn.le
  obtain ⟨idx, hidx_mono, hidx_spec⟩ := Filter.extraction_forall_of_eventually hev_k
  let φ : ℕ → ℕ := ψ ∘ idx
  have hw_φ : ∀ z : MagneticFracDirichlet Ω s A,
      Tendsto (fun k ↦ ⟪z, u (φ k)⟫_ℝ) atTop (𝓝 ⟪z, v⟫_ℝ) := fun z ↦
    (hw_ψ z).comp hidx_mono.tendsto_atTop
  let d : ℕ → E → ℝ≥0∞ := fun k x ↦ ‖(u (φ k)).toLp x - v.toLp x‖ₑ
  have hd_meas : ∀ k, AEMeasurable (d k) μΩ := fun k ↦
    ((Lp.aestronglyMeasurable (u (φ k)).toLp).sub (Lp.aestronglyMeasurable v.toLp)).restrict.eNorm
  have hd_eq_sub : ∀ (m k : ℕ), eLpNorm (d k) (ENNReal.ofReal (qseq m)) μΩ =
      eLpNorm ((u (φ k) - v).toLp : E → ℂ) (ENNReal.ofReal (qseq m)) μΩ := fun m k ↦ by
    have hae : (fun x ↦ (u (φ k)).toLp x - v.toLp x) =ᵐ[μΩ] ((u (φ k) - v).toLp : E → ℂ) :=
      ae_restrict_of_ae (toLp_sub (u (φ k)) v ▸ Lp.coeFn_sub _ _).symm
    exact (eLpNorm_eNorm (fun x ↦ (u (φ k)).toLp x - v.toLp x)
      ((Lp.aestronglyMeasurable (u (φ k)).toLp).sub
        (Lp.aestronglyMeasurable v.toLp)).restrict).trans (eLpNorm_congr_ae hae)
  let S : E → ℝ≥0∞ := fun x ↦ ∑' k : ℕ, d k x
  have hS_eLpNorm_lt : ∀ m : ℕ, eLpNorm S (ENNReal.ofReal (qseq m)) μΩ < ⊤ := fun m ↦
    (eLpNorm_tsum_le_tsum_eLpNorm (hqseq_fact m).out hd_meas).trans_lt <|
      tsum_lt_top_of_tail_geom m
        (fun k _ ↦ by rw [hd_eq_sub m k]; exact (memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ
          (hqseq_ge1 m) (hqseq_lt m).le _).eLpNorm_lt_top)
        (fun k hkm ↦ by rw [hd_eq_sub m k]; exact hidx_spec k m (Finset.mem_range.mpr
          (Nat.lt_succ_of_le hkm)))
  have hS_lt_top_ae : ∀ᵐ x ∂μΩ, S x < ⊤ :=
    ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le (hqseq_fact 0).out).ne' (hS_eLpNorm_lt 0).ne
  let w : E → ℝ := fun x ↦ ‖v.toLp x‖ + (S x).toReal
  have hS_aemeas : AEMeasurable S μΩ := AEMeasurable.tsum hd_meas
  refine ⟨φ, v, w, hψ.comp hidx_mono, hw_φ,
    fun q _ hq ↦ tendsto_toLpQCLM_of_weak hs₀ hs₁ hN hΩ hA hq hw_φ, ?_, ?_, ?_⟩
  · filter_upwards [hS_lt_top_ae] with x hx
    have hsum : Summable (fun k ↦ ‖(u (φ k)).toLp x - v.toLp x‖) := by
      simpa only [d, toReal_eNorm] using ENNReal.summable_toReal (f := fun k ↦ d k x) hx.ne
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hsum.tendsto_atTop_zero
  · intro q _ hq_lt
    obtain ⟨m, hm⟩ : ∃ m : ℕ, q ≤ qseq m := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((qstar - 1) / (qstar - q))
      refine ⟨m, ?_⟩; dsimp only [qseq]
      have h2 : (qstar - 1) / ((m : ℝ) + 2) < qstar - q := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
        nlinarith [(div_lt_iff₀ (sub_pos.mpr hq_lt)).mp
          (hm.trans (by linarith : (m : ℝ) < (m : ℝ) + 2))]
      linarith
    have hmem_S : MemLp (fun x ↦ (S x).toReal) (ENNReal.ofReal (qseq m)) μΩ :=
      memLp_iff.mpr <| lt_of_le_of_lt (eLpNorm_mono_eNorm_ae
        hS_aemeas.ennreal_toReal.aestronglyMeasurable (.of_forall fun x ↦ by
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, eNorm_eq_self]
          exact ENNReal.ofReal_toReal_le)) (hS_eLpNorm_lt m)
    have : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ.measure_lt_top⟩
    exact ((memLp_restrict_of_le_critExp hs₀ hs₁ hN hΩ (hqseq_ge1 m) (hqseq_lt m).le
      v).norm.add hmem_S).mono_exponent (ENNReal.ofReal_le_ofReal hm)
  · intro k; filter_upwards [hS_lt_top_ae] with x hx
    have hreal : ‖(u (φ k)).toLp x - v.toLp x‖ ≤ (S x).toReal := by
      simpa only [d, toReal_eNorm] using ENNReal.toReal_mono hx.ne (le_tsum (fun j ↦ d j x) k)
    calc ‖(u (φ k)).toLp x‖ ≤ ‖v.toLp x‖ + ‖(u (φ k)).toLp x - v.toLp x‖ := by
          simpa only [sub_add_cancel] using norm_le_norm_add_norm_sub' ((u (φ k)).toLp x) (v.toLp x)
      _ ≤ w x := add_le_add_right hreal _

/-- **Principal eigenfunction attainment**: when `0 < s < 1`, `2 * s < dim E`, `Ω` is bounded,
`LocallyEssBounded A volume`, and `MagneticFracDirichlet Ω s A` is nontrivial, there exists an
`L²`-normalized principal eigenfunction `e₁` attaining `firstEigenvalue Ω s A` and solving the
weak Euler--Lagrange equation. -/
theorem exists_principalEigenfunction {Ω : Set E} {s : ℝ} {A : E → E}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < (Module.finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded Ω) (hA : PaperLib.MeasureTheory.LocallyEssBounded A volume)
    [Nontrivial (MagneticFracDirichlet Ω s A)] :
    ∃ e₁ : MagneticFracDirichlet Ω s A,
      ‖e₁.toLp‖ = 1 ∧ ‖e₁‖ ^ 2 = firstEigenvalue Ω s A ∧
      ∀ φ : MagneticFracDirichlet Ω s A,
        ⟪e₁, φ⟫_ℝ = firstEigenvalue Ω s A * RCLike.re ⟪e₁.restrictL2, φ.restrictL2⟫_ℂ := by
  set lam : ℝ := firstEigenvalue Ω s A
  have hlam_pos : 0 < lam := firstEigenvalue_pos hs₀ hs₁ hΩ
  have hne : ((fun u : MagneticFracDirichlet Ω s A ↦
      ‖u‖ ^ 2 / ‖u.toLp‖ ^ 2) '' {u | u ≠ 0}).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := exists_ne (0 : MagneticFracDirichlet Ω s A); exact ⟨_, ⟨u₀, hu₀, rfl⟩⟩
  have hmin_seq : ∀ k : ℕ, ∃ w : MagneticFracDirichlet Ω s A,
      ‖w.toLp‖ = 1 ∧ ‖w‖ ^ 2 < lam + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (show lam < lam + 1 / ((k : ℝ) + 1) by
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    have hu_pos : 0 < ‖u.toLp‖ := norm_toLp_pos_of_ne_zero hu
    refine ⟨‖u.toLp‖⁻¹ • u, ?_, ?_⟩
    · rw [toLp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
        inv_mul_cancel₀ hu_pos.ne']
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), mul_pow, inv_pow,
        inv_mul_eq_div]; exact hlt
  choose w hw_l2 hw_eng using hmin_seq
  have hbdd : ∀ k : ℕ, ‖w k‖ ≤ Real.sqrt (lam + 1) := fun k ↦
    le_of_sq_le_sq (by
      rw [Real.sq_sqrt (by positivity)]
      linarith [hw_eng k, div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1) (by positivity)])
      (Real.sqrt_nonneg _)
  obtain ⟨φ, hφ_mono, e₁, _, _, hw_φ⟩ := exists_weak_tendsto_subseq hs₀ hs₁ hΩ hbdd
  have h2_lt : (2 : ℝ) < RealFracSobolev.critExp E s := RealFracSobolev.two_lt_critExp hs₀ hN
  have : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩
  have hL2_lim := tendsto_toLpQCLM_of_weak hs₀ hs₁ hN hΩ hA h2_lt hw_φ
  have hnorm_eq : ∀ u : MagneticFracDirichlet Ω s A,
      ‖toLpQCLM hs₀ hs₁ hN hΩ h2_lt.le u‖ = ‖u.toLp‖ := fun u ↦ by
    rw [← norm_restrictL2, Lp.norm_def, Lp.norm_def]; congr 1
    calc eLpNorm (toLpQCLM hs₀ hs₁ hN hΩ h2_lt.le u) (ENNReal.ofReal (2 : ℝ)) (volume.restrict Ω)
        = eLpNorm u.toLp (ENNReal.ofReal (2 : ℝ)) (volume.restrict Ω) :=
          eLpNorm_congr_ae (coeFn_toLpQCLM hs₀ hs₁ hN hΩ h2_lt.le u)
      _ = eLpNorm u.toLp 2 (volume.restrict Ω) := by rw [ENNReal.ofReal_ofNat]
      _ = eLpNorm u.restrictL2 2 (volume.restrict Ω) :=
          eLpNorm_congr_ae (coeFn_restrictL2 u).symm
  have he₁_l2 : ‖e₁.toLp‖ = 1 := by
    have h1 := hL2_lim.norm; simp_rw [hnorm_eq, hw_l2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have he₁_eng_le : ‖e₁‖ ^ 2 ≤ lam := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt ε⁻¹
    have hsub_le : ∀ k : ℕ, ‖w (φ (k + K))‖ ≤ Real.sqrt (lam + ε) := fun k ↦
      le_of_sq_le_sq (by
        rw [Real.sq_sqrt (by positivity)]
        have hge : (K : ℝ) ≤ (φ (k + K) : ℝ) :=
          Nat.cast_le.mpr ((Nat.le_add_left K k).trans (hφ_mono.id_le _))
        have hinv : 1 / ((φ (k + K) : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [(inv_lt_iff_one_lt_mul₀' hε).mp hK]
        linarith [hw_eng (φ (k + K))]) (Real.sqrt_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg e₁)
      (norm_le_of_tendsto_inner (fun z ↦ (hw_φ z).comp (tendsto_add_atTop_nat K)) hsub_le) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have he₁_eng : ‖e₁‖ ^ 2 = lam :=
    le_antisymm he₁_eng_le (by simpa [he₁_l2] using firstEigenvalue_mul_norm_toLp_sq_le e₁)
  refine ⟨e₁, he₁_l2, he₁_eng, fun ψ ↦ ?_⟩
  set a : ℝ := ‖ψ‖ ^ 2 - lam * ‖ψ.restrictL2‖ ^ 2
  set b : ℝ := ⟪e₁, ψ⟫_ℝ - lam * RCLike.re ⟪e₁.restrictL2, ψ.restrictL2⟫_ℂ
  refine sub_eq_zero.mp (by_contra fun hne_b ↦ ?_)
  set t : ℝ := -b / (|a| + 1)
  have h0 := firstEigenvalue_mul_norm_toLp_sq_le (e₁ + t • ψ)
  rw [← norm_restrictL2] at h0
  have hlhs : ‖e₁ + t • ψ‖ ^ 2 = ‖e₁‖ ^ 2 + 2 * t * ⟪e₁, ψ⟫_ℝ + t ^ 2 * ‖ψ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ψ e₁]
    simp only [conj_trivial]; ring
  have hrhs : ‖(e₁ + t • ψ).restrictL2‖ ^ 2 =
      ‖e₁.restrictL2‖ ^ 2 + 2 * t * RCLike.re ⟪e₁.restrictL2, ψ.restrictL2⟫_ℂ +
        t ^ 2 * ‖ψ.restrictL2‖ ^ 2 := by
    rw [restrictL2_add, restrictL2_smul, norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_add_left, inner_add_right, inner_add_right,
      show t • ψ.restrictL2 = (t : ℂ) • ψ.restrictL2 from by
        simpa only [Complex.coe_algebraMap] using (algebraMap_smul ℂ t ψ.restrictL2).symm,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    simp only [map_add, RCLike.re_to_complex, Complex.conj_ofReal, Complex.re_ofReal_mul]
    rw [← RCLike.re_to_complex (x := ⟪e₁.restrictL2, e₁.restrictL2⟫_ℂ),
      ← RCLike.re_to_complex (x := ⟪ψ.restrictL2, ψ.restrictL2⟫_ℂ),
      ← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner, ← inner_conj_symm e₁.restrictL2 ψ.restrictL2]
    simp only [Complex.conj_re]; ring
  rw [hlhs, hrhs, he₁_eng, norm_restrictL2, he₁_l2, one_pow] at h0
  have hta : t ^ 2 * a ≤ t ^ 2 * (|a| + 1) :=
    mul_le_mul_of_nonneg_left ((le_abs_self a).trans (by linarith)) (sq_nonneg t)
  have hval : t ^ 2 * (|a| + 1) + 2 * t * b = -(b ^ 2 / (|a| + 1)) := by
    dsimp only [t]; field_simp [(by positivity : (0 : ℝ) < |a| + 1).ne']; ring
  linarith [neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hne_b) (by positivity : 0 < |a| + 1))]

/-- **Necessity of boundedness of `Ω`**: on `Ω = Set.univ`, translating a nonzero compactly
supported function produces a norm-bounded sequence in `MagneticFracDirichlet Set.univ s 0` with
no `L²`-convergent subsequence. -/
theorem exists_bounded_not_compact_univ {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ u : ℕ → MagneticFracDirichlet (Set.univ : Set E) s (0 : E → E),
      (∃ M : ℝ, ∀ k, ‖u k‖ ≤ M) ∧
      ¬ ∃ (φ : ℕ → ℕ) (g : Lp ℂ 2 (volume : Measure E)),
        StrictMono φ ∧ Tendsto (fun k ↦ (u (φ k)).toLp) atTop (𝓝 g) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  obtain ⟨w, hw_mem, hw_ne⟩ := RealFracSobolev.exists_nonzero_mem_zeroOutsideSubmodule (s := s)
    (isOpen_ball (x := (0 : E)) (ε := 1)) (nonempty_ball.mpr zero_lt_one)
  let u₀ := ofRealZeroOutside hs₀ hs₁ hw_mem
  have hu₀_pos : 0 < ‖u₀.toLp‖ := norm_toLp_pos_of_ne_zero fun h0 ↦ hw_ne <|
    RealFracSobolev.toLp_injective <| norm_eq_zero.mp <| by
      rw [← norm_ofRealZeroOutside_toLp hs₀ hs₁ hw_mem]
      change ‖u₀.toLp‖ = 0; rw [h0, toLp_zero, norm_zero]
  set η : E → ℂ := (Lp.aestronglyMeasurable u₀.toLp).mk u₀.toLp
  have hη_meas : Measurable η := (Lp.aestronglyMeasurable u₀.toLp).measurable_mk
  have hu₀_ae : (u₀.toLp : E → ℂ) =ᵐ[volume] η := (Lp.aestronglyMeasurable u₀.toLp).ae_eq_mk
  let η' : E → ℂ := (ball (0 : E) 1).indicator η
  have hη'_meas : Measurable η' := hη_meas.indicator isOpen_ball.measurableSet
  have hu₀_ae' : (u₀.toLp : E → ℂ) =ᵐ[volume] η' := by
    filter_upwards [hu₀_ae, u₀.ae_zero_outside] with x hx h0
    by_cases hxB : x ∈ ball (0 : E) 1
    · simp [η', hxB, hx]
    · simp [η', hxB, h0 hxB]
  let shift : ℕ → E := fun k ↦ ((3 * (k : ℝ)) : ℝ) • e₀
  let f : ℕ → E → ℂ := fun k x ↦ η' (x - shift k)
  have hf_mem : ∀ k, MemLp (f k) 2 (volume : Measure E) := fun k ↦
    ((Lp.memLp u₀.toLp).ae_eq hu₀_ae').comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure E) (shift k))
  have hshift_eq : ∀ k, (∫⁻ p : E × E,
        ‖((hf_mem k).toLp (f k)) p.1 -
          magneticPhase (0 : E → E) p.1 p.2 * ((hf_mem k).toLp (f k)) p.2‖ₑ ^ 2 /
          ‖p.1 - p.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + 2 * s)
      ∂((volume : Measure E).prod (volume : Measure E))) = ENNReal.ofReal (‖u₀‖ ^ 2) := fun k ↦ by
    rw [lintegral_zeroPot_shift_eq hη'_meas (shift k) (hf_mem k).coeFn_toLp,
      ofReal_norm_sq_eq_lintegral u₀]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hu₀_ae',
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hu₀_ae'] with p hp1 hp2
    simp only [Function.comp_apply] at hp1 hp2; rw [hp1, hp2, magneticPhase_zero_pot, one_mul]
  let u : ℕ → MagneticFracDirichlet (Set.univ : Set E) s (0 : E → E) := fun k ↦
    ⟨(hf_mem k).toLp (f k), .of_forall fun _ hx ↦ (hx trivial).elim,
      memLp_magneticDiffFun_of_lintegral_lt_top PaperLib.MeasureTheory.locallyEssBounded_zero
        ((hshift_eq k) ▸ ENNReal.ofReal_lt_top)⟩
  have hu_norm : ∀ k : ℕ, ‖u k‖ = ‖u₀‖ := fun k ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
      (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp <|
        (ofReal_norm_sq_eq_lintegral (u k)).trans (hshift_eq k)
  refine ⟨u, ⟨‖u₀‖, fun k ↦ (hu_norm k).le⟩, ?_⟩
  rintro ⟨φ, g, hφ_mono, hlim⟩
  have hsep : ∀ {i j : ℕ}, i ≠ j → ‖u₀.toLp‖ ≤ ‖(u i).toLp - (u j).toLp‖ := fun {i j} hij ↦ by
    have hdisj : ∀ x : E, f i x = 0 ∨ f j x = 0 := fun x ↦ by
      by_contra h; push Not at h
      have hi1 : ‖x - shift i‖ < 1 :=
        mem_ball_zero_iff.mp (by_contra fun hxB ↦ h.1 (indicator_of_notMem hxB _))
      have hj1 : ‖x - shift j‖ < 1 :=
        mem_ball_zero_iff.mp (by_contra fun hxB ↦ h.2 (indicator_of_notMem hxB _))
      have hdist : 3 ≤ ‖shift i - shift j‖ := by
        rw [show shift i - shift j = (3 * ((i : ℝ) - (j : ℝ))) • e₀ by
          dsimp only [shift]; rw [← sub_smul]; congr 1; ring, norm_smul, Real.norm_eq_abs, he₀,
          mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      linarith [calc ‖shift i - shift j‖ = ‖(x - shift j) - (x - shift i)‖ := by abel_nf
        _ ≤ ‖x - shift j‖ + ‖x - shift i‖ := norm_sub_le _ _]
    have hnorm_fi : ‖(u i).toLp‖ = ‖u₀.toLp‖ := by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      calc eLpNorm (u i).toLp 2 volume = eLpNorm (f i) 2 volume :=
            eLpNorm_congr_ae (hf_mem i).coeFn_toLp
        _ = eLpNorm η' 2 volume := eLpNorm_comp_measurePreserving hη'_meas.aestronglyMeasurable
              (measurePreserving_sub_right (volume : Measure E) (shift i))
        _ = eLpNorm u₀.toLp 2 volume := (eLpNorm_congr_ae hu₀_ae').symm
    rw [← hnorm_fi, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
    filter_upwards [(hf_mem i).coeFn_toLp, (hf_mem j).coeFn_toLp,
      Lp.coeFn_sub (u i).toLp (u j).toLp] with x hi hj hsub
    rw [hsub, Pi.sub_apply]
    change ‖((hf_mem i).toLp (f i)) x‖ ≤ ‖((hf_mem i).toLp (f i)) x - ((hf_mem j).toLp (f j)) x‖
    rw [hi, hj]; rcases hdisj x with h0 | h0
    · rw [h0, norm_zero]; exact norm_nonneg _
    · rw [h0, sub_zero]
  obtain ⟨N, hN_cau⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ‖u₀.toLp‖ hu₀_pos
  have hlt := hN_cau N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hlt; linarith [hsep (hφ_mono (Nat.lt_succ_self N)).ne]
end SubcriticalEmbeddings
end PaperLib.MagneticSobolev.MagneticFracDirichlet
