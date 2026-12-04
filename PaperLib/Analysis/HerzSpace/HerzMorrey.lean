module

public import PaperLib.Analysis.HarmonicAnalysis.FractionalMaximal.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MorreySpace.Basic
public import PaperLib.Analysis.HerzSpace.Basic

import PaperLib.Analysis.HerzSpace.Maximal
import PaperLib.Analysis.HerzSpace.RieszPotential
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Homogeneous Herz–Morrey Spaces and Fractional Integral Boundedness

This module develops the theory of homogeneous Herz–Morrey spaces
$M\dot{K}_{p, q}^{\alpha, \lambda}$ on pseudometric and finite-dimensional normed measure spaces,
following Lu, Yang, and Hu, *Herz Type Spaces and Their Application* (Science Press, 2008):

1. **Truncated and Morrey-weighted homogeneous Herz quasi-seminorms**:
   `MeasureTheory.eHomHerzMorreyTruncNorm` and `MeasureTheory.eHomHerzMorreyNorm`, together with
   exponent specializations, upper-bound characterizations, dyadic shift reindexing on
   `Set.Iic k₀`, and shifted-shell Morrey bounds.
2. **Algebraic, order, and submodule API**: almost-everywhere congruence and monotonicity,
   homogeneity, Minkowski triangle inequality (`1 ≤ p, q`), secondary exponent monotonicity
   (`0 < q₀ ≤ q₁`), the membership predicate `MeasureTheory.MemHomHerzMorrey`, and the submodule
   `MeasureTheory.homHerzMorreySubmodule`.
3. **Scale coincidences and Morrey embedding**: the $\lambda = 0$ coincidence
   $M\dot{K}_{p, q}^{\alpha, 0} = \dot{K}_p^{\alpha, q}$, the $\alpha = 0, p = q$ Morrey embedding
   $\mathcal{M}^{p, p\lambda} \hookrightarrow M\dot{K}_{p, p}^{0, \lambda}$, and the
   constant-function witness separating $M\dot{K}_{1, 1}^{0, 1}(\mathbb{R})$ from
   $\dot{K}_1^{0, 1}(\mathbb{R})$.
4. **Fractional maximal and Riesz potential boundedness**: Hardy–Littlewood–Sobolev boundedness of
   `MeasureTheory.fractionalMaximalFunction` and `TauCeti.rieszPotential` on homogeneous Herz and
   homogeneous Herz–Morrey spaces.

## Main declarations

* `MeasureTheory.eHomHerzMorreyTruncNorm`, `MeasureTheory.eHomHerzMorreyNorm`,
  `MeasureTheory.MemHomHerzMorrey`, `MeasureTheory.homHerzMorreySubmodule`: truncated and
  full homogeneous Herz–Morrey extended quasi-seminorms, membership predicate, and submodule.
* `MeasureTheory.eFamLpNorm_iic_shift`, `MeasureTheory.eFamLpNorm_iic_shifted_shell_le`:
  translation reindexing on `Set.Iic k₀` and shifted-shell upper bound.
* `MeasureTheory.eHomHerzMorreyNorm_zero_morrey_eq_eHomHerzNorm`,
  `MeasureTheory.memHomHerzMorrey_zero_morrey_iff_memHomHerz`,
  `MeasureTheory.eHomHerzMorreyNorm_zero_weight_le_eMorreySeminorm`,
  `MeasureTheory.eHomHerzMorreyNorm_zero_weight_div_le_eMorreySeminorm`,
  `MeasureTheory.MemMorrey.memHomHerzMorrey`,
  `MeasureTheory.MemMorrey.memHomHerzMorrey_div`,
  `MeasureTheory.exists_memHomHerzMorrey_and_not_memHomHerz_volume`: scale coincidences, Morrey
  embedding, and separating witness.
* `MeasureTheory.exists_eHomHerzNorm_fractionalMaximalFunction_le`,
  `MeasureTheory.MemHomHerz.fractionalMaximalFunction`,
  `MeasureTheory.exists_eHomHerzMorreyNorm_rieszPotential_le`,
  `MeasureTheory.exists_eHomHerzMorreyNorm_fractionalMaximalFunction_le`,
  `MeasureTheory.MemHomHerzMorrey.rieszPotential`,
  `MeasureTheory.MemHomHerzMorrey.fractionalMaximalFunction`: fractional maximal and Riesz potential
  boundedness on homogeneous Herz and Herz–Morrey spaces.
-/

@[expose] public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Truncated and Morrey-Weighted Homogeneous Herz Quasi-Seminorms -/

section Definitions

variable {E F F' : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]

/-- Translation reindexing for `eFamLpNorm` over `Set.Iic k₀`: shifting the index by `j : ℤ`
identifies `eFamLpNorm q` on `Set.Iic k₀` with `eFamLpNorm q` on `Set.Iic (k₀ + j)`. -/
theorem eFamLpNorm_iic_shift (q : ℝ≥0∞) (k₀ j : ℤ) (u : ℤ → ℝ≥0∞) :
    eFamLpNorm q (fun k : Set.Iic k₀ ↦ u ((k : ℤ) + j)) =
      eFamLpNorm q (fun k : Set.Iic (k₀ + j) ↦ u (k : ℤ)) := by
  let e : Set.Iic k₀ ≃ Set.Iic (k₀ + j) :=
    { toFun := fun k ↦ ⟨(k : ℤ) + j, by have := k.2; simp only [Set.mem_Iic] at this ⊢; omega⟩
      invFun := fun k ↦ ⟨(k : ℤ) - j, by have := k.2; simp only [Set.mem_Iic] at this ⊢; omega⟩
      left_inv := fun k ↦ Subtype.ext (by dsimp; omega)
      right_inv := fun k ↦ Subtype.ext (by dsimp; omega) }
  exact eFamLpNorm_comp_equiv e q (fun k : Set.Iic (k₀ + j) ↦ u (k : ℤ))

section TopologicalCodomain

variable [TopologicalSpace F] [ENorm F] [TopologicalSpace F'] [ENorm F']

/-- The truncated homogeneous Herz quasi-seminorm at dyadic cutoff `k₀ : ℤ`, taking the
`eFamLpNorm q` of `2 ^ (k * α) * eLpNorm f p (μ.restrict (herzShell E k))` over `k : Set.Iic k₀`.
Here `p` is the inner $L^p$ shell exponent and `q` is the outer $\ell^q$ sequence exponent. -/
noncomputable def eHomHerzMorreyTruncNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (k₀ : ℤ)
    (f : E → F) : ℝ≥0∞ :=
  eFamLpNorm q fun k : Set.Iic k₀ ↦
    ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
      eLpNorm f p (μ.restrict (herzShell E (k : ℤ)))

/-- The extended homogeneous Herz–Morrey quasi-seminorm `‖f‖_{M K̇_{p, q}^{α, λ}(μ)}`:
for `q = 0` it is `0`, and for `q ≠ 0` it is the supremum over `k₀ : ℤ` of
`2 ^ (-k₀ * lam) * eHomHerzMorreyTruncNorm μ α p q k₀ f`. -/
noncomputable def eHomHerzMorreyNorm (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞)
    (f : E → F) : ℝ≥0∞ :=
  if q = 0 then 0
  else ⨆ k₀ : ℤ,
    ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) * eHomHerzMorreyTruncNorm μ α p q k₀ f

theorem eHomHerzMorreyTruncNorm_def (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (k₀ : ℤ) (f : E → F) :
    eHomHerzMorreyTruncNorm μ α p q k₀ f =
      eFamLpNorm q fun k : Set.Iic k₀ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E (k : ℤ))) := rfl

theorem eHomHerzMorreyNorm_def (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) (f : E → F) :
    eHomHerzMorreyNorm μ α lam p q f =
      if q = 0 then 0
      else ⨆ k₀ : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
          eHomHerzMorreyTruncNorm μ α p q k₀ f := rfl

@[simp, grind =]
theorem eHomHerzMorreyTruncNorm_exponent_zero (μ : Measure E) (α : ℝ) (p : ℝ≥0∞) (k₀ : ℤ)
    (f : E → F) :
    eHomHerzMorreyTruncNorm μ α p 0 k₀ f = 0 := by
  simp [eHomHerzMorreyTruncNorm_def]

@[simp, grind =]
theorem eHomHerzMorreyNorm_exponent_zero (μ : Measure E) (α lam : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzMorreyNorm μ α lam p 0 f = 0 := by
  simp [eHomHerzMorreyNorm_def]

@[simp, grind =]
theorem eHomHerzMorreyNorm_exponent_top (μ : Measure E) (α lam : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzMorreyNorm μ α lam p ∞ f =
      ⨆ k₀ : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
          eHomHerzMorreyTruncNorm μ α p ∞ k₀ f := by
  simp [eHomHerzMorreyNorm_def]

/-- For `q ≠ 0`, the cutoff-`k₀` Morrey-weighted truncated Herz norm is bounded by
`eHomHerzMorreyNorm μ α lam p q f`. -/
theorem le_eHomHerzMorreyNorm {q : ℝ≥0∞} (hq : q ≠ 0) (μ : Measure E) (α lam : ℝ) (p : ℝ≥0∞)
    (f : E → F) (k₀ : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) * eHomHerzMorreyTruncNorm μ α p q k₀ f ≤
      eHomHerzMorreyNorm μ α lam p q f := by
  rw [eHomHerzMorreyNorm_def, ite_eq_right hq]
  exact le_iSup
    (fun k : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℝ) * lam)) *
      eHomHerzMorreyTruncNorm μ α p q k f) k₀

/-- For `q ≠ 0`, `eHomHerzMorreyTruncNorm μ α p q k₀ f` is at most
`2 ^ (k₀ * lam) * eHomHerzMorreyNorm μ α lam p q f`. -/
theorem eHomHerzMorreyTruncNorm_le_mul_eHomHerzMorreyNorm {q : ℝ≥0∞} (hq : q ≠ 0) (μ : Measure E)
    (α lam : ℝ) (p : ℝ≥0∞) (f : E → F) (k₀ : ℤ) :
    eHomHerzMorreyTruncNorm μ α p q k₀ f ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * lam)) * eHomHerzMorreyNorm μ α lam p q f := by
  have hcancel :
      ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * lam)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
      show (k₀ : ℝ) * lam + -(k₀ : ℝ) * lam = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one]
  calc eHomHerzMorreyTruncNorm μ α p q k₀ f
    _ = (ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * lam)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam))) *
          eHomHerzMorreyTruncNorm μ α p q k₀ f := by rw [hcancel, one_mul]
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * lam)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
            eHomHerzMorreyTruncNorm μ α p q k₀ f) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * lam)) * eHomHerzMorreyNorm μ α lam p q f :=
        mul_le_mul_right (le_eHomHerzMorreyNorm hq μ α lam p f k₀) _

/-- Upper-bound characterization of `eHomHerzMorreyNorm` for `q ≠ 0`. -/
theorem eHomHerzMorreyNorm_le_iff {C : ℝ≥0∞} {q : ℝ≥0∞} (hq : q ≠ 0) {μ : Measure E}
    {α lam : ℝ} {p : ℝ≥0∞} {f : E → F} :
    eHomHerzMorreyNorm μ α lam p q f ≤ C ↔
      ∀ k₀ : ℤ,
        ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
          eHomHerzMorreyTruncNorm μ α p q k₀ f ≤ C := by
  rw [eHomHerzMorreyNorm_def, ite_eq_right hq, iSup_le_iff]

/-- Shifted-shell upper bound on `Set.Iic k₀`: for `q ≠ 0` and any dyadic shift `j : ℤ`,
the Morrey-weighted `eFamLpNorm q` of `2 ^ (k * α) * eLpNorm f p (μ.restrict (herzShell E (k + j)))`
over `k : Set.Iic k₀` is bounded by `2 ^ (j * (lam - α)) * eHomHerzMorreyNorm μ α lam p q f`. -/
theorem eFamLpNorm_iic_shifted_shell_le {q : ℝ≥0∞} (hq : q ≠ 0) (μ : Measure E)
    (α lam : ℝ) (p : ℝ≥0∞) (f : E → F) (k₀ j : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
      eFamLpNorm q (fun k : Set.Iic k₀ ↦
        ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + j)))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (lam - α))) * eHomHerzMorreyNorm μ α lam p q f := by
  have hweight (k : Set.Iic k₀) :
      ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
        eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + j))) =
      ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) *
        (ENNReal.ofReal ((2 : ℝ) ^ ((((k : ℤ) + j : ℤ) : ℝ) * α)) *
          eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + j)))) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
    congr 3; push_cast; ring
  simp_rw [hweight]
  rw [eFamLpNorm_const_mul, ite_eq_right hq,
    eFamLpNorm_iic_shift q k₀ j (fun m : ℤ ↦
      ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E m))),
    ← eHomHerzMorreyTruncNorm_def]
  have hexp :
      ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
        ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) =
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (lam - α))) *
        ENNReal.ofReal ((2 : ℝ) ^ (-((k₀ + j : ℤ) : ℝ) * lam)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  calc ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
        (ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α)) *
          eHomHerzMorreyTruncNorm μ α p q (k₀ + j) f)
    _ = (ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(j : ℝ) * α))) *
          eHomHerzMorreyTruncNorm μ α p q (k₀ + j) f := (mul_assoc _ _ _).symm
    _ = ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (lam - α))) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-((k₀ + j : ℤ) : ℝ) * lam)) *
            eHomHerzMorreyTruncNorm μ α p q (k₀ + j) f) := by rw [hexp, mul_assoc]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * (lam - α))) * eHomHerzMorreyNorm μ α lam p q f :=
        mul_le_mul_right (le_eHomHerzMorreyNorm hq μ α lam p f (k₀ + j)) _

/-! ### 2. Basic Algebraic, Order, and Submodule API -/

/-- Almost-everywhere congruence of `eHomHerzMorreyNorm`. -/
theorem eHomHerzMorreyNorm_congr_ae {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞} {f₁ f₂ : E → F}
    (h : f₁ =ᵐ[μ] f₂) :
    eHomHerzMorreyNorm μ α lam p q f₁ = eHomHerzMorreyNorm μ α lam p q f₂ := by
  simp_rw [eHomHerzMorreyNorm_def, eHomHerzMorreyTruncNorm_def,
    eLpNorm_congr_ae (ae_restrict_of_ae h)]

/-- Pointwise `μ`-a.e. extended-norm monotonicity of `eHomHerzMorreyNorm`. -/
theorem eHomHerzMorreyNorm_mono_ae {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞}
    {f : E → F} {g : E → F'} (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ‖g x‖ₑ) :
    eHomHerzMorreyNorm μ α lam p q f ≤ eHomHerzMorreyNorm μ α lam p q g := by
  by_cases hq : q = 0
  · subst hq; simp
  · refine (eHomHerzMorreyNorm_le_iff hq).mpr fun k₀ ↦ ?_
    refine (mul_le_mul_right (eFamLpNorm_mono fun k ↦ mul_le_mul_right
      (eLpNorm_mono_eNorm_ae hf.restrict (ae_restrict_of_ae h)) _) _).trans
      (le_eHomHerzMorreyNorm hq μ α lam p g k₀)

/-- Secondary exponent embedding for `eHomHerzMorreyNorm`: `0 < q₀ ≤ q₁` implies
`eHomHerzMorreyNorm μ α lam p q₁ f ≤ eHomHerzMorreyNorm μ α lam p q₀ f`. -/
theorem eHomHerzMorreyNorm_le_of_exponent_le {q₀ q₁ : ℝ≥0∞} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (μ : Measure E) (α lam : ℝ) (p : ℝ≥0∞) (f : E → F) :
    eHomHerzMorreyNorm μ α lam p q₁ f ≤ eHomHerzMorreyNorm μ α lam p q₀ f := by
  have hq₁ : q₁ ≠ 0 := (hq₀.trans_le hq).ne'
  refine (eHomHerzMorreyNorm_le_iff hq₁).mpr fun k₀ ↦ ?_
  exact (mul_le_mul_right (eFamLpNorm_le_of_le hq₀ hq _) _).trans
    (le_eHomHerzMorreyNorm hq₀.ne' μ α lam p f k₀)

end TopologicalCodomain

/-- Invariance of `eHomHerzMorreyNorm` under replacing `f` by its pointwise extended norm
`x ↦ ‖f x‖ₑ` (`AEStronglyMeasurable f μ`). -/
theorem eHomHerzMorreyNorm_enorm [TopologicalSpace F] [ContinuousENorm F] (μ : Measure E)
    (α lam : ℝ) (p q : ℝ≥0∞) {f : E → F} (hf : AEStronglyMeasurable f μ) :
    eHomHerzMorreyNorm μ α lam p q (fun x ↦ ‖f x‖ₑ) = eHomHerzMorreyNorm μ α lam p q f := by
  simp_rw [eHomHerzMorreyNorm_def, eHomHerzMorreyTruncNorm_def, eLpNorm_eNorm _ hf.restrict]

section AddMonoidCodomain

variable [TopologicalSpace F] [ESeminormedAddMonoid F]

@[simp, grind =]
theorem eHomHerzMorreyTruncNorm_zero (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞) (k₀ : ℤ) :
    eHomHerzMorreyTruncNorm μ α p q k₀ (0 : E → F) = 0 := by
  simp_rw [eHomHerzMorreyTruncNorm_def, eLpNorm_zero, mul_zero, eFamLpNorm_eq_eLpNorm_count]
  exact eLpNorm_zero

@[simp, grind =]
theorem eHomHerzMorreyNorm_zero (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) :
    eHomHerzMorreyNorm μ α lam p q (0 : E → F) = 0 := by
  simp [eHomHerzMorreyNorm_def]

/-- Minkowski triangle inequality for `eHomHerzMorreyNorm` (`1 ≤ p`, `1 ≤ q`). -/
theorem eHomHerzMorreyNorm_add_le [ContinuousAdd F] {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (f g : E → F) :
    eHomHerzMorreyNorm μ α lam p q (f + g) ≤
      eHomHerzMorreyNorm μ α lam p q f + eHomHerzMorreyNorm μ α lam p q g := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  refine (eHomHerzMorreyNorm_le_iff hq0).mpr fun k₀ ↦ ?_
  have htrunc :
      eHomHerzMorreyTruncNorm μ α p q k₀ (f + g) ≤
        eHomHerzMorreyTruncNorm μ α p q k₀ f + eHomHerzMorreyTruncNorm μ α p q k₀ g := by
    simp_rw [eHomHerzMorreyTruncNorm_def]
    refine (eFamLpNorm_mono fun k ↦ ?_).trans (eFamLpNorm_add_le hq _ _)
    rw [← mul_add]; exact mul_le_mul_right (eLpNorm_add_le hp) _
  calc ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
        eHomHerzMorreyTruncNorm μ α p q k₀ (f + g)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
          (eHomHerzMorreyTruncNorm μ α p q k₀ f + eHomHerzMorreyTruncNorm μ α p q k₀ g) :=
        mul_le_mul_right htrunc _
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) * eHomHerzMorreyTruncNorm μ α p q k₀ f +
          ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) * eHomHerzMorreyTruncNorm μ α p q k₀ g :=
        mul_add _ _ _
    _ ≤ eHomHerzMorreyNorm μ α lam p q f + eHomHerzMorreyNorm μ α lam p q g :=
        add_le_add (le_eHomHerzMorreyNorm hq0 μ α lam p f k₀)
          (le_eHomHerzMorreyNorm hq0 μ α lam p g k₀)

end AddMonoidCodomain

section NormedGroupCodomain

variable {G : Type*} [NormedAddCommGroup G]

@[simp, grind =]
theorem eHomHerzMorreyNorm_neg (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) (f : E → G) :
    eHomHerzMorreyNorm μ α lam p q (-f) = eHomHerzMorreyNorm μ α lam p q f := by
  simp_rw [eHomHerzMorreyNorm_def, eHomHerzMorreyTruncNorm_def, eLpNorm_neg]

@[simp, grind =]
theorem eHomHerzMorreyNorm_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 G]
    [NormSMulClass 𝕜 G] (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    eHomHerzMorreyNorm μ α lam p q (c • f) = ‖c‖ₑ * eHomHerzMorreyNorm μ α lam p q f := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · simp_rw [eHomHerzMorreyNorm_def, ite_eq_right hq0, eHomHerzMorreyTruncNorm_def,
      eLpNorm_const_smul, mul_left_comm _ ‖c‖ₑ, eFamLpNorm_const_mul, ite_eq_right hq0]
    rw [ENNReal.mul_iSup]
    exact iSup_congr fun k₀ ↦ by ring

/-- Scalar multiplication upper bound for `eHomHerzMorreyNorm` over a normed ring `𝕜` with
`IsBoundedSMul 𝕜 G`. -/
theorem eHomHerzMorreyNorm_const_smul_le {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) (c : 𝕜) (f : E → G) :
    eHomHerzMorreyNorm μ α lam p q (c • f) ≤ ‖c‖ₑ * eHomHerzMorreyNorm μ α lam p q f := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · refine (eHomHerzMorreyNorm_le_iff hq0).mpr fun k₀ ↦ ?_
    have htrunc :
        eHomHerzMorreyTruncNorm μ α p q k₀ (c • f) ≤
          ‖c‖ₑ * eHomHerzMorreyTruncNorm μ α p q k₀ f := by
      simp_rw [eHomHerzMorreyTruncNorm_def]
      refine (eFamLpNorm_mono fun _ ↦ (mul_le_mul_right eLpNorm_const_smul_le _).trans_eq
        (mul_left_comm _ _ _)).trans_eq ?_
      rw [eFamLpNorm_const_mul, ite_eq_right hq0]
    calc ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
          eHomHerzMorreyTruncNorm μ α p q k₀ (c • f)
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
            (‖c‖ₑ * eHomHerzMorreyTruncNorm μ α p q k₀ f) := mul_le_mul_right htrunc _
      _ = ‖c‖ₑ * (ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) *
            eHomHerzMorreyTruncNorm μ α p q k₀ f) := by ring
      _ ≤ ‖c‖ₑ * eHomHerzMorreyNorm μ α lam p q f :=
          mul_le_mul_right (le_eHomHerzMorreyNorm hq0 μ α lam p f k₀) _

/-- Membership in the homogeneous Herz–Morrey space $M\dot{K}_{p, q}^{\alpha, \lambda}(E, G; \mu)$:
`f` is `μ`-almost everywhere strongly measurable and `eHomHerzMorreyNorm μ α lam p q f < ∞`. -/
def MemHomHerzMorrey (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) (f : E → G) : Prop :=
  AEStronglyMeasurable f μ ∧ eHomHerzMorreyNorm μ α lam p q f < ∞

theorem memHomHerzMorrey_def (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) (f : E → G) :
    MemHomHerzMorrey μ α lam p q f =
      (AEStronglyMeasurable f μ ∧ eHomHerzMorreyNorm μ α lam p q f < ∞) := rfl

theorem memHomHerzMorrey_iff {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞} {f : E → G} :
    MemHomHerzMorrey μ α lam p q f ↔
      AEStronglyMeasurable f μ ∧ eHomHerzMorreyNorm μ α lam p q f < ∞ := Iff.rfl

theorem MemHomHerzMorrey.aestronglyMeasurable {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞}
    {f : E → G} (hf : MemHomHerzMorrey μ α lam p q f) :
    AEStronglyMeasurable f μ := hf.1

theorem MemHomHerzMorrey.eHomHerzMorreyNorm_lt_top {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞}
    {f : E → G} (hf : MemHomHerzMorrey μ α lam p q f) :
    eHomHerzMorreyNorm μ α lam p q f < ∞ := hf.2

theorem MemHomHerzMorrey.congr_ae {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞} {f₁ f₂ : E → G}
    (hf₁ : MemHomHerzMorrey μ α lam p q f₁) (h : f₁ =ᵐ[μ] f₂) :
    MemHomHerzMorrey μ α lam p q f₂ :=
  ⟨hf₁.1.congr h, eHomHerzMorreyNorm_congr_ae h ▸ hf₁.2⟩

theorem MemHomHerzMorrey.zero (μ : Measure E) (α lam : ℝ) (p q : ℝ≥0∞) :
    MemHomHerzMorrey μ α lam p q (0 : E → G) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

theorem MemHomHerzMorrey.neg {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemHomHerzMorrey μ α lam p q f) :
    MemHomHerzMorrey μ α lam p q (-f) :=
  ⟨hf.1.neg, by simpa using hf.2⟩

theorem MemHomHerzMorrey.const_smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞} {f : E → G}
    (hf : MemHomHerzMorrey μ α lam p q f) (c : 𝕜) :
    MemHomHerzMorrey μ α lam p q (c • f) :=
  ⟨hf.1.const_smul c, (eHomHerzMorreyNorm_const_smul_le μ α lam p q c f).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

theorem MemHomHerzMorrey.add {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f₁ f₂ : E → G} (hf₁ : MemHomHerzMorrey μ α lam p q f₁)
    (hf₂ : MemHomHerzMorrey μ α lam p q f₂) :
    MemHomHerzMorrey μ α lam p q (f₁ + f₂) :=
  ⟨hf₁.1.add hf₂.1,
    (eHomHerzMorreyNorm_add_le hp hq f₁ f₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hf₁.2, hf₂.2⟩)⟩

theorem MemHomHerzMorrey.sub {μ : Measure E} {α lam : ℝ} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f₁ f₂ : E → G} (hf₁ : MemHomHerzMorrey μ α lam p q f₁)
    (hf₂ : MemHomHerzMorrey μ α lam p q f₂) :
    MemHomHerzMorrey μ α lam p q (f₁ - f₂) := by
  simpa [sub_eq_add_neg] using hf₁.add hp hq hf₂.neg

theorem MemHomHerzMorrey.of_exponent_le {q₀ q₁ : ℝ≥0∞} (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    {μ : Measure E} {α lam : ℝ} {p : ℝ≥0∞} {f : E → G}
    (hf : MemHomHerzMorrey μ α lam p q₀ f) :
    MemHomHerzMorrey μ α lam p q₁ f :=
  ⟨hf.1, (eHomHerzMorreyNorm_le_of_exponent_le hq₀ hq μ α lam p f).trans_lt hf.2⟩

/-- The homogeneous Herz–Morrey space $M\dot{K}_{p, q}^{\alpha, \lambda}(E, G; \mu)$ as a
`𝕜`-submodule of `E → G` (`1 ≤ p`, `1 ≤ q`). -/
def homHerzMorreySubmodule (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 G] [IsBoundedSMul 𝕜 G]
    (μ : Measure E) (α lam : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Submodule 𝕜 (E → G) where
  carrier := {f | MemHomHerzMorrey μ α lam p q f}
  zero_mem' := MemHomHerzMorrey.zero μ α lam p q
  add_mem' hf₁ hf₂ := hf₁.add hp hq hf₂
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =]
theorem mem_homHerzMorreySubmodule_iff {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 G]
    [IsBoundedSMul 𝕜 G] (μ : Measure E) (α lam : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f : E → G} :
    f ∈ homHerzMorreySubmodule 𝕜 μ α lam hp hq ↔ MemHomHerzMorrey μ α lam p q f := Iff.rfl

end NormedGroupCodomain

end Definitions

/-! ### 3. Coincidences, Morrey Embedding, and Separating Witness -/

section CoincidencesAndMorrey

private lemma iSup_eFamLpNorm_iic_eq (q : ℝ≥0∞) (u : ℤ → ℝ≥0∞) :
    (if q = 0 then 0 else ⨆ k₀ : ℤ, eFamLpNorm q (fun k : Set.Iic k₀ ↦ u (k : ℤ))) =
      eFamLpNorm q u := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  rw [ite_eq_right hq0]
  refine le_antisymm
    (iSup_le fun k₀ ↦ eFamLpNorm_comp_injective_le Subtype.val_injective q u) ?_
  rcases eq_or_ne q ∞ with rfl | hq_top
  · simp only [eFamLpNorm_exponent_top]
    exact iSup_le fun k ↦
      (le_iSup (fun j : Set.Iic k ↦ u (j : ℤ)) ⟨k, Set.mem_Iic.mpr le_rfl⟩).trans
        (le_iSup (fun k₀ : ℤ ↦ ⨆ j : Set.Iic k₀, u (j : ℤ)) k)
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eFamLpNorm_eq_tsum hq0 hq_top, ← ENNReal.rpow_le_rpow_iff hqr,
      ← ENNReal.rpow_mul, one_div_mul_cancel hqr.ne', ENNReal.rpow_one,
      tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    obtain ⟨k₀, hk₀⟩ := s.bddAbove
    have hsum_le : ∑ k ∈ s, u k ^ q.toReal ≤ ∑' j : Set.Iic k₀, u (j : ℤ) ^ q.toReal := by
      let g : s → Set.Iic k₀ := fun x ↦ ⟨x.1, Set.mem_Iic.mpr (hk₀ x.2)⟩
      have hg : Function.Injective g := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
      rw [← Finset.sum_attach s]
      exact (sum_le_tsum s.attach).trans
        (tsum_comp_le_tsum_of_injective hg fun j : Set.Iic k₀ ↦ u (j : ℤ) ^ q.toReal)
    have htsum_eq :
        ∑' j : Set.Iic k₀, u (j : ℤ) ^ q.toReal =
          eFamLpNorm q (fun j : Set.Iic k₀ ↦ u (j : ℤ)) ^ q.toReal := by
      rw [eFamLpNorm_eq_tsum hq0 hq_top, ← ENNReal.rpow_mul,
        one_div_mul_cancel hqr.ne', ENNReal.rpow_one]
    exact hsum_le.trans <| htsum_eq.le.trans <|
      ENNReal.rpow_le_rpow
        (le_iSup (fun m : ℤ ↦ eFamLpNorm q (fun j : Set.Iic m ↦ u (j : ℤ))) k₀) hqr.le

variable {E F G : Type*} [PseudoMetricSpace E] [Zero E] [MeasurableSpace E]
  [TopologicalSpace F] [ENorm F] [NormedAddCommGroup G]

/-- At Morrey parameter $\lambda = 0$, the homogeneous Herz–Morrey quasi-seminorm coincides with
the homogeneous Herz quasi-seminorm `eHomHerzNorm μ α p q f`. -/
@[simp, grind =]
theorem eHomHerzMorreyNorm_zero_morrey_eq_eHomHerzNorm (μ : Measure E) (α : ℝ) (p q : ℝ≥0∞)
    (f : E → F) :
    eHomHerzMorreyNorm μ α 0 p q f = eHomHerzNorm μ α p q f := by
  simp_rw [eHomHerzMorreyNorm_def, mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    eHomHerzMorreyTruncNorm_def, eHomHerzNorm_eq_eFamLpNorm]
  exact iSup_eFamLpNorm_iic_eq q (fun m : ℤ ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * α)) * eLpNorm f p (μ.restrict (herzShell E m)))

/-- At Morrey parameter $\lambda = 0$, membership in the homogeneous Herz–Morrey space
coincides with membership in the homogeneous Herz space `MemHomHerz μ α p q f`. -/
theorem memHomHerzMorrey_zero_morrey_iff_memHomHerz {μ : Measure E} {α : ℝ} {p q : ℝ≥0∞}
    {f : E → G} :
    MemHomHerzMorrey μ α 0 p q f ↔ MemHomHerz μ α p q f := by
  rw [memHomHerzMorrey_iff, memHomHerz_iff, eHomHerzMorreyNorm_zero_morrey_eq_eHomHerzNorm]

/-- At weight $\alpha = 0$ and equal exponents $p = q \in (0, \infty)$, the homogeneous
Herz–Morrey quasi-seminorm `eHomHerzMorreyNorm μ 0 lam (ENNReal.ofReal p) (ENNReal.ofReal p) f`
is bounded above by the Morrey seminorm `eMorreySeminorm μ p (p * lam) f`. -/
theorem eHomHerzMorreyNorm_zero_weight_le_eMorreySeminorm [OpensMeasurableSpace E]
    {μ : Measure E} {p : ℝ} (hp : 0 < p) (lam : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eHomHerzMorreyNorm μ 0 lam (ENNReal.ofReal p) (ENNReal.ofReal p) f ≤
      eMorreySeminorm μ p (p * lam) f := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  refine (eHomHerzMorreyNorm_le_iff hp0).mpr fun k₀ ↦ ?_
  have hsub : (⋃ k : Set.Iic k₀, herzShell E (k : ℤ)) ⊆ closedBall (0 : E) ((2 : ℝ) ^ k₀) := by
    refine iUnion_subset fun k ↦ (herzShell_subset_herzBall (k : ℤ)).trans ?_
    exact (herzBall_mono k.2).trans ball_subset_closedBall
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Set.Iic k₀ ↦ herzShell E (k : ℤ)) :=
    fun i j hij ↦ pairwiseDisjoint_herzShell trivial trivial (Subtype.ext_iff.not.mp hij)
  have htrunc_pow :
      eHomHerzMorreyTruncNorm μ 0 (ENNReal.ofReal p) (ENNReal.ofReal p) k₀ f ^ p ≤
        ∫⁻ x in closedBall (0 : E) ((2 : ℝ) ^ k₀), ‖f x‖ₑ ^ p ∂μ := by
    rw [eHomHerzMorreyTruncNorm_def, eFamLpNorm_eq_tsum hp0 hp_top, hpr,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    have hterm (k : Set.Iic k₀) :
        (ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * 0)) *
          eLpNorm f (ENNReal.ofReal p) (μ.restrict (herzShell E (k : ℤ)))) ^ p =
          ∫⁻ x in herzShell E (k : ℤ), ‖f x‖ₑ ^ p ∂μ := by
      rw [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.restrict, hpr,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    simp_rw [hterm]
    rw [← lintegral_iUnion (fun k : Set.Iic k₀ ↦ measurableSet_herzShell (k : ℤ)) hdisj]
    exact lintegral_mono_set hsub
  have hr_pos : (0 : ℝ) < (2 : ℝ) ^ k₀ := zpow_pos two_pos k₀
  have hpow_eq :
      ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * lam)) ^ p =
        ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ (-(p * lam))) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
      ← Real.rpow_intCast 2 k₀, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le]
    congr 2; ring
  rw [← ENNReal.rpow_le_rpow_iff hp, eMorreySeminorm_rpow_eq hp,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le, hpow_eq]
  exact (mul_le_mul_right htrunc_pow _).trans
    (le_eMorreySeminormPow (μ := μ) (p := p) (lam := p * lam) (f := f) (0 : E) hr_pos)

/-- Rescaled Morrey embedding inequality: for `0 < p` and any Morrey growth parameter `lam : ℝ`,
`eHomHerzMorreyNorm μ 0 (lam / p) (ENNReal.ofReal p) (ENNReal.ofReal p) f ≤
eMorreySeminorm μ p lam f`. -/
theorem eHomHerzMorreyNorm_zero_weight_div_le_eMorreySeminorm [OpensMeasurableSpace E]
    {μ : Measure E} {p : ℝ} (hp : 0 < p) (lam : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f μ) :
    eHomHerzMorreyNorm μ 0 (lam / p) (ENNReal.ofReal p) (ENNReal.ofReal p) f ≤
      eMorreySeminorm μ p lam f := by
  simpa [mul_div_cancel₀ lam hp.ne'] using
    eHomHerzMorreyNorm_zero_weight_le_eMorreySeminorm hp (lam / p) hf

/-- Every function in `MemMorrey μ p (p * lam)` belongs to
`MemHomHerzMorrey μ 0 lam (ENNReal.ofReal p) (ENNReal.ofReal p)` (`0 < p`). -/
theorem MemMorrey.memHomHerzMorrey [OpensMeasurableSpace E]
    {μ : Measure E} {p : ℝ} (hp : 0 < p) {lam : ℝ} {f : E → G}
    (hf : MemMorrey μ p (p * lam) f) :
    MemHomHerzMorrey μ 0 lam (ENNReal.ofReal p) (ENNReal.ofReal p) f :=
  ⟨hf.1, (eHomHerzMorreyNorm_zero_weight_le_eMorreySeminorm hp lam hf.1).trans_lt hf.2⟩

/-- Every function in `MemMorrey μ p lam` belongs to
`MemHomHerzMorrey μ 0 (lam / p) (ENNReal.ofReal p) (ENNReal.ofReal p)` (`0 < p`). -/
theorem MemMorrey.memHomHerzMorrey_div [OpensMeasurableSpace E]
    {μ : Measure E} {p : ℝ} (hp : 0 < p) {lam : ℝ} {f : E → G}
    (hf : MemMorrey μ p lam f) :
    MemHomHerzMorrey μ 0 (lam / p) (ENNReal.ofReal p) (ENNReal.ofReal p) f :=
  ⟨hf.1, (eHomHerzMorreyNorm_zero_weight_div_le_eMorreySeminorm hp lam hf.1).trans_lt hf.2⟩

/-- Non-vacuity and separation witness on `(ℝ, volume)`: the constant function `1` belongs to
`MemHomHerzMorrey volume 0 1 1 1` with positive norm, whereas it does not belong to
`MemHomHerz volume 0 1 1`. -/
theorem exists_memHomHerzMorrey_and_not_memHomHerz_volume :
    ∃ f : ℝ → ℝ,
      MemHomHerzMorrey volume 0 1 1 1 f ∧
        0 < eHomHerzMorreyNorm volume 0 1 1 1 f ∧
        ¬ MemHomHerz volume 0 1 1 f := by
  let f : ℝ → ℝ := fun _ ↦ 1
  have hf_morrey : MemMorrey volume 1 (1 * 1) f := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    rw [eMorreySeminorm_def, one_div_one, ENNReal.rpow_one, one_mul]
    refine (eMorreySeminormPow_le_iff.mpr fun x r hr ↦ ?_).trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)
    simp only [f, eNorm_one, ENNReal.one_rpow, setLIntegral_const, Real.volume_closedBall, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg_one,
      show r⁻¹ * (2 * r) = 2 * (r⁻¹ * r) by ring, inv_mul_cancel₀ hr.ne', mul_one,
      ENNReal.ofReal_ofNat]
  have hf_hm : MemHomHerzMorrey volume 0 1 1 1 f := by
    simpa using hf_morrey.memHomHerzMorrey zero_lt_one
  have hf_pos : 0 < eHomHerzMorreyNorm volume 0 1 1 1 f := by
    refine (?_ : 0 < ENNReal.ofReal ((2 : ℝ) ^ (-((0 : ℤ) : ℝ) * 1)) *
      eHomHerzMorreyTruncNorm volume 0 1 1 0 f).trans_le
      (le_eHomHerzMorreyNorm one_ne_zero volume 0 1 1 f 0)
    simp only [Int.cast_zero, neg_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      eHomHerzMorreyTruncNorm_def]
    let i0 : Set.Iic (0 : ℤ) := ⟨0, Set.mem_Iic.mpr le_rfl⟩
    refine (?_ : 0 < ENNReal.ofReal ((2 : ℝ) ^ (((i0 : ℤ) : ℝ) * 0)) *
      eLpNorm f 1 (volume.restrict (herzShell ℝ (i0 : ℤ)))).trans_le
      (le_eFamLpNorm zero_lt_one
        (fun k : Set.Iic (0 : ℤ) ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * 0)) *
            eLpNorm f 1 (volume.restrict (herzShell ℝ (k : ℤ)))) i0)
    simp only [i0, Int.cast_zero, zero_mul, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    have hpos_sh : 0 < volume (herzShell ℝ 0) := measure_herzShell_pos volume 0
    have hne : volume.restrict (herzShell ℝ 0) ≠ 0 := fun h0 ↦
      hpos_sh.ne' (by simpa using congrArg (fun m : Measure ℝ ↦ m univ) h0)
    rw [eLpNorm_const (1 : ℝ) one_ne_zero hne, eNorm_one, one_mul,
      ENNReal.toReal_one, one_div_one, ENNReal.rpow_one, Measure.restrict_apply_univ]
    exact hpos_sh
  have hf_not_herz : ¬ MemHomHerz volume 0 1 1 f := by
    intro h
    have hlp : MemLp f 1 volume := (memHomHerz_zero_weight_iff_memLp zero_lt_one).mp h
    have hvol : eLpNorm f 1 volume = ∞ := by
      rw [eLpNorm_const (1 : ℝ) one_ne_zero (NeZero.ne volume), eNorm_one, one_mul,
        ENNReal.toReal_one, one_div_one, ENNReal.rpow_one, Real.volume_univ]
    exact hlp.ne hvol
  exact ⟨f, hf_hm, hf_pos, hf_not_herz⟩

end CoincidencesAndMorrey

/-! ### 4. Fractional Maximal and Riesz Potential Boundedness -/

section Operators

private lemma tsum_int_geom_natAbs_lt_top {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (∑' m : ℤ, ENNReal.ofReal (a ^ m.natAbs)) < ∞ := by
  let r : ℝ≥0∞ := ENNReal.ofReal a
  have hr_lt : r < 1 := ENNReal.ofReal_lt_one.mpr ha1
  have h1 : (∑' n : ℕ, r ^ (n : ℤ).natAbs) = (1 - r)⁻¹ := by
    simp_rw [Int.natAbs_natCast, ENNReal.tsum_geometric]
  have h2 : (∑' n : ℕ, r ^ (-(n + 1 : ℤ)).natAbs) ≤ (1 - r)⁻¹ := by
    have heq : (fun n : ℕ ↦ r ^ (-(n + 1 : ℤ)).natAbs) = fun n : ℕ ↦ r ^ (n + 1) := by
      ext n; congr 1
    rw [heq, ← ENNReal.tsum_geometric]
    exact tsum_comp_le_tsum_of_injective Nat.succ_injective (fun n : ℕ ↦ r ^ n)
  have hsplit : (∑' m : ℤ, ENNReal.ofReal (a ^ m.natAbs)) =
      (∑' n : ℕ, r ^ (n : ℤ).natAbs) + ∑' n : ℕ, r ^ (-(n + 1 : ℤ)).natAbs := by
    simp_rw [ENNReal.ofReal_pow ha0.le]
    exact tsum_of_nat_of_neg_add_one (f := fun m : ℤ ↦ r ^ m.natAbs)
      CompleteLattice.summable CompleteLattice.summable
  rw [hsplit]
  have hinv_lt : (1 - r)⁻¹ < ∞ := ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_lt)
  exact ENNReal.add_lt_top.mpr ⟨h1 ▸ hinv_lt, h2.trans_lt hinv_lt⟩

private lemma exists_eFamLpNorm_tsum_geom_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {q : ℝ≥0∞} (hq : 0 < q) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
      [Countable ι] (v : ℤ → ι → ℝ≥0∞) (M : ℝ≥0∞),
      (∀ m : ℤ, eFamLpNorm q (v m) ≤ ENNReal.ofReal (a ^ m.natAbs) * M) →
      eFamLpNorm q (fun k : ι ↦ ∑' m : ℤ, v m k) ≤ K * M := by
  rcases le_or_gt 1 q with hq1 | hq1
  · let S : ℝ≥0∞ := ∑' m : ℤ, ENNReal.ofReal (a ^ m.natAbs)
    have hS_lt : S < ∞ := tsum_int_geom_natAbs_lt_top ha0 ha1
    have hS_pos : 0 < S :=
      (by simp : (0 : ℝ≥0∞) < ENNReal.ofReal (a ^ (0 : ℤ).natAbs)).trans_le
        (le_tsum (fun m : ℤ ↦ ENNReal.ofReal (a ^ m.natAbs)) (0 : ℤ))
    refine ⟨S.toNNReal, ENNReal.toNNReal_pos hS_pos.ne' hS_lt.ne, fun v M hv ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hS_lt.ne]
    have hsub : eFamLpNorm q (fun k ↦ ∑' m : ℤ, v m k) ≤ ∑' m : ℤ, eFamLpNorm q (v m) := by
      rcases eq_or_ne q ∞ with rfl | hq_top
      · simp only [eFamLpNorm_exponent_top]
        exact iSup_le fun k ↦ tsum_le_tsum fun m ↦ le_iSup (v m) k
      · simp_rw [eFamLpNorm_eq_eLpNorm_count]
        exact eLpNorm_tsum_le hq1 hq_top fun _ ↦ Measurable.of_discrete.aemeasurable
    exact hsub.trans ((tsum_le_tsum hv).trans_eq ENNReal.tsum_mul_right)
  · have hq0 : q ≠ 0 := hq.ne'
    have hq_top : q ≠ ∞ := (hq1.trans ENNReal.one_lt_top).ne
    have hs : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    have has0 : 0 < a ^ q.toReal := Real.rpow_pos_of_pos ha0 _
    have has1 : a ^ q.toReal < 1 :=
      Real.rpow_lt_one ha0.le ha1 hs
    let S : ℝ≥0∞ := (∑' m : ℤ, ENNReal.ofReal ((a ^ q.toReal) ^ m.natAbs)) ^ (1 / q.toReal)
    have hsum_lt := tsum_int_geom_natAbs_lt_top has0 has1
    have hS_lt : S < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hsum_lt.ne
    have hsum_pos : 0 < ∑' m : ℤ, ENNReal.ofReal ((a ^ q.toReal) ^ m.natAbs) :=
      (by simp : (0 : ℝ≥0∞) < ENNReal.ofReal ((a ^ q.toReal) ^ (0 : ℤ).natAbs)).trans_le
        (le_tsum (fun m : ℤ ↦ ENNReal.ofReal ((a ^ q.toReal) ^ m.natAbs)) (0 : ℤ))
    have hS_pos : 0 < S := ENNReal.rpow_pos hsum_pos hsum_lt.ne
    refine ⟨S.toNNReal, ENNReal.toNNReal_pos hS_pos.ne' hS_lt.ne, fun v M hv ↦ ?_⟩
    rw [ENNReal.coe_toNNReal hS_lt.ne, eFamLpNorm_eq_tsum hq0 hq_top]
    have htsum :
        (∑' k, (∑' m : ℤ, v m k) ^ q.toReal) ≤
          (∑' m : ℤ, ENNReal.ofReal ((a ^ q.toReal) ^ m.natAbs)) * M ^ q.toReal := by
      calc ∑' k, (∑' m : ℤ, v m k) ^ q.toReal
        _ ≤ ∑' k, ∑' m : ℤ, v m k ^ q.toReal :=
            tsum_le_tsum fun k ↦ by
              have hle := eFamLpNorm_le_of_le hq hq1.le (fun m : ℤ ↦ v m k)
              rw [eFamLpNorm_eq_tsum one_ne_zero ENNReal.one_ne_top,
                eFamLpNorm_eq_tsum hq0 hq_top] at hle
              simp only [ENNReal.toReal_one, ENNReal.rpow_one, div_one] at hle
              exact (ENNReal.rpow_le_rpow hle hs.le).trans_eq
                (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one])
        _ = ∑' m : ℤ, eFamLpNorm q (v m) ^ q.toReal := by
            rw [tsum_comm]
            refine tsum_congr fun m ↦ ?_
            rw [eFamLpNorm_eq_tsum hq0 hq_top, ← ENNReal.rpow_mul,
              one_div_mul_cancel hs.ne', ENNReal.rpow_one]
        _ ≤ ∑' m : ℤ, (ENNReal.ofReal (a ^ m.natAbs) * M) ^ q.toReal :=
            tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow (hv m) hs.le
        _ = (∑' m : ℤ, ENNReal.ofReal ((a ^ q.toReal) ^ m.natAbs)) * M ^ q.toReal := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun m ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,
              ENNReal.ofReal_rpow_of_pos (pow_pos ha0 _), ← Real.rpow_natCast,
              ← Real.rpow_mul ha0.le, mul_comm _ q.toReal, Real.rpow_mul ha0.le,
              Real.rpow_natCast]
    calc (∑' k, (∑' m : ℤ, v m k) ^ q.toReal) ^ (1 / q.toReal)
      _ ≤ ((∑' m : ℤ, ENNReal.ofReal ((a ^ q.toReal) ^ m.natAbs)) * M ^ q.toReal) ^
            (1 / q.toReal) := ENNReal.rpow_le_rpow htsum (by positivity)
      _ = S * M := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hs.ne', ENNReal.rpow_one]

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F] [ContinuousENorm F]
  [NormedAddCommGroup G]

/-- **Fractional maximal operator boundedness on homogeneous Herz spaces**: for
`0 < lam < finrank ℝ E`, `1 < p < ∞` with `p.toReal < finrank ℝ E / lam`,
`1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E`, `0 < q₀ ≤ q₁ ≤ ∞`, and
`lam - finrank ℝ E / p.toReal < α < finrank ℝ E - finrank ℝ E / p.toReal`, there exists
`C : ℝ≥0` (`0 < C`) such that
`eHomHerzNorm μ α p_star q₁ (fractionalMaximalFunction μ lam f) ≤ C * eHomHerzNorm μ α p q₀ f`
for every `AEStronglyMeasurable f μ`. -/
theorem exists_eHomHerzNorm_fractionalMaximalFunction_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eHomHerzNorm μ α p_star q₁ (fractionalMaximalFunction μ lam f) ≤
        C * eHomHerzNorm μ α p q₀ f := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_eHomHerzNorm_rieszPotential_le (F := F) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  have hω_pos : 0 < μ (Metric.ball (0 : E) 1) := Metric.measure_ball_pos μ 0 one_pos
  have hω_top : μ (Metric.ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  let c₀ : ℝ≥0 := ((μ (Metric.ball (0 : E) 1))⁻¹).toNNReal
  have hc₀_pos : 0 < c₀ := ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.mpr hω_top)
    (ENNReal.inv_ne_top.mpr hω_pos.ne')
  have hc₀_eq : (c₀ : ℝ≥0∞) = (μ (Metric.ball (0 : E) 1))⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hω_pos.ne')
  have hq₁0 : q₁ ≠ 0 := (hq₀.trans_le hq).ne'
  refine ⟨c₀ * C_r, mul_pos hc₀_pos hCr_pos, fun f hf ↦ ?_⟩
  have hM_meas : AEStronglyMeasurable (fractionalMaximalFunction μ lam f) μ :=
    (measurable_fractionalMaximalFunction_of_sFinite lam hf.eNorm).aestronglyMeasurable
  have hmono :
      eHomHerzNorm μ α p_star q₁ (fractionalMaximalFunction μ lam f) ≤
        eHomHerzNorm μ α p_star q₁ (fun x ↦ (c₀ : ℝ≥0∞) * TauCeti.rieszPotential μ lam f x) :=
    eHomHerzNorm_mono_ae hM_meas (.of_forall fun x ↦ by
      simpa only [eNorm_eq_self, hc₀_eq] using
        fractionalMaximalFunction_le_rieszPotential μ hlam_n.le f x)
  have hmul :
      eHomHerzNorm μ α p_star q₁ (fun x ↦ (c₀ : ℝ≥0∞) * TauCeti.rieszPotential μ lam f x) =
        (c₀ : ℝ≥0∞) * eHomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) := by
    simp_rw [eHomHerzNorm_eq_eFamLpNorm,
      eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.mpr hps0),
      mul_left_comm (ENNReal.ofReal _)]
    rw [eFamLpNorm_const_mul, ite_eq_right hq₁0]
  calc eHomHerzNorm μ α p_star q₁ (fractionalMaximalFunction μ lam f)
    _ ≤ (c₀ : ℝ≥0∞) * eHomHerzNorm μ α p_star q₁ (TauCeti.rieszPotential μ lam f) :=
        hmono.trans_eq hmul
    _ ≤ (c₀ : ℝ≥0∞) * ((C_r : ℝ≥0∞) * eHomHerzNorm μ α p q₀ f) :=
        mul_le_mul_right (hCr f hf) _
    _ = ((c₀ * C_r : ℝ≥0) : ℝ≥0∞) * eHomHerzNorm μ α p q₀ f := by push_cast; ring

/-- Membership mapping for `fractionalMaximalFunction` on homogeneous Herz spaces. -/
theorem MemHomHerz.fractionalMaximalFunction {μ : Measure E} [μ.IsAddHaarMeasure]
    {lam α : ℝ} {p p_star q₀ q₁ : ℝ≥0∞} (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal)
    {f : E → G} (hf : MemHomHerz μ α p q₀ f) :
    MemHomHerz μ α p_star q₁
      (fun x ↦ (_root_.MeasureTheory.fractionalMaximalFunction μ lam f x).toReal) := by
  obtain ⟨C, _, hC⟩ := exists_eHomHerzNorm_fractionalMaximalFunction_le (F := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  have hmeas :
      AEStronglyMeasurable
        (fun x ↦ (_root_.MeasureTheory.fractionalMaximalFunction μ lam f x).toReal) μ :=
    (measurable_fractionalMaximalFunction_of_sFinite lam hf.1.eNorm).ennreal_toReal
      |>.aestronglyMeasurable
  refine ⟨hmeas, (eHomHerzNorm_mono_ae hmeas (.of_forall fun x ↦ ?_)).trans_lt
    ((hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self] using
    ENNReal.ofReal_toReal_le

private lemma rieszPotential_offDiag_shell_shift_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam : ℝ} (hlam : lam < finrank ℝ E)
    {p p_star : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    {f : E → F} (hf : AEStronglyMeasurable f μ) (k m : ℤ) :
    (m ≤ -2 →
      eLpNorm
        (TauCeti.rieszPotential μ lam ((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ))
        p_star (μ.restrict (herzShell E k)) ≤
        (μ (Metric.ball (0 : E) 1) ^ (1 - lam / finrank ℝ E) *
          ENNReal.ofReal ((2 : ℝ) ^ (2 * ((finrank ℝ E : ℝ) - lam)))) *
          ENNReal.ofReal
            ((2 : ℝ) ^ ((m : ℝ) * ((finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal))) *
          eLpNorm f p (μ.restrict (herzShell E (k + m)))) ∧
    (2 ≤ m →
      eLpNorm
        (TauCeti.rieszPotential μ lam ((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ))
        p_star (μ.restrict (herzShell E k)) ≤
        (μ (Metric.ball (0 : E) 1) ^ (1 - lam / finrank ℝ E) *
          ENNReal.ofReal ((2 : ℝ) ^ (2 * ((finrank ℝ E : ℝ) - lam)))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * ((finrank ℝ E : ℝ) / p_star.toReal))) *
          eLpNorm f p (μ.restrict (herzShell E (k + m)))) := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have h1p : 0 ≤ 1 - 1 / p.toReal :=
    sub_nonneg.mpr (div_le_one_of_le₀ hpr.le (zero_lt_one.trans hpr).le)
  let ω : ℝ≥0∞ := μ (Metric.ball (0 : E) 1)
  have hω_exp : (1 - 1 / p.toReal) + 1 / p_star.toReal = 1 - lam / n := by
    dsimp [n]; rw [hp_star]; ring
  have hω_mul : ω ^ (1 - 1 / p.toReal) * ω ^ (1 / p_star.toReal) = ω ^ (1 - lam / n) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ h1p (by positivity), hω_exp]
  have hps_mul : (1 / p_star.toReal) * n = n / p.toReal - lam := by
    rw [hp_star, sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_pos.ne']
  have hμ_km : μ (herzShell E (k + m)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((k + m : ℤ) : ℝ) * n)) * ω := by
    simpa only [n, ω, ← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
      measure_herzShell_le μ (k + m)
  have hμ_k : μ (herzShell E k) ≤ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * n)) * ω := by
    simpa only [n, ω, ← Real.rpow_intCast, Int.cast_mul, Int.cast_natCast] using
      measure_herzShell_le μ k
  have hL1 : ∫⁻ y in herzShell E (k + m), ‖f y‖ₑ ∂μ ≤
      (ENNReal.ofReal ((2 : ℝ) ^ (((k + m : ℤ) : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
        eLpNorm f p (μ.restrict (herzShell E (k + m))) :=
    setLIntegral_le_of_measure_le μ hμ_km hp.le hf
  have hI_meas :
      AEMeasurable
        (TauCeti.rieszPotential μ lam ((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ)) μ :=
    TauCeti.aemeasurable_rieszPotential
      (by simpa only [eNorm_eq_self] using hf.eNorm.indicator (measurableSet_herzShell (k + m)))
  have hbound (r_exp : ℤ)
      (hdist : ∀ x ∈ herzShell E k, ∀ y ∈ herzShell E (k + m), (2 : ℝ) ^ r_exp ≤ ‖x - y‖) :
      eLpNorm
        (TauCeti.rieszPotential μ lam ((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ))
        p_star (μ.restrict (herzShell E k)) ≤
        (ω ^ (1 - lam / n) *
          ENNReal.ofReal ((2 : ℝ) ^ ((r_exp : ℝ) * (lam - n) +
            (((k + m : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n))) *
          eLpNorm f p (μ.restrict (herzShell E (k + m))) := by
    let c_pt : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((r_exp : ℝ) * (lam - n))) *
      ∫⁻ y in herzShell E (k + m), ‖f y‖ₑ ∂μ
    have hpt (x : E) (hx : x ∈ herzShell E k) :
        TauCeti.rieszPotential μ lam ((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ) x ≤ c_pt := by
      rw [TauCeti.rieszPotential_def]
      have heq : (fun y ↦ ‖x - y‖ₑ ^ (lam - n) *
          ‖((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ) y‖ₑ) =
          (herzShell E (k + m)).indicator fun y ↦ ‖x - y‖ₑ ^ (lam - n) * ‖f y‖ₑ := by
        ext y; by_cases hy : y ∈ herzShell E (k + m) <;> simp [hy]
      dsimp only [c_pt]
      rw [heq, lintegral_indicator (measurableSet_herzShell (k + m)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_herzShell (k + m)) fun y hy ↦ mul_le_mul_left ?_ _
      have hd_pos : (0 : ℝ) < (2 : ℝ) ^ r_exp := zpow_pos two_pos r_exp
      have hxy : 0 < ‖x - y‖ := hd_pos.trans_le (hdist x hx y hy)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hxy, Real.rpow_mul two_pos.le,
        Real.rpow_intCast]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hd_pos (hdist x hx y hy) (sub_nonpos.mpr hlam.le))
    have hpt_eLp :
        eLpNorm
          (TauCeti.rieszPotential μ lam ((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ))
          p_star (μ.restrict (herzShell E k)) ≤
          eLpNorm (fun _ : E ↦ c_pt) p_star (μ.restrict (herzShell E k)) := by
      refine eLpNorm_mono_eNorm_ae hI_meas.restrict.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_herzShell k)] with x hx
      simpa only [eNorm_eq_self] using hpt x hx
    have hconst_le := eLpNorm_const_le_of_measure_le μ hμ_k hps0 hps_top c_pt
    have hpow :
        ENNReal.ofReal ((2 : ℝ) ^ ((r_exp : ℝ) * (lam - n))) *
          ENNReal.ofReal ((2 : ℝ) ^ (((k + m : ℤ) : ℝ) * n)) ^ (1 - 1 / p.toReal) *
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * n)) ^ (1 / p_star.toReal) =
        ENNReal.ofReal ((2 : ℝ) ^ ((r_exp : ℝ) * (lam - n) +
          (((k + m : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n)) := by
      rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 2; ring
    calc eLpNorm _ p_star (μ.restrict (herzShell E k))
      _ ≤ c_pt * (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * n)) * ω) ^ (1 / p_star.toReal) :=
          hpt_eLp.trans hconst_le
      _ ≤ (ENNReal.ofReal ((2 : ℝ) ^ ((r_exp : ℝ) * (lam - n))) *
            ((ENNReal.ofReal ((2 : ℝ) ^ (((k + m : ℤ) : ℝ) * n)) * ω) ^ (1 - 1 / p.toReal) *
              eLpNorm f p (μ.restrict (herzShell E (k + m))))) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * n)) * ω) ^ (1 / p_star.toReal) :=
          mul_le_mul_left (mul_le_mul_right hL1 _) _
      _ = (ω ^ (1 - 1 / p.toReal) * ω ^ (1 / p_star.toReal)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((r_exp : ℝ) * (lam - n))) *
              ENNReal.ofReal ((2 : ℝ) ^ (((k + m : ℤ) : ℝ) * n)) ^ (1 - 1 / p.toReal) *
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * n)) ^ (1 / p_star.toReal)) *
            eLpNorm f p (μ.restrict (herzShell E (k + m))) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1p,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
          ring
      _ = _ := by rw [hω_mul, hpow]
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · refine (hbound (k - 2) fun x hx y hy ↦
      dist_herzShell_inner (by omega : k + m ≤ k - 2) hx hy).trans_eq ?_
    have hexp :
        ENNReal.ofReal ((2 : ℝ) ^ (((k - 2 : ℤ) : ℝ) * (lam - n) +
          (((k + m : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n)) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam))) *
          ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (n - n / p.toReal))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      congr 2
      rw [add_mul, mul_assoc (k : ℝ), hps_mul]
      push_cast; ring
    rw [hexp]; ring
  · refine (hbound (k + m - 2) fun x hx y hy ↦ by
      simpa only [norm_sub_rev] using
        dist_herzShell_inner (by omega : k ≤ (k + m) - 2) hy hx).trans_eq ?_
    have hexp :
        ENNReal.ofReal ((2 : ℝ) ^ (((k + m - 2 : ℤ) : ℝ) * (lam - n) +
          (((k + m : ℤ) : ℝ) * (1 - 1 / p.toReal) + (k : ℝ) * (1 / p_star.toReal)) * n)) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam))) *
          ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (n / p_star.toReal))) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      congr 2
      have h1 : n / p.toReal = (1 / p_star.toReal) * n + lam := by linarith [hps_mul]
      have h2 : (1 - 1 / p.toReal) * n = n - n / p.toReal := by ring
      rw [add_mul, mul_assoc ((k + m : ℤ) : ℝ), h2, h1, one_div_mul_eq_div]
      push_cast; ring
    rw [hexp]; ring

/-- **Hardy–Littlewood–Sobolev Riesz potential boundedness on homogeneous Herz–Morrey spaces**:
for `0 < lam < finrank ℝ E`, `1 < p < ∞` with `p.toReal < finrank ℝ E / lam`,
`1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E`, `0 < q₀ ≤ q₁ ≤ ∞`, and
`lam - finrank ℝ E / p.toReal + morreyLam < α < finrank ℝ E - finrank ℝ E / p.toReal + morreyLam`,
there exists `C : ℝ≥0` (`0 < C`) such that
`eHomHerzMorreyNorm μ α morreyLam p_star q₁ (TauCeti.rieszPotential μ lam f) ≤
C * eHomHerzMorreyNorm μ α morreyLam p q₀ f`
for every `AEStronglyMeasurable f μ`. -/
theorem exists_eHomHerzMorreyNorm_rieszPotential_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam α morreyLam : ℝ} {p p_star q₀ q₁ : ℝ≥0∞}
    (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal + morreyLam < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal + morreyLam) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eHomHerzMorreyNorm μ α morreyLam p_star q₁ (TauCeti.rieszPotential μ lam f) ≤
        C * eHomHerzMorreyNorm μ α morreyLam p q₀ f := by
  let n : ℝ := (finrank ℝ E : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr finrank_pos
  have hpr1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpr1
  have hps_mul : n / p_star.toReal = n / p.toReal - lam := by
    calc n / p_star.toReal = (1 / p_star.toReal) * n := (one_div_mul_eq_div _ _).symm
      _ = (1 / p.toReal - lam / n) * n := by rw [hp_star]
      _ = n / p.toReal - lam := by rw [sub_mul, one_div_mul_eq_div, div_mul_cancel₀ _ hn_pos.ne']
  have hps_inv_pos : 0 < 1 / p_star.toReal := by
    rw [hp_star, sub_pos, div_lt_div_iff₀ hn_pos hpr_pos]
    linarith [(lt_div_iff₀ hlam0).mp hp_n]
  have hpsr_pos : 0 < p_star.toReal := one_div_pos.mp hps_inv_pos
  have hps_inv_lt : 1 / p_star.toReal < 1 / p.toReal := by
    rw [hp_star]; linarith [div_pos hlam0 hn_pos]
  have hps1 : 1 ≤ p_star := by
    have h1 : 1 < p_star.toReal := hpr1.trans ((one_div_lt_one_div hpsr_pos hpr_pos).mp hps_inv_lt)
    rw [← ENNReal.ofReal_toReal hps_top]; exact ENNReal.one_le_ofReal.mpr h1.le
  let p_nn : ℝ≥0 := p.toNNReal
  let q_nn : ℝ≥0 := p_star.toNNReal
  have hp_nn1 : 1 < p_nn := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, ENNReal.coe_toNNReal_eq_toReal]; exact hpr1
  have hpq_nn : (q_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - lam / finrank ℝ E := by
    simpa only [p_nn, q_nn, ENNReal.coe_toNNReal_eq_toReal, one_div] using hp_star
  obtain ⟨H, hH⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := ℝ≥0∞) μ hlam0 hp_nn1 hpq_nn
  have hH_bound (g : E → ℝ≥0∞) :
      eLpNorm (TauCeti.rieszPotential μ lam g) p_star μ ≤ (H : ℝ≥0∞) * eLpNorm g p μ := by
    simpa only [p_nn, q_nn, ENNReal.coe_toNNReal hp_top, ENNReal.coe_toNNReal hps_top] using hH g
  let θ₁ : ℝ := n - n / p.toReal + morreyLam - α
  let θ₂ : ℝ := n / p_star.toReal + α - morreyLam
  have hθ₁ : 0 < θ₁ := sub_pos.mpr hα_high
  have hθ₂ : 0 < θ₂ := by dsimp [θ₂]; rw [hps_mul]; linarith
  let θ : ℝ := min θ₁ θ₂
  have hθ_pos : 0 < θ := lt_min hθ₁ hθ₂
  let a : ℝ := (2 : ℝ) ^ (-θ)
  have ha0 : 0 < a := Real.rpow_pos_of_pos two_pos _
  have ha1 : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hθ_pos)
  obtain ⟨K_y, hKy_pos, hKy⟩ := exists_eFamLpNorm_tsum_geom_le ha0 ha1 hq₀
  let C_off : ℝ≥0∞ := μ (Metric.ball (0 : E) 1) ^ (1 - lam / n) *
    ENNReal.ofReal ((2 : ℝ) ^ (2 * (n - lam)))
  let C_diag : ℝ≥0∞ := (H : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (|morreyLam - α| + θ))
  let C₀ : ℝ≥0∞ := max (max C_off C_diag) 1
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hC₀_top : C₀ ≠ ∞ := max_ne_top
    (max_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ((div_le_one hn_pos).mpr hlam_n.le))
          measure_ball_lt_top.ne)
        ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
    ENNReal.one_ne_top
  refine ⟨C₀.toNNReal * K_y, mul_pos (ENNReal.toNNReal_pos hC₀_pos.ne' hC₀_top) hKy_pos,
    fun f hf ↦ ?_⟩
  refine (eHomHerzMorreyNorm_le_of_exponent_le hq₀ hq _ _ _ _ _).trans ?_
  refine (eHomHerzMorreyNorm_le_iff hq₀.ne').mpr fun k₀ ↦ ?_
  let u : ℤ → E → ℝ≥0∞ := fun j ↦
    TauCeti.rieszPotential μ lam ((herzShell E j).indicator fun y ↦ ‖f y‖ₑ)
  have hu_meas (j : ℤ) : AEMeasurable (u j) μ := TauCeti.aemeasurable_rieszPotential
    (by simpa only [eNorm_eq_self] using hf.eNorm.indicator (measurableSet_herzShell j))
  have hTf_meas : AEMeasurable (TauCeti.rieszPotential μ lam f) μ :=
    TauCeti.aemeasurable_rieszPotential hf.eNorm
  have hpt (x : E) : TauCeti.rieszPotential μ lam f x ≤ ∑' j : ℤ, u j x := by
    let g : ℤ → E → ℝ≥0∞ := fun j ↦ (herzShell E j).indicator fun y ↦ ‖f y‖ₑ
    have hae_eq : ∀ᵐ y ∂μ, ‖f y‖ₑ = ∑' j : ℤ, g j y := by
      filter_upwards [show ∀ᵐ y ∂μ, y ∈ ({0} : Set E)ᶜ by
        simp [ae_iff, measure_singleton]] with y hy
      rw [← iUnion_herzShell_eq_compl_zero] at hy
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hy
      rw [tsum_eq_single j₀ fun j hj ↦ by
        simp [g, Set.disjoint_left.mp (pairwiseDisjoint_herzShell trivial trivial hj).symm hj₀]]
      simp [g, hj₀]
    rw [TauCeti.rieszPotential_congr_ae (f := f) (g := fun y ↦ ∑' j : ℤ, g j y)
      (hae_eq.mono fun _ hy ↦ by simp [hy])]
    have hk : Measurable fun y : E ↦ ‖x - y‖ₑ ^ (lam - finrank ℝ E) := by fun_prop
    have hmul (y : E) :
        ‖x - y‖ₑ ^ (lam - finrank ℝ E) * ∑' j : ℤ, g j y =
          ∑' j : ℤ, ‖x - y‖ₑ ^ (lam - finrank ℝ E) * g j y := ENNReal.tsum_mul_left.symm
    dsimp only [u]
    simp_rw [TauCeti.rieszPotential_def, eNorm_eq_self, hmul]
    exact (lintegral_tsum fun j ↦
      hk.aemeasurable.mul (hf.eNorm.indicator (measurableSet_herzShell j))).le
  let d : ℤ → ℝ≥0∞ := fun m ↦
    C₀ * ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (morreyLam - α)) * a ^ m.natAbs)
  have hshell_shift (k m : ℤ) :
      eLpNorm (u (k + m)) p_star (μ.restrict (herzShell E k)) ≤
        d m * eLpNorm f p (μ.restrict (herzShell E (k + m))) := by
    have ha_pow : a ^ m.natAbs = (2 : ℝ) ^ (-(m.natAbs : ℝ) * θ) := by
      dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    have hoff := rieszPotential_offDiag_shell_shift_le μ hlam_n hp hp_top hps0 hps_top
      hp_star hf k m
    by_cases hm_in : m ≤ -2
    · refine (hoff.1 hm_in).trans (mul_le_mul_left ?_ _)
      have hm_abs : (m.natAbs : ℝ) = -(m : ℝ) := by
        have h1 : (((-m).toNat : ℤ) : ℝ) = ((-m : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
        rw [show m.natAbs = (-m).toNat by omega]; push_cast at h1 ⊢; linarith
      have hexp :
          ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (n - n / p.toReal))) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (morreyLam - α)) * a ^ m.natAbs) := by
        rw [ha_pow, ← Real.rpow_add two_pos, hm_abs]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        have hθ_le : θ ≤ θ₁ := min_le_left θ₁ θ₂
        have hm_neg : (m : ℝ) ≤ 0 := by exact_mod_cast (by omega : m ≤ 0)
        dsimp [θ₁] at hθ_le; nlinarith
      exact mul_le_mul' ((le_max_left _ _).trans (le_max_left _ _)) hexp
    · by_cases hm_out : 2 ≤ m
      · refine (hoff.2 hm_out).trans (mul_le_mul_left ?_ _)
        have hm_abs : (m.natAbs : ℝ) = (m : ℝ) := by
          have h1 : ((m.toNat : ℤ) : ℝ) = (m : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
          rw [show m.natAbs = m.toNat by omega]; exact h1
        have hexp :
            ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (n / p_star.toReal))) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (morreyLam - α)) * a ^ m.natAbs) := by
          rw [ha_pow, ← Real.rpow_add two_pos, hm_abs]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          have hθ_le : θ ≤ θ₂ := min_le_right θ₁ θ₂
          have hm_pos : 0 ≤ (m : ℝ) := by exact_mod_cast (by omega : 0 ≤ m)
          dsimp [θ₂] at hθ_le; nlinarith
        exact mul_le_mul' ((le_max_left _ _).trans (le_max_left _ _)) hexp
      · have hdiag :
            eLpNorm (u (k + m)) p_star (μ.restrict (herzShell E k)) ≤
              (H : ℝ≥0∞) * eLpNorm f p (μ.restrict (herzShell E (k + m))) := by
          calc eLpNorm (u (k + m)) p_star (μ.restrict (herzShell E k))
            _ ≤ eLpNorm (u (k + m)) p_star μ := eLpNorm_mono_measure _ Measure.restrict_le_self
            _ ≤ (H : ℝ≥0∞) * eLpNorm ((herzShell E (k + m)).indicator fun y ↦ ‖f y‖ₑ) p μ :=
                hH_bound _
            _ = (H : ℝ≥0∞) * eLpNorm f p (μ.restrict (herzShell E (k + m))) := by
                rw [eLpNorm_indicator_eq_eLpNorm_restrict
                  (measurableSet_herzShell (k + m)).nullMeasurableSet,
                  eLpNorm_eNorm _ hf.restrict]
        refine hdiag.trans (mul_le_mul_left ?_ _)
        have hm_abs1 : (m.natAbs : ℝ) ≤ 1 := by exact_mod_cast (by omega : m.natAbs ≤ 1)
        have hm_abs2 : |(m : ℝ)| ≤ 1 := abs_le.mpr
          ⟨by exact_mod_cast (by omega : -1 ≤ m), by exact_mod_cast (by omega : m ≤ 1)⟩
        have hone :
            (1 : ℝ) ≤
              (2 : ℝ) ^ (|morreyLam - α| + θ) *
                ((2 : ℝ) ^ (-(m : ℝ) * (morreyLam - α)) * a ^ m.natAbs) := by
          rw [ha_pow, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          refine Real.one_le_rpow one_le_two ?_
          have hmul : (m : ℝ) * (morreyLam - α) ≤ |(m : ℝ)| * |morreyLam - α| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          linarith [hmul, mul_le_mul_of_nonneg_right hm_abs2 (abs_nonneg (morreyLam - α)),
            mul_le_mul_of_nonneg_right hm_abs1 hθ_pos.le]
        calc (H : ℝ≥0∞) = (H : ℝ≥0∞) * ENNReal.ofReal 1 := by simp
          _ ≤ (H : ℝ≥0∞) * ENNReal.ofReal
                ((2 : ℝ) ^ (|morreyLam - α| + θ) *
                  ((2 : ℝ) ^ (-(m : ℝ) * (morreyLam - α)) * a ^ m.natAbs)) :=
              mul_le_mul_right (ENNReal.ofReal_le_ofReal hone) _
          _ = C_diag *
                ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) * (morreyLam - α)) * a ^ m.natAbs) := by
              dsimp [C_diag]; rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ ≤ d m := mul_le_mul_left ((le_max_right _ _).trans (le_max_left _ _)) _
  let v : ℤ → Set.Iic k₀ → ℝ≥0∞ := fun m k ↦
    d m * (ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
      eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + m))))
  have hshell_k (k : Set.Iic k₀) :
      ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
        eLpNorm (TauCeti.rieszPotential μ lam f) p_star
          (μ.restrict (herzShell E (k : ℤ))) ≤
        ∑' m : ℤ, v m k := by
    calc ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
          eLpNorm (TauCeti.rieszPotential μ lam f) p_star (μ.restrict (herzShell E (k : ℤ)))
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
            eLpNorm (fun x ↦ ∑' j : ℤ, u j x) p_star (μ.restrict (herzShell E (k : ℤ))) :=
          mul_le_mul_right (eLpNorm_mono_eNorm hTf_meas.restrict.aestronglyMeasurable
            fun x ↦ by simpa only [eNorm_eq_self] using hpt x) _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
            ∑' j : ℤ, eLpNorm (u j) p_star (μ.restrict (herzShell E (k : ℤ))) :=
          mul_le_mul_right (eLpNorm_tsum_le hps1 hps_top fun j ↦ (hu_meas j).restrict) _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
            ∑' m : ℤ, eLpNorm (u ((k : ℤ) + m)) p_star (μ.restrict (herzShell E (k : ℤ))) := by
          rw [← (Equiv.addLeft (k : ℤ)).tsum_eq
            (fun j ↦ eLpNorm (u j) p_star (μ.restrict (herzShell E (k : ℤ))))]
          rfl
      _ = ∑' m : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
            eLpNorm (u ((k : ℤ) + m)) p_star (μ.restrict (herzShell E (k : ℤ))) :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' m : ℤ, v m k := tsum_le_tsum fun m ↦ by
          dsimp [v]; rw [mul_left_comm]
          exact mul_le_mul_right (hshell_shift (k : ℤ) m) _
  let M : ℝ≥0∞ :=
    C₀ * ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) *
      eHomHerzMorreyNorm μ α morreyLam p q₀ f
  have hv_le (m : ℤ) : eFamLpNorm q₀ (v m) ≤ ENNReal.ofReal (a ^ m.natAbs) * M := by
    dsimp [v]; rw [eFamLpNorm_const_mul, ite_eq_right hq₀.ne']
    have hshift := eFamLpNorm_iic_shifted_shell_le hq₀.ne' μ α morreyLam p f k₀ m
    have hshift' :
        eFamLpNorm q₀ (fun k : Set.Iic k₀ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (((k : ℤ) : ℝ) * α)) *
            eLpNorm f p (μ.restrict (herzShell E ((k : ℤ) + m)))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (morreyLam - α))) *
            eHomHerzMorreyNorm μ α morreyLam p q₀ f) := by
      have hcancel :
          ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) *
            ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * morreyLam)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
          show (k₀ : ℝ) * morreyLam + -(k₀ : ℝ) * morreyLam = 0 by ring,
          Real.rpow_zero, ENNReal.ofReal_one]
      calc eFamLpNorm q₀ _
        _ = (ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) *
              ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * morreyLam))) * eFamLpNorm q₀ _ := by
            rw [hcancel, one_mul]
        _ = ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) *
              (ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * morreyLam)) * eFamLpNorm q₀ _) :=
            mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_right hshift _
    have hd_cancel :
        d m * ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (morreyLam - α))) =
          C₀ * ENNReal.ofReal (a ^ m.natAbs) := by
      dsimp [d]
      rw [ENNReal.ofReal_mul (by positivity), mul_assoc, mul_right_comm _ (ENNReal.ofReal (a ^ _)),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
        show -(m : ℝ) * (morreyLam - α) + (m : ℝ) * (morreyLam - α) = 0 by ring,
        Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    calc d m * eFamLpNorm q₀ _
      _ ≤ d m * (ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) *
            (ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (morreyLam - α))) *
              eHomHerzMorreyNorm μ α morreyLam p q₀ f)) := mul_le_mul_right hshift' _
      _ = (d m * ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) * (morreyLam - α)))) *
            ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) *
            eHomHerzMorreyNorm μ α morreyLam p q₀ f := by ring
      _ = ENNReal.ofReal (a ^ m.natAbs) * M := by rw [hd_cancel]; dsimp [M]; ring
  have htrunc_le :
      eHomHerzMorreyTruncNorm μ α p_star q₀ k₀ (TauCeti.rieszPotential μ lam f) ≤
        (K_y : ℝ≥0∞) * M :=
    (eFamLpNorm_mono hshell_k).trans (hKy v M hv_le)
  have hcancel :
      ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * morreyLam)) *
        ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos,
      show -(k₀ : ℝ) * morreyLam + (k₀ : ℝ) * morreyLam = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  calc ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * morreyLam)) *
        eHomHerzMorreyTruncNorm μ α p_star q₀ k₀ (TauCeti.rieszPotential μ lam f)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * morreyLam)) * ((K_y : ℝ≥0∞) * M) :=
        mul_le_mul_right htrunc_le _
    _ = (C₀ * (K_y : ℝ≥0∞)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (-(k₀ : ℝ) * morreyLam)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((k₀ : ℝ) * morreyLam))) *
          eHomHerzMorreyNorm μ α morreyLam p q₀ f := by dsimp [M]; ring
    _ = ((C₀.toNNReal * K_y : ℝ≥0) : ℝ≥0∞) * eHomHerzMorreyNorm μ α morreyLam p q₀ f := by
        rw [hcancel, mul_one]; push_cast; rw [ENNReal.coe_toNNReal hC₀_top]

/-- **Fractional maximal operator boundedness on homogeneous Herz–Morrey spaces**:
for `0 < lam < finrank ℝ E`, `1 < p < ∞` with `p.toReal < finrank ℝ E / lam`,
`1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E`, `0 < q₀ ≤ q₁ ≤ ∞`, and
`lam - finrank ℝ E / p.toReal + morreyLam < α < finrank ℝ E - finrank ℝ E / p.toReal + morreyLam`,
there exists `C : ℝ≥0` (`0 < C`) such that
`eHomHerzMorreyNorm μ α morreyLam p_star q₁ (fractionalMaximalFunction μ lam f) ≤
C * eHomHerzMorreyNorm μ α morreyLam p q₀ f`
for every `AEStronglyMeasurable f μ`. -/
theorem exists_eHomHerzMorreyNorm_fractionalMaximalFunction_le (μ : Measure E)
    [μ.IsAddHaarMeasure] {lam α morreyLam : ℝ} {p p_star q₀ q₁ : ℝ≥0∞}
    (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal + morreyLam < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal + morreyLam) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : E → F, AEStronglyMeasurable f μ →
      eHomHerzMorreyNorm μ α morreyLam p_star q₁ (fractionalMaximalFunction μ lam f) ≤
        C * eHomHerzMorreyNorm μ α morreyLam p q₀ f := by
  obtain ⟨C_r, hCr_pos, hCr⟩ := exists_eHomHerzMorreyNorm_rieszPotential_le (F := F) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  have hω_pos : 0 < μ (Metric.ball (0 : E) 1) := Metric.measure_ball_pos μ 0 one_pos
  have hω_top : μ (Metric.ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  let c₀ : ℝ≥0 := ((μ (Metric.ball (0 : E) 1))⁻¹).toNNReal
  have hc₀_pos : 0 < c₀ := ENNReal.toNNReal_pos (ENNReal.inv_ne_zero.mpr hω_top)
    (ENNReal.inv_ne_top.mpr hω_pos.ne')
  have hc₀_eq : (c₀ : ℝ≥0∞) = (μ (Metric.ball (0 : E) 1))⁻¹ :=
    ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hω_pos.ne')
  have hq₁0 : q₁ ≠ 0 := (hq₀.trans_le hq).ne'
  refine ⟨c₀ * C_r, mul_pos hc₀_pos hCr_pos, fun f hf ↦ ?_⟩
  have hM_meas : AEStronglyMeasurable (fractionalMaximalFunction μ lam f) μ :=
    (measurable_fractionalMaximalFunction_of_sFinite lam hf.eNorm).aestronglyMeasurable
  have hmono :
      eHomHerzMorreyNorm μ α morreyLam p_star q₁ (fractionalMaximalFunction μ lam f) ≤
        eHomHerzMorreyNorm μ α morreyLam p_star q₁
          (fun x ↦ (c₀ : ℝ≥0∞) * TauCeti.rieszPotential μ lam f x) :=
    eHomHerzMorreyNorm_mono_ae hM_meas (.of_forall fun x ↦ by
      simpa only [eNorm_eq_self, hc₀_eq] using
        fractionalMaximalFunction_le_rieszPotential μ hlam_n.le f x)
  have hmul :
      eHomHerzMorreyNorm μ α morreyLam p_star q₁
        (fun x ↦ (c₀ : ℝ≥0∞) * TauCeti.rieszPotential μ lam f x) =
        (c₀ : ℝ≥0∞) * eHomHerzMorreyNorm μ α morreyLam p_star q₁
          (TauCeti.rieszPotential μ lam f) := by
    simp_rw [eHomHerzMorreyNorm_def, ite_eq_right hq₁0, eHomHerzMorreyTruncNorm_def,
      eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.mpr hps0),
      mul_left_comm (ENNReal.ofReal _), eFamLpNorm_const_mul, ite_eq_right hq₁0]
    rw [ENNReal.mul_iSup]
    exact iSup_congr fun _ ↦ by ring
  calc eHomHerzMorreyNorm μ α morreyLam p_star q₁ (fractionalMaximalFunction μ lam f)
    _ ≤ (c₀ : ℝ≥0∞) * eHomHerzMorreyNorm μ α morreyLam p_star q₁
          (TauCeti.rieszPotential μ lam f) := hmono.trans_eq hmul
    _ ≤ (c₀ : ℝ≥0∞) * ((C_r : ℝ≥0∞) * eHomHerzMorreyNorm μ α morreyLam p q₀ f) :=
        mul_le_mul_right (hCr f hf) _
    _ = ((c₀ * C_r : ℝ≥0) : ℝ≥0∞) * eHomHerzMorreyNorm μ α morreyLam p q₀ f := by
        push_cast; ring

/-- Membership mapping for `TauCeti.rieszPotential` on homogeneous Herz–Morrey spaces. -/
theorem MemHomHerzMorrey.rieszPotential {μ : Measure E} [μ.IsAddHaarMeasure]
    {lam α morreyLam : ℝ} {p p_star q₀ q₁ : ℝ≥0∞}
    (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal + morreyLam < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal + morreyLam)
    {f : E → G} (hf : MemHomHerzMorrey μ α morreyLam p q₀ f) :
    MemHomHerzMorrey μ α morreyLam p_star q₁
      (fun x ↦ (TauCeti.rieszPotential μ lam f x).toReal) := by
  obtain ⟨C, _, hC⟩ := exists_eHomHerzMorreyNorm_rieszPotential_le (F := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  have hmeas : AEStronglyMeasurable (fun x ↦ (TauCeti.rieszPotential μ lam f x).toReal) μ :=
    (TauCeti.aemeasurable_rieszPotential hf.1.eNorm).ennreal_toReal.aestronglyMeasurable
  refine ⟨hmeas, (eHomHerzMorreyNorm_mono_ae hmeas (.of_forall fun x ↦ ?_)).trans_lt
    ((hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self] using
    ENNReal.ofReal_toReal_le

/-- Membership mapping for `fractionalMaximalFunction` on homogeneous Herz–Morrey spaces. -/
theorem MemHomHerzMorrey.fractionalMaximalFunction {μ : Measure E} [μ.IsAddHaarMeasure]
    {lam α morreyLam : ℝ} {p p_star q₀ q₁ : ℝ≥0∞}
    (hlam0 : 0 < lam) (hlam_n : lam < finrank ℝ E)
    (hp : 1 < p) (hp_top : p ≠ ∞) (hp_n : p.toReal < (finrank ℝ E : ℝ) / lam)
    (hps0 : p_star ≠ 0) (hps_top : p_star ≠ ∞)
    (hp_star : 1 / p_star.toReal = 1 / p.toReal - lam / finrank ℝ E)
    (hq₀ : 0 < q₀) (hq : q₀ ≤ q₁)
    (hα_low : lam - (finrank ℝ E : ℝ) / p.toReal + morreyLam < α)
    (hα_high : α < (finrank ℝ E : ℝ) - (finrank ℝ E : ℝ) / p.toReal + morreyLam)
    {f : E → G} (hf : MemHomHerzMorrey μ α morreyLam p q₀ f) :
    MemHomHerzMorrey μ α morreyLam p_star q₁
      (fun x ↦ (_root_.MeasureTheory.fractionalMaximalFunction μ lam f x).toReal) := by
  obtain ⟨C, _, hC⟩ := exists_eHomHerzMorreyNorm_fractionalMaximalFunction_le (F := G) μ
    hlam0 hlam_n hp hp_top hp_n hps0 hps_top hp_star hq₀ hq hα_low hα_high
  have hmeas :
      AEStronglyMeasurable
        (fun x ↦ (_root_.MeasureTheory.fractionalMaximalFunction μ lam f x).toReal) μ :=
    (measurable_fractionalMaximalFunction_of_sFinite lam hf.1.eNorm).ennreal_toReal
      |>.aestronglyMeasurable
  refine ⟨hmeas, (eHomHerzMorreyNorm_mono_ae hmeas (.of_forall fun x ↦ ?_)).trans_lt
    ((hC f hf.1).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2))⟩
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self] using
    ENNReal.ofReal_toReal_le

end Operators

end MeasureTheory
