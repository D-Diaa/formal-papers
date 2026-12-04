module

public import PaperLib.Analysis.QuantitativeRectifiability.UniformRectifiability

import PaperLib.Analysis.QuantitativeRectifiability.DavidProof
import PaperLib.Analysis.QuantitativeRectifiability.BigPiecesRiesz
import PaperLib.Analysis.QuantitativeRectifiability.QuantitativeCorona
import PaperLib.Analysis.QuantitativeRectifiability.RieszRectifiability
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import PaperLib.Analysis.QuantitativeRectifiability.SquareFunctionUr

/-!
# David–Semmes Littlewood–Paley and Codimension-One Riesz Theorems

This module establishes (under standard Lean axioms) base-case witnesses and hypothesis-sharpness
counterexamples for the David–Semmes Littlewood–Paley and codimension-one Riesz characterizations
of uniform rectifiability, proves the four David–Semmes theorems in positive dimensions, and
derives their unconditional consequences across all dimensions.

1. **Base-case witnesses and hypothesis-sharpness counterexamples**: zero-kernel Littlewood–Paley
   and general-dimension zero-density Riesz bounds, zero-dimensional singleton witnesses in `ℝ^m`
   and `ℝ^1`, super-ambient (`m < d`) vacuity, necessity of wavelet oddness via a smooth compactly
   supported even bump function on `{0} ⊆ ℝ^m`, and necessity of Ahlfors–David regularity for both
   converse upgrades via the compact countable set `MeasureTheory.harmonicPointStack`.
2. **Main David–Semmes theorems**: quantitative uniform discrete Littlewood–Paley bounds on
   uniformly $d$-rectifiable sets and the converse upgrade on $d$-ADR sets for $1 \le d \le m$
   (`MeasureTheory.davidSemmes_littlewoodPaley_of_ur`,
   `MeasureTheory.davidSemmes_ur_of_littlewoodPaley`), together with quantitative off-set vector
   Riesz gradient square-function bounds on uniformly $n$-rectifiable subsets of $\mathbb{R}^{n+1}$
   and the quantitative converse upgrade on $(n, C)$-ADR sets for $n \ge 1$
   (`MeasureTheory.davidSemmes_riesz_of_ur`, `MeasureTheory.davidSemmes_ur_of_riesz`).
3. **Unconditional consequences**: unrestricted all-dimension forward bounds, two-way ADR
   equivalences for discrete Littlewood–Paley, vector Riesz, and coordinate Riesz square functions,
   and qualitative countable rectifiability upgrades.

## Main declarations

- `MeasureTheory.isSmoothCompactOddKernel_zero`, `MeasureTheory.littlewoodPaley_bound_zero_kernel`,
  `MeasureTheory.isUniformlyRectifiableSet_and_littlewoodPaley_zero_singleton`,
  `MeasureTheory.satisfiesDiscreteLittlewoodPaleyBound_of_ambient_lt`,
  `MeasureTheory.exists_smoothCompact_even_kernel_not_littlewoodPaley_zero_singleton`,
  `MeasureTheory.harmonicPointStack_satisfiesDiscreteLittlewoodPaleyBound_not_ur`,
  `MeasureTheory.riesz_offSet_bound_zero_density`,
  `MeasureTheory.isUniformlyRectifiableSet_and_vectorRiesz_zero_singleton`,
  `MeasureTheory.harmonicPointStack_satisfiesVectorRiesz_not_ur`: base cases and sharpness
  counterexamples.
- `MeasureTheory.davidSemmes_littlewoodPaley_of_ur`,
  `MeasureTheory.davidSemmes_ur_of_littlewoodPaley`, `MeasureTheory.davidSemmes_riesz_of_ur`,
  `MeasureTheory.davidSemmes_ur_of_riesz`: main David–Semmes theorems.
- `MeasureTheory.IsUniformlyRectifiableSet.toSatisfiesDiscreteLittlewoodPaleyBound`,
  `MeasureTheory.IsADRegularSet.isUniformlyRectifiableSet_of_discreteLittlewoodPaley`,
  `MeasureTheory.IsADRegularSet.isUniformlyRectifiableSet_iff_discreteLittlewoodPaley`,
  `MeasureTheory.IsADRegularSet.countablyRectifiable_of_discreteLittlewoodPaley`,
  `MeasureTheory.exists_rieszSquareFunction_const`,
  `MeasureTheory.exists_ur_of_rieszSquareFunction`,
  `MeasureTheory.IsUniformlyRectifiableSet.toSatisfiesVectorRieszSquareFunctionBound`,
  `MeasureTheory.IsUniformlyRectifiableSet.toSatisfiesOffSetSquareFunctionBound_rieszCoordKernel`,
  `MeasureTheory.IsADRegularSet.isUniformlyRectifiableSet_of_vectorRiesz`,
  `MeasureTheory.IsADRegularSet.isUniformlyRectifiableSet_iff_vectorRieszSquareFunction`,
  `MeasureTheory.IsADRegularSet.isUniformlyRectifiableSet_iff_forall_coordRiesz`,
  `MeasureTheory.IsADRegularSet.countablyRectifiable_of_vectorRiesz`,
  `MeasureTheory.IsADRegularSet.countablyRectifiable_of_forall_coordRiesz`: unconditional
  consequences.
-/

public section

open Set Metric MeasureTheory Measure
open scoped ENNReal NNReal ContDiff

namespace MeasureTheory

/-! ### Section 1: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsWitnesses

/-- **Base case (under standard Lean axioms) (zero wavelet kernel).** The identically zero function
on $\mathbb{R}^m$
is a smooth compactly supported odd wavelet kernel. -/
theorem isSmoothCompactOddKernel_zero (m : ℕ) :
    IsSmoothCompactOddKernel (0 : EuclideanSpace ℝ (Fin m) → ℝ) :=
  isSmoothCompactOddKernel_iff.mpr ⟨contDiff_const, HasCompactSupport.zero, fun _ ↦ by simp⟩

/-- **Base case (under standard Lean axioms) (zero wavelet Littlewood–Paley bound).** For $\psi =
  0$,
the discrete
$d$-dimensional Littlewood–Paley square sum vanishes identically on every subset
$E \subseteq \mathbb{R}^m$ and every function $f : \mathbb{R}^m \to \mathbb{R}$, hence is bounded
by $1 \cdot \int_E f^2 \, d\mathcal{H}^d$. -/
theorem littlewoodPaley_bound_zero_kernel (m d : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∑' k : ℤ, ∫⁻ x in E,
      ENNReal.ofReal
        ((∫ y in E, dyadicScaledKernel d (0 : EuclideanSpace ℝ (Fin m) → ℝ) k (x - y) * f y
          ∂μH[d]) ^ 2) ∂μH[d]) = 0 ∧
    (∑' k : ℤ, ∫⁻ x in E,
      ENNReal.ofReal
        ((∫ y in E, dyadicScaledKernel d (0 : EuclideanSpace ℝ (Fin m) → ℝ) k (x - y) * f y
          ∂μH[d]) ^ 2) ∂μH[d]) ≤
      ENNReal.ofReal 1 * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] := by
  simp [dyadicScaledKernel_apply]

/-- **Base case (under standard Lean axioms) (zero-dimensional singleton Littlewood–Paley
  witness).**
For every
$m \in \mathbb{N}$ and every point $p \in \mathbb{R}^m$, the singleton $\{p\}$ is
$(0, 1, 1, 1)$-uniformly rectifiable and satisfies the $0$-dimensional discrete Littlewood–Paley
bound with identically vanishing square sum for every smooth compactly supported odd wavelet
$\psi : \mathbb{R}^m \to \mathbb{R}$ and every function $f : \mathbb{R}^m \to \mathbb{R}$. -/
theorem isUniformlyRectifiableSet_and_littlewoodPaley_zero_singleton (m : ℕ)
    (p : EuclideanSpace ℝ (Fin m)) :
    IsUniformlyRectifiableSetWith 0 1 1 1 ({p} : Set (EuclideanSpace ℝ (Fin m))) ∧
      SatisfiesDiscreteLittlewoodPaleyBound 0 ({p} : Set (EuclideanSpace ℝ (Fin m))) ∧
      (∀ ⦃ψ : EuclideanSpace ℝ (Fin m) → ℝ⦄, IsSmoothCompactOddKernel ψ →
        ∀ f : EuclideanSpace ℝ (Fin m) → ℝ,
          (∑' k : ℤ, ∫⁻ x in ({p} : Set (EuclideanSpace ℝ (Fin m))),
            ENNReal.ofReal
              ((∫ y in ({p} : Set (EuclideanSpace ℝ (Fin m))),
                dyadicScaledKernel 0 ψ k (x - y) * f y ∂μH[(0 : ℕ)]) ^ 2) ∂μH[(0 : ℕ)]) = 0) := by
  refine ⟨(isADRegularSetWith_zero_singleton p).isUniformlyRectifiableSetWith_zero,
    satisfiesDiscreteLittlewoodPaleyBound_zero_singleton p, fun _ hψ _ ↦ by simp [hψ.map_zero]⟩

/-- **Base case (under standard Lean axioms) (super-ambient discrete Littlewood–Paley bound).**
Whenever $m < d$ in
$\mathbb{N}$, every nonempty subset $E \subseteq \mathbb{R}^m$ has $\mathcal{H}^d(E) = 0$ and
therefore satisfies the $d$-dimensional discrete Littlewood–Paley bound trivially while failing
both $d$-ADR and uniform $d$-rectifiability. -/
theorem satisfiesDiscreteLittlewoodPaleyBound_of_ambient_lt {m d : ℕ} (hmd : m < d)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : E.Nonempty) :
    SatisfiesDiscreteLittlewoodPaleyBound d E ∧ ¬ IsADRegularSet d E ∧
      ¬ IsUniformlyRectifiableSet d E := by
  have hrest : (μH[d] : Measure (EuclideanSpace ℝ (Fin m))).restrict E = 0 :=
    Measure.restrict_eq_zero.mpr (hausdorffMeasure_eq_zero_of_ambient_lt hmd E)
  refine ⟨?_, not_isADRegularSet_of_ambient_lt hmd E,
    not_isUniformlyRectifiableSet_of_ambient_lt hmd E⟩
  rw [satisfiesDiscreteLittlewoodPaleyBound_iff]
  exact ⟨hE, fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp [hrest]⟩⟩

/-- **Hypothesis-sharpness counterexample (necessity of wavelet oddness).** On $\mathbb{R}^m$,
there exists a smooth compactly supported *even* bump kernel $\psi$ with $\psi(0) > 0$ such that
on the $(0, 1, 1, 1)$-uniformly rectifiable singleton $\{0\}$, the constant function
$f \equiv 1 \in L^2(\mathcal{H}^0 \llcorner_{\{0\}})$ produces a divergent ($= \infty$)
$0$-dimensional discrete Littlewood–Paley square sum, refuting any finite constant
$C_{\mathrm{LP}} > 0$. -/
theorem exists_smoothCompact_even_kernel_not_littlewoodPaley_zero_singleton (m : ℕ) :
    ∃ ψ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ (-x) = ψ x) ∧ 0 < ψ 0 ∧
      IsUniformlyRectifiableSetWith 0 1 1 1 ({0} : Set (EuclideanSpace ℝ (Fin m))) ∧
      MemLp (fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) 2 (μH[(0 : ℕ)].restrict {0}) ∧
      (∑' k : ℤ, ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin m))),
          ENNReal.ofReal
            ((∫ y in ({0} : Set (EuclideanSpace ℝ (Fin m))),
              dyadicScaledKernel 0 ψ k (x - y) * (1 : ℝ) ∂μH[(0 : ℕ)]) ^ 2)
            ∂μH[(0 : ℕ)]) = ⊤ ∧
      (∀ C_LP : ℝ, 0 < C_LP →
        ¬ (∑' k : ℤ, ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin m))),
            ENNReal.ofReal
              ((∫ y in ({0} : Set (EuclideanSpace ℝ (Fin m))),
                dyadicScaledKernel 0 ψ k (x - y) * (1 : ℝ) ∂μH[(0 : ℕ)]) ^ 2) ∂μH[(0 : ℕ)]) ≤
          ENNReal.ofReal C_LP *
            ∫⁻ y in ({0} : Set (EuclideanSpace ℝ (Fin m))),
              ENNReal.ofReal (((fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) y) ^ 2)
                ∂μH[(0 : ℕ)]) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦ b x + b (-x)
  have hb_smooth : ContDiff ℝ ∞ (fun x ↦ b x) := b.contDiff
  have hψ_smooth : ContDiff ℝ ∞ ψ := hb_smooth.add (hb_smooth.comp contDiff_neg)
  have hb_neg_cpt : HasCompactSupport (fun x ↦ b (-x)) := by
    simpa [Function.comp_def] using b.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
  have hψ_cpt : HasCompactSupport ψ := b.hasCompactSupport.add hb_neg_cpt
  have hψ_even : ∀ x, ψ (-x) = ψ x := fun x ↦ by dsimp [ψ]; rw [neg_neg, add_comm]
  have hψ_zero : ψ 0 = 2 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [b]))
    dsimp [ψ]
    rw [neg_zero, hb0]
    norm_num
  have hμ0 : (μH[((0 : ℕ) : ℝ)] : Measure (EuclideanSpace ℝ (Fin m))).restrict {0} =
      Measure.dirac 0 := by
    have h0 := hausdorffMeasure_zero_restrict_finset ({0} : Finset (EuclideanSpace ℝ (Fin m)))
    simpa only [Finset.coe_singleton, Finset.sum_singleton] using h0
  have hterm (k : ℤ) :
      ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin m))),
        ENNReal.ofReal
          ((∫ y in ({0} : Set (EuclideanSpace ℝ (Fin m))),
            dyadicScaledKernel 0 ψ k (x - y) * (1 : ℝ) ∂μH[(0 : ℕ)]) ^ 2) ∂μH[(0 : ℕ)] =
        ENNReal.ofReal 4 := by
    rw [hμ0, lintegral_dirac]
    simp only [integral_dirac, sub_self, dyadicScaledKernel_zero_dim, smul_zero, hψ_zero, mul_one]
    norm_num
  have hsum_top :
      (∑' k : ℤ, ∫⁻ x in ({0} : Set (EuclideanSpace ℝ (Fin m))),
        ENNReal.ofReal
          ((∫ y in ({0} : Set (EuclideanSpace ℝ (Fin m))),
            dyadicScaledKernel 0 ψ k (x - y) * (1 : ℝ) ∂μH[(0 : ℕ)]) ^ 2) ∂μH[(0 : ℕ)]) = ⊤ := by
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by positivity)
  have hRHS : ∫⁻ y in ({0} : Set (EuclideanSpace ℝ (Fin m))),
      ENNReal.ofReal (((fun _ : EuclideanSpace ℝ (Fin m) ↦ (1 : ℝ)) y) ^ 2) ∂μH[(0 : ℕ)] = 1 := by
    rw [hμ0, lintegral_dirac]
    norm_num
  refine ⟨ψ, hψ_smooth, hψ_cpt, hψ_even, by linarith,
    (isADRegularSetWith_zero_singleton 0).isUniformlyRectifiableSetWith_zero,
    by rw [hμ0]; exact memLp_const (1 : ℝ), hsum_top, fun C_LP _ hle ↦ ?_⟩
  rw [hsum_top, hRHS, mul_one, top_le_iff] at hle
  exact ENNReal.ofReal_ne_top hle

/-- **Hypothesis-sharpness counterexample (necessity of Ahlfors–David regularity for the
Littlewood–Paley converse).** For every $m \in \mathbb{N}$ and $d \ge 1$, the compact nonempty set
`MeasureTheory.harmonicPointStack` $m \subseteq \mathbb{R}^{m+1}$ satisfies the $d$-dimensional
discrete Littlewood–Paley bound (because $\mathcal{H}^d$ vanishes on countable sets) yet fails both
$d$-ADR and uniform $d$-rectifiability. -/
theorem harmonicPointStack_satisfiesDiscreteLittlewoodPaleyBound_not_ur (m : ℕ) {d : ℕ}
    (hd : 1 ≤ d) :
    IsCompact (harmonicPointStack m) ∧ IsClosed (harmonicPointStack m) ∧
      (harmonicPointStack m).Nonempty ∧
      SatisfiesDiscreteLittlewoodPaleyBound d (harmonicPointStack m) ∧
      ¬ IsADRegularSet d (harmonicPointStack m) ∧
      ¬ IsUniformlyRectifiableSet d (harmonicPointStack m) := by
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin (m + 1)))
    (Nat.cast_pos.mpr hd)
  have hrest : (μH[d] : Measure (EuclideanSpace ℝ (Fin (m + 1)))).restrict
      (harmonicPointStack m) = 0 :=
    Measure.restrict_eq_zero.mpr ((countable_harmonicPointStack m).measure_zero _)
  refine ⟨isCompact_harmonicPointStack m, isClosed_harmonicPointStack m,
    nonempty_harmonicPointStack m, ?_, not_isADRegularSet_harmonicPointStack m d,
    not_isUniformlyRectifiableSet_harmonicPointStack m d⟩
  rw [satisfiesDiscreteLittlewoodPaleyBound_iff]
  exact ⟨nonempty_harmonicPointStack m, fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simp [hrest]⟩⟩

/-- **Base case (under standard Lean axioms) (zero-density vector Riesz off-set bound).** For all
  $m,
d \in \mathbb{N}$
and every subset $E \subseteq \mathbb{R}^m$, the identically zero density $f = 0$ produces
$\mathcal{R}_{d,E}(0) \equiv 0$, which is Fréchet differentiable everywhere on $E^c$ with zero
derivative, so its weighted off-set gradient square function vanishes identically and is bounded by
$C \cdot \int_E 0^2 \, d\mathcal{H}^d$ for every $C \in \mathbb{R}$. -/
theorem riesz_offSet_bound_zero_density (m d : ℕ) (E : Set (EuclideanSpace ℝ (Fin m)))
    (C : ℝ) :
    (∀ x ∈ Eᶜ, DifferentiableAt ℝ (vectorRieszLayerPotential d E 0) x) ∧
      (∀ x ∈ Eᶜ, fderiv ℝ (vectorRieszLayerPotential d E 0) x = 0) ∧
      (∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E ^ ((2 : ℝ) - (m : ℝ) + (d : ℝ)) *
            ‖fderiv ℝ (vectorRieszLayerPotential d E 0) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C *
          ∫⁻ y in E, ENNReal.ofReal (((0 : EuclideanSpace ℝ (Fin m) → ℝ) y) ^ 2) ∂μH[d]) := by
  have hpot : vectorRieszLayerPotential d E 0 = 0 := funext (vectorRieszLayerPotential_zero E)
  rw [hpot]
  exact ⟨fun _ _ ↦ differentiableAt_const (0 : EuclideanSpace ℝ (Fin m)),
    fun _ _ ↦ fderiv_const_apply (0 : EuclideanSpace ℝ (Fin m)), by simp⟩

/-- **Base case (under standard Lean axioms) (zero-dimensional singleton vector Riesz witness).** On
$\mathbb{R}^1$,
every singleton $\{p\}$ is $(0, 1, 1, 1)$-uniformly rectifiable and satisfies the $0$-dimensional
vector Riesz off-set square-function bound. -/
theorem isUniformlyRectifiableSet_and_vectorRiesz_zero_singleton
    (p : EuclideanSpace ℝ (Fin 1)) :
    IsUniformlyRectifiableSetWith 0 1 1 1 ({p} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      SatisfiesVectorRieszSquareFunctionBound 0 ({p} : Set (EuclideanSpace ℝ (Fin 1))) :=
  ⟨(isADRegularSetWith_zero_singleton p).isUniformlyRectifiableSetWith_zero,
    (isADRegularSet_zero_singleton p).satisfiesVectorRieszSquareFunctionBound_zero⟩

/-- **Hypothesis-sharpness counterexample (necessity of Ahlfors–David regularity for the Riesz
converse).** For every $n \ge 1$, the compact nonempty set `MeasureTheory.harmonicPointStack`
$n \subseteq \mathbb{R}^{n+1}$ satisfies both the $n$-dimensional vector Riesz off-set
square-function bound and every coordinate Riesz off-set square-function bound (since
$\mathcal{H}^n$ vanishes on countable sets, forcing $\mathcal{R}_{n,E} f \equiv 0$ and
$\mathcal{S}_{n, K_{n,j}, E} f \equiv 0$) yet fails both $n$-ADR and uniform
$n$-rectifiability. -/
theorem harmonicPointStack_satisfiesVectorRiesz_not_ur {n : ℕ} (hn : 1 ≤ n) :
    IsCompact (harmonicPointStack n) ∧ IsClosed (harmonicPointStack n) ∧
      (harmonicPointStack n).Nonempty ∧
      SatisfiesVectorRieszSquareFunctionBound n (harmonicPointStack n) ∧
      (∀ j : Fin (n + 1),
        SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) (harmonicPointStack n)) ∧
      ¬ IsADRegularSet n (harmonicPointStack n) ∧
      ¬ IsUniformlyRectifiableSet n (harmonicPointStack n) := by
  have := Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin (n + 1)))
    (Nat.cast_pos.mpr hn)
  have hrest : (μH[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
      (harmonicPointStack n) = 0 :=
    Measure.restrict_eq_zero.mpr ((countable_harmonicPointStack n).measure_zero _)
  refine ⟨isCompact_harmonicPointStack n, isClosed_harmonicPointStack n,
    nonempty_harmonicPointStack n, ?_, ?_, not_isADRegularSet_harmonicPointStack n n,
    not_isUniformlyRectifiableSet_harmonicPointStack n n⟩
  · rw [satisfiesVectorRieszSquareFunctionBound_iff]
    refine ⟨nonempty_harmonicPointStack n, 1, zero_lt_one, fun f _ ↦ ?_⟩
    have hpot : vectorRieszLayerPotential n (harmonicPointStack n) f = 0 := by
      funext x
      simp [vectorRieszLayerPotential_apply, hrest]
    rw [hpot]
    exact ⟨fun _ _ ↦ differentiableAt_const (0 : EuclideanSpace ℝ (Fin (n + 1))), by simp⟩
  · intro j
    rw [satisfiesOffSetSquareFunctionBound_iff]
    refine ⟨nonempty_harmonicPointStack n, 1, zero_lt_one, fun f _ ↦ ?_⟩
    have hpot : scalarLayerPotential n (rieszCoordKernel n j) (harmonicPointStack n) f = 0 := by
      funext x
      simp [scalarLayerPotential_apply, hrest]
    rw [hpot]
    exact ⟨fun _ _ ↦ differentiableAt_const (0 : ℝ), by simp⟩

end StandardAxiomsWitnesses

/-! ### Section 2: Main David–Semmes theorems -/

section DavidSemmesTheorems

/-- **David–Semmes discrete Littlewood–Paley forward theorem (1991, 1993).** For all integers
$1 \le d \le m$, all uniform rectifiability constants $C, \theta > 0$ and $M \in (0, \infty)$, and
every smooth compactly supported odd wavelet kernel $\psi : \mathbb{R}^m \to \mathbb{R}$, there
exists $C_{\mathrm{LP}} > 0$ depending only on $(m, d, C, \theta, M, \psi)$ such that every
$(d, C, \theta, M)$-uniformly rectifiable set $E \subseteq \mathbb{R}^m$ and every
$f \in L^2(\mathcal{H}^d \llcorner_E)$ satisfy the discrete Littlewood–Paley square-function
bound.

Reference: G. David and S. Semmes, *Singular Integrals and Rectifiable Sets in $\mathbb{R}^n$:
Au-delà des graphes lipschitziens*, Astérisque 193 (1991); *Analysis of and on Uniformly
Rectifiable Sets*, Mathematical Surveys and Monographs 38, AMS (1993). -/
theorem davidSemmes_littlewoodPaley_of_ur {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) {M : ℝ≥0} (hM : 0 < (M : ℝ))
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsSmoothCompactOddKernel ψ) :
    ∃ C_LP : ℝ, 0 < C_LP ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin m))⦄, IsUniformlyRectifiableSetWith d C θ M E →
        ∀ ⦃f : EuclideanSpace ℝ (Fin m) → ℝ⦄, MemLp f 2 (μH[d].restrict E) →
          (∑' k : ℤ, ∫⁻ x in E,
            ENNReal.ofReal
              ((∫ y in E, dyadicScaledKernel d ψ k (x - y) * f y ∂μH[d]) ^ 2) ∂μH[d]) ≤
            ENNReal.ofReal C_LP * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[d] :=
  davidSemmes_littlewoodPaley_of_ur_proof hd hdm hC hθ hM hψ

/-- **David–Semmes discrete Littlewood–Paley converse theorem (1991, 1993).** For all integers
$1 \le d \le m$, every $d$-dimensional Ahlfors–David regular subset $E \subseteq \mathbb{R}^m$
satisfying the $d$-dimensional discrete David–Semmes Littlewood–Paley bound is uniformly
$d$-rectifiable.

Reference: G. David and S. Semmes, *Singular Integrals and Rectifiable Sets in $\mathbb{R}^n$:
Au-delà des graphes lipschitziens*, Astérisque 193 (1991); *Analysis of and on Uniformly
Rectifiable Sets*, Mathematical Surveys and Monographs 38, AMS (1993). -/
theorem davidSemmes_ur_of_littlewoodPaley {m d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet d E)
    (hLP : SatisfiesDiscreteLittlewoodPaleyBound d E) :
    IsUniformlyRectifiableSet d E :=
  davidSemmes_ur_of_littlewoodPaley_proof hd hdm hE hLP

/-- **David–Semmes codimension-one Riesz layer-potential forward theorem (1991, 1993).** For every
integer $n \ge 1$ and all constants $C, \theta > 0$ and $M \in (0, \infty)$, there exists
$C_{\mathrm{Riesz}} > 0$ depending only on $(n, C, \theta, M)$ such that every
$(n, C, \theta, M)$-uniformly rectifiable subset $E \subseteq \mathbb{R}^{n+1}$ and every
$f \in L^2(\mathcal{H}^n \llcorner_E)$ satisfy the off-set vector Riesz gradient square-function
bound.

Reference: G. David and S. Semmes, *Singular Integrals and Rectifiable Sets in $\mathbb{R}^n$:
Au-delà des graphes lipschitziens*, Astérisque 193 (1991); *Analysis of and on Uniformly
Rectifiable Sets*, Mathematical Surveys and Monographs 38, AMS (1993). -/
theorem davidSemmes_riesz_of_ur {n : ℕ} (hn : 1 ≤ n)
    {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ) {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ C_Riesz : ℝ, 0 < C_Riesz ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsUniformlyRectifiableSetWith n C θ M E →
        ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal (Metric.infDist x E *
                ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  obtain ⟨ε', M', hε', hM', hbp⟩ := quantitative_corona_bp2lg hn hC hθ hM
  obtain ⟨C_Riesz, hC_Riesz, hbound⟩ :=
    exists_lintegral_vectorRiesz_le_of_hasIteratedBPLGWith n hn 2 hC hε' hM'
  exact ⟨C_Riesz, hC_Riesz, fun E hE f hf ↦ hbound (hbp hE) hf⟩

/-- **David–Semmes codimension-one Riesz layer-potential converse theorem (1991, 1993).** For every
integer $n \ge 1$ and all constants $C, C_{\mathrm{Riesz}} > 0$, there exist $\theta' > 0$ and
$M' \in (0, \infty)$ depending only on $(n, C, C_{\mathrm{Riesz}})$ such that every $(n, C)$-ADR
subset $E \subseteq \mathbb{R}^{n+1}$ satisfying the off-set vector Riesz gradient square-function
bound with constant $C_{\mathrm{Riesz}}$ is $(n, C, \theta', M')$-uniformly rectifiable.

Reference: G. David and S. Semmes, *Singular Integrals and Rectifiable Sets in $\mathbb{R}^n$:
Au-delà des graphes lipschitziens*, Astérisque 193 (1991); *Analysis of and on Uniformly
Rectifiable Sets*, Mathematical Surveys and Monographs 38, AMS (1993). -/
theorem davidSemmes_ur_of_riesz {n : ℕ} (hn : 1 ≤ n)
    {C C_Riesz : ℝ} (hC : 0 < C) (hC_Riesz : 0 < C_Riesz) :
    ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        (∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal (Metric.infDist x E *
                ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) →
        IsUniformlyRectifiableSetWith n C θ' M' E :=
  davidSemmes_ur_of_riesz_proof hn hC hC_Riesz

end DavidSemmesTheorems

/-! ### Section 3: Unconditional consequences -/

section DavidSemmesCorollaries

/-- Unrestricted all-$(m, d)$ forward bound: every uniformly $d$-rectifiable $E \subseteq
\mathbb{R}^m$ satisfies `MeasureTheory.SatisfiesDiscreteLittlewoodPaleyBound d E`. -/
theorem IsUniformlyRectifiableSet.toSatisfiesDiscreteLittlewoodPaleyBound {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsUniformlyRectifiableSet d E) :
    SatisfiesDiscreteLittlewoodPaleyBound d E := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hE.isADRegularSet.satisfiesDiscreteLittlewoodPaleyBound_zero
  · rcases lt_or_ge m d with hmd | hdm
    · exact (not_isUniformlyRectifiableSet_of_ambient_lt hmd E hE).elim
    · obtain ⟨C, θ, M, hUR⟩ := isUniformlyRectifiableSet_iff.mp hE
      rw [satisfiesDiscreteLittlewoodPaleyBound_iff]
      refine ⟨hUR.isADRegularSetWith.nonempty, fun ψ hψ ↦ ?_⟩
      obtain ⟨C_LP, hC_LP, hb⟩ := davidSemmes_littlewoodPaley_of_ur hd hdm
        hUR.isADRegularSetWith.pos_constant hUR.theta_pos hUR.lip_pos hψ
      exact ⟨C_LP, hC_LP, fun f hf ↦ hb hUR hf⟩

/-- Unrestricted all-$(m, d)$ converse upgrade: every $d$-ADR $E \subseteq \mathbb{R}^m$
satisfying the $d$-dimensional discrete Littlewood–Paley bound is uniformly $d$-rectifiable. -/
theorem IsADRegularSet.isUniformlyRectifiableSet_of_discreteLittlewoodPaley {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet d E)
    (hLP : SatisfiesDiscreteLittlewoodPaleyBound d E) :
    IsUniformlyRectifiableSet d E := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact isUniformlyRectifiableSet_zero_iff_isADRegularSet.mpr hE
  · rcases lt_or_ge m d with hmd | hdm
    · exact (not_isADRegularSet_of_ambient_lt hmd E hE).elim
    · exact davidSemmes_ur_of_littlewoodPaley hd hdm hE hLP

/-- Unrestricted all-$(m, d)$ characterization: a $d$-ADR set $E \subseteq \mathbb{R}^m$ is
uniformly $d$-rectifiable iff it satisfies the $d$-dimensional discrete Littlewood–Paley bound. -/
theorem IsADRegularSet.isUniformlyRectifiableSet_iff_discreteLittlewoodPaley {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet d E) :
    IsUniformlyRectifiableSet d E ↔ SatisfiesDiscreteLittlewoodPaleyBound d E :=
  ⟨fun hUR ↦ hUR.toSatisfiesDiscreteLittlewoodPaleyBound,
    fun hLP ↦ hE.isUniformlyRectifiableSet_of_discreteLittlewoodPaley hLP⟩

/-- Qualitative upgrade: for all $m, d \in \mathbb{N}$, every $d$-ADR $E \subseteq \mathbb{R}^m$
satisfying the $d$-dimensional discrete Littlewood–Paley bound is countably $d$-rectifiable. -/
theorem IsADRegularSet.countablyRectifiable_of_discreteLittlewoodPaley {m d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : IsADRegularSet d E)
    (hLP : SatisfiesDiscreteLittlewoodPaleyBound d E) :
    TauCeti.CountablyRectifiable d E :=
  (hE.isUniformlyRectifiableSet_of_discreteLittlewoodPaley hLP).countablyRectifiable

/-- All-$n$ quantitative vector Riesz bound: for every $n \in \mathbb{N}$ and $C, \theta, M > 0$,
some $C_{\mathrm{Riesz}} > 0$ bounds the off-set vector Riesz square function on all
$(n, C, \theta, M)$-UR sets $E \subseteq \mathbb{R}^{n+1}$. -/
theorem exists_rieszSquareFunction_const (n : ℕ) {C θ : ℝ} (hC : 0 < C) (hθ : 0 < θ)
    {M : ℝ≥0} (hM : 0 < (M : ℝ)) :
    ∃ C_Riesz : ℝ, 0 < C_Riesz ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsUniformlyRectifiableSetWith n C θ M E →
        ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal (Metric.infDist x E *
                ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n] := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact PaperLib.MeasureTheory.davidSemmesRiesz_zero.1 hC hθ hM
  · exact davidSemmes_riesz_of_ur hn hC hθ hM

/-- All-$n$ quantitative Riesz converse: for every $n \in \mathbb{N}$ and $C, C_{\mathrm{Riesz}} >
0$, some $\theta', M' > 0$ upgrade every $(n, C)$-ADR set $E \subseteq \mathbb{R}^{n+1}$ with
vector Riesz bound $C_{\mathrm{Riesz}}$ to $(n, C, \theta', M')$-UR. -/
theorem exists_ur_of_rieszSquareFunction (n : ℕ) {C C_Riesz : ℝ} (hC : 0 < C)
    (hC_Riesz : 0 < C_Riesz) :
    ∃ (θ' : ℝ) (M' : ℝ≥0), 0 < θ' ∧ 0 < (M' : ℝ) ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        (∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄, MemLp f 2 (μH[n].restrict E) →
          ∫⁻ x in Eᶜ,
              ENNReal.ofReal (Metric.infDist x E *
                ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
            ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n]) →
        IsUniformlyRectifiableSetWith n C θ' M' E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact PaperLib.MeasureTheory.davidSemmesRiesz_zero.2 hC hC_Riesz
  · exact davidSemmes_ur_of_riesz hn hC hC_Riesz

/-- All-$n$ forward vector Riesz bound: every uniformly $n$-rectifiable $E \subseteq
\mathbb{R}^{n+1}$ satisfies `MeasureTheory.SatisfiesVectorRieszSquareFunctionBound n E`. -/
theorem IsUniformlyRectifiableSet.toSatisfiesVectorRieszSquareFunctionBound {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsUniformlyRectifiableSet n E) :
    SatisfiesVectorRieszSquareFunctionBound n E := by
  rw [hE.isADRegularSet.satisfiesVectorRieszSquareFunctionBound_iff]
  obtain ⟨C, θ, M, hUR⟩ := isUniformlyRectifiableSet_iff.mp hE
  obtain ⟨C_Riesz, hC_Riesz, hb⟩ := exists_rieszSquareFunction_const n
    hUR.isADRegularSetWith.pos_constant hUR.theta_pos hUR.lip_pos
  exact ⟨C_Riesz, hC_Riesz, fun f hf ↦ hb hUR hf⟩

/-- All-$n$ forward coordinate Riesz bound: every uniformly $n$-rectifiable $E \subseteq
\mathbb{R}^{n+1}$ satisfies the off-set bound for each coordinate kernel $K_{n, j}$. -/
theorem IsUniformlyRectifiableSet.toSatisfiesOffSetSquareFunctionBound_rieszCoordKernel {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsUniformlyRectifiableSet n E)
    (j : Fin (n + 1)) :
    SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E :=
  (hE.isADRegularSet.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord.mp
    hE.toSatisfiesVectorRieszSquareFunctionBound) j

/-- All-$n$ converse Riesz upgrade: every $n$-ADR $E \subseteq \mathbb{R}^{n+1}$ satisfying the
$n$-dimensional vector Riesz off-set square-function bound is uniformly $n$-rectifiable. -/
theorem IsADRegularSet.isUniformlyRectifiableSet_of_vectorRiesz {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E)
    (hR : SatisfiesVectorRieszSquareFunctionBound n E) :
    IsUniformlyRectifiableSet n E := by
  obtain ⟨C, hCE⟩ := isADRegularSet_iff.mp hE
  obtain ⟨C_Riesz, hC_Riesz, hb⟩ := hE.satisfiesVectorRieszSquareFunctionBound_iff.mp hR
  obtain ⟨θ', M', -, -, hup⟩ := exists_ur_of_rieszSquareFunction n hCE.pos_constant hC_Riesz
  exact isUniformlyRectifiableSet_iff.mpr ⟨C, θ', M', hup hCE hb⟩

/-- All-$n$ vector Riesz characterization: an $n$-ADR set $E \subseteq \mathbb{R}^{n+1}$ is
uniformly $n$-rectifiable iff it satisfies the vector Riesz off-set square-function bound. -/
theorem IsADRegularSet.isUniformlyRectifiableSet_iff_vectorRieszSquareFunction {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E) :
    IsUniformlyRectifiableSet n E ↔ SatisfiesVectorRieszSquareFunctionBound n E :=
  ⟨fun hUR ↦ hUR.toSatisfiesVectorRieszSquareFunctionBound,
    fun hR ↦ hE.isUniformlyRectifiableSet_of_vectorRiesz hR⟩

/-- All-$n$ coordinate Riesz characterization: an $n$-ADR set $E \subseteq \mathbb{R}^{n+1}$ is
uniformly $n$-rectifiable iff $(E, K_{n, j})$ satisfies the off-set bound for every $j$. -/
theorem IsADRegularSet.isUniformlyRectifiableSet_iff_forall_coordRiesz {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E) :
    IsUniformlyRectifiableSet n E ↔
      ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E :=
  hE.isUniformlyRectifiableSet_iff_vectorRieszSquareFunction.trans
    hE.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord

/-- Qualitative upgrade: for every $n \in \mathbb{N}$, every $n$-ADR $E \subseteq \mathbb{R}^{n+1}$
satisfying the vector Riesz off-set square-function bound is countably $n$-rectifiable. -/
theorem IsADRegularSet.countablyRectifiable_of_vectorRiesz {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E)
    (hR : SatisfiesVectorRieszSquareFunctionBound n E) :
    TauCeti.CountablyRectifiable n E :=
  (hE.isUniformlyRectifiableSet_of_vectorRiesz hR).countablyRectifiable

/-- Qualitative upgrade: for every $n \in \mathbb{N}$, every $n$-ADR $E \subseteq \mathbb{R}^{n+1}$
satisfying the off-set bound for all coordinate Riesz kernels is countably $n$-rectifiable. -/
theorem IsADRegularSet.countablyRectifiable_of_forall_coordRiesz {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSet n E)
    (hR : ∀ j : Fin (n + 1), SatisfiesOffSetSquareFunctionBound n (rieszCoordKernel n j) E) :
    TauCeti.CountablyRectifiable n E :=
  (hE.isUniformlyRectifiableSet_of_vectorRiesz
    (hE.satisfiesVectorRieszSquareFunctionBound_iff_forall_coord.mpr hR)).countablyRectifiable

end DavidSemmesCorollaries

end MeasureTheory
