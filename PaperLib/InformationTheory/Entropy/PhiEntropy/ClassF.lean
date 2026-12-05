module

public import PaperLib.InformationTheory.Entropy.PhiEntropy.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convexity Class $\mathscr{F}$ and Equivalent Bregman Characterizations

This module develops the scalar $\Phi$-entropy convexity class $\mathscr{F}$ of Chafaï and
Boucheron–Lugosi–Massart on $[0, \infty)$ under standard Lean axioms:
1. `PhiEntropyClassF`, projections, strict convexity (`PhiEntropyClassF.strictConvexOn`,
   `PhiEntropyClassF.isStrictConvexAtOne`), and scalar Bregman divergence `bregmanDiv`.
2. Six-way equivalence `phiEntropyClassF_tfae` and bridge equivalences
   `phiEntropyClassF_iff_convexOn_interp`, `phiEntropyClassF_iff_convexOn_bregman`,
   `phiEntropyClassF_iff_convexOn_symmBregman`, `phiEntropyClassF_iff_convexOn_deriv2_mul_sq`,
   and `phiEntropyClassF_iff_deriv2_pos_and_fourth_deriv`.
3. Canonical members (`mulLog_mem_phiEntropyClassF`, `rpow_div_mem_phiEntropyClassF`,
   `sq_div_two_mem_phiEntropyClassF`) and affine non-members (`id_not_mem_phiEntropyClassF`,
   `const_not_mem_phiEntropyClassF`).

## Main definitions

- `PaperLib.InformationTheory.PhiEntropyClassF`: Chafaï's convexity class $\mathscr{F}$ of smooth
  strictly convex generators with concave $1 / \Phi''$.
- `PaperLib.InformationTheory.bregmanDiv`: scalar Bregman divergence
  $B_\Phi(s, t) = \Phi(s) - \Phi(t) - \Phi'(t)(s - t)$.

## Main results

- `PaperLib.InformationTheory.PhiEntropyClassF.continuousOn`,
  `PaperLib.InformationTheory.PhiEntropyClassF.convexOn`,
  `PaperLib.InformationTheory.PhiEntropyClassF.contDiffOn`,
  `PaperLib.InformationTheory.PhiEntropyClassF.not_affine`,
  `PaperLib.InformationTheory.PhiEntropyClassF.deriv2_pos`,
  `PaperLib.InformationTheory.PhiEntropyClassF.concaveOn_inv_deriv2`,
  `PaperLib.InformationTheory.PhiEntropyClassF.strictConvexOn`,
  `PaperLib.InformationTheory.PhiEntropyClassF.isStrictConvexAtOne`.
- `PaperLib.InformationTheory.bregmanDiv_self`.
- `PaperLib.InformationTheory.phiEntropyClassF_tfae`,
  `PaperLib.InformationTheory.phiEntropyClassF_iff_convexOn_interp`,
  `PaperLib.InformationTheory.phiEntropyClassF_iff_convexOn_bregman`,
  `PaperLib.InformationTheory.phiEntropyClassF_iff_convexOn_symmBregman`,
  `PaperLib.InformationTheory.phiEntropyClassF_iff_convexOn_deriv2_mul_sq`,
  `PaperLib.InformationTheory.phiEntropyClassF_iff_deriv2_pos_and_fourth_deriv`,
  `PaperLib.InformationTheory.PhiEntropyClassF.convexOn_interp`,
  `PaperLib.InformationTheory.PhiEntropyClassF.convexOn_bregmanDiv`,
  `PaperLib.InformationTheory.PhiEntropyClassF.convexOn_symmBregman`,
  `PaperLib.InformationTheory.PhiEntropyClassF.convexOn_deriv2_mul_sq`,
  `PaperLib.InformationTheory.PhiEntropyClassF.deriv4_mul_deriv2_ge`.
- `PaperLib.InformationTheory.mulLog_mem_phiEntropyClassF`,
  `PaperLib.InformationTheory.rpow_div_mem_phiEntropyClassF`,
  `PaperLib.InformationTheory.sq_div_two_mem_phiEntropyClassF`,
  `PaperLib.InformationTheory.id_not_mem_phiEntropyClassF`,
  `PaperLib.InformationTheory.const_not_mem_phiEntropyClassF`.

## References

- D. Chafaï, *Entropies, convexity, and functional inequalities, On $\Phi$-entropies and
  $\Phi$-Sobolev inequalities*, Kyoto J. Math. 44 (2004), no. 2, 325–363,
  DOI: 10.1215/kjm/1250283556.
- F. Bolley and I. Gentil, *$\Phi$-entropy inequalities for diffusion semigroups*, J. Math. Pures
  Appl. 93 (2010), no. 5, 449–473, DOI: 10.1016/j.matpur.2010.02.004.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, DOI: 10.1093/acprof:oso/9780199535255.001.0001.
- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Springer, 2014, DOI: 10.1007/978-3-319-00227-9.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.InformationTheory

/-! ### Class $\mathscr{F}$ and Bregman Divergence -/

section ClassFDef

/-- The convexity class $\mathscr{F}$ of scalar $\Phi$-entropy generators on $[0, \infty)$:
continuous and convex on $[0, \infty)$, $C^\infty$ on $(0, \infty)$, non-affine on $[0, \infty)$,
with $\Phi''(s) > 0$ and $s \mapsto (\Phi''(s))^{-1}$ concave on $(0, \infty)$. -/
def PhiEntropyClassF (Φ : ℝ → ℝ) : Prop :=
  ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧ ContDiffOn ℝ ⊤ Φ (Set.Ioi 0) ∧
    (¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) ∧
    (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
    ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹)

/-- Definitional unfolding of `PhiEntropyClassF`. -/
lemma phiEntropyClassF_def (Φ : ℝ → ℝ) : PhiEntropyClassF Φ ↔
    ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧ ContDiffOn ℝ ⊤ Φ (Set.Ioi 0) ∧
      (¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) ∧
      (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹) := Iff.rfl

/-- Characterization of `PhiEntropyClassF`. -/
@[grind =]
theorem phiEntropyClassF_iff (Φ : ℝ → ℝ) : PhiEntropyClassF Φ ↔
    ContinuousOn Φ (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) Φ ∧ ContDiffOn ℝ ⊤ Φ (Set.Ioi 0) ∧
      (¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) ∧
      (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹) := Iff.rfl

/-- Continuity on $[0, \infty)$ of any generator in `PhiEntropyClassF`. -/
theorem PhiEntropyClassF.continuousOn {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ContinuousOn Φ (Set.Ici 0) := hΦ.1

/-- Convexity on $[0, \infty)$ of any generator in `PhiEntropyClassF`. -/
theorem PhiEntropyClassF.convexOn {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ConvexOn ℝ (Set.Ici 0) Φ := hΦ.2.1

/-- Smoothness ($C^\infty$) on $(0, \infty)$ of any generator in `PhiEntropyClassF`. -/
theorem PhiEntropyClassF.contDiffOn {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ContDiffOn ℝ ⊤ Φ (Set.Ioi 0) := hΦ.2.2.1

/-- Non-affinity on $[0, \infty)$ of any generator in `PhiEntropyClassF`. -/
theorem PhiEntropyClassF.not_affine {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b := hΦ.2.2.2.1

/-- Strict positivity of the second derivative on $(0, \infty)$ for `PhiEntropyClassF`. -/
theorem PhiEntropyClassF.deriv2_pos {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s := hΦ.2.2.2.2.1

/-- Concavity of $s \mapsto (\Phi''(s))^{-1}$ on $(0, \infty)$ for `PhiEntropyClassF`. -/
theorem PhiEntropyClassF.concaveOn_inv_deriv2 {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹) := hΦ.2.2.2.2.2

/-- Every generator in `PhiEntropyClassF` is strictly convex on $[0, \infty)$. -/
theorem PhiEntropyClassF.strictConvexOn {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    StrictConvexOn ℝ (Set.Ici 0) Φ :=
  strictConvexOn_of_deriv2_pos (convex_Ici 0) hΦ.continuousOn
    (by simpa [Function.iterate_succ_apply'] using hΦ.deriv2_pos)

/-- Every generator in `PhiEntropyClassF` is strictly convex at $1$ (`IsStrictConvexAtOne`). -/
theorem PhiEntropyClassF.isStrictConvexAtOne {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    IsStrictConvexAtOne Φ :=
  isStrictConvexAtOne_of_strictConvexOn hΦ.strictConvexOn

/-- Scalar Bregman divergence $B_\Phi(s, t) = \Phi(s) - \Phi(t) - \Phi'(t)(s - t)$. -/
def bregmanDiv (Φ : ℝ → ℝ) (s t : ℝ) : ℝ := Φ s - Φ t - deriv Φ t * (s - t)

/-- Definitional unfolding of `bregmanDiv`. -/
lemma bregmanDiv_def (Φ : ℝ → ℝ) (s t : ℝ) :
    bregmanDiv Φ s t = Φ s - Φ t - deriv Φ t * (s - t) := by
  rfl

/-- Self-Bregman divergence `bregmanDiv Φ s s` vanishes identically. -/
@[simp, grind =]
theorem bregmanDiv_self (Φ : ℝ → ℝ) (s : ℝ) : bregmanDiv Φ s s = 0 := by simp [bregmanDiv_def]

end ClassFDef

/-! ### Six-Way Equivalence for Class $\mathscr{F}$ -/

section ClassFTFAE

private lemma contDiffAt_iter_deriv {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) (k : ℕ) : ContDiffAt ℝ ⊤ (deriv^[k] Φ) s := by
  induction k generalizing s with
  | zero => exact hsmooth.contDiffAt (isOpen_Ioi.mem_nhds hs)
  | succ m ih =>
    have hcd : ContDiffOn ℝ ⊤ (deriv^[m] Φ) (Set.Ioi 0) := fun x hx ↦ (ih hx).contDiffWithinAt
    rw [Function.iterate_succ_apply']
    exact (ContDiffOn.deriv_of_isOpen hcd isOpen_Ioi le_top).contDiffAt (isOpen_Ioi.mem_nhds hs)

private lemma differentiableAt_iter_deriv {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) (k : ℕ) : DifferentiableAt ℝ (deriv^[k] Φ) s :=
  (contDiffAt_iter_deriv hsmooth hs k).differentiableAt (by simp)

private lemma intervalIntegrable_bregman {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    {s t : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) (ht : t ∈ Set.Ioi (0 : ℝ)) : IntervalIntegrable
      (fun u ↦ (1 - u) * deriv (deriv Φ) (t + u * (s - t)) * (s - t) ^ 2) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le zero_le_one]
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, t + u * (s - t) ∈ Set.Ioi (0 : ℝ) := fun u hu ↦ by
    rw [show t + u * (s - t) = (1 - u) * t + u * s by ring]
    exact convex_Ioi 0 ht hs (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  have hcont_d2 : ContinuousOn (fun u ↦ deriv (deriv Φ) (t + u * (s - t))) (Set.Icc 0 1) :=
    fun u hu ↦
      ((contDiffAt_iter_deriv hsmooth (hγ_mem u hu) 2).continuousAt.comp_of_eq
        (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        rfl).continuousWithinAt
  exact ((continuousOn_const.sub continuousOn_id).mul hcont_d2).mul continuousOn_const

private lemma bregmanDiv_eq_integral {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    {s t : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) (ht : t ∈ Set.Ioi (0 : ℝ)) : bregmanDiv Φ s t =
      ∫ u in (0 : ℝ)..1, (1 - u) * deriv (deriv Φ) (t + u * (s - t)) * (s - t) ^ 2 := by
  let γ : ℝ → ℝ := fun u ↦ t + u * (s - t)
  have hγ_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, γ u ∈ Set.Ioi (0 : ℝ) := fun u hu ↦ by
    rw [show γ u = (1 - u) * t + u * s by dsimp [γ]; ring]
    exact convex_Ioi 0 ht hs (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  let F : ℝ → ℝ := fun u ↦ Φ (γ u) + (1 - u) * deriv Φ (γ u) * (s - t)
  have hF_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F ((1 - u) * deriv (deriv Φ) (γ u) * (s - t) ^ 2) u := fun u hu ↦ by
    have hdγ : HasDerivAt γ (s - t) u := by
      simpa [γ] using (hasDerivAt_id u).mul_const (s - t) |>.const_add t
    have hd0 : HasDerivAt Φ (deriv Φ (γ u)) (γ u) := by
      simpa using (differentiableAt_iter_deriv hsmooth (hγ_mem u hu) 0).hasDerivAt
    have hd1 : HasDerivAt (deriv Φ) (deriv (deriv Φ) (γ u)) (γ u) := by
      simpa using (differentiableAt_iter_deriv hsmooth (hγ_mem u hu) 1).hasDerivAt
    have hd1u : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub 1
    have hprod : HasDerivAt (fun x : ℝ ↦ (1 - x) * deriv Φ (γ x))
        ((-1) * deriv Φ (γ u) + (1 - u) * (deriv (deriv Φ) (γ u) * (s - t))) u :=
      hd1u.mul (hd1.comp u hdγ)
    have hsum : HasDerivAt F
        (deriv Φ (γ u) * (s - t) +
          ((-1) * deriv Φ (γ u) + (1 - u) * (deriv (deriv Φ) (γ u) * (s - t))) * (s - t)) u :=
      (hd0.comp u hdγ).add (hprod.mul_const (s - t))
    exact hsum.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hF_deriv u (by simpa [Set.uIcc_of_le zero_le_one] using hu))
    (intervalIntegrable_bregman hsmooth hs ht)]
  simp [F, γ, bregmanDiv_def]; ring

private lemma tfae_one_to_two {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (h1 : ∀ p ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ p * Φ q.1 + (1 - p) * Φ q.2 - Φ (p * q.1 + (1 - p) * q.2))) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ Φ q.1 - Φ q.2 - deriv Φ q.2 * (q.1 - q.2)) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  let D : ℝ × ℝ → ℝ := fun q ↦ Φ q.1 - Φ q.2 - deriv Φ q.2 * (q.1 - q.2)
  let I : ℝ → ℝ × ℝ → ℝ := fun p q ↦ p * Φ q.1 + (1 - p) * Φ q.2 - Φ (p * q.1 + (1 - p) * q.2)
  have hlim : ∀ q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      Tendsto (fun p : ℝ ↦ I p q / p) (𝓝[>] 0) (𝓝 (D q)) := fun q hq ↦ by
    have hdΦ : HasDerivAt Φ (deriv Φ q.2) (q.2 + 0 * (q.1 - q.2)) := by
      simpa using (differentiableAt_iter_deriv hsmooth hq.2 0).hasDerivAt
    have hdγ : HasDerivAt (fun p : ℝ ↦ q.2 + p * (q.1 - q.2)) (q.1 - q.2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (q.1 - q.2) |>.const_add q.2
    have hslope : Tendsto (fun p : ℝ ↦ (Φ (q.2 + p * (q.1 - q.2)) - Φ q.2) / p)
        (𝓝[≠] 0) (𝓝 (deriv Φ q.2 * (q.1 - q.2))) :=
      (hasDerivAt_iff_tendsto_slope.1 (hdΦ.comp 0 hdγ)).congr fun p ↦ by simp [slope_def_field]
    have heq : (fun p : ℝ ↦ I p q / p) =ᶠ[𝓝[>] 0]
        fun p : ℝ ↦ Φ q.1 - Φ q.2 - (Φ (q.2 + p * (q.1 - q.2)) - Φ q.2) / p := by
      filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      have hp0 : p ≠ 0 := hp.ne'; dsimp [I]
      rw [show p * q.1 + (1 - p) * q.2 = q.2 + p * (q.1 - q.2) by ring]; field_simp; ring
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
    exact Tendsto.congr' heq.symm
      (by simpa [D] using tendsto_const_nhds.sub (hslope.mono_left hsub))
  have hineq : ∀ᶠ p : ℝ in 𝓝[>] 0,
      I p (a • q₁ + b • q₂) / p ≤ a * (I p q₁ / p) + b * (I p q₂ / p) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    simpa only [smul_eq_mul, add_div, mul_div_assoc] using
      div_le_div_of_nonneg_right ((h1 p ⟨hp.1.le, hp.2.le⟩).2 hq₁ hq₂ ha hb hab) hp.1.le
  exact le_of_tendsto_of_tendsto (hlim _ (((convex_Ioi 0).prod (convex_Ioi 0)) hq₁ hq₂ ha hb hab))
    (((hlim q₁ hq₁).const_mul a).add ((hlim q₂ hq₂).const_mul b)) hineq

private lemma tfae_two_to_three {Φ : ℝ → ℝ} (h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ Φ q.1 - Φ q.2 - deriv Φ q.2 * (q.1 - q.2))) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ (deriv Φ q.1 - deriv Φ q.2) * (q.1 - q.2)) := by
  let swapLM : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ)
  have hswap := (h2.comp_linearMap swapLM).subset (fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ⟨ht, hs⟩)
    ((convex_Ioi 0).prod (convex_Ioi 0))
  refine (h2.add hswap).congr fun ⟨s, t⟩ _ ↦ ?_; simp [swapLM]; ring

private lemma tfae_three_to_four {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (h3 : ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ (deriv Φ q.1 - deriv Φ q.2) * (q.1 - q.2))) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (fun q : ℝ × ℝ ↦ deriv (deriv Φ) q.1 * q.2 ^ 2) := by
  refine ⟨(convex_Ioi 0).prod convex_univ, fun ⟨s₁, v₁⟩ hq₁ ⟨s₂, v₂⟩ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true] at hq₁ hq₂
  let F : ℝ × ℝ → ℝ := fun q ↦ (deriv Φ q.1 - deriv Φ q.2) * (q.1 - q.2)
  have hlim : ∀ s₀ > (0 : ℝ), ∀ v₀ : ℝ, Tendsto (fun ε : ℝ ↦ F (s₀ + ε * v₀, s₀) / ε ^ 2)
        (𝓝[>] 0) (𝓝 (deriv (deriv Φ) s₀ * v₀ ^ 2)) := fun s₀ hs₀ v₀ ↦ by
    have hd1 : HasDerivAt (deriv Φ) (deriv (deriv Φ) s₀) (s₀ + 0 * v₀) := by
      simpa using (differentiableAt_iter_deriv hsmooth hs₀ 1).hasDerivAt
    have hd2 : HasDerivAt (fun ε : ℝ ↦ s₀ + ε * v₀) v₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const v₀ |>.const_add s₀
    have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne'
    have hslope : Tendsto (fun ε : ℝ ↦ (deriv Φ (s₀ + ε * v₀) - deriv Φ s₀) / ε)
        (𝓝[>] 0) (𝓝 (deriv (deriv Φ) s₀ * v₀)) :=
      ((hasDerivAt_iff_tendsto_slope.1 (hd1.comp 0 hd2)).mono_left hsub).congr fun ε ↦ by
        simp [slope_def_field]
    have heq : (fun ε : ℝ ↦ F (s₀ + ε * v₀, s₀) / ε ^ 2) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ ((deriv Φ (s₀ + ε * v₀) - deriv Φ s₀) / ε) * v₀ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hε0 : ε ≠ 0 := hε.ne'; dsimp [F]
      rw [show (s₀ + ε * v₀) - s₀ = ε * v₀ by ring]; field_simp
    refine Tendsto.congr' heq.symm ?_; simpa [sq, mul_assoc] using hslope.mul_const v₀
  have h_ev_pos : ∀ s₀ > (0 : ℝ), ∀ v₀ : ℝ,
      ∀ᶠ ε : ℝ in 𝓝[>] 0, s₀ + ε * v₀ ∈ Set.Ioi (0 : ℝ) := fun s₀ hs₀ v₀ ↦ by
    have ht : Tendsto (fun ε : ℝ ↦ s₀ + ε * v₀) (𝓝[>] 0) (𝓝 (s₀ + 0 * v₀)) :=
      tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const v₀)
    rw [zero_mul, add_zero] at ht; exact ht (isOpen_Ioi.mem_nhds hs₀)
  have hineq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      F ((a * s₁ + b * s₂) + ε * (a * v₁ + b * v₂), a * s₁ + b * s₂) / ε ^ 2 ≤
        a * (F (s₁ + ε * v₁, s₁) / ε ^ 2) + b * (F (s₂ + ε * v₂, s₂) / ε ^ 2) := by
    filter_upwards [h_ev_pos s₁ hq₁ v₁, h_ev_pos s₂ hq₂ v₂] with ε h1 h2
    have hcomb : a • (s₁ + ε * v₁, s₁) + b • (s₂ + ε * v₂, s₂) =
        ((a * s₁ + b * s₂) + ε * (a * v₁ + b * v₂), a * s₁ + b * s₂) := by
      ext <;> simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul]; ring
    have hconv := h3.2 (⟨h1, hq₁⟩ : (s₁ + ε * v₁, s₁) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (⟨h2, hq₂⟩ : (s₂ + ε * v₂, s₂) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ha hb hab
    rw [hcomb] at hconv
    simpa only [F, smul_eq_mul, add_div, mul_div_assoc] using
      div_le_div_of_nonneg_right hconv (sq_nonneg ε)
  simpa [Prod.smul_mk, smul_eq_mul] using
    le_of_tendsto_of_tendsto (hlim _ (convex_Ioi 0 hq₁ hq₂ ha hb hab) _)
      (((hlim s₁ hq₁ v₁).const_mul a).add ((hlim s₂ hq₂ v₂).const_mul b)) hineq

private lemma tfae_four_to_five {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b)
    (h4 : ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun q : ℝ × ℝ ↦ deriv (deriv Φ) q.1 * q.2 ^ 2)) :
    (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹) := by
  have hd2_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv (deriv Φ) s := fun s hs ↦ by
    have hmono := (hconv.subset Ioi_subset_Ici_self (convex_Ioi 0)).monotoneOn_deriv
      fun x hx ↦ by simpa using differentiableAt_iter_deriv hsmooth hx 0
    have hd1 : HasDerivAt (deriv Φ) (deriv (deriv Φ) s) s := by
      simpa using (differentiableAt_iter_deriv hsmooth hs 1).hasDerivAt
    have hsub : 𝓝[>] s ≤ 𝓝[≠] s := nhdsWithin_mono s fun _ (hx : s < _) ↦ hx.ne'
    exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd1).mono_left hsub)
      (eventually_nhdsWithin_of_forall fun t (ht : s < t) ↦ by
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.2 (hmono hs (lt_trans hs ht) ht.le)) (sub_pos.2 ht).le)
  have hd2_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s := fun s hs ↦ by
    refine lt_of_le_of_ne (hd2_nn s hs) (Ne.symm fun h0 ↦ ?_)
    have hcomb_zero : ∀ s₁ ∈ Set.Ioi (0 : ℝ), ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        deriv (deriv Φ) ((1 - lam) * s + lam * s₁) = 0 := fun s₁ hs₁ lam hlam ↦ by
      refine le_antisymm ?_ (hd2_nn _
        (convex_Ioi 0 hs hs₁ (sub_nonneg.2 hlam.2.le) hlam.1.le (sub_add_cancel 1 lam)))
      by_contra! hpos
      set M : ℝ := lam * deriv (deriv Φ) s₁ / deriv (deriv Φ) ((1 - lam) * s + lam * s₁)
      have hM_nn : 0 ≤ M := div_nonneg (mul_nonneg hlam.1.le (hd2_nn s₁ hs₁)) hpos.le
      set t₀ : ℝ := (Real.sqrt M + 1) / (1 - lam)
      have hineq := h4.2
        (⟨hs, Set.mem_univ _⟩ : (s, t₀) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (⟨hs₁, Set.mem_univ _⟩ : (s₁, (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (sub_nonneg.2 hlam.2.le) hlam.1.le (sub_add_cancel 1 lam)
      simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hineq
      rw [h0, zero_mul, mul_zero, zero_add, one_pow, mul_one] at hineq
      have hsq : M < ((1 - lam) * t₀ + lam) ^ 2 := by
        rw [show (1 - lam) * t₀ + lam = Real.sqrt M + 1 + lam by
          dsimp [t₀]; rw [mul_div_cancel₀ _ (sub_pos.2 hlam.2).ne']]
        exact (Real.sq_sqrt hM_nn).symm.trans_lt
          (sq_lt_sq' (by linarith [Real.sqrt_nonneg M, hlam.1]) (by linarith [hlam.1]))
      have hlt2 : lam * deriv (deriv Φ) s₁ <
          deriv (deriv Φ) ((1 - lam) * s + lam * s₁) * ((1 - lam) * t₀ + lam) ^ 2 := by
        calc lam * deriv (deriv Φ) s₁ = deriv (deriv Φ) ((1 - lam) * s + lam * s₁) * M := by
              dsimp [M]; rw [mul_div_cancel₀ _ hpos.ne']
          _ < _ := mul_lt_mul_of_pos_left hsq hpos
      linarith
    have hall_zero : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv Φ) x = 0 := fun x hx ↦ by
      rcases lt_trichotomy x s with hxs | rfl | hsx
      · have hne : 2 * s - x ≠ 0 := by linarith [hx.out]
        rw [← show (1 - (2 * (s - x)) / (2 * s - x)) * s +
            ((2 * (s - x)) / (2 * s - x)) * (x / 2) = x by field_simp [hne]; ring]
        exact hcomb_zero (x / 2) (half_pos hx) ((2 * (s - x)) / (2 * s - x))
          ⟨div_pos (by linarith) (by linarith [hx.out]),
            (div_lt_one (by linarith [hx.out])).2 (by linarith [hx.out])⟩
      · exact h0
      · rw [← show (1 - (1 / 2 : ℝ)) * s + (1 / 2 : ℝ) * (2 * x - s) = x by ring]
        exact hcomb_zero (2 * x - s) (show 0 < 2 * x - s by linarith [hs.out, hsx])
          (1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected
      (fun x hx ↦ (differentiableAt_iter_deriv hsmooth hx 1).differentiableWithinAt) hall_zero
    rw [Function.iterate_one] at ha
    have hd_sub : (Set.Ioi (0 : ℝ)).EqOn (deriv (fun x ↦ Φ x - a * x)) 0 := fun x hx ↦ by
      have h0' : HasDerivAt Φ (deriv Φ x) x := by
        simpa using (differentiableAt_iter_deriv hsmooth hx 0).hasDerivAt
      have hdsub : HasDerivAt (fun x ↦ Φ x - a * x) (deriv Φ x - a) x :=
        h0'.sub (by simpa using (hasDerivAt_id x).const_mul a)
      rw [hdsub.deriv, ha x hx, sub_self, Pi.zero_apply]
    have hdiff_sub : ∀ x ∈ Set.Ioi (0 : ℝ),
        DifferentiableWithinAt ℝ (fun x ↦ Φ x - a * x) (Set.Ioi 0) x := fun x hx ↦
      ((differentiableAt_iter_deriv hsmooth hx 0).sub
        (differentiableAt_id.const_mul a)).differentiableWithinAt
    obtain ⟨b, hb⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected hdiff_sub hd_sub
    have hIoi_aff : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = a * x + b := fun x hx ↦ by linarith [hb x hx]
    have h0_eq : Φ 0 = a * 0 + b := tendsto_nhds_unique
      (((hcont 0 (Set.mem_Ici.2 le_rfl)).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' (eventually_nhdsWithin_of_forall hIoi_aff))
      (((continuous_const.mul continuous_id).add continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    refine hnot_aff ⟨a, b, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | hx_pos
    · exact h0_eq
    · exact hIoi_aff x hx_pos
  refine ⟨hd2_pos, convex_Ioi 0, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  have hd₁ := hd2_pos s₁ hs₁; have hd₂ := hd2_pos s₂ hs₂
  set t₁ : ℝ := (deriv (deriv Φ) s₁)⁻¹; set t₂ : ℝ := (deriv (deriv Φ) s₂)⁻¹
  have ht₁ : 0 < t₁ := inv_pos.2 hd₁; have ht₂ : 0 < t₂ := inv_pos.2 hd₂
  have hd := hd2_pos _ (convex_Ioi 0 hs₁ hs₂ ha hb hab)
  have ht : 0 < a * t₁ + b * t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using ht₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos ht₁) (mul_nonneg hb ht₂.le)
  have hineq := h4.2 (⟨hs₁, Set.mem_univ _⟩ : (s₁, t₁) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (⟨hs₂, Set.mem_univ _⟩ : (s₂, t₂) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ) ha hb hab
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hineq
  have h1 : deriv (deriv Φ) s₁ * t₁ ^ 2 = t₁ := by
    dsimp [t₁]; rw [sq, ← mul_assoc, mul_inv_cancel₀ hd₁.ne', one_mul]
  have h2 : deriv (deriv Φ) s₂ * t₂ ^ 2 = t₂ := by
    dsimp [t₂]; rw [sq, ← mul_assoc, mul_inv_cancel₀ hd₂.ne', one_mul]
  rw [h1, h2] at hineq; simp only [smul_eq_mul] at hd ⊢
  have hdiv := div_le_div_of_nonneg_right hineq (mul_pos ht hd).le
  rw [show deriv (deriv Φ) (a * s₁ + b * s₂) * (a * t₁ + b * t₂) ^ 2 /
      ((a * t₁ + b * t₂) * deriv (deriv Φ) (a * s₁ + b * s₂)) = a * t₁ + b * t₂ by
    field_simp [ht.ne', hd.ne'], show (a * t₁ + b * t₂) / ((a * t₁ + b * t₂) *
      deriv (deriv Φ) (a * s₁ + b * s₂)) = (deriv (deriv Φ) (a * s₁ + b * s₂))⁻¹ by
    field_simp [ht.ne', hd.ne']] at hdiv
  exact hdiv

private lemma tfae_five_to_four {Φ : ℝ → ℝ} (h5 : (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹)) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (fun q : ℝ × ℝ ↦ deriv (deriv Φ) q.1 * q.2 ^ 2) := by
  refine ⟨(convex_Ioi 0).prod convex_univ, fun ⟨s₁, t₁⟩ hq₁ ⟨s₂, t₂⟩ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true] at hq₁ hq₂
  set d₁ : ℝ := deriv (deriv Φ) s₁; set d₂ : ℝ := deriv (deriv Φ) s₂
  have hp1 : 0 < d₁ := h5.1 s₁ hq₁; have hp2 : 0 < d₂ := h5.1 s₂ hq₂
  have hd₁ : d₁ ≠ 0 := hp1.ne'; have hd₂ : d₂ ≠ 0 := hp2.ne'
  set d : ℝ := deriv (deriv Φ) (a * s₁ + b * s₂)
  have hd := h5.1 _ (convex_Ioi 0 hq₁ hq₂ ha hb hab); simp only [smul_eq_mul] at hd
  have hconc := h5.2.2 hq₁ hq₂ ha hb hab; simp only [smul_eq_mul] at hconc
  have hcs : (a * t₁ + b * t₂) ^ 2 ≤
      (a * d₁⁻¹ + b * d₂⁻¹) * (a * (d₁ * t₁ ^ 2) + b * (d₂ * t₂ ^ 2)) := by
    have hid : (a * d₁⁻¹ + b * d₂⁻¹) * (a * (d₁ * t₁ ^ 2) + b * (d₂ * t₂ ^ 2)) -
        (a * t₁ + b * t₂) ^ 2 = a * b * (d₁ * d₂)⁻¹ * (d₁ * t₁ - d₂ * t₂) ^ 2 := by
      field_simp; ring
    linarith [show 0 ≤ a * b * (d₁ * d₂)⁻¹ * (d₁ * t₁ - d₂ * t₂) ^ 2 by positivity]
  have hd_le : d * (a * d₁⁻¹ + b * d₂⁻¹) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hconc hd.le).trans_eq (mul_inv_cancel₀ hd.ne')
  have hquad_nn : 0 ≤ a * (d₁ * t₁ ^ 2) + b * (d₂ * t₂ ^ 2) := by positivity
  simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  calc d * (a * t₁ + b * t₂) ^ 2
      ≤ d * ((a * d₁⁻¹ + b * d₂⁻¹) * (a * (d₁ * t₁ ^ 2) + b * (d₂ * t₂ ^ 2))) :=
        mul_le_mul_of_nonneg_left hcs hd.le
    _ = (d * (a * d₁⁻¹ + b * d₂⁻¹)) * (a * (d₁ * t₁ ^ 2) + b * (d₂ * t₂ ^ 2)) := by ring
    _ ≤ 1 * (a * (d₁ * t₁ ^ 2) + b * (d₂ * t₂ ^ 2)) := mul_le_mul_of_nonneg_right hd_le hquad_nn
    _ = a * (d₁ * t₁ ^ 2) + b * (d₂ * t₂ ^ 2) := one_mul _

private lemma tfae_four_to_two {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (h4 : ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
      (fun q : ℝ × ℝ ↦ deriv (deriv Φ) q.1 * q.2 ^ 2)) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ Φ q.1 - Φ q.2 - deriv Φ q.2 * (q.1 - q.2)) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun ⟨s₁, t₁⟩ hq₁ ⟨s₂, t₂⟩ hq₂ a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_prod, Set.mem_Ioi] at hq₁ hq₂
  set s : ℝ := a * s₁ + b * s₂; set t : ℝ := a * t₁ + b * t₂
  have hs := convex_Ioi 0 hq₁.1 hq₂.1 ha hb hab; have ht := convex_Ioi 0 hq₁.2 hq₂.2 ha hb hab
  simp only [smul_eq_mul] at hs ht
  change bregmanDiv Φ s t ≤ a • bregmanDiv Φ s₁ t₁ + b • bregmanDiv Φ s₂ t₂
  rw [bregmanDiv_eq_integral hsmooth hs ht, bregmanDiv_eq_integral hsmooth hq₁.1 hq₁.2,
    bregmanDiv_eq_integral hsmooth hq₂.1 hq₂.2]; simp only [smul_eq_mul]
  have hi1 := (intervalIntegrable_bregman hsmooth hq₁.1 hq₁.2).const_mul a
  have hi2 := (intervalIntegrable_bregman hsmooth hq₂.1 hq₂.2).const_mul b
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi1 hi2]
  refine intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_bregman hsmooth hs ht) (hi1.add hi2) fun u hu ↦ ?_
  have hmem1 : t₁ + u * (s₁ - t₁) ∈ Set.Ioi (0 : ℝ) := by
    rw [show t₁ + u * (s₁ - t₁) = (1 - u) * t₁ + u * s₁ by ring]
    exact convex_Ioi 0 hq₁.2 hq₁.1 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  have hmem2 : t₂ + u * (s₂ - t₂) ∈ Set.Ioi (0 : ℝ) := by
    rw [show t₂ + u * (s₂ - t₂) = (1 - u) * t₂ + u * s₂ by ring]
    exact convex_Ioi 0 hq₂.2 hq₂.1 (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  have hcomb : a • (t₁ + u * (s₁ - t₁), s₁ - t₁) + b • (t₂ + u * (s₂ - t₂), s₂ - t₂) =
      (t + u * (s - t), s - t) := by
    ext <;> simp only [Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, s, t] <;> ring
  have hpt := h4.2
    (⟨hmem1, Set.mem_univ _⟩ : (t₁ + u * (s₁ - t₁), s₁ - t₁) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (⟨hmem2, Set.mem_univ _⟩ : (t₂ + u * (s₂ - t₂), s₂ - t₂) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    ha hb hab
  rw [hcomb] at hpt; simp only [smul_eq_mul] at hpt
  linarith [mul_le_mul_of_nonneg_left hpt (sub_nonneg.2 hu.2)]

private lemma tfae_two_to_one {Φ : ℝ → ℝ} (h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ Φ q.1 - Φ q.2 - deriv Φ q.2 * (q.1 - q.2))) :
    ∀ p ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ p * Φ q.1 + (1 - p) * Φ q.2 - Φ (p * q.1 + (1 - p) * q.2)) := by
  intro p hp
  let L₁ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun q ↦ (q.1, p * q.1 + (1 - p) * q.2)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  let L₂ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun q ↦ (q.2, p * q.1 + (1 - p) * q.2)
      map_add' := fun _ _ ↦ by ext <;> simp; ring
      map_smul' := fun _ _ ↦ by ext <;> simp; ring }
  have hS : Convex ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := (convex_Ioi 0).prod (convex_Ioi 0)
  have h1 := (h2.comp_linearMap L₁).subset (fun ⟨s, t⟩ ⟨hs, ht⟩ ↦
    ⟨hs, convex_Ioi 0 hs ht hp.1 (sub_nonneg.2 hp.2) (add_sub_cancel p 1)⟩) hS
  have h2' := (h2.comp_linearMap L₂).subset (fun ⟨s, t⟩ ⟨hs, ht⟩ ↦
    ⟨ht, convex_Ioi 0 hs ht hp.1 (sub_nonneg.2 hp.2) (add_sub_cancel p 1)⟩) hS
  refine ((h1.smul hp.1).add (h2'.smul (sub_nonneg.2 hp.2))).congr fun ⟨s, t⟩ _ ↦ ?_
  simp only [Pi.add_apply, Function.comp_apply, L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul]; ring

private lemma tfae_five_iff_six {Φ : ℝ → ℝ} (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0)) :
    ((∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹)) ↔
    ((∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
      ∀ s ∈ Set.Ioi (0 : ℝ), 2 * (deriv^[3] Φ s) ^ 2 ≤ deriv^[4] Φ s * deriv^[2] Φ s) := by
  refine and_congr_right fun hpos ↦ ?_
  let f : ℝ → ℝ := deriv (deriv Φ); let g : ℝ → ℝ := fun s ↦ (f s)⁻¹
  have hg_d1 : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt g (-(deriv f s) / (f s) ^ 2) s := fun s hs ↦
    (differentiableAt_iter_deriv hsmooth hs 2).hasDerivAt.inv (hpos s hs).ne'
  have hg_eq : ∀ s ∈ Set.Ioi (0 : ℝ), deriv g =ᶠ[𝓝 s] fun x ↦ -(deriv f x) / (f x) ^ 2 :=
    fun s hs ↦ eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun x hx ↦ (hg_d1 x hx).deriv
  have hg_d2 : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt (deriv g)
        ((2 * (deriv^[3] Φ s) ^ 2 - deriv^[4] Φ s * deriv^[2] Φ s) / (f s) ^ 3) s := fun s hs ↦ by
    have hdf1 : HasDerivAt (deriv f) (deriv (deriv f) s) s := by
      simpa [f, Function.iterate_succ_apply'] using
        (differentiableAt_iter_deriv hsmooth hs 3).hasDerivAt
    have hdf : HasDerivAt f (deriv f s) s := by
      simpa [f] using (differentiableAt_iter_deriv hsmooth hs 2).hasDerivAt
    have hf2 : HasDerivAt (fun x ↦ f x * f x) (deriv f s * f s + f s * deriv f s) s :=
      hdf.mul hdf
    simp_rw [← sq] at hf2
    have hdiv := hdf1.neg.div hf2 (pow_ne_zero 2 (hpos s hs).ne')
    simp only [Pi.neg_apply] at hdiv; have hf_ne : f s ≠ 0 := (hpos s hs).ne'
    have hval : (-deriv (deriv f) s * (f s) ^ 2 -
          -(deriv f s) * (deriv f s * f s + f s * deriv f s)) / ((f s) ^ 2) ^ 2 =
        (2 * (deriv^[3] Φ s) ^ 2 - deriv^[4] Φ s * deriv^[2] Φ s) / (f s) ^ 3 := by
      rw [show (-deriv (deriv f) s * (f s) ^ 2 -
          -(deriv f s) * (deriv f s * f s + f s * deriv f s)) / ((f s) ^ 2) ^ 2 =
        (2 * (deriv f s) ^ 2 - deriv (deriv f) s * f s) / (f s) ^ 3 by field_simp; ring]
      dsimp only [f]; simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    rw [hval] at hdiv; exact hdiv.congr_of_eventuallyEq (hg_eq s hs)
  constructor
  · intro hconc s hs
    have hmono := hconc.neg.monotoneOn_deriv fun x hx ↦ (hg_d1 x hx).differentiableAt.neg
    have hneg_d2 : HasDerivAt (deriv (-g))
        (-((2 * (deriv^[3] Φ s) ^ 2 - deriv^[4] Φ s * deriv^[2] Φ s) / (f s) ^ 3)) s := by
      rw [show deriv (-g) = fun x ↦ -deriv g x from funext fun _ ↦ deriv.neg]
      exact (hg_d2 s hs).neg
    have hsub : 𝓝[>] s ≤ 𝓝[≠] s := nhdsWithin_mono s fun _ (hx : s < _) ↦ hx.ne'
    have hnn := ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hneg_d2).mono_left hsub)
      (eventually_nhdsWithin_of_forall fun t (ht : s < t) ↦ by
        rw [slope_def_field]
        exact div_nonneg (sub_nonneg.2 (hmono hs (lt_trans hs ht) ht.le)) (sub_pos.2 ht).le)
    have hcub : 0 < (f s) ^ 3 := pow_pos (hpos s hs) 3
    have hnum := mul_nonneg hnn hcub.le
    rwa [neg_mul, div_mul_cancel₀ _ hcub.ne', neg_nonneg, sub_nonpos] at hnum
  · intro hineq
    refine concaveOn_of_deriv2_nonpos' (convex_Ioi 0)
      (fun s hs ↦ (hg_d1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hg_d2 s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [Function.iterate_succ_apply', Function.iterate_one, (hg_d2 s hs).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hineq s hs)) (pow_pos (hpos s hs) 3).le

/-- **Six-way characterization of Class $\mathscr{F}$**: under standing regularity and
non-affinity hypotheses on $\Phi : \mathbb{R} \to \mathbb{R}$, the six convexity and differential
conditions defining `PhiEntropyClassF` are mutually equivalent. -/
theorem phiEntropyClassF_tfae (Φ : ℝ → ℝ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) : List.TFAE [
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
        (fun q : ℝ × ℝ ↦ p * Φ q.1 + (1 - p) * Φ q.2 - Φ (p * q.1 + (1 - p) * q.2)),
      ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
        (fun q : ℝ × ℝ ↦ Φ q.1 - Φ q.2 - deriv Φ q.2 * (q.1 - q.2)),
      ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
        (fun q : ℝ × ℝ ↦ (deriv Φ q.1 - deriv Φ q.2) * (q.1 - q.2)),
      ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (fun q : ℝ × ℝ ↦ deriv (deriv Φ) q.1 * q.2 ^ 2),
      (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
        ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹),
      (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
        ∀ s ∈ Set.Ioi (0 : ℝ), 2 * (deriv^[3] Φ s) ^ 2 ≤ deriv^[4] Φ s * deriv^[2] Φ s ] := by
  tfae_have 1 → 2 := tfae_one_to_two hsmooth; tfae_have 2 → 3 := tfae_two_to_three
  tfae_have 3 → 4 := tfae_three_to_four hsmooth
  tfae_have 4 → 5 := tfae_four_to_five hcont hconv hsmooth hnot_aff
  tfae_have 5 → 4 := tfae_five_to_four; tfae_have 4 → 2 := tfae_four_to_two hsmooth
  tfae_have 2 → 1 := tfae_two_to_one; tfae_have 5 ↔ 6 := tfae_five_iff_six hsmooth; tfae_finish

private lemma phiEntropyClassF_of_tfae {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) {P : Prop}
    (h : ((∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun s ↦ (deriv (deriv Φ) s)⁻¹)) ↔ P) :
    PhiEntropyClassF Φ ↔ P := by
  rw [phiEntropyClassF_iff]
  exact ⟨fun x ↦ h.1 x.2.2.2.2, fun x ↦ ⟨hcont, hconv, hsmooth, hnot_aff, h.2 x⟩⟩

/-- Bridge equivalence between `PhiEntropyClassF Φ` and joint convexity of the interpolation
defect on $(0, \infty)^2$ for all $p \in [0, 1]$. -/
theorem phiEntropyClassF_iff_convexOn_interp (Φ : ℝ → ℝ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) : PhiEntropyClassF Φ ↔
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
        (fun q : ℝ × ℝ ↦ p * Φ q.1 + (1 - p) * Φ q.2 - Φ (p * q.1 + (1 - p) * q.2)) :=
  phiEntropyClassF_of_tfae hcont hconv hsmooth hnot_aff
    ((phiEntropyClassF_tfae Φ hcont hconv hsmooth hnot_aff).out 5 1)

/-- Bridge equivalence between `PhiEntropyClassF Φ` and joint convexity of the scalar Bregman
divergence `bregmanDiv Φ` on $(0, \infty)^2$. -/
theorem phiEntropyClassF_iff_convexOn_bregman (Φ : ℝ → ℝ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) : PhiEntropyClassF Φ ↔
      ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (fun q : ℝ × ℝ ↦ bregmanDiv Φ q.1 q.2) :=
  phiEntropyClassF_of_tfae hcont hconv hsmooth hnot_aff
    ((phiEntropyClassF_tfae Φ hcont hconv hsmooth hnot_aff).out 5 2)

/-- Bridge equivalence between `PhiEntropyClassF Φ` and joint convexity of the symmetrized
Bregman pairing $(s, t) \mapsto (\Phi'(s) - \Phi'(t))(s - t)$ on $(0, \infty)^2$. -/
theorem phiEntropyClassF_iff_convexOn_symmBregman (Φ : ℝ → ℝ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) : PhiEntropyClassF Φ ↔
      ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
        (fun q : ℝ × ℝ ↦ (deriv Φ q.1 - deriv Φ q.2) * (q.1 - q.2)) :=
  phiEntropyClassF_of_tfae hcont hconv hsmooth hnot_aff
    ((phiEntropyClassF_tfae Φ hcont hconv hsmooth hnot_aff).out 5 3)

/-- Bridge equivalence between `PhiEntropyClassF Φ` and joint convexity of
$(s, t) \mapsto \Phi''(s)\, t^2$ on $(0, \infty) \times \mathbb{R}$. -/
theorem phiEntropyClassF_iff_convexOn_deriv2_mul_sq (Φ : ℝ → ℝ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) : PhiEntropyClassF Φ ↔
      ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (fun q : ℝ × ℝ ↦ deriv (deriv Φ) q.1 * q.2 ^ 2) :=
  phiEntropyClassF_of_tfae hcont hconv hsmooth hnot_aff
    ((phiEntropyClassF_tfae Φ hcont hconv hsmooth hnot_aff).out 5 4)

/-- Bridge equivalence between `PhiEntropyClassF Φ` and the fourth-order differential inequality
$2(\Phi'''(s))^2 \le \Phi''''(s)\Phi''(s)$ with $\Phi''(s) > 0$ on $(0, \infty)$. -/
theorem phiEntropyClassF_iff_deriv2_pos_and_fourth_deriv (Φ : ℝ → ℝ)
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hsmooth : ContDiffOn ℝ ⊤ Φ (Set.Ioi 0))
    (hnot_aff : ¬ ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b) : PhiEntropyClassF Φ ↔
      (∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s) ∧
        ∀ s ∈ Set.Ioi (0 : ℝ), 2 * (deriv^[3] Φ s) ^ 2 ≤ deriv^[4] Φ s * deriv^[2] Φ s :=
  phiEntropyClassF_of_tfae hcont hconv hsmooth hnot_aff
    ((phiEntropyClassF_tfae Φ hcont hconv hsmooth hnot_aff).out 5 6)

/-- Joint convexity of the interpolation defect on $(0, \infty)^2$ for $\Phi \in \mathscr{F}$ and
$p \in [0, 1]$. -/
theorem PhiEntropyClassF.convexOn_interp {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ p * Φ q.1 + (1 - p) * Φ q.2 - Φ (p * q.1 + (1 - p) * q.2)) :=
  (phiEntropyClassF_iff_convexOn_interp Φ hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2.1).1 hΦ p hp

/-- Joint convexity of `bregmanDiv Φ` on $(0, \infty)^2$ for $\Phi \in \mathscr{F}$. -/
theorem PhiEntropyClassF.convexOn_bregmanDiv {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (fun q : ℝ × ℝ ↦ bregmanDiv Φ q.1 q.2) :=
  (phiEntropyClassF_iff_convexOn_bregman Φ hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2.1).1 hΦ

/-- Joint convexity of $(s, t) \mapsto (\Phi'(s) - \Phi'(t))(s - t)$ on $(0, \infty)^2$ for
$\Phi \in \mathscr{F}$. -/
theorem PhiEntropyClassF.convexOn_symmBregman {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (fun q : ℝ × ℝ ↦ (deriv Φ q.1 - deriv Φ q.2) * (q.1 - q.2)) :=
  (phiEntropyClassF_iff_convexOn_symmBregman Φ hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2.1).1 hΦ

/-- Joint convexity of $(s, t) \mapsto \Phi''(s)\, t^2$ on $(0, \infty) \times \mathbb{R}$ for
$\Phi \in \mathscr{F}$. -/
theorem PhiEntropyClassF.convexOn_deriv2_mul_sq {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) (fun q : ℝ × ℝ ↦ deriv (deriv Φ) q.1 * q.2 ^ 2) :=
  (phiEntropyClassF_iff_convexOn_deriv2_mul_sq Φ hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2.1).1 hΦ

/-- Fourth-derivative inequality $2(\Phi'''(s))^2 \le \Phi''''(s)\Phi''(s)$ on $(0, \infty)$ for
$\Phi \in \mathscr{F}$. -/
theorem PhiEntropyClassF.deriv4_mul_deriv2_ge {Φ : ℝ → ℝ} (hΦ : PhiEntropyClassF Φ)
    {s : ℝ} (hs : s ∈ Set.Ioi (0 : ℝ)) : 2 * (deriv^[3] Φ s) ^ 2 ≤ deriv^[4] Φ s * deriv^[2] Φ s :=
  ((phiEntropyClassF_iff_deriv2_pos_and_fourth_deriv
    Φ hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2.1).1 hΦ).2 s hs

end ClassFTFAE

/-! ### Canonical Members and Sharpness Counterexamples -/

section MembersAndCounterexamples

/-- The Shannon entropy generator $\Phi(t) = t \log t$ belongs to `PhiEntropyClassF`. -/
theorem mulLog_mem_phiEntropyClassF : PhiEntropyClassF (fun t : ℝ ↦ t * Real.log t) := by
  have hd2_eq : ∀ s : ℝ, deriv (deriv (fun t : ℝ ↦ t * Real.log t)) s = s⁻¹ := fun s ↦ by
    simpa [Function.iterate_succ_apply', Function.iterate_one] using Real.deriv2_mul_log s
  refine ⟨Real.continuous_mul_log.continuousOn, Real.convexOn_mul_log,
    fun _ hx ↦ (contDiffAt_id.mul (Real.contDiffAt_log.2 hx.out.ne')).contDiffWithinAt,
    ?_, fun s hs ↦ by rw [hd2_eq s]; exact inv_pos.2 hs,
    (concaveOn_id (convex_Ioi (0 : ℝ))).congr fun s _ ↦ by rw [hd2_eq s, inv_inv, id_eq]⟩
  rintro ⟨a, b, hab⟩
  have h0 := hab 0 (Set.mem_Ici.2 le_rfl); have h1 := hab 1 (Set.mem_Ici.2 zero_le_one)
  have he := hab (Real.exp 1) (Set.mem_Ici.2 (Real.exp_pos 1).le)
  simp only [Real.log_zero, mul_zero, zero_add] at h0
  simp only [Real.log_one, mul_zero, mul_one, ← h0, add_zero] at h1
  simp only [Real.log_exp, mul_one, ← h0, ← h1, zero_mul, add_zero] at he
  exact (Real.exp_pos 1).ne' he

/-- Power generators $\Phi_p(t) = t^p / p$ for $1 < p \le 2$ belong to `PhiEntropyClassF`. -/
theorem rpow_div_mem_phiEntropyClassF {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    PhiEntropyClassF (fun t : ℝ ↦ t ^ p / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hd1 : ∀ s ∈ Set.Ioi (0 : ℝ), deriv (fun t : ℝ ↦ t ^ p / p) s = s ^ (p - 1) := fun s hs ↦ by
    rw [((Real.hasDerivAt_rpow_const (Or.inl hs.out.ne')).div_const p).deriv,
      mul_div_cancel_left₀ _ hp0.ne']
  have hd2 : ∀ s ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (fun t : ℝ ↦ t ^ p / p)) s = (p - 1) * s ^ (p - 2) := fun s hs ↦ by
    have h := ((Real.hasDerivAt_rpow_const (Or.inl hs.out.ne') (p := p - 1)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds hs) hd1)).deriv
    rwa [show p - 1 - 1 = p - 2 by ring] at h
  refine ⟨((Real.continuous_rpow_const hp0.le).div_const p).continuousOn,
    (convexOn_rpow hp1.le).smul (inv_pos.2 hp0).le |>.congr (fun x _ ↦ by simp [div_eq_inv_mul]),
    fun _ hx ↦ ((Real.contDiffAt_rpow_const_of_ne hx.out.ne').div_const p).contDiffWithinAt,
    ?_, fun s hs ↦ by rw [hd2 s hs]; exact mul_pos (sub_pos.2 hp1) (Real.rpow_pos_of_pos hs _),
    ((Real.concaveOn_rpow (sub_nonneg.2 hp2) (by linarith)).subset Ioi_subset_Ici_self
      (convex_Ioi 0)).smul (inv_nonneg.2 (sub_nonneg.2 hp1.le)) |>.congr fun s hs ↦ by
        dsimp only; rw [hd2 s hs, smul_eq_mul, mul_inv, ← Real.rpow_neg hs.out.le]; ring_nf⟩
  rintro ⟨a, b, hab⟩
  have hd_eq : deriv (fun t : ℝ ↦ t ^ p / p) =ᶠ[𝓝 (1 : ℝ)] fun _ : ℝ ↦ a := by
    filter_upwards [isOpen_Ioi.mem_nhds (zero_lt_one' ℝ)] with t ht
    rw [← (by simpa using (hasDerivAt_id t).const_mul a |>.add_const b :
      HasDerivAt (fun x : ℝ ↦ a * x + b) a t).deriv]
    have hev : (fun t : ℝ ↦ t ^ p / p) =ᶠ[𝓝 t] fun x : ℝ ↦ a * x + b :=
      eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun y hy ↦ hab y (Ioi_subset_Ici_self hy)
    exact hev.deriv_eq
  have h2 : deriv (deriv (fun t : ℝ ↦ t ^ p / p)) 1 = 0 := by rw [hd_eq.deriv_eq, deriv_const]
  rw [hd2 1 (zero_lt_one' ℝ), Real.one_rpow, mul_one] at h2; linarith

/-- The quadratic generator $\Phi_2(t) = t^2 / 2$ belongs to `PhiEntropyClassF`. -/
theorem sq_div_two_mem_phiEntropyClassF : PhiEntropyClassF (fun t : ℝ ↦ t ^ 2 / 2) := by
  simpa only [← Real.rpow_two] using rpow_div_mem_phiEntropyClassF (p := 2) (by norm_num) le_rfl

/-- The identity function does not belong to `PhiEntropyClassF`. -/
theorem id_not_mem_phiEntropyClassF : ¬ PhiEntropyClassF id :=
  fun h ↦ h.not_affine ⟨1, 0, fun x _ ↦ by simp⟩

/-- Constant functions do not belong to `PhiEntropyClassF`. -/
theorem const_not_mem_phiEntropyClassF (c : ℝ) : ¬ PhiEntropyClassF (fun _ : ℝ ↦ c) :=
  fun h ↦ h.not_affine ⟨0, c, fun x _ ↦ by simp⟩

example : ∃ Φ : ℝ → ℝ, PhiEntropyClassF Φ :=
  ⟨fun t ↦ t ^ 2 / 2, sq_div_two_mem_phiEntropyClassF⟩

end MembersAndCounterexamples

end PaperLib.InformationTheory
