module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolffTheorem
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Consequences
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.RealSubalgebra
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Ring
public import PaperLib.Analysis.CoronaCauchyBeltrami.SuarezDyadic

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Complex.Conformal.Montel.Basic
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Outer-Function Reduction and Condition $(\clubsuit_2)$ Perturbation for Suárez's Theorem

This module proves two core (under standard Lean axioms) engines for Suárez's
topological-stable-rank
theorem
$\mathrm{tsr}(H^\infty_b(B(0, 1))) = 2$:

1. **Piece 2 — Outer-function reduction to inner pairs**
   (`Complex.exists_inner_mul_isUnit_norm_sub_lt`, `Complex.dense_isInvertiblePair_of_inner`):
   every $f \in H^\infty_b(B(0, 1))$ can be approximated arbitrarily closely in norm by $I \cdot u$
   with $I$ inner and $u$ invertible (by adding a small outer function $O$ with boundary modulus
   $\eta$ where $|f^*| < \eta/2$ and $\eta/4$ elsewhere, then applying Beurling inner–outer
   factorization and Hoffman's a.e.-lower-bound outer invertibility criterion). This reduces
   norm-density of invertible pairs in $H^\infty_b(B(0, 1))^2$ to approximating pairs of inner
   functions.
2. **Piece 3 — Two-pass Condition $(\clubsuit_2) \implies$ Corona approximation**
   (`Complex.HasPairSupLowerBound`, `Complex.exists_isInvertiblePair_of_hasPairSupLowerBound`):
   if $(f_1, g_1) \in H^\infty_b(B(0, 1))^2$ satisfies
   $\forall z \in B(0, 1),\ \exists w \in B(0, 1),$
   $\rho(z, w) \le r \land \delta \le \|f_1(w)\| + \|g_1(w)\|$,
   then $(f_1, g_1)$ lies in the norm-closure of invertible pairs. The proof partitions the
   relevant zero sets into finitely many Carleson-separated subsets
   (`Complex.exists_finite_partition_finset_prod_ge_of_sup_lowerBound`), inductively perturbs via
   Peter Jones Carleson interpolation (`Complex.exists_hInfty_apply_eq_of_finset_prod_ge`), lifts
   the zero-set lower bound to a pointwise lower bound via Montel's theorem and Rouché's theorem
   in two symmetric passes, and concludes with the (under standard Lean axioms) Carleson Corona
   Theorem
   (`Complex.isInvertiblePair_of_coronaPair_lowerBound`).

## Main declarations

- `Complex.exists_inner_mul_isUnit_norm_sub_lt`
- `Complex.dense_isInvertiblePair_of_inner`
- `Complex.HasPairSupLowerBound`, `Complex.hasPairSupLowerBound_iff`
- `Complex.exists_isInvertiblePair_of_hasPairSupLowerBound`
-/

@[expose] public section

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace Complex

section OuterReduction

/-- **Piece 2 (Outer-function perturbation to inner times unit)**: every
$f \in H^\infty_b(B(0, 1))$ can be approximated within any $\varepsilon > 0$ by $I \cdot u$ with
$I$ inner and $u$ a unit in $H^\infty_b(B(0, 1))$. -/
theorem exists_inner_mul_isUnit_norm_sub_lt (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ I u : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInnerElement I ∧ IsUnit u ∧ ‖I * u - f‖ < ε := by
  classical
  let η : ℝ := ε / 2
  have hη : 0 < η := by positivity
  have hη4 : 0 < η / 4 := by positivity
  have hf_aesm :
      AEStronglyMeasurable (fun t : UnitAddCircle ↦ ‖radialBoundaryValue f t‖) volume :=
    (integrable_radialBoundaryValue_hInfty f).aestronglyMeasurable.norm
  let g : UnitAddCircle → ℝ := hf_aesm.mk (fun t ↦ ‖radialBoundaryValue f t‖)
  have hg_meas : Measurable g := hf_aesm.stronglyMeasurable_mk.measurable
  have hg_ae : (fun t ↦ ‖radialBoundaryValue f t‖) =ᵐ[volume] g := hf_aesm.ae_eq_mk
  let u : UnitAddCircle → ℝ := fun t ↦
    if ‖radialBoundaryValue f t‖ < η / 2 then Real.log η else Real.log (η / 4)
  let u₀ : UnitAddCircle → ℝ := fun t ↦
    if g t < η / 2 then Real.log η else Real.log (η / 4)
  have hu₀_meas : Measurable u₀ :=
    Measurable.ite (measurableSet_lt hg_meas measurable_const) measurable_const measurable_const
  have hu_ae : u =ᵐ[volume] u₀ := hg_ae.mono fun t ht ↦ by
    dsimp only [u, u₀] at *
    rw [ht]
  have hu_aesm : AEStronglyMeasurable u volume := hu₀_meas.aestronglyMeasurable.congr hu_ae.symm
  have hu_int : Integrable u volume :=
    Integrable.of_bound hu_aesm (max ‖Real.log η‖ ‖Real.log (η / 4)‖) <|
      Eventually.of_forall fun t ↦ by
        dsimp only [u]
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
  have hu_le : ∀ᵐ t : UnitAddCircle ∂volume, u t ≤ Real.log η :=
    Eventually.of_forall fun t ↦ by
      dsimp only [u]
      split_ifs
      · exact le_rfl
      · exact Real.log_le_log hη4 (by linarith)
  obtain ⟨O, hO_norm, hO_bd, _⟩ :=
    exists_outer_norm_le_and_ae_radialBoundaryValue_eq hu_int hu_le
  rw [Real.exp_log hη] at hO_norm
  have hlow :
      ∀ᵐ t : UnitAddCircle ∂volume, η / 4 ≤ ‖radialBoundaryValue (f + O) t‖ := by
    filter_upwards [fatouRadialLimitProperty f, fatouRadialLimitProperty O, hO_bd]
      with t ⟨Lf, hLf⟩ ⟨LO, hLO⟩ hOt
    have hadd := (hLf.add hLO).radialBoundaryValue_eq
    rw [← hLf.radialBoundaryValue_eq, ← hLO.radialBoundaryValue_eq] at hadd
    rw [hadd]
    by_cases hlt : ‖radialBoundaryValue f t‖ < η / 2
    · simp only [u, hlt, ↓reduceIte, Real.exp_log hη] at hOt
      have htri := norm_sub_le (radialBoundaryValue f t + radialBoundaryValue O t)
        (radialBoundaryValue f t)
      rw [add_sub_cancel_left] at htri
      linarith
    · simp only [u, hlt, ↓reduceIte, Real.exp_log hη4] at hOt
      have htri := norm_sub_le (radialBoundaryValue f t + radialBoundaryValue O t)
        (radialBoundaryValue O t)
      rw [add_sub_cancel_right] at htri
      linarith
  have hne : f + O ≠ 0 := by
    intro h0
    rw [h0] at hlow
    have hcontra : ∀ᵐ t : UnitAddCircle ∂volume, False :=
      hlow.mono fun t ht ↦ by rw [radialBoundaryValue_zero, norm_zero] at ht; linarith
    obtain ⟨_, hF⟩ := hcontra.exists
    exact hF
  obtain ⟨I, v, hI_inner, hv_outer, hfac⟩ := exists_inner_outer_mul_eq hne
  have hv_low : ∀ᵐ t : UnitAddCircle ∂volume, η / 4 ≤ ‖radialBoundaryValue v t‖ := by
    filter_upwards [hI_inner.2, fatouRadialLimitProperty v, hlow]
      with t ⟨LI, hLI, hLI_norm⟩ ⟨Lv, hLv⟩ ht_low
    have hmul := (hLI.mul hLv).radialBoundaryValue_eq
    rw [← hfac, ← hLv.radialBoundaryValue_eq] at hmul
    rw [hmul, norm_mul, hLI_norm, one_mul] at ht_low
    exact ht_low
  have hv_unit : IsUnit v := isUnit_of_isOuterElement_of_ae_le_norm hv_outer hη4 hv_low
  refine ⟨I, v, hI_inner, hv_unit, ?_⟩
  rw [← hfac, add_sub_cancel_left]
  dsimp only [η] at hO_norm
  linarith

/-- **Reduction of `Dense {IsInvertiblePair}` to inner pairs**: if every pair of inner functions
$(I_1, I_2)$ can be approximated arbitrarily closely in norm by an invertible pair, then
invertible pairs are norm-dense in $H^\infty_b(B(0, 1)) \times H^\infty_b(B(0, 1))$. -/
theorem dense_isInvertiblePair_of_inner
    (hinner : ∀ I₁ I₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsInnerElement I₁ → IsInnerElement I₂ → ∀ ε : ℝ, 0 < ε →
        ∃ f₁ g₁ : HInftyBanachAlg (ball (0 : ℂ) 1),
          Ring.IsInvertiblePair f₁ g₁ ∧ ‖f₁ - I₁‖ < ε ∧ ‖g₁ - I₂‖ < ε) :
    Dense {p : HInftyBanachAlg (ball (0 : ℂ) 1) × HInftyBanachAlg (ball (0 : ℂ) 1) |
      Ring.IsInvertiblePair p.1 p.2} := by
  rw [Metric.dense_iff]
  rintro ⟨f, g⟩ ε hε
  obtain ⟨I₁, u₁, hI₁, hu₁, hf_approx⟩ :=
    exists_inner_mul_isUnit_norm_sub_lt f (half_pos hε)
  obtain ⟨I₂, u₂, hI₂, hu₂, hg_approx⟩ :=
    exists_inner_mul_isUnit_norm_sub_lt g (half_pos hε)
  let M : ℝ := max ‖u₁‖ ‖u₂‖ + 1
  have hM_pos : 0 < M := by
    dsimp only [M]; linarith [norm_nonneg u₁, le_max_left ‖u₁‖ ‖u₂‖]
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := by positivity
  obtain ⟨h₁, h₂, hinv, hh₁, hh₂⟩ := hinner I₁ I₂ hI₁ hI₂ δ hδ
  refine ⟨(h₁ * u₁, h₂ * u₂), ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    constructor
    · calc ‖h₁ * u₁ - f‖
          = ‖(h₁ - I₁) * u₁ + (I₁ * u₁ - f)‖ := by congr 1; ring
        _ ≤ ‖(h₁ - I₁) * u₁‖ + ‖I₁ * u₁ - f‖ := norm_add_le _ _
        _ ≤ ‖h₁ - I₁‖ * ‖u₁‖ + ‖I₁ * u₁ - f‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ δ * M + ‖I₁ * u₁ - f‖ := by
            have h1 : ‖h₁ - I₁‖ * ‖u₁‖ ≤ δ * M :=
              mul_le_mul hh₁.le (by dsimp only [M]; linarith [le_max_left ‖u₁‖ ‖u₂‖])
                (norm_nonneg _) hδ.le
            linarith
        _ < ε / 2 + ε / 2 := by
            have hδM : δ * M = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
            linarith
        _ = ε := add_halves ε
    · calc ‖h₂ * u₂ - g‖
          = ‖(h₂ - I₂) * u₂ + (I₂ * u₂ - g)‖ := by congr 1; ring
        _ ≤ ‖(h₂ - I₂) * u₂‖ + ‖I₂ * u₂ - g‖ := norm_add_le _ _
        _ ≤ ‖h₂ - I₂‖ * ‖u₂‖ + ‖I₂ * u₂ - g‖ := by
            gcongr; exact norm_mul_le _ _
        _ ≤ δ * M + ‖I₂ * u₂ - g‖ := by
            have h1 : ‖h₂ - I₂‖ * ‖u₂‖ ≤ δ * M :=
              mul_le_mul hh₂.le (by dsimp only [M]; linarith [le_max_right ‖u₁‖ ‖u₂‖])
                (norm_nonneg _) hδ.le
            linarith
        _ < ε / 2 + ε / 2 := by
            have hδM : δ * M = ε / 2 := by dsimp only [δ]; field_simp [hM_pos.ne']
            linarith
        _ = ε := add_halves ε
  · rcases hinv with ⟨a, b, hab⟩
    rcases hu₁ with ⟨v₁, rfl⟩
    rcases hu₂ with ⟨v₂, rfl⟩
    refine ⟨(v₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) * a,
      (v₂⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) * b, ?_⟩
    have hv1 : (v₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
        (v₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) = 1 := v₁.mul_inv
    have hv2 : (v₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
        (v₂⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) = 1 := v₂.mul_inv
    calc h₁ * (v₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
            ((v₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) * a) +
          h₂ * (v₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
            ((v₂⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ) * b)
        = h₁ * ((v₁ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
            (v₁⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ)) * a +
          h₂ * ((v₂ : HInftyBanachAlg (ball (0 : ℂ) 1)) *
            (v₂⁻¹ : (HInftyBanachAlg (ball (0 : ℂ) 1))ˣ)) * b := by ring
      _ = h₁ * a + h₂ * b := by rw [hv1, hv2, mul_one, mul_one]
      _ = 1 := hab

end OuterReduction

section SupLowerBoundPerturbation

/-- **Condition $(\clubsuit_2)$**: a pair $(f, g) \in H^\infty_b(B(0, 1))^2$ admits a uniform
pseudohyperbolic neighborhood supremum lower bound $\delta > 0$ at radius $r \in (0, 1)$. -/
def HasPairSupLowerBound (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) (r δ : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ 0 < δ ∧
    ∀ z : ball (0 : ℂ) 1, ∃ w : ball (0 : ℂ) 1,
      TauCeti.pseudoHyperbolicExpr z.1 w.1 ≤ r ∧ δ ≤ ‖f.1 w‖ + ‖g.1 w‖

/-- Explicit characterization of `Complex.HasPairSupLowerBound`. -/
@[simp]
theorem hasPairSupLowerBound_iff {f g : HInftyBanachAlg (ball (0 : ℂ) 1)} {r δ : ℝ} :
    HasPairSupLowerBound f g r δ ↔
      0 < r ∧ r < 1 ∧ 0 < δ ∧
        ∀ z : ball (0 : ℂ) 1, ∃ w : ball (0 : ℂ) 1,
          TauCeti.pseudoHyperbolicExpr z.1 w.1 ≤ r ∧ δ ≤ ‖f.1 w‖ + ‖g.1 w‖ := Iff.rfl

/-- Explicit uniform lower bound achieved by $K$-step Peter Jones interpolation perturbation on a
union of $K$ sets with separation constant $\delta > 0$ and perturbation budget $\eta > 0$. -/
noncomputable def perturbLowerBound : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | m + 1, δ, η =>
    let c₁ := perturbLowerBound m δ (η / 2)
    let C_J := 2 * Real.exp 2 / δ ^ 5
    let η₂ := min (η / 2) (c₁ / 2)
    let M₂ := η₂ / (2 * C_J)
    min (c₁ / 2) (M₂ / 2)

/-- Base value of `Complex.perturbLowerBound`. -/
@[simp]
theorem perturbLowerBound_zero (δ η : ℝ) : perturbLowerBound 0 δ η = 1 := rfl

/-- Recursive unfolding of `Complex.perturbLowerBound`. -/
theorem perturbLowerBound_succ (m : ℕ) (δ η : ℝ) :
    perturbLowerBound (m + 1) δ η =
      min (perturbLowerBound m δ (η / 2) / 2)
        ((min (η / 2) (perturbLowerBound m δ (η / 2) / 2) /
          (2 * (2 * Real.exp 2 / δ ^ 5))) / 2) := rfl

/-- Positivity of `Complex.perturbLowerBound` for positive $\delta, \eta$. -/
theorem perturbLowerBound_pos (K : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    0 < perturbLowerBound K δ η := by
  induction K generalizing η with
  | zero => simp
  | succ m ih =>
    rw [perturbLowerBound_succ]
    have hc₁ : 0 < perturbLowerBound m δ (η / 2) := ih (half_pos hη)
    have hCJ : 0 < 2 * Real.exp 2 / δ ^ 5 := by positivity
    have hη₂ : 0 < min (η / 2) (perturbLowerBound m δ (η / 2) / 2) :=
      lt_min (half_pos hη) (half_pos hc₁)
    exact lt_min (half_pos hc₁) (by positivity)

/-- Inductive Peter Jones perturbation with explicit uniform lower bound `perturbLowerBound K δ η`
(independent of $S$ and $g$) on a finite union of $K$ uniformly separated sets. -/
theorem exists_perturb_explicit_lowerBound_on_iUnion {K : ℕ} {S : Fin K → Set ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hS : ∀ i, S i ⊆ ball (0 : ℂ) 1)
    (hsep : ∀ i : Fin K, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S i → ∀ a ∈ F,
      δ ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a)
    (g : HInftyBanachAlg (ball (0 : ℂ) 1)) {η : ℝ} (hη : 0 < η) :
    ∃ g' : HInftyBanachAlg (ball (0 : ℂ) 1),
      ‖g' - g‖ < η ∧
      ∀ (i : Fin K) (a : ℂ) (ha : a ∈ S i),
        perturbLowerBound K δ η ≤ ‖g'.1 ⟨a, hS i ha⟩‖ := by
  classical
  induction K generalizing g η with
  | zero =>
    exact ⟨g, by simpa using hη, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨g₁, hg₁_dist, hg₁_lo⟩ := ih (S := fun i : Fin m ↦ S i.castSucc)
      (fun i ↦ hS i.castSucc) (fun i ↦ hsep i.castSucc) g (half_pos hη)
    let c₁ : ℝ := perturbLowerBound m δ (η / 2)
    have hc₁ : 0 < c₁ := perturbLowerBound_pos m hδ (half_pos hη)
    let S_last := S (Fin.last m)
    let C_J : ℝ := 2 * Real.exp 2 / δ ^ 5
    have hCJ_pos : 0 < C_J := by dsimp only [C_J]; positivity
    let η₂ : ℝ := min (η / 2) (c₁ / 2)
    have hη₂ : 0 < η₂ := lt_min (half_pos hη) (half_pos hc₁)
    let M₂ : ℝ := η₂ / (2 * C_J)
    have hM₂ : 0 < M₂ := by dsimp only [M₂]; positivity
    let w : ℂ → ℂ := fun a ↦
      if ha : a ∈ ball (0 : ℂ) 1 then
        if ‖g₁.1 ⟨a, ha⟩‖ < M₂ / 2 then (M₂ : ℂ) else 0
      else 0
    have hw_bd : ∀ a ∈ S_last, ‖w a‖ ≤ M₂ := fun a ha ↦ by
      dsimp only [w]
      rw [dite_eq_left_of_eq_true (eq_true (hS (Fin.last m) ha))]
      split_ifs
      · rw [Complex.norm_of_nonneg hM₂.le]
      · rw [norm_zero]; exact hM₂.le
    obtain ⟨h, hh_eq, hh_norm⟩ := exists_hInfty_apply_eq_of_finset_prod_ge
      (hS (Fin.last m)) hδ hM₂.le (hsep (Fin.last m)) hw_bd
    have hh_lt : ‖h‖ < η₂ := by
      have hCJ_M₂ : (2 * Real.exp 2 / δ ^ 5) * M₂ = η₂ / 2 := by
        dsimp only [M₂, C_J]
        have hne : (2 * Real.exp 2 / δ ^ 5) ≠ 0 := hCJ_pos.ne'
        field_simp [hne]
      linarith
    refine ⟨g₁ + h, ?_, ?_⟩
    · calc ‖(g₁ + h) - g‖
          = ‖(g₁ - g) + h‖ := by congr 1; ring
        _ ≤ ‖g₁ - g‖ + ‖h‖ := norm_add_le _ _
        _ < η / 2 + η / 2 := by linarith [min_le_left (η / 2) (c₁ / 2)]
        _ = η := add_halves η
    · intro i
      rw [perturbLowerBound_succ]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · intro a ha
        have hha : h.1 ⟨a, hS (Fin.last m) ha⟩ = w a := hh_eq a ha
        change min (c₁ / 2) (M₂ / 2) ≤
          ‖g₁.1 ⟨a, hS (Fin.last m) ha⟩ + h.1 ⟨a, hS (Fin.last m) ha⟩‖
        rw [hha]
        dsimp only [w]
        rw [dite_eq_left_of_eq_true (eq_true (hS (Fin.last m) ha))]
        split_ifs with hlt
        · have htri := norm_sub_le (g₁.1 ⟨a, hS (Fin.last m) ha⟩ + (M₂ : ℂ))
            (g₁.1 ⟨a, hS (Fin.last m) ha⟩)
          rw [add_sub_cancel_left, Complex.norm_of_nonneg hM₂.le] at htri
          exact (min_le_right _ _).trans (by linarith)
        · rw [add_zero]
          exact (min_le_right _ _).trans (le_of_not_gt hlt)
      · intro a ha
        change min (c₁ / 2) (M₂ / 2) ≤
          ‖g₁.1 ⟨a, hS j.castSucc ha⟩ + h.1 ⟨a, hS j.castSucc ha⟩‖
        have htri := norm_sub_le (g₁.1 ⟨a, hS j.castSucc ha⟩ + h.1 ⟨a, hS j.castSucc ha⟩)
          (h.1 ⟨a, hS j.castSucc ha⟩)
        rw [add_sub_cancel_right] at htri
        have hlo := hg₁_lo j a ha
        have hhb : ‖h.1 ⟨a, hS j.castSucc ha⟩‖ ≤ ‖h‖ :=
          BoundedContinuousFunction.norm_coe_le_norm h.1 _
        have hh_c1 : ‖h‖ < c₁ / 2 := hh_lt.trans_le (min_le_right _ _)
        exact (min_le_left _ _).trans (by linarith)

/-- Inductive Peter Jones perturbation on a finite union of uniformly separated sets: given $K$
sets $S_0, \dots, S_{K-1} \subset B(0, 1)$ each satisfying the finite-Blaschke-product separation
bound $\delta > 0$, any $g \in H^\infty_b(B(0, 1))$ can be perturbed within $\eta > 0$ to $g'$
bounded uniformly away from $0$ on $\bigcup_{i < K} S_i$. -/
private lemma exists_perturb_lowerBound_on_iUnion {K : ℕ} {S : Fin K → Set ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hS : ∀ i, S i ⊆ ball (0 : ℂ) 1)
    (hsep : ∀ i : Fin K, ∀ F : Finset ℂ, (↑F : Set ℂ) ⊆ S i → ∀ a ∈ F,
      δ ≤ ∏ b ∈ F.erase a, TauCeti.pseudoHyperbolicExpr b a)
    (g : HInftyBanachAlg (ball (0 : ℂ) 1)) {η : ℝ} (hη : 0 < η) :
    ∃ (g' : HInftyBanachAlg (ball (0 : ℂ) 1)) (c : ℝ),
      0 < c ∧ ‖g' - g‖ < η ∧
      ∀ (i : Fin K) (a : ℂ) (ha : a ∈ S i), c ≤ ‖g'.1 ⟨a, hS i ha⟩‖ := by
  obtain ⟨g', hg', hlo⟩ := exists_perturb_explicit_lowerBound_on_iUnion hδ hS hsep g hη
  exact ⟨g', perturbLowerBound K δ η, perturbLowerBound_pos K hδ hη, hg', hlo⟩

/-- **Montel + Rouché zero-lifting lemma**: if $f, g \in H^\infty_b(B(0, 1))$ satisfy
$\|g(a)\| \ge c_* > 0$ at every zero $a$ of $f$ in the enlarged region
$U_f^+ = \{\zeta : \exists w,\ \rho(\zeta, w) \le R_1 \land \eta \le \|f(w)\|\}$ (where
$R_1 = \frac{r + \rho_1}{1 + r \rho_1}$), then $\|f(z)\| + \|g(z)\|$ is bounded uniformly away
from $0$ on $U_f = \{z : \exists w,\ \rho(z, w) \le r \land \eta \le \|f(w)\|\}$. -/
private lemma exists_lowerBound_on_sup_set_of_zeros_lowerBound
    (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) {r ρ₁ η c₀ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hρ₁0 : 0 < ρ₁) (hρ₁1 : ρ₁ < 1)
    (hη : 0 < η) (hc : 0 < c₀)
    (hzeros : ∀ a : ball (0 : ℂ) 1, f.1 a = 0 →
      (∃ w : ball (0 : ℂ) 1,
        TauCeti.pseudoHyperbolicExpr a.1 w.1 ≤ (r + ρ₁) / (1 + r * ρ₁) ∧
          η ≤ ‖f.1 w‖) →
      c₀ ≤ ‖g.1 a‖) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ z : ball (0 : ℂ) 1,
        (∃ w : ball (0 : ℂ) 1,
          TauCeti.pseudoHyperbolicExpr z.1 w.1 ≤ r ∧ η ≤ ‖f.1 w‖) →
        τ ≤ ‖f.1 z‖ + ‖g.1 z‖ := by
  classical
  by_contra hno
  push Not at hno
  have hseq_ex : ∀ n : ℕ, ∃ z : ball (0 : ℂ) 1,
      (∃ w : ball (0 : ℂ) 1,
        TauCeti.pseudoHyperbolicExpr z.1 w.1 ≤ r ∧ η ≤ ‖f.1 w‖) ∧
      ‖f.1 z‖ + ‖g.1 z‖ < 1 / ((n : ℝ) + 1) := fun n ↦
    hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose zseq hz_sup hz_small using hseq_ex
  let Fseq : ℕ → ℂ → ℂ := fun n u ↦ bcfZeroExtend f.1 (discMobius (zseq n).1 u)
  let Gseq : ℕ → ℂ → ℂ := fun n u ↦ bcfZeroExtend g.1 (discMobius (zseq n).1 u)
  have hmob_diff : ∀ n : ℕ, DifferentiableOn ℂ (discMobius (zseq n).1) (ball (0 : ℂ) 1) :=
    fun n ↦
      ((differentiableOn_const _).sub differentiableOn_id).div
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
        fun u hu ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hu).le (mem_ball_zero_iff.mp (zseq n).2)
  have hmob_maps :
      ∀ n : ℕ, MapsTo (discMobius (zseq n).1) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun n u hu ↦ discMobius_mem_ball (mem_ball_zero_iff.mp (zseq n).2) hu
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (Fseq n) (ball (0 : ℂ) 1) :=
    fun n ↦ f.2.comp (hmob_diff n) (hmob_maps n)
  have hG_diff : ∀ n : ℕ, DifferentiableOn ℂ (Gseq n) (ball (0 : ℂ) 1) :=
    fun n ↦ g.2.comp (hmob_diff n) (hmob_maps n)
  have hF_bd : TauCeti.IsLocallyBoundedOn Fseq (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n u _ ↦ norm_bcfZeroExtend_le_norm f _
  obtain ⟨φ₁, F, hφ₁_mono, hF_lim_diff, hF_lim1⟩ :=
    TauCeti.montel isOpen_ball hF_diff hF_bd
  have hG_bd : TauCeti.IsLocallyBoundedOn (fun k ↦ Gseq (φ₁ k)) (ball (0 : ℂ) 1) :=
    TauCeti.isLocallyBoundedOn_of_forall_norm_le fun k u _ ↦ norm_bcfZeroExtend_le_norm g _
  obtain ⟨φ₂, G, hφ₂_mono, hG_lim_diff, hG_lim⟩ :=
    TauCeti.montel isOpen_ball (fun k ↦ hG_diff (φ₁ k)) hG_bd
  let ψ : ℕ → ℕ := fun m ↦ φ₁ (φ₂ m)
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hF_lim : TendstoLocallyUniformlyOn (fun m ↦ Fseq (ψ m)) F atTop (ball (0 : ℂ) 1) :=
    fun u hu x hx ↦
      let ⟨t, ht, H⟩ := hF_lim1 u hu x hx
      ⟨t, ht, hφ₂_mono.tendsto_atTop.eventually H⟩
  -- F(0) = 0 and G(0) = 0.
  have hF0 : F 0 = 0 := by
    have hpt : Tendsto (fun m ↦ Fseq (ψ m) 0) atTop (𝓝 (F 0)) :=
      hF_lim.tendsto_at (mem_ball_self zero_lt_one)
    have hzero : Tendsto (fun m ↦ Fseq (ψ m) 0) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
      dsimp only [Fseq, Function.comp_apply]
      rw [discMobius_apply_zero, bcfZeroExtend_of_mem f.1 (zseq (ψ m)).2]
      have hsm := hz_small (ψ m)
      have heta : (⟨(zseq (ψ m)).1, (zseq (ψ m)).2⟩ : ball (0 : ℂ) 1) = zseq (ψ m) := rfl
      rw [heta]
      linarith [norm_nonneg (g.1 (zseq (ψ m)))]
    exact tendsto_nhds_unique hpt hzero
  have hG0 : G 0 = 0 := by
    have hpt : Tendsto (fun m ↦ Gseq (ψ m) 0) atTop (𝓝 (G 0)) :=
      hG_lim.tendsto_at (mem_ball_self zero_lt_one)
    have hzero : Tendsto (fun m ↦ Gseq (ψ m) 0) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
      dsimp only [Gseq, Function.comp_apply]
      rw [discMobius_apply_zero, bcfZeroExtend_of_mem g.1 (zseq (ψ m)).2]
      have hsm := hz_small (ψ m)
      have heta : (⟨(zseq (ψ m)).1, (zseq (ψ m)).2⟩ : ball (0 : ℂ) 1) = zseq (ψ m) := rfl
      rw [heta]
      linarith [norm_nonneg (f.1 (zseq (ψ m)))]
    exact tendsto_nhds_unique hpt hzero
  -- F is not identically zero on ball 0 1 (by compactness of closedBall 0 r).
  have hF_ne_zero : ∃ u₀ ∈ ball (0 : ℂ) 1, F u₀ ≠ 0 := by
    choose wseq hw_ph hw_ge using fun m ↦ hz_sup (ψ m)
    let useq : ℕ → ℂ := fun m ↦ discMobius (zseq (ψ m)).1 (wseq m).1
    have hu_mem : ∀ m, useq m ∈ closedBall (0 : ℂ) r := fun m ↦ by
      rw [mem_closedBall_zero_iff]
      have hz_lt := mem_ball_zero_iff.mp (zseq (ψ m)).2
      have hw_lt := mem_ball_zero_iff.mp (wseq m).2
      have hu_lt : ‖useq m‖ < 1 := mem_ball_zero_iff.mp (discMobius_mem_ball hz_lt (wseq m).2)
      have heq : ‖useq m‖ = TauCeti.pseudoHyperbolicExpr (zseq (ψ m)).1 (wseq m).1 := by
        rw [← pseudoHyperbolicExpr_discMobius_left hz_lt hu_lt]
        dsimp only [useq]
        rw [discMobius_invol hz_lt hw_lt.le]
      rw [heq]
      exact hw_ph m
    obtain ⟨u₀, hu₀_cl, φ₃, hφ₃_mono, hu_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq hu_mem
    have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hu₀_cl
    have hF_unif_r : TendstoUniformlyOn (fun m ↦ Fseq (ψ m)) F atTop (closedBall (0 : ℂ) r) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall (0 : ℂ) r)).mp (hF_lim.mono (closedBall_subset_ball hr1))
    have hF_eval :
        Tendsto (fun j ↦ Fseq (ψ (φ₃ j)) (useq (φ₃ j))) atTop (𝓝 (F u₀)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hcont : ContinuousAt F u₀ :=
        hF_lim_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hu₀_ball)
      obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
      have hev1 : ∀ᶠ j in atTop, dist (useq (φ₃ j)) u₀ < δu :=
        Metric.tendsto_nhds.mp hu_lim δu hδu_pos
      have hev2 : ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : ℂ) r,
          dist (F x) (Fseq (ψ (φ₃ j)) x) < ε / 2 :=
        hφ₃_mono.tendsto_atTop.eventually
          ((Metric.tendstoUniformlyOn_iff.mp hF_unif_r) (ε / 2) (half_pos hε))
      filter_upwards [hev1, hev2] with j hj1 hj2
      calc dist (Fseq (ψ (φ₃ j)) (useq (φ₃ j))) (F u₀)
          ≤ dist (Fseq (ψ (φ₃ j)) (useq (φ₃ j))) (F (useq (φ₃ j))) +
            dist (F (useq (φ₃ j))) (F u₀) := dist_triangle _ _ _
        _ = dist (F (useq (φ₃ j))) (Fseq (ψ (φ₃ j)) (useq (φ₃ j))) +
            dist (F (useq (φ₃ j))) (F u₀) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add (hj2 _ (hu_mem (φ₃ j))) (hδu hj1)
        _ = ε := add_halves ε
    have hge : η ≤ ‖F u₀‖ :=
      ge_of_tendsto hF_eval.norm <| Eventually.of_forall fun j ↦ by
        dsimp only [Fseq, useq]
        have hz_lt := mem_ball_zero_iff.mp (zseq (ψ (φ₃ j))).2
        have hw_lt := mem_ball_zero_iff.mp (wseq (φ₃ j)).2
        rw [discMobius_invol hz_lt hw_lt.le, bcfZeroExtend_of_mem f.1 (wseq (φ₃ j)).2]
        exact hw_ge (φ₃ j)
    exact ⟨u₀, hu₀_ball, norm_pos_iff.mp (hη.trans_le hge)⟩
  obtain ⟨u₀, hu₀_ball, hu₀_ne⟩ := hF_ne_zero
  -- Isolated zero of F at 0, plus continuity of G at 0.
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := hF_lim_diff.analyticOnNhd isOpen_ball
  have hfreq : ¬ ∃ᶠ u in 𝓝[≠] (0 : ℂ), F u = 0 := fun hfreq ↦
    hu₀_ne (AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hF_an analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hfreq hu₀_ball)
  rw [Filter.not_frequently] at hfreq
  obtain ⟨δ₁, hδ₁_pos, hF_isol⟩ := Metric.mem_nhdsWithin_iff.mp hfreq
  have hG_cont0 : ContinuousAt G 0 :=
    hG_lim_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  obtain ⟨δ₂, hδ₂_pos, hG_small⟩ :=
    Metric.continuousAt_iff.mp hG_cont0 (c₀ / 2) (half_pos hc)
  let r₀ : ℝ := min (min (ρ₁ / 2) (δ₁ / 2)) (δ₂ / 2)
  have hr₀_pos : 0 < r₀ :=
    lt_min (lt_min (half_pos hρ₁0) (half_pos hδ₁_pos)) (half_pos hδ₂_pos)
  have hr₀_lt_ρ₁ : r₀ < ρ₁ := by
    have : r₀ ≤ ρ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr₀_lt1 : r₀ < 1 := hr₀_lt_ρ₁.trans hρ₁1
  have hr₀_lt_δ₁ : r₀ < δ₁ := by
    have : r₀ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hr₀_lt_δ₂ : r₀ < δ₂ := by
    have : r₀ ≤ δ₂ / 2 := min_le_right _ _
    linarith
  -- Minimum of ‖F‖ on sphere 0 r₀ is strictly positive.
  have hsphere_ne : (sphere (0 : ℂ) r₀).Nonempty := ⟨(r₀ : ℂ), by
    rw [mem_sphere_zero_iff_norm, Complex.norm_of_nonneg hr₀_pos.le]⟩
  have hsphere_sub : sphere (0 : ℂ) r₀ ⊆ ball (0 : ℂ) 1 :=
    sphere_subset_closedBall.trans (closedBall_subset_ball hr₀_lt1)
  obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
    (isCompact_sphere (0 : ℂ) r₀).exists_isMinOn hsphere_ne
      (hF_lim_diff.continuousOn.mono hsphere_sub).norm
  have hu_min_ne0 : u_min ≠ 0 := fun h ↦ by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hu_min_mem; linarith
  have hm₀_pos : 0 < ‖F u_min‖ := norm_pos_iff.mpr <|
    hF_isol ⟨mem_ball_zero_iff.mpr (by
      rw [mem_sphere_zero_iff_norm] at hu_min_mem; linarith), hu_min_ne0⟩
  -- Uniform convergence on closedBall 0 r₀.
  have hF_unif : TendstoUniformlyOn (fun m ↦ Fseq (ψ m)) F atTop (closedBall (0 : ℂ) r₀) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0 : ℂ) r₀)).mp (hF_lim.mono (closedBall_subset_ball hr₀_lt1))
  have hG_unif : TendstoUniformlyOn (fun m ↦ Gseq (ψ m)) G atTop (closedBall (0 : ℂ) r₀) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0 : ℂ) r₀)).mp (hG_lim.mono (closedBall_subset_ball hr₀_lt1))
  have hev_F := (Metric.tendstoUniformlyOn_iff.mp hF_unif) ‖F u_min‖ hm₀_pos
  have hev_G := (Metric.tendstoUniformlyOn_iff.mp hG_unif) (c₀ / 2) (half_pos hc)
  obtain ⟨m, hmF, hmG⟩ := (hev_F.and hev_G).exists
  -- Apply Rouché on closedBall 0 r₀ to F and Fseq (ψ m).
  have hrouche := TauCeti.rouche_exists_eq_zero_iff
    (hF_an.mono (closedBall_subset_ball hr₀_lt1))
    (((hF_diff (ψ m)).analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hr₀_lt1))
    (fun u hu ↦ by
      have h1 := hmF u (sphere_subset_closedBall hu)
      rw [dist_eq_norm] at h1
      exact h1.trans_le (hu_min_le hu))
  obtain ⟨u_star, hu_star_ball, hu_star_zero⟩ :=
    hrouche.mp ⟨0, mem_ball_self hr₀_pos, hF0⟩
  -- Pull back the zero u_star to a = discMobius (zseq (ψ m)) u_star ∈ ball 0 1.
  let a : ball (0 : ℂ) 1 := ⟨discMobius (zseq (ψ m)).1 u_star,
    hmob_maps (ψ m) (ball_subset_ball hr₀_lt1.le hu_star_ball)⟩
  have ha_zero : f.1 a = 0 := by
    dsimp only [Fseq] at hu_star_zero
    rwa [bcfZeroExtend_of_mem f.1 a.2] at hu_star_zero
  obtain ⟨w_m, hw_m_ph, hw_m_ge⟩ := hz_sup (ψ m)
  have ha_ph_z : TauCeti.pseudoHyperbolicExpr a.1 (zseq (ψ m)).1 ≤ ρ₁ := by
    rw [TauCeti.pseudoHyperbolicExpr_comm]
    dsimp only [a]
    rw [pseudoHyperbolicExpr_discMobius_left (mem_ball_zero_iff.mp (zseq (ψ m)).2)
      (mem_ball_zero_iff.mp (ball_subset_ball hr₀_lt1.le hu_star_ball))]
    exact (mem_ball_zero_iff.mp hu_star_ball).le.trans hr₀_lt_ρ₁.le
  have ha_ph_w : TauCeti.pseudoHyperbolicExpr a.1 w_m.1 ≤ (r + ρ₁) / (1 + r * ρ₁) := by
    have htri := pseudoHyperbolicExpr_triangle_strong (mem_ball_zero_iff.mp a.2)
      (mem_ball_zero_iff.mp w_m.2) (mem_ball_zero_iff.mp (zseq (ψ m)).2)
    have hx0 := TauCeti.pseudoHyperbolicExpr_nonneg a.1 (zseq (ψ m)).1
    have hy0 := TauCeti.pseudoHyperbolicExpr_nonneg (zseq (ψ m)).1 w_m.1
    refine htri.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (TauCeti.pseudoHyperbolicExpr a.1 (zseq (ψ m)).1 - ρ₁) *
        (1 - TauCeti.pseudoHyperbolicExpr (zseq (ψ m)).1 w_m.1 * r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    have h2 : (TauCeti.pseudoHyperbolicExpr (zseq (ψ m)).1 w_m.1 - r) *
        (1 - TauCeti.pseudoHyperbolicExpr a.1 (zseq (ψ m)).1 * ρ₁) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith)
    nlinarith
  have hg_ge : c₀ ≤ ‖g.1 a‖ := hzeros a ha_zero ⟨w_m, ha_ph_w, hw_m_ge⟩
  have hG_ustar : ‖G u_star‖ < c₀ / 2 := by
    have h1 := hG_small (by
      rw [dist_zero_right]
      exact (mem_ball_zero_iff.mp hu_star_ball).trans hr₀_lt_δ₂)
    rwa [hG0, dist_zero_right] at h1
  have hg_lt : ‖g.1 a‖ < c₀ := by
    have h1 := hmG u_star (ball_subset_closedBall hu_star_ball)
    rw [dist_eq_norm] at h1
    dsimp only [Gseq] at h1
    rw [bcfZeroExtend_of_mem g.1 a.2] at h1
    have heta : (⟨a.1, a.2⟩ : ball (0 : ℂ) 1) = a := rfl
    rw [heta] at h1
    have htri := norm_sub_norm_le (g.1 a) (G u_star)
    rw [norm_sub_rev] at htri
    linarith
  linarith

/-- **Piece 3 (Two-pass Condition $(\clubsuit_2) \implies$ Corona approximation)**:
if $(f_1, g_1) \in H^\infty_b(B(0, 1))^2$ satisfies `HasPairSupLowerBound f₁ g₁ r δ`, then for
every $\varepsilon > 0$ there exists an invertible pair $(f_2, g_2)$ with
$\|f_2 - f_1\| < \varepsilon$ and $\|g_2 - g_1\| < \varepsilon$. -/
theorem exists_isInvertiblePair_of_hasPairSupLowerBound
    {f₁ g₁ : HInftyBanachAlg (ball (0 : ℂ) 1)} {r δ ε : ℝ}
    (hsup : HasPairSupLowerBound f₁ g₁ r δ) (hε : 0 < ε) :
    ∃ f₂ g₂ : HInftyBanachAlg (ball (0 : ℂ) 1),
      Ring.IsInvertiblePair f₂ g₂ ∧ ‖f₂ - f₁‖ < ε ∧ ‖g₂ - g₁‖ < ε := by
  rcases hsup with ⟨hr0, hr1, hδ, hball⟩
  let ρ₁ : ℝ := (1 - r) / 4
  have hρ₁0 : 0 < ρ₁ := by dsimp only [ρ₁]; linarith
  have hρ₁1 : ρ₁ < 1 := by dsimp only [ρ₁]; linarith
  let R₁ : ℝ := (r + ρ₁) / (1 + r * ρ₁)
  have hR₁0 : 0 ≤ R₁ := by dsimp only [R₁]; positivity
  have hR₁1 : R₁ < 1 := by
    dsimp only [R₁]
    rw [div_lt_one (by positivity)]
    nlinarith
  -- Pass 1: Lift zeros of f₁ in U_f^+ via g₁ → g₂, yielding |f₁| + |g₂| ≥ τ₁ on U_f.
  obtain ⟨K₁, S₁, δ₁, hδ₁, hS₁_ball, _, hS₁_cov, hS₁_sep⟩ :=
    exists_finite_partition_finset_prod_ge_of_sup_lowerBound f₁ hR₁0 hR₁1 (half_pos hδ)
  obtain ⟨g₂, c₁, hc₁, hg₂_dist, hg₂_lo⟩ :=
    exists_perturb_lowerBound_on_iUnion hδ₁ hS₁_ball
      hS₁_sep g₁ (lt_min hε (show 0 < δ / 4 by positivity))
  have hg₂_eps : ‖g₂ - g₁‖ < ε := hg₂_dist.trans_le (min_le_left _ _)
  have hg₂_d4 : ‖g₂ - g₁‖ < δ / 4 := hg₂_dist.trans_le (min_le_right _ _)
  obtain ⟨τ₁, hτ₁, hlow₁⟩ := exists_lowerBound_on_sup_set_of_zeros_lowerBound f₁ g₂
    hr0 hr1 hρ₁0 hρ₁1 (half_pos hδ) hc₁ fun a ha0 ha_sup ↦ by
      obtain ⟨i, hi⟩ := hS₁_cov a ha0 ha_sup
      exact hg₂_lo i a.1 hi
  -- Pass 2: Lift zeros of g₂ in U_g^+ via f₁ → f₂, yielding |f₂| + |g₂| ≥ τ₂ on U_g.
  obtain ⟨K₂, S₂, δ₂, hδ₂, hS₂_ball, _, hS₂_cov, hS₂_sep⟩ :=
    exists_finite_partition_finset_prod_ge_of_sup_lowerBound g₂ hR₁0 hR₁1
      (show 0 < δ / 4 by positivity)
  obtain ⟨f₂, c₂, hc₂, hf₂_dist, hf₂_lo⟩ :=
    exists_perturb_lowerBound_on_iUnion hδ₂ hS₂_ball
      hS₂_sep f₁ (lt_min hε (half_pos hτ₁))
  have hf₂_eps : ‖f₂ - f₁‖ < ε := hf₂_dist.trans_le (min_le_left _ _)
  have hf₂_t1 : ‖f₂ - f₁‖ < τ₁ / 2 := hf₂_dist.trans_le (min_le_right _ _)
  obtain ⟨τ₂, hτ₂, hlow₂⟩ := exists_lowerBound_on_sup_set_of_zeros_lowerBound g₂ f₂
    hr0 hr1 hρ₁0 hρ₁1 (show 0 < δ / 4 by positivity) hc₂ fun a ha0 ha_sup ↦ by
      obtain ⟨i, hi⟩ := hS₂_cov a ha0 ha_sup
      exact hf₂_lo i a.1 hi
  -- Combine Pass 1 and Pass 2 for a global Corona lower bound on ball 0 1.
  refine ⟨f₂, g₂,
    CoronaWolff.isInvertiblePair_of_coronaPair_lowerBound (lt_min (half_pos hτ₁) hτ₂) fun z ↦ ?_,
    hf₂_eps, hg₂_eps⟩
  obtain ⟨w, hw_ph, hw_sum⟩ := hball z
  by_cases hf_big : δ / 2 ≤ ‖f₁.1 w‖
  · have h1 := hlow₁ z ⟨w, hw_ph, hf_big⟩
    have htri := norm_sub_le (f₂.1 z) (f₂.1 z - f₁.1 z)
    rw [sub_sub_cancel] at htri
    have hdiff : ‖f₂.1 z - f₁.1 z‖ ≤ ‖f₂ - f₁‖ :=
      BoundedContinuousFunction.norm_coe_le_norm (f₂ - f₁).1 z
    exact (min_le_left _ _).trans (by linarith)
  · have hg₁_big : δ / 2 ≤ ‖g₁.1 w‖ := by linarith
    have hg₂_big : δ / 4 ≤ ‖g₂.1 w‖ := by
      have htri := norm_sub_le (g₂.1 w) (g₂.1 w - g₁.1 w)
      rw [sub_sub_cancel] at htri
      have hdiff : ‖g₂.1 w - g₁.1 w‖ ≤ ‖g₂ - g₁‖ :=
        BoundedContinuousFunction.norm_coe_le_norm (g₂ - g₁).1 w
      linarith
    have h2 := hlow₂ z ⟨w, hw_ph, hg₂_big⟩
    rw [add_comm] at h2
    exact (min_le_right _ _).trans h2

end SupLowerBoundPerturbation

end Complex
