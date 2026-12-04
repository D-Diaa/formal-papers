module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.HilbertShimuraVolume
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.LogArithmeticChow
public import PaperLib.AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight
public import PaperLib.AlgebraicGeometry.Arakelov.AmpleAsymptotics.StirlingHarmonic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good-Metric Top Arithmetic Self-Intersection and Mumford Proportionality Scaling

Formalizes good-metric top arithmetic self-intersections, boundary Lelong-residue error coupling,
isometric and monomial toroidal fan-refinement invariance, and Mumford proportionality arithmetic
volume scaling across covering towers under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), following Mumford (*Invent. Math.* **42**, 1977), Bost--Gillet--Soulé (*JAMS*
**7**, 1994), and Burgos Gil--Kramer--Kühn (*J. Inst. Math. Jussieu* **6**, 2007).
-/

public section

open Filter Topology
open AlgebraicGeometry.Arakelov.AmpleAsymptotics
open AlgebraicGeometry.Arakelov.ToroidalHeight
open AlgebraicGeometry.Arakelov.ToroidalHeight.GoodHermitianBundle
open AlgebraicGeometry.Arakelov.ToroidalHeight.LogChernIntersection
open AlgebraicGeometry.Arakelov.ToroidalHeight.ToroidalConeFan
open AlgebraicGeometry.Arakelov.ToroidalHeight.HilbertShimuraVolume
open AlgebraicGeometry.Arakelov.ToroidalHeight.LogArithmeticChow
open AlgebraicGeometry.Arakelov.ToroidalHeight.ModularCurveHeight

namespace PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight

/-! ### Section 1: Good-Metric Chern Bundle Data and Proportionality Predicate -/

/-- Data-only carrier of good-metric Chern invariants for a Hodge line bundle $\overline{\omega}$
on a toroidal compactification of relative dimension `d` (zero `Prop` fields). -/
structure GoodMetricChernBundle (d : ℕ) where
  /-- Number of smooth normal-crossing toroidal boundary divisor components. -/
  boundaryDivisorCount : ℕ
  /-- Pre-log-log logarithmic growth order `N` of the good metric along the boundary. -/
  logGrowthOrder : ℕ
  /-- Open-stratum Chern--Weil top curvature integral $\int_{X^\circ(\mathbb{C})} c_1^d$. -/
  chernVol : ℝ
  /-- Fubini--Study / Bost--Gillet--Soulé Chow arithmetic height contribution. -/
  chowHt : ℝ
  /-- Boundary Lelong-residue error term (zero for defect-free pre-log-log good metrics). -/
  err : ℝ

/-- Public canonical alias `GoodMetricChernDatum d` for `GoodMetricChernBundle d`. -/
abbrev GoodMetricChernDatum (d : ℕ) : Type := GoodMetricChernBundle d
/-- Extensionality for `GoodMetricChernDatum d`. -/
@[ext] theorem GoodMetricChernBundle.ext {d : ℕ} {D₁ D₂ : GoodMetricChernDatum d}
    (hr : D₁.boundaryDivisorCount = D₂.boundaryDivisorCount)
    (hN : D₁.logGrowthOrder = D₂.logGrowthOrder) (hvol : D₁.chernVol = D₂.chernVol)
    (hht : D₁.chowHt = D₂.chowHt) (herr : D₁.err = D₂.err) : D₁ = D₂ := by
  cases D₁; cases D₂; cases hr; cases hN; cases hvol; cases hht; cases herr; rfl
/-- Default smooth trivial datum in relative dimension `d` (zero boundary, unit volume). -/
scoped instance instInhabitedGoodMetricChernBundle (d : ℕ) :
    Inhabited (GoodMetricChernBundle d) := ⟨⟨0, 0, 1, 0, 0⟩⟩
/-- Bost--Gillet--Soulé / Burgos--Kramer--Kühn top arithmetic self-intersection. -/
@[expose] noncomputable def goodMetricTopArithIntersection {d : ℕ}
    (D : GoodMetricChernDatum d) : ℝ :=
  D.chowHt + bgsSelfIntersection d * D.chernVol + D.err
/-- Nonnegative arithmetic volume $\max(0, \widehat{\deg}_{\mathrm{good}}(D))$. -/
@[expose] noncomputable def goodMetricArithVolume {d : ℕ} (D : GoodMetricChernDatum d) : ℝ :=
  max 0 (goodMetricTopArithIntersection D)
/-- Tensor-power transformation $\overline{\omega} \mapsto \overline{\omega}^{\otimes k}$. -/
@[expose] noncomputable def GoodMetricChernBundle.tensorPower {d : ℕ} (k : ℕ)
    (D : GoodMetricChernDatum d) : GoodMetricChernDatum d :=
  ⟨D.boundaryDivisorCount, D.logGrowthOrder, (k : ℝ) ^ d * D.chernVol,
    (k : ℝ) ^ (d + 1) * D.chowHt +
      (k : ℝ) ^ d * ((k : ℝ) - 1) * bgsSelfIntersection d * D.chernVol,
    (k : ℝ) ^ (d + 1) * D.err⟩
/-- Finite étale volume-cover pullback of degree `degCov` and target boundary count `r'`. -/
@[expose] def GoodMetricChernBundle.etaleCover {d : ℕ} (r' : ℕ) (degCov : ℝ)
    (D : GoodMetricChernDatum d) : GoodMetricChernDatum d :=
  ⟨r', D.logGrowthOrder, degCov * D.chernVol, degCov * D.chowHt, degCov * D.err⟩
/-- Constant archimedean metric rescaling $\overline{\omega} \mapsto \overline{\omega}(c)$. -/
@[expose] noncomputable def GoodMetricChernBundle.metricTwist {d : ℕ} (c : ℝ)
    (D : GoodMetricChernDatum d) : GoodMetricChernDatum d :=
  ⟨D.boundaryDivisorCount, D.logGrowthOrder, D.chernVol,
    D.chowHt + ((d + 1 : ℝ) * c / 2) * D.chernVol, D.err⟩
/-- Perturbs the good-metric error term by an anomalous boundary defect `δ`. -/
@[expose] def GoodMetricChernBundle.withBoundaryError {d : ℕ} (δ : ℝ)
    (D : GoodMetricChernDatum d) : GoodMetricChernDatum d :=
  ⟨D.boundaryDivisorCount, D.logGrowthOrder, D.chernVol, D.chowHt, D.err + δ⟩
/-- **Good-Metric Chern Proportionality Predicate**: `0 < D.chernVol`, `D.err = 0`, and
$h_{\mathrm{Chow}} + \beta_{\mathrm{BGS}}(d)\,V = \kappa\,V$. -/
@[expose] def SatisfiesGoodChernProportionality {d : ℕ}
    (D : GoodMetricChernDatum d) (κ : ℝ) : Prop :=
  0 < D.chernVol ∧ D.err = 0 ∧
    D.chowHt + bgsSelfIntersection d * D.chernVol = κ * D.chernVol
/-- Under `SatisfiesGoodChernProportionality D κ`, evaluates `goodMetricTopArithIntersection D`. -/
theorem goodMetricTopArithIntersection_eq_of_proportionality {d : ℕ}
    {D : GoodMetricChernDatum d} {κ : ℝ} (hprop : SatisfiesGoodChernProportionality D κ) :
    goodMetricTopArithIntersection D = D.chowHt + bgsSelfIntersection d * D.chernVol ∧
      goodMetricTopArithIntersection D = κ * D.chernVol := by
  rcases hprop with ⟨_, herr, hEq⟩
  unfold goodMetricTopArithIntersection; rw [herr, add_zero]; exact ⟨rfl, hEq⟩
/-- Uniqueness of the Mumford proportionality slope `κ` when `D.chernVol > 0`. -/
theorem satisfiesGoodChernProportionality_unique_slope {d : ℕ}
    {D : GoodMetricChernDatum d} {κ₁ κ₂ : ℝ}
    (h₁ : SatisfiesGoodChernProportionality D κ₁)
    (h₂ : SatisfiesGoodChernProportionality D κ₂) : κ₁ = κ₂ :=
  mul_right_cancel₀ h₁.1.ne' (by rw [← h₁.2.2, h₂.2.2])
/-- Quotient recovery `κ = goodMetricTopArithIntersection D / D.chernVol`. -/
theorem proportionality_slope_eq_div {d : ℕ} {D : GoodMetricChernDatum d} {κ : ℝ}
    (hprop : SatisfiesGoodChernProportionality D κ) :
    goodMetricTopArithIntersection D / D.chernVol = κ := by
  rw [(goodMetricTopArithIntersection_eq_of_proportionality hprop).2,
    mul_div_cancel_right₀ κ hprop.1.ne']

/-- Identity law `D.tensorPower 1 = D`. -/
@[simp] theorem GoodMetricChernBundle.tensorPower_one {d : ℕ} (D : GoodMetricChernDatum d) :
    D.tensorPower 1 = D := by
  refine GoodMetricChernBundle.ext rfl rfl ?_ ?_ ?_ <;> simp [GoodMetricChernBundle.tensorPower]
/-- Zero-twist identity `D.metricTwist 0 = D`. -/
@[simp] theorem GoodMetricChernBundle.metricTwist_zero {d : ℕ} (D : GoodMetricChernDatum d) :
    D.metricTwist 0 = D :=
  GoodMetricChernBundle.ext rfl rfl rfl (by simp [GoodMetricChernBundle.metricTwist]) rfl
/-- Zero-error perturbation identity `D.withBoundaryError 0 = D`. -/
@[simp] theorem GoodMetricChernBundle.withBoundaryError_zero {d : ℕ} (D : GoodMetricChernDatum d) :
    D.withBoundaryError 0 = D :=
  GoodMetricChernBundle.ext rfl rfl rfl rfl (by simp [GoodMetricChernBundle.withBoundaryError])
/-- Multiplicative composition law `(D.tensorPower k₂).tensorPower k₁ = D.tensorPower (k₁ * k₂)`. -/
theorem GoodMetricChernBundle.tensorPower_mul {d : ℕ} (k₁ k₂ : ℕ) (D : GoodMetricChernDatum d) :
    (D.tensorPower k₂).tensorPower k₁ = D.tensorPower (k₁ * k₂) := by
  refine GoodMetricChernBundle.ext rfl rfl ?_ ?_ ?_ <;>
    (simp only [GoodMetricChernBundle.tensorPower, Nat.cast_mul, mul_pow, pow_succ]; ring)
/-- Exact $k^{d+1}$ scaling of `goodMetricTopArithIntersection` under `tensorPower k`. -/
theorem goodMetricTopArithIntersection_tensorPower {d : ℕ} (k : ℕ) (D : GoodMetricChernDatum d) :
    goodMetricTopArithIntersection (D.tensorPower k) =
      (k : ℝ) ^ (d + 1) * goodMetricTopArithIntersection D := by
  unfold goodMetricTopArithIntersection GoodMetricChernBundle.tensorPower
  dsimp only; rw [pow_succ]; ring
/-- Exact $k^{d+1}$ scaling of `goodMetricArithVolume` under `tensorPower k`. -/
theorem goodMetricArithVolume_tensorPower {d : ℕ} (k : ℕ) (D : GoodMetricChernDatum d) :
    goodMetricArithVolume (D.tensorPower k) = (k : ℝ) ^ (d + 1) * goodMetricArithVolume D := by
  unfold goodMetricArithVolume
  rw [goodMetricTopArithIntersection_tensorPower, mul_max_of_nonneg _ _ (by positivity), mul_zero]
/-- Exact linear scaling of `goodMetricTopArithIntersection` under `etaleCover r' m`. -/
theorem goodMetricTopArithIntersection_etaleCover {d : ℕ} (r' : ℕ) (m : ℝ)
    (D : GoodMetricChernDatum d) :
    goodMetricTopArithIntersection (D.etaleCover r' m) = m * goodMetricTopArithIntersection D := by
  unfold goodMetricTopArithIntersection GoodMetricChernBundle.etaleCover; dsimp only; ring
/-- Exact linear scaling of `goodMetricArithVolume` under `etaleCover r' m` for `0 ≤ m`. -/
theorem goodMetricArithVolume_etaleCover {d : ℕ} (r' : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (D : GoodMetricChernDatum d) :
    goodMetricArithVolume (D.etaleCover r' m) = m * goodMetricArithVolume D := by
  unfold goodMetricArithVolume
  rw [goodMetricTopArithIntersection_etaleCover, mul_max_of_nonneg _ _ hm, mul_zero]
/-- Commutativity of finite étale cover pullback and tensor powers on `GoodMetricChernDatum d`. -/
theorem GoodMetricChernBundle.etaleCover_tensorPower_comm {d : ℕ} (r' k : ℕ) (m : ℝ)
    (D : GoodMetricChernDatum d) :
    (D.etaleCover r' m).tensorPower k = (D.tensorPower k).etaleCover r' m := by
  refine GoodMetricChernBundle.ext rfl rfl ?_ ?_ ?_ <;>
    (simp only [GoodMetricChernBundle.etaleCover, GoodMetricChernBundle.tensorPower]; ring)

/-- Exact shift of `goodMetricTopArithIntersection` and `SatisfiesGoodChernProportionality` under
constant archimedean metric rescaling `D.metricTwist c`. -/
theorem metricTwist_covariance {d : ℕ} (c : ℝ) (D : GoodMetricChernDatum d) (κ : ℝ) :
    goodMetricTopArithIntersection (D.metricTwist c) =
        goodMetricTopArithIntersection D + ((d + 1 : ℝ) * c / 2) * D.chernVol ∧
      (SatisfiesGoodChernProportionality (D.metricTwist c) (κ + (d + 1 : ℝ) * c / 2) ↔
        SatisfiesGoodChernProportionality D κ) := by
  refine ⟨by unfold goodMetricTopArithIntersection GoodMetricChernBundle.metricTwist
             dsimp only; ring, ?_⟩
  unfold SatisfiesGoodChernProportionality GoodMetricChernBundle.metricTwist; dsimp only
  exact ⟨fun ⟨hvol, herr, hEq⟩ ↦ ⟨hvol, herr, by linarith⟩,
    fun ⟨hvol, herr, hEq⟩ ↦ ⟨hvol, herr, by linarith⟩⟩

private lemma satisfiesGoodChernProportionality_etaleCover {d r' : ℕ}
    {D : GoodMetricChernDatum d} {κ m : ℝ} (hm : 0 < m)
    (hprop : SatisfiesGoodChernProportionality D κ) :
    SatisfiesGoodChernProportionality (D.etaleCover r' m) κ :=
  ⟨mul_pos hm hprop.1, by simp [GoodMetricChernBundle.etaleCover, hprop.2.1], by
    simp only [GoodMetricChernBundle.etaleCover]; linear_combination m * hprop.2.2⟩

private lemma satisfiesGoodChernProportionality_tensorPower {d k : ℕ}
    {D : GoodMetricChernDatum d} {κ : ℝ} (hk : 1 ≤ k)
    (hprop : SatisfiesGoodChernProportionality D κ) :
    SatisfiesGoodChernProportionality (D.tensorPower k) ((k : ℝ) * κ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨mul_pos (pow_pos hk_pos d) hprop.1,
    by simp [GoodMetricChernBundle.tensorPower, hprop.2.1], ?_⟩
  simp only [GoodMetricChernBundle.tensorPower]
  have hstep : (k : ℝ) ^ (d + 1) * D.chowHt +
      (k : ℝ) ^ d * ((k : ℝ) - 1) * bgsSelfIntersection d * D.chernVol +
      bgsSelfIntersection d * ((k : ℝ) ^ d * D.chernVol) =
    (k : ℝ) ^ (d + 1) * (D.chowHt + bgsSelfIntersection d * D.chernVol) := by rw [pow_succ]; ring
  rw [hstep, hprop.2.2, pow_succ]; ring

/-! ### Section 2: Pre-Log-Log Fan-Pullback Bridge, Boundary Error, and Weighted Petersson -/

/-- Exact coincidence of `GoodHermitianBundle.polydiskCutoff` and `bkkRadiusThreshold`. -/
theorem polydiskCutoff_eq_bkkRadiusThreshold :
    GoodHermitianBundle.polydiskCutoff = ToroidalConeFan.bkkRadiusThreshold := rfl
/-- Exact equivalence between `IsPolydiskPoint` and `InBkkPolycylinder`. -/
theorem isPolydiskPoint_iff_inBkkPolycylinder (r : ℕ) (t : Fin r → ℝ) :
    GoodHermitianBundle.IsPolydiskPoint r t ↔ ToroidalConeFan.InBkkPolycylinder t := Iff.rfl
/-- Exact coincidence of `GoodHermitianBundle.logInv` and `ToroidalConeFan.logInv`. -/
theorem goodLogInv_eq_fanLogInv (s : ℝ) :
    GoodHermitianBundle.logInv s = ToroidalConeFan.logInv s := by
  change Real.log (1 / s) = Real.log s⁻¹; rw [one_div]
/-- Exact coincidence of `GoodHermitianBundle.logLogInv` and `ToroidalConeFan.logLogInv`. -/
theorem goodLogLogInv_eq_fanLogLogInv (s : ℝ) :
    GoodHermitianBundle.logLogInv s = ToroidalConeFan.logLogInv s := by
  change Real.log (GoodHermitianBundle.logInv s) = Real.log (ToroidalConeFan.logInv s)
  rw [goodLogInv_eq_fanLogInv]
/-- Exact coincidence of `logLogEnvelope` and `preLogLogWeight`. -/
theorem logLogEnvelope_eq_preLogLogWeight (r N : ℕ) (t : Fin r → ℝ) :
    GoodHermitianBundle.logLogEnvelope r N t = ToroidalConeFan.preLogLogWeight N t := by
  change (∏ j : Fin r, (GoodHermitianBundle.logLogInv (t j)) ^ N) =
    ∏ j : Fin r, (ToroidalConeFan.logLogInv (t j)) ^ N
  exact Finset.prod_congr rfl fun j _ ↦ by rw [goodLogLogInv_eq_fanLogLogInv]

/-- **Functorial Pullback of Fixed-Order Pre-Log-Log Bounds Under Dominant Monomial Maps**:
if `ψ` has pre-log-log order `N` on $\Delta_m^{\mathrm{ll}}$ and `A` is a dominant boundary matrix,
then `ψ ∘ Φ_A` has pre-log-log order `m * N` on $\Delta_k^{\mathrm{ll}}$. -/
theorem isPreLogLogBoundedOfOrder_comp_monomial {k m N : ℕ}
    {A : Matrix (Fin k) (Fin m) ℤ} (hA : ToroidalConeFan.IsDominantBoundaryMatrix A)
    {ψ : (Fin m → ℝ) → ℝ} (hψ : GoodHermitianBundle.IsPreLogLogBoundedOfOrder m N ψ) :
    GoodHermitianBundle.IsPreLogLogBoundedOfOrder k (m * N)
      (fun t ↦ ψ (ToroidalConeFan.torusMonomialMap A t)) := by
  rcases hψ with ⟨C, hC, hbound⟩
  have hconst_pos := ToroidalConeFan.monomialPullbackConst_pos hA.1 hA.2 N
  refine ⟨C * ToroidalConeFan.monomialPullbackConst A N, mul_nonneg hC hconst_pos.le,
    fun t ht ↦ ?_⟩
  have ht_bkk : ToroidalConeFan.InBkkPolycylinder t :=
    (isPolydiskPoint_iff_inBkkPolycylinder k t).mp ht
  have hz_bkk : ToroidalConeFan.InBkkPolycylinder (ToroidalConeFan.torusMonomialMap A t) :=
    ToroidalConeFan.inBkkPolycylinder_torusMonomialMap hA.1 hA.2 ht_bkk
  have hb := hbound (ToroidalConeFan.torusMonomialMap A t)
    ((isPolydiskPoint_iff_inBkkPolycylinder m _).mpr hz_bkk)
  have hpull := ToroidalConeFan.preLogLog_monomial_pullback_explicit A hA.1 hA.2 N ht_bkk
  rw [logLogEnvelope_eq_preLogLogWeight] at hb; rw [logLogEnvelope_eq_preLogLogWeight]
  exact hb.trans ((mul_le_mul_of_nonneg_left hpull hC).trans_eq (by ring))

/-- **Vanishing Boundary Lelong Slope Under Dominant Toroidal Fan Refinement**. -/
theorem lelongSlopeVec_comp_monomial_eq_zero {k m N : ℕ}
    {A : Matrix (Fin k) (Fin m) ℤ} (hA : ToroidalConeFan.IsDominantBoundaryMatrix A)
    {ψ : (Fin m → ℝ) → ℝ} (hψ : GoodHermitianBundle.IsPreLogLogBoundedOfOrder m N ψ) :
    GoodHermitianBundle.lelongSlopeVec k
      (fun t ↦ ψ (ToroidalConeFan.torusMonomialMap A t)) = 0 :=
  GoodHermitianBundle.lelongSlopeVec_eq_of_hasLelongSlope
    ((GoodHermitianBundle.hasLelongSlope_zero_iff k _).mpr
      (isPreLogLogBoundedOfOrder_comp_monomial hA hψ).isPreLogLogBounded)

private lemma isPreLogLogBoundedOfOrder_rescaleMetric {r N : ℕ}
    {L : GoodHermitianBundle.PreLogLogHermitianSheaf r}
    (hL : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N L.potential) (c : ℝ) :
    GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N (L.rescaleMetric c).potential := by
  rcases hL with ⟨C, hC, hb⟩
  refine ⟨C + |c|, add_nonneg hC (abs_nonneg c), fun t ht ↦ ?_⟩
  have h1 : 1 ≤ GoodHermitianBundle.logLogEnvelope r N t := by
    change 1 ≤ ∏ j : Fin r, (GoodHermitianBundle.logLogInv (t j)) ^ N
    exact Finset.one_le_prod₀ fun j _ ↦
      one_le_pow₀ (GoodHermitianBundle.one_le_logLogInv (ht j).1 (ht j).2)
  have hc : |c| ≤ |c| * GoodHermitianBundle.logLogEnvelope r N t := by nlinarith [abs_nonneg c]
  change |L.potential t + c| ≤ _
  linarith [abs_add_le (L.potential t) c, hb t ht]

private lemma isPreLogLogBoundedOfOrder_tensorPower {r N : ℕ}
    {L : GoodHermitianBundle.PreLogLogHermitianSheaf r}
    (hL : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N L.potential) (m : ℤ) :
    GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N (L.tensorPower m).potential := by
  rcases hL with ⟨C, hC, hb⟩
  refine ⟨|(m : ℝ)| * C, mul_nonneg (abs_nonneg _) hC, fun t ht ↦ ?_⟩
  change |(m : ℝ) * L.potential t| ≤ _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg _)

/-- Boundary Lelong-residue error functional
$\varepsilon(\psi, h_D) := \sum_{j < r} \frac{1}{2}\,\mathrm{slope}(\psi)_j \cdot h_D(j)$. -/
@[expose] noncomputable def boundaryLelongError (r : ℕ) (ψ : (Fin r → ℝ) → ℝ)
    (hD : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, ((1 / 2 : ℝ) * GoodHermitianBundle.lelongSlopeVec r ψ j) * hD j
/-- Every pre-log-log good Hermitian metric has identically vanishing `boundaryLelongError`. -/
theorem boundaryLelongError_eq_zero_of_isPreLogLogHermitianMetric {r : ℕ}
    {ψ : (Fin r → ℝ) → ℝ} (hψ : GoodHermitianBundle.IsPreLogLogHermitianMetric r ψ)
    (hD : Fin r → ℝ) : boundaryLelongError r ψ hD = 0 := by
  unfold boundaryLelongError
  rw [GoodHermitianBundle.lelongSlopeVec_eq_zero_of_isPreLogLogHermitianMetric hψ]; simp
/-- Every `PreLogLogHermitianSheaf` has zero `boundaryLelongError` for any boundary heights `hD`. -/
@[simp] theorem boundaryLelongError_sheaf_eq_zero {r : ℕ}
    (L : GoodHermitianBundle.PreLogLogHermitianSheaf r) (hD : Fin r → ℝ) :
    boundaryLelongError r L.potential hD = 0 :=
  boundaryLelongError_eq_zero_of_isPreLogLogHermitianMetric L.isGood hD
/-- Dominant monomial pullback of a pre-log-log potential preserves zero `boundaryLelongError`. -/
theorem boundaryLelongError_comp_monomial_eq_zero {k m N : ℕ}
    {A : Matrix (Fin k) (Fin m) ℤ} (hA : ToroidalConeFan.IsDominantBoundaryMatrix A)
    {ψ : (Fin m → ℝ) → ℝ} (hψ : GoodHermitianBundle.IsPreLogLogBoundedOfOrder m N ψ)
    (hD : Fin k → ℝ) :
    boundaryLelongError k (fun t ↦ ψ (ToroidalConeFan.torusMonomialMap A t)) hD = 0 := by
  unfold boundaryLelongError; rw [lelongSlopeVec_comp_monomial_eq_zero hA hψ]; simp
/-- Exact non-vanishing evaluation of `boundaryLelongError` on `logSingularPotential`. -/
theorem boundaryLelongError_logSingularPotential {r : ℕ} (j₀ : Fin r) (α₀ : ℝ) (hD : Fin r → ℝ) :
    boundaryLelongError r (GoodHermitianBundle.logSingularPotential r j₀ α₀) hD = α₀ * hD j₀ := by
  unfold boundaryLelongError
  rw [GoodHermitianBundle.lelongSlopeVec_eq_of_hasLelongSlope
    (GoodHermitianBundle.hasLelongSlope_logSingularPotential r j₀ α₀), Finset.sum_eq_single j₀]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro habs; exact False.elim (habs (Finset.mem_univ j₀))

/-- Multi-branch weighted toroidal Hodge--Petersson potential
$\psi_{\mathbf{w}}(t) = \sum_{j < r} (-w_j)\,\log(2\log(1/t_j))$ on $\Delta_r^{\mathrm{ll}}$. -/
@[expose] noncomputable def weightedPeterssonPotential {r : ℕ} (w : Fin r → ℤ)
    (t : Fin r → ℝ) : ℝ :=
  ∑ j : Fin r, -(w j : ℝ) * Real.log (2 * GoodHermitianBundle.logInv (t j))

private lemma weightedPeterssonPotential_slice_eq {r : ℕ} (w : Fin r → ℤ)
    (t : Fin r → ℝ) (j : Fin r) :
    (fun u : ℝ ↦ weightedPeterssonPotential w (Function.update t j u)) = fun u : ℝ ↦
      (∑ i ∈ Finset.univ.erase j,
          -(w i : ℝ) * Real.log (2 * GoodHermitianBundle.logInv (t i))) +
        GoodHermitianBundle.peterssonPotential (w j) (fun _ : Fin 1 ↦ u) := by
  funext u; unfold weightedPeterssonPotential
  change ∑ i : Fin r, -(w i : ℝ) * Real.log (2 * GoodHermitianBundle.logInv
      (Function.update t j u i)) =
    (∑ i ∈ Finset.univ.erase j, -(w i : ℝ) * Real.log (2 * GoodHermitianBundle.logInv (t i))) +
      -(w j : ℝ) * Real.log (2 * GoodHermitianBundle.logInv u)
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), Function.update_self]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

/-- **Multi-Branch Weighted Toroidal Petersson Good-Metric Theorem**: exact Poincaré radial
derivatives and Laplacians, order-`1` pre-log-log growth, `IsPreLogLogHermitianMetric` regularity,
and vanishing boundary Lelong slope. -/
theorem weightedPeterssonPotential_poincare_and_good {r : ℕ} (w : Fin r → ℤ) :
    (∀ {t : Fin r → ℝ}, GoodHermitianBundle.IsPolydiskPoint r t → ∀ j : Fin r,
        GoodHermitianBundle.poincareDeriv1 j (weightedPeterssonPotential w) t = (w j : ℝ) ∧
          GoodHermitianBundle.radialLaplacian j (weightedPeterssonPotential w) t =
            (w j : ℝ) / ((t j) ^ 2 * (GoodHermitianBundle.logInv (t j)) ^ 2) ∧
          GoodHermitianBundle.poincareDeriv2 j (weightedPeterssonPotential w) t = (w j : ℝ)) ∧
      GoodHermitianBundle.IsPreLogLogBoundedOfOrder r 1 (weightedPeterssonPotential w) ∧
      GoodHermitianBundle.IsPreLogLogHermitianMetric r (weightedPeterssonPotential w) ∧
      GoodHermitianBundle.lelongSlopeVec r (weightedPeterssonPotential w) = 0 := by
  have hupd : ∀ (k : ℤ) (t1 : Fin 1 → ℝ),
      (fun u ↦ GoodHermitianBundle.peterssonPotential k (Function.update t1 0 u)) =
        fun u ↦ GoodHermitianBundle.peterssonPotential k (fun _ : Fin 1 ↦ u) :=
    fun _ _ ↦ funext fun _ ↦ by congr 1; funext i; rw [Subsingleton.elim i 0]; simp
  have hpoinc : ∀ {t : Fin r → ℝ}, GoodHermitianBundle.IsPolydiskPoint r t → ∀ j : Fin r,
      GoodHermitianBundle.poincareDeriv1 j (weightedPeterssonPotential w) t = (w j : ℝ) ∧
        GoodHermitianBundle.radialLaplacian j (weightedPeterssonPotential w) t =
          (w j : ℝ) / ((t j) ^ 2 * (GoodHermitianBundle.logInv (t j)) ^ 2) ∧
        GoodHermitianBundle.poincareDeriv2 j (weightedPeterssonPotential w) t = (w j : ℝ) := by
    intro t ht j; let t1 : Fin 1 → ℝ := fun _ ↦ t j
    have h1 := GoodHermitianBundle.peterssonPotential_poincare_identities (w j)
      (fun _ : Fin 1 ↦ ht j)
    have hp1 : GoodHermitianBundle.radialPartial j (weightedPeterssonPotential w) t =
        GoodHermitianBundle.radialPartial 0 (GoodHermitianBundle.peterssonPotential (w j)) t1 := by
      change deriv _ (t j) = deriv _ (t1 0)
      rw [weightedPeterssonPotential_slice_eq, hupd, deriv_const_add']
    have hp2 : GoodHermitianBundle.radialPartial2 j (weightedPeterssonPotential w) t =
        GoodHermitianBundle.radialPartial2 0 (GoodHermitianBundle.peterssonPotential (w j)) t1 :=
      by change deriv (deriv _) (t j) = deriv (deriv _) (t1 0)
         rw [weightedPeterssonPotential_slice_eq, hupd, deriv_const_add']
    exact ⟨by change _ * _ * GoodHermitianBundle.radialPartial _ _ _ = _; rw [hp1]; exact h1.1,
      by change GoodHermitianBundle.radialPartial2 _ _ _ +
          GoodHermitianBundle.radialPartial _ _ _ / _ = _; rw [hp1, hp2]; exact h1.2.1,
      by change _ * _ * (GoodHermitianBundle.radialPartial2 _ _ _ +
          GoodHermitianBundle.radialPartial _ _ _ / _) = _; rw [hp1, hp2]; exact h1.2.2⟩
  have hbdd : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r 1 (weightedPeterssonPotential w) := by
    refine ⟨(∑ j : Fin r, |(w j : ℝ)|) * (Real.log 2 + 1),
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (add_nonneg (Real.log_nonneg (by norm_num)) zero_le_one), fun t ht ↦ ?_⟩
    have hterm : ∀ j : Fin r,
        |-(w j : ℝ) * Real.log (2 * GoodHermitianBundle.logInv (t j))| ≤
          |(w j : ℝ)| * (Real.log 2 + 1) * GoodHermitianBundle.logLogEnvelope r 1 t := fun j ↦ by
      have hlinv := lt_of_lt_of_le (Real.exp_pos 1)
        (GoodHermitianBundle.exp_one_le_logInv (ht j).1 (ht j).2)
      have hll_j := GoodHermitianBundle.one_le_logLogInv (ht j).1 (ht j).2
      have hll_le : GoodHermitianBundle.logLogInv (t j) ≤
          GoodHermitianBundle.logLogEnvelope r 1 t := by
        change _ ≤ ∏ i : Fin r, (GoodHermitianBundle.logLogInv (t i)) ^ 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), pow_one]
        have hrest : 1 ≤ ∏ i ∈ Finset.univ.erase j, (GoodHermitianBundle.logLogInv (t i)) ^ 1 :=
          Finset.one_le_prod₀ fun i _ ↦
            one_le_pow₀ (GoodHermitianBundle.one_le_logLogInv (ht i).1 (ht i).2)
        nlinarith
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [abs_mul, abs_neg, Real.log_mul two_ne_zero hlinv.ne',
        show Real.log (GoodHermitianBundle.logInv (t j)) = GoodHermitianBundle.logLogInv (t j) from
          rfl, abs_of_nonneg (by linarith : 0 ≤ Real.log 2 + GoodHermitianBundle.logLogInv (t j))]
      exact (mul_le_mul_of_nonneg_left (by nlinarith : Real.log 2 +
        GoodHermitianBundle.logLogInv (t j) ≤
          (Real.log 2 + 1) * GoodHermitianBundle.logLogEnvelope r 1 t)
        (abs_nonneg (w j : ℝ))).trans_eq (by ring)
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by rw [← Finset.sum_mul, ← Finset.sum_mul]))
  have hgood : GoodHermitianBundle.IsPreLogLogHermitianMetric r (weightedPeterssonPotential w) := by
    refine ⟨(GoodHermitianBundle.hasLelongSlope_zero_iff r _).mpr hbdd.isPreLogLogBounded,
      fun t ht j ↦ ?_,
      fun j ↦ (GoodHermitianBundle.isPreLogLogBoundedOfOrder_zero_of_bdd (abs_nonneg (w j : ℝ))
        fun _ ht ↦ by rw [(hpoinc ht j).1]).isPreLogLogBounded,
      fun j ↦ (GoodHermitianBundle.isPreLogLogBoundedOfOrder_zero_of_bdd (abs_nonneg (w j : ℝ))
        fun _ ht ↦ by rw [(hpoinc ht j).2.2]).isPreLogLogBounded⟩
    have hsm1 := (GoodHermitianBundle.isPreLogLogHermitianMetric_peterssonPotential (w j)).2.1
      (fun _ : Fin 1 ↦ t j) (fun _ ↦ ht j) 0
    rw [hupd] at hsm1; rw [weightedPeterssonPotential_slice_eq]
    exact ⟨fun s hs ↦ (differentiableAt_const _).add (hsm1.1 s hs),
      by rw [deriv_const_add']; exact hsm1.2⟩
  exact ⟨hpoinc, hbdd, hgood,
    GoodHermitianBundle.lelongSlopeVec_eq_zero_of_isPreLogLogHermitianMetric hgood⟩

/-- Multi-branch weighted toroidal Petersson Hermitian sheaf `PreLogLogHermitianSheaf r`. -/
@[expose] noncomputable def weightedPeterssonSheaf {r : ℕ} (w : Fin r → ℤ) (deg : ℤ) :
    GoodHermitianBundle.PreLogLogHermitianSheaf r :=
  ⟨weightedPeterssonPotential w, deg, (weightedPeterssonPotential_poincare_and_good w).2.2.1⟩

/-- Exact multi-branch curvature density, boundary-residue cancellation, and integer tensor-power
compatibility for `weightedPeterssonSheaf w deg`. -/
theorem weightedPeterssonSheaf_curvature_and_boundary_residue_cancel {r : ℕ}
    (w : Fin r → ℤ) (deg k : ℤ) (s : GoodHermitianBundle.BoundaryMeromorphicSection r) :
    (∀ t : Fin r → ℝ, GoodHermitianBundle.IsPolydiskPoint r t →
        (weightedPeterssonSheaf w deg).chernCurvatureDensity t =
          ∑ j : Fin r,
            (w j : ℝ) / (4 * Real.pi * (t j) ^ 2 * (GoodHermitianBundle.logInv (t j)) ^ 2)) ∧
      (weightedPeterssonSheaf w deg).boundaryLelongResidue = 0 ∧
      (∀ j : Fin r, GoodHermitianBundle.lelongDivisorOrder r
        (fun t ↦ -Real.log (GoodHermitianBundle.sectionNormSq
          (weightedPeterssonSheaf w deg) s t)) j = (s.sectionBoundaryOrder j : ℝ)) ∧
      weightedPeterssonSheaf (fun j ↦ k * w j) (k * deg) =
        (weightedPeterssonSheaf w deg).tensorPower k := by
  refine ⟨fun t ht ↦ ?_, (weightedPeterssonSheaf w deg).boundaryLelongResidue_eq_zero,
    (GoodHermitianBundle.poincare_lelong_preLogLog_defect_free
      (weightedPeterssonSheaf w deg) s).2.2, ?_⟩
  · change (1 / (4 * Real.pi)) *
      ∑ j : Fin r, GoodHermitianBundle.radialLaplacian j (weightedPeterssonPotential w) t = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [((weightedPeterssonPotential_poincare_and_good w).1 ht j).2.1]; ring
  · refine PreLogLogHermitianSheaf.ext (funext fun t ↦ ?_) rfl
    change weightedPeterssonPotential (fun j ↦ k * w j) t =
      (k : ℝ) * weightedPeterssonPotential w t
    unfold weightedPeterssonPotential; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

/-! ### Section 3: Main Theorem 1 — Top Good-Metric Intersection & Fan-Refinement Invariance -/

/-- Canonical `GoodMetricChernDatum d` realized by a Hodge class `ω` in `C : LogChernPairingRing R`,
a boundary Hermitian metric potential `ψ` of order `N` along `r` boundary divisors, and boundary
heights `hD`, setting `err := boundaryLelongError r ψ hD`. -/
@[expose] noncomputable def chernDatumOfHodgeClass {R : Type*} [CommRing R] [Algebra ℝ R]
    (C : LogChernPairingRing R) (d r N : ℕ) (ω : R)
    (ψ : (Fin r → ℝ) → ℝ) (hD : Fin r → ℝ) : GoodMetricChernDatum d :=
  ⟨r, N, C.geomDeg (ω ^ d),
    toroidalSelfHeight d C.arithDeg 1 ω - bgsSelfIntersection d * C.geomDeg (ω ^ d),
    boundaryLelongError r ψ hD⟩

/-- Shifting `ω` by any constant archimedean class preserves `C.geomDeg (· ^ n)` for all `n`. -/
theorem geomDeg_add_constClass_pow {R : Type*} [CommRing R] [Algebra ℝ R]
    (C : LogChernPairingRing R) (ω : R) (c : ℝ) (n : ℕ) :
    C.geomDeg ((ω + C.constClass c) ^ n) = C.geomDeg (ω ^ n) := by
  have hpow : ∀ m : ℕ, ∃ u : R, (ω + C.constClass c) ^ m = ω ^ m + u * C.constClass c := fun m ↦ by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨u, hu⟩; refine ⟨ω ^ k + u * ω, ?_⟩; rw [pow_succ, hu]
      calc (ω ^ k + u * C.constClass c) * (ω + C.constClass c)
          = ω ^ k * ω + (ω ^ k + u * ω) * C.constClass c +
              u * (C.constClass c * C.constClass c) := by ring
        _ = ω ^ (k + 1) + (ω ^ k + u * ω) * C.constClass c := by
              rw [C.constClass_mul_constClass, mul_zero, add_zero, pow_succ]
  rcases hpow n with ⟨u, hu⟩; rw [hu, map_add, C.geomDeg_mul_constClass, add_zero]

private lemma toroidalSelfHeight_zsmul_nat {A : Type*} [CommRing A] [Algebra ℝ A]
    (d k : ℕ) (deg : A →ₗ[ℝ] ℝ) (x : A) :
    toroidalSelfHeight d deg 1 ((k : ℤ) • x) = (k : ℝ) ^ (d + 1) * toroidalSelfHeight d deg 1 x :=
  by
  rw [toroidalSelfHeight_eq_pow, toroidalSelfHeight_eq_pow, one_mul, one_mul, zsmul_eq_mul,
    mul_pow, show ((k : ℤ) : A) ^ (d + 1) * x ^ (d + 1) = ((k : ℝ) ^ (d + 1)) • (x ^ (d + 1)) by
      rw [Algebra.smul_def, map_pow, map_natCast, Int.cast_natCast], map_smul, smul_eq_mul]

private lemma geomDeg_zsmul_nat {A : Type*} [CommRing A] [Algebra ℝ A]
    (C : LogChernPairingRing A) (d k : ℕ) (x : A) :
    C.geomDeg (((k : ℤ) • x) ^ d) = (k : ℝ) ^ d * C.geomDeg (x ^ d) := by
  rw [zsmul_eq_mul, mul_pow, show ((k : ℤ) : A) ^ d * x ^ d = ((k : ℝ) ^ d) • (x ^ d) by
    rw [Algebra.smul_def, map_pow, map_natCast, Int.cast_natCast], map_smul, smul_eq_mul]

/-- Exact constant-metric-twist functoriality of `chernDatumOfHodgeClass`. -/
theorem chernDatumOfHodgeClass_metricTwist {R : Type*} [CommRing R] [Algebra ℝ R]
    (C : LogChernPairingRing R) (d r N : ℕ) (ω : R)
    (L : GoodHermitianBundle.PreLogLogHermitianSheaf r) (hD : Fin r → ℝ) (c : ℝ) :
    chernDatumOfHodgeClass C d r N (ω + C.constClass c) (L.rescaleMetric c).potential hD =
      (chernDatumOfHodgeClass C d r N ω L.potential hD).metricTwist c := by
  refine GoodMetricChernBundle.ext rfl rfl (geomDeg_add_constClass_pow C ω c d) ?_ ?_
  · simp only [chernDatumOfHodgeClass, GoodMetricChernBundle.metricTwist,
      toroidalSelfHeight_metricTwist, one_mul, geomDeg_add_constClass_pow]; ring
  · simp only [chernDatumOfHodgeClass, GoodMetricChernBundle.metricTwist,
      boundaryLelongError_sheaf_eq_zero]
/-- Exact Veronese tensor-power functoriality of `chernDatumOfHodgeClass`. -/
theorem chernDatumOfHodgeClass_tensorPower {R : Type*} [CommRing R] [Algebra ℝ R]
    (C : LogChernPairingRing R) (d r N k : ℕ) (ω : R)
    (L : GoodHermitianBundle.PreLogLogHermitianSheaf r) (hD hD' : Fin r → ℝ) :
    chernDatumOfHodgeClass C d r N ((k : ℤ) • ω) (L.tensorPower (k : ℤ)).potential hD' =
      (chernDatumOfHodgeClass C d r N ω L.potential hD).tensorPower k := by
  refine GoodMetricChernBundle.ext rfl rfl (geomDeg_zsmul_nat C d k ω) ?_ ?_
  · simp only [chernDatumOfHodgeClass, GoodMetricChernBundle.tensorPower,
      toroidalSelfHeight_zsmul_nat, geomDeg_zsmul_nat]; rw [pow_succ]; ring
  · simp only [chernDatumOfHodgeClass, GoodMetricChernBundle.tensorPower,
      boundaryLelongError_sheaf_eq_zero, mul_zero]
/-- Exact finite étale cover functoriality of `chernDatumOfHodgeClass`. -/
theorem chernDatumOfHodgeClass_etaleCover {R R' : Type*} [CommRing R] [Algebra ℝ R]
    [CommRing R'] [Algebra ℝ R'] (C : LogChernPairingRing R) (C' : LogChernPairingRing R')
    (f : R →ₐ[ℝ] R') (m : ℝ)
    (hf_arith : ∀ u : R, C'.arithDeg (f u) = m * C.arithDeg u)
    (hf_geom : ∀ u : R, C'.geomDeg (f u) = m * C.geomDeg u)
    (d r r' N : ℕ) (ω : R) (L : GoodHermitianBundle.PreLogLogHermitianSheaf r)
    (L' : GoodHermitianBundle.PreLogLogHermitianSheaf r')
    (hD : Fin r → ℝ) (hD' : Fin r' → ℝ) :
    chernDatumOfHodgeClass C' d r' N (f ω) L'.potential hD' =
      (chernDatumOfHodgeClass C d r N ω L.potential hD).etaleCover r' m := by
  have hg : C'.geomDeg (f ω ^ d) = m * C.geomDeg (ω ^ d) := by rw [← map_pow f, hf_geom]
  have ha : toroidalSelfHeight d C'.arithDeg 1 (f ω) =
      m * toroidalSelfHeight d C.arithDeg 1 ω := by
    rw [toroidalSelfHeight_eq_pow, toroidalSelfHeight_eq_pow, one_mul, one_mul, ← map_pow f,
      hf_arith]
  refine GoodMetricChernBundle.ext rfl rfl hg ?_ ?_
  · simp only [chernDatumOfHodgeClass, GoodMetricChernBundle.etaleCover, hg, ha]; ring
  · simp only [chernDatumOfHodgeClass, GoodMetricChernBundle.etaleCover,
      boundaryLelongError_sheaf_eq_zero, mul_zero]

/-- **Main Theorem 1 (Good-Metric Top Arithmetic Self-Intersection, Birational Blow-Up Invariance,
Boundary-Residue Cancellation, and Metric-Twist Covariance)**: derives `D.err = 0` from
`L.boundaryLelongResidue = 0`, evaluates $\widehat{\deg}(\omega^{d+1}) =
\widehat{\deg}_{\mathrm{good}}(D)$, proves blow-up / first-order exceptional invariance, proves
defect-free Poincaré--Lelong orders, and proves metric-twist covariance preserving order `N`. -/
theorem toroidal_goodMetric_topArithIntersection_eq
    {R Rtilde : Type*} [CommRing R] [Algebra ℝ R] [CommRing Rtilde] [Algebra ℝ Rtilde]
    {d r N s : ℕ}
    (C : LogChernPairingRing R)
    (B : ToroidalBlowupPullback R Rtilde s) (hdegDown : B.degDown = C.arithDeg)
    (L : GoodHermitianBundle.PreLogLogHermitianSheaf r)
    (hL_ord : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N L.potential)
    (sec : GoodHermitianBundle.BoundaryMeromorphicSection r)
    (ω : R) (hD : Fin r → ℝ) (hvol : 0 < C.geomDeg (ω ^ d)) :
    let D := chernDatumOfHodgeClass C d r N ω L.potential hD
    let κ := toroidalSelfHeight d C.arithDeg 1 ω / C.geomDeg (ω ^ d)
    D.err = 0 ∧
      L.boundaryLelongResidue = 0 ∧
      toroidalSelfHeight d C.arithDeg 1 ω = goodMetricTopArithIntersection D ∧
      toroidalSelfHeight d C.arithDeg 1 ω = D.chowHt + bgsSelfIntersection d * D.chernVol ∧
      SatisfiesGoodChernProportionality D κ ∧
      toroidalSelfHeight d B.degUp 1 (B.pullback ω) = goodMetricTopArithIntersection D ∧
      (∀ (i : Fin (d + 1)) (e : Fin s → ℝ),
        toroidalChernHeight d B.degUp 1
          (Function.update (fun _ : Fin (d + 1) ↦ B.pullback ω) i
            (B.pullback ω + B.exceptionalCombo e)) = goodMetricTopArithIntersection D) ∧
      (∀ j : Fin r, GoodHermitianBundle.lelongDivisorOrder r
        (fun t ↦ -Real.log (GoodHermitianBundle.sectionNormSq L sec t)) j =
        (sec.sectionBoundaryOrder j : ℝ)) ∧
      (∀ c : ℝ,
        GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N (L.rescaleMetric c).potential ∧
        chernDatumOfHodgeClass C d r N (ω + C.constClass c) (L.rescaleMetric c).potential hD =
          D.metricTwist c ∧
        toroidalSelfHeight d C.arithDeg 1 (ω + C.constClass c) =
          goodMetricTopArithIntersection (D.metricTwist c)) := by
  intro D κ
  have herr : D.err = 0 := boundaryLelongError_sheaf_eq_zero L hD
  have hchow : toroidalSelfHeight d C.arithDeg 1 ω =
      D.chowHt + bgsSelfIntersection d * D.chernVol := by
    dsimp only [D, chernDatumOfHodgeClass]; ring
  have hself : toroidalSelfHeight d C.arithDeg 1 ω = goodMetricTopArithIntersection D := by
    unfold goodMetricTopArithIntersection; rw [herr, add_zero]; exact hchow
  have hprop : SatisfiesGoodChernProportionality D κ :=
    ⟨hvol, herr, by rw [← hchow]; dsimp only [κ, D, chernDatumOfHodgeClass]
                    rw [div_mul_cancel₀ _ hvol.ne']⟩
  have hpull : toroidalSelfHeight d B.degUp 1 (B.pullback ω) =
      goodMetricTopArithIntersection D := by
    rw [toroidalSelfHeight_eq_pow, one_mul, ← map_pow B.pullback, B.degUp_pullback, hdegDown,
      ← one_mul (ω ^ (d + 1)), ← toroidalSelfHeight_eq_pow]
    exact hself
  refine ⟨herr, L.boundaryLelongResidue_eq_zero, hself, hchow, hprop, hpull, fun i e ↦ ?_,
    (GoodHermitianBundle.poincare_lelong_preLogLog_defect_free L sec).2.2, fun c ↦ ?_⟩
  · rw [← map_one B.pullback,
      toroidalChernHeight_pullback_update_exceptional B d 1 (fun _ ↦ ω) i e, hdegDown]
    exact hself
  · refine ⟨isPreLogLogBoundedOfOrder_rescaleMetric hL_ord c,
      chernDatumOfHodgeClass_metricTwist C d r N ω L hD c, ?_⟩
    have htw := toroidalSelfHeight_metricTwist C d 1 ω c
    rw [one_mul, hself] at htw; exact htw.trans (metricTwist_covariance c D κ).1.symm

/-- **Isometric Toroidal Fan-Refinement Invariance for Arbitrary Boundary Twists**:
for any isometric toroidal fan-refinement morphism `ρ : ToroidalRefinementMorphism d m m'`,
any `D : GoodMetricChernDatum d`, any weight `k : ℤ`, and any boundary twist `c : Fin m → ℝ`,
both the top arithmetic height and geometric top degree are invariant under `ρ.pullbackBoundary c`
via `ρ.pullback_isometry`, `ρ.pullbackBoundary c` is orthogonal to `ρ.exceptionalDivisor`, and at
`c = 0` the pure untwisted height equals `goodMetricTopArithIntersection D`. -/
theorem toroidal_fanRefinement_twist_invariant {d m m' : ℕ}
    (ρ : ToroidalRefinementMorphism d m m') (D : GoodMetricChernDatum d) (k : ℤ)
    (c : Fin m → ℝ) :
    toroidalTopArithmeticHeight (d := d) ρ.targetMatrix
        (goodMetricTopArithIntersection D) k (ρ.pullbackBoundary c) =
      toroidalTopArithmeticHeight (d := d) ρ.sourceMatrix
        (goodMetricTopArithIntersection D) k c ∧
      toroidalTopGeometricDegree (d := d) ρ.targetMatrix D.chernVol k (ρ.pullbackBoundary c) =
        toroidalTopGeometricDegree (d := d) ρ.sourceMatrix D.chernVol k c ∧
      dotProduct (ρ.pullbackBoundary c) (ρ.targetMatrix.mulVec ρ.exceptionalDivisor) = 0 ∧
      toroidalTopArithmeticHeight (d := d) ρ.targetMatrix
        (goodMetricTopArithIntersection D) 1 (ρ.pullbackBoundary 0) =
        goodMetricTopArithIntersection D :=
  ⟨(toroidal_fan_refinement_height_invariant ρ (goodMetricTopArithIntersection D) k c).1,
    (toroidal_fan_refinement_volume_invariant ρ D.chernVol k c).1,
    ρ.pullback_orthog_exceptional c,
    by rw [(toroidal_fan_refinement_height_invariant ρ (goodMetricTopArithIntersection D) 1 0).2,
        toroidalTopArithmeticHeight_pure, Int.cast_one, one_pow, one_mul]⟩

/-- **Monomial Fan-Refinement Good-Metric Invariance**: pulling back a fixed-order pre-log-log
sheaf `L` along a dominant boundary monomial matrix `A : Matrix (Fin r') (Fin r) ℤ` preserves
pre-log-log growth (order `r * N`), vanishing Lelong slope, vanishing `boundaryLelongError`, and
leaves `goodMetricTopArithIntersection` of the realized datum strictly invariant. -/
theorem toroidal_monomialRefinement_goodMetric_invariant
    {R : Type*} [CommRing R] [Algebra ℝ R] {d r r' N : ℕ}
    (C : LogChernPairingRing R) (ω : R)
    (A : Matrix (Fin r') (Fin r) ℤ) (hA : ToroidalConeFan.IsDominantBoundaryMatrix A)
    (L : GoodHermitianBundle.PreLogLogHermitianSheaf r)
    (hL_ord : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N L.potential)
    (hD : Fin r → ℝ) (hD' : Fin r' → ℝ) :
    let ψ' := fun t ↦ L.potential (ToroidalConeFan.torusMonomialMap A t)
    GoodHermitianBundle.IsPreLogLogBoundedOfOrder r' (r * N) ψ' ∧
      GoodHermitianBundle.lelongSlopeVec r' ψ' = 0 ∧
      boundaryLelongError r' ψ' hD' = 0 ∧
      goodMetricTopArithIntersection (chernDatumOfHodgeClass C d r' (r * N) ω ψ' hD') =
        goodMetricTopArithIntersection (chernDatumOfHodgeClass C d r N ω L.potential hD) := by
  intro ψ'
  have herr' : boundaryLelongError r' ψ' hD' = 0 :=
    boundaryLelongError_comp_monomial_eq_zero hA hL_ord hD'
  refine ⟨isPreLogLogBoundedOfOrder_comp_monomial hA hL_ord,
    lelongSlopeVec_comp_monomial_eq_zero hA hL_ord, herr', ?_⟩
  unfold goodMetricTopArithIntersection chernDatumOfHodgeClass; dsimp only
  rw [herr', boundaryLelongError_sheaf_eq_zero]

/-- **Bézout Boundary-Residue Cancellation Equivalence for Good Metrics**: whenever
`A.lelongResidue` equals the analytic boundary Lelong residue `(1 / 2) * lelongSlopeVec r ψ`,
the Bézout anomaly equals `boundaryLelongError r ψ hD`, naive Bézout holds if and only if
`boundaryLelongError r ψ hD = 0`, and every pre-log-log good metric forces exact cancellation. -/
theorem toroidal_goodMetric_bezout_residue_cancel {R : Type*} [CommRing R] [Algebra ℝ R]
    {v r : ℕ} (A : AnomalousLelongSection R v r) (m : ℕ) (deg : R →ₗ[ℝ] ℝ)
    (Lprev : Fin (m + 1) → R) (ψ : (Fin r → ℝ) → ℝ)
    (hres : ∀ ρ : Fin r,
      A.lelongResidue ρ = (1 / 2 : ℝ) * GoodHermitianBundle.lelongSlopeVec r ψ ρ) :
    let hD : Fin r → ℝ := fun ρ ↦ toroidalChernHeight m deg (A.boundaryDivisor ρ) Lprev
    toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev A.naiveBundle) -
        A.naiveBezoutRHS m deg Lprev = boundaryLelongError r ψ hD ∧
      (toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev A.naiveBundle) =
          A.naiveBezoutRHS m deg Lprev ↔ boundaryLelongError r ψ hD = 0) ∧
      (GoodHermitianBundle.IsPreLogLogHermitianMetric r ψ →
        toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev A.naiveBundle) =
          A.naiveBezoutRHS m deg Lprev) := by
  intro hD
  have hsum : (∑ ρ : Fin r, A.lelongResidue ρ * hD ρ) = boundaryLelongError r ψ hD := by
    unfold boundaryLelongError; exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hres ρ]
  have hdef := (toroidalChernHeight_anomalous_defect A m deg Lprev).trans hsum
  have hiff : toroidalChernHeight (m + 1) deg 1 (Fin.snoc Lprev A.naiveBundle) =
      A.naiveBezoutRHS m deg Lprev ↔ boundaryLelongError r ψ hD = 0 := by
    rw [naive_bezout_eq_iff_lelong_orthogonality A m deg Lprev, hsum]
  exact ⟨hdef, hiff, fun hgood ↦ hiff.mpr
    (boundaryLelongError_eq_zero_of_isPreLogLogHermitianMetric hgood hD)⟩

/-! ### Section 4: Main Theorem 2 — Mumford Proportionality Arithmetic Volume Scaling -/

/-- **Main Theorem 2 (Mumford Proportionality Arithmetic Volume Scaling Under Tensor Powers and
Finite Étale Volume Covers)**: without assuming `SatisfiesGoodChernProportionality` or `err = 0`,
proves exact cover and Veronese tensor-power functoriality, universal slope invariance across
`f : R →ₐ[ℝ] R'`, order-`N` preservation, and `m * k ^ (d + 1)` volume/height scaling. -/
theorem mumfordProportionality_arithVolume_scale
    {R R' : Type*} [CommRing R] [Algebra ℝ R] [CommRing R'] [Algebra ℝ R']
    {d r r' N : ℕ} (C : LogChernPairingRing R) (C' : LogChernPairingRing R')
    (f : R →ₐ[ℝ] R') {m : ℝ} (hm : 0 < m)
    (hf_arith : ∀ u : R, C'.arithDeg (f u) = m * C.arithDeg u)
    (hf_geom : ∀ u : R, C'.geomDeg (f u) = m * C.geomDeg u)
    (ω : R) (L : GoodHermitianBundle.PreLogLogHermitianSheaf r)
    (hL_ord : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N L.potential)
    (L' : GoodHermitianBundle.PreLogLogHermitianSheaf r')
    (hL'_ord : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r' N L'.potential)
    (hD : Fin r → ℝ) (hD' : Fin r' → ℝ) (hvol : 0 < C.geomDeg (ω ^ d)) (k : ℕ) :
    let D := chernDatumOfHodgeClass C d r N ω L.potential hD
    let D' := chernDatumOfHodgeClass C' d r' N (f ω) L'.potential hD'
    let κ := toroidalSelfHeight d C.arithDeg 1 ω / C.geomDeg (ω ^ d)
    D' = D.etaleCover r' m ∧
      chernDatumOfHodgeClass C d r N ((k : ℤ) • ω) (L.tensorPower (k : ℤ)).potential hD =
        D.tensorPower k ∧
      chernDatumOfHodgeClass C' d r' N ((k : ℤ) • f ω) (L'.tensorPower (k : ℤ)).potential hD' =
        D'.tensorPower k ∧
      GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N (L.tensorPower (k : ℤ)).potential ∧
      GoodHermitianBundle.IsPreLogLogBoundedOfOrder r' N (L'.tensorPower (k : ℤ)).potential ∧
      SatisfiesGoodChernProportionality D κ ∧ SatisfiesGoodChernProportionality D' κ ∧
      goodMetricTopArithIntersection D' / D'.chernVol =
        goodMetricTopArithIntersection D / D.chernVol ∧
      (D.tensorPower k).chernVol = (k : ℝ) ^ d * D.chernVol ∧
      goodMetricTopArithIntersection (D.tensorPower k) =
        (k : ℝ) ^ (d + 1) * goodMetricTopArithIntersection D ∧
      toroidalSelfHeight d C.arithDeg 1 ((k : ℤ) • ω) = (k : ℝ) ^ (d + 1) * (κ * D.chernVol) ∧
      goodMetricArithVolume (D.tensorPower k) = (k : ℝ) ^ (d + 1) * goodMetricArithVolume D ∧
      D'.chernVol = m * D.chernVol ∧
      goodMetricTopArithIntersection D' = m * goodMetricTopArithIntersection D ∧
      toroidalSelfHeight d C'.arithDeg 1 (f ω) = m * (κ * D.chernVol) ∧
      C'.geomDeg (f ω ^ d) = m * D.chernVol ∧
      goodMetricArithVolume D' = m * goodMetricArithVolume D ∧
      goodMetricTopArithIntersection (D'.tensorPower k) =
        m * (k : ℝ) ^ (d + 1) * (κ * D.chernVol) ∧
      toroidalSelfHeight d C'.arithDeg 1 ((k : ℤ) • f ω) =
        m * (k : ℝ) ^ (d + 1) * (κ * D.chernVol) ∧
      goodMetricArithVolume (D'.tensorPower k) =
        m * (k : ℝ) ^ (d + 1) * goodMetricArithVolume D ∧
      (1 ≤ k →
        SatisfiesGoodChernProportionality (D.tensorPower k) ((k : ℝ) * κ) ∧
        SatisfiesGoodChernProportionality (D'.tensorPower k) ((k : ℝ) * κ) ∧
        goodMetricTopArithIntersection (D'.tensorPower k) / (D'.tensorPower k).chernVol =
          (k : ℝ) * κ) := by
  intro D D' κ
  have herr : D.err = 0 := boundaryLelongError_sheaf_eq_zero L hD
  have hself : toroidalSelfHeight d C.arithDeg 1 ω = goodMetricTopArithIntersection D := by
    unfold goodMetricTopArithIntersection; rw [herr, add_zero]
    dsimp only [D, chernDatumOfHodgeClass]; ring
  have hprop : SatisfiesGoodChernProportionality D κ :=
    ⟨hvol, herr, by dsimp only [κ, D, chernDatumOfHodgeClass]
                    rw [sub_add_cancel, div_mul_cancel₀ _ hvol.ne']⟩
  have htop := (goodMetricTopArithIntersection_eq_of_proportionality hprop).2
  have hD'_eq : D' = D.etaleCover r' m :=
    chernDatumOfHodgeClass_etaleCover C C' f m hf_arith hf_geom d r r' N ω L L' hD hD'
  have hcov_prop : SatisfiesGoodChernProportionality D' κ :=
    hD'_eq ▸ satisfiesGoodChernProportionality_etaleCover hm hprop
  have hf_self : toroidalSelfHeight d C'.arithDeg 1 (f ω) = m * (κ * D.chernVol) := by
    rw [toroidalSelfHeight_eq_pow, one_mul, ← map_pow f, hf_arith,
      ← one_mul (ω ^ (d + 1)), ← toroidalSelfHeight_eq_pow, hself, htop]
  refine ⟨hD'_eq, chernDatumOfHodgeClass_tensorPower C d r N k ω L hD hD,
    chernDatumOfHodgeClass_tensorPower C' d r' N k (f ω) L' hD' hD',
    isPreLogLogBoundedOfOrder_tensorPower hL_ord k,
    isPreLogLogBoundedOfOrder_tensorPower hL'_ord k, hprop, hcov_prop,
    (proportionality_slope_eq_div hcov_prop).trans (proportionality_slope_eq_div hprop).symm,
    rfl, goodMetricTopArithIntersection_tensorPower k D,
    by rw [toroidalSelfHeight_zsmul_nat, hself, htop], goodMetricArithVolume_tensorPower k D,
    by rw [hD'_eq]; rfl, by rw [hD'_eq, goodMetricTopArithIntersection_etaleCover],
    hf_self, by rw [← map_pow f, hf_geom]; rfl,
    by rw [hD'_eq, goodMetricArithVolume_etaleCover r' hm.le],
    by rw [hD'_eq, goodMetricTopArithIntersection_tensorPower,
        goodMetricTopArithIntersection_etaleCover, htop]; ring,
    by rw [toroidalSelfHeight_zsmul_nat, hf_self]; ring,
    by rw [hD'_eq, goodMetricArithVolume_tensorPower, goodMetricArithVolume_etaleCover r' hm.le]
       ring,
    fun hk ↦ ⟨satisfiesGoodChernProportionality_tensorPower hk hprop,
      satisfiesGoodChernProportionality_tensorPower hk hcov_prop,
      proportionality_slope_eq_div (satisfiesGoodChernProportionality_tensorPower hk hcov_prop)⟩⟩

/-- **Universal Mumford Proportionality Across a Finite Étale Covering Tower**:
for an arbitrary family `i : ι` of finite étale covers over `(C, ω, L)` with order-`N` pre-log-log
sheaves `Lcov i`, every level `i` and tensor power `k ≥ 1` preserves order `N` and shares the exact
universal base slope `k * κ` and cover-degree-normalized arithmetic volume. -/
theorem mumfordProportionality_etaleTower_universal_slope
    {ι : Type*} {R : Type*} [CommRing R] [Algebra ℝ R]
    {Rcov : ι → Type*} [∀ i, CommRing (Rcov i)] [∀ i, Algebra ℝ (Rcov i)]
    {d r N : ℕ} (C : LogChernPairingRing R) (ω : R)
    (L : GoodHermitianBundle.PreLogLogHermitianSheaf r)
    (hL_ord : GoodHermitianBundle.IsPreLogLogBoundedOfOrder r N L.potential)
    (hD : Fin r → ℝ) (hvol : 0 < C.geomDeg (ω ^ d))
    (Ccov : ∀ i, LogChernPairingRing (Rcov i))
    (fcov : ∀ i, R →ₐ[ℝ] Rcov i) (degCov : ι → ℝ) (hdeg : ∀ i, 0 < degCov i)
    (hf_arith : ∀ i (u : R), (Ccov i).arithDeg (fcov i u) = degCov i * C.arithDeg u)
    (hf_geom : ∀ i (u : R), (Ccov i).geomDeg (fcov i u) = degCov i * C.geomDeg u)
    (rcov : ι → ℕ) (Lcov : ∀ i, GoodHermitianBundle.PreLogLogHermitianSheaf (rcov i))
    (hLcov_ord : ∀ i, GoodHermitianBundle.IsPreLogLogBoundedOfOrder (rcov i) N (Lcov i).potential)
    (hDcov : ∀ i, Fin (rcov i) → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let Dcov : ι → GoodMetricChernDatum d := fun i ↦
      chernDatumOfHodgeClass (Ccov i) d (rcov i) N (fcov i ω) (Lcov i).potential (hDcov i)
    let κ := toroidalSelfHeight d C.arithDeg 1 ω / C.geomDeg (ω ^ d)
    (∀ i, GoodHermitianBundle.IsPreLogLogBoundedOfOrder (rcov i) N
        ((Lcov i).tensorPower (k : ℤ)).potential) ∧
      (∀ i, SatisfiesGoodChernProportionality ((Dcov i).tensorPower k) ((k : ℝ) * κ)) ∧
      (∀ i j,
        goodMetricTopArithIntersection ((Dcov i).tensorPower k) /
            ((Dcov i).tensorPower k).chernVol =
          goodMetricTopArithIntersection ((Dcov j).tensorPower k) /
            ((Dcov j).tensorPower k).chernVol) ∧
      (∀ i j,
        goodMetricTopArithIntersection ((Dcov i).tensorPower k) / degCov i =
          goodMetricTopArithIntersection ((Dcov j).tensorPower k) / degCov j) := by
  intro Dcov κ
  have hsc : ∀ i,
      GoodHermitianBundle.IsPreLogLogBoundedOfOrder (rcov i) N
        ((Lcov i).tensorPower (k : ℤ)).potential ∧
      SatisfiesGoodChernProportionality ((Dcov i).tensorPower k) ((k : ℝ) * κ) ∧
      goodMetricTopArithIntersection ((Dcov i).tensorPower k) /
        ((Dcov i).tensorPower k).chernVol = (k : ℝ) * κ ∧
      goodMetricTopArithIntersection ((Dcov i).tensorPower k) =
        degCov i * (k : ℝ) ^ (d + 1) * (κ * C.geomDeg (ω ^ d)) := fun i ↦ by
    rcases mumfordProportionality_arithVolume_scale C (Ccov i) (fcov i) (hdeg i)
        (hf_arith i) (hf_geom i) ω L hL_ord (Lcov i) (hLcov_ord i) hD (hDcov i) hvol k with
      ⟨_, _, _, _, hord_i, _, _, _, _, _, _, _, _, _, _, _, _, htop_i, _, _, hpos_i⟩
    rcases hpos_i hk with ⟨_, hprop_i, hdiv_i⟩
    exact ⟨hord_i, hprop_i, hdiv_i, htop_i⟩
  refine ⟨fun i ↦ (hsc i).1, fun i ↦ (hsc i).2.1,
    fun i j ↦ (hsc i).2.2.1.trans (hsc j).2.2.1.symm, fun i j ↦ ?_⟩
  rw [(hsc i).2.2.2, (hsc j).2.2.2, mul_assoc, mul_assoc,
    mul_div_cancel_left₀ _ (hdeg i).ne', mul_div_cancel_left₀ _ (hdeg j).ne']

/-- Standalone datum-only Mumford proportionality scaling corollary under `tensorPower` and
`etaleCover` (requiring no ambient Chow ring). -/
theorem goodMetricChernDatum_power_cover_scale {d r' : ℕ}
    {D : GoodMetricChernDatum d} {κ m : ℝ} (hm : 0 < m)
    (hprop : SatisfiesGoodChernProportionality D κ) {k : ℕ} (hk : 1 ≤ k) :
    SatisfiesGoodChernProportionality ((D.etaleCover r' m).tensorPower k) ((k : ℝ) * κ) ∧
      ((D.etaleCover r' m).tensorPower k).chernVol = m * (k : ℝ) ^ d * D.chernVol ∧
      goodMetricTopArithIntersection ((D.etaleCover r' m).tensorPower k) =
        m * (k : ℝ) ^ (d + 1) * (κ * D.chernVol) ∧
      goodMetricArithVolume ((D.etaleCover r' m).tensorPower k) =
        m * (k : ℝ) ^ (d + 1) * goodMetricArithVolume D := by
  have hcomb := satisfiesGoodChernProportionality_tensorPower hk
    (satisfiesGoodChernProportionality_etaleCover (r' := r') hm hprop)
  have htop := (goodMetricTopArithIntersection_eq_of_proportionality hprop).2
  refine ⟨hcomb, by simp only [GoodMetricChernBundle.tensorPower, GoodMetricChernBundle.etaleCover]
                    ring,
    by rw [goodMetricTopArithIntersection_tensorPower, goodMetricTopArithIntersection_etaleCover,
        htop]; ring,
    by rw [goodMetricArithVolume_tensorPower, goodMetricArithVolume_etaleCover r' hm.le]; ring⟩

/-- **Hilbert--Shimura Toroidal Volume Bridge**: canonical `GoodMetricChernDatum 2` from an
untwisted `BailyBorelPullbackSheaf`, with `err` given by the analytic `boundaryLelongError` of the
weight-`w` Petersson potential. -/
@[expose] noncomputable def hilbertBailyBorelDatum {m : ℕ} (C : HirzebruchCuspChain m)
    (ν : ℚ) (hν : 0 < ν) (hBB₁ : ℝ) (w : ℕ) : GoodMetricChernDatum 2 :=
  ⟨m, 1,
    (BailyBorelPullbackSheaf.purePullback C ν hν hBB₁ (w : ℤ)).geometricSelfIntersection,
    (w : ℝ) ^ 3 * hBB₁ - bgsSelfIntersection 2 *
      (BailyBorelPullbackSheaf.purePullback C ν hν hBB₁ (w : ℤ)).geometricSelfIntersection,
    boundaryLelongError m (weightedPeterssonPotential (fun _ ↦ (w : ℤ))) (fun _ ↦ 1)⟩

/-- Exact proportionality, coupled isometric fan-refinement invariance (`ρ.sourceMatrix =
C.realMatrix`) for arbitrary boundary twists `c : Fin m → ℝ`, strict negative-definite twist drop
for `c ≠ 0`, and $d_{\mathrm{cov}} (k w)^3$ scaling of `hilbertBailyBorelDatum`. -/
theorem hilbertShimura_goodMetricDatum_scale {m m' : ℕ} (C : HirzebruchCuspChain m)
    (ρ : ToroidalRefinementMorphism 2 m m') (hρ : ρ.sourceMatrix = C.realMatrix)
    (ν : ℚ) (hν : 0 < ν) (hBB₁ : ℝ)
    {w k degCov : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) (hd : 1 ≤ degCov) :
    let D := hilbertBailyBorelDatum C ν hν hBB₁ w
    let κ : ℝ := (w : ℝ) * hBB₁ / (2 * (ν : ℝ))
    D.chernVol = 2 * (w : ℝ) ^ 2 * (ν : ℝ) ∧
      D.err = 0 ∧
      SatisfiesGoodChernProportionality D κ ∧
      (∀ c : Fin m → ℝ,
        toroidalTopArithmeticHeight (d := 2) ρ.targetMatrix hBB₁ (w : ℤ) (ρ.pullbackBoundary c) =
          toroidalTopArithmeticHeight (d := 2) C.realMatrix hBB₁ (w : ℤ) c ∧
        toroidalTopGeometricDegree (d := 2) ρ.targetMatrix (2 * (ν : ℝ)) (w : ℤ)
            (ρ.pullbackBoundary c) =
          BailyBorelPullbackSheaf.geometricSelfIntersection
            ((BailyBorelPullbackSheaf.purePullback C ν hν hBB₁ (w : ℤ)).twistByBoundary c)) ∧
      (∀ c : Fin m → ℝ, c ≠ 0 →
        toroidalTopArithmeticHeight (d := 2) ρ.targetMatrix hBB₁ (w : ℤ) (ρ.pullbackBoundary c) <
          goodMetricTopArithIntersection D) ∧
      goodMetricTopArithIntersection D =
        toroidalTopArithmeticHeight (d := 2) ρ.targetMatrix hBB₁ (w : ℤ)
          (ρ.pullbackBoundary 0) ∧
      goodMetricTopArithIntersection ((D.etaleCover m' (degCov : ℝ)).tensorPower k) =
        (degCov : ℝ) * ((k * w : ℕ) : ℝ) ^ 3 * hBB₁ ∧
      SatisfiesGoodChernProportionality ((D.etaleCover m' (degCov : ℝ)).tensorPower k)
        ((k : ℝ) * κ) := by
  intro D κ
  have hvol : D.chernVol = 2 * (w : ℝ) ^ 2 * (ν : ℝ) := by
    simpa [D, hilbertBailyBorelDatum] using
      (mumford_hilbert_volume_proportionality C ν hν hBB₁ (w : ℤ)).1
  have herr : D.err = 0 := boundaryLelongError_eq_zero_of_isPreLogLogHermitianMetric
    (weightedPeterssonPotential_poincare_and_good (fun _ : Fin m ↦ (w : ℤ))).2.2.1 _
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hprop : SatisfiesGoodChernProportionality D κ := by
    refine ⟨by rw [hvol]; positivity, herr, ?_⟩
    change (w : ℝ) ^ 3 * hBB₁ - bgsSelfIntersection 2 * D.chernVol +
      bgsSelfIntersection 2 * D.chernVol = κ * D.chernVol
    rw [sub_add_cancel, hvol]; dsimp only [κ]; field_simp [hν_pos.ne']
  have htop_D : goodMetricTopArithIntersection D = (w : ℝ) ^ 3 * hBB₁ := by
    unfold goodMetricTopArithIntersection; rw [herr, add_zero]
    dsimp only [D, hilbertBailyBorelDatum]; ring
  have htwist : ∀ c : Fin m → ℝ,
      toroidalTopArithmeticHeight (d := 2) ρ.targetMatrix hBB₁ (w : ℤ) (ρ.pullbackBoundary c) =
        toroidalTopArithmeticHeight (d := 2) C.realMatrix hBB₁ (w : ℤ) c ∧
      toroidalTopGeometricDegree (d := 2) ρ.targetMatrix (2 * (ν : ℝ)) (w : ℤ)
          (ρ.pullbackBoundary c) =
        BailyBorelPullbackSheaf.geometricSelfIntersection
          ((BailyBorelPullbackSheaf.purePullback C ν hν hBB₁ (w : ℤ)).twistByBoundary c) :=
    fun c ↦ by
      refine ⟨by rw [(toroidal_fan_refinement_height_invariant ρ hBB₁ (w : ℤ) c).1, hρ], ?_⟩
      rw [(toroidal_fan_refinement_volume_invariant ρ (2 * (ν : ℝ)) (w : ℤ) c).1, hρ]
      change ((w : ℤ) : ℝ) ^ 2 * (2 * (ν : ℝ)) + dotProduct c (C.realMatrix.mulVec c) =
        2 * (ν : ℝ) * (w : ℝ) * (w : ℝ) +
          dotProduct ((0 : Fin m → ℝ) + c) ((hirzebruchChainRealMatrix C.selfNeg).mulVec (0 + c))
      rw [zero_add, Int.cast_natCast]
      change _ = 2 * (ν : ℝ) * (w : ℝ) * (w : ℝ) + dotProduct c (C.realMatrix.mulVec c); ring
  have hdrop : ∀ c : Fin m → ℝ, c ≠ 0 →
      toroidalTopArithmeticHeight (d := 2) ρ.targetMatrix hBB₁ (w : ℤ) (ρ.pullbackBoundary c) <
        goodMetricTopArithIntersection D := fun c hc ↦ by
    rw [(htwist c).1, htop_D]
    change ((w : ℤ) : ℝ) ^ 3 * hBB₁ + C.quadForm c < (w : ℝ) ^ 3 * hBB₁
    rw [Int.cast_natCast]; linarith [C.quadForm_neg_of_ne_zero hc]
  have hfan0 : toroidalTopArithmeticHeight (d := 2) ρ.targetMatrix hBB₁ (w : ℤ)
      (ρ.pullbackBoundary 0) = (w : ℝ) ^ 3 * hBB₁ := by
    rw [(toroidal_fan_refinement_height_invariant ρ hBB₁ (w : ℤ) 0).2,
      toroidalTopArithmeticHeight_pure, Int.cast_natCast]
  have hd_pos : (0 : ℝ) < (degCov : ℝ) := by exact_mod_cast hd
  have hsc := goodMetricChernDatum_power_cover_scale (r' := m') hd_pos hprop hk
  refine ⟨hvol, herr, hprop, htwist, hdrop, htop_D.trans hfan0.symm, ?_, hsc.1⟩
  rw [hsc.2.2.1, ← (goodMetricTopArithIntersection_eq_of_proportionality hprop).2, htop_D,
    Nat.cast_mul, mul_pow]; ring

/-! ### Section 5: Concrete Closed Ground Witnesses and Sharpness Counterexamples -/

/-- Scaled `SurfaceLogChowRing` pairing modeling a degree-`m` finite étale cover of a synthetic
algebraic arithmetic surface (`arithDeg := m • deg`, `geomDeg := m • geomDeg`). -/
@[expose] noncomputable def scaledSurfaceLogChernPairing (m : ℝ) :
    LogChernPairingRing SurfaceLogChowRing where
  arithDeg := m • surfaceLogChernPairing.arithDeg
  geomDeg := m • surfaceLogChernPairing.geomDeg
  constClass := surfaceLogChernPairing.constClass
  constClass_smul := surfaceLogChernPairing.constClass_smul
  constClass_mul_constClass := surfaceLogChernPairing.constClass_mul_constClass
  geomDeg_mul_constClass u c := by
    simp only [LinearMap.smul_apply, surfaceLogChernPairing.geomDeg_mul_constClass, smul_zero]
  arithDeg_mul_constClass u c := by
    simp only [LinearMap.smul_apply, surfaceLogChernPairing.arithDeg_mul_constClass, smul_eq_mul]
    ring

/-- Concrete weight-`12` modular-curve `GoodMetricChernDatum 1` on $\mathcal{X}(1)$ realized inside
the synthetic algebraic ring `SurfaceLogChowRing` via `ω₁₂ = ⟨0, 1/2, 0, 0, 0, 0⟩` and the
weight-`12` Petersson sheaf `weightedPeterssonSheaf ![12] 1` (distinct from Kühn's transcendental
$\zeta'(-1)$ modular-curve height). -/
@[expose] noncomputable def modularCurveSL2ZDatum : GoodMetricChernDatum 1 :=
  chernDatumOfHodgeClass surfaceLogChernPairing 1 modularSurfaceSL2Z.numCusps 1
    ⟨0, 1 / 2, 0, 0, 0, 0⟩ (weightedPeterssonSheaf ![12] 1).potential ![1]

/-- **Ground Witness 1 (Weight-12 Modular Covers in Synthetic `SurfaceLogChowRing`, $d = 1$)**:
closed `0`-binder witness exercising `mumfordProportionality_arithVolume_scale` on two separate
branched/orbifold covers $\mathcal{X}(2) \to \mathcal{X}(1) \leftarrow \mathcal{X}_1(5)$
(degrees `6, 12`; cusp counts `3, 4`), matching `peterssonCurvatureIntegral 12 = 1, 6, 12`,
universal slope `3 / 4`, tensor-square scaling `18`, and Ramanujan's weight-`12` order-`1`
cusp section `ramanujanCuspModelSection` (synthetic height, distinct from Kühn's $\zeta'(-1)$). -/
theorem modularCurve_goodMetricChern_eval_dimOne :
    let ω₁₂ : SurfaceLogChowRing := ⟨0, 1 / 2, 0, 0, 0, 0⟩
    let L₁ := weightedPeterssonSheaf ![12] 1
    let L₂ := weightedPeterssonSheaf (fun _ : Fin modularSurfaceGammaTwo.numCusps ↦ (12 : ℤ)) 6
    let L₅ := weightedPeterssonSheaf (fun _ : Fin modularSurfaceGamma1Five.numCusps ↦ (12 : ℤ)) 12
    let D₁ := modularCurveSL2ZDatum
    let D₂ := chernDatumOfHodgeClass (scaledSurfaceLogChernPairing 6) 1
      modularSurfaceGammaTwo.numCusps 1 ω₁₂ L₂.potential (fun _ ↦ 1)
    let D₅ := chernDatumOfHodgeClass (scaledSurfaceLogChernPairing 12) 1
      modularSurfaceGamma1Five.numCusps 1 ω₁₂ L₅.potential (fun _ ↦ 1)
    D₁.chernVol = modularSurfaceSL2Z.peterssonCurvatureIntegral 12 ∧ D₁.chernVol = 1 ∧ D₁.err = 0 ∧
      SatisfiesGoodChernProportionality D₁ (3 / 4) ∧
      goodMetricTopArithIntersection D₁ = 3 / 4 ∧ goodMetricArithVolume D₁ = 3 / 4 ∧
      D₂ = D₁.etaleCover modularSurfaceGammaTwo.numCusps 6 ∧
      D₂.chernVol = modularSurfaceGammaTwo.peterssonCurvatureIntegral 12 ∧
      SatisfiesGoodChernProportionality D₂ (3 / 4) ∧ goodMetricTopArithIntersection D₂ = 9 / 2 ∧
      D₅ = D₁.etaleCover modularSurfaceGamma1Five.numCusps 12 ∧
      D₅.chernVol = modularSurfaceGamma1Five.peterssonCurvatureIntegral 12 ∧
      goodMetricTopArithIntersection D₂ / D₂.chernVol =
        goodMetricTopArithIntersection D₅ / D₅.chernVol ∧
      goodMetricTopArithIntersection (D₂.tensorPower 2) = 18 ∧
      goodMetricArithVolume (D₂.tensorPower 2) = 18 ∧
      L₁.boundaryLelongResidue = 0 ∧
      GoodHermitianBundle.lelongDivisorOrder 1
        (fun t ↦ -Real.log (GoodHermitianBundle.sectionNormSq L₁ ramanujanCuspModelSection t)) 0 =
        1 := by
  intro ω₁₂ L₁ L₂ L₅ D₁ D₂ D₅
  have hdeg12 : ∀ S : ModularCurveSurface,
      S.peterssonCurvatureIntegral 12 = (S.levelIndex : ℝ) := fun S ↦ by
    rw [peterssonCurvatureIntegral_eq_modularBundleDegree, S.modularBundleDegree_twelve]; norm_num
  have hgeom12 : surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1) = 1 := by
    rw [pow_one]; change 2 * (1 / 2 : ℝ) + 0 = 1; norm_num
  have harith12 : toroidalSelfHeight 1 surfaceLogChernPairing.arithDeg 1 ω₁₂ = 3 / 4 := by
    rw [toroidalSelfHeight_eq_pow, one_mul, sq]
    change (SurfaceLogChowRing.mulOp ω₁₂ ω₁₂).deg2 = 3 / 4; norm_num [ω₁₂]
  have hκ : toroidalSelfHeight 1 surfaceLogChernPairing.arithDeg 1 ω₁₂ /
      surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1) = 3 / 4 := by rw [harith12, hgeom12]; norm_num
  have hvol_pos : 0 < surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1) := by rw [hgeom12]; norm_num
  rcases mumfordProportionality_arithVolume_scale surfaceLogChernPairing
      (scaledSurfaceLogChernPairing 6) (AlgHom.id ℝ SurfaceLogChowRing) (by norm_num : (0 : ℝ) < 6)
      (fun _ ↦ rfl) (fun _ ↦ rfl) ω₁₂ L₁ (weightedPeterssonPotential_poincare_and_good ![12]).2.1
      L₂ (weightedPeterssonPotential_poincare_and_good
        (fun _ : Fin modularSurfaceGammaTwo.numCusps ↦ (12 : ℤ))).2.1 ![1] (fun _ ↦ 1)
      hvol_pos 2 with
    ⟨hD2_eq, _, _, _, _, hp1, hp2, hdiv2, _, _, _, _, hvol2, htop2, _, _, _, htop2_sq, _, hvol2_sq,
      _⟩
  rcases mumfordProportionality_arithVolume_scale surfaceLogChernPairing
      (scaledSurfaceLogChernPairing 12) (AlgHom.id ℝ SurfaceLogChowRing)
      (by norm_num : (0 : ℝ) < 12) (fun _ ↦ rfl) (fun _ ↦ rfl) ω₁₂ L₁
      (weightedPeterssonPotential_poincare_and_good ![12]).2.1 L₅
      (weightedPeterssonPotential_poincare_and_good
        (fun _ : Fin modularSurfaceGamma1Five.numCusps ↦ (12 : ℤ))).2.1 ![1] (fun _ ↦ 1)
      hvol_pos 1 with
    ⟨hD5_eq, _, _, _, _, _, _, hdiv5, _, _, _, _, hvol5, _, _, _, _, _, _, _, _⟩
  dsimp only [AlgHom.id_apply] at hD2_eq hp2 hdiv2 hvol2 htop2 htop2_sq hvol2_sq hD5_eq hdiv5 hvol5
  have hprop1 : SatisfiesGoodChernProportionality D₁ (3 / 4) := hκ ▸ hp1
  have hD1 : chernDatumOfHodgeClass surfaceLogChernPairing 1 1 1 ω₁₂ L₁.potential ![1] = D₁ := rfl
  have htop1 : goodMetricTopArithIntersection D₁ = 3 / 4 := by
    rw [(goodMetricTopArithIntersection_eq_of_proportionality hprop1).2]
    change (3 / 4 : ℝ) * surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1) = 3 / 4
    rw [hgeom12]; norm_num
  have hres := weightedPeterssonSheaf_curvature_and_boundary_residue_cancel ![12] 1 1
    ramanujanCuspModelSection
  refine ⟨by rw [hdeg12]; change surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1) = ((1 : ℕ) : ℝ)
             rw [hgeom12]; norm_num,
    hgeom12, boundaryLelongError_sheaf_eq_zero L₁ ![1], hprop1, htop1,
    by unfold goodMetricArithVolume; rw [htop1]; norm_num, hD2_eq,
    by rw [hvol2, hdeg12]; change 6 * surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1) = ((6 : ℕ) : ℝ)
       rw [hgeom12]; norm_num,
    hκ ▸ hp2, by rw [htop2, hD1, htop1]; norm_num, hD5_eq,
    by rw [hvol5, hdeg12]; change 12 * surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1) = ((12 : ℕ) : ℝ)
       rw [hgeom12]; norm_num,
    hdiv2.trans hdiv5.symm,
    by rw [htop2_sq, hκ]
       change 6 * (2 : ℝ) ^ (1 + 1) * (3 / 4 * surfaceLogChernPairing.geomDeg (ω₁₂ ^ 1)) = 18
       rw [hgeom12]; norm_num,
    by rw [hvol2_sq, hD1]; unfold goodMetricArithVolume; rw [htop1]; norm_num,
    hres.2.1, (hres.2.2.1 0).trans (by change ((1 : ℤ) : ℝ) = 1; norm_num)⟩

/-- Arithmetic threefold base Chow ring `Polynomial ℝ ⋉_{id} Polynomial ℝ`. -/
noncomputable abbrev ThreefoldLogChowAlgebra : Type :=
  LogArithChowAlgebra (AlgHom.id ℝ (Polynomial ℝ))
/-- Arithmetic threefold blown-up Chow ring. -/
noncomputable abbrev ThreefoldBlowupLogChowAlgebra : Type :=
  LogArithChowAlgebra (AlgHom.id ℝ (Polynomial (Polynomial ℝ)))

/-- Canonical `LogChernPairingRing` on `ThreefoldLogChowAlgebra` scaled by degree `m`. -/
@[expose] noncomputable def threefoldLogChernPairing (m : ℝ) :
    LogChernPairingRing ThreefoldLogChowAlgebra where
  arithDeg :=
    { toFun u := m * (2 * u.cyc.coeff 3 + (1 / 2 : ℝ) * u.arch.coeff 2)
      map_add' u v := by
        change m * (2 * (u.cyc + v.cyc).coeff 3 + (1 / 2 : ℝ) * (u.arch + v.arch).coeff 2) = _
        simp only [Polynomial.coeff_add]; ring
      map_smul' r u := by
        change m * (2 * (r • u.cyc).coeff 3 + (1 / 2 : ℝ) * (r • u.arch).coeff 2) = _
        simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  geomDeg :=
    { toFun u := m * u.cyc.coeff 2
      map_add' u v := by
        change m * (u.cyc + v.cyc).coeff 2 = _; simp only [Polynomial.coeff_add]; ring
      map_smul' r u := by
        change m * (r • u.cyc).coeff 2 = _
        simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  constClass :=
    { toFun c := ⟨0, Polynomial.C c⟩
      map_zero' := LogArithChowAlgebra.ext rfl (map_zero Polynomial.C)
      map_add' a b := LogArithChowAlgebra.ext (add_zero 0).symm (map_add Polynomial.C a b) }
  constClass_smul r c := LogArithChowAlgebra.ext (smul_zero r).symm (by
    change Polynomial.C (r * c) = r • Polynomial.C c; rw [map_mul, Algebra.smul_def]; rfl)
  constClass_mul_constClass c₁ c₂ := LogArithChowAlgebra.ext (mul_zero 0) (by
    change (0 : Polynomial ℝ) * Polynomial.C c₂ + Polynomial.C c₁ * 0 = 0; ring)
  geomDeg_mul_constClass u c := by change m * (u.cyc * 0).coeff 2 = 0; simp
  arithDeg_mul_constClass u c := by
    change m * (2 * (u.cyc * 0).coeff 3 +
      (1 / 2 : ℝ) * (u.cyc * Polynomial.C c + u.arch * 0).coeff 2) = (c / 2) * (m * u.cyc.coeff 2)
    simp only [mul_zero, Polynomial.coeff_zero, add_zero, Polynomial.coeff_mul_C]; ring

/-- Concrete `ToroidalBlowupPullback` lifting `threefoldCurveBlowupPullback` to
`ThreefoldLogChowAlgebra → ThreefoldBlowupLogChowAlgebra`. -/
@[expose] noncomputable def threefoldLogBlowupPullback :
    ToroidalBlowupPullback ThreefoldLogChowAlgebra ThreefoldBlowupLogChowAlgebra 1 where
  degDown := (threefoldLogChernPairing 1).arithDeg
  degUp :=
    { toFun w := threefoldBlowupDeg w.cyc + (1 / 2 : ℝ) * (w.arch.coeff 0).coeff 2
      map_add' u v := by
        change threefoldBlowupDeg (u.cyc + v.cyc) +
          (1 / 2 : ℝ) * ((u.arch + v.arch).coeff 0).coeff 2 = _
        rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add]; ring
      map_smul' r u := by
        change threefoldBlowupDeg (r • u.cyc) +
          (1 / 2 : ℝ) * ((r • u.arch).coeff 0).coeff 2 = _
        rw [map_smul, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply]
        simp only [smul_eq_mul, RingHom.id_apply]; ring }
  pullback :=
    { toFun u := ⟨Polynomial.C u.cyc, Polynomial.C u.arch⟩
      map_one' := LogArithChowAlgebra.ext (map_one Polynomial.C) (map_zero Polynomial.C)
      map_mul' u v := LogArithChowAlgebra.ext (map_mul Polynomial.C u.cyc v.cyc) (by
        change Polynomial.C (u.cyc * v.arch + u.arch * v.cyc) =
          Polynomial.C u.cyc * Polynomial.C v.arch + Polynomial.C u.arch * Polynomial.C v.cyc
        simp only [map_add, map_mul])
      map_zero' := LogArithChowAlgebra.ext (map_zero Polynomial.C) (map_zero Polynomial.C)
      map_add' u v := LogArithChowAlgebra.ext (map_add Polynomial.C u.cyc v.cyc)
        (map_add Polynomial.C u.arch v.arch)
      commutes' r := LogArithChowAlgebra.ext rfl (map_zero Polynomial.C) }
  exceptional := ![⟨Polynomial.X, 0⟩]
  degUp_pullback u := by
    change threefoldBlowupDeg (Polynomial.C u.cyc) +
      (1 / 2 : ℝ) * ((Polynomial.C u.arch).coeff 0).coeff 2 =
      1 * (2 * u.cyc.coeff 3 + (1 / 2 : ℝ) * u.arch.coeff 2)
    have hdown := threefoldCurveBlowupPullback.degUp_pullback u.cyc
    change threefoldBlowupDeg (Polynomial.C u.cyc) = 2 * u.cyc.coeff 3 at hdown
    rw [hdown, Polynomial.coeff_C_zero]; ring
  degUp_pullback_mul_exceptional u j := by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    change threefoldBlowupDeg (Polynomial.C u.cyc * Polynomial.X) +
      (1 / 2 : ℝ) * ((Polynomial.C u.cyc * 0 + Polynomial.C u.arch * Polynomial.X).coeff 0).coeff 2
      = 0
    have hexc := threefoldCurveBlowupPullback.degUp_pullback_mul_exceptional u.cyc 0
    change threefoldBlowupDeg (Polynomial.C u.cyc * Polynomial.X) = 0 at hexc
    rw [hexc, mul_zero, zero_add, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      mul_zero, Polynomial.coeff_zero]; ring

/-- Concrete rank-`2` toroidal Hilbert modular surface / threefold `GoodMetricChernDatum 2`
(`chainWitnessThreeTwo`, `ν = 1/8`, `w = 2`, `chernVol = 1`, `chowHt = 3/4`, slope `κ = 2`). -/
@[expose] noncomputable def rankTwoToroidalSurfaceDatum : GoodMetricChernDatum 2 :=
  hilbertBailyBorelDatum chainWitnessThreeTwo (1 / 8) (by norm_num) (1 / 4) 2

/-- **Ground Witness 2 (Rank-2 Toroidal Model, Threefold Blow-Up, and Nonzero Twist Fan
Refinement in $d = 2$)**: closed `0`-binder witness realizing
`toroidal_goodMetric_topArithIntersection_eq`, `hilbertShimura_goodMetricDatum_scale` (coupled via
`jungCrossingRefinement.sourceMatrix = chainWitnessThreeTwo.realMatrix`, evaluated at BOTH
`c = 0 ↦ 2` and nonzero twist `c = ![1, 0] ↦ -1 < 2`),
`toroidal_monomialRefinement_goodMetric_invariant` along the unimodular dominant cone
`hirzebruchConeOne`, and `mumfordProportionality_arithVolume_scale` (`270`, slope `6`). -/
theorem rankTwo_toroidal_goodMetricChern_realization_dimTwo :
    let D := rankTwoToroidalSurfaceDatum
    let ω : ThreefoldLogChowAlgebra := ⟨Polynomial.X, 0⟩
    let L := weightedPeterssonSheaf ![2, 2] 1
    let L₅ := weightedPeterssonSheaf (fun _ : Fin 10 ↦ (2 : ℤ)) 5
    let sec := monomialFrameSection ![1, 2]
    D.boundaryDivisorCount = 2 ∧
      D = chernDatumOfHodgeClass (threefoldLogChernPairing 1) 2 2 1 ω L.potential ![1, 1] ∧
      D.chernVol = 1 ∧ D.chowHt = 3 / 4 ∧ D.err = 0 ∧
      SatisfiesGoodChernProportionality D 2 ∧
      toroidalSelfHeight 2 (threefoldLogChernPairing 1).arithDeg 1 ω = 2 ∧
      toroidalSelfHeight 2 threefoldLogBlowupPullback.degUp 1
        (threefoldLogBlowupPullback.pullback ω) = 2 ∧
      toroidalTopArithmeticHeight (d := 2) jungCrossingRefinement.targetMatrix
        (1 / 4) 2 (jungCrossingRefinement.pullbackBoundary 0) = 2 ∧
      toroidalTopArithmeticHeight (d := 2) jungCrossingRefinement.targetMatrix
        (1 / 4) 2 (jungCrossingRefinement.pullbackBoundary ![1, 0]) = -1 ∧
      GoodHermitianBundle.IsPreLogLogBoundedOfOrder 2 2
        (fun t ↦ L.potential (ToroidalConeFan.torusMonomialMap hirzebruchConeOne t)) ∧
      GoodHermitianBundle.lelongSlopeVec 2
        (fun t ↦ L.potential (ToroidalConeFan.torusMonomialMap hirzebruchConeOne t)) = 0 ∧
      GoodHermitianBundle.lelongDivisorOrder 2
        (fun t ↦ -Real.log (GoodHermitianBundle.sectionNormSq L sec t)) 1 = 2 ∧
      toroidalSelfHeight 2 (threefoldLogChernPairing 5).arithDeg 1 ((3 : ℤ) • ω) = 270 ∧
      goodMetricTopArithIntersection ((D.etaleCover 10 5).tensorPower 3) = 270 ∧
      goodMetricArithVolume ((D.etaleCover 10 5).tensorPower 3) = 270 ∧
      SatisfiesGoodChernProportionality ((D.etaleCover 10 5).tensorPower 3) 6 ∧
      (chernDatumOfHodgeClass (threefoldLogChernPairing 5) 2 10 1 ω L₅.potential
        (fun _ ↦ 1)) = D.etaleCover 10 5 := by
  intro D ω L L₅ sec
  rcases hilbertShimura_goodMetricDatum_scale chainWitnessThreeTwo jungCrossingRefinement rfl
      (1 / 8) (by norm_num) (1 / 4) (w := 2) (k := 3) (degCov := 5)
      (by decide) (by decide) (by decide) with
    ⟨hvol_raw, herr, hprop_raw, htwist, _, hfan0, _, _⟩
  have hvol : D.chernVol = 1 := by
    change D.chernVol = 2 * (2 : ℝ) ^ 2 * ((1 / 8 : ℚ) : ℝ) at hvol_raw; rw [hvol_raw]; norm_num
  have hchow : D.chowHt = 3 / 4 := by
    change (2 : ℝ) ^ 3 * (1 / 4 : ℝ) - bgsSelfIntersection 2 * D.chernVol = 3 / 4
    rw [bgsSelfIntersection_two, hvol]; norm_num
  have hprop : SatisfiesGoodChernProportionality D 2 := by
    rw [show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) / (2 * ((1 / 8 : ℚ) : ℝ)) = 2 by norm_num] at hprop_raw
    exact hprop_raw
  have hω_pow : ∀ n : ℕ, ω ^ n = ⟨Polynomial.X ^ n, 0⟩ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, ih]; refine LogArithChowAlgebra.ext (by rw [pow_succ]; rfl) ?_
      change Polynomial.X ^ k * 0 + 0 * Polynomial.X = 0; ring
  have hgeom : (threefoldLogChernPairing 1).geomDeg (ω ^ 2) = 1 := by
    rw [hω_pow 2]; change 1 * (Polynomial.X ^ 2 : Polynomial ℝ).coeff 2 = 1; simp
  have harith_val : toroidalSelfHeight 2 (threefoldLogChernPairing 1).arithDeg 1 ω = 2 := by
    rw [toroidalSelfHeight_eq_pow, one_mul, hω_pow 3]
    change 1 * (2 * (Polynomial.X ^ 3 : Polynomial ℝ).coeff 3 +
      (1 / 2 : ℝ) * (0 : Polynomial ℝ).coeff 2) = 2; simp
  have hD_eq : D = chernDatumOfHodgeClass (threefoldLogChernPairing 1) 2 2 1 ω L.potential ![1, 1]
      := by
    refine GoodMetricChernBundle.ext rfl rfl (hvol.trans hgeom.symm) ?_ ?_
    · rw [hchow]; dsimp only [chernDatumOfHodgeClass]
      rw [harith_val, hgeom, bgsSelfIntersection_two]; norm_num
    · change D.err = 0 at herr; dsimp only [chernDatumOfHodgeClass]
      rw [herr, boundaryLelongError_sheaf_eq_zero]
  have hvol_pos : 0 < (threefoldLogChernPairing 1).geomDeg (ω ^ 2) := by rw [hgeom]; norm_num
  rcases toroidal_goodMetric_topArithIntersection_eq (threefoldLogChernPairing 1)
      threefoldLogBlowupPullback rfl L (weightedPeterssonPotential_poincare_and_good ![2, 2]).2.1
      sec ω ![1, 1] hvol_pos with
    ⟨_, _, hself_eq, _, _, hpull, _, hsec_ord, _⟩
  have htop_val : goodMetricTopArithIntersection D = 2 := by rw [hD_eq, ← hself_eq, harith_val]
  have hmon := toroidal_monomialRefinement_goodMetric_invariant (d := 2)
    (threefoldLogChernPairing 1) ω hirzebruchConeOne isDominantBoundaryMatrix_hirzebruchConeOne
    L (weightedPeterssonPotential_poincare_and_good ![2, 2]).2.1 ![1, 1] ![1, 1]
  rcases mumfordProportionality_arithVolume_scale (d := 2)
      (threefoldLogChernPairing 1) (threefoldLogChernPairing 5)
      (AlgHom.id ℝ ThreefoldLogChowAlgebra) (by norm_num : (0 : ℝ) < 5)
      (fun u ↦ by
        change 5 * (2 * u.cyc.coeff 3 + (1 / 2 : ℝ) * u.arch.coeff 2) =
          5 * (1 * (2 * u.cyc.coeff 3 + (1 / 2 : ℝ) * u.arch.coeff 2)); ring)
      (fun u ↦ by change 5 * u.cyc.coeff 2 = 5 * (1 * u.cyc.coeff 2); ring)
      ω L (weightedPeterssonPotential_poincare_and_good ![2, 2]).2.1
      L₅ (weightedPeterssonPotential_poincare_and_good (fun _ : Fin 10 ↦ (2 : ℤ))).2.1
      ![1, 1] (fun _ ↦ 1) hvol_pos 3 with
    ⟨hD5_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htop5_3, hself5_3, hvol5_3, hpos5⟩
  dsimp only [AlgHom.id_apply] at hD5_eq htop5_3 hself5_3 hvol5_3 hpos5
  have htw_nz : toroidalTopArithmeticHeight (d := 2) jungCrossingRefinement.targetMatrix
      (1 / 4) 2 (jungCrossingRefinement.pullbackBoundary ![1, 0]) = -1 := by
    change toroidalTopArithmeticHeight (d := 2) jungCrossingRefinement.targetMatrix
      (1 / 4) ((2 : ℕ) : ℤ) (jungCrossingRefinement.pullbackBoundary ![1, 0]) = -1
    rw [(htwist ![1, 0]).1]
    change (2 : ℝ) ^ 3 * (1 / 4 : ℝ) +
      dotProduct ![1, 0] ((hirzebruchChainRealMatrix ![3, 2]).mulVec ![1, 0]) = -1
    rw [hirzebruchChain_quadratic_expansion, Fin.sum_univ_two, Fin.sum_univ_one]; norm_num
  have hκ_eq : toroidalSelfHeight 2 (threefoldLogChernPairing 1).arithDeg 1 ω /
      (threefoldLogChernPairing 1).geomDeg (ω ^ 2) = 2 := by rw [harith_val, hgeom]; norm_num
  refine ⟨rfl, hD_eq, hvol, hchow, herr, hprop, harith_val,
    by rw [hpull, ← hD_eq, htop_val], hfan0.symm.trans htop_val, htw_nz, hmon.1, hmon.2.1,
    (hsec_ord 1).trans (by change ((2 : ℤ) : ℝ) = 2; norm_num),
    by rw [hκ_eq, ← hD_eq, hvol] at hself5_3; simpa using hself5_3.trans (by norm_num),
    by rw [hD5_eq, hκ_eq, ← hD_eq, hvol] at htop5_3; exact htop5_3.trans (by norm_num),
    by rw [hD5_eq, ← hD_eq] at hvol5_3; rw [hvol5_3]
       unfold goodMetricArithVolume; rw [htop_val]; norm_num,
    by have h := (hpos5 (by decide)).2.1
       rw [hD5_eq, hκ_eq, ← hD_eq, show ((3 : ℕ) : ℝ) * 2 = 6 by norm_num] at h; exact h,
    by simpa [hD_eq] using hD5_eq⟩

/-- Smooth Fubini--Study projective datum on $\mathbb{P}^d_{\mathbb{Z}}$ (`r = 0`, `N = 0`,
`chernVol = 1`, `chowHt = 0`, `err = 0`). -/
@[expose] def projectiveFubiniStudyDatum (d : ℕ) : GoodMetricChernDatum d := ⟨0, 0, 1, 0, 0⟩

/-- **Ground Witness 3 (Smooth Fubini--Study Projective Models in $d = 1, 2, 3$)**: exact
Bost--Gillet--Soulé self-intersections $1/2, 5/4, 13/6$ and Veronese Chow-height shifts. -/
theorem projective_fubiniStudy_goodMetricChern_eval_dimsOneToThree :
    let P := projectiveFubiniStudyDatum
    SatisfiesGoodChernProportionality (P 1) (1 / 2) ∧
      SatisfiesGoodChernProportionality (P 2) (5 / 4) ∧
      SatisfiesGoodChernProportionality (P 3) (13 / 6) ∧
      goodMetricTopArithIntersection (P 1) = 1 / 2 ∧
      goodMetricTopArithIntersection (P 2) = 5 / 4 ∧
      goodMetricTopArithIntersection (P 3) = 13 / 6 ∧
      ((P 1).tensorPower 3).chowHt = 3 ∧
      goodMetricTopArithIntersection ((P 1).tensorPower 3) = 9 / 2 ∧
      ((P 2).tensorPower 2).chowHt = 5 ∧
      goodMetricTopArithIntersection ((P 2).tensorPower 2) = 10 := by
  intro P
  have hp1 : SatisfiesGoodChernProportionality (P 1) (1 / 2) :=
    ⟨one_pos, rfl, by simp [P, projectiveFubiniStudyDatum, bgsSelfIntersection_one]⟩
  have hp2 : SatisfiesGoodChernProportionality (P 2) (5 / 4) :=
    ⟨one_pos, rfl, by simp [P, projectiveFubiniStudyDatum, bgsSelfIntersection_two]⟩
  have hp3 : SatisfiesGoodChernProportionality (P 3) (13 / 6) :=
    ⟨one_pos, rfl, by simp [P, projectiveFubiniStudyDatum, bgsSelfIntersection_three]⟩
  have hv : ∀ {d : ℕ} {κ : ℝ}, SatisfiesGoodChernProportionality (P d) κ →
      goodMetricTopArithIntersection (P d) = κ := fun h ↦ by
    rw [(goodMetricTopArithIntersection_eq_of_proportionality h).2]; change _ * 1 = _; ring
  refine ⟨hp1, hp2, hp3, hv hp1, hv hp2, hv hp3,
    by change (3 : ℝ) ^ 2 * 0 + (3 : ℝ) ^ 1 * (3 - 1) * bgsSelfIntersection 1 * 1 = 3
       rw [bgsSelfIntersection_one]; norm_num,
    by rw [goodMetricTopArithIntersection_tensorPower, hv hp1]; norm_num,
    by change (2 : ℝ) ^ 3 * 0 + (2 : ℝ) ^ 2 * (2 - 1) * bgsSelfIntersection 2 * 1 = 5
       rw [bgsSelfIntersection_two]; norm_num,
    by rw [goodMetricTopArithIntersection_tensorPower, hv hp2]; norm_num⟩

/-- **Sharpness Check 1 (Anomalous Lelong Defect Breaks Proportionality and Naive Bézout)**:
nonzero `δ ≠ 0` breaks `SatisfiesGoodChernProportionality` and shifts the top intersection by `δ`;
`logSingularPotential 1 0 (1 / 2)` fails `IsPreLogLogHermitianMetric`, shifts the Lelong divisor
order by `1 / 2`, and gives `boundaryLelongError = 1` on `![2]`; on `SurfaceLogChowRing`, an
anomalous residue `1 / 2` shifts the Bézout intersection from `20` to `41 / 2`. -/
theorem anomalousLelong_breaks_goodChern_proportionality {d : ℕ}
    (D : GoodMetricChernDatum d) {κ δ : ℝ}
    (hprop : SatisfiesGoodChernProportionality D κ) (hδ : δ ≠ 0) :
    (∀ κ' : ℝ, ¬ SatisfiesGoodChernProportionality (D.withBoundaryError δ) κ') ∧
      goodMetricTopArithIntersection (D.withBoundaryError δ) -
        goodMetricTopArithIntersection D = δ ∧
      goodMetricTopArithIntersection (D.withBoundaryError δ) ≠ κ * D.chernVol ∧
      ¬ GoodHermitianBundle.IsPreLogLogHermitianMetric 1
        (GoodHermitianBundle.logSingularPotential 1 0 (1 / 2)) ∧
      GoodHermitianBundle.lelongDivisorOrder 1
        (fun t ↦ -Real.log ((t 0) ^ (2 * (1 : ℤ)) *
          Real.exp (-GoodHermitianBundle.logSingularPotential 1 0 (1 / 2) t))) 0 - 1 = 1 / 2 ∧
      boundaryLelongError 1 (GoodHermitianBundle.logSingularPotential 1 0 (1 / 2)) ![2] = 1 ∧
      (∃ (A : AnomalousLelongSection SurfaceLogChowRing 1 1) (L₀ : SurfaceLogChowRing),
        toroidalChernHeight 1 surfaceLogChernPairing.arithDeg 1 (Fin.snoc ![L₀] A.naiveBundle) =
          41 / 2 ∧
        A.naiveBezoutRHS 0 surfaceLogChernPairing.arithDeg ![L₀] = 20 ∧
        toroidalChernHeight 1 surfaceLogChernPairing.arithDeg 1 (Fin.snoc ![L₀] A.naiveBundle) ≠
          A.naiveBezoutRHS 0 surfaceLogChernPairing.arithDeg ![L₀]) := by
  have hshift : goodMetricTopArithIntersection (D.withBoundaryError δ) -
      goodMetricTopArithIntersection D = δ := by
    unfold goodMetricTopArithIntersection GoodMetricChernBundle.withBoundaryError; dsimp only; ring
  have htop := (goodMetricTopArithIntersection_eq_of_proportionality hprop).2
  have hsing := GoodHermitianBundle.not_isPreLogLogHermitianMetric_logSingularPotential
    (r := 1) (0 : Fin 1) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hord := GoodHermitianBundle.anomalous_lelong_residue_of_logSingularPotential
    (r := 1) (0 : Fin 1) (by norm_num : (1 / 2 : ℝ) ≠ 0) 1
  rcases exists_anomalous_lelong_bezout_counterexample with ⟨A, L₀, _, hnaive, htrue, hne⟩
  refine ⟨fun κ' hbad ↦ hδ (by simpa [GoodMetricChernBundle.withBoundaryError, hprop.2.1] using
      hbad.2.1), hshift, fun heq ↦ hδ (by linarith), hsing.2.2.1,
    by simpa using hord.2.1, by rw [boundaryLelongError_logSingularPotential]; norm_num,
    ⟨A, L₀, htrue, hnaive, hne⟩⟩
/-- **Sharpness Check 2 (Exceptional Boundary Twists Break Fan-Refinement Invariance)**:
untwisted pullback preserves `2`, whereas twisting all slots by `E` drops the threefold
self-intersection to `-3 ≠ 2` and strictly lowers the Hilbert surface self-intersection. -/
theorem exceptionalTwist_breaks_fanInvariance_sharpness :
    let B := threefoldCurveBlowupPullback
    let H : Polynomial ℝ := Polynomial.X
    let L := BailyBorelPullbackSheaf.purePullback chainWitnessThreeTwo (1 / 8) (by norm_num)
      (1 / 4) 2
    toroidalSelfHeight 2 B.degUp 1 (B.pullback H) = 2 ∧
      toroidalSelfHeight 2 B.degUp 1 (B.pullback H + B.exceptionalCombo ![1]) = -3 ∧
      toroidalSelfHeight 2 B.degUp 1 (B.pullback H + B.exceptionalCombo ![1]) ≠
        toroidalSelfHeight 2 B.degDown 1 H ∧
      (L.twistByBoundary ![1, 0]).geometricSelfIntersection < L.geometricSelfIntersection := by
  intro B H L; have hw := threefold_toroidal_blowup_witness
  have hc_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 : (1 : ℝ) = 0 := congrFun h 0; norm_num at h0
  exact ⟨hw.2.1, hw.2.2.2, by rw [hw.1, hw.2.2.2]; norm_num,
    (boundaryTwist_selfIntersection_strict_lt chainWitnessThreeTwo (1 / 8)
      (by norm_num) (1 / 4) 2 hc_ne).2⟩
/-- **Sharpness Check 3 (Necessity of Positive Volume, Positive Tensor Power, `1 ≤ d`,
Unimodularity, and Dominant Boundary Columns)**:
zero-volume data and `D.tensorPower 0` (including `rankTwoToroidalSurfaceDatum.tensorPower 0`)
fail proportionality for all `κ` when `d ≥ 1`, whereas `projectiveFubiniStudyDatum 0` at `k = 0`
holds at `d = 0`; `a1SingularCone` fails `IsUnimodularCone`; `zeroColEscapeMatrix` escapes. -/
theorem zeroVolume_zeroPower_and_nonDominant_sharpness {d : ℕ} (hd : 1 ≤ d)
    (D : GoodMetricChernDatum d) :
    (∀ κ : ℝ, ¬ SatisfiesGoodChernProportionality (⟨0, 0, 0, 0, 0⟩ : GoodMetricChernDatum d) κ) ∧
      (∀ κ : ℝ, ¬ SatisfiesGoodChernProportionality (D.tensorPower 0) κ) ∧
      (∀ κ : ℝ, ¬ SatisfiesGoodChernProportionality
        (rankTwoToroidalSurfaceDatum.tensorPower 0) κ) ∧
      SatisfiesGoodChernProportionality ((projectiveFubiniStudyDatum 0).tensorPower 0) 0 ∧
      ¬ ToroidalConeFan.IsUnimodularCone ToroidalConeFan.a1SingularCone ∧
      ¬ ToroidalConeFan.IsDominantBoundaryMatrix ToroidalConeFan.zeroColEscapeMatrix ∧
      ∀ r : Fin 2 → ℝ, ToroidalConeFan.torusMonomialMap ToroidalConeFan.zeroColEscapeMatrix r 0 = 1
        := by
  refine ⟨fun κ h ↦ lt_irrefl 0 h.1, fun κ h ↦ lt_irrefl 0 ((by
      simp [GoodMetricChernBundle.tensorPower, zero_pow (by omega : d ≠ 0)] :
        (D.tensorPower 0).chernVol = 0) ▸ h.1),
    fun κ h ↦ lt_irrefl 0 ((by simp [GoodMetricChernBundle.tensorPower] :
      (rankTwoToroidalSurfaceDatum.tensorPower 0).chernVol = 0) ▸ h.1),
    ⟨by simp [projectiveFubiniStudyDatum, GoodMetricChernBundle.tensorPower],
      by simp [projectiveFubiniStudyDatum, GoodMetricChernBundle.tensorPower],
      by simp [projectiveFubiniStudyDatum, GoodMetricChernBundle.tensorPower,
        bgsSelfIntersection_zero]⟩,
    ToroidalConeFan.not_isUnimodularCone_a1SingularCone,
    fun hdom ↦ ToroidalConeFan.not_hasNonzeroCols_zeroColEscapeMatrix hdom.2,
    fun r ↦ (ToroidalConeFan.zeroColEscapeMatrix_leaves_punctured_locus r).1⟩

end PaperLib.AlgebraicGeometry.Arithmetic.ToroidalHeight
