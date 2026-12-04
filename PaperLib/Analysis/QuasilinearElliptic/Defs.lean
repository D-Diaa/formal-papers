module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import TauCeti.Analysis.Sobolev.D1p0.Basic
public import PaperLib.Analysis.Sobolev.Stampacchia.Clamp

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Local Sobolev Spaces, Carathéodory Operators, and Weak Quasilinear Equations

Foundational definitions and test-function extension tools for divergence-form second-order
quasilinear elliptic operators $-\mathrm{div}\, A(x, u, \nabla u)$ on open sets
$\Omega \subseteq \mathbb{R}^N$:

1. Local Sobolev membership `HasWeakGradLoc` and `MemW1pLoc` grounded in
   `TauCeti.HasWeakFDerivOn`, `TauCeti.W1p`, and `TauCeti.D1p0`.
2. Carathéodory measurability-continuity (`IsCaratheodoryOp`), $p$-structure coercivity and
   $(p - 1)$-growth (`IsPStructure`), and gradient-slot monotonicity (`IsMonotonePStructure`),
   together with non-degenerate $p$-Laplace and $u$-modulated witnesses.
3. Weak quasilinear supersolutions (`IsWeakQuasilinearSupersol`) and equations
   (`IsWeakQuasilinearSol`), together with nonnegative bounded $W^{1,p}_0(V)$ test-function
   approximation via Stampacchia clamping and smooth mollification.

## Main declarations

* `PDE.HasWeakGradLoc`, `PDE.MemW1pLoc`, `PDE.HasWeakGradLoc.ae_eq`,
  `PDE.HasWeakGradLoc.exists_w1p`, `PDE.HasWeakGradLoc.of_d1p0`.
* `PDE.IsCaratheodoryOp`, `PDE.IsPStructure`, `PDE.IsMonotonePStructure`,
  `PDE.IsCaratheodoryOp.aestronglyMeasurable_comp`, `PDE.IsPStructure.memLp_comp`,
  `PDE.pLaplaceVec_isCaratheodoryOp`, `PDE.pLaplaceVec_isMonotonePStructure`,
  `PDE.sinWeightedPLaplaceVec`,
  `PDE.sinWeightedPLaplaceVec_isCaratheodoryOp`,
  `PDE.sinWeightedPLaplaceVec_isMonotonePStructure`.
* `PDE.IsWeakQuasilinearSupersol`, `PDE.IsWeakQuasilinearSol`,
  `PDE.exists_testFunction_seq_tendsto_w1p0_of_Icc`,
  `PDE.IsWeakQuasilinearSupersol.integral_le_of_w1p0_bounded`,
  `PDE.IsWeakQuasilinearSupersol.integral_nonneg_of_w1p0`,
  `PDE.IsWeakQuasilinearSol.integral_eq_of_w1p0_bounded`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

open TauCeti TauCeti.PDE

/-! ### 1. Local Sobolev Spaces `W^{1,p}_loc(Ω)` and Bridges to `W1p` / `D1p0` -/

section LocalSobolev

variable {N : ℕ}

/-- Local first-order Sobolev membership with recorded weak gradient `gu : ℝ^N → ℝ^N`: `u` has
weak Fréchet derivative `v ↦ ⟪gu ·, v⟫` on `Ω` and both `u` and `gu` belong to `L^p(V)` for every
open set `V` with compact closure `closure V ⊆ Ω`. -/
@[expose] def HasWeakGradLoc (p : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) : Prop :=
  HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (gu x)) ∧
    ∀ V : Opens (EuclideanSpace ℝ (Fin N)),
      IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))) →
      closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
      MemLp u (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) ∧
        MemLp gu (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))))

/-- Characterization of `HasWeakGradLoc`. -/
@[simp, grind =]
theorem hasWeakGradLoc_iff {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    HasWeakGradLoc p Ω u gu ↔
      HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (gu x)) ∧
        ∀ V : Opens (EuclideanSpace ℝ (Fin N)),
          IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))) →
          closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
          MemLp u (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) ∧
            MemLp gu (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
  Iff.rfl

/-- Local Sobolev space membership `u ∈ W^{1,p}_loc(Ω)`: existence of a local `L^p` weak
gradient. -/
@[expose] def MemW1pLoc (p : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), HasWeakGradLoc p Ω u gu

/-- Characterization of `MemW1pLoc`. -/
@[simp, grind =]
theorem memW1pLoc_iff {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} :
    MemW1pLoc p Ω u ↔
      ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), HasWeakGradLoc p Ω u gu :=
  Iff.rfl

/-- Weak Fréchet differentiability extracted from `HasWeakGradLoc`. -/
theorem HasWeakGradLoc.hasWeakFDerivOn {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) :
    HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (gu x)) :=
  hu.1

/-- Almost everywhere uniqueness of the local weak gradient on `Ω`. -/
theorem HasWeakGradLoc.ae_eq {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu₁ gu₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (h₁ : HasWeakGradLoc p Ω u gu₁) (h₂ : HasWeakGradLoc p Ω u gu₂) :
    gu₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] gu₂ := by
  filter_upwards [h₁.1.ae_eq h₂.1] with x hx
  have h0 : ‖innerSL ℝ (gu₁ x - gu₂ x)‖ = 0 := by rw [map_sub, hx, sub_self, norm_zero]
  rw [innerSL_apply_norm, norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- Restriction of `HasWeakGradLoc` to a smaller open set `V ≤ Ω`. -/
theorem HasWeakGradLoc.mono {p : ℝ} {V Ω : Opens (EuclideanSpace ℝ (Fin N))} (hV : V ≤ Ω)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) : HasWeakGradLoc p V u gu :=
  ⟨hu.1.mono hV, fun W hWc hWV ↦ hu.2 W hWc (hWV.trans (SetLike.coe_subset_coe.mpr hV))⟩

/-- Local `L^p` membership of `u` and `gu` on any relatively compact open subset `V` with
`closure V ⊆ Ω`. -/
theorem HasWeakGradLoc.memLp_of_isCompact_closure {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) {V : Opens (EuclideanSpace ℝ (Fin N))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    MemLp u (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) ∧
      MemLp gu (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
  hu.2 V hVc hVO

/-- On any Euclidean ball `ball x₀ r` with `closedBall x₀ r ⊆ Ω`, `u` and `gu` belong to `L^p`. -/
theorem HasWeakGradLoc.memLp_ball {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hcb : Metric.closedBall x₀ r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    MemLp u (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) ∧
      MemLp gu (ENNReal.ofReal p) (volume.restrict (Metric.ball x₀ r)) :=
  hu.2 ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩
    ((isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans hcb)

/-- Strong measurability of `u` on `Ω` from `HasWeakGradLoc`. -/
theorem HasWeakGradLoc.aestronglyMeasurable {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) :
    AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
  hu.1.locallyIntegrableOn.aestronglyMeasurable

/-- Strong measurability of `gu` on `Ω` from `HasWeakGradLoc`. -/
theorem HasWeakGradLoc.aestronglyMeasurable_grad {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) :
    AEStronglyMeasurable gu (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hcoord : ∀ i : Fin N, AEStronglyMeasurable
      (fun x ↦ ⟪gu x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    fun i ↦ by
      have hloc :=
        (hu.1.hasWeakLineDerivOn (EuclideanSpace.single i (1 : ℝ))).locallyIntegrableOn_deriv
      exact hloc.aestronglyMeasurable.congr (Eventually.of_forall fun x ↦ by
        simp [innerSL_apply_apply])
  have hrec : (fun x ↦ ∑ i : Fin N,
      ⟪gu x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ • EuclideanSpace.single i (1 : ℝ)) = gu := by
    ext x j
    simp [EuclideanSpace.inner_single_right, Pi.single_apply]
  rw [← hrec]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (hcoord i).smul aestronglyMeasurable_const

/-- Congruence of `HasWeakGradLoc` under a.e. equality on `Ω`. -/
theorem HasWeakGradLoc.congr_ae {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u₁ u₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu₁ gu₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u₁ gu₁)
    (hval : u₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] u₂)
    (hgrad : gu₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] gu₂) :
    HasWeakGradLoc p Ω u₂ gu₂ := by
  refine ⟨(hu.1.congr_ae hval).congr_ae_deriv ?_, fun V hVc hVO ↦ ?_⟩
  · filter_upwards [hgrad] with x hx
    rw [hx]
  · have hsub : (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
      subset_closure.trans hVO
    have ⟨hV1, hV2⟩ := hu.2 V hVc hVO
    exact ⟨hV1.ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hval),
      hV2.ae_eq (ae_restrict_of_ae_restrict_of_subset hsub hgrad)⟩

/-- Shifting `u` by a constant preserves `HasWeakGradLoc` with the same weak gradient. -/
theorem HasWeakGradLoc.sub_const {p : ℝ} (hp : 1 ≤ p) {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) (a : ℝ) :
    HasWeakGradLoc p Ω (fun x ↦ u x - a) gu := by
  refine ⟨?_, fun V hVc hVO ↦ ?_⟩
  · have hca : HasWeakFDerivOn volume Ω (fun _ : EuclideanSpace ℝ (Fin N) ↦ a) 0 := by
      rw [hasWeakFDerivOn_iff]
      intro v
      simpa using (hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := v) a)
    simpa only [Pi.sub_def, sub_zero] using hu.1.sub hca
  · have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    have hVfin : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
      isFiniteMeasure_restrict.2
        ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
    have ⟨hVu, hVg⟩ := hu.2 V hVc hVO
    exact ⟨hVu.sub (memLp_const a), hVg⟩

/-- Bridge from `HasWeakGradLoc p Ω u gu` to `TauCeti.W1p volume V (ENNReal.ofReal p)` on any open
subset `V` with compact closure contained in `Ω`. -/
theorem HasWeakGradLoc.exists_w1p {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : HasWeakGradLoc p Ω u gu) {V : Opens (EuclideanSpace ℝ (Fin N))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ W : TauCeti.W1p volume V (ENNReal.ofReal p),
      TauCeti.W1p.value W =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))] u ∧
      TauCeti.W1p.gradient W =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))] gu := by
  have ⟨hVu, hVg⟩ := hu.2 V hVc hVO
  set D : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun x ↦ innerSL ℝ (gu x)
  have hD_lp : MemLp D (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    hVg.of_le ((innerSL ℝ (E := EuclideanSpace ℝ (Fin N))).continuous.comp_aestronglyMeasurable
      hVg.aestronglyMeasurable) (ae_of_all _ fun x ↦ by simp [D, innerSL_apply_norm])
  have hV_le : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  obtain ⟨W, hWv, hWg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hVu hD_lp
    (hu.1.mono hV_le)
  refine ⟨W, hWv, hWg.mono fun x hx ↦ ?_⟩
  rw [hx]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm_apply_eq.mpr
    (ContinuousLinearMap.ext fun y ↦ by simp [D, innerSL_apply_apply])

/-- Every element of `TauCeti.D1p0 volume ⊤ (ENNReal.ofReal p)` (`1 ≤ p < N`) embeds as a global
`HasWeakGradLoc` pair `(sobolevEmbeddingL u, u)`. -/
theorem HasWeakGradLoc.of_d1p0 {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {pstar : ℝ≥0∞} (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (u : TauCeti.D1p0 volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p)) :
    HasWeakGradLoc p (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      (TauCeti.D1p0.sobolevEmbeddingL hexp u)
      (u : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
          Set (EuclideanSpace ℝ (Fin N))))) := by
  have hp_lt_pstar : ENNReal.ofReal p ≤ pstar := by
    have hinv : pstar⁻¹ ≤ (ENNReal.ofReal p)⁻¹ := by
      rw [← hexp]; exact le_self_add
    exact ENNReal.inv_le_inv.mp hinv
  refine ⟨TauCeti.D1p0.hasWeakFDerivOn_sobolevEmbeddingL hpstar hexp u, fun V hVc _ ↦ ?_⟩
  have hVfin : IsFiniteMeasure (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have hsub : volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))) ≤
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have hu_star : MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin N) → ℝ)
      pstar (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Lp.memLp _).mono_measure hsub
  have hu_p : MemLp (TauCeti.D1p0.sobolevEmbeddingL hexp u : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    hu_star.mono_exponent hp_lt_pstar
  have hg_p : MemLp ((u : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p)
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))))) :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ENNReal.ofReal p) (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Lp.memLp _).mono_measure hsub
  exact ⟨hu_p, hg_p⟩

end LocalSobolev

/-! ### 2. Carathéodory Operators, `p`-Structure Bounds, and Weak Solutions -/

section CaratheodoryAndWeakSol

variable {N : ℕ}

/-- Carathéodory condition for a quasilinear divergence-form flux
`A : ℝ^N → ℝ → ℝ^N → ℝ^N`: `x ↦ A x s ξ` is measurable for every `(s, ξ)` and `(s, ξ) ↦ A x s ξ`
is continuous for almost every `x ∈ ℝ^N`. -/
@[expose] def IsCaratheodoryOp (A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) →
    EuclideanSpace ℝ (Fin N)) : Prop :=
  (∀ (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N)), Measurable (fun x ↦ A x s ξ)) ∧
    ∀ᵐ x ∂volume, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ A x q.1 q.2)

/-- Characterization of `IsCaratheodoryOp`. -/
@[simp, grind =]
theorem isCaratheodoryOp_iff
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsCaratheodoryOp A ↔
      (∀ (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N)), Measurable (fun x ↦ A x s ξ)) ∧
        ∀ᵐ x ∂volume, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin N) ↦ A x q.1 q.2) :=
  Iff.rfl

/-- Shifting the scalar argument of a Carathéodory operator preserves `IsCaratheodoryOp`. -/
theorem IsCaratheodoryOp.add_const
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA : IsCaratheodoryOp A) (a : ℝ) :
    IsCaratheodoryOp (fun x s ξ ↦ A x (s + a) ξ) :=
  ⟨fun s ξ ↦ hA.1 (s + a) ξ,
    hA.2.mono fun _ hx ↦ hx.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)⟩

/-- Carathéodory composition measurability on any subset `S` for `AEStronglyMeasurable` inputs. -/
theorem IsCaratheodoryOp.aestronglyMeasurable_comp
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA : IsCaratheodoryOp A) {S : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : AEStronglyMeasurable u (volume.restrict S))
    (hgu : AEStronglyMeasurable gu (volume.restrict S)) :
    AEStronglyMeasurable (fun x ↦ A x (u x) (gu x)) (volume.restrict S) := by
  let g : EuclideanSpace ℝ (Fin N) → (ℝ × EuclideanSpace ℝ (Fin N)) → EuclideanSpace ℝ (Fin N) :=
    fun x q ↦ A x q.1 q.2
  have hg : ∀ q, AEStronglyMeasurable (fun x ↦ g x q) (volume.restrict S) := fun q ↦
    (hA.1 q.1 q.2).aestronglyMeasurable.restrict
  have hg_cont : ∀ᵐ x ∂volume.restrict S, ContinuousAt (g x) (u x, gu x) :=
    (ae_restrict_of_ae hA.2).mono fun _ hx ↦ hx.continuousAt
  exact AEStronglyMeasurable.apply_of_forall_of_continuousAt (hu.prodMk hgu) hg hg_cont

/-- Standard `p`-structure coercivity and `(p - 1)`-growth condition (`1 < p`, `0 < C₁, C₂`):
`C₁ ‖ξ‖^p ≤ ⟪ξ, A x s ξ⟫` and `‖A x s ξ‖ ≤ C₂ ‖ξ‖^(p - 1)` for a.e. `x` and all `s, ξ`. -/
@[expose] def IsPStructure (p C₁ C₂ : ℝ)
    (A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    Prop :=
  0 < C₁ ∧ 0 < C₂ ∧ 1 < p ∧
    ∀ᵐ x ∂volume, ∀ (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N)),
      C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x s ξ⟫_ℝ ∧ ‖A x s ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1)

/-- Characterization of `IsPStructure`. -/
@[simp, grind =]
theorem isPStructure_iff {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsPStructure p C₁ C₂ A ↔
      0 < C₁ ∧ 0 < C₂ ∧ 1 < p ∧
        ∀ᵐ x ∂volume, ∀ (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N)),
          C₁ * ‖ξ‖ ^ p ≤ ⟪ξ, A x s ξ⟫_ℝ ∧ ‖A x s ξ‖ ≤ C₂ * ‖ξ‖ ^ (p - 1) :=
  Iff.rfl

/-- Shifting the scalar argument preserves `IsPStructure` with the exact same constants. -/
theorem IsPStructure.add_const {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA : IsPStructure p C₁ C₂ A) (a : ℝ) :
    IsPStructure p C₁ C₂ (fun x s ξ ↦ A x (s + a) ξ) :=
  ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.mono fun _ hx s ξ ↦ hx (s + a) ξ⟩

/-- Gradient-slot monotone `p`-structure condition combining `IsPStructure` with monotonicity
`0 ≤ ⟪A x s ζ - A x s ξ, ζ - ξ⟫` for a.e. `x` and all `s, ζ, ξ`. -/
@[expose] def IsMonotonePStructure (p C₁ C₂ : ℝ)
    (A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    Prop :=
  IsPStructure p C₁ C₂ A ∧
    ∀ᵐ x ∂volume, ∀ (s : ℝ) (ζ ξ : EuclideanSpace ℝ (Fin N)),
      0 ≤ ⟪A x s ζ - A x s ξ, ζ - ξ⟫_ℝ

/-- Characterization of `IsMonotonePStructure`. -/
@[simp, grind =]
theorem isMonotonePStructure_iff {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} :
    IsMonotonePStructure p C₁ C₂ A ↔
      IsPStructure p C₁ C₂ A ∧
        ∀ᵐ x ∂volume, ∀ (s : ℝ) (ζ ξ : EuclideanSpace ℝ (Fin N)),
          0 ≤ ⟪A x s ζ - A x s ξ, ζ - ξ⟫_ℝ :=
  Iff.rfl

/-- Any `p`-structure operator vanishes at `ξ = 0` almost everywhere in `x` for every `s`. -/
theorem IsPStructure.ae_apply_zero {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hA : IsPStructure p C₁ C₂ A) :
    ∀ᵐ x ∂volume, ∀ s : ℝ, A x s 0 = 0 := by
  have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hA.2.2.1.ne'
  filter_upwards [hA.2.2.2] with x hx s
  have h0 := (hx s 0).2
  rw [norm_zero, Real.zero_rpow hp_sub, mul_zero] at h0
  exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))

/-- Under `IsCaratheodoryOp` and `IsPStructure`, if `g ∈ L^p(S)` then `A(·, u, g) ∈ L^{p/(p-1)}(S)`.
-/
theorem IsPStructure.memLp_comp {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {S : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : AEStronglyMeasurable u (volume.restrict S))
    (hgu : MemLp gu (ENNReal.ofReal p) (volume.restrict S)) :
    MemLp (fun x ↦ A x (u x) (gu x)) (ENNReal.ofReal (p / (p - 1))) (volume.restrict S) := by
  have hp1 : 1 < p := hAp.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  have hq_ne0 : ENNReal.ofReal (p / (p - 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hmeas := hAc.aestronglyMeasurable_comp hu hgu.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hq0.le]
  have hC2_nn : 0 ≤ C₂ := hAp.2.1.le
  have hgu_int : IntegrableOn (fun x ↦ ‖gu x‖ ^ p) S volume := by
    change Integrable _ (volume.restrict S)
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hgu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hpt : ∀ᵐ x ∂volume.restrict S,
      ‖A x (u x) (gu x)‖ₑ ^ (p / (p - 1)) ≤
        ENNReal.ofReal (C₂ ^ (p / (p - 1))) * ENNReal.ofReal (‖gu x‖ ^ p) := by
    filter_upwards [ae_restrict_of_ae hAp.2.2.2] with x hx
    have hnorm := (hx (u x) (gu x)).2
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC2_nn _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖A x (u x) (gu x)‖ ^ (p / (p - 1))
        ≤ (C₂ * ‖gu x‖ ^ (p - 1)) ^ (p / (p - 1)) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le
      _ = C₂ ^ (p / (p - 1)) * (‖gu x‖ ^ (p - 1)) ^ (p / (p - 1)) :=
          Real.mul_rpow hC2_nn (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C₂ ^ (p / (p - 1)) * ‖gu x‖ ^ p := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp_sub.ne']
  have hfin_int : ∫⁻ x in S, ‖A x (u x) (gu x)‖ₑ ^ (p / (p - 1)) ∂volume < ⊤ := by
    calc ∫⁻ x in S, ‖A x (u x) (gu x)‖ₑ ^ (p / (p - 1)) ∂volume
        ≤ ∫⁻ x in S, ENNReal.ofReal (C₂ ^ (p / (p - 1))) * ENNReal.ofReal (‖gu x‖ ^ p) ∂volume :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (C₂ ^ (p / (p - 1))) *
            ∫⁻ x in S, ENNReal.ofReal (‖gu x‖ ^ p) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C₂ ^ (p / (p - 1))) *
            ENNReal.ofReal (∫ x in S, ‖gu x‖ ^ p ∂volume) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hgu_int
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) hfin_int.ne

private lemma holderConjugate_ennreal_ofReal {p : ℝ} (hp1 : 1 < p) :
    (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp_sub
  refine ENNReal.holderConjugate_iff.mpr ?_
  rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum : (p / (p - 1))⁻¹ + p⁻¹ = 1 := by field_simp [hp0.ne', hp_sub.ne']; ring
  rw [hsum, ENNReal.ofReal_one]

/-- Under `IsCaratheodoryOp` and `IsPStructure`, the pairing `⟪A(x, u, gu), ψ⟫` is integrable
whenever `gu, ψ ∈ L^p(S)`. -/
theorem IsPStructure.integrable_inner_comp {p C₁ C₂ : ℝ}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {S : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {gu ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hu : AEStronglyMeasurable u (volume.restrict S))
    (hgu : MemLp gu (ENNReal.ofReal p) (volume.restrict S))
    (hψ : MemLp ψ (ENNReal.ofReal p) (volume.restrict S)) :
    IntegrableOn (fun x ↦ ⟪A x (u x) (gu x), ψ x⟫_ℝ) S volume := by
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    holderConjugate_ennreal_ofReal hAp.2.2.1
  exact ((hAp.memLp_comp hAc hu hgu).continuousLinearMap_comp (innerSL ℝ)).integrable_apply hψ

/-- Weak quasilinear supersolution `-div A(x, u, ∇u) ≥ g` in `Ω` (`u ∈ W^{1,p}_loc(Ω)`,
`g ∈ L^1_loc(Ω)`): for every nonnegative test function `φ ∈ C_c^∞(Ω)`,
`∫_Ω g φ ≤ ∫_Ω ⟪A(x, u, ∇u), ∇φ⟫`. -/
@[expose] def IsWeakQuasilinearSupersol (p : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
    HasWeakGradLoc p Ω u gu ∧ LocallyIntegrableOn g (Ω : Set _) volume ∧
      ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
        ∫ x in (Ω : Set _), g x * φ x ∂volume ≤
          ∫ x in (Ω : Set _), ⟪A x (u x) (gu x), gradient (φ : _ → ℝ) x⟫_ℝ ∂volume

/-- Characterization of `IsWeakQuasilinearSupersol`. -/
@[simp, grind =]
theorem isWeakQuasilinearSupersol_iff {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsWeakQuasilinearSupersol p Ω A g u ↔
      ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
        HasWeakGradLoc p Ω u gu ∧ LocallyIntegrableOn g (Ω : Set _) volume ∧
          ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
            ∫ x in (Ω : Set _), g x * φ x ∂volume ≤
              ∫ x in (Ω : Set _), ⟪A x (u x) (gu x), gradient (φ : _ → ℝ) x⟫_ℝ ∂volume :=
  Iff.rfl

/-- Weak quasilinear equation `-div A(x, u, ∇u) = g` in `Ω` (`u ∈ W^{1,p}_loc(Ω)`,
`g ∈ L^1_loc(Ω)`): for all test functions `φ ∈ C_c^∞(Ω)`,
`∫_Ω ⟪A(x, u, ∇u), ∇φ⟫ = ∫_Ω g φ`. -/
@[expose] def IsWeakQuasilinearSol (p : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
    HasWeakGradLoc p Ω u gu ∧ LocallyIntegrableOn g (Ω : Set _) volume ∧
      ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set _), ⟪A x (u x) (gu x), gradient (φ : _ → ℝ) x⟫_ℝ ∂volume =
          ∫ x in (Ω : Set _), g x * φ x ∂volume

/-- Characterization of `IsWeakQuasilinearSol`. -/
@[simp, grind =]
theorem isWeakQuasilinearSol_iff {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g u : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsWeakQuasilinearSol p Ω A g u ↔
      ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
        HasWeakGradLoc p Ω u gu ∧ LocallyIntegrableOn g (Ω : Set _) volume ∧
          ∀ φ : 𝓓(Ω, ℝ),
            ∫ x in (Ω : Set _), ⟪A x (u x) (gu x), gradient (φ : _ → ℝ) x⟫_ℝ ∂volume =
              ∫ x in (Ω : Set _), g x * φ x ∂volume :=
  Iff.rfl

/-- Every weak solution of `-div A(x, u, ∇u) = g` is a weak supersolution. -/
theorem IsWeakQuasilinearSol.to_supersol {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsWeakQuasilinearSol p Ω A g u) :
    IsWeakQuasilinearSupersol p Ω A g u := by
  rcases h with ⟨gu, hgu, hg, heq⟩
  exact ⟨gu, hgu, hg, fun φ _ ↦ (heq φ).ge⟩

/-- Lowering the right-hand side `g₂ ≤ g₁` preserves `IsWeakQuasilinearSupersol`. -/
theorem IsWeakQuasilinearSupersol.of_le_rhs {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g₁ g₂ u : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsWeakQuasilinearSupersol p Ω A g₁ u) (hg₂ : LocallyIntegrableOn g₂ (Ω : Set _) volume)
    (hle : ∀ᵐ x ∂volume.restrict (Ω : Set _), g₂ x ≤ g₁ x) :
    IsWeakQuasilinearSupersol p Ω A g₂ u := by
  rcases h with ⟨gu, hgu, hg₁, hineq⟩
  refine ⟨gu, hgu, hg₂, fun φ hφ ↦ ?_⟩
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  have hK : IsCompact (tsupport (φ : EuclideanSpace ℝ (Fin N) → ℝ)) := φ.hasCompactSupport
  have hint_fn : ∀ {k : EuclideanSpace ℝ (Fin N) → ℝ}, LocallyIntegrableOn k (Ω : Set _) volume →
      IntegrableOn (fun x ↦ k x * φ x) (Ω : Set _) volume := fun {k} hk ↦ by
    have hk_int := hk.integrableOn_compact_subset φ.tsupport_subset hK
    have hmul : IntegrableOn (fun x ↦ k x * φ x) (tsupport (φ : _ → ℝ)) volume :=
      (hk_int.norm.const_mul (max M 0)).mono'
        (hk_int.aestronglyMeasurable.mul φ.contDiff.continuous.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (abs_nonneg _))
    have heq : (fun x ↦ k x * φ x) =
        (tsupport (φ : _ → ℝ)).indicator (fun x ↦ k x * φ x) := by
      ext x; by_cases hx : x ∈ tsupport (φ : _ → ℝ)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [IntegrableOn, heq]
    exact ((integrable_indicator_iff hK.measurableSet).mpr hmul).integrableOn
  have h1 : IntegrableOn (fun x ↦ g₂ x * φ x) (Ω : Set _) volume := hint_fn hg₂
  have h2 : IntegrableOn (fun x ↦ g₁ x * φ x) (Ω : Set _) volume := hint_fn hg₁
  have hmono := integral_mono_ae h1 h2 (hle.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (hφ x))
  exact hmono.trans (hineq φ hφ)

/-- Any weak supersolution with a.e. nonnegative right-hand side satisfies `-div A(x, u, ∇u) ≥ 0`.
-/
theorem IsWeakQuasilinearSupersol.zero_of_nonneg_rhs {p : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsWeakQuasilinearSupersol p Ω A g u)
    (hnn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ g x) :
    IsWeakQuasilinearSupersol p Ω A 0 u :=
  h.of_le_rhs (locallyIntegrableOn_const 0) hnn

/-- Shifting `u` down by a constant `a` produces a weak supersolution for `A(x, · + a, ·)`. -/
theorem IsWeakQuasilinearSupersol.sub_const {p : ℝ} (hp : 1 ≤ p)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g u : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsWeakQuasilinearSupersol p Ω A g u) (a : ℝ) :
    IsWeakQuasilinearSupersol p Ω (fun x s ξ ↦ A x (s + a) ξ) g (fun x ↦ u x - a) := by
  rcases h with ⟨gu, hgu, hg, hineq⟩
  refine ⟨gu, hgu.sub_const hp a, hg, fun φ hφ ↦ ?_⟩
  simpa only [sub_add_cancel] using hineq φ hφ

/-- Canonical `p`-Laplace operator `(x, s, ξ) ↦ ‖ξ‖^(p - 2) • ξ` as a Carathéodory operator. -/
theorem pLaplaceVec_isCaratheodoryOp {p : ℝ} (hp1 : 1 < p) :
    IsCaratheodoryOp (fun (_ : EuclideanSpace ℝ (Fin N)) (_ : ℝ)
      (ξ : EuclideanSpace ℝ (Fin N)) ↦ pLaplaceVec p ξ) :=
  ⟨fun _ _ ↦ measurable_const,
    Eventually.of_forall fun _ ↦ (continuous_pLaplaceVec hp1).comp continuous_snd⟩

/-- Canonical `p`-Laplace operator satisfies `IsMonotonePStructure p 1 1`. -/
theorem pLaplaceVec_isMonotonePStructure {p : ℝ} (hp1 : 1 < p) :
    IsMonotonePStructure p 1 1 (fun (_ : EuclideanSpace ℝ (Fin N)) (_ : ℝ)
      (ξ : EuclideanSpace ℝ (Fin N)) ↦ pLaplaceVec p ξ) :=
  ⟨⟨zero_lt_one, zero_lt_one, hp1, Eventually.of_forall fun _ _ ξ ↦
    ⟨by rw [one_mul, real_inner_comm, inner_pLaplaceVec_self hp1],
      by rw [one_mul, norm_pLaplaceVec hp1]⟩⟩,
    Eventually.of_forall fun _ _ ζ ξ ↦ inner_pLaplaceVec_sub_nonneg hp1 ζ ξ⟩

/-- Concrete `u`-dependent quasilinear operator `(2 + sin s) • pLaplaceVec p ξ` demonstrating
operators that are monotone in `ξ` without global operator monotonicity in `u`. -/
def sinWeightedPLaplaceVec (p : ℝ) (_x : EuclideanSpace ℝ (Fin N)) (s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (2 + Real.sin s) • pLaplaceVec p ξ

/-- `sinWeightedPLaplaceVec p` is a Carathéodory operator for `1 < p`. -/
theorem sinWeightedPLaplaceVec_isCaratheodoryOp {p : ℝ} (hp1 : 1 < p) :
    IsCaratheodoryOp (sinWeightedPLaplaceVec (N := N) p) :=
  ⟨fun _ _ ↦ measurable_const,
    Eventually.of_forall fun _ ↦
      (continuous_const.add (Real.continuous_sin.comp continuous_fst)).smul
        ((continuous_pLaplaceVec hp1).comp continuous_snd)⟩

/-- `sinWeightedPLaplaceVec p` satisfies `IsMonotonePStructure p 1 3` for `1 < p`. -/
theorem sinWeightedPLaplaceVec_isMonotonePStructure {p : ℝ} (hp1 : 1 < p) :
    IsMonotonePStructure p 1 3 (sinWeightedPLaplaceVec (N := N) p) := by
  refine ⟨⟨zero_lt_one, by norm_num, hp1, Eventually.of_forall fun _ s ξ ↦ ⟨?_, ?_⟩⟩,
    Eventually.of_forall fun _ s ζ ξ ↦ ?_⟩
  · have hsin : 1 ≤ 2 + Real.sin s := by linarith [Real.neg_one_le_sin s]
    rw [sinWeightedPLaplaceVec, real_inner_smul_right, one_mul, real_inner_comm,
      inner_pLaplaceVec_self hp1]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg ξ) p) hsin
  · have hsin_nn : 0 ≤ 2 + Real.sin s := by linarith [Real.neg_one_le_sin s]
    have hsin_le : 2 + Real.sin s ≤ 3 := by linarith [Real.sin_le_one s]
    rw [sinWeightedPLaplaceVec, norm_smul, Real.norm_of_nonneg hsin_nn, norm_pLaplaceVec hp1]
    exact mul_le_mul_of_nonneg_right hsin_le (Real.rpow_nonneg (norm_nonneg ξ) _)
  · have hsin_nn : 0 ≤ 2 + Real.sin s := by linarith [Real.neg_one_le_sin s]
    rw [sinWeightedPLaplaceVec, sinWeightedPLaplaceVec, ← smul_sub, real_inner_smul_left]
    exact mul_nonneg hsin_nn (inner_pLaplaceVec_sub_nonneg hp1 ζ ξ)

end CaratheodoryAndWeakSol

/-! ### 3. Bounded Nonnegative `W^{1,p}_0(V)` Test-Function Approximation -/

section TestApproximation

variable {N : ℕ}

private lemma integral_monoCLM_rhs_eq {V Ω : Opens (EuclideanSpace ℝ (Fin N))} (hV : V ≤ Ω)
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (φ : 𝓓(V, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        g x * (TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) x ∂volume =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))), g x * φ x ∂volume := by
  let φΩ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  have hfun : (fun x ↦ g x * φΩ x) = fun x ↦ g x * φ x := by
    ext y; simp [φΩ, TestFunction.monoCLM_apply, hV]
  rw [hfun]
  have hzero_off : ∀ x ∉ (V : Set (EuclideanSpace ℝ (Fin N))), g x * φ x = 0 := fun x hxV ↦ by
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxV (φ.tsupport_subset h)
    rw [h0, mul_zero]
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), g x * φ x ∂volume
      = ∫ x, g x * φ x ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦
            hzero_off x fun hxV ↦ hxΩ (hV hxV)
    _ = ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))), g x * φ x ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off).symm

private lemma integral_monoCLM_lhs_eq {V Ω : Opens (EuclideanSpace ℝ (Fin N))} (hV : V ≤ Ω)
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (φ : 𝓓(V, ℝ)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ⟪F x, gradient ((TestFunction.monoCLM ℝ φ : 𝓓(Ω, ℝ)) : _ → ℝ) x⟫_ℝ ∂volume =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))), ⟪F x, gradient (φ : _ → ℝ) x⟫_ℝ ∂volume := by
  let φΩ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  have hfun : (φΩ : EuclideanSpace ℝ (Fin N) → ℝ) = (φ : _ → ℝ) := by
    ext y; simp [φΩ, TestFunction.monoCLM_apply, hV]
  rw [hfun]
  have hzero_off : ∀ x ∉ (V : Set (EuclideanSpace ℝ (Fin N))),
      ⟪F x, gradient (φ : _ → ℝ) x⟫_ℝ = 0 := fun x hxV ↦ by
    have h0 : gradient (φ : _ → ℝ) x = 0 := by
      rw [gradient, image_eq_zero_of_notMem_tsupport fun h ↦
        hxV (φ.tsupport_subset (tsupport_fderiv_subset ℝ h)), map_zero]
    rw [h0, inner_zero_right]
  calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), ⟪F x, gradient (φ : _ → ℝ) x⟫_ℝ ∂volume
      = ∫ x, ⟪F x, gradient (φ : _ → ℝ) x⟫_ℝ ∂volume :=
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦
            hzero_off x fun hxV ↦ hxΩ (hV hxV)
    _ = ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))), ⟪F x, gradient (φ : _ → ℝ) x⟫_ℝ ∂volume :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off).symm

private lemma exists_bounded_testFunction_near_w1p0 {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {V : Opens (EuclideanSpace ℝ (Fin N))}
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (ψ : 𝓓(V, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    let w : TauCeti.W1p0 volume V (ENNReal.ofReal p) :=
      ⟨TauCeti.W1p.clamp (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ∞) ha hb
          (TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) ψ),
        TauCeti.W1p.clamp_mem_w1p0Submodule (ENNReal.ofReal_ne_top : ENNReal.ofReal p ≠ ∞) ha hb
          (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _)⟩
    ∃ φ : 𝓓(V, ℝ),
      (∀ x, a ≤ φ x ∧ φ x ≤ b) ∧
      ‖TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) φ -
          (w : TauCeti.W1p volume V (ENNReal.ofReal p))‖ < ε := by
  intro w
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let ext : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p) :=
    (TauCeti.W1p0.extendByZeroL (le_top : V ≤ ⊤) w :
      TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin N))) (ENNReal.ofReal p))
  let K : Set (EuclideanSpace ℝ (Fin N)) := tsupport (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport
  have hKV : K ⊆ (V : Set (EuclideanSpace ℝ (Fin N))) := ψ.tsupport_subset
  have hct_ex : ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆ (V : Set (EuclideanSpace ℝ (Fin N))) := by
    rcases K.eq_empty_or_nonempty with hemp | _
    · exact ⟨1, one_pos, by simp [hemp]⟩
    · exact hK.exists_cthickening_subset_open V.isOpen hKV
  obtain ⟨δ, hδ, hctV⟩ := hct_ex
  let f : EuclideanSpace ℝ (Fin N) → ℝ :=
    K.indicator fun x ↦ min (max (TauCeti.W1p.value ext x) a) b
  have hf_bounds : ∀ x, a ≤ f x ∧ f x ≤ b := fun x ↦ by
    dsimp only [f]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact ⟨le_min (le_max_right _ _) (ha.trans hb), min_le_right _ _⟩
    · rw [indicator_of_notMem hx]
      exact ⟨ha, hb⟩
  have hf_tsupp : tsupport f ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK.isClosed
    by_contra hxK
    exact hx (indicator_of_notMem hxK _)
  have hf_ae : f =ᵐ[volume] TauCeti.W1p.value ext := by
    have hext_val : TauCeti.W1p.value ext =ᵐ[volume]
        (V : Set (EuclideanSpace ℝ (Fin N))).indicator
          (TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) :
            EuclideanSpace ℝ (Fin N) → ℝ) := by
      dsimp only [ext]
      rw [TauCeti.W1p0.value_extendByZeroL]
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ V.isOpen.measurableSet.nullMeasurableSet
          (SetLike.coe_subset_coe.mpr (le_top : V ≤ ⊤))
          (TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)))
    have hV_ae : TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p))
        =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ min (max ((ψ : 𝓓(V, ℝ)) x) a) b := by
      filter_upwards [TauCeti.W1p.value_clamp_ae hp_top ha hb
          (TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) ψ),
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := ENNReal.ofReal p) ψ]
        with x h1 h2
      rw [h1, h2]
    have hV_ae' : ∀ᵐ x ∂volume, x ∈ (V : Set (EuclideanSpace ℝ (Fin N))) →
        TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x =
          min (max ((ψ : 𝓓(V, ℝ)) x) a) b :=
      (ae_restrict_iff' V.isOpen.measurableSet).mp hV_ae
    filter_upwards [hext_val, hV_ae'] with x hx1 hx2
    rw [hx1]
    dsimp only [f]
    by_cases hxV : x ∈ (V : Set (EuclideanSpace ℝ (Fin N)))
    · rw [indicator_of_mem hxV, hx2 hxV]
      by_cases hxK : x ∈ K
      · have h1 : a ≤ min (max ((ψ : 𝓓(V, ℝ)) x) a) b :=
          le_min (le_max_right _ _) (ha.trans hb)
        have h2 : min (max ((ψ : 𝓓(V, ℝ)) x) a) b ≤ b := min_le_right _ _
        rw [indicator_of_mem hxK, hx1, indicator_of_mem hxV, hx2 hxV,
          max_eq_left h1, min_eq_left h2]
      · have h0 : (ψ : 𝓓(V, ℝ)) x = 0 := image_eq_zero_of_notMem_tsupport hxK
        rw [indicator_of_notMem hxK, h0, max_eq_left ha, min_eq_left hb]
    · have hxK : x ∉ K := fun h ↦ hxV (hKV h)
      rw [indicator_of_notMem hxK, indicator_of_notMem hxV]
  let bumpSeq : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := fun k ↦
    ⟨min δ (1 / ((k : ℝ) + 1)) / 2, min δ (1 / ((k : ℝ) + 1)),
      half_pos (lt_min hδ (by positivity)), half_lt_self (lt_min hδ (by positivity))⟩
  have hbump_r0 : Tendsto (fun k ↦ (bumpSeq k).rOut) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (lt_min hδ (by positivity)).le)
      fun k ↦ min_le_right _ _
  have hmoll_tend := TauCeti.W1p.tendsto_normedBumpL (mu := volume) hp_top hbump_r0 ext
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hmoll_tend ε hε
  have hkm : ‖TauCeti.W1p.normedBumpL hp_top (bumpSeq k) ext - ext‖ < ε := by
    simpa [dist_eq_norm] using hk k le_rfl
  let bump := bumpSeq k
  have hb_rOut : bump.rOut ≤ δ := min_le_left _ _
  let conv : EuclideanSpace ℝ (Fin N) → ℝ :=
    bump.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hf_memLp : MemLp f (ENNReal.ofReal p) volume := by
    have htop : MemLp (TauCeti.W1p.value ext) (ENNReal.ofReal p) volume := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.value ext)
    exact htop.ae_eq hf_ae.symm
  have hf_loc : LocallyIntegrable f volume :=
    hf_memLp.locallyIntegrable (ENNReal.one_le_ofReal.mpr hp)
  have hconv_cd : ContDiff ℝ (⊤ : ℕ∞) conv :=
    bump.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      bump.contDiff_normed hf_loc
  have hconv_supp : tsupport conv ⊆ Metric.cthickening δ K := by
    have hsub : Function.support conv ⊆ Metric.thickening bump.rOut K := by
      refine (support_convolution_subset _).trans ?_
      rw [bump.support_normed_eq, ← ball_add_zero]
      exact add_subset_add_left ((subset_tsupport f).trans hf_tsupp)
    exact (closure_mono hsub).trans
      ((closure_thickening_subset_cthickening _ _).trans (cthickening_mono hb_rOut K))
  have hconv_cpt : HasCompactSupport conv :=
    hK.cthickening.of_isClosed_subset (isClosed_tsupport conv) hconv_supp
  let φ : 𝓓(V, ℝ) := ⟨conv, hconv_cd, hconv_cpt, hconv_supp.trans hctV⟩
  have hφ_bounds : ∀ x, a ≤ φ x ∧ φ x ≤ b := fun x ↦ by
    change a ≤ conv x ∧ conv x ≤ b
    have hconv_eq : conv x = ∫ t, bump.normed volume t * f (x - t) ∂volume := by
      simp [conv, convolution_def]
    have hf_sub_meas : AEStronglyMeasurable (fun t ↦ f (x - t)) volume :=
      hf_memLp.aestronglyMeasurable.comp_measurePreserving (volume.measurePreserving_sub_left x)
    have hint_prod : Integrable (fun t ↦ bump.normed volume t * f (x - t)) volume := by
      refine (bump.integrable_normed.const_mul (max (-a) b)).mono'
        (bump.continuous_normed.aestronglyMeasurable.mul hf_sub_meas)
        (Eventually.of_forall fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bump.nonneg_normed t), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (bump.nonneg_normed t)
      exact abs_le.mpr ⟨by linarith [le_max_left (-a) b, (hf_bounds (x - t)).1],
        (hf_bounds (x - t)).2.trans (le_max_right (-a) b)⟩
    rw [hconv_eq]
    refine ⟨?_, ?_⟩
    · have hlo := integral_mono (bump.integrable_normed.const_mul a) hint_prod fun t ↦ by
        dsimp only
        rw [mul_comm a (bump.normed volume t)]
        exact mul_le_mul_of_nonneg_left (hf_bounds (x - t)).1 (bump.nonneg_normed t)
      simpa [integral_const_mul, bump.integral_normed] using hlo
    · have hhi := integral_mono hint_prod (bump.integrable_normed.const_mul b) fun t ↦ by
        dsimp only
        rw [mul_comm b (bump.normed volume t)]
        exact mul_le_mul_of_nonneg_left (hf_bounds (x - t)).2 (bump.nonneg_normed t)
      simpa [integral_const_mul, bump.integral_normed] using hhi
  have hf_memLp_top : MemLp f (ENNReal.ofReal p)
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
        Set (EuclideanSpace ℝ (Fin N)))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hf_memLp
  have htop_eq : TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
      (ENNReal.ofReal p) (TestFunction.monoCLM ℝ φ) =
      TauCeti.W1p.normedBumpL hp_top bump ext := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hval_ext : TauCeti.W1p.value ext = hf_memLp_top.toLp f := by
      refine Lp.ext ?_
      have hfae : f =ᵐ[volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
          Set (EuclideanSpace ℝ (Fin N)))] TauCeti.W1p.value ext := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using hf_ae
      filter_upwards [hf_memLp_top.coeFn_toLp, hfae] with x hx1 hx2
      rw [hx1, hx2]
    have hmoll_val : TauCeti.W1p.value (TauCeti.W1p.normedBumpL hp_top bump ext)
        =ᵐ[volume] conv := by
      have h1 := TauCeti.W1p.value_normedBumpL (mu := volume) hp_top bump ext
      have h2 := TauCeti.normedBumpLp_ae_eq_convolution
        (mu := volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin N))) :
          Set (EuclideanSpace ℝ (Fin N)))) hp_top bump hf_memLp_top
      simp only [Opens.coe_top, Measure.restrict_univ] at h1 h2
      rw [h1, hval_ext]
      exact h2
    have hmono_val : TauCeti.W1p.value
        (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
          (ENNReal.ofReal p) (TestFunction.monoCLM ℝ φ)) =ᵐ[volume] conv := by
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume)
          (p := ENNReal.ofReal p) (TestFunction.monoCLM ℝ φ)] with x hx
      simp only [hx, TestFunction.monoCLM_apply, le_rfl, le_top, and_self, ↓reduceIte]
      rfl
    simpa only [Opens.coe_top, Measure.restrict_univ] using hmono_val.trans hmoll_val.symm
  have hres_eq : TauCeti.W1p.restrictL (le_top : V ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
        (ENNReal.ofReal p) (TestFunction.monoCLM ℝ φ)) =
      TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) φ := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have htop_ae : TauCeti.W1p.value
        (TauCeti.W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
          (ENNReal.ofReal p)
          (TestFunction.monoCLM ℝ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin N))), ℝ)))
        =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))] φ :=
      ae_restrict_of_ae_restrict_of_subset (subset_univ _) <| by
        filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume)
            (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin N)))) (p := ENNReal.ofReal p)
            (TestFunction.monoCLM ℝ φ)] with x hx
        simp only [hx, TestFunction.monoCLM_apply, le_rfl, le_top, and_self, ↓reduceIte]
    filter_upwards [TauCeti.W1p.value_restrictL_ae (mu := volume) (p := ENNReal.ofReal p)
          (le_top : V ≤ ⊤) _,
        htop_ae,
        TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := ENNReal.ofReal p) φ]
      with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have hres_ext : TauCeti.W1p.restrictL (le_top : V ≤ ⊤) ext =
      (w : TauCeti.W1p volume V (ENNReal.ofReal p)) := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hext_val : TauCeti.W1p.value ext
        =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
        TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) := by
      dsimp only [ext]
      rw [TauCeti.W1p0.value_extendByZeroL]
      exact TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ V.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.mpr (le_top : V ≤ ⊤))
        (TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)))
    exact (TauCeti.W1p.value_restrictL_ae (mu := volume) (p := ENNReal.ofReal p)
      (le_top : V ≤ ⊤) ext).trans hext_val
  refine ⟨φ, hφ_bounds, ?_⟩
  rw [← hres_eq, htop_eq, ← hres_ext, ← map_sub]
  exact (TauCeti.W1p.norm_restrictL_le _ _).trans_lt hkm

/-- Clamping and mollification approximate any `w ∈ W^{1,p}_0(V)` satisfying `a ≤ w ≤ b` a.e.
(`a ≤ 0 ≤ b`, `1 ≤ p < ∞`) in `W^{1,p}(V)` by smooth test functions `φ_j ∈ C_c^∞(V)` obeying the
pointwise global bounds `a ≤ φ_j x ≤ b` everywhere. -/
theorem exists_testFunction_seq_tendsto_w1p0_of_Icc {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (V : Opens (EuclideanSpace ℝ (Fin N)))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (w : TauCeti.W1p0 volume V (ENNReal.ofReal p))
    (hwa : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))),
      a ≤ TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x)
    (hwb : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x ≤ b) :
    ∃ φSeq : ℕ → 𝓓(V, ℝ),
      (∀ j x, a ≤ φSeq j x ∧ φSeq j x ≤ b) ∧
      Tendsto (fun j ↦ TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) (φSeq j))
        atTop (𝓝 (w : TauCeti.W1p volume V (ENNReal.ofReal p))) := by
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hw_mem : (w : TauCeti.W1p volume V (ENNReal.ofReal p)) ∈
      closure (Set.range (TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p))) := by
    rw [← TauCeti.coe_w1p0Submodule]
    exact w.2
  rw [mem_closure_iff_seq_limit] at hw_mem
  obtain ⟨uSeq, hu_rng, hu_tend⟩ := hw_mem
  choose ψSeq hψSeq using fun j ↦ hu_rng j
  have hψ_tend : Tendsto
      (fun j ↦ TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) (ψSeq j))
      atTop (𝓝 (w : TauCeti.W1p volume V (ENNReal.ofReal p))) :=
    hu_tend.congr fun j ↦ (hψSeq j).symm
  have hclamp_eq : TauCeti.W1p.clamp hp_top ha hb (w : TauCeti.W1p volume V (ENNReal.ofReal p)) =
      (w : TauCeti.W1p volume V (ENNReal.ofReal p)) := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    filter_upwards [TauCeti.W1p.value_clamp_ae hp_top ha hb _, hwa, hwb] with x hcx hxa hxb
    rw [hcx, max_eq_left hxa, min_eq_left hxb]
  let wSeq : ℕ → TauCeti.W1p0 volume V (ENNReal.ofReal p) := fun j ↦
    ⟨TauCeti.W1p.clamp hp_top ha hb
        (TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) (ψSeq j)),
      TauCeti.W1p.clamp_mem_w1p0Submodule hp_top ha hb
        (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule _)⟩
  have hwSeq_tend : Tendsto (fun j ↦ (wSeq j : TauCeti.W1p volume V (ENNReal.ofReal p)))
      atTop (𝓝 (w : TauCeti.W1p volume V (ENNReal.ofReal p))) := by
    have hcont := (TauCeti.W1p.continuous_clamp (mu := volume) (Omega := V) (p := ENNReal.ofReal p)
      hp_top ha hb).tendsto (w : TauCeti.W1p volume V (ENNReal.ofReal p))
    rw [hclamp_eq] at hcont
    exact hcont.comp hψ_tend
  have hstep_j : ∀ j : ℕ, ∃ φ : 𝓓(V, ℝ),
      (∀ x, a ≤ φ x ∧ φ x ≤ b) ∧
      ‖TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) φ -
          (wSeq j : TauCeti.W1p volume V (ENNReal.ofReal p))‖ < 1 / ((j : ℝ) + 1) :=
    fun j ↦ exists_bounded_testFunction_near_w1p0 hp ha hb (ψSeq j) (by positivity)
  choose φSeq hφ_bounds hφ_dist using hstep_j
  refine ⟨φSeq, hφ_bounds, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hwSeq_tend (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
  have h1 : dist (TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) (φSeq j))
      (wSeq j : TauCeti.W1p volume V (ENNReal.ofReal p)) < ε / 2 := by
    rw [dist_eq_norm]
    have hinv : 1 / ((j : ℝ) + 1) < ε / 2 := by
      have hj2 : (N₂ : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hj
      have hpos : 0 < (j : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have : 2 / ε < (j : ℝ) + 1 := hN₂.trans_le (by linarith)
      have := (div_lt_iff₀ hε).mp this
      linarith
    exact (hφ_dist j).trans hinv
  have h2 : dist (wSeq j : TauCeti.W1p volume V (ENNReal.ofReal p))
      (w : TauCeti.W1p volume V (ENNReal.ofReal p)) < ε / 2 :=
    hN₁ j ((le_max_left N₁ N₂).trans hj)
  exact (dist_triangle _ _ _).trans_lt (by linarith)

private lemma exists_inner_lpPairing {p : ℝ} (hp1 : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (S : Set (EuclideanSpace ℝ (Fin N)))
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hF : MemLp F (ENNReal.ofReal (p / (p - 1))) (volume.restrict S)) :
    ∃ L : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p) (volume.restrict S) →L[ℝ] ℝ,
      ∀ v : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.ofReal p) (volume.restrict S),
        L v = ∫ x in S, ⟪F x, v x⟫_ℝ ∂volume := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hq1 : 1 ≤ p / (p - 1) := (one_le_div hp_sub).mpr (by linarith)
  have : Fact (1 ≤ ENNReal.ofReal (p / (p - 1))) := ⟨ENNReal.one_le_ofReal.mpr hq1⟩
  have : (ENNReal.ofReal (p / (p - 1))).HolderConjugate (ENNReal.ofReal p) :=
    holderConjugate_ennreal_ofReal hp1
  refine ⟨(innerSL ℝ (E := EuclideanSpace ℝ (Fin N))).lpPairing (volume.restrict S)
    (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) (hF.toLp _), fun v ↦ ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx, innerSL_apply_apply]

private lemma exists_testFunction_integral_tendsto_w1p0_Icc {p C₁ C₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω V : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ} {gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgu : HasWeakGradLoc p Ω u gu)
    (hg_loc : LocallyIntegrableOn g (Ω : Set (EuclideanSpace ℝ (Fin N))) volume)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (w : TauCeti.W1p0 volume V (ENNReal.ofReal p))
    (hwa : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))),
      a ≤ TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x)
    (hwb : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x ≤ b) :
    ∃ ψSeq : ℕ → 𝓓(V, ℝ),
      (∀ j x, a ≤ ψSeq j x ∧ ψSeq j x ≤ b) ∧
      Tendsto (fun j ↦ ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
          ⟪A x (u x) (gu x), gradient ((ψSeq j : 𝓓(V, ℝ)) : _ → ℝ) x⟫_ℝ ∂volume)
        atTop (𝓝 (∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
          ⟪A x (u x) (gu x),
            TauCeti.W1p.gradient (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume)) ∧
      Tendsto (fun j ↦ ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
          g x * (ψSeq j : 𝓓(V, ℝ)) x ∂volume)
        atTop (𝓝 (∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
          g x * TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x ∂volume)) := by
  have hp1 : 1 < p := hAp.2.2.1
  obtain ⟨φSeq, hφ_bounds, hφ_tend⟩ :=
    exists_testFunction_seq_tendsto_w1p0_of_Icc hp1.le V ha hb w hwa hwb
  have hV_le : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have hgrad_tend : Tendsto (fun j ↦ TauCeti.W1p.gradient
      (TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) (φSeq j)))
      atTop (𝓝 (TauCeti.W1p.gradient (w : TauCeti.W1p volume V (ENNReal.ofReal p)))) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL.continuous.tendsto _).comp hφ_tend
  have hval_tend : Tendsto (fun j ↦ TauCeti.W1p.value
      (TauCeti.W1p.ofTestFunctionₗ volume V (ENNReal.ofReal p) (φSeq j)))
      atTop (𝓝 (TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)))) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      (TauCeti.W1p.valueL.continuous.tendsto _).comp hφ_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_tend).exists_seq_tendsto_ae
  have hgV : IntegrableOn g (V : Set (EuclideanSpace ℝ (Fin N))) volume :=
    (hg_loc.integrableOn_compact_subset hVO hVc).mono_set subset_closure
  have huV_m : AEStronglyMeasurable u (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    hgu.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV_le) le_rfl)
  have hA_lp : MemLp (fun x ↦ A x (u x) (gu x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    hAp.memLp_comp hAc huV_m (hgu.2 V hVc hVO).2
  obtain ⟨L, hL_eval⟩ := exists_inner_lpPairing hp1 (V : Set (EuclideanSpace ℝ (Fin N))) hA_lp
  have hrhs_tend : Tendsto (fun j ↦ ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
      ⟪A x (u x) (gu x), gradient ((φSeq (ns j) : 𝓓(V, ℝ)) : _ → ℝ) x⟫_ℝ ∂volume)
      atTop (𝓝 (∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        ⟪A x (u x) (gu x),
          TauCeti.W1p.gradient (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume)) := by
    have hcont := (L.continuous.tendsto _).comp (hgrad_tend.comp hns_mono.tendsto_atTop)
    rw [hL_eval] at hcont
    refine hcont.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hL_eval]
    refine integral_congr_ae ?_
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume)
        (ENNReal.ofReal p) (φSeq (ns j))] with x hx
    rw [hx]
  have hlhs_tend : Tendsto (fun j ↦
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))), g x * (φSeq (ns j) : 𝓓(V, ℝ)) x ∂volume)
      atTop (𝓝 (∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        g x * TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x ∂volume)) := by
    let M : ℝ := max (-a) b
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * ‖g x‖) ?_
      (hgV.norm.const_mul M) ?_ ?_
    · intro j
      exact hgV.aestronglyMeasurable.mul
        (φSeq (ns j)).contDiff.continuous.aestronglyMeasurable.restrict
    · intro j
      exact Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [le_max_left (-a) b, (hφ_bounds (ns j) x).1],
            (hφ_bounds (ns j) x).2.trans (le_max_right (-a) b)⟩)
          (abs_nonneg _)
    · filter_upwards [hns_ae, ae_all_iff.mpr fun j ↦
          TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := ENNReal.ofReal p)
            (φSeq (ns j))] with x hx_ae hx_val
      have hcon : Tendsto (fun j ↦ (φSeq (ns j) : 𝓓(V, ℝ)) x) atTop
          (𝓝 (TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x)) := by
        refine hx_ae.congr fun j ↦ ?_
        rw [TauCeti.W1p.value_ofTestFunctionₗ, ← hx_val j, TauCeti.W1p.value_ofTestFunctionₗ]
      exact tendsto_const_nhds.mul hcon
  exact ⟨fun j ↦ φSeq (ns j), fun j ↦ hφ_bounds (ns j), hrhs_tend, hlhs_tend⟩

/-- Extending a weak supersolution inequality `-div A(x, u, ∇u) ≥ g` on `Ω` to any bounded
nonnegative test function `w ∈ W^{1,p}_0(V)` (`0 ≤ w ≤ M` a.e., `closure V ⊆ Ω` compact). -/
theorem IsWeakQuasilinearSupersol.integral_le_of_w1p0_bounded {p C₁ C₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω V : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : IsWeakQuasilinearSupersol p Ω A g u)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {M : ℝ} (hM : 0 ≤ M)
    (w : TauCeti.W1p0 volume V (ENNReal.ofReal p))
    (hw0 : 0 ≤ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
      TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)))
    (hwM : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))),
      TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x ≤ M) :
    ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      HasWeakGradLoc p Ω u gu ∧
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        g x * TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x ∂volume ≤
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        ⟪A x (u x) (gu x),
          TauCeti.W1p.gradient (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume := by
  rcases hsol with ⟨gu, hgu, hg_loc, hineq⟩
  refine ⟨gu, hgu, ?_⟩
  obtain ⟨ψSeq, hψ_bounds, hrhs_tend, hlhs_tend⟩ :=
    exists_testFunction_integral_tendsto_w1p0_Icc hAc hAp hgu hg_loc hVc hVO le_rfl hM w hw0 hwM
  have hV_le : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  refine le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall fun j ↦ ?_)
  let φΩ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ (ψSeq j)
  have hφΩ_nn : ∀ x, 0 ≤ φΩ x := fun x ↦ by
    simp only [φΩ, TestFunction.monoCLM_apply, le_rfl, hV_le, and_self, ↓reduceIte]
    exact (hψ_bounds j x).1
  have hineq_j := hineq φΩ hφΩ_nn
  rwa [integral_monoCLM_rhs_eq hV_le, integral_monoCLM_lhs_eq hV_le] at hineq_j

/-- Extending a homogeneous weak supersolution inequality `-div A(x, u, ∇u) ≥ 0` on `Ω` to any
nonnegative `w ∈ W^{1,p}_0(V)` (`0 ≤ w` a.e., without requiring boundedness of `w`). -/
theorem IsWeakQuasilinearSupersol.integral_nonneg_of_w1p0 {p C₁ C₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω V : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : IsWeakQuasilinearSupersol p Ω A 0 u)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (w : TauCeti.W1p0 volume V (ENNReal.ofReal p))
    (hw0 : 0 ≤ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
      TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p))) :
    ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      HasWeakGradLoc p Ω u gu ∧
      0 ≤ ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        ⟪A x (u x) (gu x),
          TauCeti.W1p.gradient (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume := by
  have hp1 : 1 < p := hAp.2.2.1
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rcases hsol with ⟨gu, hgu, hg_loc, hineq⟩
  refine ⟨gu, hgu, ?_⟩
  let wk : ℕ → TauCeti.W1p0 volume V (ENNReal.ofReal p) := fun k ↦
    ⟨TauCeti.W1p.clamp hp_top le_rfl (Nat.cast_nonneg k)
        (w : TauCeti.W1p volume V (ENNReal.ofReal p)),
      TauCeti.W1p.clamp_mem_w1p0Submodule hp_top le_rfl (Nat.cast_nonneg k) w.2⟩
  have hwk_nonneg : ∀ k : ℕ,
      0 ≤ ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        ⟪A x (u x) (gu x),
          TauCeti.W1p.gradient (wk k : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume :=
    fun k ↦ by
      have hwka : 0 ≤ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))]
          TauCeti.W1p.value (wk k : TauCeti.W1p volume V (ENNReal.ofReal p)) := by
        filter_upwards [TauCeti.W1p.value_clamp_ae hp_top le_rfl (Nat.cast_nonneg k)
            (w : TauCeti.W1p volume V (ENNReal.ofReal p))] with x hx
        rw [hx]
        exact le_min (le_max_right _ _) (Nat.cast_nonneg k)
      have hwkb : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))),
          TauCeti.W1p.value (wk k : TauCeti.W1p volume V (ENNReal.ofReal p)) x ≤ (k : ℝ) := by
        filter_upwards [TauCeti.W1p.value_clamp_ae hp_top le_rfl (Nat.cast_nonneg k)
            (w : TauCeti.W1p volume V (ENNReal.ofReal p))] with x hx
        rw [hx]
        exact min_le_right _ _
      obtain ⟨gu', hgu', hineq'⟩ :=
        IsWeakQuasilinearSupersol.integral_le_of_w1p0_bounded hAc hAp
          ⟨gu, hgu, hg_loc, hineq⟩ hVc hVO (Nat.cast_nonneg k) (wk k) hwka hwkb
      have hgu_eq : gu =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))] gu' :=
        ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVO) (hgu.ae_eq hgu')
      simp only [Pi.zero_apply, zero_mul, integral_zero] at hineq'
      refine hineq'.trans_eq (integral_congr_ae ?_)
      filter_upwards [hgu_eq] with x hx
      rw [hx]
  have hclamp_tend : Tendsto (fun k : ℕ ↦ (wk k : TauCeti.W1p volume V (ENNReal.ofReal p)))
      atTop (𝓝 (w : TauCeti.W1p volume V (ENNReal.ofReal p))) := by
    have hnat := TauCeti.W1p.tendsto_clamp_nat_atTop (mu := volume) (Omega := V) hp_top
      (w : TauCeti.W1p volume V (ENNReal.ofReal p))
    have hwk_eq : ∀ k : ℕ, (wk k : TauCeti.W1p volume V (ENNReal.ofReal p)) =
        TauCeti.W1p.clamp hp_top (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
          (w : TauCeti.W1p volume V (ENNReal.ofReal p)) := fun k ↦ by
      refine TauCeti.W1p.ext_value (Lp.ext ?_)
      filter_upwards [TauCeti.W1p.value_clamp_ae hp_top le_rfl (Nat.cast_nonneg k)
            (w : TauCeti.W1p volume V (ENNReal.ofReal p)),
          TauCeti.W1p.value_clamp_ae hp_top (neg_nonpos.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg k)
            (w : TauCeti.W1p volume V (ENNReal.ofReal p)), hw0] with x hx1 hx2 hx0
      dsimp only [Pi.zero_apply] at hx0
      rw [hx1, hx2, max_eq_left hx0, max_eq_left (by linarith : -(k : ℝ) ≤ _)]
    exact hnat.congr fun k ↦ (hwk_eq k).symm
  have hgrad_tend : Tendsto (fun k : ℕ ↦ TauCeti.W1p.gradient
      (wk k : TauCeti.W1p volume V (ENNReal.ofReal p)))
      atTop (𝓝 (TauCeti.W1p.gradient (w : TauCeti.W1p volume V (ENNReal.ofReal p)))) := by
    simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
      (TauCeti.W1p.gradientL.continuous.tendsto _).comp hclamp_tend
  have hV_le : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have huV_m : AEStronglyMeasurable u (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    hgu.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hV_le) le_rfl)
  have hA_lp : MemLp (fun x ↦ A x (u x) (gu x)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (V : Set (EuclideanSpace ℝ (Fin N)))) :=
    hAp.memLp_comp hAc huV_m (hgu.2 V hVc hVO).2
  obtain ⟨L, hL_eval⟩ := exists_inner_lpPairing hp1 (V : Set (EuclideanSpace ℝ (Fin N))) hA_lp
  have hlim : Tendsto (fun k : ℕ ↦ L (TauCeti.W1p.gradient (wk k : TauCeti.W1p volume V _)))
      atTop (𝓝 (L (TauCeti.W1p.gradient (w : TauCeti.W1p volume V _)))) :=
    (L.continuous.tendsto _).comp hgrad_tend
  rw [hL_eval] at hlim
  exact ge_of_tendsto (hlim.congr fun k ↦ hL_eval _) (Eventually.of_forall hwk_nonneg)

/-- Extending a weak quasilinear equation `-div A(x, u, ∇u) = g` on `Ω` to any bounded
test function `w ∈ W^{1,p}_0(V)` (`|w| ≤ M` a.e., `closure V ⊆ Ω` compact). -/
theorem IsWeakQuasilinearSol.integral_eq_of_w1p0_bounded {p C₁ C₂ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω V : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hAc : IsCaratheodoryOp A) (hAp : IsPStructure p C₁ C₂ A)
    {g u : EuclideanSpace ℝ (Fin N) → ℝ} (hsol : IsWeakQuasilinearSol p Ω A g u)
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin N)))))
    (hVO : closure (V : Set (EuclideanSpace ℝ (Fin N))) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {M : ℝ} (hM : 0 ≤ M)
    (w : TauCeti.W1p0 volume V (ENNReal.ofReal p))
    (hw_bdd : ∀ᵐ x ∂volume.restrict (V : Set (EuclideanSpace ℝ (Fin N))),
      |TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x| ≤ M) :
    ∃ gu : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N),
      HasWeakGradLoc p Ω u gu ∧
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        ⟪A x (u x) (gu x),
          TauCeti.W1p.gradient (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x⟫_ℝ ∂volume =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        g x * TauCeti.W1p.value (w : TauCeti.W1p volume V (ENNReal.ofReal p)) x ∂volume := by
  rcases hsol with ⟨gu, hgu, hg_loc, heq⟩
  refine ⟨gu, hgu, ?_⟩
  obtain ⟨ψSeq, _, hrhs_tend, hlhs_tend⟩ :=
    exists_testFunction_integral_tendsto_w1p0_Icc hAc hAp hgu hg_loc hVc hVO
      (neg_nonpos.mpr hM) hM w (hw_bdd.mono fun _ hx ↦ (abs_le.mp hx).1)
      (hw_bdd.mono fun _ hx ↦ (abs_le.mp hx).2)
  have hV_le : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have heq_j : ∀ j : ℕ,
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))),
        ⟪A x (u x) (gu x), gradient ((ψSeq j : 𝓓(V, ℝ)) : _ → ℝ) x⟫_ℝ ∂volume =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin N))), g x * (ψSeq j : 𝓓(V, ℝ)) x ∂volume :=
    fun j ↦ by
      have heqj := heq (TestFunction.monoCLM ℝ (ψSeq j))
      rwa [integral_monoCLM_lhs_eq hV_le, integral_monoCLM_rhs_eq hV_le] at heqj
  exact tendsto_nhds_unique hrhs_tend (hlhs_tend.congr fun j ↦ (heq_j j).symm)

end TestApproximation

end PDE
