module

public import PaperLib.Analysis.CStarAlgebra.MatrixCoeffPosDefGNS.PositiveDefiniteGNS
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Compact
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

/-!
# Weak-Star Closedness and Banach–Alaoglu Compactness for Positive-Definite Functionals

This module embeds the sub-normalized positive-definite cone $\mathcal{P}_{\le 1}(G)$ into the
weak-$\star$ dual $(L^1(G, \mu))^*$ via $\psi \mapsto \Lambda_\psi(f) = \int_G f\,\psi\,d\mu$,
and establishes convexity, extreme-point preservation, weak-$\star$ closedness, and
Banach–Alaoglu weak-$\star$ compactness for its image $\Lambda(\mathcal{P}_{\le 1}(G))$.

All results are proved under standard Lean axioms without unimodularity or $L^1$ involution.

## Main declarations
* `posDefToWeakDual`, `posDefToWeakDual_apply`, `norm_posDefToWeakDual_le_one`,
  `posDefToWeakDual_zero`, `posDefToWeakDual_convex_combo`, `posDefToWeakDual_injective`
* `posDefLeOneWeakDualSet`, `convex_posDefLeOneWeakDualSet`, `extremePoints_posDefLeOneWeakDualSet`
* `isClosed_posDefLeOneWeakDualSet`, `isCompact_posDefLeOneWeakDualSet`
* `zero_mem_posDefLeOneWeakDualSet`, `const_one_mem_posDefLeOneWeakDualSet`,
  `const_one_ne_zero_posDefToWeakDual`
-/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ComplexOrder ENNReal InnerProductSpace NNReal Pointwise

namespace RepresentationTheory.FellUnitaryDualTop

universe u

section WeakDualEmbedding

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
private lemma norm_le_one_of_mem_continuousPosDefLeOne {ψ : G → ℂ}
    (hψ : ψ ∈ ContinuousPosDefLeOne G) (g : G) : ‖ψ g‖ ≤ 1 := by
  rw [mem_continuousPosDefLeOne_iff] at hψ; exact (hψ.2.1.norm_le g).trans hψ.2.2

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma integrable_coeFn_mul_posDef (μ : Measure G)
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (f : Lp ℂ 1 μ) :
    Integrable (fun g : G ↦ f g * ψ g) μ := by
  simpa only [mul_comm (ψ _)] using (L1.integrable_coeFn f).bdd_mul
    (mem_continuousPosDefLeOne_iff.mp hψ).1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun g ↦ norm_le_one_of_mem_continuousPosDefLeOne hψ g)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
private lemma norm_integral_coeFn_mul_le (μ : Measure G)
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (f : Lp ℂ 1 μ) :
    ‖∫ g : G, f g * ψ g ∂μ‖ ≤ ‖f‖ := by
  rw [L1.norm_eq_integral_norm f]
  exact (norm_integral_le_integral_norm _).trans <| integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (L1.integrable_coeFn f).norm
    (Filter.Eventually.of_forall fun g ↦ (norm_mul (f g) (ψ g)).trans_le
      (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_continuousPosDefLeOne hψ g)))

private noncomputable def posDefToStrongDual (μ : Measure G)
    (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G) : StrongDual ℂ (Lp ℂ 1 μ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ g : G, f g * ψ g ∂μ
      map_add' := fun f₁ f₂ ↦ by
        rw [← integral_add (integrable_coeFn_mul_posDef μ hψ f₁)
          (integrable_coeFn_mul_posDef μ hψ f₂)]
        exact integral_congr_ae <| (Lp.coeFn_add f₁ f₂).mono fun g hg ↦ by
          dsimp only; rw [hg, Pi.add_apply, add_mul]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        exact integral_congr_ae <| (Lp.coeFn_smul c f).mono fun g hg ↦ by
          dsimp only; rw [hg, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc] }
    1 fun f ↦ (norm_integral_coeFn_mul_le μ hψ f).trans_eq (one_mul _).symm

/-- Weak-$\star$ linear functional $\Lambda_\psi(f) = \int_G f(g)\,\psi(g)\,d\mu(g)$ on
$L^1(G, \mu)$ associated to $\psi \in \mathcal{P}_{\le 1}(G)$. -/
noncomputable def posDefToWeakDual (μ : Measure G)
    (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G) : WeakDual ℂ (Lp ℂ 1 μ) :=
  StrongDual.toWeakDual (posDefToStrongDual μ ψ hψ)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
@[simp] theorem posDefToWeakDual_apply (μ : Measure G)
    (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G) (f : Lp ℂ 1 μ) :
    posDefToWeakDual μ ψ hψ f = ∫ g : G, f g * ψ g ∂μ := by rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem norm_posDefToWeakDual_le_one (μ : Measure G)
    (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G) :
    ‖(posDefToWeakDual μ ψ hψ).toStrongDual‖ ≤ 1 := by
  change ‖posDefToStrongDual μ ψ hψ‖ ≤ 1; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem posDefToWeakDual_zero (μ : Measure G) :
    posDefToWeakDual μ (0 : G → ℂ)
      (mem_continuousPosDefLeOne_iff.mpr ⟨continuous_const, isGroupPosDef_zero, by simp⟩) = 0 :=
  WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun f ↦ by simp)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem posDefToWeakDual_convex_combo (μ : Measure G)
    {ψ₁ ψ₂ : G → ℂ} (h₁ : ψ₁ ∈ ContinuousPosDefLeOne G) (h₂ : ψ₂ ∈ ContinuousPosDefLeOne G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    posDefToWeakDual μ (a • ψ₁ + b • ψ₂) (convex_continuousPosDefLeOne h₁ h₂ ha hb hab) =
      a • posDefToWeakDual μ ψ₁ h₁ + b • posDefToWeakDual μ ψ₂ h₂ := by
  refine WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun f ↦ ?_)
  have hlhs : (posDefToWeakDual μ (a • ψ₁ + b • ψ₂)
      (convex_continuousPosDefLeOne h₁ h₂ ha hb hab)).toStrongDual f =
      ∫ g : G, f g * ((a : ℂ) * ψ₁ g + (b : ℂ) * ψ₂ g) ∂μ := by
    simp only [WeakDual.toStrongDual_apply, posDefToWeakDual_apply, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul]
  have hrhs : (a • posDefToWeakDual μ ψ₁ h₁ + b • posDefToWeakDual μ ψ₂ h₂).toStrongDual f =
      (a : ℂ) * (∫ g : G, f g * ψ₁ g ∂μ) + (b : ℂ) * (∫ g : G, f g * ψ₂ g ∂μ) := by
    simp only [WeakDual.toStrongDual_apply, map_add, add_apply]
    change a • (∫ g : G, f g * ψ₁ g ∂μ) + b • (∫ g : G, f g * ψ₂ g ∂μ) = _
    simp only [Complex.real_smul]
  rw [hlhs, hrhs, ← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_coeFn_mul_posDef μ h₁ f).const_mul _)
    ((integrable_coeFn_mul_posDef μ h₂ f).const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by ring)

omit [IsTopologicalGroup G] in
/-- The map $\psi \mapsto \Lambda_\psi$ from $\mathcal{P}_{\le 1}(G)$ into
$(L^1(G, \mu))^*$ is injective. -/
theorem posDefToWeakDual_injective (μ : Measure G) [μ.IsHaarMeasure]
    {ψ₁ ψ₂ : G → ℂ} (h₁ : ψ₁ ∈ ContinuousPosDefLeOne G) (h₂ : ψ₂ ∈ ContinuousPosDefLeOne G)
    (heq : posDefToWeakDual μ ψ₁ h₁ = posDefToWeakDual μ ψ₂ h₂) : ψ₁ = ψ₂ := by
  by_contra hne
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, ψ₁ g₀ ≠ ψ₂ g₀ := by
    by_contra h; exact hne (funext fun g ↦ not_not.mp fun hg ↦ h ⟨g, hg⟩)
  let δ : ℂ := ψ₁ g₀ - ψ₂ g₀
  have hnorm_pos : 0 < ‖δ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hg₀))
  have hcont₁ : Continuous ψ₁ := (mem_continuousPosDefLeOne_iff.mp h₁).1
  have hcont₂ : Continuous ψ₂ := (mem_continuousPosDefLeOne_iff.mp h₂).1
  let F : G → ℝ := fun g ↦ (starRingEnd ℂ δ * (ψ₁ g - ψ₂ g)).re
  have hF_cont : Continuous F :=
    Complex.continuous_re.comp (continuous_const.mul (hcont₁.sub hcont₂))
  have hF_g₀ : F g₀ = ‖δ‖ ^ 2 := by
    change (starRingEnd ℂ δ * δ).re = ‖δ‖ ^ 2
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  obtain ⟨K, hK_comp, hg₀K, hKU⟩ := exists_compact_subset
    (isOpen_Ioi.preimage hF_cont) (show ‖δ‖ ^ 2 / 2 < F g₀ by rw [hF_g₀]; linarith)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_lt : μ K < ∞ := hK_comp.measure_lt_top
  have hK_pos : 0 < μ K :=
    (isOpen_interior.measure_pos μ ⟨g₀, hg₀K⟩).trans_le (measure_mono interior_subset)
  let f : Lp ℂ 1 μ := indicatorConstLp 1 hK_meas hK_lt.ne (starRingEnd ℂ δ)
  have hsub : posDefToWeakDual μ ψ₁ h₁ f - posDefToWeakDual μ ψ₂ h₂ f =
      ∫ g in K, starRingEnd ℂ δ * (ψ₁ g - ψ₂ g) ∂μ := by
    simp only [posDefToWeakDual_apply]
    rw [← integral_sub (integrable_coeFn_mul_posDef μ h₁ f)
      (integrable_coeFn_mul_posDef μ h₂ f)]
    have hdiff : (fun g : G ↦ f g * ψ₁ g - f g * ψ₂ g) =ᵐ[μ]
        K.indicator (fun g : G ↦ starRingEnd ℂ δ * (ψ₁ g - ψ₂ g)) := by
      filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hK_meas) (hμs := hK_lt.ne)
        (c := starRingEnd ℂ δ)] with g hg
      rw [hg]; by_cases hgK : g ∈ K <;> simp [hgK, mul_sub]
    rw [integral_congr_ae hdiff, integral_indicator hK_meas]
  have hre : (0 : ℝ) = ∫ g in K, F g ∂μ := by
    have h0 := congrArg Complex.re ((show posDefToWeakDual μ ψ₁ h₁ f -
      posDefToWeakDual μ ψ₂ h₂ f = 0 by rw [heq, sub_self]).symm.trans hsub)
    rw [Complex.zero_re] at h0
    exact h0.trans (integral_re ((continuous_const.mul (hcont₁.sub
      hcont₂)).continuousOn.integrableOn_compact hK_comp)).symm
  have hlow : (‖δ‖ ^ 2 / 2) * μ.real K ≤ ∫ g in K, F g ∂μ := by
    rw [← show ∫ _ in K, (‖δ‖ ^ 2 / 2 : ℝ) ∂μ = (‖δ‖ ^ 2 / 2) * μ.real K by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const (hs := hK_lt.ne))
      (hF_cont.continuousOn.integrableOn_compact hK_comp) hK_meas fun _ hg ↦ (hKU hg).le
  rw [Measure.real_def] at hlow
  have hpos := mul_pos (half_pos hnorm_pos) (ENNReal.toReal_pos hK_pos.ne' hK_lt.ne)
  linarith

end WeakDualEmbedding

section WeakDualSetBasics

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The image of $\mathcal{P}_{\le 1}(G)$ inside $(L^1(G, \mu))^*$ equipped with the weak-$\star$
topology. -/
def posDefLeOneWeakDualSet (μ : Measure G) :
    Set (WeakDual ℂ (Lp ℂ 1 μ)) :=
  {L | ∃ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G), posDefToWeakDual μ ψ hψ = L}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
lemma posDefLeOneWeakDualSet_def (μ : Measure G) :
    posDefLeOneWeakDualSet μ =
      {L | ∃ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G), posDefToWeakDual μ ψ hψ = L} := by
  rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
@[simp]
theorem mem_posDefLeOneWeakDualSet_iff (μ : Measure G)
    {L : WeakDual ℂ (Lp ℂ 1 μ)} :
    L ∈ posDefLeOneWeakDualSet μ ↔
      ∃ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G), posDefToWeakDual μ ψ hψ = L := by rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem convex_posDefLeOneWeakDualSet (μ : Measure G) :
    Convex ℝ (posDefLeOneWeakDualSet μ) := by
  rintro L₁ hL₁ L₂ hL₂ a b ha hb hab
  rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hL₁ with ⟨ψ₁, h₁, rfl⟩
  rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hL₂ with ⟨ψ₂, h₂, rfl⟩
  exact ⟨a • ψ₁ + b • ψ₂, convex_continuousPosDefLeOne h₁ h₂ ha hb hab,
    posDefToWeakDual_convex_combo μ h₁ h₂ ha hb hab⟩

omit [IsTopologicalGroup G] in
theorem extremePoints_posDefLeOneWeakDualSet (μ : Measure G) [μ.IsHaarMeasure] :
    (posDefLeOneWeakDualSet μ).extremePoints ℝ =
      insert (0 : WeakDual ℂ (Lp ℂ 1 μ))
        {L | ∃ (φ : G → ℂ) (hφ : φ ∈ (NormalizedContinuousPosDef G).extremePoints ℝ),
          posDefToWeakDual μ φ (mem_continuousPosDefLeOne_iff.mpr
            ⟨(mem_normalizedContinuousPosDef_iff.mp hφ.1).1,
              (mem_normalizedContinuousPosDef_iff.mp hφ.1).2.1,
              by simp [(mem_normalizedContinuousPosDef_iff.mp hφ.1).2.2]⟩) = L} := by
  have hbij : ∀ (ψ : G → ℂ) (hψ : ψ ∈ ContinuousPosDefLeOne G),
      posDefToWeakDual μ ψ hψ ∈ (posDefLeOneWeakDualSet μ).extremePoints ℝ ↔
        ψ ∈ (ContinuousPosDefLeOne G).extremePoints ℝ := fun ψ hψ ↦ by
    refine ⟨fun hextr ↦ ⟨hψ, fun ψ₁ h₁ ψ₂ h₂ ⟨a, b, ha, hb, hab, hseg⟩ ↦ ?_⟩,
      fun hextr ↦ ⟨(mem_posDefLeOneWeakDualSet_iff μ).mpr ⟨ψ, hψ, rfl⟩, ?_⟩⟩
    · refine posDefToWeakDual_injective μ h₁ hψ (hextr.2
        ((mem_posDefLeOneWeakDualSet_iff μ).mpr ⟨ψ₁, h₁, rfl⟩)
        ((mem_posDefLeOneWeakDualSet_iff μ).mpr ⟨ψ₂, h₂, rfl⟩) ⟨a, b, ha, hb, hab, ?_⟩)
      refine (posDefToWeakDual_convex_combo μ h₁ h₂ ha.le hb.le hab).symm.trans ?_
      cases hseg; rfl
    · rintro L₁ hL₁ L₂ hL₂ ⟨a, b, ha, hb, hab, hseg⟩
      rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hL₁ with ⟨ψ₁, h₁, rfl⟩
      rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hL₂ with ⟨ψ₂, h₂, rfl⟩
      rw [← posDefToWeakDual_convex_combo μ h₁ h₂ ha.le hb.le hab] at hseg
      have hψ₁ : ψ₁ = ψ := hextr.2 h₁ h₂ ⟨a, b, ha, hb, hab, posDefToWeakDual_injective μ
        (convex_continuousPosDefLeOne h₁ h₂ ha.le hb.le hab) hψ hseg⟩
      subst hψ₁; rfl
  ext L; constructor
  · intro hL; rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hL.1 with ⟨ψ, hψ, rfl⟩
    have hmem := (hbij ψ hψ).mp hL; rw [extremePoints_continuousPosDefLeOne_eq] at hmem
    rcases hmem with rfl | hnorm
    · exact Or.inl (posDefToWeakDual_zero μ)
    · exact Or.inr ⟨ψ, hnorm, rfl⟩
  · rintro (rfl | ⟨φ, hφ, rfl⟩)
    · have hz : (0 : G → ℂ) ∈ ContinuousPosDefLeOne G :=
        mem_continuousPosDefLeOne_iff.mpr ⟨continuous_const, isGroupPosDef_zero, by simp⟩
      rw [← posDefToWeakDual_zero μ, hbij 0 hz, extremePoints_continuousPosDefLeOne_eq]
      exact Or.inl rfl
    · refine (hbij φ (mem_continuousPosDefLeOne_iff.mpr
        ⟨(mem_normalizedContinuousPosDef_iff.mp hφ.1).1,
          (mem_normalizedContinuousPosDef_iff.mp hφ.1).2.1,
          by simp [(mem_normalizedContinuousPosDef_iff.mp hφ.1).2.2]⟩)).mpr ?_
      rw [extremePoints_continuousPosDefLeOne_eq]; exact Or.inr hφ

end WeakDualSetBasics

section CompactlySupportedAux

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private noncomputable abbrev ccToL1 (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    Lp ℂ 1 μ := CompactlySupportedContinuousMap.toLp 1 μ ℂ f

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma ccToL1_coeFn (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    ccToL1 μ f =ᵐ[μ] (f : G → ℂ) := CompactlySupportedContinuousMap.coeFn_toLp ℂ f

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma norm_ccToL1_eq (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    ‖ccToL1 μ f‖ = ∫ g : G, ‖f g‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  exact integral_congr_ae <| (ccToL1_coeFn μ f).mono fun _ hx ↦ congrArg norm hx

omit [IsTopologicalGroup G] in
private lemma denseRange_ccToL1 (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] : DenseRange (ccToL1 μ) :=
  CompactlySupportedContinuousMap.denseRange_toLp (p := 1) (hp := by norm_num) μ ℂ

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private noncomputable def leftTranslateCc (g : G) : C_c(G, ℂ) →ₗ[ℂ] C_c(G, ℂ) where
  toFun f :=
    { toFun := fun x ↦ f (g⁻¹ * x)
      continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft g⁻¹) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
@[simp] private lemma leftTranslateCc_apply (g : G) (f : C_c(G, ℂ)) (x : G) :
    leftTranslateCc g f x = f (g⁻¹ * x) := rfl

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma leftTranslateCc_one (f : C_c(G, ℂ)) : leftTranslateCc (1 : G) f = f := by
  ext x; simp

omit [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private lemma leftTranslateCc_mul (g₁ g₂ : G) (f : C_c(G, ℂ)) :
    leftTranslateCc (g₁ * g₂) f = leftTranslateCc g₁ (leftTranslateCc g₂ f) := by
  ext x; simp [mul_assoc]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccToL1_leftTranslateCc (μ : Measure G) [μ.IsHaarMeasure] (g : G) (f : C_c(G, ℂ)) :
    ccToL1 μ (leftTranslateCc g f) = μ.leftRegular ℂ ℂ 1 g (ccToL1 μ f) := by
  refine Lp.ext ?_
  have h1 := μ.coeFn_leftRegular (𝕜 := ℂ) (E := ℂ) 1 g (ccToL1 μ f)
  have h2 := (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (ccToL1_coeFn μ f)
  filter_upwards [ccToL1_coeFn μ (leftTranslateCc g f), h1, h2] with x hx1 hx2 hx3
  exact hx1.trans (hx3.symm.trans hx2.symm)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private lemma integrable_integral_of_compact_support (μ : Measure G) [μ.IsHaarMeasure]
    {F : G → G → ℝ} (hF : Continuous (Function.uncurry F)) {C K : Set G}
    (hC : IsCompact C) (hK : IsCompact K) (hsupp : ∀ x y, F x y ≠ 0 → x ∈ C ∧ y ∈ K) :
    Integrable (fun x : G ↦ ∫ y : G, F x y ∂μ) μ := by
  have hcont : Continuous fun x : G ↦ ∫ y : G, F x y ∂μ := by
    rw [continuous_iff_continuousAt]; intro x₀
    exact (continuousOn_integral_of_compact_support hK hF.continuousOn
      fun x y _ hy ↦ by_contra fun h0 ↦ hy (hsupp x y h0).2).continuousAt univ_mem
  refine hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hC fun x hx ↦ ?_)
  rw [Function.mem_support] at hx
  have hex : ∃ y : G, F x y ≠ 0 := by by_contra h0; push Not at h0; exact hx (by simp [h0])
  rcases hex with ⟨y, hy⟩; exact (hsupp x y hy).1

omit [T2Space G] in
private lemma tendsto_integral_norm_mul_left_sub (μ : Measure G) [μ.IsHaarMeasure]
    (f : C_c(G, ℂ)) :
    Tendsto (fun u : G ↦ ∫ x : G, ‖f (u * x) - f x‖ ∂μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let Wsym : Set G := W ∪ W⁻¹
  have hcont : ContinuousOn (Function.uncurry fun u x : G ↦ ‖f (u * x) - f x‖) (Wsym ×ˢ univ) :=
    (((f.continuous.comp (continuous_fst.mul continuous_snd)).sub
      (f.continuous.comp continuous_snd)).norm).continuousOn
  have hsupp : ∀ u x : G, u ∈ Wsym → x ∉ Wsym * tsupport f → ‖f (u * x) - f x‖ = 0 :=
    fun u x hu hxC ↦ by
      have hx : x ∉ tsupport f := fun h ↦ hxC ⟨1, Or.inl (mem_of_mem_nhds hW_nhds), x, h, one_mul x⟩
      have hux : u * x ∉ tsupport f := fun h ↦
        hxC ⟨u⁻¹, hu.elim (fun h' ↦ Or.inr (Set.inv_mem_inv.mpr h'))
          (fun h' ↦ Or.inl (Set.mem_inv.mp h')), u * x, h, inv_mul_cancel_left u x⟩
      simp [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hux]
  simpa using ((continuousOn_integral_of_compact_support (s := Wsym)
    ((hW_comp.union hW_comp.inv).mul f.hasCompactSupport) hcont hsupp).continuousAt
    (mem_of_superset hW_nhds subset_union_left)).tendsto

omit [T2Space G] in
private lemma tendsto_integral_norm_mul_right_sub (μ : Measure G) [μ.IsHaarMeasure]
    (f : C_c(G, ℂ)) :
    Tendsto (fun u : G ↦ ∫ x : G, ‖f (x * u) - f x‖ ∂μ) (𝓝 1) (𝓝 0) := by
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let Wsym : Set G := W ∪ W⁻¹
  have hcont : ContinuousOn (Function.uncurry fun u x : G ↦ ‖f (x * u) - f x‖) (Wsym ×ˢ univ) :=
    (((f.continuous.comp (continuous_snd.mul continuous_fst)).sub
      (f.continuous.comp continuous_snd)).norm).continuousOn
  have hsupp : ∀ u x : G, u ∈ Wsym → x ∉ tsupport f * Wsym → ‖f (x * u) - f x‖ = 0 :=
    fun u x hu hxC ↦ by
      have hx : x ∉ tsupport f := fun h ↦ hxC ⟨x, h, 1, Or.inl (mem_of_mem_nhds hW_nhds), mul_one x⟩
      have hxu : x * u ∉ tsupport f := fun h ↦
        hxC ⟨x * u, h, u⁻¹, hu.elim (fun h' ↦ Or.inr (Set.inv_mem_inv.mpr h'))
          (fun h' ↦ Or.inl (Set.mem_inv.mp h')), mul_inv_cancel_right x u⟩
      simp [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxu]
  simpa using ((continuousOn_integral_of_compact_support (s := Wsym)
    (f.hasCompactSupport.mul (hW_comp.union hW_comp.inv)) hcont hsupp).continuousAt
    (mem_of_superset hW_nhds subset_union_left)).tendsto

omit [T2Space G] in
private lemma continuous_leftRegular_ccToL1 (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    Continuous fun g : G ↦ μ.leftRegular ℂ ℂ 1 g (ccToL1 μ f) := by
  rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have htend : Tendsto (fun g : G ↦ g⁻¹ * g₀) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuousAt_inv (G := G) (x := g₀)).tendsto.mul
      (tendsto_const_nhds (x := g₀))
  refine ((tendsto_integral_norm_mul_left_sub μ f).comp htend).congr fun g ↦ ?_
  rw [← ccToL1_leftTranslateCc, ← ccToL1_leftTranslateCc, ← map_sub, norm_ccToL1_eq,
    Function.comp_apply, show (fun x : G ↦ ‖(leftTranslateCc g f - leftTranslateCc g₀ f) x‖) =
      fun x : G ↦ ‖f ((g⁻¹ * g₀) * (g₀⁻¹ * x)) - f (g₀⁻¹ * x)‖ from by
        ext x; simp [leftTranslateCc_apply, mul_assoc],
    integral_mul_left_eq_self (fun x ↦ ‖f ((g⁻¹ * g₀) * x) - f x‖) g₀⁻¹]

omit [IsTopologicalGroup G] in
private lemma exists_cc_bump_subset (μ : Measure G) [μ.IsHaarMeasure] {U : Set G}
    (hU : U ∈ 𝓝 (1 : G)) :
    ∃ r : C_c(G, ℝ), (∀ x, 0 ≤ r x) ∧ tsupport r ⊆ U ∧ ∫ x : G, r x ∂μ = 1 := by
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.mp hU
  obtain ⟨b, hb1, hb_comp, hb_supp, hb01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hVo
      (singleton_subset_iff.mpr h1V)
  have hb_pos : 0 < ∫ x : G, b x ∂μ :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hb_comp (fun x ↦ (hb01 x).1)
      (x := 1) (by simp [hb1 (mem_singleton 1)])
  let I : ℝ := ∫ x : G, b x ∂μ
  let r : C_c(G, ℝ) := ⟨⟨fun x ↦ I⁻¹ * b x, continuous_const.mul b.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact hb_comp fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [h0])⟩
  refine ⟨r, fun x ↦ mul_nonneg (inv_nonneg.mpr hb_pos.le) (hb01 x).1,
    (closure_minimal (fun x hx ↦ by
      simp only [Function.mem_support, r, ne_eq] at hx
      exact subset_tsupport _ fun h0 ↦ hx (by simp [h0])) (isClosed_tsupport _)).trans
      (hb_supp.trans hVU), ?_⟩
  change ∫ x : G, I⁻¹ * b x ∂μ = 1; rw [integral_const_mul, inv_mul_cancel₀ hb_pos.ne']

end CompactlySupportedAux

section BumpHelpers

private noncomputable def bumpToComplex {G : Type u} [TopologicalSpace G] [T2Space G]
    (r : C_c(G, ℝ)) : C_c(G, ℂ) :=
  ⟨⟨fun x ↦ (r x : ℂ), Complex.continuous_ofReal.comp r.continuous⟩,
    HasCompactSupport.of_support_subset_isCompact r.hasCompactSupport fun x hx ↦ by
      simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero] at hx
      exact subset_tsupport _ hx⟩

@[simp] private lemma bumpToComplex_apply {G : Type u} [TopologicalSpace G] [T2Space G]
    (r : C_c(G, ℝ)) (x : G) : bumpToComplex r x = (r x : ℂ) := rfl

end BumpHelpers

section WeakStarClosedAndCompact

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

private noncomputable def ccConv (μ : Measure G) [μ.IsHaarMeasure] (h f : C_c(G, ℂ)) :
    C_c(G, ℂ) where
  toFun x := ∫ y : G, starRingEnd ℂ (h y) * f (y * x) ∂μ
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro x₀
    have hcont : ContinuousOn (fun p : G × G ↦ starRingEnd ℂ (h p.2) * f (p.2 * p.1))
        (univ ×ˢ univ) :=
      ((Complex.continuous_conj.comp (h.continuous.comp continuous_snd)).mul
        (f.continuous.comp (continuous_snd.mul continuous_fst))).continuousOn
    exact (continuousOn_integral_of_compact_support h.hasCompactSupport hcont
      fun _ _ y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]).continuousAt univ_mem
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (h.hasCompactSupport.inv.mul f.hasCompactSupport) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hex : ∃ y : G, starRingEnd ℂ (h y) * f (y * x) ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (by simp [h0])
    rcases hex with ⟨y, hy⟩
    exact ⟨y⁻¹, Set.inv_mem_inv.mpr (subset_tsupport _ fun h0 ↦ hy (by simp [h0])),
      y * x, subset_tsupport _ fun h0 ↦ hy (by simp [h0]), inv_mul_cancel_left y x⟩

omit [LocallyCompactSpace G] [T2Space G] in
@[simp] private lemma ccConv_apply (μ : Measure G) [μ.IsHaarMeasure] (h f : C_c(G, ℂ)) (x : G) :
    ccConv μ h f x = ∫ y : G, starRingEnd ℂ (h y) * f (y * x) ∂μ := rfl

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_integrand_integrable (μ : Measure G) [μ.IsHaarMeasure] (h f : C_c(G, ℂ))
    (x : G) : Integrable (fun y : G ↦ starRingEnd ℂ (h y) * f (y * x)) μ :=
  ((Complex.continuous_conj.comp h.continuous).mul
    (f.continuous.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport
    ((h.hasCompactSupport.comp_left (map_zero _)).mul_right)

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_add_left (μ : Measure G) [μ.IsHaarMeasure] (h₁ h₂ f : C_c(G, ℂ)) :
    ccConv μ (h₁ + h₂) f = ccConv μ h₁ f + ccConv μ h₂ f := by
  ext x; simp only [ccConv_apply, CompactlySupportedContinuousMap.add_apply, map_add, add_mul]
  exact integral_add (ccConv_integrand_integrable μ h₁ f x) (ccConv_integrand_integrable μ h₂ f x)

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_smul_left (μ : Measure G) [μ.IsHaarMeasure] (c : ℂ) (h f : C_c(G, ℂ)) :
    ccConv μ (c • h) f = starRingEnd ℂ c • ccConv μ h f := by
  ext x; simp only [ccConv_apply, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, map_mul]
  simp_rw [mul_assoc, integral_const_mul]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_add_right (μ : Measure G) [μ.IsHaarMeasure] (h f₁ f₂ : C_c(G, ℂ)) :
    ccConv μ h (f₁ + f₂) = ccConv μ h f₁ + ccConv μ h f₂ := by
  ext x; simp only [ccConv_apply, CompactlySupportedContinuousMap.add_apply, mul_add]
  exact integral_add (ccConv_integrand_integrable μ h f₁ x) (ccConv_integrand_integrable μ h f₂ x)

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_smul_right (μ : Measure G) [μ.IsHaarMeasure] (c : ℂ) (h f : C_c(G, ℂ)) :
    ccConv μ h (c • f) = c • ccConv μ h f := by
  ext x; simp only [ccConv_apply, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_zero_left (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ)) :
    ccConv μ 0 f = 0 := by ext x; simp

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_zero_right (μ : Measure G) [μ.IsHaarMeasure] (h : C_c(G, ℂ)) :
    ccConv μ h 0 = 0 := by ext x; simp

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_sum_linear {ι : Type*} (μ : Measure G) [μ.IsHaarMeasure]
    (s : Finset ι) (f : ι → C_c(G, ℂ)) (c : ι → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, (starRingEnd ℂ (c i) * c j) • ccConv μ (f i) (f j)) =
      ccConv μ (∑ i ∈ s, c i • f i) (∑ j ∈ s, c j • f j) := by
  classical
  have hleft : ∀ (t : Finset ι) (g : C_c(G, ℂ)),
      ccConv μ (∑ i ∈ t, c i • f i) g = ∑ i ∈ t, (starRingEnd ℂ (c i)) • ccConv μ (f i) g := by
    intro t g; induction t using Finset.induction_on with
    | empty => simp [ccConv_zero_left]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, ccConv_add_left, ccConv_smul_left, ih, Finset.sum_insert ha]
  have hright : ∀ (t : Finset ι) (h : C_c(G, ℂ)),
      ccConv μ h (∑ j ∈ t, c j • f j) = ∑ j ∈ t, c j • ccConv μ h (f j) := by
    intro t h; induction t using Finset.induction_on with
    | empty => simp [ccConv_zero_right]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, ccConv_add_right, ccConv_smul_right, ih, Finset.sum_insert ha]
  rw [hleft]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hright, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ (smul_smul _ _ _).symm

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_leftTranslate (μ : Measure G) [μ.IsHaarMeasure] (g : G) (h f : C_c(G, ℂ)) :
    ccConv μ (leftTranslateCc g h) (leftTranslateCc g f) = ccConv μ h f := by
  ext x; simp only [ccConv_apply, leftTranslateCc_apply]
  rw [← integral_mul_left_eq_self (fun y ↦ starRingEnd ℂ (h y) * f (y * x)) g⁻¹]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [mul_assoc])

omit [LocallyCompactSpace G] in
private lemma norm_ccToL1_ccConv_le (μ : Measure G) [μ.IsHaarMeasure] (h f : C_c(G, ℂ)) :
    ‖ccToL1 μ (ccConv μ h f)‖ ≤ ‖ccToL1 μ h‖ * ‖ccToL1 μ f‖ := by
  rw [norm_ccToL1_eq, norm_ccToL1_eq, norm_ccToL1_eq]
  have hcont : Continuous (fun p : G × G ↦ ‖h p.1‖ * ‖f (p.1 * p.2)‖) :=
    (h.continuous.norm.comp continuous_fst).mul
      (f.continuous.norm.comp (continuous_fst.mul continuous_snd))
  have hcs : HasCompactSupport (fun p : G × G ↦ ‖h p.1‖ * ‖f (p.1 * p.2)‖) :=
    HasCompactSupport.of_support_subset_isCompact
      (h.hasCompactSupport.prod (h.hasCompactSupport.inv.mul f.hasCompactSupport))
      fun ⟨y, x⟩ hp ↦ by
        rw [Function.mem_support] at hp
        have hy : y ∈ tsupport h := subset_tsupport _ fun h0 ↦ hp (by simp [h0])
        exact ⟨hy, y⁻¹, Set.inv_mem_inv.mpr hy, y * x,
          subset_tsupport _ fun h0 ↦ hp (by simp [h0]), inv_mul_cancel_left y x⟩
  have hint_x := integrable_integral_of_compact_support μ (F := fun x y ↦ ‖h y‖ * ‖f (y * x)‖)
    (hcont.comp continuous_swap) (h.hasCompactSupport.inv.mul f.hasCompactSupport)
    h.hasCompactSupport fun x y hy ↦ ⟨⟨y⁻¹, Set.inv_mem_inv.mpr (subset_tsupport _ fun h0 ↦
      hy (by simp [h0])), y * x, subset_tsupport _ fun h0 ↦ hy (by simp [h0]),
      inv_mul_cancel_left y x⟩, subset_tsupport _ fun h0 ↦ hy (by simp [h0])⟩
  calc ∫ x : G, ‖ccConv μ h f x‖ ∂μ
      ≤ ∫ x : G, ∫ y : G, ‖h y‖ * ‖f (y * x)‖ ∂μ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_x
          (Filter.Eventually.of_forall fun x ↦ (norm_integral_le_integral_norm _).trans_eq
            (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp)))
    _ = ∫ y : G, ‖h y‖ * ∫ x : G, ‖f (y * x)‖ ∂μ ∂μ := by
        rw [← integral_integral_swap_of_hasCompactSupport
          (f := fun y x ↦ ‖h y‖ * ‖f (y * x)‖) hcont hcs]; simp_rw [integral_const_mul]
    _ = (∫ y : G, ‖h y‖ ∂μ) * ∫ x : G, ‖f x‖ ∂μ := by
        simp_rw [integral_mul_left_eq_self (fun z ↦ ‖f z‖), integral_mul_const]

omit [LocallyCompactSpace G] [T2Space G] in
private lemma posDefToWeakDual_ccConv_eq (μ : Measure G) [μ.IsHaarMeasure]
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (h f : C_c(G, ℂ)) :
    posDefToWeakDual μ ψ hψ (ccToL1 μ (ccConv μ h f)) =
      ∫ y : G, starRingEnd ℂ (h y) * ∫ z : G, f z * ψ (y⁻¹ * z) ∂μ ∂μ := by
  have hcont_ψ : Continuous ψ := (mem_continuousPosDefLeOne_iff.mp hψ).1
  rw [posDefToWeakDual_apply, integral_congr_ae (show (fun x : G ↦ (ccToL1 μ
      (ccConv μ h f)) x * ψ x) =ᵐ[μ] fun x ↦ ∫ y, starRingEnd ℂ (h y) * f (y * x) * ψ x ∂μ by
    filter_upwards [ccToL1_coeFn μ (ccConv μ h f)] with x hx
    rw [hx, ccConv_apply, ← integral_mul_const])]
  have hcont : Continuous (fun p : G × G ↦ starRingEnd ℂ (h p.2) * f (p.2 * p.1) * ψ p.1) :=
    ((Complex.continuous_conj.comp (h.continuous.comp continuous_snd)).mul
      (f.continuous.comp (continuous_snd.mul continuous_fst))).mul (hcont_ψ.comp continuous_fst)
  have hcs : HasCompactSupport (fun p : G × G ↦ starRingEnd ℂ (h p.2) * f (p.2 * p.1) * ψ p.1) :=
    HasCompactSupport.of_support_subset_isCompact
      ((h.hasCompactSupport.inv.mul f.hasCompactSupport).prod h.hasCompactSupport)
      fun ⟨x, y⟩ hp ↦ by
        rw [Function.mem_support] at hp
        have hy : y ∈ tsupport h := subset_tsupport _ fun h0 ↦ hp (by simp [h0])
        exact ⟨⟨y⁻¹, Set.inv_mem_inv.mpr hy, y * x,
          subset_tsupport _ fun h0 ↦ hp (by simp [h0]), inv_mul_cancel_left y x⟩, hy⟩
  rw [integral_integral_swap_of_hasCompactSupport
    (f := fun x y ↦ starRingEnd ℂ (h y) * f (y * x) * ψ x) hcont hcs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp_rw [mul_assoc, integral_const_mul]; congr 1
  rw [← integral_mul_left_eq_self (fun z ↦ f z * ψ (y⁻¹ * z)) y]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [inv_mul_cancel_left])

omit [LocallyCompactSpace G] [T2Space G] in
private lemma posDefToWeakDual_ccConv_hermitian (μ : Measure G) [μ.IsHaarMeasure]
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (h f : C_c(G, ℂ)) :
    starRingEnd ℂ (posDefToWeakDual μ ψ hψ (ccToL1 μ (ccConv μ h f))) =
      posDefToWeakDual μ ψ hψ (ccToL1 μ (ccConv μ f h)) := by
  have hcont_ψ : Continuous ψ := (mem_continuousPosDefLeOne_iff.mp hψ).1
  have hpd_ψ : IsGroupPosDef ψ := (mem_continuousPosDefLeOne_iff.mp hψ).2.1
  rw [posDefToWeakDual_ccConv_eq μ hψ h f, posDefToWeakDual_ccConv_eq μ hψ f h, ← integral_conj]
  rw [show ∫ y : G, starRingEnd ℂ (starRingEnd ℂ (h y) * ∫ z : G, f z * ψ (y⁻¹ * z) ∂μ) ∂μ =
      ∫ y : G, ∫ z : G, h y * starRingEnd ℂ (f z) * ψ (z⁻¹ * y) ∂μ ∂μ from
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      dsimp only; rw [map_mul, Complex.conj_conj, ← integral_conj, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      dsimp only; rw [map_mul, ← hpd_ψ.inv_eq_conj, show (y⁻¹ * z)⁻¹ = z⁻¹ * y by group]; ring)]
  have hcont : Continuous (fun p : G × G ↦ h p.1 * starRingEnd ℂ (f p.2) * ψ (p.2⁻¹ * p.1)) :=
    ((h.continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp (f.continuous.comp continuous_snd))).mul
      (hcont_ψ.comp (continuous_snd.inv.mul continuous_fst))
  have hcs : HasCompactSupport (fun p : G × G ↦ h p.1 * starRingEnd ℂ (f p.2) * ψ (p.2⁻¹ * p.1)) :=
    HasCompactSupport.of_support_subset_isCompact (h.hasCompactSupport.prod f.hasCompactSupport)
      fun ⟨y, z⟩ hp ↦ by
        rw [Function.mem_support] at hp
        exact ⟨subset_tsupport _ fun h0 ↦ hp (by simp [h0]),
          subset_tsupport _ fun h0 ↦ hp (by simp [h0])⟩
  rw [integral_integral_swap_of_hasCompactSupport
    (f := fun y z ↦ h y * starRingEnd ℂ (f z) * ψ (z⁻¹ * y)) hcont hcs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp_rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)

omit [LocallyCompactSpace G] [T2Space G] in
private lemma posDefToWeakDual_ccConv_nonneg (μ : Measure G) [μ.IsHaarMeasure]
    {ψ : G → ℂ} (hψ : ψ ∈ ContinuousPosDefLeOne G) (f : C_c(G, ℂ)) :
    0 ≤ posDefToWeakDual μ ψ hψ (ccToL1 μ (ccConv μ f f)) := by
  have hcont_ψ : Continuous ψ := (mem_continuousPosDefLeOne_iff.mp hψ).1
  have hpd_ψ : IsGroupPosDef ψ := (mem_continuousPosDefLeOne_iff.mp hψ).2.1
  let H := gnsHilbertSpace hpd_ψ; let π := gnsRep hpd_ψ; let ξ := gnsCyclicVec hpd_ψ
  have hπ_cont : ∀ v : H, Continuous fun g : G ↦ π g v :=
    (isStronglyContinuousRep_iff π).mp (isStronglyContinuousRep_gnsRep hpd_ψ hcont_ψ.continuousAt)
  let φ : G → H := fun z ↦ starRingEnd ℂ (f z) • π z ξ
  have hφ_int : Integrable φ μ :=
    ((Complex.continuous_conj.comp f.continuous).smul (hπ_cont ξ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun z hz ↦ by
        simp only [Function.mem_support, ne_eq] at hz
        exact subset_tsupport _ fun h0 ↦ hz (by simp [h0]))
  let w : H := ∫ z : G, φ z ∂μ
  have hinner_y : ∀ y : G, ∫ z : G, f z * ψ (y⁻¹ * z) ∂μ = ⟪w, π y ξ⟫_ℂ := fun y ↦ by
    have heq : (fun z : G ↦ f z * ψ (y⁻¹ * z)) = fun z : G ↦ ⟪φ z, π y ξ⟫_ℂ := funext fun z ↦ by
      simp only [φ, inner_smul_left, Complex.conj_conj]; rw [inner_gnsRep_gnsCyclicVec hpd_ψ z y]
    have hconj_int : (∫ z : G, ⟪φ z, π y ξ⟫_ℂ ∂μ) = starRingEnd ℂ (∫ z : G, ⟪π y ξ, φ z⟫_ℂ ∂μ) := by
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ (inner_conj_symm _ _).symm)
    rw [heq, hconj_int, integral_inner hφ_int (π y ξ), inner_conj_symm]
  rw [posDefToWeakDual_ccConv_eq μ hψ f f]
  have heq2 : (∫ y : G, starRingEnd ℂ (f y) * ∫ z : G, f z * ψ (y⁻¹ * z) ∂μ ∂μ) = ⟪w, w⟫_ℂ := by
    simp_rw [hinner_y]
    rw [show (∫ y : G, starRingEnd ℂ (f y) * ⟪w, π y ξ⟫_ℂ ∂μ) = ∫ y : G, ⟪w, φ y⟫_ℂ ∂μ from
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [φ, inner_smul_right])]
    exact integral_inner hφ_int w
  rw [heq2, inner_self_eq_norm_sq_to_K,
    show (RCLike.ofReal ‖w‖ : ℂ) ^ 2 = ((‖w‖ ^ 2 : ℝ) : ℂ) by simp, Complex.le_def]
  exact ⟨sq_nonneg _, rfl⟩

omit [LocallyCompactSpace G] [T2Space G] in
private lemma ccConv_kernel_posSemidef (μ : Measure G) [μ.IsHaarMeasure]
    {L : WeakDual ℂ (Lp ℂ 1 μ)} (hL : L ∈ closure (posDefLeOneWeakDualSet μ)) :
    Matrix.PosSemidef (fun h f : C_c(G, ℂ) ↦ L (ccToL1 μ (ccConv μ h f))) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{0, _, 0}]
  refine ⟨fun h f ↦ ?_, fun {ι} _ v c ↦ ?_⟩
  · exact closure_minimal (fun M hM ↦ by
      rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hM with ⟨ψ, hψ, rfl⟩
      exact posDefToWeakDual_ccConv_hermitian μ hψ h f)
      (isClosed_eq (Complex.continuous_conj.comp (WeakDual.eval_continuous _))
        (WeakDual.eval_continuous _)) hL
  · let F : C_c(G, ℂ) := ∑ i : ι, c i • v i
    have hsum_eq : (∑ i : ι, ∑ j : ι, star (c i) *
          L (ccToL1 μ (ccConv μ (v i) (v j))) * c j) = L (ccToL1 μ (ccConv μ F F)) := by
      rw [(ccConv_sum_linear μ Finset.univ v c).symm]
      simp only [map_sum, map_smul, smul_eq_mul, RCLike.star_def]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    have hLF := closure_minimal (fun M hM ↦ by
      rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hM with ⟨ψ, hψ, rfl⟩
      have h0 := Complex.le_def.mp (posDefToWeakDual_ccConv_nonneg μ hψ F)
      exact ⟨h0.1, h0.2.symm⟩)
      ((isClosed_Ici.preimage (Complex.continuous_re.comp (WeakDual.eval_continuous _))).inter
        (isClosed_singleton.preimage (Complex.continuous_im.comp (WeakDual.eval_continuous _)))) hL
    exact Complex.le_def.mpr ⟨hLF.1, hLF.2.symm⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma norm_le_one_of_mem_closure_posDefLeOneWeakDualSet (μ : Measure G)
    {L : WeakDual ℂ (Lp ℂ 1 μ)} (hL : L ∈ closure (posDefLeOneWeakDualSet μ)) :
    ‖L.toStrongDual‖ ≤ 1 := by
  have hsub : posDefLeOneWeakDualSet μ ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ (Lp ℂ 1 μ)) 1 := by
    rintro M hM; rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hM with ⟨ψ, hψ, rfl⟩
    simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using
      norm_posDefToWeakDual_le_one μ ψ hψ
  simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using
    closure_minimal hsub (WeakDual.isClosed_closedBall 0 1) hL

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
private lemma norm_apply_le_of_mem_closure (μ : Measure G)
    {L : WeakDual ℂ (Lp ℂ 1 μ)} (hL : L ∈ closure (posDefLeOneWeakDualSet μ)) (f : Lp ℂ 1 μ) :
    ‖L f‖ ≤ ‖f‖ :=
  ((L.toStrongDual).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_le_one_of_mem_closure_posDefLeOneWeakDualSet μ hL))

private lemma tendsto_norm_ccConv_bump (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ r : C_c(G, ℝ),
      (∀ x, 0 ≤ r x) → tsupport r ⊆ U → (∫ x : G, r x ∂μ) = 1 →
      ‖ccToL1 μ (ccConv μ (bumpToComplex r) f) - ccToL1 μ f‖ ≤ ε := by
  obtain ⟨U, hU_sub, hUo, h1U⟩ := eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_integral_norm_mul_left_sub μ f) ε hε)
  refine ⟨U, hUo.mem_nhds h1U, fun r hr_nonneg hr_supp hr_int ↦ ?_⟩
  rw [← map_sub, norm_ccToL1_eq]
  have hpt : ∀ x : G, ‖ccConv μ (bumpToComplex r) f x - f x‖ ≤
      ∫ y : G, r y * ‖f (y * x) - f x‖ ∂μ := fun x ↦ by
    have hdiff : ccConv μ (bumpToComplex r) f x - f x =
        ∫ y : G, (r y : ℂ) * (f (y * x) - f x) ∂μ := by
      have hf_eq : f x = ∫ y : G, (r y : ℂ) * f x ∂μ := by
        rw [integral_mul_const, integral_complex_ofReal, hr_int, Complex.ofReal_one, one_mul]
      have h1 := ccConv_integrand_integrable μ (bumpToComplex r) f x
      have h2 : Integrable (fun y : G ↦ (r y : ℂ) * f x) μ :=
        ((Complex.continuous_ofReal.comp r.continuous).mul
          continuous_const).integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left r.hasCompactSupport Complex.ofReal_zero).mul_right)
      rw [ccConv_apply]; conv_lhs => rhs; rw [hf_eq]
      rw [← integral_sub h1 h2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp only [bumpToComplex_apply, Complex.conj_ofReal]; ring)
    rw [hdiff]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
      (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg y)]))
  have hcont : Continuous (fun p : G × G ↦ r p.1 * ‖f (p.1 * p.2) - f p.2‖) :=
    (r.continuous.comp continuous_fst).mul (((f.continuous.comp
      (continuous_fst.mul continuous_snd)).sub (f.continuous.comp continuous_snd)).norm)
  have hsupp_xy : ∀ y x : G, r y * ‖f (y * x) - f x‖ ≠ 0 →
      y ∈ tsupport r ∧ x ∈ (tsupport r)⁻¹ * tsupport f ∪ tsupport f := fun y x hp ↦ by
    have hy : y ∈ tsupport r := subset_tsupport _ fun h0 ↦ hp (by simp [h0])
    by_cases hxK : x ∈ tsupport f
    · exact ⟨hy, Or.inr hxK⟩
    · exact ⟨hy, Or.inl ⟨y⁻¹, Set.inv_mem_inv.mpr hy, y * x,
        subset_tsupport _ fun h0 ↦ by simp [h0, image_eq_zero_of_notMem_tsupport hxK] at hp,
        inv_mul_cancel_left y x⟩⟩
  have hcs : HasCompactSupport (fun p : G × G ↦ r p.1 * ‖f (p.1 * p.2) - f p.2‖) :=
    HasCompactSupport.of_support_subset_isCompact (r.hasCompactSupport.prod
      ((r.hasCompactSupport.inv.mul f.hasCompactSupport).union f.hasCompactSupport))
      fun ⟨y, x⟩ hp ↦ hsupp_xy y x hp
  have hint_x := integrable_integral_of_compact_support μ (F := fun x y ↦ r y * ‖f (y * x) - f x‖)
    (hcont.comp continuous_swap) ((r.hasCompactSupport.inv.mul f.hasCompactSupport).union
      f.hasCompactSupport) r.hasCompactSupport fun x y hp ↦ (hsupp_xy y x hp).symm
  calc ∫ x : G, ‖(ccConv μ (bumpToComplex r) f - f) x‖ ∂μ
      ≤ ∫ x : G, ∫ y : G, r y * ‖f (y * x) - f x‖ ∂μ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_x
          (Filter.Eventually.of_forall hpt)
    _ = ∫ y : G, r y * ∫ x : G, ‖f (y * x) - f x‖ ∂μ ∂μ := by
        rw [← integral_integral_swap_of_hasCompactSupport
          (f := fun y x ↦ r y * ‖f (y * x) - f x‖) hcont hcs]; simp_rw [integral_const_mul]
    _ ≤ ∫ y : G, r y * ε ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦
            mul_nonneg (hr_nonneg y) (integral_nonneg fun _ ↦ norm_nonneg _))
          ((r.continuous.mul continuous_const).integrable_of_hasCompactSupport
            r.hasCompactSupport.mul_right)
          (Filter.Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ tsupport r
            · have hyU := hU_sub y (hr_supp hy)
              rw [dist_zero_right,
                Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at hyU
              exact mul_le_mul_of_nonneg_left hyU.le (hr_nonneg y)
            · simp [image_eq_zero_of_notMem_tsupport hy])
    _ = ε := by rw [integral_mul_const, hr_int, one_mul]

private noncomputable def rightConvBump (μ : Measure G) [μ.IsHaarMeasure]
    (f e : C_c(G, ℂ)) : C_c(G, ℂ) where
  toFun x := ∫ g : G, f g * e (g⁻¹ * x) ∂μ
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro x₀
    have hcont : ContinuousOn (fun p : G × G ↦ f p.2 * e (p.2⁻¹ * p.1)) (univ ×ˢ univ) :=
      ((f.continuous.comp continuous_snd).mul
        (e.continuous.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
    exact (continuousOn_integral_of_compact_support f.hasCompactSupport hcont
      fun _ _ g hg ↦ by simp [image_eq_zero_of_notMem_tsupport hg]).continuousAt univ_mem
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.mul e.hasCompactSupport) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hex : ∃ g : G, f g * e (g⁻¹ * x) ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (by simp [h0])
    rcases hex with ⟨g, hg⟩
    exact ⟨g, subset_tsupport _ fun h0 ↦ hg (by simp [h0]),
      g⁻¹ * x, subset_tsupport _ fun h0 ↦ hg (by simp [h0]), mul_inv_cancel_left g x⟩

omit [T2Space G] in
private lemma ccToL1_rightConvBump (μ : Measure G) [μ.IsHaarMeasure] (f e : C_c(G, ℂ)) :
    ccToL1 μ (rightConvBump μ f e) = ∫ g : G, f g • ccToL1 μ (leftTranslateCc g e) ∂μ := by
  have hint : Integrable (fun g : G ↦ f g • ccToL1 μ (leftTranslateCc g e)) μ :=
    (f.continuous.smul (by simpa only [ccToL1_leftTranslateCc] using
      continuous_leftRegular_ccToL1 μ e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun g hg ↦ by
        rw [Function.mem_support] at hg; exact subset_tsupport _ fun h0 ↦ hg (by simp [h0]))
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (L1.integrable_coeFn _) (L1.integrable_coeFn _) fun s hs _ ↦ ?_)
  let I_s : Lp ℂ 1 μ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ ∫ x in s, h x ∂μ
        map_add' := fun h₁ h₂ ↦ by
          rw [← integral_add (L1.integrable_coeFn h₁).integrableOn
            (L1.integrable_coeFn h₂).integrableOn]
          exact setIntegral_congr_ae hs <|
            (Lp.coeFn_add h₁ h₂).mono fun _ hx _ ↦ by rw [hx, Pi.add_apply]
        map_smul' := fun c h ↦ by
          rw [RingHom.id_apply, ← integral_smul]
          exact setIntegral_congr_ae hs <|
            (Lp.coeFn_smul c h).mono fun _ hx _ ↦ by rw [hx, Pi.smul_apply] }
      1 fun h ↦ by
        rw [one_mul, L1.norm_eq_integral_norm]
        exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral
          (L1.integrable_coeFn h).norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _))
  have hrhs : ∫ x in s, (∫ g : G, f g • ccToL1 μ (leftTranslateCc g e) ∂μ) x ∂μ =
      ∫ g : G, f g * ∫ x in s, e (g⁻¹ * x) ∂μ ∂μ := by
    change I_s (∫ g : G, f g • ccToL1 μ (leftTranslateCc g e) ∂μ) = _
    rw [← I_s.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
    simp only [I_s, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      smul_eq_mul]
    congr 1; exact setIntegral_congr_ae hs <|
      (ccToL1_coeFn μ (leftTranslateCc g e)).mono fun _ hx _ ↦ by rw [hx, leftTranslateCc_apply]
  have hlhs : ∫ x in s, (ccToL1 μ (rightConvBump μ f e)) x ∂μ =
      ∫ x in s, ∫ g : G, f g * e (g⁻¹ * x) ∂μ ∂μ :=
    setIntegral_congr_ae hs <| (ccToL1_coeFn μ (rightConvBump μ f e)).mono fun _ hx _ ↦ hx
  rw [hlhs, hrhs]
  have hcont2 : Continuous (fun p : G × G ↦ f p.1 * e (p.1⁻¹ * p.2)) := (f.continuous.comp
    continuous_fst).mul (e.continuous.comp (continuous_fst.inv.mul continuous_snd))
  have hcs2 : HasCompactSupport (fun p : G × G ↦ f p.1 * e (p.1⁻¹ * p.2)) :=
    HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.prod (f.hasCompactSupport.mul e.hasCompactSupport)) fun ⟨g, x⟩ hp ↦ by
        rw [Function.mem_support] at hp
        have hg : g ∈ tsupport f := subset_tsupport _ fun h0 ↦ hp (by simp [h0])
        exact ⟨hg, g, hg, g⁻¹ * x, subset_tsupport _ fun h0 ↦ hp (by simp [h0]),
          mul_inv_cancel_left g x⟩
  simpa only [integral_const_mul] using
    (integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ.restrict s)
      (f := fun g x ↦ f g * e (g⁻¹ * x)) hcont2 hcs2).symm

private lemma tendsto_norm_rightConvBump (μ : Measure G) [μ.IsHaarMeasure]
    (f : C_c(G, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : G), ∀ r : C_c(G, ℝ),
      (∀ x, 0 ≤ r x) → tsupport r ⊆ U → (∫ x : G, r x ∂μ) = 1 →
      ‖ccToL1 μ (rightConvBump μ f (bumpToComplex r)) - ccToL1 μ f‖ < ε := by
  let M : ℝ := ‖ccToL1 μ f‖ + 1; let δ₁ : ℝ := min (1 / 2) (ε / (3 * M)); let δ₂ : ℝ := ε / 6
  have hδ₁ : 0 < δ₁ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hmod : {u : G | |(Measure.modularCharacter u : ℝ) - 1| < δ₁} ∈ 𝓝 (1 : G) :=
    (isOpen_Iio.preimage (continuous_abs.comp ((NNReal.continuous_coe.comp
      TauCeti.continuous_modularCharacter).sub continuous_const))).mem_nhds (by simpa using hδ₁)
  obtain ⟨U₂, hU₂_sub, hU₂o, h1U₂⟩ := eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_integral_norm_mul_right_sub μ f) δ₂ (by positivity))
  refine ⟨{u : G | |(Measure.modularCharacter u : ℝ) - 1| < δ₁} ∩ (U₂ ∩ Inv.inv ⁻¹' U₂),
    inter_mem hmod (inter_mem (hU₂o.mem_nhds h1U₂)
      ((hU₂o.preimage continuous_inv).mem_nhds (by simpa using h1U₂))),
    fun r hr_nonneg hr_supp hr_int ↦ ?_⟩
  let c : ℝ := ∫ u : G, r u⁻¹ ∂μ
  have hc_eq : c = ∫ u : G, (Measure.modularCharacter u : ℝ) * r u ∂μ := by
    change ∫ u : G, r u⁻¹ ∂μ = _
    rw [TauCeti.integral_inv_eq_integral_modularCharacter_smul (f := fun u ↦ r u)
      r.continuous r.hasCompactSupport]; simp [smul_eq_mul]
  have hc_sub_one : |c - 1| ≤ δ₁ := by
    have hmod_int : Integrable (fun u : G ↦ (Measure.modularCharacter u : ℝ) * r u) μ :=
      ((NNReal.continuous_coe.comp TauCeti.continuous_modularCharacter).mul
        r.continuous).integrable_of_hasCompactSupport r.hasCompactSupport.mul_left
    have hr_int_dom : Integrable (fun u : G ↦ r u) μ :=
      r.continuous.integrable_of_hasCompactSupport r.hasCompactSupport
    have hsub_eq : c - 1 = ∫ u : G, ((Measure.modularCharacter u : ℝ) - 1) * r u ∂μ := by
      rw [hc_eq]; conv_lhs => rhs; rw [hr_int.symm]
      rw [← integral_sub hmod_int hr_int_dom]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hint_dom : Integrable (fun u : G ↦ δ₁ * r u) μ :=
      (continuous_const.mul r.continuous).integrable_of_hasCompactSupport
        r.hasCompactSupport.mul_left
    rw [hsub_eq, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom (Filter.Eventually.of_forall
      fun u ↦ by
        dsimp only
        by_cases hu : u ∈ tsupport r
        · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hr_nonneg u)]
          exact mul_le_mul_of_nonneg_right (hr_supp hu).1.le (hr_nonneg u)
        · simp [image_eq_zero_of_notMem_tsupport hu])).trans_eq
      (by rw [integral_const_mul, hr_int, mul_one])
  have hc_le : c ≤ 3 / 2 := by
    linarith [(abs_le.mp hc_sub_one).2, min_le_left (1 / 2) (ε / (3 * M))]
  have hc_smul : ‖(c : ℂ) • ccToL1 μ f - ccToL1 μ f‖ < ε / 2 := by
    rw [show (c : ℂ) • ccToL1 μ f - ccToL1 μ f = ((c - 1 : ℝ) : ℂ) • ccToL1 μ f by
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul], norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    calc |c - 1| * ‖ccToL1 μ f‖ ≤ (ε / (3 * M)) * ‖ccToL1 μ f‖ :=
          mul_le_mul_of_nonneg_right (hc_sub_one.trans (min_le_right _ _)) (norm_nonneg _)
      _ < (ε / (3 * M)) * M := mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = ε / 3 := by field_simp [show M ≠ 0 by positivity]
      _ < ε / 2 := by linarith
  have hcs_rinv : HasCompactSupport (fun u : G ↦ r u⁻¹) :=
    r.hasCompactSupport.comp_homeomorph (Homeomorph.inv G)
  have hts_rinv : tsupport (fun u : G ↦ r u⁻¹) ⊆ Inv.inv ⁻¹' tsupport r :=
    closure_minimal (fun u hu ↦ subset_tsupport _ hu)
      ((isClosed_tsupport _).preimage continuous_inv)
  have hmain : ‖ccToL1 μ (rightConvBump μ f (bumpToComplex r)) - (c : ℂ) • ccToL1 μ f‖ ≤
    c * δ₂ := by
    rw [show (c : ℂ) • ccToL1 μ f = ccToL1 μ ((c : ℂ) • f) from (map_smul _ _ _).symm, ← map_sub,
      norm_ccToL1_eq]
    have hpt : ∀ x : G, ‖rightConvBump μ f (bumpToComplex r) x - (c : ℂ) * f x‖ ≤
        ∫ u : G, r u⁻¹ * ‖f (x * u) - f x‖ ∂μ := fun x ↦ by
      have hsub : rightConvBump μ f (bumpToComplex r) x - (c : ℂ) * f x =
          ∫ u : G, (r u⁻¹ : ℂ) * (f (x * u) - f x) ∂μ := by
        change ∫ g : G, f g * (r (g⁻¹ * x) : ℂ) ∂μ - (c : ℂ) * f x = _
        conv_lhs => lhs; rw [← integral_mul_left_eq_self (fun g : G ↦ f g * (r (g⁻¹ * x) : ℂ)) x]
        have heq1 : ∫ u : G, f (x * u) * (r ((x * u)⁻¹ * x) : ℂ) ∂μ =
            ∫ u : G, f (x * u) * (r u⁻¹ : ℂ) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [mul_inv_rev, mul_assoc])
        have hint_a : Integrable (fun u : G ↦ f (x * u) * (r u⁻¹ : ℂ)) μ :=
          ((f.continuous.comp (continuous_const.mul continuous_id)).mul
            (Complex.continuous_ofReal.comp
              (r.continuous.comp continuous_inv))).integrable_of_hasCompactSupport
            ((HasCompactSupport.comp_left hcs_rinv Complex.ofReal_zero).mul_left)
        have hint_b : Integrable (fun u : G ↦ (r u⁻¹ : ℂ) * f x) μ :=
          ((Complex.continuous_ofReal.comp (r.continuous.comp continuous_inv)).mul
            continuous_const).integrable_of_hasCompactSupport
            ((HasCompactSupport.comp_left hcs_rinv Complex.ofReal_zero).mul_right)
        rw [heq1, show (c : ℂ) * f x =
          ∫ u : G, (r u⁻¹ : ℂ) * f x ∂μ by rw [integral_mul_const, integral_complex_ofReal],
          ← integral_sub hint_a hint_b]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      rw [hsub]
      exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Filter.Eventually.of_forall fun u ↦ by
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nonneg u⁻¹)]))
    have hcont : Continuous (fun p : G × G ↦ r p.1⁻¹ * ‖f (p.2 * p.1) - f p.2‖) :=
      (r.continuous.comp continuous_fst.inv).mul (((f.continuous.comp
        (continuous_snd.mul continuous_fst)).sub (f.continuous.comp continuous_snd)).norm)
    have hsupp_ux : ∀ u x : G, r u⁻¹ * ‖f (x * u) - f x‖ ≠ 0 →
        u ∈ tsupport (fun v : G ↦ r v⁻¹) ∧ x ∈ tsupport f * tsupport r ∪ tsupport f :=
          fun u x hp ↦ by
      have hu : u ∈ tsupport (fun v : G ↦ r v⁻¹) := subset_tsupport _ fun h0 ↦ hp (by simp [h0])
      by_cases hxK : x ∈ tsupport f
      · exact ⟨hu, Or.inr hxK⟩
      · exact ⟨hu, Or.inl ⟨x * u, subset_tsupport _ fun h0 ↦ by
          simp [h0, image_eq_zero_of_notMem_tsupport hxK] at hp, u⁻¹, hts_rinv hu,
            mul_inv_cancel_right x u⟩⟩
    have hcs : HasCompactSupport (fun p : G × G ↦ r p.1⁻¹ * ‖f (p.2 * p.1) - f p.2‖) :=
      HasCompactSupport.of_support_subset_isCompact
        (hcs_rinv.prod ((f.hasCompactSupport.mul r.hasCompactSupport).union f.hasCompactSupport))
        fun ⟨u, x⟩ hp ↦ hsupp_ux u x hp
    have hint_x := integrable_integral_of_compact_support μ (F :=
      fun x u ↦ r u⁻¹ * ‖f (x * u) - f x‖)
      (hcont.comp continuous_swap)
        ((f.hasCompactSupport.mul r.hasCompactSupport).union f.hasCompactSupport)
      hcs_rinv fun x u hp ↦ (hsupp_ux u x hp).symm
    calc ∫ x : G, ‖(rightConvBump μ f (bumpToComplex r) - (c : ℂ) • f) x‖ ∂μ
        ≤ ∫ x : G, ∫ u : G, r u⁻¹ * ‖f (x * u) - f x‖ ∂μ ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_x
            (Filter.Eventually.of_forall hpt)
      _ = ∫ u : G, r u⁻¹ * ∫ x : G, ‖f (x * u) - f x‖ ∂μ ∂μ := by
          rw [← integral_integral_swap_of_hasCompactSupport (f :=
            fun u x ↦ r u⁻¹ * ‖f (x * u) - f x‖) hcont hcs]
          simp_rw [integral_const_mul]
      _ ≤ ∫ u : G, r u⁻¹ * δ₂ ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u ↦
              mul_nonneg (hr_nonneg u⁻¹) (integral_nonneg fun _ ↦ norm_nonneg _))
            (((r.continuous.comp continuous_inv).mul
              continuous_const).integrable_of_hasCompactSupport hcs_rinv.mul_right)
            (Filter.Eventually.of_forall fun u ↦ by
              by_cases hu : u ∈ tsupport (fun v : G ↦ r v⁻¹)
              · have huU := hU₂_sub u (by simpa using (hr_supp (hts_rinv hu)).2.2)
                rw [dist_zero_right,
                  Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at huU
                exact mul_le_mul_of_nonneg_left huU.le (hr_nonneg u⁻¹)
              · simp [image_eq_zero_of_notMem_tsupport hu])
      _ = c * δ₂ := by rw [integral_mul_const]
  calc ‖ccToL1 μ (rightConvBump μ f (bumpToComplex r)) - ccToL1 μ f‖
      ≤ ‖ccToL1 μ (rightConvBump μ f (bumpToComplex r)) - (c : ℂ) • ccToL1 μ f‖ +
          ‖(c : ℂ) • ccToL1 μ f - ccToL1 μ f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < (3 / 2) * (ε / 6) + ε / 2 := add_lt_add_of_le_of_lt
        (hmain.trans (mul_le_mul_of_nonneg_right hc_le (by positivity))) hc_smul
    _ < ε := by linarith

private lemma exists_kolmogorovL1Map (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {L : WeakDual ℂ (Lp ℂ 1 μ)}
    (hL : L ∈ closure (posDefLeOneWeakDualSet μ))
    (hK : Matrix.PosSemidef (fun h f : C_c(G, ℂ) ↦ L (ccToL1 μ (ccConv μ h f)))) :
    ∃ Φ : Lp ℂ 1 μ →L[ℂ] hK.KolmogorovSpace,
      (∀ f : C_c(G, ℂ), Φ (ccToL1 μ f) = hK.kolmogorovFeature f) ∧
      (∀ u : Lp ℂ 1 μ, ‖Φ u‖ ≤ ‖u‖) := by
  let H_L := hK.KolmogorovSpace; let v : C_c(G, ℂ) → H_L := hK.kolmogorovFeature
  let T₀ : C_c(G, ℂ) →ₗ[ℂ] Lp ℂ 1 μ := CompactlySupportedContinuousMap.toLp 1 μ ℂ
  have hdense_v : Dense (Submodule.span ℂ (Set.range v) : Set H_L) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact hK.kolmogorovFeature_dense
  have hv_ext : ∀ x y : H_L, (∀ h, ⟪v h, x⟫_ℂ = ⟪v h, y⟫_ℂ) → x = y := fun x y hxy ↦
    ext_inner_left ℂ fun z ↦ closure_minimal (fun w hw ↦ Submodule.span_induction
      (by rintro _ ⟨h, rfl⟩; exact hxy h) (by simp)
      (fun a b _ _ ha hb ↦ by
        have ha' : ⟪a, x⟫_ℂ = ⟪a, y⟫_ℂ := ha; have hb' : ⟪b, x⟫_ℂ = ⟪b, y⟫_ℂ := hb
        change ⟪a + b, x⟫_ℂ = ⟪a + b, y⟫_ℂ; rw [inner_add_left, inner_add_left, ha', hb'])
      (fun c a _ ha ↦ by
        have ha' : ⟪a, x⟫_ℂ = ⟪a, y⟫_ℂ := ha
        change ⟪c • a, x⟫_ℂ = ⟪c • a, y⟫_ℂ; rw [inner_smul_left, inner_smul_left, ha']) hw)
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      (hdense_v z)
  have hv_add : ∀ f₁ f₂, v (f₁ + f₂) = v f₁ + v f₂ := fun f₁ f₂ ↦ hv_ext _ _ fun h ↦ by
    rw [inner_add_right, hK.inner_kolmogorovFeature, hK.inner_kolmogorovFeature,
      hK.inner_kolmogorovFeature, ccConv_add_right]
    change L (T₀ (_ + _)) = _; rw [map_add, map_add]
  have hv_smul : ∀ (c : ℂ) f, v (c • f) = c • v f := fun c f ↦ hv_ext _ _ fun h ↦ by
    rw [inner_smul_right, hK.inner_kolmogorovFeature, hK.inner_kolmogorovFeature,
      ccConv_smul_right]
    change L (T₀ (_ • _)) = _; rw [map_smul, map_smul, smul_eq_mul]
  have hv_norm : ∀ f, ‖v f‖ ≤ ‖T₀ f‖ := fun f ↦ by
    have hsq : ‖v f‖ ^ 2 ≤ ‖T₀ f‖ ^ 2 := by
      rw [hK.norm_kolmogorovFeature_sq f]
      calc (L (ccToL1 μ (ccConv μ f f))).re
          ≤ ‖L (ccToL1 μ (ccConv μ f f))‖ := Complex.re_le_norm _
        _ ≤ ‖ccToL1 μ (ccConv μ f f)‖ := norm_apply_le_of_mem_closure μ hL _
        _ ≤ ‖ccToL1 μ f‖ * ‖ccToL1 μ f‖ := norm_ccToL1_ccConv_le μ f f
        _ = ‖T₀ f‖ ^ 2 := (sq _).symm
    nlinarith [norm_nonneg (v f), norm_nonneg (T₀ f)]
  let T₁ : C_c(G, ℂ) →ₗ[ℂ] H_L := { toFun := v, map_add' := hv_add, map_smul' := hv_smul }
  let D : Submodule ℂ (Lp ℂ 1 μ) := LinearMap.range T₀
  have hD_dense : Dense (D : Set (Lp ℂ 1 μ)) := by
    rw [LinearMap.coe_range]; exact denseRange_ccToL1 μ
  have hker : LinearMap.ker T₀ ≤ LinearMap.ker T₁ := by
    intro f hf; rw [LinearMap.mem_ker] at hf ⊢
    exact norm_le_zero_iff.mp ((hv_norm f).trans_eq (by rw [hf, norm_zero]))
  let Φ₀_lin : D →ₗ[ℂ] H_L :=
    { toFun := fun u ↦ T₁ u.2.choose
      map_add' := fun u w ↦ sub_eq_zero.mp <| by
        rw [← map_add, ← map_sub]
        exact hker (by simp [u.2.choose_spec, w.2.choose_spec, (u + w).2.choose_spec])
      map_smul' := fun c u ↦ sub_eq_zero.mp <| by
        rw [← map_smul, ← map_sub]; exact hker (by simp [u.2.choose_spec, (c • u).2.choose_spec]) }
  have hΦ₀_bound : ∀ u : D, ‖Φ₀_lin u‖ ≤ 1 * ‖u‖ := fun u ↦ by
    rw [one_mul]; exact (hv_norm u.2.choose).trans_eq (by rw [u.2.choose_spec]; rfl)
  let Φ₀ : D →L[ℂ] H_L := Φ₀_lin.mkContinuous 1 hΦ₀_bound
  have hDR : DenseRange (D.subtypeL : D → Lp ℂ 1 μ) := by
    rwa [DenseRange, show Set.range (D.subtypeL : D → Lp ℂ 1 μ) = (D : Set (Lp ℂ 1 μ)) by ext; simp]
  let Φ : Lp ℂ 1 μ →L[ℂ] H_L := Φ₀.extend D.subtypeL
  have hΦ_coe : ∀ u : D, Φ u = Φ₀ u :=
    ContinuousLinearMap.extend_eq Φ₀ hDR isometry_subtype_coe.isUniformInducing
  refine ⟨Φ, fun f ↦ (hΦ_coe ⟨T₀ f, LinearMap.mem_range_self T₀ f⟩).trans <| sub_eq_zero.mp ?_,
    fun u ↦ closure_minimal (fun y hy ↦ ?_)
      (isClosed_le (continuous_norm.comp Φ.continuous) continuous_norm) (hD_dense u)⟩
  · change T₁ (LinearMap.mem_range_self T₀ f).choose - T₁ f = 0
    rw [← map_sub]; exact hker (by simp [(LinearMap.mem_range_self T₀ f).choose_spec])
  · lift y to D using hy; exact (hΦ_coe y ▸ hΦ₀_bound y).trans_eq (one_mul _)

private lemma exists_kolmogorovRep_of_mem_closure (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {L : WeakDual ℂ (Lp ℂ 1 μ)}
    (hL : L ∈ closure (posDefLeOneWeakDualSet μ))
    (hK : Matrix.PosSemidef (fun h f : C_c(G, ℂ) ↦ L (ccToL1 μ (ccConv μ h f)))) :
    ∃ (Φ : Lp ℂ 1 μ →L[ℂ] hK.KolmogorovSpace) (π : ContRepresentation ℂ G hK.KolmogorovSpace),
      (∀ f : C_c(G, ℂ), Φ (ccToL1 μ f) = hK.kolmogorovFeature f) ∧
      (∀ u : Lp ℂ 1 μ, ‖Φ u‖ ≤ ‖u‖) ∧ π.IsUnitary ∧ IsStronglyContinuousRep π ∧
      (∀ (g : G) (f : C_c(G, ℂ)),
        π g (hK.kolmogorovFeature f) = hK.kolmogorovFeature (leftTranslateCc g f)) := by
  obtain ⟨Φ, hΦ_cc, hΦ_norm⟩ := exists_kolmogorovL1Map μ hL hK
  let H_L := hK.KolmogorovSpace; let v : C_c(G, ℂ) → H_L := hK.kolmogorovFeature
  have hdense_v : Dense (Submodule.span ℂ (Set.range v) : Set H_L) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact hK.kolmogorovFeature_dense
  let U : G → (H_L ≃ₗᵢ[ℂ] H_L) := fun g ↦
    hK.kolmogorovEquiv (fun f ↦ v (leftTranslateCc g f))
      (fun a b ↦ by rw [hK.inner_kolmogorovFeature, ccConv_leftTranslate]) (by
        have hr : Set.range (fun f : C_c(G, ℂ) ↦ v (leftTranslateCc g f)) = Set.range v :=
          Set.ext fun _ ↦ ⟨fun ⟨f, h⟩ ↦ ⟨_, h⟩, fun ⟨f, h⟩ ↦ ⟨leftTranslateCc g⁻¹ f, by
            dsimp only; rw [← leftTranslateCc_mul, mul_inv_cancel, leftTranslateCc_one, h]⟩⟩
        rw [hr]; exact hK.kolmogorovFeature_dense)
  have hU_apply : ∀ (g : G) (f : C_c(G, ℂ)), U g (v f) = v (leftTranslateCc g f) := fun g f ↦
    Matrix.PosSemidef.kolmogorovEquiv_apply hK _ _ _ f
  let π : ContRepresentation ℂ G H_L := ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (U g).toLinearIsometry.toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext_on hdense_v fun x ⟨f, hx⟩ ↦ by
        rw [← hx]; change U 1 (v f) = v f; rw [hU_apply, leftTranslateCc_one]
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext_on hdense_v fun x ⟨f, hx⟩ ↦ by
        rw [← hx]; change U (g₁ * g₂) (v f) = U g₁ (U g₂ (v f))
        rw [hU_apply, hU_apply, hU_apply, leftTranslateCc_mul] }
  have hπ_unit : π.IsUnitary :=
    (ContRepresentation.isUnitary_iff_norm_map π).mpr fun g w ↦ (U g).norm_map w
  have hπ_cont : IsStronglyContinuousRep π := by
    rw [isStronglyContinuousRep_iff]
    have hspan : ∀ z ∈ Submodule.span ℂ (Set.range v), Continuous fun g : G ↦ π g z := by
      intro z hz; induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨f, rfl⟩
        rw [show (fun g : G ↦ π g (v f)) = fun g ↦ Φ (μ.leftRegular ℂ ℂ 1 g (ccToL1 μ f)) from
          funext fun g ↦ by rw [← ccToL1_leftTranslateCc, hΦ_cc]; exact hU_apply g f]
        exact Φ.continuous.comp (continuous_leftRegular_ccToL1 μ f)
      | zero => simpa only [map_zero] using continuous_const
      | add _ _ _ _ ha hb => exact (ha.add hb).congr fun g ↦ (map_add _ _ _).symm
      | smul c _ _ ha => exact ((continuous_const_smul c).comp ha).congr fun g ↦
          (map_smul (π g) c _).symm
    intro w; rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨u, hu, hwu⟩ := Metric.mem_closure_iff.mp (hdense_v w) (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp ((hspan u hu).continuousAt (x := g₀)).tendsto (ε / 3)
      (by positivity)] with g hgu
    rw [dist_eq_norm] at hwu hgu ⊢
    rw [show π g w - π g₀ w = π g (w - u) + (π g u - π g₀ u) + π g₀ (u - w) by simp [map_sub]]
    have htr : ‖π g (w - u) + (π g u - π g₀ u) + π g₀ (u - w)‖ ≤
        ‖w - u‖ + ‖π g u - π g₀ u‖ + ‖w - u‖ :=
      (norm_add_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans <| by
        rw [hπ_unit.norm_map, hπ_unit.norm_map, norm_sub_rev u w]
    linarith
  exact ⟨Φ, π, hΦ_cc, hΦ_norm, hπ_unit, hπ_cont, fun g f ↦ hU_apply g f⟩

private lemma exists_cluster_vec_of_mem_closure (μ : Measure G) [μ.IsHaarMeasure]
    {L : WeakDual ℂ (Lp ℂ 1 μ)} (hL : L ∈ closure (posDefLeOneWeakDualSet μ))
    (hK : Matrix.PosSemidef (fun h f : C_c(G, ℂ) ↦ L (ccToL1 μ (ccConv μ h f)))) :
    ∃ (ξ : hK.KolmogorovSpace) (r : {U : Set G // U ∈ 𝓝 (1 : G)} → C_c(G, ℝ))
      (ℳ : Filter {U : Set G // U ∈ 𝓝 (1 : G)}), ℳ.NeBot ∧
      (∀ U, (∀ x, 0 ≤ r U x) ∧ tsupport (r U) ⊆ U.1 ∧ ∫ x : G, r U x ∂μ = 1) ∧
      (∀ U, ‖hK.kolmogorovFeature (bumpToComplex (r U))‖ ≤ 1) ∧ ‖ξ‖ ≤ 1 ∧
      (∀ U₀ : {U : Set G // U ∈ 𝓝 (1 : G)}, {U | U.1 ⊆ U₀.1} ∈ ℳ) ∧
      (∀ y : hK.KolmogorovSpace,
        Tendsto (fun U ↦ ⟪y, hK.kolmogorovFeature (bumpToComplex (r U))⟫_ℂ) ℳ (𝓝 ⟪y, ξ⟫_ℂ)) := by
  let H_L := hK.KolmogorovSpace; let ℐ := {U : Set G // U ∈ 𝓝 (1 : G)}
  have : Nonempty ℐ := ⟨⟨univ, univ_mem⟩⟩
  let ℱ : Filter ℐ := ⨅ U₀ : ℐ, 𝓟 {U : ℐ | U.1 ⊆ U₀.1}
  have hℱ_ne : ℱ.NeBot := Filter.iInf_neBot_of_directed'
    (fun U₁ U₂ ↦ ⟨⟨U₁.1 ∩ U₂.1, inter_mem U₁.2 U₂.2⟩,
      Filter.principal_mono.mpr fun _ h ↦ h.trans Set.inter_subset_left,
      Filter.principal_mono.mpr fun _ h ↦ h.trans Set.inter_subset_right⟩)
    fun U₀ ↦ Filter.principal_neBot_iff.mpr ⟨U₀, Subset.rfl⟩
  let r : ℐ → C_c(G, ℝ) := fun U ↦ (exists_cc_bump_subset μ U.2).choose
  have hr_props : ∀ U : ℐ, (∀ x, 0 ≤ r U x) ∧ tsupport (r U) ⊆ U.1 ∧ ∫ x : G, r U x ∂μ = 1 :=
    fun U ↦ (exists_cc_bump_subset μ U.2).choose_spec
  let vb : ℐ → H_L := fun U ↦ hK.kolmogorovFeature (bumpToComplex (r U))
  have hvb_norm : ∀ U : ℐ, ‖vb U‖ ≤ 1 := fun U ↦ by
    have hL1 : ‖ccToL1 μ (bumpToComplex (r U))‖ = 1 := by
      rw [norm_ccToL1_eq]
      exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        rw [bumpToComplex_apply, Complex.norm_real, Real.norm_of_nonneg ((hr_props U).1 x)])).trans
        (hr_props U).2.2
    have hsq : ‖vb U‖ ^ 2 ≤ 1 ^ 2 := by
      rw [hK.norm_kolmogorovFeature_sq]
      calc (L (ccToL1 μ (ccConv μ (bumpToComplex (r U)) (bumpToComplex (r U))))).re
          ≤ ‖L (ccToL1 μ (ccConv μ (bumpToComplex (r U)) (bumpToComplex (r U))))‖ :=
            Complex.re_le_norm _
        _ ≤ ‖ccToL1 μ (ccConv μ (bumpToComplex (r U)) (bumpToComplex (r U)))‖ :=
            norm_apply_le_of_mem_closure μ hL _
        _ ≤ ‖ccToL1 μ (bumpToComplex (r U))‖ * ‖ccToL1 μ (bumpToComplex (r U))‖ :=
            norm_ccToL1_ccConv_le μ _ _
        _ = 1 ^ 2 := by rw [hL1, one_mul, one_pow]
    nlinarith [norm_nonneg (vb U)]
  let D : ℐ → WeakDual ℂ H_L :=
    fun U ↦ StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H_L (vb U))
  let K_ball : Set (WeakDual ℂ H_L) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H_L) 1
  have hle : Filter.map D ℱ ≤ 𝓟 K_ball := Filter.le_principal_iff.mpr <|
    Filter.mem_map.mpr <| Filter.Eventually.of_forall fun U ↦ by
      rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      change ‖InnerProductSpace.toDual ℂ H_L (vb U)‖ ≤ 1
      rw [(InnerProductSpace.toDual ℂ H_L).norm_map]; exact hvb_norm U
  obtain ⟨ξ_dual, hξ_ball, hcl⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ H_L) 1).exists_clusterPt hle
  let ℳ : Filter ℐ := ℱ ⊓ Filter.comap D (𝓝 ξ_dual)
  have hℳ_ne : ℳ.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    rw [← Filter.empty_mem_iff_bot, Filter.mem_inf_iff] at hbot
    rcases hbot with ⟨s, hsℱ, t, htcom, hst⟩
    rw [Filter.mem_comap] at htcom; rcases htcom with ⟨W, hW_nhds, hWt⟩
    have hDW : D ⁻¹' Wᶜ ∈ ℱ := Filter.mem_of_superset hsℱ fun U hU hUW ↦
      Set.eq_empty_iff_forall_notMem.mp hst.symm U ⟨hU, hWt hUW⟩
    rcases clusterPt_iff_nonempty.mp hcl hW_nhds (Filter.mem_map.mpr hDW) with ⟨y, hyW, hyWc⟩
    exact hyWc hyW
  let ξ : H_L := (InnerProductSpace.toDual ℂ H_L).symm ξ_dual.toStrongDual
  have hξ_norm : ‖ξ‖ ≤ 1 := by
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hξ_ball
    dsimp only [ξ]; rw [(InnerProductSpace.toDual ℂ H_L).symm.norm_map]; exact hξ_ball
  refine ⟨ξ, r, ℳ, hℳ_ne, hr_props, hvb_norm, hξ_norm,
    fun U₀ ↦ Filter.mem_inf_of_left (Filter.mem_iInf_of_mem U₀ (Filter.mem_principal_self _)),
    fun y ↦ ?_⟩
  have hD_tend : Tendsto (fun U ↦ D U y) ℳ (𝓝 (ξ_dual y)) :=
    ((WeakDual.eval_continuous y).tendsto ξ_dual).comp (tendsto_comap.mono_left inf_le_right)
  have h_left : Tendsto (fun U ↦ ⟪vb U, y⟫_ℂ) ℳ (𝓝 ⟪ξ, y⟫_ℂ) :=
    (hD_tend.congr fun U ↦ InnerProductSpace.toDual_apply_apply (x := vb U) (y := y)).trans_eq
      (congrArg 𝓝 (InnerProductSpace.toDual_symm_apply (x := y) (y := ξ_dual.toStrongDual)).symm)
  exact (((Complex.continuous_conj.tendsto _).comp h_left).congr
    fun U ↦ inner_conj_symm y (vb U)).trans_eq (congrArg 𝓝 (inner_conj_symm y ξ))

end WeakStarClosedAndCompact

section UniformCompactIntegral

private lemma integral_mul_inner_tendsto_of_compact_support {G : Type u} [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} (ℳ : Filter ι)
    {γ : G → H} (hγ : Continuous γ) {w : ι → H} (hw_norm : ∀ i, ‖w i‖ ≤ 1)
    {ξ : H} (hξ_norm : ‖ξ‖ ≤ 1)
    (hw_tend : ∀ y : H, Tendsto (fun i ↦ ⟪y, w i⟫_ℂ) ℳ (𝓝 ⟪y, ξ⟫_ℂ)) (f : C_c(G, ℂ)) :
    Tendsto (fun i ↦ ∫ g : G, f g * ⟪γ g, w i⟫_ℂ ∂μ) ℳ (𝓝 (∫ g : G, f g * ⟪γ g, ξ⟫_ℂ ∂μ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := ∫ g : G, ‖f g‖ ∂μ + 1; let δ : ℝ := ε / (2 * M)
  have hM_pos : 0 < M :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨t, ht_cov⟩ := (f.hasCompactSupport.image hγ).elim_finite_subcover
    (fun y : H ↦ Metric.ball y (δ / 3)) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩
  have hev : ∀ᶠ i in ℳ, ∀ y ∈ t, dist ⟪y, w i⟫_ℂ ⟪y, ξ⟫_ℂ < δ / 3 :=
    (Filter.eventually_all_finset t).mpr fun y _ ↦
      Metric.tendsto_nhds.mp (hw_tend y) (δ / 3) (by positivity)
  have hint_ξ : Integrable (fun g : G ↦ f g * ⟪γ g, ξ⟫_ℂ) μ :=
    (f.continuous.mul (hγ.inner continuous_const)).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  filter_upwards [hev] with i hi
  have hint_wi : Integrable (fun g : G ↦ f g * ⟪γ g, w i⟫_ℂ) μ :=
    (f.continuous.mul (hγ.inner continuous_const)).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right
  have hpt : ∀ g : G, ‖f g * ⟪γ g, w i⟫_ℂ - f g * ⟪γ g, ξ⟫_ℂ‖ ≤ ‖f g‖ * δ := fun g ↦ by
    by_cases hg : g ∈ tsupport f
    · obtain ⟨y, hy_mem, hy_ball⟩ := by
        simpa only [Set.mem_iUnion, exists_prop] using ht_cov ⟨g, hg, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy_ball
      have h_diff : ‖⟪γ g, w i⟫_ℂ - ⟪γ g, ξ⟫_ℂ‖ ≤ δ := by
        rw [show ⟪γ g, w i⟫_ℂ - ⟪γ g, ξ⟫_ℂ =
          ⟪γ g - y, w i⟫_ℂ + (⟪y, w i⟫_ℂ - ⟪y, ξ⟫_ℂ) + ⟪y - γ g, ξ⟫_ℂ by
            simp only [inner_sub_left]; ring]
        have h1 : ‖⟪γ g - y, w i⟫_ℂ‖ ≤ (δ / 3) * 1 := (norm_inner_le_norm _ _).trans
          (mul_le_mul hy_ball.le (hw_norm i) (norm_nonneg _) (by positivity))
        have h2 : ‖⟪y, w i⟫_ℂ - ⟪y, ξ⟫_ℂ‖ < δ / 3 := by rw [← dist_eq_norm]; exact hi y hy_mem
        have h3 : ‖⟪y - γ g, ξ⟫_ℂ‖ ≤ (δ / 3) * 1 := (norm_inner_le_norm _ _).trans
          (mul_le_mul (by simpa [norm_sub_rev] using hy_ball.le) hξ_norm (norm_nonneg _)
            (by positivity))
        have htr : ‖⟪γ g - y, w i⟫_ℂ + (⟪y, w i⟫_ℂ - ⟪y, ξ⟫_ℂ) + ⟪y - γ g, ξ⟫_ℂ‖ ≤
            ‖⟪γ g - y, w i⟫_ℂ‖ + ‖⟪y, w i⟫_ℂ - ⟪y, ξ⟫_ℂ‖ + ‖⟪y - γ g, ξ⟫_ℂ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        linarith
      rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_left h_diff (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hg]
  rw [dist_eq_norm, ← integral_sub hint_wi hint_ξ]
  have hint_dom : Integrable (fun g : G ↦ ‖f g‖ * δ) μ :=
    (f.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      f.hasCompactSupport.norm.mul_right
  calc ‖∫ g : G, (f g * ⟪γ g, w i⟫_ℂ - f g * ⟪γ g, ξ⟫_ℂ) ∂μ‖
      ≤ ∫ g : G, ‖f g * ⟪γ g, w i⟫_ℂ - f g * ⟪γ g, ξ⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g : G, ‖f g‖ * δ ∂μ := integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
        (Filter.Eventually.of_forall hpt)
    _ = (∫ g : G, ‖f g‖ ∂μ) * δ := integral_mul_const _ _
    _ < M * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

end UniformCompactIntegral

section MainWeakStarTheorems

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The image $\Lambda(\mathcal{P}_{\le 1}(G))$ is weak-$\star$ closed in $(L^1(G, \mu))^*$
when $\mu$ is inner regular by compacts on finite-measure sets. -/
theorem isClosed_posDefLeOneWeakDualSet (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] : IsClosed (posDefLeOneWeakDualSet μ) := by
  refine closure_subset_iff_isClosed.mp fun L hL ↦ ?_
  have hK := ccConv_kernel_posSemidef μ hL
  obtain ⟨Φ, π, hΦ_cc, _, hπ_unit, hπ_cont, hπ_cc⟩ := exists_kolmogorovRep_of_mem_closure μ hL hK
  obtain ⟨ξ, r, ℳ, _, hr_props, hvb_norm, hξ_norm, hℳ_mem, hℳ_tend⟩ :=
    exists_cluster_vec_of_mem_closure μ hL hK
  let v := hK.kolmogorovFeature
  have hlim_of : ∀ (F : C_c(G, ℝ) → C_c(G, ℂ)) (g₀ : C_c(G, ℂ)),
      (∀ ε > 0, ∃ U₀ ∈ 𝓝 (1 : G), ∀ r' : C_c(G, ℝ),
        (∀ x, 0 ≤ r' x) → tsupport r' ⊆ U₀ → (∫ x : G, r' x ∂μ) = 1 →
        ‖ccToL1 μ (F r') - ccToL1 μ g₀‖ ≤ ε) →
      Tendsto (fun U ↦ L (ccToL1 μ (F (r U)))) ℳ (𝓝 (L (ccToL1 μ g₀))) := by
    intro F g₀ hF; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨U₀, hU₀_mem, hU₀_bd⟩ := hF (ε / 2) (half_pos hε)
    filter_upwards [hℳ_mem ⟨U₀, hU₀_mem⟩] with U hU
    rw [dist_eq_norm, ← map_sub]
    exact ((norm_apply_le_of_mem_closure μ hL _).trans
      (hU₀_bd (r U) (hr_props U).1 ((hr_props U).2.1.trans hU) (hr_props U).2.2)).trans_lt
      (half_lt_self hε)
  have hξ_L : ∀ f : C_c(G, ℂ), ⟪ξ, v f⟫_ℂ = L (ccToL1 μ f) := fun f ↦ by
    have hlim_L := hlim_of (fun r' ↦ ccConv μ (bumpToComplex r') f) f
      fun _ hε ↦ tendsto_norm_ccConv_bump μ f hε
    have hlim_ξ : Tendsto (fun U ↦ L (ccToL1 μ (ccConv μ (bumpToComplex (r U)) f)))
        ℳ (𝓝 ⟪ξ, v f⟫_ℂ) := by
      rw [show (fun U ↦ L (ccToL1 μ (ccConv μ (bumpToComplex (r U)) f))) =
          fun U ↦ starRingEnd ℂ ⟪v f, v (bumpToComplex (r U))⟫_ℂ from funext fun U ↦ by
            rw [inner_conj_symm]; exact (hK.inner_kolmogorovFeature _ _).symm,
        show ⟪ξ, v f⟫_ℂ = starRingEnd ℂ ⟪v f, ξ⟫_ℂ from (inner_conj_symm _ _).symm]
      exact (Complex.continuous_conj.tendsto _).comp (hℳ_tend (v f))
    exact tendsto_nhds_unique hlim_ξ hlim_L
  have hL_int : ∀ f : C_c(G, ℂ), L (ccToL1 μ f) = ∫ g : G, f g * ⟪π g⁻¹ ξ, ξ⟫_ℂ ∂μ := fun f ↦ by
    have hright : ∀ e : C_c(G, ℂ),
        L (ccToL1 μ (rightConvBump μ f e)) = ∫ g : G, f g * ⟪π g⁻¹ ξ, v e⟫_ℂ ∂μ := fun e ↦ by
      have hint : Integrable (fun g : G ↦ f g • ccToL1 μ (leftTranslateCc g e)) μ :=
        (f.continuous.smul (by simpa only [ccToL1_leftTranslateCc] using
          continuous_leftRegular_ccToL1 μ e)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun g hg ↦ by
            rw [Function.mem_support] at hg; exact subset_tsupport _ fun h0 ↦ hg (by simp [h0]))
      have hint2 : Integrable (fun g : G ↦ f g • π g (v e)) μ :=
        (f.continuous.smul ((isStronglyContinuousRep_iff π).mp hπ_cont
          (v e))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun g hg ↦ by
            rw [Function.mem_support] at hg; exact subset_tsupport _ fun h0 ↦ hg (by simp [h0]))
      rw [← hξ_L, show v (rightConvBump μ f e) = Φ (ccToL1 μ (rightConvBump μ f e)) from
          (hΦ_cc _).symm, ccToL1_rightConvBump μ f e, ← Φ.integral_comp_comm hint,
        show (∫ g : G, Φ (f g • ccToL1 μ (leftTranslateCc g e)) ∂μ) =
            ∫ g : G, f g • π g (v e) ∂μ from integral_congr_ae (Filter.Eventually.of_forall
          fun g ↦ by dsimp only; rw [map_smul, hΦ_cc, hπ_cc]),
        ← integral_inner hint2 ξ]
      exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
        dsimp only; rw [inner_smul_right, hπ_unit.inner_map_right])
    have hlhs_tend := hlim_of (fun r' ↦ rightConvBump μ f (bumpToComplex r')) f fun ε hε ↦ by
      obtain ⟨U₀, hU₀, hbd⟩ := tendsto_norm_rightConvBump μ f hε
      exact ⟨U₀, hU₀, fun r' h1 h2 h3 ↦ (hbd r' h1 h2 h3).le⟩
    have hrhs_tend : Tendsto (fun U ↦ ∫ g : G, f g * ⟪π g⁻¹ ξ, v (bumpToComplex (r U))⟫_ℂ ∂μ)
        ℳ (𝓝 (∫ g : G, f g * ⟪π g⁻¹ ξ, ξ⟫_ℂ ∂μ)) :=
      integral_mul_inner_tendsto_of_compact_support μ ℳ
        (((isStronglyContinuousRep_iff π).mp hπ_cont ξ).comp continuous_inv) hvb_norm hξ_norm
        hℳ_tend f
    rw [show (fun U ↦ ∫ g : G, f g * ⟪π g⁻¹ ξ, v (bumpToComplex (r U))⟫_ℂ ∂μ) =
        fun U ↦ L (ccToL1 μ (rightConvBump μ f (bumpToComplex (r U)))) from
      funext fun U ↦ (hright (bumpToComplex (r U))).symm] at hrhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  let ψ : G → ℂ := fun g ↦ diagMatrixCoeff π ξ g⁻¹
  have hψ_mem : ψ ∈ ContinuousPosDefLeOne G := by
    have hinv := mem_continuousPosDef_iff.mp
      (ContinuousPosDef.inv (matrixCoefficient_continuousPosDef_normBound hπ_unit hπ_cont ξ).1)
    refine mem_continuousPosDefLeOne_iff.mpr ⟨hinv.1, hinv.2, ?_⟩
    simp only [ψ, inv_one, diagMatrixCoeff_one, Complex.ofReal_re]
    nlinarith [hξ_norm, norm_nonneg ξ]
  have hL_eq : posDefToWeakDual μ ψ hψ_mem = L := by
    have hcc : ∀ f : C_c(G, ℂ),
        (posDefToWeakDual μ ψ hψ_mem).toStrongDual (ccToL1 μ f) =
          L.toStrongDual (ccToL1 μ f) := fun f ↦ by
      rw [WeakDual.toStrongDual_apply, WeakDual.toStrongDual_apply, posDefToWeakDual_apply,
        hL_int f]
      exact integral_congr_ae <| (ccToL1_coeFn μ f).mono fun g hg ↦ by
        dsimp [ψ]; rw [hg, diagMatrixCoeff_apply]
    have heq := DenseRange.equalizer (denseRange_ccToL1 μ)
      (posDefToWeakDual μ ψ hψ_mem).toStrongDual.continuous L.toStrongDual.continuous (funext hcc)
    exact WeakDual.toStrongDual.injective (ContinuousLinearMap.ext fun u ↦ congrFun heq u)
  exact (mem_posDefLeOneWeakDualSet_iff μ).mpr ⟨ψ, hψ_mem, hL_eq⟩

/-- By Banach–Alaoglu, $\Lambda(\mathcal{P}_{\le 1}(G))$ is compact in the weak-$\star$ topology
on $(L^1(G, \mu))^*$ when $\mu$ is inner regular by compacts on finite-measure sets. -/
theorem isCompact_posDefLeOneWeakDualSet (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] : IsCompact (posDefLeOneWeakDualSet μ) := by
  refine (WeakDual.isCompact_closedBall (0 : StrongDual ℂ (Lp ℂ 1 μ)) 1).of_isClosed_subset
    (isClosed_posDefLeOneWeakDualSet μ) fun L hL ↦ ?_
  rcases (mem_posDefLeOneWeakDualSet_iff μ).mp hL with ⟨ψ, hψ, rfl⟩
  simpa only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] using
    norm_posDefToWeakDual_le_one μ ψ hψ

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- Non-vacuity witness: the zero functional belongs to $\Lambda(\mathcal{P}_{\le 1}(G))$. -/
theorem zero_mem_posDefLeOneWeakDualSet (μ : Measure G) :
    (0 : WeakDual ℂ (Lp ℂ 1 μ)) ∈ posDefLeOneWeakDualSet μ :=
  (mem_posDefLeOneWeakDualSet_iff μ).mpr
    ⟨0, mem_continuousPosDefLeOne_iff.mpr ⟨continuous_const, isGroupPosDef_zero, by simp⟩,
      posDefToWeakDual_zero μ⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- Non-vacuity witness: the weak-$\star$ functional induced by the constant function $1$ belongs
to $\Lambda(\mathcal{P}_{\le 1}(G))$. -/
theorem const_one_mem_posDefLeOneWeakDualSet (μ : Measure G) :
    posDefToWeakDual μ (fun _ : G ↦ (1 : ℂ)) (mem_continuousPosDefLeOne_iff.mpr
      ⟨continuous_const, isGroupPosDef_const zero_le_one, by simp⟩) ∈
      posDefLeOneWeakDualSet μ :=
  (mem_posDefLeOneWeakDualSet_iff μ).mpr ⟨_, _, rfl⟩

omit [IsTopologicalGroup G] in
/-- Non-degeneracy witness: the functional induced by the constant function $1$ is nonzero, so
$\Lambda(\mathcal{P}_{\le 1}(G))$ contains at least two distinct elements. -/
theorem const_one_ne_zero_posDefToWeakDual (μ : Measure G) [μ.IsHaarMeasure] :
    posDefToWeakDual μ (fun _ : G ↦ (1 : ℂ)) (mem_continuousPosDefLeOne_iff.mpr
      ⟨continuous_const, isGroupPosDef_const zero_le_one, by simp⟩) ≠ 0 := by
  intro h0; rw [← posDefToWeakDual_zero μ] at h0
  simpa using congrFun (posDefToWeakDual_injective μ
    (mem_continuousPosDefLeOne_iff.mpr ⟨continuous_const, isGroupPosDef_const zero_le_one, by simp⟩)
    (mem_continuousPosDefLeOne_iff.mpr ⟨continuous_const, isGroupPosDef_zero, by simp⟩) h0) 1

end MainWeakStarTheorems

end RepresentationTheory.FellUnitaryDualTop
