module

public import PaperLib.Analysis.KasparovAssembly.ProperAssembly.Cutoff
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Count.Topology
public import TauCeti.NoncommutativeGeometry.FredholmModule.Basic

import PaperLib.Analysis.KasparovAssembly.ProperAssembly.HaarExistence

/-!
# Equivariant Descent to Fredholm Modules and Discrete $\mathbb{Z}/2\mathbb{Z}$ Witnesses

This module lifts covariant representations and odd or even Fredholm operators from the dense
twisted convolution $*$-algebra `ConvolutionAlgebra α μ` to `FredholmModule` and
`EvenFredholmModule` over the full crossed product `FullCrossedProduct α μ`, constructs faithful
$L^2$-multiplication representations of $C_0(X, \mathbb{C})$ on discrete spaces, and provides
nontrivial positive and negative cutoff witnesses and non-vanishing full and regular
crossed-product cutoff projections on $\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$.

## Main declarations

- `TauCeti.CStarAction.CovariantRepresentation.isCompactOperator_comp_integratedFull`,
  `TauCeti.CStarAction.CovariantRepresentation.commute_integratedFull`: norm-continuity descent of
  compactness and commutation from `ConvolutionAlgebra α μ` to `FullCrossedProduct α μ`.
- `TauCeti.CStarAction.CovariantRepresentation.fredholmModuleOfIntegrated`,
  `TauCeti.CStarAction.CovariantRepresentation.evenFredholmModuleOfIntegrated`: descent of
  covariant representations and odd/even Fredholm operators to `FredholmModule` and
  `EvenFredholmModule` over `FullCrossedProduct α μ`.
- `ProperSMul.z2IndicatorCutoff`, `ProperSMul.z2UniformCutoff`,
  `ProperSMul.exists_isProperCutoff_multiplicative_zmod_two`,
  `ProperSMul.exists_not_isProperCutoff_multiplicative_zmod_two`: nontrivial distinct positive and
  negative cutoff witnesses on `Multiplicative (ZMod 2)`.
- `TauCeti.CStarAction.zeroAtInftyMulL2Rep`,
  `TauCeti.CStarAction.zeroAtInftyMulL2Rep_injective_count`,
  `PaperLib.CStarAction.cutoffProjection_z2IndicatorCutoff_ne_zero`,
  `PaperLib.CStarAction.fullCutoffProjection_z2IndicatorCutoff_ne_zero`,
  `PaperLib.CStarAction.regularCutoffProjection_z2IndicatorCutoff_ne_zero`: faithful $L^2$
  representation on discrete spaces and non-vanishing of assembled crossed-product cutoff
  projections on $\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported CStarAlgebra ZeroAtInfty

/-! ### Equivariant Descent of Covariant Representations to Fredholm Modules -/

namespace TauCeti.CStarAction

namespace CovariantRepresentation

section FredholmDescent

variable {G A H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : CStarAction G A} (P : CovariantRepresentation α H) (μ : Measure G) [μ.IsHaarMeasure]

/-- If a continuous operator transform $\psi : \mathcal{B}(H) \to \mathcal{B}(H)$ sends every
integrated convolution operator $(\pi \rtimes U)(f)$ to a compact operator, then $\psi$ sends
every operator in the image of the full crossed-product representation `P.integratedFull μ` to
a compact operator. -/
theorem isCompactOperator_comp_integratedFull
    (ψ : (H →L[ℂ] H) → H →L[ℂ] H) (hψ : Continuous ψ)
    (h : ∀ f : ConvolutionAlgebra α μ, IsCompactOperator ⇑(ψ (P.integratedStarAlgHom μ f)))
    (x : FullCrossedProduct α μ) :
    IsCompactOperator ⇑(ψ (P.integratedFull μ x)) :=
  FullCrossedProduct.induction_on x
    (isClosed_setOfPred_isCompactOperator.preimage (hψ.comp (map_continuous _))) fun f ↦ by
      rw [P.integratedFull_of]
      exact h f

/-- Lift a covariant representation $P = (\pi, U)$ and a self-adjoint operator $F \in
\mathcal{B}(H)$ having compact commutators and compact $(F^2 - 1)$-defects on the dense twisted
convolution $*$-algebra `ConvolutionAlgebra α μ` to an odd `FredholmModule` over the full crossed
product `FullCrossedProduct α μ`. -/
def fredholmModuleOfIntegrated (F : H →L[ℂ] H) (hF : IsSelfAdjoint F)
    (hc : ∀ f : ConvolutionAlgebra α μ,
      IsCompactOperator ⇑(F * P.integratedStarAlgHom μ f - P.integratedStarAlgHom μ f * F))
    (hs : ∀ f : ConvolutionAlgebra α μ,
      IsCompactOperator ⇑((F * F - 1) * P.integratedStarAlgHom μ f)) :
    FredholmModule (FullCrossedProduct α μ) H where
  rep := P.integratedFull μ
  operator := F
  isSelfAdjoint_operator := hF
  isCompactOperator_commutator :=
    P.isCompactOperator_comp_integratedFull μ (fun T ↦ F * T - T * F) (by fun_prop) hc
  isCompactOperator_mul_self_sub_one_mul :=
    P.isCompactOperator_comp_integratedFull μ (fun T ↦ (F * F - 1) * T) (by fun_prop) hs

lemma fredholmModuleOfIntegrated_def (F : H →L[ℂ] H) (hF : IsSelfAdjoint F) (hc hs) :
    (P.fredholmModuleOfIntegrated μ F hF hc hs).rep = P.integratedFull μ ∧
      (P.fredholmModuleOfIntegrated μ F hF hc hs).operator = F := by exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem fredholmModuleOfIntegrated_rep (F : H →L[ℂ] H) (hF : IsSelfAdjoint F) (hc hs) :
    (P.fredholmModuleOfIntegrated μ F hF hc hs).rep = P.integratedFull μ := by rfl

@[simp, grind =]
theorem fredholmModuleOfIntegrated_operator (F : H →L[ℂ] H) (hF : IsSelfAdjoint F) (hc hs) :
    (P.fredholmModuleOfIntegrated μ F hF hc hs).operator = F := by rfl

/-- If a bounded operator $T \in \mathcal{B}(H)$ commutes with every coefficient operator
$\pi(a)$ and every group unitary $U_g$ of a covariant representation $P = (\pi, U)$, then $T$
commutes with the full crossed-product representation `P.integratedFull μ x`. -/
theorem commute_integratedFull {T : H →L[ℂ] H}
    (hTπ : ∀ a : A, Commute T (P.coefficient a))
    (hTU : ∀ g : G, Commute T (P.group g))
    (x : FullCrossedProduct α μ) :
    Commute T (P.integratedFull μ x) := by
  refine FullCrossedProduct.induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  rw [P.integratedFull_of, Commute, SemiconjBy]
  ext v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, integratedStarAlgHom_apply,
    integratedOperator_apply, integratedOperator_apply,
    ← T.integral_comp_comm (P.integrable_integrand μ f.ofConv v)]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  calc T (P.coefficient (f.ofConv g) (P.group g v))
      = P.coefficient (f.ofConv g) (T (P.group g v)) :=
        DFunLike.congr_fun (hTπ (f.ofConv g)) (P.group g v)
    _ = P.coefficient (f.ofConv g) (P.group g (T v)) :=
        congrArg _ (DFunLike.congr_fun (hTU g) v)

/-- Lift a covariant representation $P = (\pi, U)$, a self-adjoint operator $F \in \mathcal{B}(H)$,
and a self-adjoint $\mathbb{Z}/2$-grading $\gamma \in \mathcal{B}(H)$ ($\gamma^2 = 1$, $\gamma$
commuting with $\pi$ and $U$, $\gamma F = -F \gamma$) having compact commutators and compact
$(F^2 - 1)$-defects on `ConvolutionAlgebra α μ` to an `EvenFredholmModule` over
`FullCrossedProduct α μ`. -/
def evenFredholmModuleOfIntegrated (F : H →L[ℂ] H) (hF : IsSelfAdjoint F)
    (hc : ∀ f : ConvolutionAlgebra α μ,
      IsCompactOperator ⇑(F * P.integratedStarAlgHom μ f - P.integratedStarAlgHom μ f * F))
    (hs : ∀ f : ConvolutionAlgebra α μ,
      IsCompactOperator ⇑((F * F - 1) * P.integratedStarAlgHom μ f))
    (γ : H →L[ℂ] H) (hγ : IsSelfAdjoint γ) (hγγ : γ * γ = 1)
    (hγπ : ∀ a : A, Commute γ (P.coefficient a))
    (hγU : ∀ g : G, Commute γ (P.group g))
    (hγF : γ * F = -(F * γ)) :
    EvenFredholmModule (FullCrossedProduct α μ) H where
  toFredholmModule := P.fredholmModuleOfIntegrated μ F hF hc hs
  grading := γ
  isSelfAdjoint_grading := hγ
  grading_mul_grading := hγγ
  commute_grading_rep := P.commute_integratedFull μ hγπ hγU
  grading_mul_operator := hγF

lemma evenFredholmModuleOfIntegrated_def (F : H →L[ℂ] H) (hF : IsSelfAdjoint F) (hc hs)
    (γ : H →L[ℂ] H) (hγ hγγ hγπ hγU hγF) :
    (P.evenFredholmModuleOfIntegrated μ F hF hc hs γ hγ hγγ hγπ hγU hγF).toFredholmModule =
        P.fredholmModuleOfIntegrated μ F hF hc hs ∧
      (P.evenFredholmModuleOfIntegrated μ F hF hc hs γ hγ hγγ hγπ hγU hγF).grading = γ := by
  exact ⟨rfl, rfl⟩

@[simp, grind =]
theorem evenFredholmModuleOfIntegrated_toFredholmModule (F : H →L[ℂ] H) (hF : IsSelfAdjoint F)
    (hc hs) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγU hγF) :
    (P.evenFredholmModuleOfIntegrated μ F hF hc hs γ hγ hγγ hγπ hγU hγF).toFredholmModule =
      P.fredholmModuleOfIntegrated μ F hF hc hs := by rfl

@[simp, grind =]
theorem evenFredholmModuleOfIntegrated_grading (F : H →L[ℂ] H) (hF : IsSelfAdjoint F)
    (hc hs) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγU hγF) :
    (P.evenFredholmModuleOfIntegrated μ F hF hc hs γ hγ hγγ hγπ hγU hγF).grading = γ := by rfl

/-- The underlying representation of `evenFredholmModuleOfIntegrated` is `P.integratedFull μ`. -/
@[grind =]
theorem evenFredholmModuleOfIntegrated_rep (F : H →L[ℂ] H) (hF : IsSelfAdjoint F)
    (hc hs) (γ : H →L[ℂ] H) (hγ hγγ hγπ hγU hγF) :
    (P.evenFredholmModuleOfIntegrated μ F hF hc hs γ hγ hγγ hγπ hγU hγF).rep =
      P.integratedFull μ := by rfl

end FredholmDescent

end CovariantRepresentation

end TauCeti.CStarAction

/-! ### Nontrivial Discrete Witnesses on $\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z})$ -/

namespace ProperSMul

open PaperLib.ProperSMul

section Z2Witnesses

/-- `MeasurableSingletonClass` transport to the multiplicative group tag on `ZMod n`. -/
instance instMeasurableSingletonClassMultiplicativeZMod (n : ℕ) :
    MeasurableSingletonClass (Multiplicative (ZMod n)) :=
  inferInstanceAs (MeasurableSingletonClass (ZMod n))

private lemma z2_integral_count (f : Multiplicative (ZMod 2) → ℝ) :
    ∫ g : Multiplicative (ZMod 2), f g ∂(Measure.count : Measure (Multiplicative (ZMod 2))) =
      f 1 + f (Multiplicative.ofAdd (1 : ZMod 2)) := by
  rw [integral_count]
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {1, Multiplicative.ofAdd (1 : ZMod 2)} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Indicator cutoff $c = \mathbf{1}_{\{1\}}$ on the `[Nontrivial]` discrete group
`Multiplicative (ZMod 2)` acting on itself by left translation. -/
def z2IndicatorCutoff : C_c(Multiplicative (ZMod 2), ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun g : Multiplicative (ZMod 2) ↦ if g = 1 then (1 : ℝ) else 0,
      continuous_of_discreteTopology⟩

lemma z2IndicatorCutoff_def :
    z2IndicatorCutoff =
      CompactlySupportedContinuousMap.continuousMapEquiv
        ⟨fun g : Multiplicative (ZMod 2) ↦ if g = 1 then (1 : ℝ) else 0,
          continuous_of_discreteTopology⟩ := by rfl

@[simp, grind =]
theorem z2IndicatorCutoff_apply (g : Multiplicative (ZMod 2)) :
    z2IndicatorCutoff g = if g = 1 then (1 : ℝ) else 0 := by rfl

/-- Constant uniform cutoff $c \equiv 1/2$ on `Multiplicative (ZMod 2)`. -/
def z2UniformCutoff : C_c(Multiplicative (ZMod 2), ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    (ContinuousMap.const (Multiplicative (ZMod 2)) (1 / 2 : ℝ))

lemma z2UniformCutoff_def :
    z2UniformCutoff =
      CompactlySupportedContinuousMap.continuousMapEquiv
        (ContinuousMap.const (Multiplicative (ZMod 2)) (1 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem z2UniformCutoff_apply (g : Multiplicative (ZMod 2)) :
    z2UniformCutoff g = (1 / 2 : ℝ) := by rfl

/-- Both `z2IndicatorCutoff` and `z2UniformCutoff` are proper cutoff functions on
`Multiplicative (ZMod 2)` with respect to `Measure.count`, and they are distinct. -/
theorem isProperCutoff_z2IndicatorCutoff :
    IsProperCutoff (Multiplicative (ZMod 2))
      (Measure.count : Measure (Multiplicative (ZMod 2))) z2IndicatorCutoff := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [z2IndicatorCutoff_apply]
    split_ifs <;> norm_num
  · rw [z2_integral_count, z2IndicatorCutoff_apply, z2IndicatorCutoff_apply]
    have hx : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 2) := by
      revert x; decide
    rcases hx with rfl | rfl
    · have hne : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ •
          (1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
      rw [inv_one, one_smul, ite_eq_left rfl, ite_eq_right hne, add_zero]
    · have hne : (1 : Multiplicative (ZMod 2))⁻¹ •
          Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
      have heq : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ •
          Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
      rw [ite_eq_right hne, ite_eq_left heq, zero_add]

/-- The uniform function `z2UniformCutoff` is a proper cutoff on `Multiplicative (ZMod 2)`. -/
theorem isProperCutoff_z2UniformCutoff :
    IsProperCutoff (Multiplicative (ZMod 2))
      (Measure.count : Measure (Multiplicative (ZMod 2))) z2UniformCutoff := by
  refine ⟨fun _ ↦ by rw [z2UniformCutoff_apply]; norm_num, fun _ ↦ ?_⟩
  rw [z2_integral_count, z2UniformCutoff_apply, z2UniformCutoff_apply]
  norm_num

/-- `z2IndicatorCutoff` and `z2UniformCutoff` are distinct proper cutoff functions. -/
theorem z2IndicatorCutoff_ne_z2UniformCutoff :
    z2IndicatorCutoff ≠ z2UniformCutoff := by
  intro h
  have h1 := DFunLike.congr_fun h 1
  rw [z2IndicatorCutoff_apply, ite_eq_left rfl, z2UniformCutoff_apply] at h1
  norm_num at h1

/-- Positive `[Nontrivial]` witness for `IsProperCutoff` on `Multiplicative (ZMod 2)`. -/
theorem exists_isProperCutoff_multiplicative_zmod_two :
    ∃ c : C_c(Multiplicative (ZMod 2), ℝ),
      IsProperCutoff (Multiplicative (ZMod 2))
        (Measure.count : Measure (Multiplicative (ZMod 2))) c :=
  ⟨z2IndicatorCutoff, isProperCutoff_z2IndicatorCutoff⟩

/-- Negative `[Nontrivial]` witness for `IsProperCutoff` on `Multiplicative (ZMod 2)` (for example,
a non-negative nonzero function of total orbit mass $2 \ne 1$). -/
theorem exists_not_isProperCutoff_multiplicative_zmod_two :
    ∃ c : C_c(Multiplicative (ZMod 2), ℝ),
      c ≠ 0 ∧
      ¬ IsProperCutoff (Multiplicative (ZMod 2))
        (Measure.count : Measure (Multiplicative (ZMod 2))) c := by
  let c : C_c(Multiplicative (ZMod 2), ℝ) :=
    CompactlySupportedContinuousMap.continuousMapEquiv
      (ContinuousMap.const (Multiplicative (ZMod 2)) (1 : ℝ))
  refine ⟨c, ?_, ?_⟩
  · intro hc0
    have h1 : c 1 = 0 := DFunLike.congr_fun hc0 1
    change (1 : ℝ) = 0 at h1
    exact one_ne_zero h1
  · intro ⟨_, h1⟩
    have hsum := h1 1
    rw [z2_integral_count] at hsum
    change (1 : ℝ) + 1 = 1 at hsum
    norm_num at hsum

end Z2Witnesses

end ProperSMul

namespace TauCeti.CStarAction

open PaperLib.CStarAction

section Z2CrossedProductWitnesses

private def zeroAtInftySymbol (X : Type*) [TopologicalSpace X] :
    C₀(X, ℂ) →⋆ₙₐ[ℂ] (X →ᵇ (ℂ →L[ℂ] ℂ)) where
  toFun f := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f x • (1 : ℂ →L[ℂ] ℂ))
    (f.continuous.smul continuous_const)
    ‖f‖
    fun x ↦ by
      rw [norm_smul, norm_one, mul_one]
      exact f.toBCF.norm_coe_le_norm x
  map_smul' _ _ := by ext x; simp
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp
  map_mul' _ _ := by ext x; simp [mul_comm]
  map_star' _ := by ext x; simp [star_smul, star_one]

/-- Faithful multiplication representation of $C_0(X, \mathbb{C})$ on $L^2(X, \nu)$ via
`BoundedContinuousFunction.mulL2StarAlgHom`. -/
def zeroAtInftyMulL2Rep (X : Type*) [TopologicalSpace X] [R1Space X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [ν.InnerRegularCompactLTTop] :
    C₀(X, ℂ) →⋆ₙₐ[ℂ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
  (BoundedContinuousFunction.mulL2StarAlgHom ν).toNonUnitalStarAlgHom.comp (zeroAtInftySymbol X)

lemma zeroAtInftyMulL2Rep_def (X : Type*) [TopologicalSpace X] [R1Space X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [ν.InnerRegularCompactLTTop]
    (f : C₀(X, ℂ)) :
    zeroAtInftyMulL2Rep X ν f =
      (BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x ↦ f x • (1 : ℂ →L[ℂ] ℂ))
        (f.continuous.smul continuous_const)
        ‖f‖
        fun x ↦ by
          rw [norm_smul, norm_one, mul_one]
          exact f.toBCF.norm_coe_le_norm x).mulLp ν 2 ENNReal.ofNat_ne_top := by
  simp [zeroAtInftyMulL2Rep, zeroAtInftySymbol]

/-- On any discrete space $X$ equipped with counting measure, `zeroAtInftyMulL2Rep X Measure.count`
is injective (faithful). -/
theorem zeroAtInftyMulL2Rep_injective_count (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    Function.Injective (zeroAtInftyMulL2Rep X (Measure.count : Measure X)) := by
  refine (injective_iff_map_eq_zero _).mpr fun f hf ↦ ?_
  ext x
  let ξ : Lp ℂ 2 (Measure.count : Measure X) :=
    indicatorConstLp 2 (measurableSet_singleton x) (by simp) (1 : ℂ)
  have h0 : (zeroAtInftySymbol X f).mulLp (Measure.count : Measure X) 2
      ENNReal.ofNat_ne_top ξ = 0 := by
    simpa [zeroAtInftyMulL2Rep] using congrArg (· ξ) hf
  have hae := (zeroAtInftySymbol X f).coeFn_mulLp
    (μ := (Measure.count : Measure X)) (p := 2) ENNReal.ofNat_ne_top ξ
  rw [h0] at hae
  have hx := Measure.ae_count_iff.mp hae x
  have hξ := Measure.ae_count_iff.mp (indicatorConstLp_coeFn (μ := (Measure.count : Measure X))
    (p := 2) (hs := measurableSet_singleton x) (hμs := by simp) (c := (1 : ℂ))) x
  have hz := Measure.ae_count_iff.mp (Lp.coeFn_zero ℂ 2 (Measure.count : Measure X)) x
  dsimp only [ξ] at hx
  rw [hz, hξ, indicator_of_mem (mem_singleton x)] at hx
  have hFx : zeroAtInftySymbol X f x (1 : ℂ) = f x := by
    change (f x • (1 : ℂ →L[ℂ] ℂ)) 1 = f x
    simp
  rw [hFx] at hx
  exact hx.symm

/-- The cutoff kernel of `ProperSMul.z2IndicatorCutoff` is nonzero in the twisted convolution
$*$-algebra of `Multiplicative (ZMod 2)`. -/
theorem cutoffProjection_z2IndicatorCutoff_ne_zero :
    cutoffProjection (Multiplicative (ZMod 2))
      (Measure.count : Measure (Multiplicative (ZMod 2)))
      ProperSMul.z2IndicatorCutoff ≠ 0 := by
  intro h0
  have h11 : (cutoffProjection (Multiplicative (ZMod 2))
      (Measure.count : Measure (Multiplicative (ZMod 2)))
      ProperSMul.z2IndicatorCutoff).ofConv 1 1 = 0 := by
    rw [h0, ConvolutionAlgebra.ofConv_zero]
    rfl
  rw [cutoffProjection_ofConv_apply, modularCharacter_eq_one_of_compactSpace 1, NNReal.coe_one,
    Real.sqrt_one, one_mul, inv_one, one_smul, ProperSMul.z2IndicatorCutoff_apply,
    ite_eq_left rfl, mul_one, Real.sqrt_one, Complex.ofReal_one] at h11
  exact one_ne_zero h11

/-- Non-vanishing of the assembled cutoff projection `fullCutoffProjection` in the full crossed
product of `Multiplicative (ZMod 2)` acting on
$C_0(\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z}), \mathbb{C})$. -/
theorem fullCutoffProjection_z2IndicatorCutoff_ne_zero :
    fullCutoffProjection (Multiplicative (ZMod 2))
      (Measure.count : Measure (Multiplicative (ZMod 2)))
      ProperSMul.z2IndicatorCutoff ≠ 0 := by
  intro h0
  have hinj := FullCrossedProduct.of_injective
    (α := ofZeroAtInfty (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
    (μ := (Measure.count : Measure (Multiplicative (ZMod 2))))
    (zeroAtInftyMulL2Rep_injective_count (Multiplicative (ZMod 2)))
  exact cutoffProjection_z2IndicatorCutoff_ne_zero
    (hinj ((fullCutoffProjection_def _ _ _).symm.trans (h0.trans (map_zero _).symm)))

/-- Non-vanishing of the assembled cutoff projection `regularCutoffProjection` in the concrete
regular crossed product of `Multiplicative (ZMod 2)` acting on
$C_0(\mathrm{Multiplicative}\,(\mathbb{Z}/2\mathbb{Z}), \mathbb{C})$. -/
theorem regularCutoffProjection_z2IndicatorCutoff_ne_zero :
    regularCutoffProjection (Multiplicative (ZMod 2))
      (Measure.count : Measure (Multiplicative (ZMod 2)))
      (zeroAtInftyMulL2Rep (Multiplicative (ZMod 2))
        (Measure.count : Measure (Multiplicative (ZMod 2))))
      ProperSMul.z2IndicatorCutoff ≠ 0 := by
  intro h0
  have hinj := RegularCrossedProduct.of_injective
    (ofZeroAtInfty (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
    (zeroAtInftyMulL2Rep (Multiplicative (ZMod 2))
      (Measure.count : Measure (Multiplicative (ZMod 2))))
    (Measure.count : Measure (Multiplicative (ZMod 2)))
    (zeroAtInftyMulL2Rep_injective_count (Multiplicative (ZMod 2)))
  exact cutoffProjection_z2IndicatorCutoff_ne_zero
    (hinj ((regularCutoffProjection_def _ _).symm.trans (h0.trans (map_zero _).symm)))

end Z2CrossedProductWitnesses

end TauCeti.CStarAction

end
