/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap

/-!
# Iterated Factor Mollifiers and Product Gårding Smooth Subspace on `ArchProd F₀ N`

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`ProductSpectralGap`, iterated factorwise smooth Frobenius mollifiers (`mollProd`), the product
Gårding smooth subspace (`gardingProdSub`), commutativity of distinct-place Lie derivatives
(`gardingProd_comm_diff_place`), mollifier derivative convergence (`mollProd_deriv_tendsto`),
and commutation of `casimirProd` with `mollProd` and `ρ g`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier

/-! ### 2. Iterated Factor Mollifiers and Product Gårding Smooth Subspace -/

/-- Canonical duplicate-free enumeration of all infinite places of `F₀`
(`\label{def:br-pgm-moll}`). -/
@[expose]
def allPlacesList (F₀ : Type) [Field F₀] [NumberField F₀] : List (ProdPlace F₀) :=
  (Finset.univ : Finset (ProdPlace F₀)).toList

/-- `allPlacesList F₀` has no duplicate places (`\label{def:br-pgm-moll}`). -/
theorem allPlacesList_nodup (F₀ : Type) [Field F₀] [NumberField F₀] :
    (allPlacesList F₀).Nodup :=
  Finset.nodup_toList _

/-- Every infinite place lies in `allPlacesList F₀` (`\label{def:br-pgm-moll}`). -/
@[simp]
theorem mem_allPlacesList (F₀ : Type) [Field F₀] [NumberField F₀] (p : ProdPlace F₀) :
    p ∈ allPlacesList F₀ :=
  Finset.mem_toList.mpr (Finset.mem_univ p)

private lemma notMem_erase_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (h : l.Nodup)
    (x : α) : x ∉ l.erase x := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rcases List.nodup_cons.mp h with ⟨ha, ht⟩
      by_cases hax : (a == x) = true
      · have heq : a = x := eq_of_beq hax
        subst heq; simpa using ha
      · have hne : (a == x) = false := Bool.eq_false_iff.mpr hax
        rw [List.erase_cons_tail (by simp [hne])]
        intro hm
        rcases List.mem_cons.mp hm with rfl | hmt
        · exact hax (beq_self_eq_true _)
        · exact ih ht hmt

private def mkArch {F₀ : Type} [Field F₀] {N : ℕ}
    (fR : RealPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℝ)
    (fC : ComplexPlace F₀ → Matrix.SpecialLinearGroup (Fin N) ℂ) : ArchProd F₀ N :=
  (fR, fC)

private theorem archProd_ext {F₀ : Type} [Field F₀] {N : ℕ}
    {a b : ArchProd F₀ N} (h1 : ∀ w, a.1 w = b.1 w) (h2 : ∀ w, a.2 w = b.2 w) : a = b :=
  Prod.ext (funext h1) (funext h2)

private theorem split_real_factor {F₀ : Type} [Field F₀] {N : ℕ}
    (w : RealPlace F₀) (g : ArchProd F₀ N) :
    ∃ g' : ArchProd F₀ N, g = g' * realFactorHom F₀ N w (g.1 w) ∧
      ∀ h, g' * realFactorHom F₀ N w h = realFactorHom F₀ N w h * g' := by
  classical
  refine ⟨mkArch (fun u ↦ if u = w then 1 else g.1 u) g.2,
    archProd_ext (fun u ↦ by
      change g.1 u = (if u = w then 1 else g.1 u) * (if u = w then g.1 w else 1)
      by_cases h : u = w <;> simp [h])
      (fun u ↦ by change g.2 u = g.2 u * 1; simp),
    fun h ↦ archProd_ext (fun u ↦ by
      change (if u = w then 1 else g.1 u) * (if u = w then h else 1) =
        (if u = w then h else 1) * (if u = w then 1 else g.1 u)
      by_cases hu : u = w <;> simp [hu])
      (fun u ↦ by change g.2 u * 1 = 1 * g.2 u; simp)⟩

private theorem split_cpx_factor {F₀ : Type} [Field F₀] {N : ℕ}
    (w : ComplexPlace F₀) (g : ArchProd F₀ N) :
    ∃ g' : ArchProd F₀ N, g = g' * cpxFactorHom F₀ N w (g.2 w) ∧
      ∀ h, g' * cpxFactorHom F₀ N w h = cpxFactorHom F₀ N w h * g' := by
  classical
  refine ⟨mkArch g.1 (fun u ↦ if u = w then 1 else g.2 u),
    archProd_ext (fun u ↦ by change g.1 u = g.1 u * 1; simp)
      (fun u ↦ by
        change g.2 u = (if u = w then 1 else g.2 u) * (if u = w then g.2 w else 1)
        by_cases h : u = w <;> simp [h]),
    fun h ↦ archProd_ext (fun u ↦ by change g.1 u * 1 = 1 * g.1 u; simp)
      (fun u ↦ by
        change (if u = w then 1 else g.2 u) * (if u = w then h else 1) =
          (if u = w then h else 1) * (if u = w then 1 else g.2 u)
        by_cases hu : u = w <;> simp [hu])⟩

/-- Iterated factorwise convolution along a list of infinite places (`\label{def:br-pgm-moll}`). -/
@[expose]
def convList {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ) :
    List (ProdPlace F₀) → W → W
  | [], v => v
  | Sum.inl w :: ps, v => convOp μR (ρReal ρ w) (fR w) (convList μR μC ρ fR fC ps v)
  | Sum.inr w :: ps, v => convOp μC (ρCpx ρ w) (fC w) (convList μR μC ρ fR fC ps v)

/-- Iterated product smooth Frobenius mollifier across all infinite places of `F₀`
(`\label{def:br-pgm-moll}`). -/
@[expose]
def mollProd {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (r : ℝ) (v : W) : W :=
  convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) (allPlacesList F₀) v

section ConvListSimp
variable {F₀ : Type} [Field F₀] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
  (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
  (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (ρ : ContRepresentation ℝ (ArchProd F₀ N) W)
  (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
  (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
/-- Evaluation of `convList` on the empty list (`\label{def:br-pgm-moll}`). -/
@[simp] theorem convList_nil (v : W) : convList μR μC ρ fR fC [] v = v := rfl

/-- Evaluation of `convList` on a real-place cons cell (`\label{def:br-pgm-moll}`). -/
@[simp] theorem convList_cons_inl (w : RealPlace F₀) (ps : List (ProdPlace F₀)) (v : W) :
    convList μR μC ρ fR fC (Sum.inl w :: ps) v =
      convOp μR (ρReal ρ w) (fR w) (convList μR μC ρ fR fC ps v) := rfl

/-- Evaluation of `convList` on a complex-place cons cell (`\label{def:br-pgm-moll}`). -/
@[simp] theorem convList_cons_inr (w : ComplexPlace F₀) (ps : List (ProdPlace F₀)) (v : W) :
    convList μR μC ρ fR fC (Sum.inr w :: ps) v =
      convOp μC (ρCpx ρ w) (fC w) (convList μR μC ρ fR fC ps v) := rfl

/-- Expansion of `mollProd` as `convList` over `allPlacesList` (`\label{def:br-pgm-moll}`). -/
theorem mollProd_eq_convList [NumberField F₀] (r : ℝ) (v : W) :
    mollProd μR μC ρ r v =
      convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) (allPlacesList F₀) v := rfl
end ConvListSimp

/-- Product Gårding smooth subspace spanned by iterated smooth compactly supported factor
convolutions (`\label{def:br-pgm-moll}`). -/
@[expose]
def gardingProdSub {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) : Submodule ℝ W :=
  Submodule.span ℝ { u : W |
    ∃ (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
      (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ) (w : W),
      (∀ v, ContDiff ℝ (⊤ : ℕ∞) (fR v) ∧
        HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1)) ∧
      (∀ v, ContDiff ℝ (⊤ : ℕ∞) (fC v) ∧
        HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1)) ∧
      u = convList μR μC ρ fR fC (allPlacesList F₀) w }

private theorem clm_comm_convOp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    (T : W →L[ℝ] W) (hT : ∀ g v, T (ρ g v) = ρ g (T v))
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1)) (v : W) :
    T (convOp μ ρ f v) = convOp μ ρ f (T v) := by
  rw [convOp_def, convOp_def, ← T.integral_comp_comm (integrable_conv μ hsc hf hfc v)]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [map_smul, hT g v]

private def convCLM {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1)) :
    W →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := convOp μ ρ f
      map_add' := convOp_add μ hsc hf hfc
      map_smul' := convOp_smul μ ρ f }
    (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, |f g.1| ∂μ)
    (fun v ↦ convOp_norm_le μ hunit f v)

private theorem convOp_comm_of_comm {𝕜₁ 𝕜₂ : Type} [RCLike 𝕜₁] [RCLike 𝕜₂] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜₁)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜₁)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜₂)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜₂)]
    (μ₁ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜₁)) [μ₁.IsHaarMeasure]
    (μ₂ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜₂)) [μ₂.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ₁ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜₁) W}
    {ρ₂ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜₂) W}
    (hu₁ : ρ₁.IsUnitary) (hs₁ : ρ₁.IsJointlyContinuous) (hs₂ : ρ₂.IsJointlyContinuous)
    (hcomm : ∀ g h x, ρ₂ g (ρ₁ h x) = ρ₁ h (ρ₂ g x))
    {f₁ : Matrix (Fin N) (Fin N) 𝕜₁ → ℝ} {f₂ : Matrix (Fin N) (Fin N) 𝕜₂ → ℝ}
    (hf₁ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜₁ ↦ f₁ g.1))
    (hfc₁ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜₁ ↦ f₁ g.1))
    (hf₂ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜₂ ↦ f₂ g.1))
    (hfc₂ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜₂ ↦ f₂ g.1)) (v : W) :
    convOp μ₁ ρ₁ f₁ (convOp μ₂ ρ₂ f₂ v) = convOp μ₂ ρ₂ f₂ (convOp μ₁ ρ₁ f₁ v) := by
  let T := convCLM μ₁ hu₁ hs₁ hf₁ hfc₁
  have hT : ∀ g u, T (ρ₂ g u) = ρ₂ g (T u) := fun g u ↦
    (clm_comm_convOp μ₁ hs₁ (ρ₂ g) (hcomm g) hf₁ hfc₁ u).symm
  exact clm_comm_convOp μ₂ hs₂ T hT hf₂ hfc₂ v

private theorem convOp_comm_real_real {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W} (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {w₁ w₂ : RealPlace F₀} (hne : w₁ ≠ w₂) {f₁ f₂ : Matrix (Fin N) (Fin N) ℝ → ℝ}
    (hf₁ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ f₁ g.1))
    (hfc₁ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ f₁ g.1))
    (hf₂ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ f₂ g.1))
    (hfc₂ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ f₂ g.1)) (v : W) :
    convOp μR (ρReal ρ w₁) f₁ (convOp μR (ρReal ρ w₂) f₂ v) =
      convOp μR (ρReal ρ w₂) f₂ (convOp μR (ρReal ρ w₁) f₁ v) :=
  convOp_comm_of_comm μR μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w₁))
    (hsc.restrict (realFactorHom F₀ N w₂))
    (fun g h x ↦ by
      change ρ (realFactorHom F₀ N w₂ g) (ρ (realFactorHom F₀ N w₁ h) x) =
        ρ (realFactorHom F₀ N w₁ h) (ρ (realFactorHom F₀ N w₂ g) x)
      rw [← rep_mul_apply, ← rep_mul_apply, realFactorHom_comm_ne hne.symm])
    hf₁ hfc₁ hf₂ hfc₂ v

private theorem convOp_comm_cpx_cpx {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W} (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {w₁ w₂ : ComplexPlace F₀} (hne : w₁ ≠ w₂) {f₁ f₂ : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hf₁ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ f₁ g.1))
    (hfc₁ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ f₁ g.1))
    (hf₂ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ f₂ g.1))
    (hfc₂ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ f₂ g.1)) (v : W) :
    convOp μC (ρCpx ρ w₁) f₁ (convOp μC (ρCpx ρ w₂) f₂ v) =
      convOp μC (ρCpx ρ w₂) f₂ (convOp μC (ρCpx ρ w₁) f₁ v) :=
  convOp_comm_of_comm μC μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w₁))
    (hsc.restrict (cpxFactorHom F₀ N w₂))
    (fun g h x ↦ by
      change ρ (cpxFactorHom F₀ N w₂ g) (ρ (cpxFactorHom F₀ N w₁ h) x) =
        ρ (cpxFactorHom F₀ N w₁ h) (ρ (cpxFactorHom F₀ N w₂ g) x)
      rw [← rep_mul_apply, ← rep_mul_apply, cpxFactorHom_comm_ne hne.symm])
    hf₁ hfc₁ hf₂ hfc₂ v

section PrivateConvHelpers

variable {F₀ : Type} [Field F₀] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
  (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
  (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}

private theorem convOp_comm_real_cpx (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (w₁ : RealPlace F₀) (w₂ : ComplexPlace F₀)
    {f₁ : Matrix (Fin N) (Fin N) ℝ → ℝ} {f₂ : Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hf₁ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ f₁ g.1))
    (hfc₁ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ f₁ g.1))
    (hf₂ : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ f₂ g.1))
    (hfc₂ : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ f₂ g.1)) (v : W) :
    convOp μR (ρReal ρ w₁) f₁ (convOp μC (ρCpx ρ w₂) f₂ v) =
      convOp μC (ρCpx ρ w₂) f₂ (convOp μR (ρReal ρ w₁) f₁ v) :=
  convOp_comm_of_comm μR μC (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w₁))
    (hsc.restrict (cpxFactorHom F₀ N w₂))
    (fun g h x ↦ by
      change ρ (cpxFactorHom F₀ N w₂ g) (ρ (realFactorHom F₀ N w₁ h) x) =
        ρ (realFactorHom F₀ N w₁ h) (ρ (cpxFactorHom F₀ N w₂ g) x)
      rw [← rep_mul_apply, ← rep_mul_apply, realFactorHom_comm_cpx])
    hf₁ hfc₁ hf₂ hfc₂ v

private theorem convList_pull_real [DecidableEq (RealPlace F₀)] [DecidableEq (ComplexPlace F₀)]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1))
    (w : RealPlace F₀) :
    ∀ (ps : List (ProdPlace F₀)), ps.Nodup → Sum.inl w ∈ ps →
      ∀ v : W, convList μR μC ρ fR fC ps v =
        convOp μR (ρReal ρ w) (fR w) (convList μR μC ρ fR fC (ps.erase (Sum.inl w)) v) := by
  intro ps
  induction ps with
  | nil => intro _ h; simp at h
  | cons p ps ih =>
      intro hnd hmem v
      have hnd_ps : ps.Nodup := (List.nodup_cons.mp hnd).2
      by_cases hp : p = Sum.inl w
      · subst hp
        simp [convList]
      · have hw_ps : Sum.inl w ∈ ps := (List.mem_cons.mp hmem).resolve_left (Ne.symm hp)
        have herase : (p :: ps).erase (Sum.inl w) = p :: ps.erase (Sum.inl w) :=
          List.erase_cons_tail (by simpa [beq_iff_eq] using hp)
        rw [herase]
        cases p with
        | inl w' =>
            have hne : w' ≠ w := fun h ↦ hp (by rw [h])
            simp only [convList]
            rw [ih hnd_ps hw_ps v]
            exact convOp_comm_real_real μR hunit hsc hne (hfR w').1 (hfR w').2
              (hfR w).1 (hfR w).2 _
        | inr w' =>
            simp only [convList]
            rw [ih hnd_ps hw_ps v]
            exact (convOp_comm_real_cpx μR μC hunit hsc w w' (hfR w).1 (hfR w).2
              (hfC w').1 (hfC w').2 _).symm

private theorem convList_pull_cpx [DecidableEq (RealPlace F₀)] [DecidableEq (ComplexPlace F₀)]
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ}
    {fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ}
    (hfR : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1))
    (hfC : ∀ w, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1))
    (w : ComplexPlace F₀) :
    ∀ (ps : List (ProdPlace F₀)), ps.Nodup → Sum.inr w ∈ ps →
      ∀ v : W, convList μR μC ρ fR fC ps v =
        convOp μC (ρCpx ρ w) (fC w) (convList μR μC ρ fR fC (ps.erase (Sum.inr w)) v) := by
  intro ps
  induction ps with
  | nil => intro _ h; simp at h
  | cons p ps ih =>
      intro hnd hmem v
      have hnd_ps : ps.Nodup := (List.nodup_cons.mp hnd).2
      by_cases hp : p = Sum.inr w
      · subst hp
        simp [convList]
      · have hw_ps : Sum.inr w ∈ ps := (List.mem_cons.mp hmem).resolve_left (Ne.symm hp)
        have herase : (p :: ps).erase (Sum.inr w) = p :: ps.erase (Sum.inr w) :=
          List.erase_cons_tail (by simpa [beq_iff_eq] using hp)
        rw [herase]
        cases p with
        | inl w' =>
            simp only [convList]
            rw [ih hnd_ps hw_ps v]
            exact convOp_comm_real_cpx μR μC hunit hsc w' w (hfR w').1 (hfR w').2
              (hfC w).1 (hfC w).2 _
        | inr w' =>
            have hne : w' ≠ w := fun h ↦ hp (by rw [h])
            simp only [convList]
            rw [ih hnd_ps hw_ps v]
            exact convOp_comm_cpx_cpx μC hunit hsc hne (hfC w').1 (hfC w').2
              (hfC w).1 (hfC w).2 _

end PrivateConvHelpers

private theorem convList_congr_notMem_real {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W)
    (fR₁ fR₂ : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (w : RealPlace F₀) (heq : ∀ w' ≠ w, fR₁ w' = fR₂ w') :
    ∀ (ps : List (ProdPlace F₀)), Sum.inl w ∉ ps → ∀ v,
      convList μR μC ρ fR₁ fC ps v = convList μR μC ρ fR₂ fC ps v := by
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih =>
      intro hnot v
      have hne_p : p ≠ Sum.inl w := fun h ↦ hnot (h ▸ List.mem_cons_self)
      have hnot_ps : Sum.inl w ∉ ps := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      cases p with
      | inl w' =>
          have hne : w' ≠ w := fun h ↦ hne_p (by rw [h])
          simp only [convList, heq w' hne, ih hnot_ps v]
      | inr w' =>
          simp only [convList, ih hnot_ps v]

private theorem convList_congr_notMem_cpx {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC₁ fC₂ : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (w : ComplexPlace F₀) (heq : ∀ w' ≠ w, fC₁ w' = fC₂ w') :
    ∀ (ps : List (ProdPlace F₀)), Sum.inr w ∉ ps → ∀ v,
      convList μR μC ρ fR fC₁ ps v = convList μR μC ρ fR fC₂ ps v := by
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih =>
      intro hnot v
      have hne_p : p ≠ Sum.inr w := fun h ↦ hnot (h ▸ List.mem_cons_self)
      have hnot_ps : Sum.inr w ∉ ps := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      cases p with
      | inl w' =>
          simp only [convList, ih hnot_ps v]
      | inr w' =>
          have hne : w' ≠ w := fun h ↦ hne_p (by rw [h])
          simp only [convList, heq w' hne, ih hnot_ps v]

/-- Every product Gårding vector lies in every single-factor real Gårding subspace
(`\label{prop:br-pgm-moll}`). -/
theorem gardingProd_subset_real {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (w : RealPlace F₀) {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    v ∈ gardingSub μR (ρReal ρ w) := by
  classical
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
    (fun c _ _ h ↦ Submodule.smul_mem _ c h) hv
  rintro u ⟨fR, fC, z, hfR, hfC, rfl⟩
  rw [convList_pull_real μR μC hunit hsc (fun v ↦ ⟨(hfR v).1.continuous.comp continuous_subtype_val,
      (hfR v).2⟩) (fun v ↦ ⟨(hfC v).1.continuous.comp continuous_subtype_val, (hfC v).2⟩) w
      (allPlacesList F₀) (allPlacesList_nodup F₀) (mem_allPlacesList F₀ _) z]
  exact mem_garding_conv μR (ρReal ρ w) (hfR w).1 (hfR w).2 _

/-- Every product Gårding vector lies in every single-factor complex Gårding subspace
(`\label{prop:br-pgm-moll}`). -/
theorem gardingProd_subset_cpx {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (w : ComplexPlace F₀) {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    v ∈ gardingSub μC (ρCpx ρ w) := by
  classical
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ h1 h2 ↦ Submodule.add_mem _ h1 h2)
    (fun c _ _ h ↦ Submodule.smul_mem _ c h) hv
  rintro u ⟨fR, fC, z, hfR, hfC, rfl⟩
  rw [convList_pull_cpx μR μC hunit hsc (fun v ↦ ⟨(hfR v).1.continuous.comp continuous_subtype_val,
      (hfR v).2⟩) (fun v ↦ ⟨(hfC v).1.continuous.comp continuous_subtype_val, (hfC v).2⟩) w
      (allPlacesList F₀) (allPlacesList_nodup F₀) (mem_allPlacesList F₀ _) z]
  exact mem_garding_conv μC (ρCpx ρ w) (hfC w).1 (hfC w).2 _

/-- Every product Gårding vector is simultaneously `C¹` at all infinite places
(`\label{prop:br-pgm-moll}`). -/
theorem gardingProd_isDiffProd {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    IsDiffProd ρ v :=
  ⟨fun w ↦ garding_isDiffVec μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w))
      (gardingProd_subset_real μR μC hunit hsc w hv),
   fun w ↦ garding_isDiffVec μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w))
      (gardingProd_subset_cpx μR μC hunit hsc w hv)⟩

/-- `mollProd μR μC ρ r v` lies in `gardingProdSub μR μC ρ` for `0 < r`
(`\label{prop:br-pgm-moll}`). -/
theorem mem_gardingProd_moll {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) {r : ℝ} (hr : 0 < r) (v : W) :
    mollProd μR μC ρ r v ∈ gardingProdSub μR μC ρ :=
  Submodule.subset_span ⟨fun _ ↦ bumpMat μR r, fun _ ↦ bumpMat μC r, v,
    fun _ ↦ ⟨contDiff_bumpMat μR r, compact_bumpMat μR hr⟩,
    fun _ ↦ ⟨contDiff_bumpMat μC r, compact_bumpMat μC hr⟩, rfl⟩

private theorem convList_lieDeriv_real {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [DecidableEq (RealPlace F₀)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (hfR : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fR v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1))
    (hfC : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fC v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1))
    (w : RealPlace F₀) (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Y.trace = 0) (z : W) :
    lieDeriv (ρReal ρ w) Y hY (convList μR μC ρ fR fC (allPlacesList F₀) z) =
      convList μR μC ρ (Function.update fR w (leftDiff Y (fR w))) fC (allPlacesList F₀) z := by
  classical
  let fR' := Function.update fR w (leftDiff Y (fR w))
  have hfR_c : ∀ v, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1) :=
    fun v ↦ ⟨(hfR v).1.continuous.comp continuous_subtype_val, (hfR v).2⟩
  have hfR'_c : ∀ v, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR' v g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR' v g.1) := fun v ↦ by
    by_cases h : v = w
    · subst h; dsimp only [fR']; rw [Function.update_self]
      exact ⟨(contDiff_leftDiff Y (hfR v).1).continuous.comp continuous_subtype_val,
        compact_leftDiff Y hY (hfR v).1 (hfR v).2⟩
    · dsimp only [fR']; rw [Function.update_of_ne h]; exact hfR_c v
  have hfC_c : ∀ v, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1) :=
    fun v ↦ ⟨(hfC v).1.continuous.comp continuous_subtype_val, (hfC v).2⟩
  rw [convList_pull_real μR μC hunit hsc hfR_c hfC_c w _ (allPlacesList_nodup F₀)
      (mem_allPlacesList F₀ _) z,
    convList_pull_real μR μC hunit hsc hfR'_c hfC_c w _ (allPlacesList_nodup F₀)
      (mem_allPlacesList F₀ _) z]
  have hder : HasLieDeriv (ρReal ρ w) Y hY
      (convOp μR (ρReal ρ w) (fR w)
        (convList μR μC ρ fR fC ((allPlacesList F₀).erase (Sum.inl w)) z))
      (convOp μR (ρReal ρ w) (leftDiff Y (fR w))
        (convList μR μC ρ fR fC ((allPlacesList F₀).erase (Sum.inl w)) z)) :=
    convOp_deriv μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w))
      Y hY (hfR w).1 (hfR w).2 _
  rw [hder.eq_lieDeriv]
  have hupd : fR' w = leftDiff Y (fR w) := Function.update_self w _ fR
  rw [hupd]
  congr 1
  exact convList_congr_notMem_real μR μC ρ fR fR' fC w
    (fun w' hne ↦ (Function.update_of_ne hne _ fR).symm) _
    (notMem_erase_of_nodup (allPlacesList_nodup F₀) _) z

private theorem convList_lieDeriv_cpx {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [DecidableEq (ComplexPlace F₀)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (hfR : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fR v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1))
    (hfC : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (fC v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1))
    (w : ComplexPlace F₀) (Y : Matrix (Fin N) (Fin N) ℂ) (hY : Y.trace = 0) (z : W) :
    lieDeriv (ρCpx ρ w) Y hY (convList μR μC ρ fR fC (allPlacesList F₀) z) =
      convList μR μC ρ fR (Function.update fC w (leftDiff Y (fC w))) (allPlacesList F₀) z := by
  classical
  let fC' := Function.update fC w (leftDiff Y (fC w))
  have hfR_c : ∀ v, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1) :=
    fun v ↦ ⟨(hfR v).1.continuous.comp continuous_subtype_val, (hfR v).2⟩
  have hfC_c : ∀ v, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1) :=
    fun v ↦ ⟨(hfC v).1.continuous.comp continuous_subtype_val, (hfC v).2⟩
  have hfC'_c : ∀ v, Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC' v g.1) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC' v g.1) := fun v ↦ by
    by_cases h : v = w
    · subst h; dsimp only [fC']; rw [Function.update_self]
      exact ⟨(contDiff_leftDiff Y (hfC v).1).continuous.comp continuous_subtype_val,
        compact_leftDiff Y hY (hfC v).1 (hfC v).2⟩
    · dsimp only [fC']; rw [Function.update_of_ne h]; exact hfC_c v
  rw [convList_pull_cpx μR μC hunit hsc hfR_c hfC_c w _ (allPlacesList_nodup F₀)
      (mem_allPlacesList F₀ _) z,
    convList_pull_cpx μR μC hunit hsc hfR_c hfC'_c w _ (allPlacesList_nodup F₀)
      (mem_allPlacesList F₀ _) z]
  have hder : HasLieDeriv (ρCpx ρ w) Y hY
      (convOp μC (ρCpx ρ w) (fC w)
        (convList μR μC ρ fR fC ((allPlacesList F₀).erase (Sum.inr w)) z))
      (convOp μC (ρCpx ρ w) (leftDiff Y (fC w))
        (convList μR μC ρ fR fC ((allPlacesList F₀).erase (Sum.inr w)) z)) :=
    convOp_deriv μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w))
      Y hY (hfC w).1 (hfC w).2 _
  rw [hder.eq_lieDeriv]
  have hupd : fC' w = leftDiff Y (fC w) := Function.update_self w _ fC
  rw [hupd]
  congr 1
  exact convList_congr_notMem_cpx μR μC ρ fR fC fC' w
    (fun w' hne ↦ (Function.update_of_ne hne _ fC).symm) _
    (notMem_erase_of_nodup (allPlacesList_nodup F₀) _) z

/-- `gardingProdSub` is closed under real-place Lie derivatives (`\label{prop:br-pgm-moll}`). -/
theorem gardingProd_lieDeriv_real {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (w : RealPlace F₀) (Y : Matrix (Fin N) (Fin N) ℝ) (hY : Y.trace = 0)
    {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    lieDeriv (ρReal ρ w) Y hY v ∈ gardingProdSub μR μC ρ := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro u ⟨fR, fC, z, hfR, hfC, rfl⟩
    rw [convList_lieDeriv_real μR μC hunit hsc fR fC hfR hfC w Y hY z]
    refine Submodule.subset_span ⟨Function.update fR w (leftDiff Y (fR w)), fC, z, fun v ↦ ?_,
      hfC, rfl⟩
    by_cases h : v = w
    · subst h; rw [Function.update_self]
      exact ⟨contDiff_leftDiff Y (hfR v).1, compact_leftDiff Y hY (hfR v).1 (hfR v).2⟩
    · rw [Function.update_of_ne h]; exact hfR v
  · rw [(hasLieDeriv_zero (ρReal ρ w) Y hY).eq_lieDeriv]; exact Submodule.zero_mem _
  · intro x y hx hy ihx ihy
    rw [(hasLieDeriv_add (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).1 w) Y hY)
      (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hy).1 w) Y hY)).eq_lieDeriv]
    exact Submodule.add_mem _ ihx ihy
  · intro c x hx ihx
    rw [(hasLieDeriv_smul c (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).1 w)
      Y hY)).eq_lieDeriv]
    exact Submodule.smul_mem _ c ihx

/-- `gardingProdSub` is closed under complex-place Lie derivatives (`\label{prop:br-pgm-moll}`). -/
theorem gardingProd_lieDeriv_cpx {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (w : ComplexPlace F₀) (Y : Matrix (Fin N) (Fin N) ℂ) (hY : Y.trace = 0)
    {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    lieDeriv (ρCpx ρ w) Y hY v ∈ gardingProdSub μR μC ρ := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro u ⟨fR, fC, z, hfR, hfC, rfl⟩
    rw [convList_lieDeriv_cpx μR μC hunit hsc fR fC hfR hfC w Y hY z]
    refine Submodule.subset_span ⟨fR, Function.update fC w (leftDiff Y (fC w)), z, hfR,
      fun v ↦ ?_, rfl⟩
    by_cases h : v = w
    · subst h; rw [Function.update_self]
      exact ⟨contDiff_leftDiff Y (hfC v).1, compact_leftDiff Y hY (hfC v).1 (hfC v).2⟩
    · rw [Function.update_of_ne h]; exact hfC v
  · rw [(hasLieDeriv_zero (ρCpx ρ w) Y hY).eq_lieDeriv]; exact Submodule.zero_mem _
  · intro x y hx hy ihx ihy
    rw [(hasLieDeriv_add (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).2 w) Y hY)
      (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hy).2 w) Y hY)).eq_lieDeriv]
    exact Submodule.add_mem _ ihx ihy
  · intro c x hx ihx
    rw [(hasLieDeriv_smul c (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).2 w)
      Y hY)).eq_lieDeriv]
    exact Submodule.smul_mem _ c ihx

/-- `gardingProdSub` is closed under `lieDerivSym` (`\label{prop:br-pgm-moll}`). -/
theorem gardingProd_lieDerivSym {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (α : ProdSymIdx F₀ N) {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    lieDerivSym ρ α v ∈ gardingProdSub μR μC ρ := by
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · exact gardingProd_lieDeriv_real μR μC hunit hsc w (symBasis ℝ N a).val (symBasis ℝ N a).tr hv
  · exact gardingProd_lieDeriv_cpx μR μC hunit hsc w (symBasis ℂ N a).val (symBasis ℂ N a).tr hv

/-- Commutation of distinct-place `lieDerivSym` operators on `gardingProdSub`
(`\label{prop:br-pgm-moll}`). -/
theorem gardingProd_comm_diff_place {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {α₁ α₂ : ProdSymIdx F₀ N}
    (hne : (α₁.map Prod.fst Prod.fst) ≠ (α₂.map Prod.fst Prod.fst))
    {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    lieDerivSym ρ α₁ (lieDerivSym ρ α₂ v) = lieDerivSym ρ α₂ (lieDerivSym ρ α₁ v) := by
  classical
  have hlin_add : ∀ α {x y : W}, x ∈ gardingProdSub μR μC ρ → y ∈ gardingProdSub μR μC ρ →
      lieDerivSym ρ α (x + y) = lieDerivSym ρ α x + lieDerivSym ρ α y := fun α _ _ hx hy ↦ by
    rcases α with ⟨w, a⟩ | ⟨w, a⟩
    · exact (hasLieDeriv_add
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).1 w)
          (symBasis ℝ N a).val (symBasis ℝ N a).tr)
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hy).1 w)
          (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv
    · exact (hasLieDeriv_add
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).2 w)
          (symBasis ℂ N a).val (symBasis ℂ N a).tr)
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hy).2 w)
          (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv
  have hlin_smul : ∀ α (c : ℝ) {x : W}, x ∈ gardingProdSub μR μC ρ →
      lieDerivSym ρ α (c • x) = c • lieDerivSym ρ α x := fun α c _ hx ↦ by
    rcases α with ⟨w, a⟩ | ⟨w, a⟩
    · exact (hasLieDeriv_smul c
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).1 w)
          (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv
    · exact (hasLieDeriv_smul c
        (isDiffVec_hasDeriv ((gardingProd_isDiffProd μR μC hunit hsc hx).2 w)
          (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv
  have hzero : ∀ α, lieDerivSym ρ α 0 = 0 := fun α ↦ by
    rcases α with ⟨w, a⟩ | ⟨w, a⟩
    · exact (hasLieDeriv_zero (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr).eq_lieDeriv
    · exact (hasLieDeriv_zero (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr).eq_lieDeriv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro u ⟨fR, fC, z, hfR, hfC, rfl⟩
    have hupdR : ∀ (w : RealPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℝ N))) (v : RealPlace F₀),
        ContDiff ℝ (⊤ : ℕ∞) (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v) ∧
        HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
          Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) v g.1) := fun w a v ↦ by
      by_cases h : v = w
      · subst h; rw [Function.update_self]
        exact ⟨contDiff_leftDiff _ (hfR v).1, compact_leftDiff _ (symBasis ℝ N a).tr
          (hfR v).1 (hfR v).2⟩
      · rw [Function.update_of_ne h]; exact hfR v
    have hupdC : ∀ (w : ComplexPlace F₀) (a : Fin (Module.finrank ℝ (SymLie ℂ N)))
        (v : ComplexPlace F₀),
        ContDiff ℝ (⊤ : ℕ∞) (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v) ∧
        HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
          Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) v g.1) := fun w a v ↦ by
      by_cases h : v = w
      · subst h; rw [Function.update_self]
        exact ⟨contDiff_leftDiff _ (hfC v).1, compact_leftDiff _ (symBasis ℂ N a).tr
          (hfC v).1 (hfC v).2⟩
      · rw [Function.update_of_ne h]; exact hfC v
    rcases α₁ with ⟨w₁, a₁⟩ | ⟨w₁, a₁⟩ <;> rcases α₂ with ⟨w₂, a₂⟩ | ⟨w₂, a₂⟩
    · have hw : w₁ ≠ w₂ := fun h ↦ hne (by simp [h])
      simp only [lieDerivSym_inl]
      rw [convList_lieDeriv_real μR μC hunit hsc fR fC hfR hfC w₂ _ _ z,
        convList_lieDeriv_real μR μC hunit hsc fR fC hfR hfC w₁ _ _ z,
        convList_lieDeriv_real μR μC hunit hsc _ fC (hupdR w₂ a₂) hfC w₁ _ _ z,
        convList_lieDeriv_real μR μC hunit hsc _ fC (hupdR w₁ a₁) hfC w₂ _ _ z]
      have hcomm_upd :
          Function.update (Function.update fR w₂ (leftDiff (symBasis ℝ N a₂).val (fR w₂))) w₁
            (leftDiff (symBasis ℝ N a₁).val
              (Function.update fR w₂ (leftDiff (symBasis ℝ N a₂).val (fR w₂)) w₁)) =
          Function.update (Function.update fR w₁ (leftDiff (symBasis ℝ N a₁).val (fR w₁))) w₂
            (leftDiff (symBasis ℝ N a₂).val
              (Function.update fR w₁ (leftDiff (symBasis ℝ N a₁).val (fR w₁)) w₂)) := by
        rw [Function.update_of_ne hw, Function.update_of_ne hw.symm, Function.update_comm hw.symm]
      rw [hcomm_upd]
    · simp only [lieDerivSym_inl, lieDerivSym_inr]
      rw [convList_lieDeriv_cpx μR μC hunit hsc fR fC hfR hfC w₂ _ _ z,
        convList_lieDeriv_real μR μC hunit hsc fR fC hfR hfC w₁ _ _ z,
        convList_lieDeriv_real μR μC hunit hsc fR _ hfR (hupdC w₂ a₂) w₁ _ _ z,
        convList_lieDeriv_cpx μR μC hunit hsc _ fC (hupdR w₁ a₁) hfC w₂ _ _ z]
    · simp only [lieDerivSym_inl, lieDerivSym_inr]
      rw [convList_lieDeriv_real μR μC hunit hsc fR fC hfR hfC w₂ _ _ z,
        convList_lieDeriv_cpx μR μC hunit hsc fR fC hfR hfC w₁ _ _ z,
        convList_lieDeriv_cpx μR μC hunit hsc _ fC (hupdR w₂ a₂) hfC w₁ _ _ z,
        convList_lieDeriv_real μR μC hunit hsc fR _ hfR (hupdC w₁ a₁) w₂ _ _ z]
    · have hw : w₁ ≠ w₂ := fun h ↦ hne (by simp [h])
      simp only [lieDerivSym_inr]
      rw [convList_lieDeriv_cpx μR μC hunit hsc fR fC hfR hfC w₂ _ _ z,
        convList_lieDeriv_cpx μR μC hunit hsc fR fC hfR hfC w₁ _ _ z,
        convList_lieDeriv_cpx μR μC hunit hsc fR _ hfR (hupdC w₂ a₂) w₁ _ _ z,
        convList_lieDeriv_cpx μR μC hunit hsc fR _ hfR (hupdC w₁ a₁) w₂ _ _ z]
      have hcomm_upd :
          Function.update (Function.update fC w₂ (leftDiff (symBasis ℂ N a₂).val (fC w₂))) w₁
            (leftDiff (symBasis ℂ N a₁).val
              (Function.update fC w₂ (leftDiff (symBasis ℂ N a₂).val (fC w₂)) w₁)) =
          Function.update (Function.update fC w₁ (leftDiff (symBasis ℂ N a₁).val (fC w₁))) w₂
            (leftDiff (symBasis ℂ N a₂).val
              (Function.update fC w₁ (leftDiff (symBasis ℂ N a₁).val (fC w₁)) w₂)) := by
        rw [Function.update_of_ne hw, Function.update_of_ne hw.symm, Function.update_comm hw.symm]
      rw [hcomm_upd]
  · simp only [hzero]
  · intro x y hx hy ihx ihy
    rw [hlin_add α₂ hx hy, hlin_add α₁ hx hy,
      hlin_add α₁ (gardingProd_lieDerivSym μR μC hunit hsc α₂ hx)
        (gardingProd_lieDerivSym μR μC hunit hsc α₂ hy),
      hlin_add α₂ (gardingProd_lieDerivSym μR μC hunit hsc α₁ hx)
        (gardingProd_lieDerivSym μR μC hunit hsc α₁ hy), ihx, ihy]
  · intro c x hx ihx
    rw [hlin_smul α₂ c hx, hlin_smul α₁ c hx,
      hlin_smul α₁ c (gardingProd_lieDerivSym μR μC hunit hsc α₂ hx),
      hlin_smul α₂ c (gardingProd_lieDerivSym μR μC hunit hsc α₁ hx), ihx]

private lemma continuous_bumpMat_coe {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) (r : ℝ) :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
  (contDiff_bumpMat μ r).continuous.comp continuous_subtype_val

/-- Linearity and contraction bound for iterated Frobenius mollifiers
(`\label{prop:br-pgm-moll}`). -/
theorem mollList_linear_norm {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) :
    ∀ (ps : List (ProdPlace F₀)),
      (∀ u v, convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (u + v) =
        convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps u +
          convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) ∧
      (∀ (c : ℝ) (v : W),
        convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (c • v) =
        c • convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) ∧
      (∀ v, ‖convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v‖ ≤ ‖v‖) := by
  intro ps
  induction ps with
  | nil => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ le_rfl⟩
  | cons p ps ih =>
      cases p with
      | inl w =>
          refine ⟨fun u v ↦ ?_, fun c v ↦ ?_, fun v ↦ ?_⟩
          · simp only [convList, ih.1 u v]
            exact convOp_add μR (hsc.restrict (realFactorHom F₀ N w))
              (continuous_bumpMat_coe μR r) (compact_bumpMat μR hr) _ _
          · simp only [convList, ih.2.1 c v]
            exact convOp_smul μR (ρReal ρ w) _ c _
          · simp only [convList]
            exact (mollOp_norm_le μR (hunit.restrict _) hr _).trans (ih.2.2 v)
      | inr w =>
          refine ⟨fun u v ↦ ?_, fun c v ↦ ?_, fun v ↦ ?_⟩
          · simp only [convList, ih.1 u v]
            exact convOp_add μC (hsc.restrict (cpxFactorHom F₀ N w))
              (continuous_bumpMat_coe μC r) (compact_bumpMat μC hr) _ _
          · simp only [convList, ih.2.1 c v]
            exact convOp_smul μC (ρCpx ρ w) _ c _
          · simp only [convList]
            exact (mollOp_norm_le μC (hunit.restrict _) hr _).trans (ih.2.2 v)

private theorem mollList_comm_mollOp_real {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) (w : RealPlace F₀) :
    ∀ (ps : List (ProdPlace F₀)), Sum.inl w ∉ ps → ∀ v,
      convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps
          (mollOp μR (ρReal ρ w) r v) =
        mollOp μR (ρReal ρ w) r
          (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) := by
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih =>
      intro hnot v
      have hp : p ≠ Sum.inl w := fun h ↦ hnot (h ▸ List.mem_cons_self)
      have hps : Sum.inl w ∉ ps := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      cases p with
      | inl w' =>
          have hne : w' ≠ w := fun h ↦ hp (by rw [h])
          simp only [convList]
          rw [ih hps v, mollOp_def, mollOp_def]
          exact convOp_comm_real_real μR hunit hsc hne (continuous_bumpMat_coe μR r)
            (compact_bumpMat μR hr) (continuous_bumpMat_coe μR r) (compact_bumpMat μR hr) _
      | inr w' =>
          simp only [convList]
          rw [ih hps v, mollOp_def, mollOp_def]
          exact (convOp_comm_real_cpx μR μC hunit hsc w w' (continuous_bumpMat_coe μR r)
            (compact_bumpMat μR hr) (continuous_bumpMat_coe μC r) (compact_bumpMat μC hr) _).symm

private theorem mollList_comm_mollOp_cpx {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) (w : ComplexPlace F₀) :
    ∀ (ps : List (ProdPlace F₀)), Sum.inr w ∉ ps → ∀ v,
      convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps
          (mollOp μC (ρCpx ρ w) r v) =
        mollOp μC (ρCpx ρ w) r
          (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) := by
  intro ps
  induction ps with
  | nil => intro _ _; rfl
  | cons p ps ih =>
      intro hnot v
      have hp : p ≠ Sum.inr w := fun h ↦ hnot (h ▸ List.mem_cons_self)
      have hps : Sum.inr w ∉ ps := fun h ↦ hnot (List.mem_cons_of_mem _ h)
      cases p with
      | inl w' =>
          simp only [convList]
          rw [ih hps v, mollOp_def, mollOp_def]
          exact convOp_comm_real_cpx μR μC hunit hsc w' w (continuous_bumpMat_coe μR r)
            (compact_bumpMat μR hr) (continuous_bumpMat_coe μC r) (compact_bumpMat μC hr) _
      | inr w' =>
          have hne : w' ≠ w := fun h ↦ hp (by rw [h])
          simp only [convList]
          rw [ih hps v, mollOp_def, mollOp_def]
          exact convOp_comm_cpx_cpx μC hunit hsc hne (continuous_bumpMat_coe μC r)
            (compact_bumpMat μC hr) (continuous_bumpMat_coe μC r) (compact_bumpMat μC hr) _

/-- Self-adjointness of iterated Frobenius mollifiers (`\label{prop:br-pgm-moll}`). -/
theorem mollList_adj {F₀ : Type} [Field F₀] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r) :
    ∀ (ps : List (ProdPlace F₀)), ps.Nodup → ∀ u v : W,
      inner ℝ (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps u) v =
        inner ℝ u (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) := by
  intro ps
  induction ps with
  | nil => intro _ _ _; rfl
  | cons p ps ih =>
      intro hnd u v
      have hnot : p ∉ ps := (List.nodup_cons.mp hnd).1
      have hnd_ps : ps.Nodup := (List.nodup_cons.mp hnd).2
      cases p with
      | inl w =>
          simp only [convList]
          rw [← mollOp_def]
          have hadj := mollOp_adj hN μR (hunit.restrict (realFactorHom F₀ N w))
            (hsc.restrict (realFactorHom F₀ N w)) hr
            (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps u) v
          change inner ℝ (mollOp μR (ρ.restrict (realFactorHom F₀ N w)) r _) v = _
          rw [hadj]
          change inner ℝ _ (mollOp μR (ρReal ρ w) r v) = _
          rw [ih hnd_ps, mollList_comm_mollOp_real μR μC hunit hsc hr w ps hnot v, mollOp_def]
      | inr w =>
          simp only [convList]
          rw [← mollOp_def]
          have hadj := mollOp_adj hN μC (hunit.restrict (cpxFactorHom F₀ N w))
            (hsc.restrict (cpxFactorHom F₀ N w)) hr
            (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps u) v
          change inner ℝ (mollOp μC (ρ.restrict (cpxFactorHom F₀ N w)) r _) v = _
          rw [hadj]
          change inner ℝ _ (mollOp μC (ρCpx ρ w) r v) = _
          rw [ih hnd_ps, mollList_comm_mollOp_cpx μR μC hunit hsc hr w ps hnot v, mollOp_def]

/-- Strong approximate-identity convergence of iterated Frobenius mollifiers
(`\label{prop:br-pgm-moll}`). -/
theorem mollList_tendsto {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) :
    ∀ (ps : List (ProdPlace F₀)) (F : ℝ → W) (v : W),
      Tendsto F (𝓝[>] 0) (𝓝 v) →
      Tendsto (fun r : ℝ ↦
          convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r))
        (𝓝[>] 0) (𝓝 v) := by
  intro ps
  induction ps with
  | nil => intro F v hF; exact hF
  | cons p ps ih =>
      intro F v hF
      have hsub := ih F v hF
      rw [tendsto_iff_norm_sub_tendsto_zero] at hsub ⊢
      cases p with
      | inl w =>
          have hv : Tendsto (fun r : ℝ ↦ ‖mollOp μR (ρReal ρ w) r v - v‖) (𝓝[>] 0) (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp
              (mollOp_tendsto μR (ρ := ρReal ρ w) (hsc.restrict (realFactorHom F₀ N w)) v)
          refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
            (by simpa using hsub.add hv)
          filter_upwards [self_mem_nhdsWithin] with r hr
          simp only [convList, ← mollOp_def]
          have hlin : mollOp μR (ρReal ρ w) r
                (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r)) - v =
              mollOp μR (ρReal ρ w) r
                (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v) +
                (mollOp μR (ρReal ρ w) r v - v) := by
            have ha := convOp_add μR (ρ := ρReal ρ w) (hsc.restrict (realFactorHom F₀ N w))
              (continuous_bumpMat_coe μR r) (compact_bumpMat μR hr)
              (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v) v
            rw [sub_add_cancel] at ha
            rw [mollOp_def, mollOp_def, mollOp_def, ha]; abel
          rw [hlin]
          have hnm : ‖mollOp μR (ρReal ρ w) r
                (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v)‖ ≤
              ‖convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v‖ :=
            mollOp_norm_le μR (hunit.restrict (realFactorHom F₀ N w).toMonoidHom) hr _
          have htri := norm_add_le
            (mollOp μR (ρReal ρ w) r
              (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v))
            (mollOp μR (ρReal ρ w) r v - v)
          exact htri.trans (by linarith)
      | inr w =>
          have hv : Tendsto (fun r : ℝ ↦ ‖mollOp μC (ρCpx ρ w) r v - v‖) (𝓝[>] 0) (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp
              (mollOp_tendsto μC (ρ := ρCpx ρ w) (hsc.restrict (cpxFactorHom F₀ N w)) v)
          refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
            (by simpa using hsub.add hv)
          filter_upwards [self_mem_nhdsWithin] with r hr
          simp only [convList, ← mollOp_def]
          have hlin : mollOp μC (ρCpx ρ w) r
                (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r)) - v =
              mollOp μC (ρCpx ρ w) r
                (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v) +
                (mollOp μC (ρCpx ρ w) r v - v) := by
            have ha := convOp_add μC (ρ := ρCpx ρ w) (hsc.restrict (cpxFactorHom F₀ N w))
              (continuous_bumpMat_coe μC r) (compact_bumpMat μC hr)
              (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v) v
            rw [sub_add_cancel] at ha
            rw [mollOp_def, mollOp_def, mollOp_def, ha]; abel
          rw [hlin]
          have hnm : ‖mollOp μC (ρCpx ρ w) r
                (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v)‖ ≤
              ‖convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v‖ :=
            mollOp_norm_le μC (hunit.restrict (cpxFactorHom F₀ N w).toMonoidHom) hr _
          have htri := norm_add_le
            (mollOp μC (ρCpx ρ w) r
              (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (F r) - v))
            (mollOp μC (ρCpx ρ w) r v - v)
          exact htri.trans (by linarith)

/-- Unitary `K_∞`-commutation of iterated Frobenius mollifiers (`\label{prop:br-pgm-moll}`). -/
theorem mollList_comm_arch_unit {F₀ : Type} [Field F₀] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (k : ArchProd F₀ N) (hk : IsUnitaryArch k) :
    ∀ (ps : List (ProdPlace F₀)) (v : W),
      ρ k (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) =
        convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (ρ k v) := by
  intro ps
  induction ps with
  | nil => intro _; rfl
  | cons p ps ih =>
      intro v
      let u := convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v
      cases p with
      | inl w =>
          change ρ k (mollOp μR (ρReal ρ w) r u) =
            mollOp μR (ρReal ρ w) r
              (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (ρ k v))
          obtain ⟨k', hk_split, hk'_comm⟩ := split_real_factor w k
          have h2 : ρ (realFactorHom F₀ N w (k.1 w)) (mollOp μR (ρReal ρ w) r u) =
              mollOp μR (ρReal ρ w) r (ρ (realFactorHom F₀ N w (k.1 w)) u) :=
            mollOp_comm_unit hN μR (hsc.restrict (realFactorHom F₀ N w)) hr (k.1 w) (hk.1 w) u
          have h1 : ρ k' (mollOp μR (ρReal ρ w) r (ρ (realFactorHom F₀ N w (k.1 w)) u)) =
              mollOp μR (ρReal ρ w) r (ρ k' (ρ (realFactorHom F₀ N w (k.1 w)) u)) := by
            refine clm_comm_convOp μR (hsc.restrict (realFactorHom F₀ N w)) (ρ k')
              (fun g x ↦ ?_) (continuous_bumpMat_coe μR r) (compact_bumpMat μR hr) _
            change ρ k' (ρ (realFactorHom F₀ N w g) x) = ρ (realFactorHom F₀ N w g) (ρ k' x)
            rw [← rep_mul_apply, ← rep_mul_apply, hk'_comm g]
          have hact : ∀ x, ρ k x = ρ k' (ρ (realFactorHom F₀ N w (k.1 w)) x) := fun x ↦ by
            conv_lhs => rw [hk_split]
            exact rep_mul_apply ρ k' _ x
          rw [hact, h2, h1, ← hact, ih v]
      | inr w =>
          change ρ k (mollOp μC (ρCpx ρ w) r u) =
            mollOp μC (ρCpx ρ w) r
              (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (ρ k v))
          obtain ⟨k', hk_split, hk'_comm⟩ := split_cpx_factor w k
          have h2 : ρ (cpxFactorHom F₀ N w (k.2 w)) (mollOp μC (ρCpx ρ w) r u) =
              mollOp μC (ρCpx ρ w) r (ρ (cpxFactorHom F₀ N w (k.2 w)) u) :=
            mollOp_comm_unit hN μC (hsc.restrict (cpxFactorHom F₀ N w)) hr (k.2 w) (hk.2 w) u
          have h1 : ρ k' (mollOp μC (ρCpx ρ w) r (ρ (cpxFactorHom F₀ N w (k.2 w)) u)) =
              mollOp μC (ρCpx ρ w) r (ρ k' (ρ (cpxFactorHom F₀ N w (k.2 w)) u)) := by
            refine clm_comm_convOp μC (hsc.restrict (cpxFactorHom F₀ N w)) (ρ k')
              (fun g x ↦ ?_) (continuous_bumpMat_coe μC r) (compact_bumpMat μC hr) _
            change ρ k' (ρ (cpxFactorHom F₀ N w g) x) = ρ (cpxFactorHom F₀ N w g) (ρ k' x)
            rw [← rep_mul_apply, ← rep_mul_apply, hk'_comm g]
          have hact : ∀ x, ρ k x = ρ k' (ρ (cpxFactorHom F₀ N w (k.2 w)) x) := fun x ↦ by
            conv_lhs => rw [hk_split]
            exact rep_mul_apply ρ k' _ x
          rw [hact, h2, h1, ← hact, ih v]

section PrivateMollComm

variable {F₀ : Type} [Field F₀] {N : ℕ}
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
  [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
  [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
  (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
  (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}

private theorem mollList_comm_clm (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (T : W →L[ℝ] W) :
    ∀ (ps : List (ProdPlace F₀)),
      (∀ w, Sum.inl w ∈ ps → ∀ h x, T (ρReal ρ w h x) = ρReal ρ w h (T x)) →
      (∀ w, Sum.inr w ∈ ps → ∀ h x, T (ρCpx ρ w h x) = ρCpx ρ w h (T x)) →
      ∀ v : W,
        convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (T v) =
          T (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) := by
  intro ps
  induction ps with
  | nil => intro _ _ _; rfl
  | cons p ps ih =>
      intro hR hC v
      have ih' := ih (fun w hw ↦ hR w (List.mem_cons_of_mem _ hw))
        (fun w hw ↦ hC w (List.mem_cons_of_mem _ hw)) v
      cases p with
      | inl w' =>
          simp only [convList, ih']
          exact (clm_comm_convOp μR (hsc.restrict (realFactorHom F₀ N w')) T
            (hR w' List.mem_cons_self) (continuous_bumpMat_coe μR r) (compact_bumpMat μR hr) _).symm
      | inr w' =>
          simp only [convList, ih']
          exact (clm_comm_convOp μC (hsc.restrict (cpxFactorHom F₀ N w')) T
            (hC w' List.mem_cons_self) (continuous_bumpMat_coe μC r) (compact_bumpMat μC hr) _).symm

private theorem mollList_comm_real_notMem (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (w : RealPlace F₀) (ps : List (ProdPlace F₀)) (hnot : Sum.inl w ∉ ps)
    (g : Matrix.SpecialLinearGroup (Fin N) ℝ) (v : W) :
    convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (ρReal ρ w g v) =
      ρReal ρ w g (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) :=
  mollList_comm_clm μR μC hsc hr (ρReal ρ w g) ps
    (fun w' hw' h x ↦ by
      have hne : w' ≠ w := fun heq ↦ hnot (heq ▸ hw')
      change ρ (realFactorHom F₀ N w g) (ρ (realFactorHom F₀ N w' h) x) =
        ρ (realFactorHom F₀ N w' h) (ρ (realFactorHom F₀ N w g) x)
      rw [← rep_mul_apply, ← rep_mul_apply, realFactorHom_comm_ne hne.symm])
    (fun w' _ h x ↦ by
      change ρ (realFactorHom F₀ N w g) (ρ (cpxFactorHom F₀ N w' h) x) =
        ρ (cpxFactorHom F₀ N w' h) (ρ (realFactorHom F₀ N w g) x)
      rw [← rep_mul_apply, ← rep_mul_apply, realFactorHom_comm_cpx]) v

private theorem mollList_comm_cpx_notMem (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (w : ComplexPlace F₀) (ps : List (ProdPlace F₀)) (hnot : Sum.inr w ∉ ps)
    (g : Matrix.SpecialLinearGroup (Fin N) ℂ) (v : W) :
    convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps (ρCpx ρ w g v) =
      ρCpx ρ w g (convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps v) :=
  mollList_comm_clm μR μC hsc hr (ρCpx ρ w g) ps
    (fun w' _ h x ↦ by
      change ρ (cpxFactorHom F₀ N w g) (ρ (realFactorHom F₀ N w' h) x) =
        ρ (realFactorHom F₀ N w' h) (ρ (cpxFactorHom F₀ N w g) x)
      rw [← rep_mul_apply, ← rep_mul_apply, realFactorHom_comm_cpx])
    (fun w' hw' h x ↦ by
      have hne : w' ≠ w := fun heq ↦ hnot (heq ▸ hw')
      change ρ (cpxFactorHom F₀ N w g) (ρ (cpxFactorHom F₀ N w' h) x) =
        ρ (cpxFactorHom F₀ N w' h) (ρ (cpxFactorHom F₀ N w g) x)
      rw [← rep_mul_apply, ← rep_mul_apply, cpxFactorHom_comm_ne hne.symm]) v

end PrivateMollComm

/-- Continuous linear operator realization of the iterated Frobenius mollifier
(`\label{def:br-pgm-moll}`). -/
@[expose]
def mollListCLM {F₀ : Type} [Field F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    (ps : List (ProdPlace F₀)) : W →L[ℝ] W :=
  let h := mollList_linear_norm μR μC hunit hsc hr ps
  LinearMap.mkContinuous
    { toFun := convList μR μC ρ (fun _ ↦ bumpMat μR r) (fun _ ↦ bumpMat μC r) ps
      map_add' := h.1
      map_smul' := h.2.1 }
    1 (fun v ↦ by rw [one_mul]; exact h.2.2 v)

/-- Derivative convergence `X_α (mollProd r v) → X_α v` for every `IsDiffProd` vector `v`
(`\label{prop:br-pgm-moll}`). -/
theorem mollProd_deriv_tendsto {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v : W} (hv : IsDiffProd ρ v) (α : ProdSymIdx F₀ N) :
    Tendsto (fun r : ℝ ↦ lieDerivSym ρ α (mollProd μR μC ρ r v)) (𝓝[>] 0)
      (𝓝 (lieDerivSym ρ α v)) := by
  classical
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · let ps := (allPlacesList F₀).erase (Sum.inl w)
    have hnot : Sum.inl w ∉ ps := notMem_erase_of_nodup (allPlacesList_nodup F₀) _
    have hlim := mollList_tendsto μR μC hunit hsc ps
      (fun r ↦ lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr
        (mollOp μR (ρReal ρ w) r v))
      (lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr v)
      (moll_deriv_tendsto μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w)) (hv.1 w) _ _)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpull : mollProd μR μC ρ r v =
        mollListCLM μR μC hunit hsc hr ps (mollOp μR (ρReal ρ w) r v) := by
      unfold mollProd
      rw [convList_pull_real μR μC hunit hsc
          (fun _ ↦ ⟨continuous_bumpMat_coe μR r, compact_bumpMat μR hr⟩)
          (fun _ ↦ ⟨continuous_bumpMat_coe μC r, compact_bumpMat μC hr⟩) w _
          (allPlacesList_nodup F₀) (mem_allPlacesList F₀ _) v,
        ← mollOp_def, ← mollList_comm_mollOp_real μR μC hunit hsc hr w ps hnot v]
      rfl
    have hmd : IsDiffVec (ρReal ρ w) (mollOp μR (ρReal ρ w) r v) :=
      garding_isDiffVec μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w))
        (mem_garding_moll μR (ρReal ρ w) hr v)
    have hcomm := (isDiffVec_clm_comm (ρ₁ := ρReal ρ w) (ρ₂ := ρReal ρ w)
      (mollListCLM μR μC hunit hsc hr ps)
      (mollList_comm_real_notMem μR μC hsc hr w ps hnot) hmd).2
      (symBasis ℝ N a).val (symBasis ℝ N a).tr
    change convList _ _ _ _ _ ps _ =
      lieDeriv (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr (mollProd μR μC ρ r v)
    rw [hpull, hcomm]; rfl
  · let ps := (allPlacesList F₀).erase (Sum.inr w)
    have hnot : Sum.inr w ∉ ps := notMem_erase_of_nodup (allPlacesList_nodup F₀) _
    have hlim := mollList_tendsto μR μC hunit hsc ps
      (fun r ↦ lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr
        (mollOp μC (ρCpx ρ w) r v))
      (lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr v)
      (moll_deriv_tendsto μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w)) (hv.2 w) _ _)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hpull : mollProd μR μC ρ r v =
        mollListCLM μR μC hunit hsc hr ps (mollOp μC (ρCpx ρ w) r v) := by
      unfold mollProd
      rw [convList_pull_cpx μR μC hunit hsc
          (fun _ ↦ ⟨continuous_bumpMat_coe μR r, compact_bumpMat μR hr⟩)
          (fun _ ↦ ⟨continuous_bumpMat_coe μC r, compact_bumpMat μC hr⟩) w _
          (allPlacesList_nodup F₀) (mem_allPlacesList F₀ _) v,
        ← mollOp_def, ← mollList_comm_mollOp_cpx μR μC hunit hsc hr w ps hnot v]
      rfl
    have hmd : IsDiffVec (ρCpx ρ w) (mollOp μC (ρCpx ρ w) r v) :=
      garding_isDiffVec μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w))
        (mem_garding_moll μC (ρCpx ρ w) hr v)
    have hcomm := (isDiffVec_clm_comm (ρ₁ := ρCpx ρ w) (ρ₂ := ρCpx ρ w)
      (mollListCLM μR μC hunit hsc hr ps)
      (mollList_comm_cpx_notMem μR μC hsc hr w ps hnot) hmd).2
      (symBasis ℂ N a).val (symBasis ℂ N a).tr
    change convList _ _ _ _ _ ps _ =
      lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr (mollProd μR μC ρ r v)
    rw [hpull, hcomm]; rfl

private lemma casimirOp_clm_comm {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (T : W →L[ℝ] W) (hT : ∀ g u, T (ρ g u) = ρ g (T u))
    {v : W} (hv : v ∈ gardingSub μ ρ) :
    casimirOp ρ (T v) = T (casimirOp ρ v) := by
  change (-∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (T v))) +
      (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (T v))) =
    T ((-∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
          (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)) +
      (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr v)))
  rw [map_add, map_neg, map_sum, map_sum]
  have hstep : ∀ (X : Matrix (Fin N) (Fin N) 𝕜) (hX : X.trace = 0),
      lieDeriv ρ X hX (lieDeriv ρ X hX (T v)) = T (lieDeriv ρ X hX (lieDeriv ρ X hX v)) := by
    intro X hX
    have h1 := (isDiffVec_clm_comm (ρ₁ := ρ) (ρ₂ := ρ) T hT
      (garding_isDiffVec μ hunit hsc hv)).2 X hX
    have h2 := (isDiffVec_clm_comm (ρ₁ := ρ) (ρ₂ := ρ) T hT
      (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc X hX hv))).2 X hX
    rw [h1, h2]
  exact congrArg₂ (· + ·) (congrArg Neg.neg (Finset.sum_congr rfl fun a _ ↦ hstep _ _))
    (Finset.sum_congr rfl fun a _ ↦ hstep _ _)

/-- `casimirProd` commutes with `mollProd μR μC ρ r` on `gardingProdSub`
(`\label{prop:br-pgm-moll}`). -/
theorem casimirProd_comm_mollProd {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {r : ℝ} (hr : 0 < r) {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    casimirProd ρ (mollProd μR μC ρ r v) = mollProd μR μC ρ r (casimirProd ρ v) := by
  classical
  have hlin := mollList_linear_norm μR μC hunit hsc hr (allPlacesList F₀)
  have hmoll_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → W),
      mollProd μR μC ρ r (∑ i ∈ s, F i) = ∑ i ∈ s, mollProd μR μC ρ r (F i) := by
    intro ι s F
    induction s using Finset.induction_on with
    | empty =>
        have h0 := hlin.2.1 0 0
        simp only [zero_smul] at h0
        simpa [mollProd] using h0
    | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, mollProd, hlin.1, ← mollProd, ← mollProd,
          ih]
  have hcR : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ bumpMat μR r g.1) :=
    (contDiff_bumpMat μR r).continuous.comp continuous_subtype_val
  have hcC : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ bumpMat μC r g.1) :=
    (contDiff_bumpMat μC r).continuous.comp continuous_subtype_val
  rw [casimirProd_eq_sum, casimirProd_eq_sum,
    show mollProd μR μC ρ r ((∑ w, _) + (∑ w, _)) =
      mollProd μR μC ρ r (∑ w, _) + mollProd μR μC ρ r (∑ w, _) from hlin.1 _ _,
    hmoll_sum, hmoll_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    let ps := (allPlacesList F₀).erase (Sum.inl w)
    have hnot : Sum.inl w ∉ ps := notMem_erase_of_nodup (allPlacesList_nodup F₀) _
    let T := mollListCLM μR μC hunit hsc hr ps
    have hT_comm : ∀ g u, T (ρReal ρ w g u) = ρReal ρ w g (T u) :=
      mollList_comm_real_notMem μR μC hsc hr w ps hnot
    have hpull : ∀ u, mollProd μR μC ρ r u = T (mollOp μR (ρReal ρ w) r u) := fun u ↦ by
      unfold mollProd
      rw [convList_pull_real μR μC hunit hsc (fun _ ↦ ⟨hcR, compact_bumpMat μR hr⟩)
          (fun _ ↦ ⟨hcC, compact_bumpMat μC hr⟩) w _ (allPlacesList_nodup F₀)
          (mem_allPlacesList F₀ _) u,
        ← mollOp_def, ← mollList_comm_mollOp_real μR μC hunit hsc hr w ps hnot u]
      rfl
    rw [hpull v, hpull (casimirOp (ρReal ρ w) v)]
    have hc1 : casimirOp (ρReal ρ w) (T (mollOp μR (ρReal ρ w) r v)) =
        T (casimirOp (ρReal ρ w) (mollOp μR (ρReal ρ w) r v)) :=
      casimirOp_clm_comm (ρ := ρReal ρ w) μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w)) T hT_comm (mem_garding_moll μR (ρReal ρ w) hr v)
    have hc2 : casimirOp (ρReal ρ w) (mollOp μR (ρReal ρ w) r v) =
        mollOp μR (ρReal ρ w) r (casimirOp (ρReal ρ w) v) :=
      casimir_comm_moll (ρ := ρReal ρ w) μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w)) hr (gardingProd_subset_real μR μC hunit hsc w hv)
    rw [hc1, hc2]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    let ps := (allPlacesList F₀).erase (Sum.inr w)
    have hnot : Sum.inr w ∉ ps := notMem_erase_of_nodup (allPlacesList_nodup F₀) _
    let T := mollListCLM μR μC hunit hsc hr ps
    have hT_comm : ∀ g u, T (ρCpx ρ w g u) = ρCpx ρ w g (T u) :=
      mollList_comm_cpx_notMem μR μC hsc hr w ps hnot
    have hpull : ∀ u, mollProd μR μC ρ r u = T (mollOp μC (ρCpx ρ w) r u) := fun u ↦ by
      unfold mollProd
      rw [convList_pull_cpx μR μC hunit hsc (fun _ ↦ ⟨hcR, compact_bumpMat μR hr⟩)
          (fun _ ↦ ⟨hcC, compact_bumpMat μC hr⟩) w _ (allPlacesList_nodup F₀)
          (mem_allPlacesList F₀ _) u,
        ← mollOp_def, ← mollList_comm_mollOp_cpx μR μC hunit hsc hr w ps hnot u]
      rfl
    rw [hpull v, hpull (casimirOp (ρCpx ρ w) v)]
    have hc1 : casimirOp (ρCpx ρ w) (T (mollOp μC (ρCpx ρ w) r v)) =
        T (casimirOp (ρCpx ρ w) (mollOp μC (ρCpx ρ w) r v)) :=
      casimirOp_clm_comm (ρ := ρCpx ρ w) μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w)) T hT_comm (mem_garding_moll μC (ρCpx ρ w) hr v)
    have hc2 : casimirOp (ρCpx ρ w) (mollOp μC (ρCpx ρ w) r v) =
        mollOp μC (ρCpx ρ w) r (casimirOp (ρCpx ρ w) v) :=
      casimir_comm_moll (ρ := ρCpx ρ w) μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w)) hr (gardingProd_subset_cpx μR μC hunit hsc w hv)
    rw [hc1, hc2]

/-- `casimirProd` commutes with `ρ g` on `gardingProdSub` (`\label{prop:br-pgm-moll}`). -/
theorem casimirProd_comm_rep {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (g : ArchProd F₀ N) {v : W} (hv : v ∈ gardingProdSub μR μC ρ) :
    casimirProd ρ (ρ g v) = ρ g (casimirProd ρ v) := by
  classical
  rw [casimirProd_eq_sum, casimirProd_eq_sum, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨g', hg_eq, hg'_comm_g⟩ := split_real_factor w g
    have hg'_comm : ∀ h u, ρ g' (ρReal ρ w h u) = ρReal ρ w h (ρ g' u) := fun h u ↦ by
      change ρ g' (ρ (realFactorHom F₀ N w h) u) = ρ (realFactorHom F₀ N w h) (ρ g' u)
      rw [← rep_mul_apply, ← rep_mul_apply, hg'_comm_g h]
    have hv_w := gardingProd_subset_real μR μC hunit hsc w hv
    have hgw := garding_rep μR (hsc.restrict (realFactorHom F₀ N w)) (g.1 w) hv_w
    have hact : ∀ x, ρ g x = ρ g' (ρReal ρ w (g.1 w) x) := fun x ↦ by
      conv_lhs => rw [hg_eq]
      exact rep_mul_apply ρ g' _ x
    rw [hact, hact]
    have hc1 : casimirOp (ρReal ρ w) (ρ g' (ρReal ρ w (g.1 w) v)) =
        ρ g' (casimirOp (ρReal ρ w) (ρReal ρ w (g.1 w) v)) :=
      casimirOp_clm_comm (ρ := ρReal ρ w) μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w)) (ρ g') hg'_comm hgw
    have hc2 : casimirOp (ρReal ρ w) (ρReal ρ w (g.1 w) v) =
        ρReal ρ w (g.1 w) (casimirOp (ρReal ρ w) v) :=
      casimir_comm_rep (ρ := ρReal ρ w) μR (hunit.restrict _)
        (hsc.restrict (realFactorHom F₀ N w)) (g.1 w) hv_w
    rw [hc1, hc2]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨g', hg_eq, hg'_comm_g⟩ := split_cpx_factor w g
    have hg'_comm : ∀ h u, ρ g' (ρCpx ρ w h u) = ρCpx ρ w h (ρ g' u) := fun h u ↦ by
      change ρ g' (ρ (cpxFactorHom F₀ N w h) u) = ρ (cpxFactorHom F₀ N w h) (ρ g' u)
      rw [← rep_mul_apply, ← rep_mul_apply, hg'_comm_g h]
    have hv_w := gardingProd_subset_cpx μR μC hunit hsc w hv
    have hgw := garding_rep μC (hsc.restrict (cpxFactorHom F₀ N w)) (g.2 w) hv_w
    have hact : ∀ x, ρ g x = ρ g' (ρCpx ρ w (g.2 w) x) := fun x ↦ by
      conv_lhs => rw [hg_eq]
      exact rep_mul_apply ρ g' _ x
    rw [hact, hact]
    have hc1 : casimirOp (ρCpx ρ w) (ρ g' (ρCpx ρ w (g.2 w) v)) =
        ρ g' (casimirOp (ρCpx ρ w) (ρCpx ρ w (g.2 w) v)) :=
      casimirOp_clm_comm (ρ := ρCpx ρ w) μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w)) (ρ g') hg'_comm hgw
    have hc2 : casimirOp (ρCpx ρ w) (ρCpx ρ w (g.2 w) v) =
        ρCpx ρ w (g.2 w) (casimirOp (ρCpx ρ w) v) :=
      casimir_comm_rep (ρ := ρCpx ρ w) μC (hunit.restrict _)
        (hsc.restrict (cpxFactorHom F₀ N w)) (g.2 w) hv_w
    rw [hc1, hc2]


/-- Ground witness over `ℚ` at rank `12` exercising `gardingProdSub`
(`\label{prop:br-pgm-ground}`). -/
theorem ground_product_garding_mollifier
    (ρ : ContRepresentation ℝ (ArchProd ℚ 12) ℝ) :
    (0 : ℝ) ∈ @gardingProdSub ℚ _ _ 12 (borel _) (borel _)
      (@Measure.dirac _ (borel _) 1) (@Measure.dirac _ (borel _) 1) ℝ _ _ ρ :=
  Submodule.zero_mem _

end PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier

end
