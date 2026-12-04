module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Operator Monotone and Operator Convex Functions on Hilbert Spaces

Operator monotone, antitone, convex, and concave real functions on bounded self-adjoint operators
over `RCLike` Hilbert spaces, Krylov–Weierstrass lifting to complete Hilbert spaces, and
concrete benchmarks for $x^{-1}$, $(x + \xi)^{-1} - (1 + \xi)^{-1}$, and $\log x$ under standard
Lean axioms.

## Main declarations

- `PaperLib.ContinuousLinearMap.OperatorMonotoneOn`,
  `PaperLib.ContinuousLinearMap.OperatorAntitoneOn`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn`,
  `PaperLib.ContinuousLinearMap.OperatorConcaveOn` (with `_iff`, `.convex`, dualities, `.mono`,
  `const`, `id`, `add`, `smul`, `sum_smul`, `of_tendsto`, `of_tendstoUniformlyOn_compact`,
  `of_tendstoLocallyUniformlyOn`, `operatorConvexOn_iff_midpoint`,
  `operatorConcaveOn_iff_midpoint`).
- `PaperLib.ContinuousLinearMap.spectrum_adjoint_comp_subset_of_isometry`,
  `PaperLib.ContinuousLinearMap.OperatorMonotoneOn.cfc_le_cfc`,
  `PaperLib.ContinuousLinearMap.OperatorAntitoneOn.cfc_le_cfc`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_le`,
  `PaperLib.ContinuousLinearMap.OperatorConcaveOn.le_cfc`,
  `PaperLib.ContinuousLinearMap.OperatorConvexOn.cfc_midpoint_le`,
  `PaperLib.ContinuousLinearMap.OperatorConcaveOn.le_cfc_midpoint`.
- `PaperLib.ContinuousLinearMap.operatorAntitoneOn_inv`,
  `PaperLib.ContinuousLinearMap.operatorMonotoneOn_neg_inv`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_inv`,
  `PaperLib.ContinuousLinearMap.operatorAntitoneOn_shifted_inv`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_shifted_inv`,
  `PaperLib.ContinuousLinearMap.operatorAntitoneOn_shifted_inv_sub`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_shifted_inv_sub`,
  `PaperLib.ContinuousLinearMap.integral_neg_inv_one_to_eq_neg_log`,
  `PaperLib.ContinuousLinearMap.tendsto_integral_shifted_inv_sub_neg_log`,
  `PaperLib.ContinuousLinearMap.integral_Ioi_shifted_inv_sub_eq_neg_log`,
  `PaperLib.ContinuousLinearMap.operatorConvexOn_neg_log`,
  `PaperLib.ContinuousLinearMap.operatorAntitoneOn_neg_log`,
  `PaperLib.ContinuousLinearMap.operatorConcaveOn_log`,
  `PaperLib.ContinuousLinearMap.operatorMonotoneOn_log`.

## References

- K. Löwner, *Über monotone Matrixfunktionen*, Math. Z. 38 (1934), 177–216.
- F. Hansen and G. K. Pedersen, *Jensen's inequality for operators and Löwner's theorem*,
  Math. Ann. 258 (1982), 229–241.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), Chapter V.
-/

public section

noncomputable section

open scoped InnerProductSpace
open ContinuousLinearMap

namespace PaperLib

namespace ContinuousLinearMap

/-! ### Core definitions, duality, and convex-cone / limit closure -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **operator monotone** on $I \subseteq
\mathbb{R}$ over `𝕜` if $A \le B \implies f(A) \le f(B)$ on `EuclideanSpace 𝕜 (Fin d)`. -/
def OperatorMonotoneOn (𝕜 : Type*) [RCLike 𝕜] (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
    IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
      A ≤ B → cfc f A ≤ cfc f B

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **operator antitone** on $I \subseteq
\mathbb{R}$ over `𝕜` if $A \le B \implies f(B) \le f(A)$ on `EuclideanSpace 𝕜 (Fin d)`. -/
def OperatorAntitoneOn (𝕜 : Type*) [RCLike 𝕜] (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
    IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
      A ≤ B → cfc f B ≤ cfc f A

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **operator convex** on $I \subseteq
\mathbb{R}$ over `𝕜` if $I$ is convex and $f(a A + b B) \le a f(A) + b f(B)$ on
`EuclideanSpace 𝕜 (Fin d)` for all $a, b \ge 0$ with $a + b = 1$. -/
def OperatorConvexOn (𝕜 : Type*) [RCLike 𝕜] (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  Convex ℝ I ∧
    ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is **operator concave** on $I \subseteq
\mathbb{R}$ over `𝕜` if $I$ is convex and $a f(A) + b f(B) \le f(a A + b B)$ on
`EuclideanSpace 𝕜 (Fin d)` for all $a, b \ge 0$ with $a + b = 1$. -/
def OperatorConcaveOn (𝕜 : Type*) [RCLike 𝕜] (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  Convex ℝ I ∧
    ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B)

section Defs
variable {𝕜 : Type*} [RCLike 𝕜] {I J : Set ℝ} {f g : ℝ → ℝ}

/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.OperatorMonotoneOn`. -/
@[grind =] theorem operatorMonotoneOn_iff : OperatorMonotoneOn 𝕜 I f ↔
    ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
        A ≤ B → cfc f A ≤ cfc f B := Iff.rfl
/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.OperatorAntitoneOn`. -/
@[grind =] theorem operatorAntitoneOn_iff : OperatorAntitoneOn 𝕜 I f ↔
    ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
        A ≤ B → cfc f B ≤ cfc f A := Iff.rfl
/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.OperatorConvexOn`. -/
@[grind =] theorem operatorConvexOn_iff : OperatorConvexOn 𝕜 I f ↔
    Convex ℝ I ∧
      ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
        IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B := Iff.rfl
/-- Equivalence characterization of `PaperLib.ContinuousLinearMap.OperatorConcaveOn`. -/
@[grind =] theorem operatorConcaveOn_iff : OperatorConcaveOn 𝕜 I f ↔
    Convex ℝ I ∧
      ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
        IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B) := Iff.rfl

/-- The domain of an operator convex function is convex. -/
theorem OperatorConvexOn.convex (hf : OperatorConvexOn 𝕜 I f) : Convex ℝ I := hf.1
/-- The domain of an operator concave function is convex. -/
theorem OperatorConcaveOn.convex (hf : OperatorConcaveOn 𝕜 I f) : Convex ℝ I := hf.1

/-- $f$ is operator antitone on $I$ if and only if $-f$ is operator monotone on $I$. -/
theorem operatorAntitoneOn_iff_neg : OperatorAntitoneOn 𝕜 I f ↔ OperatorMonotoneOn 𝕜 I (-f) := by
  simp only [operatorAntitoneOn_iff, operatorMonotoneOn_iff, Pi.neg_def, cfc_neg, neg_le_neg_iff]
/-- $f$ is operator concave on $I$ if and only if $-f$ is operator convex on $I$. -/
theorem operatorConcaveOn_iff_neg : OperatorConcaveOn 𝕜 I f ↔ OperatorConvexOn 𝕜 I (-f) := by
  simp only [operatorConcaveOn_iff, operatorConvexOn_iff, Pi.neg_def, cfc_neg, smul_neg,
    ← neg_add, neg_le_neg_iff]
/-- Negating an operator monotone function yields an operator antitone function. -/
protected theorem OperatorMonotoneOn.neg (hf : OperatorMonotoneOn 𝕜 I f) :
    OperatorAntitoneOn 𝕜 I (-f) := operatorAntitoneOn_iff_neg.mpr (by simpa only [neg_neg] using hf)
/-- Negating an operator antitone function yields an operator monotone function. -/
protected theorem OperatorAntitoneOn.neg (hf : OperatorAntitoneOn 𝕜 I f) :
    OperatorMonotoneOn 𝕜 I (-f) := operatorAntitoneOn_iff_neg.mp hf
/-- Negating an operator convex function yields an operator concave function. -/
protected theorem OperatorConvexOn.neg (hf : OperatorConvexOn 𝕜 I f) :
    OperatorConcaveOn 𝕜 I (-f) := operatorConcaveOn_iff_neg.mpr (by simpa only [neg_neg] using hf)
/-- Negating an operator concave function yields an operator convex function. -/
protected theorem OperatorConcaveOn.neg (hf : OperatorConcaveOn 𝕜 I f) :
    OperatorConvexOn 𝕜 I (-f) := operatorConcaveOn_iff_neg.mp hf
/-- Operator monotonicity restricts to subsets $J \subseteq I$. -/
theorem OperatorMonotoneOn.mono (hf : OperatorMonotoneOn 𝕜 I f) (hJI : J ⊆ I) :
    OperatorMonotoneOn 𝕜 J f :=
  fun d A B hA hB hspA hspB hAB ↦ hf d A B hA hB (hspA.trans hJI) (hspB.trans hJI) hAB
/-- Operator antitonicity restricts to subsets $J \subseteq I$. -/
theorem OperatorAntitoneOn.mono (hf : OperatorAntitoneOn 𝕜 I f) (hJI : J ⊆ I) :
    OperatorAntitoneOn 𝕜 J f :=
  fun d A B hA hB hspA hspB hAB ↦ hf d A B hA hB (hspA.trans hJI) (hspB.trans hJI) hAB
/-- Operator convexity restricts to convex subsets $J \subseteq I$. -/
theorem OperatorConvexOn.mono (hf : OperatorConvexOn 𝕜 I f) (hJI : J ⊆ I) (hJ : Convex ℝ J) :
    OperatorConvexOn 𝕜 J f :=
  ⟨hJ, fun d A B hA hB hspA hspB _ _ ha hb hab ↦
    hf.2 d A B hA hB (hspA.trans hJI) (hspB.trans hJI) ha hb hab⟩
/-- Operator concavity restricts to convex subsets $J \subseteq I$. -/
theorem OperatorConcaveOn.mono (hf : OperatorConcaveOn 𝕜 I f) (hJI : J ⊆ I) (hJ : Convex ℝ J) :
    OperatorConcaveOn 𝕜 J f :=
  ⟨hJ, fun d A B hA hB hspA hspB _ _ ha hb hab ↦
    hf.2 d A B hA hB (hspA.trans hJI) (hspB.trans hJI) ha hb hab⟩

section HilbertHelpers
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

private lemma isSelfAdjoint_real_smul (r : ℝ) {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (r • T) := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 r T, isSelfAdjoint_iff, star_smul,
    RCLike.algebraMap_eq_ofReal, RCLike.star_def, RCLike.conj_ofReal, hT.star_eq]
omit [CompleteSpace H] in
private lemma real_smul_le_real_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {S T : H →L[𝕜] H}
    (hST : S ≤ T) : c • S ≤ c • T := by
  rw [ContinuousLinearMap.le_def] at hST ⊢
  rw [← smul_sub, ← IsScalarTower.algebraMap_smul 𝕜 c (T - S)]
  exact hST.smul_of_nonneg (by simpa only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_nonneg])
omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
private lemma conj_adjoint_mono {S T : H →L[𝕜] H} (hST : S ≤ T) (V : K →L[𝕜] H) :
    V.adjoint ∘L S ∘L V ≤ V.adjoint ∘L T ∘L V := by
  rw [ContinuousLinearMap.le_def] at hST ⊢
  have hsub : V.adjoint ∘L T ∘L V - V.adjoint ∘L S ∘L V = V.adjoint ∘L (T - S) ∘L V := by
    ext x; simp only [sub_apply, comp_apply, map_sub]
  exact hsub ▸ hST.adjoint_conj V
omit [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
private lemma le_iff_re_inner_le_rclike {S T : H →L[𝕜] H} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) : S ≤ T ↔ ∀ x : H, RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  rw [ContinuousLinearMap.le_def, isPositive_def']
  simp only [hT.sub hS, true_and, reApplyInnerSelf, sub_apply, inner_sub_left, map_sub, sub_nonneg]
omit [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
private lemma re_inner_le_of_le_op {S T : H →L[𝕜] H} (hST : S ≤ T) (x : H) :
    RCLike.re ⟪S x, x⟫_𝕜 ≤ RCLike.re ⟪T x, x⟫_𝕜 := by
  simpa only [sub_apply, inner_sub_left, map_sub, sub_nonneg] using
    (ContinuousLinearMap.le_def.mp hST).re_inner_nonneg_left x
omit [CompleteSpace H] in
private lemma re_inner_algebraMap_apply (r : ℝ) (x : H) :
    RCLike.re ⟪algebraMap ℝ (H →L[𝕜] H) r x, x⟫_𝕜 = r * ‖x‖ ^ 2 := by
  rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul 𝕜 r (1 : H →L[𝕜] H),
    smul_apply, one_apply_eq_self, inner_smul_left, RCLike.algebraMap_eq_ofReal,
    RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
omit [CompleteSpace H] in
private lemma re_inner_real_smul_add_smul (a b : ℝ) (S T : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪(a • S + b • T) x, x⟫_𝕜 =
      a * RCLike.re ⟪S x, x⟫_𝕜 + b * RCLike.re ⟪T x, x⟫_𝕜 := by
  simp only [add_apply, ← IsScalarTower.algebraMap_smul 𝕜 a S,
    ← IsScalarTower.algebraMap_smul 𝕜 b T, smul_apply, inner_add_left, inner_smul_left,
    RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, map_add, RCLike.re_ofReal_mul]
private lemma abs_re_inner_cfc_sub_le {T : H →L[𝕜] H} (hT : IsSelfAdjoint T) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (spectrum ℝ T)) (hf₂ : ContinuousOn f₂ (spectrum ℝ T)) {ε : ℝ}
    (hε : ∀ t ∈ spectrum ℝ T, |f₁ t - f₂ t| ≤ ε) (x : H) :
    |RCLike.re ⟪cfc f₁ T x, x⟫_𝕜 - RCLike.re ⟪cfc f₂ T x, x⟫_𝕜| ≤ ε * ‖x‖ ^ 2 := by
  have hsub : cfc f₁ T - cfc f₂ T = cfc (fun t ↦ f₁ t - f₂ t) T := (cfc_sub f₁ f₂ T hf₁ hf₂).symm
  have h1 := re_inner_le_of_le_op (hsub.symm ▸ algebraMap_le_cfc _ (-ε) T
    (fun t ht ↦ (abs_le.mp (hε t ht)).1) (hf₁.sub hf₂) hT) x
  have h2 := re_inner_le_of_le_op (hsub.symm ▸ cfc_le_algebraMap _ ε T
    (fun t ht ↦ (abs_le.mp (hε t ht)).2) (hf₁.sub hf₂) hT) x
  rw [re_inner_algebraMap_apply, neg_mul, sub_apply, inner_sub_left, map_sub] at h1
  rw [re_inner_algebraMap_apply, sub_apply, inner_sub_left, map_sub] at h2
  exact abs_le.mpr ⟨h1, h2⟩
omit [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] in
private lemma nontrivial_clm_of_nontrivial [Nontrivial H] : Nontrivial (H →L[𝕜] H) :=
  let ⟨x, hx⟩ := exists_ne (0 : H); ⟨⟨1, 0, fun h ↦ hx (by simpa using DFunLike.congr_fun h x)⟩⟩
private lemma exists_Icc_subset_of_spectrum_subset [Nontrivial H] (hI : Convex ℝ I)
    {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) :
    ∃ a b : ℝ, Set.Icc a b ⊆ I ∧
      algebraMap ℝ (H →L[𝕜] H) a ≤ A ∧ A ≤ algebraMap ℝ (H →L[𝕜] H) b ∧
      algebraMap ℝ (H →L[𝕜] H) a ≤ B ∧ B ≤ algebraMap ℝ (H →L[𝕜] H) b := by
  have := nontrivial_clm_of_nontrivial (𝕜 := 𝕜) (H := H)
  have hc := (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) A).union
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) B)
  have hne : (spectrum ℝ A ∪ spectrum ℝ B).Nonempty :=
    (ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA).mono Set.subset_union_left
  obtain ⟨a, haS, hamin⟩ := hc.exists_isMinOn hne (continuous_id (X := ℝ)).continuousOn
  obtain ⟨b, hbS, hbmax⟩ := hc.exists_isMaxOn hne (continuous_id (X := ℝ)).continuousOn
  exact ⟨a, b, hI.ordConnected.out ((Set.union_subset hspA hspB) haS)
      ((Set.union_subset hspA hspB) hbS),
    algebraMap_le_of_le_spectrum (fun t ht ↦ isMinOn_iff.mp hamin t (Or.inl ht)) hA,
    le_algebraMap_of_spectrum_le (fun t ht ↦ isMaxOn_iff.mp hbmax t (Or.inl ht)) hA,
    algebraMap_le_of_le_spectrum (fun t ht ↦ isMinOn_iff.mp hamin t (Or.inr ht)) hB,
    le_algebraMap_of_spectrum_le (fun t ht ↦ isMaxOn_iff.mp hbmax t (Or.inr ht)) hB⟩
private lemma spectrum_subset_Icc_of_bounds {T : H →L[𝕜] H} (hT : IsSelfAdjoint T)
    {a b : ℝ} (ha : algebraMap ℝ (H →L[𝕜] H) a ≤ T) (hb : T ≤ algebraMap ℝ (H →L[𝕜] H) b) :
    spectrum ℝ T ⊆ Set.Icc a b := fun t ht ↦
  ⟨(algebraMap_le_iff_le_spectrum hT).mp ha t ht, (le_algebraMap_iff_spectrum_le hT).mp hb t ht⟩
private lemma spectrum_convex_combo_subset_rclike (hI : Convex ℝ I) {A B : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    spectrum ℝ (u • A + v • B) ⊆ I := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact fun _ ht ↦ (ht (isUnit_of_subsingleton _)).elim
  · obtain ⟨a, b, hIcc, haA, hAb, haB, hBb⟩ :=
      exists_Icc_subset_of_spectrum_subset hI hA hB hspA hspB
    have hlo : algebraMap ℝ (H →L[𝕜] H) a ≤ u • A + v • B := by
      have h1 : algebraMap ℝ (H →L[𝕜] H) a =
          u • algebraMap ℝ (H →L[𝕜] H) a + v • algebraMap ℝ (H →L[𝕜] H) a := by
        rw [← add_smul, huv, one_smul]
      exact h1 ▸ add_le_add (real_smul_le_real_smul_of_nonneg hu haA)
        (real_smul_le_real_smul_of_nonneg hv haB)
    have hhi : u • A + v • B ≤ algebraMap ℝ (H →L[𝕜] H) b := by
      have h1 : algebraMap ℝ (H →L[𝕜] H) b =
          u • algebraMap ℝ (H →L[𝕜] H) b + v • algebraMap ℝ (H →L[𝕜] H) b := by
        rw [← add_smul, huv, one_smul]
      exact h1 ▸ add_le_add (real_smul_le_real_smul_of_nonneg hu hAb)
        (real_smul_le_real_smul_of_nonneg hv hBb)
    exact (spectrum_subset_Icc_of_bounds
      ((isSelfAdjoint_real_smul u hA).add (isSelfAdjoint_real_smul v hB)) hlo hhi).trans hIcc
private lemma spectrum_midpoint_subset (hI : Convex ℝ I) {A B : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) :
    spectrum ℝ ((2⁻¹ : ℝ) • (A + B)) ⊆ I := by
  simpa only [smul_add] using spectrum_convex_combo_subset_rclike hI hA hB hspA hspB
    (u := 2⁻¹) (v := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
end HilbertHelpers

private lemma finite_spectrum_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    (A : E →L[𝕜] E) : (spectrum ℝ A).Finite := by
  refine ((Module.End.finite_spectrum A.toLinearMap).preimage
    (RingHom.injective (algebraMap ℝ 𝕜)).injOn).subset fun r hr hmem ↦ hr ?_
  let e : E ≃L[𝕜] E := (LinearEquiv.ofLinearMap hmem.unit.val hmem.unit.inv hmem.unit.val_inv
    hmem.unit.inv_val).toContinuousLinearEquiv
  have he : (e : E →L[𝕜] E) = algebraMap ℝ (E →L[𝕜] E) r - A := by
    ext x; change (hmem.unit : Module.End 𝕜 E) x = (algebraMap ℝ (E →L[𝕜] E) r - A) x
    rw [hmem.unit_spec]; simp only [LinearMap.sub_apply, sub_apply, Algebra.algebraMap_eq_smul_one,
      ← IsScalarTower.algebraMap_smul 𝕜 r (1 : E →L[𝕜] E), LinearMap.smul_apply, smul_apply,
      one_apply_eq_self, coe_coe]
  change IsUnit (algebraMap ℝ (E →L[𝕜] E) r - A)
  rw [← he]; exact ⟨⟨e, e.symm, by ext; simp, by ext; simp⟩, rfl⟩
private lemma continuousOn_spectrum_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (A : E →L[𝕜] E) (h : ℝ → ℝ) :
    ContinuousOn h (spectrum ℝ A) := fun x _ ↦ by
  have hmem : (spectrum ℝ A \ {x})ᶜ ∈ nhds x :=
    (finite_spectrum_real A).sdiff.isClosed.isOpen_compl.mem_nhds fun h' ↦ h'.2 rfl
  refine (continuousWithinAt_const (b := h x)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy₁ hy₂
  exact (eq_or_ne y x).elim (fun hyx ↦ hyx ▸ rfl) fun hne ↦ (hy₁ ⟨hy₂, hne⟩).elim

/-- Every constant function $x \mapsto c$ is operator monotone on $I$. -/
theorem operatorMonotoneOn_const (c : ℝ) : OperatorMonotoneOn 𝕜 I (fun _ ↦ c) := by
  intro d A B hA hB _ _ _; rw [cfc_const c A hA, cfc_const c B hB]
/-- Every constant function $x \mapsto c$ is operator convex on convex $I$. -/
theorem operatorConvexOn_const (hI : Convex ℝ I) (c : ℝ) : OperatorConvexOn 𝕜 I (fun _ ↦ c) := by
  refine ⟨hI, fun d A B hA hB _ _ a b ha hb hab ↦ ?_⟩
  rw [cfc_const c _ ((isSelfAdjoint_real_smul a hA).add (isSelfAdjoint_real_smul b hB)),
    cfc_const c A hA, cfc_const c B hB, ← add_smul, hab, one_smul]
/-- Every constant function $x \mapsto c$ is operator concave on convex $I$. -/
theorem operatorConcaveOn_const (hI : Convex ℝ I) (c : ℝ) : OperatorConcaveOn 𝕜 I (fun _ ↦ c) := by
  simpa only [Pi.neg_def, neg_neg] using (operatorConvexOn_const (𝕜 := 𝕜) hI (-c)).neg
/-- The identity function $x \mapsto x$ is operator monotone on $I$. -/
theorem operatorMonotoneOn_id : OperatorMonotoneOn 𝕜 I (fun x ↦ x) := by
  intro d A B hA hB _ _ hAB; rwa [cfc_id' ℝ A hA, cfc_id' ℝ B hB]
/-- The identity function $x \mapsto x$ is operator convex on convex $I$. -/
theorem operatorConvexOn_id (hI : Convex ℝ I) : OperatorConvexOn 𝕜 I (fun x ↦ x) := by
  refine ⟨hI, fun d A B hA hB _ _ a b ha hb hab ↦ ?_⟩
  rw [cfc_id' ℝ _ ((isSelfAdjoint_real_smul a hA).add (isSelfAdjoint_real_smul b hB)),
    cfc_id' ℝ A hA, cfc_id' ℝ B hB]
/-- The identity function $x \mapsto x$ is operator concave on convex $I$. -/
theorem operatorConcaveOn_id (hI : Convex ℝ I) : OperatorConcaveOn 𝕜 I (fun x ↦ x) := by
  refine ⟨hI, fun d A B hA hB _ _ a b ha hb hab ↦ ?_⟩
  rw [cfc_id' ℝ _ ((isSelfAdjoint_real_smul a hA).add (isSelfAdjoint_real_smul b hB)),
    cfc_id' ℝ A hA, cfc_id' ℝ B hB]

/-- Pointwise sums of operator monotone functions on $I$ are operator monotone on $I$. -/
protected theorem OperatorMonotoneOn.add (hf : OperatorMonotoneOn 𝕜 I f)
    (hg : OperatorMonotoneOn 𝕜 I g) : OperatorMonotoneOn 𝕜 I (f + g) := by
  intro d A B hA hB hspA hspB hAB; change cfc (fun x ↦ f x + g x) A ≤ cfc (fun x ↦ f x + g x) B
  rw [cfc_add A f g (continuousOn_spectrum_of_finiteDimensional A f)
      (continuousOn_spectrum_of_finiteDimensional A g),
    cfc_add B f g (continuousOn_spectrum_of_finiteDimensional B f)
      (continuousOn_spectrum_of_finiteDimensional B g)]
  exact add_le_add (hf d A B hA hB hspA hspB hAB) (hg d A B hA hB hspA hspB hAB)
/-- Nonnegative scalar multiples of operator monotone functions on $I$ are operator monotone. -/
protected theorem OperatorMonotoneOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : OperatorMonotoneOn 𝕜 I f) :
    OperatorMonotoneOn 𝕜 I (c • f) := by
  intro d A B hA hB hspA hspB hAB; change cfc (fun x ↦ c • f x) A ≤ cfc (fun x ↦ c • f x) B
  rw [cfc_smul c f A (continuousOn_spectrum_of_finiteDimensional A f),
    cfc_smul c f B (continuousOn_spectrum_of_finiteDimensional B f)]
  exact real_smul_le_real_smul_of_nonneg hc (hf d A B hA hB hspA hspB hAB)
/-- Finite nonnegative linear combinations of operator monotone functions are operator
monotone. -/
theorem OperatorMonotoneOn.sum_smul {ι : Type*} (s : Finset ι) {w : ι → ℝ} {F : ι → ℝ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hF : ∀ i ∈ s, OperatorMonotoneOn 𝕜 I (F i)) :
    OperatorMonotoneOn 𝕜 I (fun x ↦ ∑ i ∈ s, w i * F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using operatorMonotoneOn_const (𝕜 := 𝕜) (I := I) 0
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, w i * F i x) =
        w a • F a + fun x ↦ ∑ i ∈ s, w i * F i x := by
      ext x; simp [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hEq ▸ ((hF a (Finset.mem_insert_self a s)).smul
      (hw a (Finset.mem_insert_self a s))).add (ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))
/-- Pointwise sums of operator antitone functions on $I$ are operator antitone on $I$. -/
protected theorem OperatorAntitoneOn.add (hf : OperatorAntitoneOn 𝕜 I f)
    (hg : OperatorAntitoneOn 𝕜 I g) : OperatorAntitoneOn 𝕜 I (f + g) := by
  rw [operatorAntitoneOn_iff_neg, neg_add]; exact hf.neg.add hg.neg
/-- Nonnegative scalar multiples of operator antitone functions on $I$ are operator antitone. -/
protected theorem OperatorAntitoneOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : OperatorAntitoneOn 𝕜 I f) :
    OperatorAntitoneOn 𝕜 I (c • f) := by
  rw [operatorAntitoneOn_iff_neg, ← smul_neg]; exact hf.neg.smul hc
/-- Finite nonnegative linear combinations of operator antitone functions are operator
antitone. -/
theorem OperatorAntitoneOn.sum_smul {ι : Type*} (s : Finset ι) {w : ι → ℝ} {F : ι → ℝ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hF : ∀ i ∈ s, OperatorAntitoneOn 𝕜 I (F i)) :
    OperatorAntitoneOn 𝕜 I (fun x ↦ ∑ i ∈ s, w i * F i x) := by
  rw [operatorAntitoneOn_iff_neg]
  have hEq : -(fun x ↦ ∑ i ∈ s, w i * F i x) = fun x ↦ ∑ i ∈ s, w i * (-F i) x := by
    ext x; simp [Finset.sum_neg_distrib]
  exact hEq ▸ OperatorMonotoneOn.sum_smul s hw fun i hi ↦ (hF i hi).neg
/-- Pointwise sums of operator convex functions on $I$ are operator convex on $I$. -/
protected theorem OperatorConvexOn.add (hf : OperatorConvexOn 𝕜 I f)
    (hg : OperatorConvexOn 𝕜 I g) : OperatorConvexOn 𝕜 I (f + g) := by
  refine ⟨hf.1, fun d A B hA hB hspA hspB a b ha hb hab ↦ ?_⟩
  set C := a • A + b • B
  change cfc (fun x ↦ f x + g x) C ≤
    a • cfc (fun x ↦ f x + g x) A + b • cfc (fun x ↦ f x + g x) B
  rw [cfc_add C f g (continuousOn_spectrum_of_finiteDimensional C f)
      (continuousOn_spectrum_of_finiteDimensional C g),
    cfc_add A f g (continuousOn_spectrum_of_finiteDimensional A f)
      (continuousOn_spectrum_of_finiteDimensional A g),
    cfc_add B f g (continuousOn_spectrum_of_finiteDimensional B f)
      (continuousOn_spectrum_of_finiteDimensional B g), smul_add, smul_add, add_add_add_comm]
  exact add_le_add (hf.2 d A B hA hB hspA hspB ha hb hab) (hg.2 d A B hA hB hspA hspB ha hb hab)
/-- Nonnegative scalar multiples of operator convex functions on $I$ are operator convex. -/
protected theorem OperatorConvexOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : OperatorConvexOn 𝕜 I f) :
    OperatorConvexOn 𝕜 I (c • f) := by
  refine ⟨hf.1, fun d A B hA hB hspA hspB a b ha hb hab ↦ ?_⟩
  set C := a • A + b • B
  change cfc (fun x ↦ c • f x) C ≤ a • cfc (fun x ↦ c • f x) A + b • cfc (fun x ↦ c • f x) B
  rw [cfc_smul c f C (continuousOn_spectrum_of_finiteDimensional C f),
    cfc_smul c f A (continuousOn_spectrum_of_finiteDimensional A f),
    cfc_smul c f B (continuousOn_spectrum_of_finiteDimensional B f),
    smul_comm a c, smul_comm b c, ← smul_add]
  exact real_smul_le_real_smul_of_nonneg hc (hf.2 d A B hA hB hspA hspB ha hb hab)
/-- Finite nonnegative linear combinations of operator convex functions are operator convex. -/
theorem OperatorConvexOn.sum_smul {ι : Type*} (s : Finset ι) {w : ι → ℝ} {F : ι → ℝ → ℝ}
    (hI : Convex ℝ I) (hw : ∀ i ∈ s, 0 ≤ w i) (hF : ∀ i ∈ s, OperatorConvexOn 𝕜 I (F i)) :
    OperatorConvexOn 𝕜 I (fun x ↦ ∑ i ∈ s, w i * F i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using operatorConvexOn_const (𝕜 := 𝕜) hI 0
  | @insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, w i * F i x) =
        w a • F a + fun x ↦ ∑ i ∈ s, w i * F i x := by
      ext x; simp [Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hEq ▸ ((hF a (Finset.mem_insert_self a s)).smul
      (hw a (Finset.mem_insert_self a s))).add (ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)))
/-- Pointwise sums of operator concave functions on $I$ are operator concave on $I$. -/
protected theorem OperatorConcaveOn.add (hf : OperatorConcaveOn 𝕜 I f)
    (hg : OperatorConcaveOn 𝕜 I g) : OperatorConcaveOn 𝕜 I (f + g) := by
  rw [operatorConcaveOn_iff_neg, neg_add]; exact hf.neg.add hg.neg
/-- Nonnegative scalar multiples of operator concave functions on $I$ are operator concave. -/
protected theorem OperatorConcaveOn.smul {c : ℝ} (hc : 0 ≤ c) (hf : OperatorConcaveOn 𝕜 I f) :
    OperatorConcaveOn 𝕜 I (c • f) := by
  rw [operatorConcaveOn_iff_neg, ← smul_neg]; exact hf.neg.smul hc
/-- Finite nonnegative linear combinations of operator concave functions are operator concave. -/
theorem OperatorConcaveOn.sum_smul {ι : Type*} (s : Finset ι) {w : ι → ℝ} {F : ι → ℝ → ℝ}
    (hI : Convex ℝ I) (hw : ∀ i ∈ s, 0 ≤ w i) (hF : ∀ i ∈ s, OperatorConcaveOn 𝕜 I (F i)) :
    OperatorConcaveOn 𝕜 I (fun x ↦ ∑ i ∈ s, w i * F i x) := by
  rw [operatorConcaveOn_iff_neg]
  have hEq : -(fun x ↦ ∑ i ∈ s, w i * F i x) = fun x ↦ ∑ i ∈ s, w i * (-F i) x := by
    ext x; simp [Finset.sum_neg_distrib]
  exact hEq ▸ OperatorConvexOn.sum_smul s hI hw fun i hi ↦ (hF i hi).neg

private lemma tendsto_re_inner_cfc_of_finiteDimensional {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {l : Filter ι} {F : ι → ℝ → ℝ} {T : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) (hsp : spectrum ℝ T ⊆ I)
    (hlim : ∀ t ∈ I, Filter.Tendsto (fun i ↦ F i t) l (nhds (f t))) (x : E) :
    Filter.Tendsto (fun i ↦ RCLike.re ⟪cfc (F i) T x, x⟫_𝕜) l
      (nhds (RCLike.re ⟪cfc f T x, x⟫_𝕜)) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  by_cases hx : ‖x‖ = 0
  · rw [norm_eq_zero] at hx; subst hx
    exact Filter.Eventually.of_forall fun _ ↦ by simpa [Real.dist_eq] using hδ
  set ε := δ / (2 * ‖x‖ ^ 2)
  have hε : 0 < ε := div_pos hδ (mul_pos zero_lt_two (sq_pos_of_ne_zero hx))
  have hev : ∀ᶠ i in l, ∀ t ∈ spectrum ℝ T, |F i t - f t| ≤ ε := by
    rw [Filter.eventually_all_finite (finite_spectrum_real T)]
    exact fun t ht ↦ (Metric.tendsto_nhds.mp (hlim t (hsp ht)) ε hε).mono fun i hi ↦
      (Real.dist_eq (F i t) (f t) ▸ hi).le
  filter_upwards [hev] with i hi; rw [Real.dist_eq]
  have hbound := abs_re_inner_cfc_sub_le hT (continuousOn_spectrum_of_finiteDimensional T (F i))
    (continuousOn_spectrum_of_finiteDimensional T f) hi x
  have hmul : ε * ‖x‖ ^ 2 = δ / 2 := by dsimp [ε]; field_simp
  linarith

/-- Pointwise limits on $I$ of operator monotone functions along a nontrivial filter are operator
monotone on $I$. -/
theorem OperatorMonotoneOn.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℝ}
    (hF : ∀ᶠ i in l, OperatorMonotoneOn 𝕜 I (F i))
    (hlim : ∀ t ∈ I, Filter.Tendsto (fun i ↦ F i t) l (nhds (f t))) :
    OperatorMonotoneOn 𝕜 I f := fun d A B hA hB hspA hspB hAB ↦
  (le_iff_re_inner_le_rclike IsSelfAdjoint.cfc IsSelfAdjoint.cfc).mpr fun x ↦
    le_of_tendsto_of_tendsto (tendsto_re_inner_cfc_of_finiteDimensional hA hspA hlim x)
      (tendsto_re_inner_cfc_of_finiteDimensional hB hspB hlim x)
      (hF.mono fun _ hi ↦ re_inner_le_of_le_op (hi d A B hA hB hspA hspB hAB) x)
/-- Compactly uniform limits on $I$ of operator monotone functions are operator monotone on $I$. -/
theorem OperatorMonotoneOn.of_tendstoUniformlyOn_compact {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorMonotoneOn 𝕜 I (F i))
    (hlim : ∀ K ⊆ I, IsCompact K → TendstoUniformlyOn F f l K) : OperatorMonotoneOn 𝕜 I f :=
  OperatorMonotoneOn.of_tendsto hF fun t ht ↦
    (hlim {t} (Set.singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at (by simp)
/-- Locally uniform limits on $I$ of operator monotone functions are operator monotone on $I$. -/
theorem OperatorMonotoneOn.of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorMonotoneOn 𝕜 I (F i))
    (hlim : TendstoLocallyUniformlyOn F f l I) : OperatorMonotoneOn 𝕜 I f :=
  OperatorMonotoneOn.of_tendsto hF fun _ ht ↦ hlim.tendsto_at ht
/-- Pointwise limits on $I$ of operator antitone functions are operator antitone on $I$. -/
theorem OperatorAntitoneOn.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℝ}
    (hF : ∀ᶠ i in l, OperatorAntitoneOn 𝕜 I (F i))
    (hlim : ∀ t ∈ I, Filter.Tendsto (fun i ↦ F i t) l (nhds (f t))) :
    OperatorAntitoneOn 𝕜 I f :=
  operatorAntitoneOn_iff_neg.mpr <|
    OperatorMonotoneOn.of_tendsto (hF.mono fun _ h ↦ h.neg) fun t ht ↦ (hlim t ht).neg
/-- Compactly uniform limits on $I$ of operator antitone functions are operator antitone on $I$. -/
theorem OperatorAntitoneOn.of_tendstoUniformlyOn_compact {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorAntitoneOn 𝕜 I (F i))
    (hlim : ∀ K ⊆ I, IsCompact K → TendstoUniformlyOn F f l K) : OperatorAntitoneOn 𝕜 I f :=
  OperatorAntitoneOn.of_tendsto hF fun t ht ↦
    (hlim {t} (Set.singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at (by simp)
/-- Locally uniform limits on $I$ of operator antitone functions are operator antitone on $I$. -/
theorem OperatorAntitoneOn.of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorAntitoneOn 𝕜 I (F i))
    (hlim : TendstoLocallyUniformlyOn F f l I) : OperatorAntitoneOn 𝕜 I f :=
  OperatorAntitoneOn.of_tendsto hF fun _ ht ↦ hlim.tendsto_at ht
/-- Pointwise limits on $I$ of operator convex functions are operator convex on $I$. -/
theorem OperatorConvexOn.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℝ}
    (hF : ∀ᶠ i in l, OperatorConvexOn 𝕜 I (F i))
    (hlim : ∀ t ∈ I, Filter.Tendsto (fun i ↦ F i t) l (nhds (f t))) :
    OperatorConvexOn 𝕜 I f := by
  obtain ⟨_, hi⟩ := hF.exists
  have hI : Convex ℝ I := hi.convex
  refine ⟨hI, fun d A B hA hB hspA hspB a b ha hb hab ↦ ?_⟩
  set C := a • A + b • B
  have hC : IsSelfAdjoint C := (isSelfAdjoint_real_smul a hA).add (isSelfAdjoint_real_smul b hB)
  have hspC : spectrum ℝ C ⊆ I := spectrum_convex_combo_subset_rclike hI hA hB hspA hspB ha hb hab
  rw [le_iff_re_inner_le_rclike IsSelfAdjoint.cfc
    ((isSelfAdjoint_real_smul a IsSelfAdjoint.cfc).add
      (isSelfAdjoint_real_smul b IsSelfAdjoint.cfc))]
  intro x; rw [re_inner_real_smul_add_smul]
  refine le_of_tendsto_of_tendsto (tendsto_re_inner_cfc_of_finiteDimensional hC hspC hlim x)
    ((tendsto_const_nhds.mul (tendsto_re_inner_cfc_of_finiteDimensional hA hspA hlim x)).add
      (tendsto_const_nhds.mul (tendsto_re_inner_cfc_of_finiteDimensional hB hspB hlim x))) ?_
  filter_upwards [hF] with i hi
  have hle := re_inner_le_of_le_op (hi.2 d A B hA hB hspA hspB ha hb hab) x
  rwa [re_inner_real_smul_add_smul] at hle
/-- Compactly uniform limits on $I$ of operator convex functions are operator convex. -/
theorem OperatorConvexOn.of_tendstoUniformlyOn_compact {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorConvexOn 𝕜 I (F i))
    (hlim : ∀ K ⊆ I, IsCompact K → TendstoUniformlyOn F f l K) : OperatorConvexOn 𝕜 I f :=
  OperatorConvexOn.of_tendsto hF fun t ht ↦
    (hlim {t} (Set.singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at (by simp)
/-- Locally uniform limits on $I$ of operator convex functions are operator convex. -/
theorem OperatorConvexOn.of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorConvexOn 𝕜 I (F i))
    (hlim : TendstoLocallyUniformlyOn F f l I) : OperatorConvexOn 𝕜 I f :=
  OperatorConvexOn.of_tendsto hF fun _ ht ↦ hlim.tendsto_at ht
/-- Pointwise limits on $I$ of operator concave functions are operator concave on $I$. -/
theorem OperatorConcaveOn.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ → ℝ}
    (hF : ∀ᶠ i in l, OperatorConcaveOn 𝕜 I (F i))
    (hlim : ∀ t ∈ I, Filter.Tendsto (fun i ↦ F i t) l (nhds (f t))) :
    OperatorConcaveOn 𝕜 I f :=
  operatorConcaveOn_iff_neg.mpr <|
    OperatorConvexOn.of_tendsto (hF.mono fun _ h ↦ h.neg) fun t ht ↦ (hlim t ht).neg
/-- Compactly uniform limits on $I$ of operator concave functions are operator concave. -/
theorem OperatorConcaveOn.of_tendstoUniformlyOn_compact {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorConcaveOn 𝕜 I (F i))
    (hlim : ∀ K ⊆ I, IsCompact K → TendstoUniformlyOn F f l K) : OperatorConcaveOn 𝕜 I f :=
  OperatorConcaveOn.of_tendsto hF fun t ht ↦
    (hlim {t} (Set.singleton_subset_iff.mpr ht) isCompact_singleton).tendsto_at (by simp)
/-- Locally uniform limits on $I$ of operator concave functions are operator concave. -/
theorem OperatorConcaveOn.of_tendstoLocallyUniformlyOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, OperatorConcaveOn 𝕜 I (F i))
    (hlim : TendstoLocallyUniformlyOn F f l I) : OperatorConcaveOn 𝕜 I f :=
  OperatorConcaveOn.of_tendsto hF fun _ ht ↦ hlim.tendsto_at ht
end Defs

/-! ### Finite-dimensional transfer and Krylov–Weierstrass Hilbert-space lifting -/

section Lifting
variable {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} {f : ℝ → ℝ}

section EquivHelpers
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [Algebra ℝ (F →L[𝕜] F)] [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)]

private lemma conjStarAlgEquiv_real_smul (e : E ≃ₗᵢ[𝕜] F) (r : ℝ) (A : E →L[𝕜] E) :
    e.conjStarAlgEquiv (r • A) = r • e.conjStarAlgEquiv A := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 r A,
    ← IsScalarTower.algebraMap_smul 𝕜 r (e.conjStarAlgEquiv A), map_smul]
private lemma spectrum_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (A : E →L[𝕜] E) :
    spectrum ℝ (e.conjStarAlgEquiv A) = spectrum ℝ A :=
  AlgEquiv.spectrum_eq (e.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) A
private lemma cfc_conjStarAlgEquiv (e : E ≃ₗᵢ[𝕜] F) (g : ℝ → ℝ) (A : E →L[𝕜] E) :
    cfc g (e.conjStarAlgEquiv A) = e.conjStarAlgEquiv (cfc g A) := by
  by_cases h : IsSelfAdjoint A ∧ ContinuousOn g (spectrum ℝ A)
  · exact (StarAlgHom.map_cfc (e.conjStarAlgEquiv.toStarAlgHom.restrictScalars ℝ) g A h.2
      e.continuous_conjStarAlgEquiv h.1 (h.1.map e.conjStarAlgEquiv)).symm
  · have h' : ¬ (IsSelfAdjoint (e.conjStarAlgEquiv A) ∧
        ContinuousOn g (spectrum ℝ (e.conjStarAlgEquiv A))) := fun ⟨h1, h2⟩ ↦
      h ⟨e.conjStarAlgEquiv.symm_apply_apply A ▸ h1.map e.conjStarAlgEquiv.symm,
        spectrum_conjStarAlgEquiv e A ▸ h2⟩
    rw [cfc_apply_of_not_and A h, cfc_apply_of_not_and _ h', map_zero]
omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [Algebra ℝ (F →L[𝕜] F)] [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)] in
private lemma conjStarAlgEquiv_mono (e : E ≃ₗᵢ[𝕜] F) {S T : E →L[𝕜] E} (hST : S ≤ T) :
    e.conjStarAlgEquiv S ≤ e.conjStarAlgEquiv T := by
  have heq : ∀ Z : E →L[𝕜] E, e.conjStarAlgEquiv Z =
      (e.symm : F →L[𝕜] E).adjoint ∘L Z ∘L (e.symm : F →L[𝕜] E) := fun _ ↦ by
    rw [LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]; rfl
  exact heq S ▸ heq T ▸ conj_adjoint_mono hST (e.symm : F →L[𝕜] E)
omit [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
  [Algebra ℝ (F →L[𝕜] F)] [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)] in
private lemma conjStarAlgEquiv_le_iff (e : E ≃ₗᵢ[𝕜] F) {S T : E →L[𝕜] E} :
    e.conjStarAlgEquiv S ≤ e.conjStarAlgEquiv T ↔ S ≤ T :=
  ⟨fun h ↦ e.conjStarAlgEquiv.symm_apply_apply S ▸ e.conjStarAlgEquiv.symm_apply_apply T ▸
    conjStarAlgEquiv_mono e.symm h, conjStarAlgEquiv_mono e⟩
end EquivHelpers

/-- Operator monotonicity transfers to any finite-dimensional inner product space over `𝕜`. -/
theorem OperatorMonotoneOn.cfc_le_cfc_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (hf : OperatorMonotoneOn 𝕜 I f) {A B : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) (hAB : A ≤ B) : cfc f A ≤ cfc f B := by
  let e := (stdOrthonormalBasis 𝕜 E).repr
  rw [← conjStarAlgEquiv_le_iff e, ← cfc_conjStarAlgEquiv e, ← cfc_conjStarAlgEquiv e]
  exact hf (Module.finrank 𝕜 E) _ _ (hA.map e.conjStarAlgEquiv) (hB.map e.conjStarAlgEquiv)
    ((spectrum_conjStarAlgEquiv e A).trans_subset hspA)
    ((spectrum_conjStarAlgEquiv e B).trans_subset hspB) ((conjStarAlgEquiv_le_iff e).mpr hAB)

/-- Operator convexity transfers to any finite-dimensional inner product space over `𝕜`. -/
theorem OperatorConvexOn.cfc_le_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (hf : OperatorConvexOn 𝕜 I f) {A B : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B := by
  let e := (stdOrthonormalBasis 𝕜 E).repr
  rw [← conjStarAlgEquiv_le_iff e, ← cfc_conjStarAlgEquiv e, map_add,
    conjStarAlgEquiv_real_smul e, conjStarAlgEquiv_real_smul e, map_add,
    conjStarAlgEquiv_real_smul e, conjStarAlgEquiv_real_smul e,
    ← cfc_conjStarAlgEquiv e, ← cfc_conjStarAlgEquiv e]
  exact hf.2 (Module.finrank 𝕜 E) _ _ (hA.map e.conjStarAlgEquiv) (hB.map e.conjStarAlgEquiv)
    ((spectrum_conjStarAlgEquiv e A).trans_subset hspA)
    ((spectrum_conjStarAlgEquiv e B).trans_subset hspB) ha hb hab

/-- Midpoint operator convexity transfers to any finite-dimensional inner product space over `𝕜`. -/
theorem OperatorConvexOn.cfc_midpoint_le_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (hf : OperatorConvexOn 𝕜 I f) {A B : E →L[𝕜] E}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) :
    cfc f ((2⁻¹ : ℝ) • (A + B)) ≤ (2⁻¹ : ℝ) • (cfc f A + cfc f B) := by
  simpa only [smul_add] using
    hf.cfc_le_of_finiteDimensional hA hB hspA hspB (a := 2⁻¹) (b := 2⁻¹)
      (by norm_num) (by norm_num) (by norm_num)

private lemma isSelfAdjoint_adjoint_comp_rclike {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] (V : K →L[𝕜] H) {X : H →L[𝕜] H} (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (V.adjoint ∘L X ∘L V) := by
  rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_adjoint, hX.adjoint_eq, comp_assoc]

/-- Isometric compression $V^* X V$ ($V^* V = 1$) preserves spectral containment in convex $I$. -/
theorem spectrum_adjoint_comp_subset_of_isometry {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] [Algebra ℝ (K →L[𝕜] K)] [IsScalarTower ℝ 𝕜 (K →L[𝕜] K)]
    (hI : Convex ℝ I) {V : K →L[𝕜] H} (hV : V.adjoint ∘L V = 1) {X : H →L[𝕜] H}
    (hX : IsSelfAdjoint X) (hspX : spectrum ℝ X ⊆ I) : spectrum ℝ (V.adjoint ∘L X ∘L V) ⊆ I := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact fun _ ht ↦ (ht (isUnit_of_subsingleton _)).elim
  · have : Nontrivial H := (subsingleton_or_nontrivial H).resolve_left fun _ ↦ by
      have := nontrivial_clm_of_nontrivial (𝕜 := 𝕜) (H := K)
      exact zero_ne_one (Subsingleton.elim V 0 ▸ hV |> fun h ↦ by rwa [comp_zero] at h)
    obtain ⟨a, b, hIcc, haX, hXb, -, -⟩ :=
      exists_Icc_subset_of_spectrum_subset hI hX hX hspX hspX
    have halg : ∀ r : ℝ, V.adjoint ∘L algebraMap ℝ (H →L[𝕜] H) r ∘L V =
        algebraMap ℝ (K →L[𝕜] K) r := fun r ↦ by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        ← IsScalarTower.algebraMap_smul 𝕜 r (1 : H →L[𝕜] H),
        ← IsScalarTower.algebraMap_smul 𝕜 r (1 : K →L[𝕜] K),
        smul_comp, comp_smul, one_def, id_comp, hV]
    exact (spectrum_subset_Icc_of_bounds (isSelfAdjoint_adjoint_comp_rclike V hX)
      (halg a ▸ conj_adjoint_mono haX V) (halg b ▸ conj_adjoint_mono hXb V)).trans hIcc

private def krylovSubspace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (A B : H →L[𝕜] H) (x : H) : ℕ → Submodule 𝕜 H
  | 0 => Submodule.span 𝕜 {x}
  | k + 1 => (krylovSubspace A B x k ⊔ (krylovSubspace A B x k).map A.toLinearMap) ⊔
      (krylovSubspace A B x k).map B.toLinearMap
private lemma krylovSubspace_mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (A B : H →L[𝕜] H) (x : H) : Monotone (krylovSubspace A B x) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left.trans le_sup_left
private instance instFiniteDimensionalKrylovSubspace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (A B : H →L[𝕜] H) (x : H) (k : ℕ) :
    FiniteDimensional 𝕜 (krylovSubspace A B x k) := by
  induction k with
  | zero => exact FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton x)
  | succ k ih =>
    let S := krylovSubspace A B x k; have : FiniteDimensional 𝕜 S := ih
    exact inferInstanceAs
      (FiniteDimensional 𝕜 ↥((S ⊔ S.map A.toLinearMap) ⊔ S.map B.toLinearMap))
private lemma subtypeL_adjoint_comp_subtypeL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (F : Submodule 𝕜 H) [CompleteSpace F] :
    F.subtypeL.adjoint ∘L F.subtypeL = 1 := by
  ext1 u; apply ext_inner_right 𝕜; intro v
  rw [comp_apply, adjoint_inner_left, one_apply_eq_self]; rfl
private lemma krylov_pow_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] (A B T : H →L[𝕜] H) (x : H) (m : ℕ) (F : Submodule 𝕜 H) [CompleteSpace F]
    (hF : krylovSubspace A B x m ≤ F)
    (hstep : ∀ k, ∀ u ∈ krylovSubspace A B x k, T u ∈ krylovSubspace A B x (k + 1)) :
    let xF : F :=
      ⟨x, hF (krylovSubspace_mono A B x (Nat.zero_le m) (Submodule.subset_span rfl))⟩
    let TF : F →L[𝕜] F := F.subtypeL.adjoint ∘L T ∘L F.subtypeL
    ∀ d ≤ m, (((TF ^ d) xF : F) : H) = (T ^ d) x ∧ (T ^ d) x ∈ krylovSubspace A B x d := by
  intro xF TF d hd; induction d with
  | zero => exact ⟨rfl, Submodule.subset_span rfl⟩
  | succ d ih =>
    obtain ⟨heq, hmem⟩ := ih (Nat.le_of_succ_le hd)
    have hTmem : T ((T ^ d) x) ∈ krylovSubspace A B x (d + 1) := hstep d _ hmem
    have hTFmem : T (F.subtypeL ((TF ^ d) xF)) ∈ F :=
      show T (((TF ^ d) xF : F) : H) ∈ F from heq ▸ hF (krylovSubspace_mono A B x hd hTmem)
    have hproj : F.subtypeL (F.subtypeL.adjoint (T (F.subtypeL ((TF ^ d) xF)))) =
        T (F.subtypeL ((TF ^ d) xF)) := by
      simpa only [comp_apply, one_apply_eq_self, Submodule.coe_subtypeL, Submodule.coe_subtype]
        using congrArg F.subtypeL (DFunLike.congr_fun (subtypeL_adjoint_comp_subtypeL F)
          ⟨_, hTFmem⟩)
    have hpF : (TF ^ (d + 1)) xF = TF ((TF ^ d) xF) := by rw [pow_succ', mul_def, comp_apply]
    have hpH : (T ^ (d + 1)) x = T ((T ^ d) x) := by rw [pow_succ', mul_def, comp_apply]
    exact ⟨hpF ▸ hpH ▸ hproj.trans (congrArg T heq), hpH ▸ hTmem⟩

private lemma abs_re_inner_cfc_krylov_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (A B T : H →L[𝕜] H) (hT : IsSelfAdjoint T)
    {a b ε : ℝ} (hIcc : Set.Icc a b ⊆ I) (hfc : ContinuousOn f I)
    (hspT : spectrum ℝ T ⊆ Set.Icc a b) (x : H) (p : Polynomial ℝ)
    (F : Submodule 𝕜 H) [CompleteSpace F] [Algebra ℝ (F →L[𝕜] F)] [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)]
    (hF : krylovSubspace A B x p.natDegree ≤ F) (hp : ∀ t ∈ Set.Icc a b, |f t - p.eval t| ≤ ε)
    (hstep : ∀ k, ∀ u ∈ krylovSubspace A B x k, T u ∈ krylovSubspace A B x (k + 1)) :
    let xF : F :=
      ⟨x, hF (krylovSubspace_mono A B x (Nat.zero_le p.natDegree) (Submodule.subset_span rfl))⟩
    let TF : F →L[𝕜] F := F.subtypeL.adjoint ∘L T ∘L F.subtypeL
    spectrum ℝ TF ⊆ I ∧
      |RCLike.re ⟪cfc f T x, x⟫_𝕜 - RCLike.re ⟪cfc f TF xF, xF⟫_𝕜| ≤ 2 * (ε * ‖x‖ ^ 2) := by
  intro xF TF
  have hTF : IsSelfAdjoint TF := isSelfAdjoint_adjoint_comp_rclike F.subtypeL hT
  have hspTF : spectrum ℝ TF ⊆ Set.Icc a b :=
    spectrum_adjoint_comp_subset_of_isometry (convex_Icc a b) (subtypeL_adjoint_comp_subtypeL F)
      hT hspT
  have hvec : ((cfc p.eval TF xF : F) : H) = cfc p.eval T x := by
    change F.subtype (cfc p.eval TF xF) = cfc p.eval T x
    rw [cfc_polynomial p TF hTF, cfc_polynomial p T hT, Polynomial.aeval_eq_sum_range,
      Polynomial.aeval_eq_sum_range, sum_apply, sum_apply, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [← IsScalarTower.algebraMap_smul 𝕜 (p.coeff d) (TF ^ d),
      ← IsScalarTower.algebraMap_smul 𝕜 (p.coeff d) (T ^ d), smul_apply, smul_apply, map_smul]
    exact congrArg (algebraMap ℝ 𝕜 (p.coeff d) • ·)
      (krylov_pow_eq A B T x p.natDegree F hF hstep d (Finset.mem_range_succ_iff.mp hd)).1
  have hEq : RCLike.re ⟪cfc p.eval TF xF, xF⟫_𝕜 = RCLike.re ⟪cfc p.eval T x, x⟫_𝕜 :=
    congrArg (fun u ↦ RCLike.re ⟪u, x⟫_𝕜) hvec
  have hb1 := abs_re_inner_cfc_sub_le hT (hfc.mono (hspT.trans hIcc)) p.continuous.continuousOn
    (fun t ht ↦ hp t (hspT ht)) x
  have hb2 := abs_re_inner_cfc_sub_le hTF (hfc.mono (hspTF.trans hIcc)) p.continuous.continuousOn
    (fun t ht ↦ hp t (hspTF ht)) xF
  change |RCLike.re ⟪cfc f TF xF, xF⟫_𝕜 - RCLike.re ⟪cfc p.eval TF xF, xF⟫_𝕜| ≤ ε * ‖x‖ ^ 2 at hb2
  refine ⟨hspTF.trans hIcc, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [(abs_le.mp hb1).1, (abs_le.mp hb1).2, (abs_le.mp hb2).1, (abs_le.mp hb2).2]

/-- Continuous operator monotone functions on convex $I$ preserve $A \le B \implies f(A) \le f(B)$
on arbitrary complete Hilbert spaces over `𝕜`. -/
theorem OperatorMonotoneOn.cfc_le_cfc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (hf : OperatorMonotoneOn 𝕜 I f) (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) (hAB : A ≤ B) : cfc f A ≤ cfc f B := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact le_of_eq (Subsingleton.elim _ _)
  · obtain ⟨a, b, hIcc, haA, hAb, haB, hBb⟩ :=
      exists_Icc_subset_of_spectrum_subset hI hA hB hspA hspB
    rw [le_iff_re_inner_le_rclike IsSelfAdjoint.cfc IsSelfAdjoint.cfc]; intro x
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    by_cases hx : ‖x‖ = 0
    · rw [norm_eq_zero] at hx; subst hx; simpa using hδ.le
    set ε := δ / (4 * ‖x‖ ^ 2)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f (hfc.mono hIcc) ε
      (div_pos hδ (mul_pos (by norm_num) (sq_pos_of_ne_zero hx)))
    have hp' : ∀ t ∈ Set.Icc a b, |f t - p.eval t| ≤ ε := fun t ht ↦
      (abs_sub_comm (p.eval t) (f t) ▸ hp t ht).le
    let F := krylovSubspace A B x p.natDegree
    have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
    let : Algebra ℝ (F →L[𝕜] F) := realAlgebra
    have : IsScalarTower ℝ 𝕜 (F →L[𝕜] F) := realIsScalarTower
    obtain ⟨hspAF, hbA⟩ := abs_re_inner_cfc_krylov_sub_le A B A hA hIcc hfc
      (spectrum_subset_Icc_of_bounds hA haA hAb) x p F le_rfl hp' fun _ u hu ↦
        Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, hu, rfl⟩)
    obtain ⟨hspBF, hbB⟩ := abs_re_inner_cfc_krylov_sub_le A B B hB hIcc hfc
      (spectrum_subset_Icc_of_bounds hB haB hBb) x p F le_rfl hp' fun _ u hu ↦
        Submodule.mem_sup_right ⟨u, hu, rfl⟩
    have hfin := re_inner_le_of_le_op (hf.cfc_le_cfc_of_finiteDimensional
      (isSelfAdjoint_adjoint_comp_rclike F.subtypeL hA)
      (isSelfAdjoint_adjoint_comp_rclike F.subtypeL hB)
      hspAF hspBF (conj_adjoint_mono hAB F.subtypeL))
      ⟨x, krylovSubspace_mono A B x (Nat.zero_le p.natDegree) (Submodule.subset_span rfl)⟩
    have h4ε : 4 * (ε * ‖x‖ ^ 2) = δ := by dsimp [ε]; field_simp
    linarith [(abs_le.mp hbA).2, (abs_le.mp hbB).1]

/-- Continuous operator antitone functions on convex $I$ reverse $A \le B \implies f(B) \le f(A)$
on arbitrary complete Hilbert spaces over `𝕜`. -/
theorem OperatorAntitoneOn.cfc_le_cfc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (hf : OperatorAntitoneOn 𝕜 I f) (hI : Convex ℝ I)
    (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) (hAB : A ≤ B) : cfc f B ≤ cfc f A := by
  simpa only [Pi.neg_def, cfc_neg, neg_le_neg_iff] using
    hf.neg.cfc_le_cfc hI hfc.neg hA hB hspA hspB hAB

private lemma cfc_midpoint_le_of_euclidean_midpoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    (hmid : ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
        cfc f ((2⁻¹ : ℝ) • (A + B)) ≤ (2⁻¹ : ℝ) • (cfc f A + cfc f B))
    {A B : E →L[𝕜] E} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) :
    cfc f ((2⁻¹ : ℝ) • (A + B)) ≤ (2⁻¹ : ℝ) • (cfc f A + cfc f B) := by
  let e := (stdOrthonormalBasis 𝕜 E).repr
  rw [← conjStarAlgEquiv_le_iff e, ← cfc_conjStarAlgEquiv e, conjStarAlgEquiv_real_smul e,
    map_add, conjStarAlgEquiv_real_smul e, map_add, ← cfc_conjStarAlgEquiv e,
    ← cfc_conjStarAlgEquiv e]
  exact hmid (Module.finrank 𝕜 E) _ _ (hA.map e.conjStarAlgEquiv) (hB.map e.conjStarAlgEquiv)
    ((spectrum_conjStarAlgEquiv e A).trans_subset hspA)
    ((spectrum_conjStarAlgEquiv e B).trans_subset hspB)

private lemma cfc_convex_le_of_midpoint_finiteDimensional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (hI : Convex ℝ I) (hfc : ContinuousOn f I)
    (hmid : ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
      IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
        cfc f ((2⁻¹ : ℝ) • (A + B)) ≤ (2⁻¹ : ℝ) • (cfc f A + cfc f B))
    {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    cfc f (u • A + v • B) ≤ u • cfc f A + v • cfc f B := by
  have hmidH : ∀ (X Y : H →L[𝕜] H), IsSelfAdjoint X → IsSelfAdjoint Y →
      spectrum ℝ X ⊆ I → spectrum ℝ Y ⊆ I →
        cfc f ((2⁻¹ : ℝ) • (X + Y)) ≤ (2⁻¹ : ℝ) • (cfc f X + cfc f Y) := by
    intro X Y hX hY hspX hspY
    rcases subsingleton_or_nontrivial H with _ | _
    · exact le_of_eq (Subsingleton.elim _ _)
    · obtain ⟨a, b, hIcc, haX, hXb, haY, hYb⟩ :=
        exists_Icc_subset_of_spectrum_subset hI hX hY hspX hspY
      set C := (2⁻¹ : ℝ) • (X + Y)
      have hspX_Icc := spectrum_subset_Icc_of_bounds hX haX hXb
      have hspY_Icc := spectrum_subset_Icc_of_bounds hY haY hYb
      rw [le_iff_re_inner_le_rclike IsSelfAdjoint.cfc
        (isSelfAdjoint_real_smul 2⁻¹ (IsSelfAdjoint.cfc.add IsSelfAdjoint.cfc))]
      intro x; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      by_cases hx : ‖x‖ = 0
      · rw [norm_eq_zero] at hx; subst hx; simpa using hδ.le
      set ε := δ / (4 * ‖x‖ ^ 2)
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f (hfc.mono hIcc) ε
        (div_pos hδ (mul_pos (by norm_num) (sq_pos_of_ne_zero hx)))
      have hp' : ∀ r ∈ Set.Icc a b, |f r - p.eval r| ≤ ε := fun r hr ↦
        (abs_sub_comm (p.eval r) (f r) ▸ hp r hr).le
      let F := krylovSubspace X Y x p.natDegree
      have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
      let : Algebra ℝ (F →L[𝕜] F) := realAlgebra
      have : IsScalarTower ℝ 𝕜 (F →L[𝕜] F) := realIsScalarTower
      obtain ⟨hspXF, hbX⟩ := abs_re_inner_cfc_krylov_sub_le X Y X hX hIcc hfc hspX_Icc x p F le_rfl
        hp' fun _ u hu ↦ Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, hu, rfl⟩)
      obtain ⟨hspYF, hbY⟩ := abs_re_inner_cfc_krylov_sub_le X Y Y hY hIcc hfc hspY_Icc x p F le_rfl
        hp' fun _ u hu ↦ Submodule.mem_sup_right ⟨u, hu, rfl⟩
      obtain ⟨_, hbC⟩ := abs_re_inner_cfc_krylov_sub_le X Y C
        (isSelfAdjoint_real_smul 2⁻¹ (hX.add hY)) hIcc hfc
        (spectrum_midpoint_subset (convex_Icc a b) hX hY hspX_Icc hspY_Icc) x p F le_rfl hp'
        fun _ u hu ↦ by
          dsimp [C]
          rw [← IsScalarTower.algebraMap_smul 𝕜 (2⁻¹ : ℝ) (X + Y), smul_apply, add_apply]
          exact Submodule.smul_mem _ _ (Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, hu, rfl⟩))
            (Submodule.mem_sup_right ⟨u, hu, rfl⟩))
      have hCF : (2⁻¹ : ℝ) • (F.subtypeL.adjoint ∘L X ∘L F.subtypeL +
          F.subtypeL.adjoint ∘L Y ∘L F.subtypeL) = F.subtypeL.adjoint ∘L C ∘L F.subtypeL := by
        dsimp [C]; rw [← IsScalarTower.algebraMap_smul 𝕜 (2⁻¹ : ℝ) (X + Y),
          ← IsScalarTower.algebraMap_smul 𝕜 (2⁻¹ : ℝ) _, smul_comp, comp_smul]
        congr 1; ext y; simp only [add_apply, comp_apply, map_add]
      have hfin := re_inner_le_of_le_op (cfc_midpoint_le_of_euclidean_midpoint hmid
        (isSelfAdjoint_adjoint_comp_rclike F.subtypeL hX)
        (isSelfAdjoint_adjoint_comp_rclike F.subtypeL hY) hspXF hspYF)
        ⟨x, krylovSubspace_mono X Y x (Nat.zero_le p.natDegree) (Submodule.subset_span rfl)⟩
      rw [hCF, smul_add, re_inner_real_smul_add_smul] at hfin
      rw [smul_add, re_inner_real_smul_add_smul]
      have h4ε : 4 * (ε * ‖x‖ ^ 2) = δ := by dsimp [ε]; field_simp
      linarith [(abs_le.mp hbC).2, (abs_le.mp hbX).1, (abs_le.mp hbY).1]
  have hdyadic : ∀ (n k : ℕ), k ≤ 2 ^ n →
      let t : ℝ := (k : ℝ) / 2 ^ n
      cfc f ((1 - t) • A + t • B) ≤ (1 - t) • cfc f A + t • cfc f B := by
    intro n; induction n with
    | zero => intro k hk; rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp
    | succ n ih =>
      intro k hk; set t : ℝ := (k : ℝ) / 2 ^ (n + 1)
      have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
      by_cases hk1 : k ≤ 2 ^ n
      · let t' : ℝ := (k : ℝ) / 2 ^ n
        have ht'_le : t' ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk1)
        have hc1 : (1 - t : ℝ) = (2⁻¹ : ℝ) + 2⁻¹ * (1 - t') := by
          dsimp [t, t']; push_cast [pow_succ]; field_simp; ring
        have hc2 : t = (2⁻¹ : ℝ) * t' := by dsimp [t, t']; push_cast [pow_succ]; field_simp
        have hcombo : (1 - t) • A + t • B = (2⁻¹ : ℝ) • (A + ((1 - t') • A + t' • B)) := by
          rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, ← hc1, ← hc2]
        have hrhs : (1 - t) • cfc f A + t • cfc f B =
            (2⁻¹ : ℝ) • (cfc f A + ((1 - t') • cfc f A + t' • cfc f B)) := by
          rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, ← hc1, ← hc2]
        have hstep := hmidH A ((1 - t') • A + t' • B) hA
          ((isSelfAdjoint_real_smul (1 - t') hA).add (isSelfAdjoint_real_smul t' hB)) hspA
          (spectrum_convex_combo_subset_rclike hI hA hB hspA hspB
            (sub_nonneg.mpr ht'_le) (by positivity) (sub_add_cancel 1 t'))
        exact (hcombo ▸ hstep).trans (hrhs ▸ real_smul_le_real_smul_of_nonneg (by positivity)
          (add_le_add le_rfl (ih k hk1)))
      · have hk_ge : 2 ^ n ≤ k := by omega
        let k' : ℕ := k - 2 ^ n; have hk' : k' ≤ 2 ^ n := by omega
        let t' : ℝ := (k' : ℝ) / 2 ^ n
        have ht'_le : t' ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk')
        have hkc : (k' : ℝ) = (k : ℝ) - 2 ^ n := (Nat.cast_sub hk_ge).trans (by push_cast; rfl)
        have hc1 : (1 - t : ℝ) = (2⁻¹ : ℝ) * (1 - t') := by
          dsimp [t, t']; rw [hkc]; push_cast [pow_succ]; field_simp; ring
        have hc2 : t = (2⁻¹ : ℝ) * t' + 2⁻¹ := by
          dsimp [t, t']; rw [hkc]; push_cast [pow_succ]; field_simp; ring
        have hcombo : (1 - t) • A + t • B = (2⁻¹ : ℝ) • (((1 - t') • A + t' • B) + B) := by
          rw [smul_add, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, ← hc1, ← hc2]
        have hrhs : (1 - t) • cfc f A + t • cfc f B =
            (2⁻¹ : ℝ) • (((1 - t') • cfc f A + t' • cfc f B) + cfc f B) := by
          rw [smul_add, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, ← hc1, ← hc2]
        have hstep := hmidH ((1 - t') • A + t' • B) B
          ((isSelfAdjoint_real_smul (1 - t') hA).add (isSelfAdjoint_real_smul t' hB)) hB
          (spectrum_convex_combo_subset_rclike hI hA hB hspA hspB
            (sub_nonneg.mpr ht'_le) (by positivity) (sub_add_cancel 1 t')) hspB
        exact (hcombo ▸ hstep).trans (hrhs ▸ real_smul_le_real_smul_of_nonneg (by positivity)
          (add_le_add (ih k' hk') le_rfl))
  rcases subsingleton_or_nontrivial H with _ | _
  · exact le_of_eq (Subsingleton.elim _ _)
  · obtain ⟨a, b, hIcc, haA, hAb, haB, hBb⟩ :=
      exists_Icc_subset_of_spectrum_subset hI hA hB hspA hspB
    have hspA_Icc := spectrum_subset_Icc_of_bounds hA haA hAb
    have hspB_Icc := spectrum_subset_Icc_of_bounds hB haB hBb
    have huv_eq : u = 1 - v := by linarith
    subst huv_eq; have hv1 : v ≤ 1 := by linarith
    have hsp_combo : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        spectrum ℝ ((1 - t) • A + t • B) ⊆ Set.Icc a b := fun t ht ↦
      spectrum_convex_combo_subset_rclike (convex_Icc a b) hA hB hspA_Icc hspB_Icc
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hCsa : ∀ t : ℝ, IsSelfAdjoint ((1 - t) • A + t • B) := fun t ↦
      (isSelfAdjoint_real_smul (1 - t) hA).add (isSelfAdjoint_real_smul t hB)
    rw [le_iff_re_inner_le_rclike IsSelfAdjoint.cfc
      ((isSelfAdjoint_real_smul (1 - v) IsSelfAdjoint.cfc).add
        (isSelfAdjoint_real_smul v IsSelfAdjoint.cfc))]
    intro x; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    by_cases hx : ‖x‖ = 0
    · rw [norm_eq_zero] at hx; subst hx; simpa using hδ.le
    set ε := δ / (4 * ‖x‖ ^ 2)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn a b f (hfc.mono hIcc) ε
      (div_pos hδ (mul_pos (by norm_num) (sq_pos_of_ne_zero hx)))
    have hp' : ∀ r ∈ Set.Icc a b, |f r - p.eval r| ≤ ε := fun r hr ↦
      (abs_sub_comm (p.eval r) (f r) ▸ hp r hr).le
    let T : ℝ → (H →L[𝕜] H) := fun t ↦ (1 - t) • A + t • B
    have hT_cont : Continuous T := by
      have hTeq : T = fun t ↦ (RCLike.ofReal (1 - t) : 𝕜) • A + (RCLike.ofReal t : 𝕜) • B :=
        funext fun t ↦ by
          dsimp [T]; rw [← RCLike.algebraMap_eq_ofReal, IsScalarTower.algebraMap_smul,
            IsScalarTower.algebraMap_smul]
      have hcA : Continuous (fun _ : ℝ ↦ A) := continuous_const
      have hcB : Continuous (fun _ : ℝ ↦ B) := continuous_const
      rw [hTeq]
      exact (((RCLike.continuous_ofReal (K := 𝕜)).comp (continuous_const.sub continuous_id)).smul
        hcA).add (((RCLike.continuous_ofReal (K := 𝕜)).comp continuous_id).smul hcB)
    let ψ : ℝ → ℝ := fun t ↦ RCLike.re ⟪cfc p.eval (T t) x, x⟫_𝕜
    have hψ_cont : Continuous ψ := by
      have haeval_cont : Continuous (fun t : ℝ ↦ Polynomial.aeval (T t) p) := by
        have hsum : ∀ s : Finset ℕ, Continuous (fun t : ℝ ↦
            ∑ i ∈ s, algebraMap ℝ 𝕜 (p.coeff i) • (T t) ^ i) := fun s ↦ by
          classical induction s using Finset.induction with
          | empty => simpa only [Finset.sum_empty] using continuous_const
          | @insert i s hi ihs =>
            simp only [Finset.sum_insert hi]
            have hci : Continuous (fun _ : ℝ ↦ algebraMap ℝ 𝕜 (p.coeff i)) := continuous_const
            exact (hci.smul (hT_cont.pow i)).add ihs
        have heq : (fun t : ℝ ↦ Polynomial.aeval (T t) p) = fun t ↦
            ∑ i ∈ Finset.range (p.natDegree + 1), algebraMap ℝ 𝕜 (p.coeff i) • (T t) ^ i := by
          ext1 t; rw [Polynomial.aeval_eq_sum_range]
          exact Finset.sum_congr rfl fun i _ ↦ (IsScalarTower.algebraMap_smul 𝕜 _ _).symm
        exact heq ▸ hsum (Finset.range (p.natDegree + 1))
      have hfun : ψ = fun t ↦ RCLike.re ⟪(Polynomial.aeval (T t) p) x, x⟫_𝕜 :=
        funext fun t ↦ by dsimp [ψ]; rw [cfc_polynomial p (T t) (hCsa t)]
      rw [hfun]; exact RCLike.continuous_re.comp
        (((ContinuousLinearMap.apply 𝕜 H x).continuous.comp haeval_cont).inner continuous_const)
    let φ : ℝ → ℝ := fun t ↦
      (1 - t) * RCLike.re ⟪cfc f A x, x⟫_𝕜 + t * RCLike.re ⟪cfc f B x, x⟫_𝕜
    have hφ_cont : Continuous φ :=
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    obtain ⟨η₁, hη₁, hball₁⟩ :=
      Metric.continuousAt_iff.mp hψ_cont.continuousAt (δ / 4) (by positivity)
    obtain ⟨η₂, hη₂, hball₂⟩ :=
      Metric.continuousAt_iff.mp hφ_cont.continuousAt (δ / 4) (by positivity)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hη₁ hη₂) (by norm_num : (2⁻¹ : ℝ) < 1)
    let k : ℕ := Nat.floor (v * 2 ^ n); have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have hk_le : k ≤ 2 ^ n := Nat.floor_le_of_le (by
      have h2n : v * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hv1 hpow.le
      push_cast; linarith)
    let t : ℝ := (k : ℝ) / 2 ^ n
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hk_le)⟩
    have ht_le_v : t ≤ v := (div_le_iff₀ hpow).mpr (Nat.floor_le (by positivity))
    have hv_lt_t : v - t < (2⁻¹ : ℝ) ^ n := by
      have h2 : v * 2 ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one (v * 2 ^ n)
      dsimp [t]; rw [inv_pow, inv_eq_one_div, sub_lt_iff_lt_add, add_comm, ← add_div,
        lt_div_iff₀ hpow]; linarith
    have hdist_lt : dist t v < min η₁ η₂ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht_le_v)]
      exact hv_lt_t.trans hn
    have hψ_close : |ψ t - ψ v| < δ / 4 :=
      Real.dist_eq _ _ ▸ hball₁ (hdist_lt.trans_le (min_le_left _ _))
    have hφ_close : |φ t - φ v| < δ / 4 :=
      Real.dist_eq _ _ ▸ hball₂ (hdist_lt.trans_le (min_le_right _ _))
    have happrox_v := abs_re_inner_cfc_sub_le (hCsa v)
      (hfc.mono ((hsp_combo v ⟨hv, hv1⟩).trans hIcc)) p.continuous.continuousOn
      (fun r hr ↦ hp' r (hsp_combo v ⟨hv, hv1⟩ hr)) x
    have happrox_t := abs_re_inner_cfc_sub_le (hCsa t)
      (hfc.mono ((hsp_combo t ht_mem).trans hIcc)) p.continuous.continuousOn
      (fun r hr ↦ hp' r (hsp_combo t ht_mem hr)) x
    have hdy := re_inner_le_of_le_op (hdyadic n k hk_le) x
    rw [re_inner_real_smul_add_smul] at hdy; rw [re_inner_real_smul_add_smul]
    have h4ε : 4 * (ε * ‖x‖ ^ 2) = δ := by dsimp [ε]; field_simp
    change |RCLike.re ⟪cfc f (T v) x, x⟫_𝕜 - ψ v| ≤ ε * ‖x‖ ^ 2 at happrox_v
    change |RCLike.re ⟪cfc f (T t) x, x⟫_𝕜 - ψ t| ≤ ε * ‖x‖ ^ 2 at happrox_t
    change RCLike.re ⟪cfc f (T t) x, x⟫_𝕜 ≤ φ t at hdy
    linarith [(abs_le.mp happrox_v).2, (abs_le.mp happrox_t).1,
      (abs_lt.mp hψ_close).1, (abs_lt.mp hφ_close).2]

/-- Continuous functions on convex $I$ are operator convex if and only if they are midpoint
operator convex. -/
theorem operatorConvexOn_iff_midpoint (hI : Convex ℝ I) (hfc : ContinuousOn f I) :
    OperatorConvexOn 𝕜 I f ↔
      ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
        IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
          cfc f ((2⁻¹ : ℝ) • (A + B)) ≤ (2⁻¹ : ℝ) • (cfc f A + cfc f B) := by
  refine ⟨fun hf d A B hA hB hspA hspB ↦ ?_, fun hmid ↦ ?_⟩
  · simpa only [smul_add] using hf.2 d A B hA hB hspA hspB
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  · refine ⟨hI, fun d A B hA hB hspA hspB a b ha hb hab ↦ ?_⟩
    exact cfc_convex_le_of_midpoint_finiteDimensional hI hfc hmid hA hB hspA hspB ha hb hab

/-- Continuous functions on convex $I$ are operator concave if and only if they are midpoint
operator concave. -/
theorem operatorConcaveOn_iff_midpoint (hI : Convex ℝ I) (hfc : ContinuousOn f I) :
    OperatorConcaveOn 𝕜 I f ↔
      ∀ (d : ℕ) (A B : EuclideanSpace 𝕜 (Fin d) →L[𝕜] EuclideanSpace 𝕜 (Fin d)),
        IsSelfAdjoint A → IsSelfAdjoint B → spectrum ℝ A ⊆ I → spectrum ℝ B ⊆ I →
          (2⁻¹ : ℝ) • (cfc f A + cfc f B) ≤ cfc f ((2⁻¹ : ℝ) • (A + B)) := by
  rw [operatorConcaveOn_iff_neg, operatorConvexOn_iff_midpoint hI hfc.neg]
  simp only [Pi.neg_def, cfc_neg, ← neg_add, smul_neg, neg_le_neg_iff]

/-- Continuous operator convex functions on $I$ satisfy $f(a A + b B) \le a f(A) + b f(B)$ on
arbitrary complete Hilbert spaces over `𝕜`. -/
theorem OperatorConvexOn.cfc_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (hf : OperatorConvexOn 𝕜 I f)
    (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    cfc f (a • A + b • B) ≤ a • cfc f A + b • cfc f B :=
  cfc_convex_le_of_midpoint_finiteDimensional hf.convex hfc
    (fun d A B hA hB hspA hspB ↦ by
      simpa only [smul_add] using hf.2 d A B hA hB hspA hspB
        (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
    hA hB hspA hspB ha hb hab

/-- Continuous operator concave functions on $I$ satisfy $a f(A) + b f(B) \le f(a A + b B)$ on
arbitrary complete Hilbert spaces over `𝕜`. -/
theorem OperatorConcaveOn.le_cfc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (hf : OperatorConcaveOn 𝕜 I f)
    (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • cfc f A + b • cfc f B ≤ cfc f (a • A + b • B) := by
  simpa only [Pi.neg_def, cfc_neg, smul_neg, ← neg_add, neg_le_neg_iff] using
    hf.neg.cfc_le hfc.neg hA hB hspA hspB ha hb hab

/-- Continuous operator convex functions on $I$ satisfy midpoint operator convexity on
arbitrary complete Hilbert spaces over `𝕜`. -/
theorem OperatorConvexOn.cfc_midpoint_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (hf : OperatorConvexOn 𝕜 I f)
    (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) :
    cfc f ((2⁻¹ : ℝ) • (A + B)) ≤ (2⁻¹ : ℝ) • (cfc f A + cfc f B) := by
  simpa only [smul_add] using
    hf.cfc_le hfc hA hB hspA hspB (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)

/-- Continuous operator concave functions on $I$ satisfy midpoint operator concavity on
arbitrary complete Hilbert spaces over `𝕜`. -/
theorem OperatorConcaveOn.le_cfc_midpoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)]
    [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)] (hf : OperatorConcaveOn 𝕜 I f)
    (hfc : ContinuousOn f I) {A B : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hspA : spectrum ℝ A ⊆ I) (hspB : spectrum ℝ B ⊆ I) :
    (2⁻¹ : ℝ) • (cfc f A + cfc f B) ≤ cfc f ((2⁻¹ : ℝ) • (A + B)) := by
  simpa only [Pi.neg_def, cfc_neg, ← neg_add, smul_neg, neg_le_neg_iff] using
    hf.neg.cfc_midpoint_le hfc.neg hA hB hspA hspB
end Lifting

/-! ### Concrete operator monotone and operator convex benchmarks -/

section ConcreteFunctions
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma mul_conj_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {W X Y : E →L[𝕜] E} (hW : IsSelfAdjoint W) (hXY : X ≤ Y) :
    W * X * W ≤ W * Y * W := by
  have h : W.adjoint * (X * W) ≤ W.adjoint * (Y * W) := conj_adjoint_mono hXY W
  rwa [hW.adjoint_eq, ← mul_assoc, ← mul_assoc] at h
private lemma isUnit_of_spectrum_Ioi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {A : E →L[𝕜] E} (hA : IsSelfAdjoint A) (hsp : spectrum ℝ A ⊆ Set.Ioi 0) :
    IsUnit A ∧ 0 ≤ A ∧ IsUnit (CFC.sqrt A) := by
  have hpos : 0 ≤ A := by
    simpa only [map_zero] using algebraMap_le_of_le_spectrum (fun t ht ↦ (hsp ht).le) hA
  have huA : IsUnit A := (spectrum.zero_notMem_iff ℝ).mp fun h0 ↦ lt_irrefl 0 (hsp h0)
  let uA := huA.unit; let S := CFC.sqrt A; let Ainv : E →L[𝕜] E := ↑uA⁻¹
  have hSS : S * S = uA := (CFC.sqrt_mul_sqrt_self A hpos).trans huA.unit_spec.symm
  have hL : (Ainv * S) * S = 1 := by rw [mul_assoc, hSS, uA.inv_mul]
  have hR : S * (S * Ainv) = 1 := by rw [← mul_assoc, hSS, uA.mul_inv]
  exact ⟨huA, hpos, ⟨⟨S, S * Ainv, hR, left_inv_eq_right_inv hL hR ▸ hL⟩, rfl⟩⟩
private lemma exists_sqrt_inv_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {A : E →L[𝕜] E} (hA : IsSelfAdjoint A) (hspA : spectrum ℝ A ⊆ Set.Ioi 0) :
    ∃ S Sinv : E →L[𝕜] E, Sinv * S = 1 ∧ S * Sinv = 1 ∧ IsSelfAdjoint Sinv ∧
      Sinv * A * Sinv = 1 ∧ Sinv * Sinv = cfc (fun t : ℝ ↦ t⁻¹) A := by
  obtain ⟨huA, hA0, huS⟩ := isUnit_of_spectrum_Ioi hA hspA
  let uA := huA.unit; let uS := huS.unit
  let S : E →L[𝕜] E := uS; let Sinv : E →L[𝕜] E := ↑uS⁻¹; let Ainv : E →L[𝕜] E := ↑uA⁻¹
  have hAu : (uA : E →L[𝕜] E) = A := huA.unit_spec; have hSu : S = CFC.sqrt A := huS.unit_spec
  have hSS1 : Sinv * S = 1 := uS.inv_mul; have hSS2 : S * Sinv = 1 := uS.mul_inv
  have hSsa : IsSelfAdjoint S :=
    hSu ▸ (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint
  have hSinv_sa : IsSelfAdjoint Sinv := isSelfAdjoint_iff.mpr <|
    left_inv_eq_right_inv (by rw [← hSsa.star_eq, ← star_mul, hSS2, star_one]) hSS2
  have hSS : S * S = A := hSu ▸ CFC.sqrt_mul_sqrt_self A hA0
  have h1 : Sinv * A * Sinv = 1 := by rw [← hSS, ← mul_assoc, hSS1, one_mul, hSS2]
  have hr : Sinv * Sinv = cfc (fun t : ℝ ↦ t⁻¹) A := by
    rw [← hAu, cfc_inv_id uA (hAu ▸ hA)]
    calc Sinv * Sinv = (Sinv * Sinv) * (A * Ainv) := by rw [← hAu, uA.mul_inv, mul_one]
      _ = Sinv * (Sinv * S) * S * Ainv := by rw [← hSS]; simp only [mul_assoc]
      _ = Ainv := by rw [hSS1, mul_one, hSS1, one_mul]
  exact ⟨S, Sinv, hSS1, hSS2, hSinv_sa, h1, hr⟩
private lemma cfc_inv_conj_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    {S Sinv X : E →L[𝕜] E} (hSS1 : Sinv * S = 1) (hSS2 : S * Sinv = 1)
    (hSinv : IsSelfAdjoint Sinv) (hX : IsSelfAdjoint X) (hspX : spectrum ℝ X ⊆ Set.Ioi 0) :
    IsSelfAdjoint (Sinv * X * Sinv) ∧ spectrum ℝ (Sinv * X * Sinv) ⊆ Set.Ioi 0 ∧
      cfc (fun t : ℝ ↦ t⁻¹) (Sinv * X * Sinv) = S * cfc (fun t : ℝ ↦ t⁻¹) X * S ∧
      Sinv * (S * cfc (fun t : ℝ ↦ t⁻¹) X * S) * Sinv = cfc (fun t : ℝ ↦ t⁻¹) X := by
  obtain ⟨huX, hX0, -⟩ := isUnit_of_spectrum_Ioi hX hspX
  let uX := huX.unit; have hXu : (uX : E →L[𝕜] E) = X := huX.unit_spec
  let Xinv : E →L[𝕜] E := ↑uX⁻¹
  have hcfcX : cfc (fun t : ℝ ↦ t⁻¹) X = Xinv := by rw [← hXu, cfc_inv_id uX (hXu ▸ hX)]
  let T : E →L[𝕜] E := Sinv * X * Sinv
  have hTsa : IsSelfAdjoint T := by
    change IsSelfAdjoint (Sinv ∘L (X ∘L Sinv))
    nth_rw 1 [← hSinv.adjoint_eq]; exact isSelfAdjoint_adjoint_comp_rclike Sinv hX
  have hmulR : T * (S * Xinv * S) = 1 := by
    calc (Sinv * X * Sinv) * (S * Xinv * S)
        = Sinv * X * (Sinv * S) * Xinv * S := by simp only [mul_assoc]
      _ = Sinv * (X * Xinv) * S := by rw [hSS1, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [← hXu, uX.mul_inv, mul_one, hSS1]
  have hmulL : (S * Xinv * S) * T = 1 := by
    calc (S * Xinv * S) * (Sinv * X * Sinv)
        = S * Xinv * (S * Sinv) * X * Sinv := by simp only [mul_assoc]
      _ = S * (Xinv * X) * Sinv := by rw [hSS2, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [← hXu, uX.inv_mul, mul_one, hSS2]
  let uT : (E →L[𝕜] E)ˣ := ⟨T, S * Xinv * S, hmulR, hmulL⟩
  have hT0 : 0 ≤ T := by simpa only [mul_zero, zero_mul] using mul_conj_mono hSinv hX0
  have hspT : spectrum ℝ T ⊆ Set.Ioi 0 := fun t ht ↦
    lt_of_le_of_ne ((algebraMap_le_iff_le_spectrum hTsa).mp (by simpa using hT0) t ht) fun h0 ↦
      (spectrum.zero_notMem_iff ℝ).mpr ⟨uT, rfl⟩ (h0 ▸ ht)
  have hback : Sinv * (S * Xinv * S) * Sinv = Xinv := by
    calc Sinv * (S * Xinv * S) * Sinv = (Sinv * S) * Xinv * (S * Sinv) := by simp only [mul_assoc]
      _ = Xinv := by rw [hSS1, hSS2, one_mul, mul_one]
  refine ⟨hTsa, hspT, ?_, hcfcX ▸ hback⟩; rw [hcfcX]; exact cfc_inv_id uT hTsa

/-- The reciprocal function $x \mapsto x^{-1}$ is operator antitone on $(0, \infty)$. -/
theorem operatorAntitoneOn_inv : OperatorAntitoneOn 𝕜 (Set.Ioi 0) (fun x ↦ x⁻¹) := by
  intro d; let E := EuclideanSpace 𝕜 (Fin d)
  intro (A : E →L[𝕜] E) (B : E →L[𝕜] E) hA hB hspA hspB hAB
  obtain ⟨S, Sinv, hSS1, hSS2, hSinv, h1A, hrA⟩ := exists_sqrt_inv_conj hA hspA
  obtain ⟨hTsa, -, hTinv, hlB⟩ := cfc_inv_conj_eq hSS1 hSS2 hSinv hB hspB
  let T : E →L[𝕜] E := Sinv * B * Sinv
  have hspT : ∀ t ∈ spectrum ℝ T, 1 ≤ t := (algebraMap_le_iff_le_spectrum hTsa).mp
    (by simpa only [map_one] using h1A ▸ mul_conj_mono hSinv hAB)
  have hTinv_le : S * cfc (fun t : ℝ ↦ t⁻¹) B * S ≤ 1 := by
    rw [← hTinv, ← map_one (algebraMap ℝ (E →L[𝕜] E)), ← cfc_const 1 T hTsa]
    exact cfc_mono (fun t ht ↦ inv_le_one_of_one_le₀ (hspT t ht))
      (continuousOn_inv₀.mono fun t ht ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [hspT t ht])) continuousOn_const
  simpa only [hlB, mul_one, hrA] using mul_conj_mono hSinv hTinv_le

/-- The negated reciprocal $x \mapsto -x^{-1}$ is operator monotone on $(0, \infty)$. -/
theorem operatorMonotoneOn_neg_inv : OperatorMonotoneOn 𝕜 (Set.Ioi 0) (fun x ↦ -x⁻¹) :=
  operatorAntitoneOn_inv.neg

/-- The reciprocal function $x \mapsto x^{-1}$ is operator convex on $(0, \infty)$. -/
theorem operatorConvexOn_inv : OperatorConvexOn 𝕜 (Set.Ioi 0) (fun x ↦ x⁻¹) := by
  refine ⟨convex_Ioi 0, fun d A B hA hB hspA hspB a b ha hb hab ↦ ?_⟩
  let E := EuclideanSpace 𝕜 (Fin d); set C : E →L[𝕜] E := a • A + b • B
  have hC : IsSelfAdjoint C := (isSelfAdjoint_real_smul a hA).add (isSelfAdjoint_real_smul b hB)
  have hspC : spectrum ℝ C ⊆ Set.Ioi 0 :=
    spectrum_convex_combo_subset_rclike (convex_Ioi 0) hA hB hspA hspB ha hb hab
  obtain ⟨S, Sinv, hSS1, hSS2, hSinv, h1A, hrA⟩ := exists_sqrt_inv_conj hA hspA
  obtain ⟨hTsa, hspT, hTinv, hrB⟩ := cfc_inv_conj_eq hSS1 hSS2 hSinv hB hspB
  obtain ⟨-, -, hCinv, hlC⟩ := cfc_inv_conj_eq hSS1 hSS2 hSinv hC hspC
  let T : E →L[𝕜] E := Sinv * B * Sinv
  have hTM : cfc (fun t : ℝ ↦ a + b * t) T = Sinv * C * Sinv := by
    have heq : (fun t : ℝ ↦ a + b * t) = fun t ↦ (fun _ : ℝ ↦ a) t + (fun s : ℝ ↦ b • id s) t := by
      ext t; simp
    rw [heq, cfc_add T _ _ (continuousOn_spectrum_of_finiteDimensional T _)
        (continuousOn_spectrum_of_finiteDimensional T _),
      cfc_const a T hTsa, cfc_smul b id T (continuousOn_spectrum_of_finiteDimensional T _),
      cfc_id ℝ T hTsa, Algebra.algebraMap_eq_smul_one]
    dsimp [C, T]; rw [mul_add, add_mul, ← IsScalarTower.algebraMap_smul 𝕜 a A,
      ← IsScalarTower.algebraMap_smul 𝕜 b B, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, h1A]
  have hden_pos : ∀ t ∈ spectrum ℝ T, 0 < a + b * t := fun t ht ↦ by
    have ht0 : 0 < t := hspT ht
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [show b = 1 by linarith]; linarith
    · exact add_pos_of_pos_of_nonneg ha' (mul_nonneg hb ht0.le)
  have hlhs : cfc (fun t : ℝ ↦ (a + b * t)⁻¹) T = S * cfc (fun t : ℝ ↦ t⁻¹) C * S := by
    rw [← hCinv, ← hTM]
    refine cfc_comp' (fun s : ℝ ↦ s⁻¹) (fun t : ℝ ↦ a + b * t) T (continuousOn_inv₀.mono ?_)
      (continuousOn_spectrum_of_finiteDimensional T _) hTsa
    rintro _ ⟨t, ht, rfl⟩; exact Set.mem_compl_singleton_iff.mpr (hden_pos t ht).ne'
  have hrhs : cfc (fun t : ℝ ↦ a + b * t⁻¹) T =
      a • (1 : E →L[𝕜] E) + b • (S * cfc (fun t : ℝ ↦ t⁻¹) B * S) := by
    have heq : (fun t : ℝ ↦ a + b * t⁻¹) =
        fun t ↦ (fun _ : ℝ ↦ a) t + (fun s : ℝ ↦ b • (fun r : ℝ ↦ r⁻¹) s) t := by ext t; simp
    rw [heq, cfc_add T _ _ (continuousOn_spectrum_of_finiteDimensional T _)
        (continuousOn_spectrum_of_finiteDimensional T _),
      cfc_const a T hTsa, cfc_smul b _ T (continuousOn_spectrum_of_finiteDimensional T _),
      hTinv, Algebra.algebraMap_eq_smul_one]
  have hT_ineq : S * cfc (fun t : ℝ ↦ t⁻¹) C * S ≤
      a • (1 : E →L[𝕜] E) + b • (S * cfc (fun t : ℝ ↦ t⁻¹) B * S) := by
    rw [← hlhs, ← hrhs]
    refine cfc_mono (fun t ht ↦ ?_) (continuousOn_spectrum_of_finiteDimensional T _)
      (continuousOn_spectrum_of_finiteDimensional T _)
    have ht0 : 0 < t := hspT ht; have hden := hden_pos t ht
    have hnum : (a + b * t) * (a * t + b) - t = a * b * (t - 1) ^ 2 := by
      calc (a + b * t) * (a * t + b) - t = ((a + b) ^ 2 - 1) * t + a * b * (t - 1) ^ 2 := by ring
        _ = a * b * (t - 1) ^ 2 := by rw [hab]; ring
    have hdiff : (a + b * t⁻¹) - (a + b * t)⁻¹ = a * b * (t - 1) ^ 2 / (t * (a + b * t)) := by
      rw [← hnum]; field_simp [ht0.ne', hden.ne']
    linarith [show 0 ≤ a * b * (t - 1) ^ 2 / (t * (a + b * t)) by positivity]
  have hconj := mul_conj_mono hSinv hT_ineq
  have hRHS_eq : Sinv * (a • (1 : E →L[𝕜] E) + b • (S * cfc (fun t : ℝ ↦ t⁻¹) B * S)) * Sinv =
      a • cfc (fun t : ℝ ↦ t⁻¹) A + b • cfc (fun t : ℝ ↦ t⁻¹) B := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hrA, hrB]
  rwa [hlC, hRHS_eq] at hconj
private lemma cfc_shift_inv_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [FiniteDimensional 𝕜 E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {ξ : ℝ} (hξ : 0 < ξ) (T : E →L[𝕜] E) (hT : IsSelfAdjoint T)
    (hsp : spectrum ℝ T ⊆ Set.Ici 0) :
    cfc (fun x : ℝ ↦ (x + ξ)⁻¹) T = cfc (fun y : ℝ ↦ y⁻¹) (T + algebraMap ℝ (E →L[𝕜] E) ξ) ∧
      IsSelfAdjoint (T + algebraMap ℝ (E →L[𝕜] E) ξ) ∧
      spectrum ℝ (T + algebraMap ℝ (E →L[𝕜] E) ξ) ⊆ Set.Ioi 0 := by
  have hshift_sa : IsSelfAdjoint (T + algebraMap ℝ (E →L[𝕜] E) ξ) :=
    hT.add (cfc_predicate_algebraMap ξ)
  have hcfc_add : cfc (fun x : ℝ ↦ x + ξ) T = T + algebraMap ℝ (E →L[𝕜] E) ξ := by
    change cfc (fun x : ℝ ↦ id x + (fun _ ↦ ξ) x) T = T + algebraMap ℝ (E →L[𝕜] E) ξ
    rw [cfc_add T _ _ (continuousOn_spectrum_of_finiteDimensional T _)
      (continuousOn_spectrum_of_finiteDimensional T _), cfc_id ℝ T hT, cfc_const ξ T hT]
  have hcomp : cfc (fun x : ℝ ↦ (x + ξ)⁻¹) T =
      cfc (fun y : ℝ ↦ y⁻¹) (T + algebraMap ℝ (E →L[𝕜] E) ξ) := by
    rw [← hcfc_add]; refine cfc_comp' (fun y : ℝ ↦ y⁻¹) (fun x : ℝ ↦ x + ξ) T
      (continuousOn_inv₀.mono ?_) (continuousOn_spectrum_of_finiteDimensional T _) hT
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_compl_singleton_iff.mpr (by have : 0 ≤ x := hsp hx; linarith)
  refine ⟨hcomp, hshift_sa, fun r hr ↦ Set.mem_Ioi.mpr ?_⟩
  have hr_sub : r - ξ ∈ spectrum ℝ T := fun hu ↦ hr <| by
    change IsUnit (algebraMap ℝ (E →L[𝕜] E) r - (T + algebraMap ℝ (E →L[𝕜] E) ξ))
    have hsub_eq : algebraMap ℝ (E →L[𝕜] E) (r - ξ) - T =
        algebraMap ℝ (E →L[𝕜] E) r - (T + algebraMap ℝ (E →L[𝕜] E) ξ) := by
      rw [map_sub, sub_sub, add_comm]
    change IsUnit (algebraMap ℝ (E →L[𝕜] E) (r - ξ) - T) at hu; rwa [hsub_eq] at hu
  have : 0 ≤ r - ξ := hsp hr_sub; linarith

/-- For $\xi > 0$, $x \mapsto (x + \xi)^{-1}$ is operator antitone on $[0, \infty)$. -/
theorem operatorAntitoneOn_shifted_inv {ξ : ℝ} (hξ : 0 < ξ) :
    OperatorAntitoneOn 𝕜 (Set.Ici 0) (fun x ↦ (x + ξ)⁻¹) := by
  intro d; let E := EuclideanSpace 𝕜 (Fin d)
  intro (A : E →L[𝕜] E) (B : E →L[𝕜] E) hA hB hspA hspB hAB
  obtain ⟨hcfcA, hsaA, hspA'⟩ := cfc_shift_inv_eq hξ A hA hspA
  obtain ⟨hcfcB, hsaB, hspB'⟩ := cfc_shift_inv_eq hξ B hB hspB
  rw [hcfcB, hcfcA]
  exact operatorAntitoneOn_inv d _ _ hsaA hsaB hspA' hspB' (add_le_add hAB le_rfl)

/-- For $\xi > 0$, $x \mapsto (x + \xi)^{-1}$ is operator convex on $[0, \infty)$. -/
theorem operatorConvexOn_shifted_inv {ξ : ℝ} (hξ : 0 < ξ) :
    OperatorConvexOn 𝕜 (Set.Ici 0) (fun x ↦ (x + ξ)⁻¹) := by
  refine ⟨convex_Ici 0, fun d A B hA hB hspA hspB a b ha hb hab ↦ ?_⟩
  let E := EuclideanSpace 𝕜 (Fin d); set C : E →L[𝕜] E := a • A + b • B
  have hC : IsSelfAdjoint C := (isSelfAdjoint_real_smul a hA).add (isSelfAdjoint_real_smul b hB)
  have hspC : spectrum ℝ C ⊆ Set.Ici 0 :=
    spectrum_convex_combo_subset_rclike (convex_Ici 0) hA hB hspA hspB ha hb hab
  obtain ⟨hcfcA, hsaA, hspA'⟩ := cfc_shift_inv_eq hξ A hA hspA
  obtain ⟨hcfcB, hsaB, hspB'⟩ := cfc_shift_inv_eq hξ B hB hspB
  obtain ⟨hcfcC, -, -⟩ := cfc_shift_inv_eq hξ C hC hspC
  have hcombo : C + algebraMap ℝ (E →L[𝕜] E) ξ =
      a • (A + algebraMap ℝ (E →L[𝕜] E) ξ) + b • (B + algebraMap ℝ (E →L[𝕜] E) ξ) := by
    dsimp [C]; have h1 : algebraMap ℝ (E →L[𝕜] E) ξ = a • algebraMap ℝ (E →L[𝕜] E) ξ +
        b • algebraMap ℝ (E →L[𝕜] E) ξ := by rw [← add_smul, hab, one_smul]
    rw [smul_add, smul_add]; nth_rw 1 [h1]; abel
  rw [hcfcC, hcfcA, hcfcB, hcombo]
  exact operatorConvexOn_inv.2 d _ _ hsaA hsaB hspA' hspB' ha hb hab

/-- For $\xi > 0$, $x \mapsto (x + \xi)^{-1} - (1 + \xi)^{-1}$ is operator antitone on
$[0, \infty)$. -/
theorem operatorAntitoneOn_shifted_inv_sub {ξ : ℝ} (hξ : 0 < ξ) :
    OperatorAntitoneOn 𝕜 (Set.Ici 0) (fun x ↦ (x + ξ)⁻¹ - (1 + ξ)⁻¹) := by
  have heq : (fun x : ℝ ↦ (x + ξ)⁻¹ - (1 + ξ)⁻¹) = (fun x ↦ (x + ξ)⁻¹) + fun _ ↦ -(1 + ξ)⁻¹ :=
    funext fun _ ↦ sub_eq_add_neg _ _
  exact heq ▸ (operatorAntitoneOn_shifted_inv hξ).add
    (operatorMonotoneOn_const (𝕜 := 𝕜) (I := Set.Ici 0) ((1 + ξ)⁻¹)).neg

/-- For $\xi > 0$, $x \mapsto (x + \xi)^{-1} - (1 + \xi)^{-1}$ is operator convex on
$[0, \infty)$. -/
theorem operatorConvexOn_shifted_inv_sub {ξ : ℝ} (hξ : 0 < ξ) :
    OperatorConvexOn 𝕜 (Set.Ici 0) (fun x ↦ (x + ξ)⁻¹ - (1 + ξ)⁻¹) := by
  have heq : (fun x : ℝ ↦ (x + ξ)⁻¹ - (1 + ξ)⁻¹) = (fun x ↦ (x + ξ)⁻¹) + fun _ ↦ -(1 + ξ)⁻¹ :=
    funext fun _ ↦ sub_eq_add_neg _ _
  exact heq ▸ (operatorConvexOn_shifted_inv hξ).add (operatorConvexOn_const (convex_Ici 0) _)

/-! ### Integral representations and operator properties of the real logarithm -/

/-- For every $x > 0$, $\int_1^x (-t^{-1})\,\mathrm{d}t = -\log x$. -/
theorem integral_neg_inv_one_to_eq_neg_log {x : ℝ} (hx : 0 < x) :
    ∫ t in (1 : ℝ)..x, (-t⁻¹) = -Real.log x := by
  rw [intervalIntegral.integral_neg, integral_inv_of_pos zero_lt_one hx, div_one]
private lemma hasDerivAt_log_shift_sub {x ξ : ℝ} (hx : 0 < x) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (x + t) - Real.log (1 + t)) ((x + ξ)⁻¹ - (1 + ξ)⁻¹) ξ := by
  have hx' := by simpa only [zero_add] using (hasDerivAt_const ξ x).fun_add (hasDerivAt_id' ξ)
  have h1' := by simpa only [zero_add] using (hasDerivAt_const ξ (1 : ℝ)).fun_add (hasDerivAt_id' ξ)
  simpa only [one_div] using (hx'.log (by linarith)).fun_sub (h1'.log (by linarith))
private lemma tendsto_log_add_div_one_add (x : ℝ) :
    Filter.Tendsto (fun M : ℝ ↦ Real.log ((x + M) / (1 + M))) Filter.atTop (nhds 0) := by
  have hx0 : Filter.Tendsto (fun M : ℝ ↦ x / M + 1) Filter.atTop (nhds (0 + 1)) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
  have h10 : Filter.Tendsto (fun M : ℝ ↦ (1 : ℝ) / M + 1) Filter.atTop (nhds (0 + 1)) :=
    (tendsto_const_nhds.div_atTop Filter.tendsto_id).add tendsto_const_nhds
  have hrat : Filter.Tendsto (fun M : ℝ ↦ (x + M) / (1 + M)) Filter.atTop (nhds 1) := by
    have hlim := hx0.div h10 (by norm_num); rw [zero_add, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
    dsimp only [Pi.div_apply]; field_simp
  exact Real.log_one ▸ ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat)

/-- For every $x > 0$, $\lim_{M \to \infty} \int_0^M \bigl((x + \xi)^{-1} - (1 + \xi)^{-1}\bigr)\,
\mathrm{d}\xi = -\log x$. -/
theorem tendsto_integral_shifted_inv_sub_neg_log {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun M : ℝ ↦ ∫ ξ in (0 : ℝ)..M, ((x + ξ)⁻¹ - (1 + ξ)⁻¹))
      Filter.atTop (nhds (-Real.log x)) := by
  have hlim : Filter.Tendsto (fun M : ℝ ↦ Real.log ((x + M) / (1 + M)) - Real.log x)
      Filter.atTop (nhds (0 - Real.log x)) := (tendsto_log_add_div_one_add x).sub tendsto_const_nhds
  rw [zero_sub] at hlim; refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
  have hcont : ContinuousOn (fun ξ : ℝ ↦ (x + ξ)⁻¹ - (1 + ξ)⁻¹) (Set.Icc 0 M) :=
    ((continuous_const.add continuous_id).continuousOn.inv₀
      fun ξ hξ ↦ by dsimp; linarith [hξ.1]).sub
      ((continuous_const.add continuous_id).continuousOn.inv₀ fun ξ hξ ↦ by dsimp; linarith [hξ.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ hξ ↦ hasDerivAt_log_shift_sub hx (by rw [Set.uIcc_of_le hM] at hξ; exact hξ.1))
    (hcont.intervalIntegrable_of_Icc hM),
    add_zero, add_zero, Real.log_one, sub_zero, Real.log_div (by linarith) (by linarith)]

/-- Bochner integral representation of $-\log x$ on $(0, \infty)$: for every $x > 0$,
$\int_{(0, \infty)} \bigl((x + \xi)^{-1} - (1 + \xi)^{-1}\bigr)\,\mathrm{d}\xi = -\log x$. -/
theorem integral_Ioi_shifted_inv_sub_eq_neg_log {x : ℝ} (hx : 0 < x) :
    ∫ ξ in Set.Ioi (0 : ℝ), ((x + ξ)⁻¹ - (1 + ξ)⁻¹) = -Real.log x := by
  let F : ℝ → ℝ := fun ξ ↦ Real.log ((x + ξ) / (1 + ξ)); have hF0 : F 0 = Real.log x := by simp [F]
  have hF_deriv : ∀ ξ ∈ Set.Ioi (0 : ℝ), HasDerivAt F ((x + ξ)⁻¹ - (1 + ξ)⁻¹) ξ :=
    fun ξ (hξ : 0 < ξ) ↦ (hasDerivAt_log_shift_sub hx hξ.le).congr_of_eventuallyEq <| by
      filter_upwards [lt_mem_nhds hξ] with t (ht : 0 < t)
      exact Real.log_div (by linarith) (by linarith)
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 :=
    (((continuousAt_const.add continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by norm_num)).log (by dsimp; linarith)).continuousWithinAt
  rcases le_total x 1 with hx1 | h1x
  · simpa only [hF0, zero_sub] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hF_cont
      hF_deriv (fun ξ (hξ : 0 < ξ) ↦ sub_nonneg.mpr (inv_anti₀ (by linarith) (by linarith)))
      (tendsto_log_add_div_one_add x)
  · have hneg_eq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
      (g := fun ξ ↦ -F ξ) hF_cont.neg (fun ξ hξ ↦ (hF_deriv ξ hξ).neg)
      (fun ξ (hξ : 0 < ξ) ↦ neg_nonneg.mpr (sub_nonpos.mpr (inv_anti₀ (by linarith) (by linarith))))
      (by simpa only [neg_zero] using Filter.Tendsto.neg (tendsto_log_add_div_one_add x))
    simp only [MeasureTheory.integral_neg, hF0, zero_sub, neg_neg] at hneg_eq; linarith
private lemma tendsto_riemann_shifted_inv_sub_log {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N * N),
      (N : ℝ)⁻¹ * (y + ((k : ℝ) + 1) * (N : ℝ)⁻¹)⁻¹) - Real.log N)
      Filter.atTop (nhds (-Real.log y)) := by
  have hinv0 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlo_lim : Filter.Tendsto (fun N : ℕ ↦ Real.log (1 + (y + (N : ℝ)⁻¹) * (N : ℝ)⁻¹) -
      Real.log (y + (N : ℝ)⁻¹)) Filter.atTop (nhds (-Real.log y)) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 1 + (y + (N : ℝ)⁻¹) * (N : ℝ)⁻¹)
        Filter.atTop (nhds 1) := by
      simpa only [add_zero, mul_zero] using
        tendsto_const_nhds.add ((tendsto_const_nhds.add hinv0).mul hinv0)
    have h2 : Filter.Tendsto (fun N : ℕ ↦ y + (N : ℝ)⁻¹) Filter.atTop (nhds y) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv0
    simpa only [Function.comp_def, Real.log_one, zero_sub] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).sub
        ((Real.continuousAt_log hy.ne').tendsto.comp h2)
  have hhi_lim : Filter.Tendsto (fun N : ℕ ↦ Real.log (1 + y * (N : ℝ)⁻¹) - Real.log y)
      Filter.atTop (nhds (-Real.log y)) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ 1 + y * (N : ℝ)⁻¹) Filter.atTop (nhds 1) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv0)
    simpa only [Function.comp_def, Real.log_one, zero_sub] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).sub tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_ <;>
    (filter_upwards [Filter.eventually_ge_atTop 1] with N hN
     have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
     set h : ℝ := (N : ℝ)⁻¹; have hhpos : 0 < h := inv_pos.mpr hNpos
     have hNNh : ((N * N : ℕ) : ℝ) * h = N := by
       dsimp [h]; push_cast; rw [mul_assoc, mul_inv_cancel₀ hNpos.ne', mul_one])
  · have hlo : ∑ k ∈ Finset.range (N * N), (Real.log (y + ((k + 1 : ℕ) : ℝ) * h + h) -
        Real.log (y + (k : ℝ) * h + h)) ≤
          ∑ k ∈ Finset.range (N * N), h * (y + ((k : ℝ) + 1) * h)⁻¹ :=
      Finset.sum_le_sum fun k _ ↦ by
        set u := y + (k : ℝ) * h
        have huh : 0 < u + h := (by positivity); have hu2h : 0 < u + 2 * h := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu2h huh)
        rw [Real.log_div hu2h.ne' huh.ne',
          show (u + 2 * h) / (u + h) - 1 = h * (u + h)⁻¹ by field_simp; ring] at h1
        dsimp [u] at h1; push_cast
        rwa [show y + ((k : ℝ) + 1) * h = u + h by dsimp [u]; ring,
          show u + h + h = u + 2 * h by ring]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.log (y + (k : ℝ) * h + h)),
      Nat.cast_zero, zero_mul, add_zero, hNNh] at hlo
    rw [show 1 + (y + h) * h = (y + N + h) / N by dsimp [h]; field_simp; ring,
      Real.log_div (by positivity) hNpos.ne'] at *; linarith
  · have hhi : ∑ k ∈ Finset.range (N * N), h * (y + ((k : ℝ) + 1) * h)⁻¹ ≤
        ∑ k ∈ Finset.range (N * N),
          (Real.log (y + ((k + 1 : ℕ) : ℝ) * h) - Real.log (y + (k : ℝ) * h)) :=
      Finset.sum_le_sum fun k _ ↦ by
        set u := y + (k : ℝ) * h
        have hu : 0 < u := (by positivity); have huh : 0 < u + h := by positivity
        have h2 := Real.log_le_sub_one_of_pos (div_pos hu huh)
        rw [Real.log_div hu.ne' huh.ne',
          show u / (u + h) - 1 = -(h * (u + h)⁻¹) by field_simp; ring] at h2
        have h2' : h * (u + h)⁻¹ ≤ Real.log (u + h) - Real.log u := by linarith
        dsimp [u] at h2'; push_cast; rwa [show y + ((k : ℝ) + 1) * h = u + h by dsimp [u]; ring]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.log (y + (k : ℝ) * h)),
      Nat.cast_zero, zero_mul, add_zero, hNNh] at hhi
    rw [show 1 + y * h = (y + N) / N by dsimp [h]; field_simp; ring,
      Real.log_div (by positivity) hNpos.ne'] at *; linarith
private def riemannNegLog (N : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (N * N),
  (N : ℝ)⁻¹ * ((x + ((k : ℝ) + 1) * (N : ℝ)⁻¹)⁻¹ - (1 + ((k : ℝ) + 1) * (N : ℝ)⁻¹)⁻¹)
private lemma tendsto_riemann_shifted_inv_sub_neg_log {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun N : ℕ ↦ riemannNegLog N x) Filter.atTop (nhds (-Real.log x)) := by
  have hdiff := (tendsto_riemann_shifted_inv_sub_log hx).sub
    (tendsto_riemann_shifted_inv_sub_log zero_lt_one)
  rw [Real.log_one, neg_zero, sub_zero] at hdiff; refine hdiff.congr fun N ↦ ?_
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm

/-- The negated real logarithm $x \mapsto -\log x$ is operator convex on $(0, \infty)$. -/
theorem operatorConvexOn_neg_log : OperatorConvexOn 𝕜 (Set.Ioi 0) (fun x ↦ -Real.log x) := by
  refine OperatorConvexOn.of_tendsto (l := Filter.atTop) (F := riemannNegLog)
    ?_ fun x hx ↦ tendsto_riemann_shifted_inv_sub_neg_log hx
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact OperatorConvexOn.sum_smul (Finset.range (N * N)) (convex_Ioi 0)
    (fun _ _ ↦ (inv_pos.mpr hNpos).le) fun k _ ↦
    (operatorConvexOn_shifted_inv_sub (mul_pos (by positivity) (inv_pos.mpr hNpos))).mono
      Set.Ioi_subset_Ici_self (convex_Ioi 0)
/-- The negated real logarithm $x \mapsto -\log x$ is operator antitone on $(0, \infty)$. -/
theorem operatorAntitoneOn_neg_log : OperatorAntitoneOn 𝕜 (Set.Ioi 0) (fun x ↦ -Real.log x) := by
  refine OperatorAntitoneOn.of_tendsto (l := Filter.atTop) (F := riemannNegLog)
    ?_ fun x hx ↦ tendsto_riemann_shifted_inv_sub_neg_log hx
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact OperatorAntitoneOn.sum_smul (Finset.range (N * N))
    (fun _ _ ↦ (inv_pos.mpr hNpos).le) fun k _ ↦
    (operatorAntitoneOn_shifted_inv_sub (mul_pos (by positivity) (inv_pos.mpr hNpos))).mono
      Set.Ioi_subset_Ici_self
/-- The real logarithm $x \mapsto \log x$ is operator concave on $(0, \infty)$. -/
theorem operatorConcaveOn_log : OperatorConcaveOn 𝕜 (Set.Ioi 0) Real.log := by
  simpa only [Pi.neg_def, neg_neg] using (operatorConvexOn_neg_log (𝕜 := 𝕜)).neg
/-- The real logarithm $x \mapsto \log x$ is operator monotone on $(0, \infty)$. -/
theorem operatorMonotoneOn_log : OperatorMonotoneOn 𝕜 (Set.Ioi 0) Real.log := by
  simpa only [Pi.neg_def, neg_neg] using (operatorAntitoneOn_neg_log (𝕜 := 𝕜)).neg
end ConcreteFunctions
end ContinuousLinearMap
end PaperLib
end
end
