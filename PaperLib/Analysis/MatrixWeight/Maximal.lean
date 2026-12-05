module

public import PaperLib.Analysis.MatrixWeight.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Matrix-Weighted Dyadic Maximal Operators, Linearization, and Transplant Gluing

Layer 3 theory of matrix-weighted dyadic maximal operators on $[0, 1)$, developing the
simple matrix-weighted dyadic maximal function $M_W$ and the Nazarov–Petermichl–Treil–Volberg
convex-body maximal operator $M_W^c$, their measurability for arbitrary measurable matrix fields,
Doob's $L^2$ boundedness for the identity weight, the disjoint-set linearization lower bound,
scaling and affine shell-transplant invariance, and the infinite shell-gluing principle.

## Main declarations

- `MeasureTheory.matrixDyadicMaximal`, `MeasureTheory.matrixConvexBodyMaximal`,
  `MeasureTheory.matrixConvexBodyMaximalTrunc`,
  `MeasureTheory.matrixDyadicMaximal_le_matrixConvexBodyMaximal`,
  `MeasureTheory.matrixConvexBodyMaximal_eq_iSup_weightedSetNorm`,
  `MeasureTheory.measurable_matrixDyadicMaximal`,
  `MeasureTheory.measurable_matrixConvexBodyMaximal`.
- `MeasureTheory.HasMatrixConvexBodyMaximalBoundOn`,
  `MeasureTheory.IsMatrixConvexBodyMaximalBounded`,
  `MeasureTheory.hasMatrixConvexBodyMaximalBoundOn_const_one`,
  `MeasureTheory.matrixConvexBodyMaximalBounded_fin_two_witness`.
- `MeasureTheory.sum_le_lintegral_sq_matrixConvexBodyMaximal_finset`,
  `MeasureTheory.tsum_le_lintegral_sq_matrixConvexBodyMaximal`,
  `MeasureTheory.sum_le_lintegral_sq_matrixDyadicMaximal_finset`.
- `MeasureTheory.shellAffine`, `MeasureTheory.transplantWeight`, `MeasureTheory.transplantFun`,
  `MeasureTheory.shellPiecewise`, `MeasureTheory.gluedShellWeight`,
  `MeasureTheory.gluedShellFun`, `MeasureTheory.exists_isMatrixWeight_unbounded_of_sequence`.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Matrix-Weighted Dyadic Maximal Operators and Measurability -/

section MaximalOperators

variable {d : ℕ}

/-- Matrix-weighted dyadic maximal operator on $[0, 1)$:
$M_W f(x) = \sup_{I \ni x} \|W(x)^{1/2} \langle W \rangle_I^{-1} \langle W f \rangle_I\|$. -/
noncomputable def matrixDyadicMaximal (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : UnitDyadic) (_ : x ∈ I.toSet), ENNReal.ofReal (Matrix.weightedNorm (W x)
    ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume)))

theorem matrixDyadicMaximal_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixDyadicMaximal W f x = ⨆ (I : UnitDyadic) (_ : x ∈ I.toSet),
      ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
        (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume))) := rfl

/-- Matrix-weighted dyadic convex-body maximal operator on $[0, 1)$:
$M_W^c f(x) = \sup_{I \ni x, \, |\varphi| \le 1}
\|W(x)^{1/2} \langle W \rangle_I^{-1} \langle \varphi W f \rangle_I\|$. -/
noncomputable def matrixConvexBodyMaximal (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : UnitDyadic) (_ : x ∈ I.toSet)
    (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume)))

theorem matrixConvexBodyMaximal_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximal W f x = ⨆ (I : UnitDyadic) (_ : x ∈ I.toSet)
      (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
      ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
        (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume))) := rfl

/-- Truncated matrix-weighted convex-body maximal operator restricting to dyadic levels `≤ n`. -/
noncomputable def matrixConvexBodyMaximalTrunc (n : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : UnitDyadic) (_ : I.level ≤ n) (_ : x ∈ I.toSet)
    (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume)))

theorem matrixConvexBodyMaximalTrunc_def (n : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximalTrunc n W f x = ⨆ (I : UnitDyadic) (_ : I.level ≤ n) (_ : x ∈ I.toSet)
      (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
      ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
        (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume))) := rfl

@[simp, grind =] theorem matrixDyadicMaximal_zero_fun (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    matrixDyadicMaximal W 0 x = 0 := by simp [matrixDyadicMaximal_def]

@[simp, grind =] theorem matrixConvexBodyMaximal_zero_fun (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ) : matrixConvexBodyMaximal W 0 x = 0 := by simp [matrixConvexBodyMaximal_def]

@[simp, grind =] theorem matrixConvexBodyMaximalTrunc_zero_fun (n : ℕ)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (x : ℝ) :
    matrixConvexBodyMaximalTrunc n W 0 x = 0 := by simp [matrixConvexBodyMaximalTrunc_def]

theorem matrixDyadicMaximal_eq_zero_of_notMem_Ico (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    matrixDyadicMaximal W f x = 0 :=
  iSup_eq_bot.mpr fun I ↦ iSup_eq_bot.mpr fun hxI ↦ (hx (I.toSet_subset_Ico hxI)).elim

theorem matrixConvexBodyMaximal_eq_zero_of_notMem_Ico (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    matrixConvexBodyMaximal W f x = 0 :=
  iSup_eq_bot.mpr fun I ↦ iSup_eq_bot.mpr fun hxI ↦ (hx (I.toSet_subset_Ico hxI)).elim

theorem matrixConvexBodyMaximalTrunc_eq_zero_of_notMem_Ico (n : ℕ)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) {x : ℝ}
    (hx : x ∉ Set.Ico (0 : ℝ) 1) : matrixConvexBodyMaximalTrunc n W f x = 0 :=
  iSup_eq_bot.mpr fun I ↦ iSup_eq_bot.mpr fun _ ↦
    iSup_eq_bot.mpr fun hxI ↦ (hx (I.toSet_subset_Ico hxI)).elim

theorem le_matrixDyadicMaximal (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {I : UnitDyadic} {x : ℝ} (hx : x ∈ I.toSet) :
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume))) ≤ matrixDyadicMaximal W f x :=
  le_iSup₂_of_le I hx le_rfl

theorem le_matrixConvexBodyMaximal (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {I : UnitDyadic} {x : ℝ} (hx : x ∈ I.toSet)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφb : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1) :
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume))) ≤
      matrixConvexBodyMaximal W f x :=
  le_iSup_of_le I <| le_iSup_of_le hx <| le_iSup_of_le φ <|
    le_iSup_of_le hφm <| le_iSup_of_le hφb le_rfl

/-- Pointwise domination $M_W f \le M_W^c f$ (taking the constant multiplier $\varphi \equiv 1$). -/
theorem matrixDyadicMaximal_le_matrixConvexBodyMaximal (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixDyadicMaximal W f ≤ matrixConvexBodyMaximal W f := fun _ ↦
  iSup₂_le fun _ hxI ↦ by
    simpa only [one_smul] using le_matrixConvexBodyMaximal W f hxI
      (φ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ ⟨by norm_num, le_rfl⟩)

theorem matrixConvexBodyMaximalTrunc_mono {m n : ℕ} (hmn : m ≤ n)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixConvexBodyMaximalTrunc m W f ≤ matrixConvexBodyMaximalTrunc n W f := fun _ ↦
  iSup_mono fun _ ↦ iSup_le fun hI ↦ le_iSup_of_le (hI.trans hmn) le_rfl

theorem iSup_matrixConvexBodyMaximalTrunc (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    ⨆ n : ℕ, matrixConvexBodyMaximalTrunc n W f x = matrixConvexBodyMaximal W f x :=
  le_antisymm (iSup_le fun _ ↦ iSup_mono fun _ ↦ iSup_le fun _ ↦ le_rfl)
    (iSup_le fun I ↦ le_iSup_of_le I.level (le_iSup_of_le I (le_iSup_of_le le_rfl le_rfl)))

/-- Reformulation of `matrixConvexBodyMaximal` as a supremum over `convexBodyAvg`. -/
theorem matrixConvexBodyMaximal_eq_iSup_convexBodyAvg (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximal W f x =
      ⨆ (I : UnitDyadic) (_ : x ∈ I.toSet) (v : EuclideanSpace ℝ (Fin d))
        (_ : v ∈ convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet),
        ENNReal.ofReal (Matrix.weightedNorm (W x)
          ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin v)) :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ le_antisymm
    (iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦
      le_iSup₂_of_le _ ⟨φ, hφm, hφb, rfl⟩ le_rfl)
    (iSup₂_le fun _ ⟨φ, hφm, hφb, hEq⟩ ↦
      hEq ▸ le_iSup_of_le φ (le_iSup_of_le hφm (le_iSup_of_le hφb le_rfl)))

/-- Equivalence between `matrixConvexBodyMaximal` and the `weightedSetNorm` of the transformed
convex-body average $\langle W \rangle_I^{-1} \langle\langle W f \rangle\rangle_I$. -/
theorem matrixConvexBodyMaximal_eq_iSup_weightedSetNorm {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {x : ℝ} (hWx : (W x).PosSemidef)
    (hWf : IntegrableOn (fun y ↦ (W y).toEuclideanLin (f y)) (Set.Ico (0 : ℝ) 1) volume) :
    matrixConvexBodyMaximal W f x =
      ⨆ (I : UnitDyadic) (_ : x ∈ I.toSet), ENNReal.ofReal (weightedSetNorm (W x)
        ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin ''
          convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet)) := by
  rw [matrixConvexBodyMaximal_eq_iSup_convexBodyAvg]
  refine iSup_congr fun I ↦ iSup_congr fun _ ↦ ?_
  set B : Matrix (Fin d) (Fin d) ℝ := (⨍ y in I.toSet, W y ∂volume)⁻¹
  set K := convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet
  have himg : Matrix.weightedNorm (W x) '' (B.toEuclideanLin '' K) =
      Matrix.weightedNorm (Bᴴ * W x * B) '' K := by
    ext r; simp only [Set.mem_image, exists_exists_and_eq_and,
      Matrix.weightedNorm_conjTranspose_mul_mul]
  have hne : (Matrix.weightedNorm (W x) '' (B.toEuclideanLin '' K)).Nonempty :=
    ⟨0, B.toEuclideanLin 0, ⟨0, zero_mem_convexBodyAvg _ _, rfl⟩, by simp⟩
  have hbdd : BddAbove (Matrix.weightedNorm (W x) '' (B.toEuclideanLin '' K)) :=
    himg ▸ bddAbove_image_weightedNorm_convexBodyAvg (hWx.conjTranspose_mul_mul_same B)
      (hWf.mono_set I.toSet_subset_Ico)
  have htop : (⨆ (w : EuclideanSpace ℝ (Fin d)) (_ : w ∈ K),
      ENNReal.ofReal (Matrix.weightedNorm (W x) (B.toEuclideanLin w))) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup₂_le fun w hw ↦
      ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨B.toEuclideanLin w, ⟨w, hw, rfl⟩, rfl⟩))
  rw [weightedSetNorm_def]
  exact le_antisymm
    (iSup₂_le fun v hv ↦ ENNReal.ofReal_le_ofReal
      (le_csSup hbdd ⟨B.toEuclideanLin v, ⟨v, hv, rfl⟩, rfl⟩))
    ((ENNReal.ofReal_le_iff_le_toReal htop).mpr (csSup_le hne fun _ ⟨_, ⟨v, hv, rfl⟩, hEq⟩ ↦
      hEq ▸ (ENNReal.ofReal_le_iff_le_toReal htop).mp (le_iSup₂_of_le v hv le_rfl)))

private lemma iSup_eq_biSup_countable_dense {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] (S : Set E) :
    ∃ D : Set E, D.Countable ∧ D ⊆ S ∧
      ∀ g : E → ℝ≥0∞, Continuous g → (⨆ v ∈ S, g v) = ⨆ v ∈ D, g v := by
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense S
  refine ⟨Subtype.val '' D₀, hD₀c.image _, Subtype.coe_image_subset S D₀, fun g hg ↦
    le_antisymm (iSup₂_le fun v hv ↦ closure_minimal (by rintro _ ⟨u, hu, rfl⟩; exact le_biSup g hu)
      isClosed_Iic (image_closure_subset_closure_image hg
        ⟨v, image_closure_subset_closure_image continuous_subtype_val
          ⟨⟨v, hv⟩, hD₀d ⟨v, hv⟩, rfl⟩, rfl⟩))
      (biSup_mono (Subtype.coe_image_subset S D₀))⟩

private lemma measurable_iSup_mem_toSet {I : UnitDyadic} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x : ℝ ↦ ⨆ (_ : x ∈ I.toSet), g x := by
  simpa only [show (fun x : ℝ ↦ ⨆ (_ : x ∈ I.toSet), g x) = I.toSet.indicator g by
    ext x; by_cases hx : x ∈ I.toSet <;> simp [hx]] using hg.indicator I.measurableSet_toSet

/-- Measurability of `matrixDyadicMaximal W f` for any measurable matrix field `W`. -/
@[fun_prop] theorem measurable_matrixDyadicMaximal {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (matrixDyadicMaximal W f) :=
  Measurable.iSup fun _ ↦ measurable_iSup_mem_toSet
    (ENNReal.measurable_ofReal.comp (Matrix.measurable_weightedNorm hW measurable_const))

/-- Measurability of `matrixConvexBodyMaximalTrunc n W f` for any measurable matrix field `W`. -/
@[fun_prop] theorem measurable_matrixConvexBodyMaximalTrunc (n : ℕ)
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (matrixConvexBodyMaximalTrunc n W f) := by
  have hEq : matrixConvexBodyMaximalTrunc n W f =
      fun x ↦ ⨆ (I : UnitDyadic) (_ : I.level ≤ n) (_ : x ∈ I.toSet)
        (w ∈ (⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin ''
          convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet),
        ENNReal.ofReal (Matrix.weightedNorm (W x) w) := by
    ext x; rw [matrixConvexBodyMaximalTrunc_def]
    refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ le_antisymm
      (iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦
        le_iSup₂_of_le _ ⟨_, ⟨φ, hφm, hφb, rfl⟩, rfl⟩ le_rfl)
      (iSup₂_le fun _ ⟨_, ⟨φ, hφm, hφb, h1⟩, h2⟩ ↦
        h2 ▸ h1 ▸ le_iSup_of_le φ (le_iSup_of_le hφm (le_iSup_of_le hφb le_rfl)))
  rw [hEq]
  refine Measurable.iSup fun I ↦ Measurable.iSup fun _ ↦ measurable_iSup_mem_toSet ?_
  set S := (⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin ''
    convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet
  obtain ⟨D, hDc, _, hDsup⟩ := iSup_eq_biSup_countable_dense S
  have hcont (A : Matrix (Fin d) (Fin d) ℝ) :
      Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (Matrix.weightedNorm A v) := by
    simp only [Matrix.weightedNorm_def]
    exact ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (by fun_prop))
  have hfun : (fun x ↦ ⨆ w ∈ S, ENNReal.ofReal (Matrix.weightedNorm (W x) w)) =
      fun x ↦ ⨆ w : D, ENNReal.ofReal (Matrix.weightedNorm (W x) w.1) := by
    ext x; rw [hDsup _ (hcont (W x)), iSup_subtype']
  rw [hfun]; have : Countable D := hDc.to_subtype
  exact Measurable.iSup fun _ ↦
    ENNReal.measurable_ofReal.comp (Matrix.measurable_weightedNorm hW measurable_const)

/-- Measurability of `matrixConvexBodyMaximal W f` for any measurable matrix field `W`. -/
@[fun_prop] theorem measurable_matrixConvexBodyMaximal {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (matrixConvexBodyMaximal W f) := by
  rw [show matrixConvexBodyMaximal W f = fun x ↦ ⨆ n : ℕ, matrixConvexBodyMaximalTrunc n W f x from
    funext fun x ↦ (iSup_matrixConvexBodyMaximalTrunc W f x).symm]
  exact Measurable.iSup fun n ↦ measurable_matrixConvexBodyMaximalTrunc n hW f

end MaximalOperators

/-! ### Section 2: $L^2_W \to L^2$ Boundedness, Doob's Bound for $W = I_d$, and Witnesses -/

section Boundedness

variable {d : ℕ}

/-- Quantitative $L^2_W([0, 1)) \to L^2([0, 1))$ boundedness of `matrixConvexBodyMaximal W` with
squared operator-norm constant `C : ℝ≥0`. -/
def HasMatrixConvexBodyMaximalBoundOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f →
    ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume ≤
      (C : ℝ≥0∞) * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f

@[simp, grind =] theorem hasMatrixConvexBodyMaximalBoundOn_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {C : ℝ≥0} :
    HasMatrixConvexBodyMaximalBoundOn W C ↔
      ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f →
        ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume ≤
          (C : ℝ≥0∞) * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f := Iff.rfl

/-- Predicate asserting that `matrixConvexBodyMaximal W` is bounded from $L^2_W([0, 1))$ to
$L^2([0, 1))$. -/
def IsMatrixConvexBodyMaximalBounded (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ C : ℝ≥0, HasMatrixConvexBodyMaximalBoundOn W C

@[simp, grind =] theorem isMatrixConvexBodyMaximalBounded_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixConvexBodyMaximalBounded W ↔ ∃ C : ℝ≥0, HasMatrixConvexBodyMaximalBoundOn W C :=
  Iff.rfl

/-- An $L^2_W([0, 1))$ function whose convex-body maximal function has infinite $L^2$ norm
refutes `IsMatrixConvexBodyMaximalBounded W`. -/
theorem not_isMatrixConvexBodyMaximalBounded_of_lintegral_eq_top
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f)
    (htop : ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume = ⊤) :
    ¬ IsMatrixConvexBodyMaximalBounded W := fun ⟨_, hC⟩ ↦
  not_lt.mpr (htop ▸ hC f hf) (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)

private noncomputable def dyadicScalarMaxTrunc (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (((UnitDyadic.leLevelFinset n).sup fun I ↦
    I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x) : ℝ≥0)

private lemma le_dyadicScalarMaxTrunc {n : ℕ} {g : ℝ → ℝ} {I : UnitDyadic} (hIn : I.level ≤ n)
    {x : ℝ} (hx : x ∈ I.toSet) : ⨍ y in I.toSet, g y ∂volume ≤ dyadicScalarMaxTrunc n g x :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (by
    simpa only [Set.indicator_of_mem hx] using Finset.le_sup (f := fun J : UnitDyadic ↦
      J.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in J.toSet, g y ∂volume)) x)
      (UnitDyadic.mem_leLevelFinset.mpr hIn)))

private lemma lt_dyadicScalarMaxTrunc_iff {n : ℕ} {g : ℝ → ℝ} {t x : ℝ} (ht : 0 < t) :
    t < dyadicScalarMaxTrunc n g x ↔
      ∃ I ∈ UnitDyadic.leLevelFinset n, x ∈ I.toSet ∧ t < ⨍ y in I.toSet, g y ∂volume := by
  have hlt : t < dyadicScalarMaxTrunc n g x ↔
      Real.toNNReal t < (UnitDyadic.leLevelFinset n).sup fun I ↦
        I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x := by
    rw [dyadicScalarMaxTrunc, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]
  rw [hlt, Finset.lt_sup_iff]
  refine exists_congr fun I ↦ and_congr_right fun _ ↦ ?_
  by_cases hx : x ∈ I.toSet
  · rw [Set.indicator_of_mem hx, Real.toNNReal_lt_toNNReal_iff_of_nonneg ht.le]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  · rw [Set.indicator_of_notMem hx]
    exact ⟨fun h ↦ (not_lt_of_ge bot_le h).elim, fun h ↦ (hx h.1).elim⟩

private lemma measurable_dyadicScalarMaxTrunc (n : ℕ) (g : ℝ → ℝ) :
    Measurable (dyadicScalarMaxTrunc n g) := by
  refine NNReal.continuous_coe.measurable.comp ?_; classical
  refine Finset.induction_on (UnitDyadic.leLevelFinset n) (by simp) fun a s _ ih ↦ ?_
  have hEq : (fun x ↦ (insert a s).sup fun I ↦
        I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x) =
      fun x ↦ a.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in a.toSet, g y ∂volume)) x ⊔
        s.sup fun I ↦ I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x :=
    funext fun _ ↦ Finset.sup_insert
  rw [hEq]; exact (measurable_const.indicator a.measurableSet_toSet).sup ih

private lemma weakType_dyadicScalarMaxTrunc (n : ℕ) {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) {t : ℝ} (ht : 0 < t) :
    let μ := volume.restrict (Set.Ico (0 : ℝ) 1)
    μ {x | t < dyadicScalarMaxTrunc n g x} * ENNReal.ofReal t ≤
      ∫⁻ x in {x | t < dyadicScalarMaxTrunc n g x}, ENNReal.ofReal (g x) ∂μ := by
  classical
  intro μ
  let E := {x ∈ Set.Ico (0 : ℝ) 1 | t < dyadicScalarMaxTrunc n g x}
  let 𝒜 := (UnitDyadic.leLevelFinset n).filter fun I ↦ t < ⨍ y in I.toSet, g y ∂volume
  let ℳ := 𝒜.filter fun I ↦ ∀ J ∈ 𝒜, I.toSet ⊆ J.toSet → J = I
  have hℳ_disj : Set.PairwiseDisjoint (ℳ : Set UnitDyadic) UnitDyadic.toSet :=
    fun I hI J hJ hne ↦ by
      rcases UnitDyadic.subset_or_disjoint I J with hIJ | hJI | hdisj
      · exact (hne ((Finset.mem_filter.mp hI).2 J (Finset.mem_filter.mp hJ).1 hIJ).symm).elim
      · exact (hne ((Finset.mem_filter.mp hJ).2 I (Finset.mem_filter.mp hI).1 hJI)).elim
      · exact hdisj
  have hE_eq : ⋃ I ∈ ℳ, I.toSet = E := by
    ext x; simp only [Set.mem_iUnion, exists_prop, E, Set.mem_ofPred_eq]
    refine ⟨fun ⟨I, hI, hxI⟩ ↦ let ⟨hIn, hgt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hI).1
      ⟨I.toSet_subset_Ico hxI, (lt_dyadicScalarMaxTrunc_iff ht).mpr ⟨I, hIn, hxI, hgt⟩⟩,
      fun ⟨_, hlt⟩ ↦ ?_⟩
    obtain ⟨I₁, hI₁n, hxI₁, hgt₁⟩ := (lt_dyadicScalarMaxTrunc_iff ht).mp hlt
    obtain ⟨I₀, hI₀x, hI₀min⟩ := Finset.exists_min_image (𝒜.filter fun I ↦ x ∈ I.toSet)
      UnitDyadic.level ⟨I₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hI₁n, hgt₁⟩, hxI₁⟩⟩
    have ⟨hI₀A, hxI₀⟩ := Finset.mem_filter.mp hI₀x
    refine ⟨I₀, Finset.mem_filter.mpr ⟨hI₀A, fun J hJA hsub ↦ ?_⟩, hxI₀⟩
    have hle₁ := hI₀min J (Finset.mem_filter.mpr ⟨hJA, hsub hxI₀⟩)
    have hlen : I₀.length ≤ J.length :=
      I₀.volume_real_toSet ▸ J.volume_real_toSet ▸ measureReal_mono hsub J.volume_toSet_ne_top
    have hle₂ : J.level ≤ I₀.level := by
      have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlen; omega
    by_contra hne
    exact Set.disjoint_left.mp
      (UnitDyadic.disjoint_of_level_eq_ne (le_antisymm hle₁ hle₂) (Ne.symm hne)) hxI₀ (hsub hxI₀)
  have hmeas_lt : MeasurableSet {x | t < dyadicScalarMaxTrunc n g x} :=
    measurableSet_lt measurable_const (measurable_dyadicScalarMaxTrunc n g)
  rw [Measure.restrict_apply hmeas_lt, Measure.restrict_restrict hmeas_lt,
    show {x | t < dyadicScalarMaxTrunc n g x} ∩ Set.Ico (0 : ℝ) 1 = E by ext x; simp [E, and_comm],
    ← hE_eq, measure_biUnion_finset hℳ_disj fun I _ ↦ I.measurableSet_toSet,
    lintegral_biUnion_finset hℳ_disj fun I _ ↦ I.measurableSet_toSet, Finset.sum_mul]
  refine Finset.sum_le_sum fun I hI ↦ ?_
  have hgt : t < ⨍ y in I.toSet, g y ∂volume := (Finset.mem_filter.mp (Finset.mem_filter.mp hI).1).2
  rw [setAverage_eq, I.volume_real_toSet, smul_eq_mul, inv_mul_eq_div,
    lt_div_iff₀' I.length_pos] at hgt
  rw [I.volume_toSet, ← ENNReal.ofReal_mul I.length_pos.le,
    ← ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set I.toSet_subset_Ico)
      (Filter.Eventually.of_forall hg_nn)]
  exact ENNReal.ofReal_le_ofReal hgt.le

private lemma lintegral_sq_dyadicScalarMaxTrunc_le (n : ℕ) {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g (Set.Ico (0 : ℝ) 1) volume) :
    ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (dyadicScalarMaxTrunc n g x ^ 2) ∂volume ≤
      4 * ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (g x ^ 2) ∂volume := by
  let μ := volume.restrict (Set.Ico (0 : ℝ) 1)
  let M := dyadicScalarMaxTrunc n g
  have hM_nn : ∀ x, 0 ≤ M x := fun _ ↦ NNReal.coe_nonneg _
  have hM_meas : Measurable M := measurable_dyadicScalarMaxTrunc n g
  let μg := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
  have h1 : ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ =
      ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < M x} * ENNReal.ofReal (2 * t) ∂volume := by
    simpa only [show ∀ x, ∫ t in (0 : ℝ)..M x, 2 * t = M x ^ 2 from fun x ↦ by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring] using
      lintegral_comp_eq_lintegral_meas_lt_mul (g := fun t ↦ 2 * t) μ
        (Filter.Eventually.of_forall hM_nn) hM_meas.aemeasurable
        (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by linarith [Set.mem_Ioi.mp ht])
  have h2 : ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < M x} * ENNReal.ofReal (2 * t) ∂volume ≤
      2 * ∫⁻ x, ENNReal.ofReal (g x * M x) ∂μ := by
    have htail : ∫⁻ t in Set.Ioi (0 : ℝ), μg {x | t < M x} ∂volume =
        ∫⁻ x, ENNReal.ofReal (g x * M x) ∂μ := by
      rw [← lintegral_eq_lintegral_meas_lt μg (Filter.Eventually.of_forall hM_nn)
          hM_meas.aemeasurable,
        lintegral_withDensity_eq_lintegral_mul₀
          hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          (show Measurable fun x ↦ ENNReal.ofReal (M x) from
            ENNReal.measurable_ofReal.comp hM_meas).aemeasurable]
      exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, ENNReal.ofReal_mul (hg_nn x)]
    rw [← htail, ← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have hwt := weakType_dyadicScalarMaxTrunc n hg_nn hg_int (Set.mem_Ioi.mp ht)
    rw [withDensity_apply _ (measurableSet_lt measurable_const hM_meas),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_left_comm]
    gcongr
  have h3 : 2 * ∫⁻ x, ENNReal.ofReal (g x * M x) ∂μ ≤
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ +
        2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' (2 : ℝ≥0∞)⁻¹ _ (by simp),
      ← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top,
      ← lintegral_add_left (show Measurable fun x ↦ (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (M x ^ 2) from
        (ENNReal.measurable_ofReal.comp (hM_meas.pow_const 2)).const_mul _)]
    refine lintegral_mono fun x ↦ ?_
    simpa only [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr zero_le_two) (sq_nonneg _))
        (mul_nonneg zero_le_two (sq_nonneg _)),
      ENNReal.ofReal_mul (inv_nonneg.mpr zero_le_two), ENNReal.ofReal_inv_of_pos two_pos] using
      ENNReal.ofReal_le_ofReal (show 2 * (g x * M x) ≤ (2 : ℝ)⁻¹ * M x ^ 2 + 2 * g x ^ 2 by
        nlinarith [sq_nonneg (M x - 2 * g x)])
  set B : ℝ := ↑((UnitDyadic.leLevelFinset n).sup fun I ↦
    Real.toNNReal (⨍ y in I.toSet, g y ∂volume))
  have hfin : ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (b := ∫⁻ _x, ENNReal.ofReal (B ^ 2) ∂μ)
      (by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]; simp)
      (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hM_nn x)
        (NNReal.coe_le_coe.mpr (Finset.sup_mono_fun fun I _ ↦ by
          by_cases hx : x ∈ I.toSet <;> simp [hx])) 2))
  set I_M := ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ
  have hsub : (2 : ℝ≥0∞)⁻¹ * I_M ≤ 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ :=
    (ENNReal.add_le_add_iff_left (a := (2 : ℝ≥0∞)⁻¹ * I_M)
      (ENNReal.mul_ne_top (by simp) hfin)).mp (by
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; exact h1.le.trans (h2.trans h3))
  calc I_M = 2 * ((2 : ℝ≥0∞)⁻¹ * I_M) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 2 * (2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) := by gcongr
    _ = 4 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ := by rw [← mul_assoc]; norm_num

/-- Doob's $L^2$ maximal bound for the identity matrix weight $W \equiv I_d$ on $[0, 1)$:
$\|M_{I_d}^c f\|_{L^2([0, 1))}^2 \le 4 \|f\|_{L^2([0, 1))}^2$. -/
theorem hasMatrixConvexBodyMaximalBoundOn_const_one (d : ℕ) :
    HasMatrixConvexBodyMaximalBoundOn (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 4 := by
  intro f hf
  have hf_sq : ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (‖f x‖ ^ 2) ∂volume < ⊤ := by
    simpa only [matrixWeightedL2ENormSqOn_def, Matrix.weightedNorm_one] using hf.2
  have hg_int : IntegrableOn (fun x ↦ ‖f x‖) (Set.Ico (0 : ℝ) 1) volume := by
    refine ⟨hf.1.norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ norm_nonneg (f x))]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (show ‖f x‖ ≤ 1 + ‖f x‖ ^ 2 by nlinarith [sq_nonneg (‖f x‖ - 1)])) ?_
    simp_rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ico]
    exact ENNReal.add_lt_top.mpr ⟨by simp, hf_sq⟩
  have hf_int : IntegrableOn f (Set.Ico (0 : ℝ) 1) volume :=
    hg_int.mono' hf.1.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hone (v : EuclideanSpace ℝ (Fin d)) :
      (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by ext i; simp
  have htrunc_le (n : ℕ) (x : ℝ) :
      matrixConvexBodyMaximalTrunc n (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x ≤
        ENNReal.ofReal (dyadicScalarMaxTrunc n (fun y ↦ ‖f y‖) x) :=
    iSup_le fun I ↦ iSup_le fun hIn ↦ iSup_le fun hxI ↦
      iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦ by
        rw [setAverage_const I.volume_toSet_pos.ne' I.volume_toSet_ne_top 1, inv_one]
        simp_rw [hone, Matrix.weightedNorm_one]
        have h12 := (le_csSup (bddAbove_image_weightedNorm_convexBodyAvg
          (A := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one
          (hf_int.mono_set I.toSet_subset_Ico)) ⟨_, ⟨φ, hφm, hφb, rfl⟩, rfl⟩).trans
          (weightedSetNorm_convexBodyAvg_le (A := (1 : Matrix (Fin d) (Fin d) ℝ))
            Matrix.PosSemidef.one (hf_int.mono_set I.toSet_subset_Ico))
        exact ENNReal.ofReal_le_ofReal ((by
          simpa only [Matrix.weightedNorm_one, weightedSetNorm_def] using h12 :
            ‖⨍ y in I.toSet, φ y • f y ∂volume‖ ≤ ⨍ y in I.toSet, ‖f y‖ ∂volume).trans
          (le_dyadicScalarMaxTrunc hIn hxI))
  have hEq_iSup : (fun x ↦
        (matrixConvexBodyMaximal (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x) ^ 2) =
      fun x ↦ ⨆ n : ℕ,
        (matrixConvexBodyMaximalTrunc n (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x) ^ 2 := by
    ext x; rw [← iSup_matrixConvexBodyMaximalTrunc, sq, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    exact le_antisymm (iSup₂_le fun m n ↦ le_iSup_of_le (max m n) (by
      rw [sq]; exact mul_le_mul' (matrixConvexBodyMaximalTrunc_mono (le_max_left m n) _ _ x)
        (matrixConvexBodyMaximalTrunc_mono (le_max_right m n) _ _ x)))
      (iSup_le fun n ↦ le_iSup₂_of_le n n (by rw [sq]))
  rw [hEq_iSup, lintegral_iSup (fun n ↦
    (measurable_matrixConvexBodyMaximalTrunc n measurable_const f).pow_const 2)
    (fun _ _ hmn x ↦ pow_le_pow_left' (matrixConvexBodyMaximalTrunc_mono hmn _ _ x) 2)]
  refine iSup_le fun n ↦ ?_
  calc ∫⁻ x in Set.Ico (0 : ℝ) 1,
        (matrixConvexBodyMaximalTrunc n (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x) ^ 2 ∂volume
      ≤ ∫⁻ x in Set.Ico (0 : ℝ) 1,
          ENNReal.ofReal (dyadicScalarMaxTrunc n (fun y ↦ ‖f y‖) x ^ 2) ∂volume :=
        lintegral_mono fun x ↦ by
          rw [ENNReal.ofReal_pow (show 0 ≤ dyadicScalarMaxTrunc n _ x from NNReal.coe_nonneg _)]
          exact pow_le_pow_left' (htrunc_le n x) 2
    _ ≤ 4 * ∫⁻ x in Set.Ico (0 : ℝ) 1, ENNReal.ofReal (‖f x‖ ^ 2) ∂volume :=
        lintegral_sq_dyadicScalarMaxTrunc_le n (fun x ↦ norm_nonneg (f x)) hg_int
    _ = ((4 : ℝ≥0) : ℝ≥0∞) * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1)
          (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f := by
        simp [matrixWeightedL2ENormSqOn_def, Matrix.weightedNorm_one]

/-- The constant identity matrix weight satisfies `IsMatrixConvexBodyMaximalBounded`. -/
theorem isMatrixConvexBodyMaximalBounded_const_one (d : ℕ) :
    IsMatrixConvexBodyMaximalBounded (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  ⟨4, hasMatrixConvexBodyMaximalBoundOn_const_one d⟩

/-- Nontrivial `Fin 2` positive and negative witnesses for `HasMatrixConvexBodyMaximalBoundOn` and
`IsMatrixConvexBodyMaximalBounded`. -/
theorem matrixConvexBodyMaximalBounded_fin_two_witness :
    let W₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    Nontrivial (Fin 2) ∧ HasMatrixConvexBodyMaximalBoundOn W₁ 4 ∧
      ¬ HasMatrixConvexBodyMaximalBoundOn W₁ (1 / 2) ∧
      IsMatrixConvexBodyMaximalBounded W₁ ∧ ¬ IsMatrixConvexBodyMaximalBounded W₂ := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨inferInstance, hasMatrixConvexBodyMaximalBoundOn_const_one 2, ?_,
    isMatrixConvexBodyMaximalBounded_const_one 2, ?_⟩
  · intro hbound
    have hnorm1 : matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1)
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ e₀) = 1 := by
      simp [matrixWeightedL2ENormSqOn_def, e₀, PiLp.norm_single, Real.volume_Ico]
    have hle := hbound (fun _ ↦ e₀) ⟨measurable_const, by rw [hnorm1]; exact ENNReal.one_lt_top⟩
    have hge1 : (1 : ℝ≥0∞) ≤ ∫⁻ x in Set.Ico (0 : ℝ) 1,
        (matrixConvexBodyMaximal (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (fun _ ↦ e₀) x) ^ 2 ∂volume := by
      calc (1 : ℝ≥0∞) = ∫⁻ _x in Set.Ico (0 : ℝ) 1, (1 : ℝ≥0∞) ∂volume := by simp [Real.volume_Ico]
        _ ≤ _ := setLIntegral_mono' measurableSet_Ico fun _ hx ↦ by
            have hterm := le_matrixConvexBodyMaximal (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
              (fun _ ↦ e₀) (UnitDyadic.toSet_root.symm ▸ hx) (φ := fun _ ↦ 1) measurable_const
              (fun _ ↦ ⟨by norm_num, le_rfl⟩)
            have hone (v : EuclideanSpace ℝ (Fin 2)) :
                (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v := by ext i; simp
            rw [setAverage_const UnitDyadic.root.volume_toSet_pos.ne'
              UnitDyadic.root.volume_toSet_ne_top 1, inv_one] at hterm
            simp_rw [one_smul, hone] at hterm
            rw [setAverage_const UnitDyadic.root.volume_toSet_pos.ne'
              UnitDyadic.root.volume_toSet_ne_top e₀, Matrix.weightedNorm_one] at hterm
            simp only [e₀, PiLp.norm_single, norm_one, ENNReal.ofReal_one] at hterm
            simpa using pow_le_pow_left' hterm 2
    rw [hnorm1, mul_one] at hle
    exact not_lt.mpr (hge1.trans hle)
      (by rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_lt_coe]; norm_num)
  · rintro ⟨_, hC⟩
    classical
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let S := UnitDyadic.root.leftChild.toSet
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := S.piecewise (fun _ ↦ e₀) (fun _ ↦ e₁)
    have hAe₀ : A.toEuclideanLin e₀ = e₁ := by
      ext i; fin_cases i <;> simp [A, e₀, e₁, Matrix.toLpLin_apply]
    have hAe₁ : A.toEuclideanLin e₁ = e₀ := by
      ext i; fin_cases i <;> simp [A, e₀, e₁, Matrix.toLpLin_apply]
    have hAinv : A⁻¹ = A := Matrix.inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply])
    have he01 : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, PiLp.inner_apply]
    have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he01]
    have hfm : Measurable f :=
      measurable_const.piecewise UnitDyadic.root.leftChild.measurableSet_toSet measurable_const
    have hL2_zero : matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (fun _ ↦ A) f = 0 := by
      have hzero : ∀ x, Matrix.weightedNorm A (f x) = 0 := fun x ↦ by
        by_cases hx : x ∈ S
        · rw [show f x = e₀ from Set.piecewise_eq_of_mem _ _ _ hx, Matrix.weightedNorm_def,
            hAe₀, he01, Real.sqrt_zero]
        · rw [show f x = e₁ from Set.piecewise_eq_of_notMem _ _ _ hx, Matrix.weightedNorm_def,
            hAe₁, he10, Real.sqrt_zero]
      simp [matrixWeightedL2ENormSqOn_def, hzero]
    have hle := hC f ⟨hfm, by rw [hL2_zero]; exact ENNReal.zero_lt_top⟩
    rw [hL2_zero, mul_zero] at hle
    have hL : Set.EqOn (fun y ↦ A.toEuclideanLin (f y)) (fun _ ↦ e₁) S := fun _ hy ↦ by
      dsimp only; rw [show f _ = e₀ from Set.piecewise_eq_of_mem _ _ _ hy, hAe₀]
    have hR : Set.EqOn (fun y ↦ A.toEuclideanLin (f y)) (fun _ ↦ e₀)
        UnitDyadic.root.rightChild.toSet := fun _ hy ↦ by
      dsimp only
      rw [show f _ = e₁ from Set.piecewise_eq_of_notMem _ _ _
        (Set.disjoint_right.mp UnitDyadic.root.disjoint_leftChild_rightChild hy), hAe₁]
    have havgAf : (⨍ y in UnitDyadic.root.toSet, A.toEuclideanLin (f y) ∂volume) =
        (2 : ℝ)⁻¹ • (e₁ + e₀) := by
      have hint : IntegrableOn (fun y ↦ A.toEuclideanLin (f y)) UnitDyadic.root.toSet volume := by
        rw [UnitDyadic.toSet_eq_leftChild_union_rightChild]
        exact ((integrableOn_const (hs := UnitDyadic.root.leftChild.volume_toSet_ne_top)).congr_fun
            hL.symm UnitDyadic.root.leftChild.measurableSet_toSet).union
          ((integrableOn_const (hs := UnitDyadic.root.rightChild.volume_toSet_ne_top)).congr_fun
            hR.symm UnitDyadic.root.rightChild.measurableSet_toSet)
      rw [UnitDyadic.setAverage_eq_half_add_children _ hint,
        setAverage_congr_fun UnitDyadic.root.leftChild.measurableSet_toSet
          (Filter.Eventually.of_forall hL),
        setAverage_congr_fun UnitDyadic.root.rightChild.measurableSet_toSet
          (Filter.Eventually.of_forall hR),
        setAverage_const UnitDyadic.root.leftChild.volume_toSet_pos.ne'
          UnitDyadic.root.leftChild.volume_toSet_ne_top,
        setAverage_const UnitDyadic.root.rightChild.volume_toSet_pos.ne'
          UnitDyadic.root.rightChild.volume_toSet_ne_top]
    have hpos : (0 : ℝ≥0∞) < ∫⁻ x in Set.Ico (0 : ℝ) 1,
        (matrixConvexBodyMaximal (fun _ ↦ A) f x) ^ 2 ∂volume := by
      have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.sqrt (1 / 2 : ℝ)) ^ 2 := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
        exact ENNReal.ofReal_pos.mpr (by norm_num)
      calc (0 : ℝ≥0∞) < ∫⁻ _x in Set.Ico (0 : ℝ) 1,
              ENNReal.ofReal (Real.sqrt (1 / 2 : ℝ)) ^ 2 ∂volume := by
            rw [setLIntegral_const, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one]
            exact hc
        _ ≤ _ := setLIntegral_mono' measurableSet_Ico fun _ hx ↦ by
            have hterm := le_matrixConvexBodyMaximal (fun _ ↦ A) f
              (UnitDyadic.toSet_root.symm ▸ hx) (φ := fun _ ↦ 1) measurable_const
              (fun _ ↦ ⟨by norm_num, le_rfl⟩)
            simp only [one_smul] at hterm
            rw [setAverage_const UnitDyadic.root.volume_toSet_pos.ne'
              UnitDyadic.root.volume_toSet_ne_top A, hAinv, havgAf, map_smul, map_add, hAe₁, hAe₀,
              Matrix.weightedNorm_def, map_smul, map_add, hAe₀, hAe₁, inner_smul_left,
              inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
              show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀], show ⟪e₁, e₁⟫_ℝ = 1 by simp [e₁],
              he01, he10] at hterm
            simp only [conj_trivial, show (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * (0 + 1 + (1 + 0))) = 1 / 2 by
              norm_num] at hterm
            exact pow_le_pow_left' hterm 2
    exact not_lt.mpr hle hpos

end Boundedness

/-! ### Section 3: Linearization Lower Bounds -/

section Linearization

variable {d : ℕ}

/-- Identity expressing `|s| · ‖(⨍_s W)^{1/2} v‖^2` via the matrix set integral `∫_s W`. -/
theorem ofReal_volume_real_mul_weightedNorm_setAverage_sq {s : Set ℝ}
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn s W) (hsTop : volume s ≠ ⊤)
    (v : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (volume.real s * Matrix.weightedNorm (⨍ x in s, W x ∂volume) v ^ 2) =
      ENNReal.ofReal ⟪v, (∫ x in s, W x ∂volume).toEuclideanLin v⟫_ℝ := by
  by_cases hs0 : volume s = 0
  · simp [measureReal_def, hs0, Measure.restrict_eq_zero.mpr hs0]
  · have hpos : 0 < volume.real s := by rw [measureReal_def]; exact ENNReal.toReal_pos hs0 hsTop
    have hpsd := Matrix.posSemidef_setAverage hW.2.1 (fun x hx ↦ (hW.2.2 x hx).posSemidef)
    rw [Matrix.weightedNorm_sq_of_posSemidef hpsd, setAverage_eq, map_smul,
      LinearMap.smul_apply, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

private lemma sum_term_le_lintegral_sq_finset {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W) {M : ℝ → ℝ≥0∞} (𝔉 : Finset UnitDyadic)
    {S : UnitDyadic → Set ℝ} (hSm : ∀ I, MeasurableSet (S I)) (hSsub : ∀ I, S I ⊆ I.toSet)
    (hSdisj : Pairwise fun I J ↦ Disjoint (S I) (S J))
    (v : UnitDyadic → EuclideanSpace ℝ (Fin d))
    (hpt : ∀ I x, x ∈ S I → ENNReal.ofReal (Matrix.weightedNorm (W x) (v I)) ≤ M x) :
    ∑ I ∈ 𝔉, ENNReal.ofReal (volume.real (S I) *
        Matrix.weightedNorm (⨍ x in S I, W x ∂volume) (v I) ^ 2) ≤
      ∫⁻ x in Set.Ico (0 : ℝ) 1, (M x) ^ 2 ∂volume := by
  calc _ ≤ ∑ I ∈ 𝔉, ∫⁻ x in S I, (M x) ^ 2 ∂volume := Finset.sum_le_sum fun I _ ↦ by
        have hsIco : S I ⊆ Set.Ico (0 : ℝ) 1 := (hSsub I).trans I.toSet_subset_Ico
        have hsTop := ne_top_of_le_ne_top I.volume_toSet_ne_top (measure_mono (hSsub I))
        rw [ofReal_volume_real_mul_weightedNorm_setAverage_sq (hW.mono hsIco) hsTop (v I),
          ← matrixWeightedL2ENormSqOn_const_vec (hW.mono hsIco) (v I),
          matrixWeightedL2ENormSqOn_def]
        exact setLIntegral_mono' (hSm I) fun x hx ↦ by
          rw [ENNReal.ofReal_pow (Matrix.weightedNorm_nonneg _ _)]
          exact pow_le_pow_left' (hpt I x hx) 2
    _ = ∫⁻ x in ⋃ I ∈ 𝔉, S I, (M x) ^ 2 ∂volume :=
        (lintegral_biUnion_finset (fun _ _ _ _ hne ↦ hSdisj hne) (fun I _ ↦ hSm I) _).symm
    _ ≤ ∫⁻ x in Set.Ico (0 : ℝ) 1, (M x) ^ 2 ∂volume :=
        lintegral_mono_set (Set.iUnion₂_subset fun I _ ↦ (hSsub I).trans I.toSet_subset_Ico)

/-- Finite-sum linearization lower bound for `matrixConvexBodyMaximal`: for pairwise disjoint
measurable subsets $S_I \subseteq I$ and measurable multipliers $|\varphi_I| \le 1$,
$\sum_{I \in \mathfrak{F}} |S_I| \|(\fint_{S_I} W)^{1/2} \langle W \rangle_I^{-1}
\langle \varphi_I W f \rangle_I\|^2 \le \int_{[0, 1)} (M_W^c f(x))^2 \, dx$. -/
theorem sum_le_lintegral_sq_matrixConvexBodyMaximal_finset
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (𝔉 : Finset UnitDyadic)
    {S : UnitDyadic → Set ℝ} (hSm : ∀ I, MeasurableSet (S I)) (hSsub : ∀ I, S I ⊆ I.toSet)
    (hSdisj : Pairwise fun I J ↦ Disjoint (S I) (S J))
    {φ : UnitDyadic → ℝ → ℝ} (hφm : ∀ I, Measurable (φ I))
    (hφb : ∀ I x, φ I x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ I ∈ 𝔉, ENNReal.ofReal (volume.real (S I) *
        Matrix.weightedNorm (⨍ x in S I, W x ∂volume)
          ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
            (⨍ y in I.toSet, φ I y • (W y).toEuclideanLin (f y) ∂volume)) ^ 2) ≤
      ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume :=
  sum_term_le_lintegral_sq_finset hW 𝔉 hSm hSsub hSdisj _ fun I _ hx ↦
    le_matrixConvexBodyMaximal W f (hSsub I hx) (hφm I) (hφb I)

/-- Countable-series linearization lower bound for `matrixConvexBodyMaximal` over all
`I : UnitDyadic`. -/
theorem tsum_le_lintegral_sq_matrixConvexBodyMaximal
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W)
    (f : ℝ → EuclideanSpace ℝ (Fin d))
    {S : UnitDyadic → Set ℝ} (hSm : ∀ I, MeasurableSet (S I)) (hSsub : ∀ I, S I ⊆ I.toSet)
    (hSdisj : Pairwise fun I J ↦ Disjoint (S I) (S J))
    {φ : UnitDyadic → ℝ → ℝ} (hφm : ∀ I, Measurable (φ I))
    (hφb : ∀ I x, φ I x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑' I : UnitDyadic, ENNReal.ofReal (volume.real (S I) *
        Matrix.weightedNorm (⨍ x in S I, W x ∂volume)
          ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
            (⨍ y in I.toSet, φ I y • (W y).toEuclideanLin (f y) ∂volume)) ^ 2) ≤
      ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume := by
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun 𝔉 ↦
    sum_le_lintegral_sq_matrixConvexBodyMaximal_finset hW f 𝔉 hSm hSsub hSdisj hφm hφb

/-- Finite-sum linearization lower bound for `matrixDyadicMaximal`. -/
theorem sum_le_lintegral_sq_matrixDyadicMaximal_finset
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) W)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (𝔉 : Finset UnitDyadic)
    {S : UnitDyadic → Set ℝ} (hSm : ∀ I, MeasurableSet (S I)) (hSsub : ∀ I, S I ⊆ I.toSet)
    (hSdisj : Pairwise fun I J ↦ Disjoint (S I) (S J)) :
    ∑ I ∈ 𝔉, ENNReal.ofReal (volume.real (S I) *
        Matrix.weightedNorm (⨍ x in S I, W x ∂volume)
          ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
            (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume)) ^ 2) ≤
      ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixDyadicMaximal W f x) ^ 2 ∂volume :=
  sum_term_le_lintegral_sq_finset hW 𝔉 hSm hSsub hSdisj _ fun I _ hx ↦
    le_matrixDyadicMaximal W f (hSsub I hx)

end Linearization

/-! ### Section 4: Scaling, Affine Transplant Invariance, and Infinite Shell Gluing -/

section ScalingAndTransplant

variable {d : ℕ}

private lemma matrix_inv_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin d) (Fin d) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  cases d with
  | zero => exact Subsingleton.elim _ _
  | succ _ =>
    rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_smul, Fintype.card_fin, Matrix.adjugate_smul,
      Fintype.card_fin, Nat.add_sub_cancel, Ring.inverse_eq_inv', mul_inv, smul_smul, smul_smul]
    congr 1; field_simp [hc]; ring

/-- Positive scalar scaling of the matrix weight scales `matrixConvexBodyMaximal` by `√c`. -/
theorem matrixConvexBodyMaximal_smul_weight {c : ℝ} (hc : 0 < c)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximal (fun y ↦ c • W y) f x =
      ENNReal.ofReal (Real.sqrt c) * matrixConvexBodyMaximal W f x := by
  rw [matrixConvexBodyMaximal_def, matrixConvexBodyMaximal_def]; simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun φ ↦
    iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  have havgW : (⨍ y in I.toSet, c • W y ∂volume) = c • ⨍ y in I.toSet, W y ∂volume := by
    rw [setAverage_eq, setAverage_eq, integral_smul, smul_comm]
  have havgWf : (⨍ y in I.toSet, φ y • (c • W y).toEuclideanLin (f y) ∂volume) =
      c • ⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume := by
    rw [show (fun y ↦ φ y • (c • W y).toEuclideanLin (f y)) =
        fun y ↦ c • (φ y • (W y).toEuclideanLin (f y)) by ext y i; simp [smul_comm (φ y) c],
      setAverage_eq, setAverage_eq, integral_smul, smul_comm]
  rw [havgW, matrix_inv_smul_of_ne_zero hc.ne', havgWf, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul, Matrix.weightedNorm_smul_matrix hc.le,
    ENNReal.ofReal_mul (Real.sqrt_nonneg c)]

/-- Scalar scaling of the vector function scales `matrixConvexBodyMaximal` by `|c|`. -/
theorem matrixConvexBodyMaximal_smul_fun (c : ℝ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximal W (fun y ↦ c • f y) x =
      ENNReal.ofReal |c| * matrixConvexBodyMaximal W f x := by
  rw [matrixConvexBodyMaximal_def, matrixConvexBodyMaximal_def]; simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun φ ↦
    iSup_congr fun _ ↦ iSup_congr fun _ ↦ ?_
  have havgWf : (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (c • f y) ∂volume) =
      c • ⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume := by
    rw [show (fun y ↦ φ y • (W y).toEuclideanLin (c • f y)) =
        fun y ↦ c • (φ y • (W y).toEuclideanLin (f y)) by
          ext y i; simp [map_smul, smul_comm (φ y) c],
      setAverage_eq, setAverage_eq, integral_smul, smul_comm]
  rw [havgWf, map_smul, Matrix.weightedNorm_smul, ENNReal.ofReal_mul (abs_nonneg c)]

theorem lintegral_sq_matrixConvexBodyMaximal_smul_weight (s : Set ℝ) {c : ℝ} (hc : 0 < c)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x in s, (matrixConvexBodyMaximal (fun y ↦ c • W y) f x) ^ 2 ∂volume =
      ENNReal.ofReal c * ∫⁻ x in s, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume := by
  simp_rw [matrixConvexBodyMaximal_smul_weight hc, mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc.le]
  exact lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top

theorem lintegral_sq_matrixConvexBodyMaximal_smul_fun (s : Set ℝ) (c : ℝ)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x in s, (matrixConvexBodyMaximal W (fun y ↦ c • f y) x) ^ 2 ∂volume =
      ENNReal.ofReal (c ^ 2) * ∫⁻ x in s, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume := by
  simp_rw [matrixConvexBodyMaximal_smul_fun, mul_pow, ← ENNReal.ofReal_pow (abs_nonneg c), sq_abs]
  exact lintegral_const_mul' (ENNReal.ofReal (c ^ 2)) _ ENNReal.ofReal_ne_top

/-- Explicit affine measurable equivalence `x ↦ 2^(k+1) * x - 1` mapping the `k`-th shell interval
`[2^{-(k+1)}, 2^{-k})` onto `[0, 1)`. -/
noncomputable def shellAffine (k : ℕ) : ℝ ≃ᵐ ℝ where
  toFun x := (2 : ℝ) ^ (k + 1) * x - 1
  invFun y := (y + 1) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
  left_inv x := by
    dsimp only; rw [sub_add_cancel, zpow_neg, zpow_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]
  right_inv y := by
    dsimp only; rw [mul_comm (y + 1), ← mul_assoc, zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (by positivity), one_mul, add_sub_cancel_right]
  measurable_toFun := (measurable_const.mul measurable_id).sub measurable_const
  measurable_invFun := (measurable_id.add measurable_const).mul measurable_const

@[simp, grind =] theorem shellAffine_apply (k : ℕ) (x : ℝ) :
    shellAffine k x = (2 : ℝ) ^ (k + 1) * x - 1 := rfl

@[simp, grind =] theorem shellAffine_symm_apply (k : ℕ) (y : ℝ) :
    (shellAffine k).symm y = (y + 1) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := rfl

theorem shellAffine_preimage_toSet (k : ℕ) (I : UnitDyadic) :
    shellAffine k ⁻¹' I.toSet = (UnitDyadic.transplant k I).toSet := by
  rw [UnitDyadic.toSet_transplant]; ext x; simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun hx ↦ ⟨shellAffine k x, hx, (shellAffine k).left_inv x⟩, fun ⟨t, ht, hEq⟩ ↦ by
    rwa [show shellAffine k x = t by rw [← hEq]; exact (shellAffine k).right_inv t]⟩

theorem shellAffine_preimage_Ico (k : ℕ) :
    shellAffine k ⁻¹' Set.Ico (0 : ℝ) 1 = (UnitDyadic.shellInterval k).toSet := by
  rw [← UnitDyadic.toSet_root, shellAffine_preimage_toSet, UnitDyadic.transplant_root]

theorem map_volume_shellAffine (k : ℕ) :
    Measure.map (shellAffine k) volume =
      ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) • volume := by
  have hcomp : (shellAffine k : ℝ → ℝ) =
      (fun u ↦ u + (-1 : ℝ)) ∘ (fun x ↦ ((2 : ℝ) ^ (k + 1)) • x) := by
    ext x; simp [sub_eq_add_neg, smul_eq_mul]
  rw [hcomp, ← Measure.map_map (measurable_add_const (-1 : ℝ)) (measurable_const_smul _),
    Measure.map_addHaar_smul volume (by positivity : (2 : ℝ) ^ (k + 1) ≠ 0),
    Module.finrank_self, pow_one, abs_of_nonneg (by positivity), ← zpow_natCast, ← zpow_neg,
    Measure.map_smul, map_add_right_eq_self]
  exact (measurable_add_const (-1 : ℝ)).aemeasurable

theorem setLIntegral_comp_shellAffine (k : ℕ) {s : Set ℝ} (hs : MeasurableSet s) (g : ℝ → ℝ≥0∞) :
    ∫⁻ x in shellAffine k ⁻¹' s, g (shellAffine k x) ∂volume =
      ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) * ∫⁻ y in s, g y ∂volume := by
  have hind : (shellAffine k ⁻¹' s).indicator (fun x ↦ g (shellAffine k x)) =
      fun x ↦ s.indicator g (shellAffine k x) := by
    ext x; by_cases hx : shellAffine k x ∈ s
    · rw [Set.indicator_of_mem (show x ∈ shellAffine k ⁻¹' s from hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (show x ∉ shellAffine k ⁻¹' s from hx),
        Set.indicator_of_notMem hx]
  rw [← lintegral_indicator ((shellAffine k).measurable hs), hind,
    ← lintegral_map_equiv (s.indicator g) (shellAffine k), map_volume_shellAffine,
    lintegral_smul_measure, lintegral_indicator hs]; rfl

theorem setIntegral_comp_shellAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (s : Set ℝ) (g : ℝ → E) :
    ∫ x in shellAffine k ⁻¹' s, g (shellAffine k x) ∂volume =
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) • ∫ y in s, g y ∂volume := by
  rw [(setIntegral_map_equiv (μ := volume) (shellAffine k) g s).symm, map_volume_shellAffine,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (zpow_nonneg zero_le_two _)]

theorem setAverage_comp_shellAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (I : UnitDyadic) (g : ℝ → E) :
    ⨍ x in (UnitDyadic.transplant k I).toSet, g (shellAffine k x) ∂volume =
      ⨍ y in I.toSet, g y ∂volume := by
  rw [← shellAffine_preimage_toSet, setAverage_eq, setAverage_eq, setIntegral_comp_shellAffine,
    shellAffine_preimage_toSet, UnitDyadic.volume_real_toSet, UnitDyadic.volume_real_toSet,
    UnitDyadic.length_transplant, smul_smul, mul_inv, mul_assoc,
    inv_mul_cancel₀ (zpow_pos two_pos _).ne', mul_one]

/-- Transplant of a matrix weight `W` from `[0, 1)` into the `k`-th shell interval. -/
noncomputable def transplantWeight (k : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    ℝ → Matrix (Fin d) (Fin d) ℝ := fun x ↦ W (shellAffine k x)

theorem transplantWeight_def (k : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    transplantWeight k W = fun x ↦ W (shellAffine k x) := rfl

@[simp, grind =] theorem transplantWeight_apply (k : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ) : transplantWeight k W x = W (shellAffine k x) := rfl

@[fun_prop] theorem measurable_transplantWeight (k : ℕ) {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : Measurable W) : Measurable (transplantWeight k W) := hW.comp (shellAffine k).measurable

/-- Transplant of a vector field `f` from `[0, 1)` into the `k`-th shell interval. -/
noncomputable def transplantFun (k : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    ℝ → EuclideanSpace ℝ (Fin d) := fun x ↦ f (shellAffine k x)

theorem transplantFun_def (k : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    transplantFun k f = fun x ↦ f (shellAffine k x) := rfl

@[simp, grind =] theorem transplantFun_apply (k : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    transplantFun k f x = f (shellAffine k x) := rfl

@[fun_prop] theorem measurable_transplantFun (k : ℕ) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) : Measurable (transplantFun k f) := hf.comp (shellAffine k).measurable

/-- Exact scaling of `matrixWeightedL2ENormSqOn` under affine transplant to `shellInterval k`. -/
theorem matrixWeightedL2ENormSqOn_transplant (k : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixWeightedL2ENormSqOn (UnitDyadic.shellInterval k).toSet
        (transplantWeight k W) (transplantFun k f) =
      ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) *
        matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f := by
  rw [matrixWeightedL2ENormSqOn_def, matrixWeightedL2ENormSqOn_def, ← shellAffine_preimage_Ico]
  exact setLIntegral_comp_shellAffine k measurableSet_Ico
    (fun y ↦ ENNReal.ofReal (Matrix.weightedNorm (W y) (f y) ^ 2))

/-- Local pointwise lower bound for `matrixConvexBodyMaximal`: if `(W', f')` agrees with
`(transplantWeight k W, transplantFun k f)` on `shellInterval k`, then
`M_W^c f (shellAffine k x) ≤ M_{W'}^c f' x` for every `x ∈ shellInterval k`. -/
theorem matrixConvexBodyMaximal_shellAffine_le_of_eqOn {k : ℕ}
    {W W' : ℝ → Matrix (Fin d) (Fin d) ℝ} {f f' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hW : Set.EqOn W' (transplantWeight k W) (UnitDyadic.shellInterval k).toSet)
    (hf : Set.EqOn f' (transplantFun k f) (UnitDyadic.shellInterval k).toSet)
    {x : ℝ} (hx : x ∈ (UnitDyadic.shellInterval k).toSet) :
    matrixConvexBodyMaximal W f (shellAffine k x) ≤ matrixConvexBodyMaximal W' f' x :=
  iSup_le fun I ↦ iSup_le fun hxI ↦ iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦ by
    have hxT : x ∈ (UnitDyadic.transplant k I).toSet := by rwa [← shellAffine_preimage_toSet]
    have hsub := UnitDyadic.toSet_transplant_subset_shellInterval k I
    have havgW : (⨍ z in (UnitDyadic.transplant k I).toSet, W' z ∂volume) =
        ⨍ y in I.toSet, W y ∂volume :=
      (setAverage_congr_fun (UnitDyadic.transplant k I).measurableSet_toSet
        (Filter.Eventually.of_forall (hW.mono hsub))).trans (setAverage_comp_shellAffine k I W)
    have havgWf : (⨍ z in (UnitDyadic.transplant k I).toSet,
          φ (shellAffine k z) • (W' z).toEuclideanLin (f' z) ∂volume) =
        ⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume :=
      (setAverage_congr_fun (UnitDyadic.transplant k I).measurableSet_toSet
        (Filter.Eventually.of_forall fun z hz ↦ by
          rw [hW (hsub hz), hf (hsub hz)]; rfl)).trans
        (setAverage_comp_shellAffine k I (fun y ↦ φ y • (W y).toEuclideanLin (f y)))
    have hle := le_matrixConvexBodyMaximal W' f' hxT
      (show Measurable fun z ↦ φ (shellAffine k z) from hφm.comp (shellAffine k).measurable)
      (fun z ↦ hφb (shellAffine k z))
    rwa [hW hx, transplantWeight_apply, havgW, havgWf] at hle

/-- $L^2$ transplant lower bound for `matrixConvexBodyMaximal` under local agreement on
`shellInterval k`. -/
theorem le_lintegral_sq_matrixConvexBodyMaximal_of_eqOn {k : ℕ}
    {W W' : ℝ → Matrix (Fin d) (Fin d) ℝ} {f f' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hW : Set.EqOn W' (transplantWeight k W) (UnitDyadic.shellInterval k).toSet)
    (hf : Set.EqOn f' (transplantFun k f) (UnitDyadic.shellInterval k).toSet) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) *
        ∫⁻ y in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f y) ^ 2 ∂volume ≤
      ∫⁻ x in (UnitDyadic.shellInterval k).toSet,
        (matrixConvexBodyMaximal W' f' x) ^ 2 ∂volume := by
  rw [← setLIntegral_comp_shellAffine k measurableSet_Ico
    (fun y ↦ (matrixConvexBodyMaximal W f y) ^ 2), shellAffine_preimage_Ico]
  exact setLIntegral_mono' (UnitDyadic.shellInterval k).measurableSet_toSet fun _ hx ↦
    pow_le_pow_left' (matrixConvexBodyMaximal_shellAffine_le_of_eqOn hW hf hx) 2

/-- $L^2$ transplant lower bound for `(transplantWeight k W, transplantFun k f)` on
`shellInterval k`. -/
theorem le_lintegral_sq_matrixConvexBodyMaximal_transplant (k : ℕ)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) *
        ∫⁻ y in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f y) ^ 2 ∂volume ≤
      ∫⁻ x in (UnitDyadic.shellInterval k).toSet,
        (matrixConvexBodyMaximal (transplantWeight k W) (transplantFun k f) x) ^ 2 ∂volume :=
  le_lintegral_sq_matrixConvexBodyMaximal_of_eqOn (Set.eqOn_refl _ _) (Set.eqOn_refl _ _)

/-- Piecewise gluing of a sequence `g : ℕ → ℝ → α` across the pairwise disjoint shell intervals
`(UnitDyadic.shellInterval k).toSet`, taking `default` outside `(0, 1)`. -/
noncomputable def shellPiecewise {α : Type*} (g : ℕ → ℝ → α) (default : ℝ → α) (x : ℝ) : α := by
  classical
  exact if h : ∃ k : ℕ, x ∈ (UnitDyadic.shellInterval k).toSet then g (Nat.find h) x else default x

theorem shellPiecewise_of_mem {α : Type*} (g : ℕ → ℝ → α) (default : ℝ → α)
    {k : ℕ} {x : ℝ} (hx : x ∈ (UnitDyadic.shellInterval k).toSet) :
    shellPiecewise g default x = g k x := by
  classical
  have hex : ∃ m : ℕ, x ∈ (UnitDyadic.shellInterval m).toSet := ⟨k, hx⟩
  simp only [shellPiecewise, hex, ↓reduceDIte]
  rw [show Nat.find hex = k by
    by_contra hne
    exact Set.disjoint_left.mp (UnitDyadic.pairwise_disjoint_shellInterval hne)
      (Nat.find_spec hex) hx]

theorem shellPiecewise_of_notMem {α : Type*} (g : ℕ → ℝ → α) (default : ℝ → α)
    {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) : shellPiecewise g default x = default x := by
  classical
  have hnot : ¬ ∃ m : ℕ, x ∈ (UnitDyadic.shellInterval m).toSet := fun ⟨m, hm⟩ ↦
    hx (UnitDyadic.iUnion_shellInterval ▸ Set.mem_iUnion.mpr ⟨m, hm⟩)
  simp only [shellPiecewise, hnot, ↓reduceDIte]

theorem eqOn_shellPiecewise {α : Type*} (g : ℕ → ℝ → α) (default : ℝ → α) (k : ℕ) :
    Set.EqOn (shellPiecewise g default) (g k) (UnitDyadic.shellInterval k).toSet :=
  fun _ hx ↦ shellPiecewise_of_mem g default hx

/-- Measurability of `shellPiecewise g default` when every piece and the default are measurable. -/
@[fun_prop] theorem measurable_shellPiecewise {α : Type*} [MeasurableSpace α]
    {g : ℕ → ℝ → α} {default : ℝ → α} (hg : ∀ k, Measurable (g k)) (hd : Measurable default) :
    Measurable (shellPiecewise g default) := fun s hs ↦ by
  have hpre : shellPiecewise g default ⁻¹' s = ((Set.Ioo (0 : ℝ) 1)ᶜ ∩ default ⁻¹' s) ∪
      ⋃ k : ℕ, ((UnitDyadic.shellInterval k).toSet ∩ g k ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iUnion]
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (UnitDyadic.iUnion_shellInterval.symm ▸ hx)
      rw [shellPiecewise_of_mem g default hxk]
      refine ⟨fun hgs ↦ Or.inr ⟨k, hxk, hgs⟩, ?_⟩
      rintro (⟨hnot, _⟩ | ⟨m, hxm, hgm⟩)
      · exact (hnot hx).elim
      · have hmk : m = k := by_contra fun hne ↦
          Set.disjoint_left.mp (UnitDyadic.pairwise_disjoint_shellInterval hne) hxm hxk
        rwa [← hmk]
    · rw [shellPiecewise_of_notMem g default hx]
      refine ⟨fun hds ↦ Or.inl ⟨hx, hds⟩, ?_⟩
      rintro (⟨_, hds⟩ | ⟨k, hxk, _⟩)
      · exact hds
      · exact (hx (UnitDyadic.iUnion_shellInterval ▸ Set.mem_iUnion.mpr ⟨k, hxk⟩)).elim
  rw [hpre]
  exact (measurableSet_Ioo.compl.inter (hd hs)).union
    (MeasurableSet.iUnion fun k ↦ (UnitDyadic.shellInterval k).measurableSet_toSet.inter (hg k hs))

/-- Positive $L^1$-normalization factor `(1 + ∫_{[0,1)} ‖W‖)⁻¹` used to glue shell weights. -/
noncomputable def shellWeightScale (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 + ∫ y in Set.Ico (0 : ℝ) 1, ‖W y‖ ∂volume)⁻¹

theorem shellWeightScale_pos (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : 0 < shellWeightScale W := by
  have hnn : 0 ≤ ∫ y in Set.Ico (0 : ℝ) 1, ‖W y‖ ∂volume := integral_nonneg fun _ ↦ norm_nonneg _
  exact inv_pos.mpr (by linarith)

/-- Global matrix weight obtained by gluing normalized shell transplants of `W` across
`(UnitDyadic.shellInterval k).toSet` and setting `1` outside `(0, 1)`. -/
noncomputable def gluedShellWeight (W : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ) :
    ℝ → Matrix (Fin d) (Fin d) ℝ :=
  shellPiecewise (fun k x ↦ shellWeightScale (W k) • transplantWeight k (W k) x) (fun _ ↦ 1)

/-- Normalized glued vector field paired with `gluedShellWeight W`, supported on `(0, 1)`. -/
noncomputable def gluedShellFun (W : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℕ → ℝ → EuclideanSpace ℝ (Fin d)) : ℝ → EuclideanSpace ℝ (Fin d) :=
  shellPiecewise
    (fun k x ↦ (Real.sqrt (shellWeightScale (W k) *
      (matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k)).toReal))⁻¹ •
      transplantFun k (f k) x)
    (fun _ ↦ 0)

private lemma tsum_ofReal_two_zpow_neg_succ :
    ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) = 1 := by
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) =
      ((2 : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    rw [zpow_neg, zpow_natCast, pow_succ', mul_inv, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [ENNReal.sub_eq_of_eq_add (by simp) ENNReal.inv_two_add_inv_two.symm,
    ENNReal.mul_inv_cancel (by simp) (by simp)]

private lemma shell_norm_cancel {c : ℝ} (hc : 0 < c) {M : ℝ≥0∞} (h0 : 0 < M) (hT : M < ⊤) :
    ENNReal.ofReal c * ENNReal.ofReal ((Real.sqrt (c * M.toReal))⁻¹ ^ 2) * M = 1 := by
  set N := M.toReal
  have hNpos : 0 < N := ENNReal.toReal_pos h0.ne' hT.ne
  rw [inv_pow, Real.sq_sqrt (mul_nonneg hc.le hNpos.le), ← ENNReal.ofReal_toReal hT.ne,
    mul_right_comm, ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_mul (mul_nonneg hc.le hNpos.le),
    mul_inv_cancel₀ (mul_pos hc hNpos).ne', ENNReal.ofReal_one]

/-- The glued weight `gluedShellWeight W` is a global matrix weight on `ℝ` whenever each `W k`
is a matrix weight on `[0, 1)`. -/
theorem isMatrixWeight_gluedShellWeight {W : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : ∀ k, IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) (W k)) :
    IsMatrixWeight (gluedShellWeight W) := by
  have hmeas : Measurable (gluedShellWeight W) := measurable_shellPiecewise
    (fun k ↦ (measurable_transplantWeight k (hW k).1).const_smul (shellWeightScale (W k)))
    measurable_const
  have hpd : ∀ x, (gluedShellWeight W x).PosDef := fun x ↦ by
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (UnitDyadic.iUnion_shellInterval.symm ▸ hx)
      rw [gluedShellWeight, shellPiecewise_of_mem _ _ hxk, transplantWeight_apply]
      exact ((hW k).2.2 _ (by rwa [← Set.mem_preimage, shellAffine_preimage_Ico])).smul
        (shellWeightScale_pos (W k))
    · rw [gluedShellWeight, shellPiecewise_of_notMem _ _ hx]; exact Matrix.PosDef.one
  have hint_Ioo : IntegrableOn (gluedShellWeight W) (Set.Ioo (0 : ℝ) 1) volume := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← UnitDyadic.iUnion_shellInterval,
      lintegral_iUnion (fun k ↦ (UnitDyadic.shellInterval k).measurableSet_toSet)
        UnitDyadic.pairwise_disjoint_shellInterval]
    refine lt_of_le_of_lt (tsum_le_tsum fun k ↦ ?_)
      (tsum_ofReal_two_zpow_neg_succ.symm ▸ ENNReal.one_lt_top)
    have hEq : Set.EqOn (fun x ↦ ‖gluedShellWeight W x‖ₑ)
        (fun x ↦ ENNReal.ofReal (shellWeightScale (W k)) * ENNReal.ofReal ‖W k (shellAffine k x)‖)
        (UnitDyadic.shellInterval k).toSet := fun _ hx ↦ by
      dsimp only
      rw [gluedShellWeight, shellPiecewise_of_mem _ _ hx, transplantWeight_apply, eNorm_smul,
        Real.eNorm_eq_ofReal (shellWeightScale_pos (W k)).le, ofReal_norm]
    rw [setLIntegral_congr_fun (UnitDyadic.shellInterval k).measurableSet_toSet hEq,
      ← shellAffine_preimage_Ico,
      setLIntegral_comp_shellAffine k measurableSet_Ico
        (fun y ↦ ENNReal.ofReal (shellWeightScale (W k)) * ENNReal.ofReal ‖W k y‖),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (hW k).2.1.norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_mul (shellWeightScale_pos (W k)).le]
    have hle1 : shellWeightScale (W k) * ∫ y in Set.Ico (0 : ℝ) 1, ‖W k y‖ ∂volume ≤ 1 := by
      have hnn : 0 ≤ ∫ y in Set.Ico (0 : ℝ) 1, ‖W k y‖ ∂volume :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [shellWeightScale, inv_mul_le_iff₀ (by linarith)]; linarith
    calc _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) * ENNReal.ofReal 1 := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by simp
  have hloc : LocallyIntegrable (gluedShellWeight W) volume := by
    have hsplit : gluedShellWeight W = (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (Set.Ioo (0 : ℝ) 1).indicator (fun x ↦ gluedShellWeight W x - 1) := by
      ext x i j; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem hx]
      · simp [gluedShellWeight, shellPiecewise_of_notMem _ _ hx, Set.indicator_of_notMem hx]
    rw [hsplit]
    exact (locallyIntegrable_const _).add (((integrable_indicator_iff measurableSet_Ioo).mpr
      (hint_Ioo.sub (integrableOn_const (hs := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)))).locallyIntegrable)
  exact ⟨hmeas, hloc, hpd⟩

/-- The normalized glued function has global $L^2_{\widetilde{W}}(\mathbb{R})$ norm equal to `1`. -/
theorem matrixWeightedL2ENormSq_gluedShellFun {W : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℕ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k, MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) (W k) (f k))
    (hpos : ∀ k, 0 < matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k)) :
    matrixWeightedL2ENormSq (gluedShellWeight W) (gluedShellFun W f) = 1 := by
  have hind : gluedShellFun W f = (Set.Ioo (0 : ℝ) 1).indicator (gluedShellFun W f) := by
    ext x i; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp [Set.indicator_of_mem hx]
    · simp [gluedShellFun, shellPiecewise_of_notMem _ _ hx, Set.indicator_of_notMem hx]
  rw [matrixWeightedL2ENormSq_def, hind, matrixWeightedL2ENormSqOn_indicator _ measurableSet_Ioo,
    Set.univ_inter, ← UnitDyadic.iUnion_shellInterval,
    matrixWeightedL2ENormSqOn_iUnion (fun k ↦ (UnitDyadic.shellInterval k).measurableSet_toSet)
      UnitDyadic.pairwise_disjoint_shellInterval, ← tsum_ofReal_two_zpow_neg_succ]
  refine tsum_congr fun k ↦ ?_
  set α := (Real.sqrt (shellWeightScale (W k) *
    (matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k)).toReal))⁻¹
  have hEq : Set.EqOn
      (fun x ↦ ENNReal.ofReal
        (Matrix.weightedNorm (gluedShellWeight W x) (gluedShellFun W f x) ^ 2))
      (fun x ↦ ENNReal.ofReal (Matrix.weightedNorm
        (shellWeightScale (W k) • transplantWeight k (W k) x) (α • transplantFun k (f k) x) ^ 2))
      (UnitDyadic.shellInterval k).toSet := fun _ hx ↦ by
    dsimp only; rw [gluedShellWeight, shellPiecewise_of_mem _ _ hx, gluedShellFun,
      shellPiecewise_of_mem _ _ hx]
  rw [matrixWeightedL2ENormSqOn_def,
    setLIntegral_congr_fun (UnitDyadic.shellInterval k).measurableSet_toSet hEq,
    ← matrixWeightedL2ENormSqOn_def,
    matrixWeightedL2ENormSqOn_smul_weight _ (shellWeightScale_pos (W k)).le,
    matrixWeightedL2ENormSqOn_smul_fun, matrixWeightedL2ENormSqOn_transplant]
  calc _ = ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) *
            (ENNReal.ofReal (shellWeightScale (W k)) * ENNReal.ofReal (α ^ 2) *
              matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k)) := by ring
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
        rw [shell_norm_cancel (shellWeightScale_pos (W k)) (hpos k) (hf k).2, mul_one]

/-- Infinite shell gluing lower bound: if each block `(W k, f k)` has maximal $L^2$ norm at least
`4^k` times its weighted $L^2_{W_k}$ norm, then the glued pair has infinite maximal $L^2$ norm on
`[0, 1)`. -/
theorem lintegral_sq_matrixConvexBodyMaximal_gluedShell_eq_top
    {W : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℕ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ k, MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) (W k) (f k))
    (hpos : ∀ k, 0 < matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k))
    (hgrow : ∀ k, (4 : ℝ≥0∞) ^ k * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k) ≤
      ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal (W k) (f k) x) ^ 2 ∂volume) :
    ∫⁻ x in Set.Ico (0 : ℝ) 1,
      (matrixConvexBodyMaximal (gluedShellWeight W) (gluedShellFun W f) x) ^ 2 ∂volume = ⊤ := by
  refine eq_top_iff.mpr (le_trans ?_ (lintegral_mono_set Set.Ioo_subset_Ico_self))
  rw [← UnitDyadic.iUnion_shellInterval,
    lintegral_iUnion (fun k ↦ (UnitDyadic.shellInterval k).measurableSet_toSet)
      UnitDyadic.pairwise_disjoint_shellInterval,
    ← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := (2 : ℝ≥0∞)⁻¹) (by simp)]
  refine tsum_le_tsum fun k ↦ ?_
  set α := (Real.sqrt (shellWeightScale (W k) *
    (matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k)).toReal))⁻¹
  have hstep := le_lintegral_sq_matrixConvexBodyMaximal_of_eqOn
    (W := fun y ↦ shellWeightScale (W k) • W k y) (W' := gluedShellWeight W)
    (f := fun y ↦ α • f k y) (f' := gluedShellFun W f)
    (fun _ hx ↦ shellPiecewise_of_mem _ _ hx) (fun _ hx ↦ shellPiecewise_of_mem _ _ hx)
  rw [lintegral_sq_matrixConvexBodyMaximal_smul_weight _ (shellWeightScale_pos (W k)),
    lintegral_sq_matrixConvexBodyMaximal_smul_fun] at hstep
  have hpow : (2 : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) * (4 : ℝ≥0∞) ^ k := by
    rw [show (4 : ℝ≥0∞) ^ k = ENNReal.ofReal ((4 : ℝ) ^ k) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (zpow_nonneg zero_le_two _), ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_inv_of_pos two_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hEq : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) * (4 : ℝ) ^ k = (2 : ℝ)⁻¹ * (2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, pow_succ', mul_inv, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [h2k]
    rw [hEq]; nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k)]
  calc (2 : ℝ≥0∞)⁻¹
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) * (4 : ℝ≥0∞) ^ k * 1 := by
        simpa only [mul_one] using hpow
    _ = ENNReal.ofReal ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) *
          (ENNReal.ofReal (shellWeightScale (W k)) * (ENNReal.ofReal (α ^ 2) *
            ((4 : ℝ≥0∞) ^ k * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k)))) := by
        rw [← shell_norm_cancel (shellWeightScale_pos (W k)) (hpos k) (hf k).2]; ring
    _ ≤ _ := (by gcongr; exact hgrow k : _ ≤ _).trans hstep

/-- Infinite gluing theorem: a sequence of matrix weights on `[0, 1)` with maximal-to-$L^2_W$
ratios growing at least like $4^k$ glues into a global matrix weight `Wtilde` and an
$L^2_{\widetilde{W}}$ function `ftilde` of unit norm whose convex-body maximal function has
infinite $L^2([0, 1))$ norm. -/
theorem exists_isMatrixWeight_unbounded_of_sequence
    {W : ℕ → ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℕ → ℝ → EuclideanSpace ℝ (Fin d)}
    (hW : ∀ k, IsMatrixWeightOn (Set.Ico (0 : ℝ) 1) (W k))
    (hf : ∀ k, MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) (W k) (f k))
    (hpos : ∀ k, 0 < matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k))
    (hgrow : ∀ k, (4 : ℝ≥0∞) ^ k * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k) ≤
      ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal (W k) (f k) x) ^ 2 ∂volume) :
    ∃ (Wtilde : ℝ → Matrix (Fin d) (Fin d) ℝ) (ftilde : ℝ → EuclideanSpace ℝ (Fin d)),
      IsMatrixWeight Wtilde ∧ MemMatrixWeightedL2 Wtilde ftilde ∧
        matrixWeightedL2ENormSq Wtilde ftilde = 1 ∧
        ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal Wtilde ftilde x) ^ 2 ∂volume = ⊤ ∧
        ¬ IsMatrixConvexBodyMaximalBounded Wtilde := by
  have hfm : Measurable (gluedShellFun W f) := measurable_shellPiecewise
    (fun k ↦ (measurable_transplantFun k (hf k).1).const_smul
      (Real.sqrt (shellWeightScale (W k) *
        (matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) (W k) (f k)).toReal))⁻¹)
    measurable_const
  have hnorm1 := matrixWeightedL2ENormSq_gluedShellFun hf hpos
  have htop := lintegral_sq_matrixConvexBodyMaximal_gluedShell_eq_top hf hpos hgrow
  have hfinIco : matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1)
      (gluedShellWeight W) (gluedShellFun W f) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.subset_univ _)) (by
      rw [← matrixWeightedL2ENormSqOn_def, ← matrixWeightedL2ENormSq_def, hnorm1]
      exact ENNReal.one_lt_top)
  refine ⟨gluedShellWeight W, gluedShellFun W f, isMatrixWeight_gluedShellWeight hW,
    ⟨hfm, hnorm1 ▸ ENNReal.one_lt_top⟩, hnorm1, htop,
    not_isMatrixConvexBodyMaximalBounded_of_lintegral_eq_top ⟨hfm, hfinIco⟩ htop⟩

end ScalingAndTransplant

end MeasureTheory
