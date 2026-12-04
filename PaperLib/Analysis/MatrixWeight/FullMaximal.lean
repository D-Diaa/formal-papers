module

public import PaperLib.Analysis.MatrixWeight.DyadicInterval
public import PaperLib.Analysis.MatrixWeight.Maximal

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Full-Line Matrix-Weighted Dyadic Maximal Operators on $\mathcal{D}(\mathbb{R})$

Layer 3 theory of matrix-weighted dyadic maximal operators over the full-line dyadic lattice
`MeasureTheory.DyadicInterval` ($\mathcal{D}(\mathbb{R})$):

* `MeasureTheory.matrixDyadicMaximalFull` ($M_W$ over $\mathcal{D}(\mathbb{R})$) and its finite
  exhaustion `MeasureTheory.matrixDyadicMaximalFullTrunc`,
* `MeasureTheory.matrixConvexBodyMaximalFull` ($M_W^c$ over $\mathcal{D}(\mathbb{R})$) and its
  finite exhaustion `MeasureTheory.matrixConvexBodyMaximalFullTrunc`,
* Borel measurability for arbitrary measurable matrix fields `W`,
* pointwise domination `matrixDyadicMaximal ≤ matrixDyadicMaximalFull` and
  `matrixConvexBodyMaximal ≤ matrixConvexBodyMaximalFull`,
* global $L^2_W(\mathbb{R}) \to L^2(\mathbb{R})$ boundedness predicates
  `HasMatrixDyadicMaximalBoundFull`, `IsMatrixDyadicMaximalBoundedFull`,
  `HasMatrixConvexBodyMaximalBoundFull`, `IsMatrixConvexBodyMaximalBoundedFull`, and unit-interval
  counterpart `HasMatrixDyadicMaximalBoundOn`, `IsMatrixDyadicMaximalBounded`,
* global Doob's $L^2(\mathbb{R})$ bound with squared constant `4` for the identity weight
  $W \equiv I_d$, together with `Fin 2` non-vacuity and sharpness witnesses.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### Section 1: Full-Line Matrix-Weighted Dyadic Maximal Operators -/

section FullMaximalOperators

variable {d : ℕ}

/-- Full-line matrix-weighted dyadic maximal operator over $\mathcal{D}(\mathbb{R})$:
$M_W f(x) = \sup_{I \in \mathcal{D}(\mathbb{R}), \, x \in I}
\|W(x)^{1/2} \langle W \rangle_I^{-1} \langle W f \rangle_I\|$. -/
noncomputable def matrixDyadicMaximalFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : DyadicInterval) (_ : x ∈ I.toSet), ENNReal.ofReal (Matrix.weightedNorm (W x)
    ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume)))

theorem matrixDyadicMaximalFull_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixDyadicMaximalFull W f x = ⨆ (I : DyadicInterval) (_ : x ∈ I.toSet),
      ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
        (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume))) := rfl

/-- Finite-exhaustion truncation of `matrixDyadicMaximalFull` over `DyadicInterval.finiteSet n`. -/
noncomputable def matrixDyadicMaximalFullTrunc (n : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : DyadicInterval) (_ : I ∈ DyadicInterval.finiteSet n) (_ : x ∈ I.toSet),
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume)))

theorem matrixDyadicMaximalFullTrunc_def (n : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixDyadicMaximalFullTrunc n W f x =
      ⨆ (I : DyadicInterval) (_ : I ∈ DyadicInterval.finiteSet n) (_ : x ∈ I.toSet),
        ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
          (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume))) := rfl

/-- Full-line matrix-weighted convex-body maximal operator over $\mathcal{D}(\mathbb{R})$:
$M_W^c f(x) = \sup_{I \in \mathcal{D}(\mathbb{R}), \, x \in I, \, |\varphi| \le 1}
\|W(x)^{1/2} \langle W \rangle_I^{-1} \langle \varphi W f \rangle_I\|$. -/
noncomputable def matrixConvexBodyMaximalFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : DyadicInterval) (_ : x ∈ I.toSet)
    (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume)))

theorem matrixConvexBodyMaximalFull_def (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximalFull W f x = ⨆ (I : DyadicInterval) (_ : x ∈ I.toSet)
      (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
      ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
        (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume))) := rfl

/-- Finite-exhaustion truncation of `matrixConvexBodyMaximalFull` over
`DyadicInterval.finiteSet n`. -/
noncomputable def matrixConvexBodyMaximalFullTrunc (n : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) : ℝ≥0∞ :=
  ⨆ (I : DyadicInterval) (_ : I ∈ DyadicInterval.finiteSet n) (_ : x ∈ I.toSet)
    (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume)))

theorem matrixConvexBodyMaximalFullTrunc_def (n : ℕ) (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximalFullTrunc n W f x =
      ⨆ (I : DyadicInterval) (_ : I ∈ DyadicInterval.finiteSet n) (_ : x ∈ I.toSet)
        (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1),
        ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
          (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume))) := rfl

@[simp, grind =] theorem matrixDyadicMaximalFull_zero_fun (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ) : matrixDyadicMaximalFull W 0 x = 0 := by simp [matrixDyadicMaximalFull_def]

@[simp, grind =] theorem matrixConvexBodyMaximalFull_zero_fun (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ) : matrixConvexBodyMaximalFull W 0 x = 0 := by simp [matrixConvexBodyMaximalFull_def]

theorem le_matrixDyadicMaximalFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet) :
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume))) ≤ matrixDyadicMaximalFull W f x :=
  le_iSup₂_of_le I hx le_rfl

theorem le_matrixConvexBodyMaximalFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {I : DyadicInterval} {x : ℝ} (hx : x ∈ I.toSet)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφb : ∀ y, φ y ∈ Set.Icc (-1 : ℝ) 1) :
    ENNReal.ofReal (Matrix.weightedNorm (W x) ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin
      (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume))) ≤
      matrixConvexBodyMaximalFull W f x :=
  le_iSup_of_le I <| le_iSup_of_le hx <| le_iSup_of_le φ <|
    le_iSup_of_le hφm <| le_iSup_of_le hφb le_rfl

/-- Pointwise domination $M_W f \le M_W^c f$ on $\mathcal{D}(\mathbb{R})$. -/
theorem matrixDyadicMaximalFull_le_matrixConvexBodyMaximalFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixDyadicMaximalFull W f ≤ matrixConvexBodyMaximalFull W f := fun _ ↦
  iSup₂_le fun _ hxI ↦ by
    simpa only [one_smul] using le_matrixConvexBodyMaximalFull W f hxI
      (φ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ ⟨by norm_num, le_rfl⟩)

/-- Pointwise domination of the `[0, 1)` operator `matrixDyadicMaximal` by
`matrixDyadicMaximalFull`. -/
theorem matrixDyadicMaximal_le_full (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixDyadicMaximal W f ≤ matrixDyadicMaximalFull W f := fun x ↦ by
  rw [matrixDyadicMaximal_def]
  exact iSup₂_le fun I hxI ↦ by
    simpa only [DyadicInterval.toSet_ofUnitDyadic] using
      le_matrixDyadicMaximalFull W f (I := DyadicInterval.ofUnitDyadic I) hxI

/-- Pointwise domination of the `[0, 1)` operator `matrixConvexBodyMaximal` by
`matrixConvexBodyMaximalFull`. -/
theorem matrixConvexBodyMaximal_le_full (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixConvexBodyMaximal W f ≤ matrixConvexBodyMaximalFull W f := fun x ↦ by
  rw [matrixConvexBodyMaximal_def]
  exact iSup_le fun I ↦ iSup_le fun hxI ↦ iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦ by
    simpa only [DyadicInterval.toSet_ofUnitDyadic] using
      le_matrixConvexBodyMaximalFull W f (I := DyadicInterval.ofUnitDyadic I) hxI hφm hφb

theorem matrixDyadicMaximalFullTrunc_mono {m n : ℕ} (hmn : m ≤ n)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixDyadicMaximalFullTrunc m W f ≤ matrixDyadicMaximalFullTrunc n W f := fun _ ↦
  iSup_mono fun _ ↦ iSup_le fun hI ↦ le_iSup_of_le (DyadicInterval.finiteSet_mono hmn hI) le_rfl

theorem iSup_matrixDyadicMaximalFullTrunc (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    ⨆ n : ℕ, matrixDyadicMaximalFullTrunc n W f x = matrixDyadicMaximalFull W f x :=
  le_antisymm (iSup_le fun _ ↦ iSup_mono fun _ ↦ iSup_le fun _ ↦ le_rfl)
    (iSup_le fun I ↦ le_iSup_of_le (DyadicInterval.equivNat I)
      (le_iSup_of_le I (le_iSup_of_le (DyadicInterval.mem_finiteSet_equivNat I) le_rfl)))

theorem matrixConvexBodyMaximalFullTrunc_mono {m n : ℕ} (hmn : m ≤ n)
    (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    matrixConvexBodyMaximalFullTrunc m W f ≤ matrixConvexBodyMaximalFullTrunc n W f := fun _ ↦
  iSup_mono fun _ ↦ iSup_le fun hI ↦ le_iSup_of_le (DyadicInterval.finiteSet_mono hmn hI) le_rfl

theorem iSup_matrixConvexBodyMaximalFullTrunc (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    ⨆ n : ℕ, matrixConvexBodyMaximalFullTrunc n W f x = matrixConvexBodyMaximalFull W f x :=
  le_antisymm (iSup_le fun _ ↦ iSup_mono fun _ ↦ iSup_le fun _ ↦ le_rfl)
    (iSup_le fun I ↦ le_iSup_of_le (DyadicInterval.equivNat I)
      (le_iSup_of_le I (le_iSup_of_le (DyadicInterval.mem_finiteSet_equivNat I) le_rfl)))

/-- Reformulation of `matrixConvexBodyMaximalFull` via `convexBodyAvg`. -/
theorem matrixConvexBodyMaximalFull_eq_iSup_convexBodyAvg (W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    matrixConvexBodyMaximalFull W f x =
      ⨆ (I : DyadicInterval) (_ : x ∈ I.toSet) (v : EuclideanSpace ℝ (Fin d))
        (_ : v ∈ convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet),
        ENNReal.ofReal (Matrix.weightedNorm (W x)
          ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin v)) :=
  iSup_congr fun _ ↦ iSup_congr fun _ ↦ le_antisymm
    (iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦
      le_iSup₂_of_le _ ⟨φ, hφm, hφb, rfl⟩ le_rfl)
    (iSup₂_le fun _ ⟨φ, hφm, hφb, hEq⟩ ↦
      hEq ▸ le_iSup_of_le φ (le_iSup_of_le hφm (le_iSup_of_le hφb le_rfl)))

/-- Supremum-over-`weightedSetNorm` representation of `matrixConvexBodyMaximalFull` when `W x` is
positive semidefinite and `y ↦ (W y).toEuclideanLin (f y)` is integrable on each dyadic interval. -/
theorem matrixConvexBodyMaximalFull_eq_iSup_weightedSetNorm {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {x : ℝ} (hWx : (W x).PosSemidef)
    (hWf : ∀ I : DyadicInterval, IntegrableOn (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet volume) :
    matrixConvexBodyMaximalFull W f x =
      ⨆ (I : DyadicInterval) (_ : x ∈ I.toSet), ENNReal.ofReal (weightedSetNorm (W x)
        ((⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin ''
          convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet)) := by
  rw [matrixConvexBodyMaximalFull_eq_iSup_convexBodyAvg]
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
    himg ▸ bddAbove_image_weightedNorm_convexBodyAvg (hWx.conjTranspose_mul_mul_same B) (hWf I)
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

private lemma iSup_eq_biSup_countable_dense_full {E : Type*} [TopologicalSpace E]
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

private lemma measurable_iSup_mem_dyadic {I : DyadicInterval} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x : ℝ ↦ ⨆ (_ : x ∈ I.toSet), g x := by
  simpa only [show (fun x : ℝ ↦ ⨆ (_ : x ∈ I.toSet), g x) = I.toSet.indicator g by
    ext x; by_cases hx : x ∈ I.toSet <;> simp [hx]] using hg.indicator I.measurableSet_toSet

@[fun_prop] theorem measurable_matrixDyadicMaximalFullTrunc (n : ℕ)
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (matrixDyadicMaximalFullTrunc n W f) :=
  Measurable.iSup fun _ ↦ Measurable.iSup fun _ ↦ measurable_iSup_mem_dyadic
    (ENNReal.measurable_ofReal.comp (Matrix.measurable_weightedNorm hW measurable_const))

/-- Measurability of `matrixDyadicMaximalFull W f` for any measurable matrix field `W`. -/
@[fun_prop] theorem measurable_matrixDyadicMaximalFull {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (matrixDyadicMaximalFull W f) :=
  Measurable.iSup fun _ ↦ measurable_iSup_mem_dyadic
    (ENNReal.measurable_ofReal.comp (Matrix.measurable_weightedNorm hW measurable_const))

@[fun_prop] theorem measurable_matrixConvexBodyMaximalFullTrunc (n : ℕ)
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} (hW : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (matrixConvexBodyMaximalFullTrunc n W f) := by
  have hEq : matrixConvexBodyMaximalFullTrunc n W f =
      fun x ↦ ⨆ (I : DyadicInterval) (_ : I ∈ DyadicInterval.finiteSet n) (_ : x ∈ I.toSet)
        (w ∈ (⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin ''
          convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet),
        ENNReal.ofReal (Matrix.weightedNorm (W x) w) := by
    ext x; rw [matrixConvexBodyMaximalFullTrunc_def]
    refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ le_antisymm
      (iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦
        le_iSup₂_of_le _ ⟨_, ⟨φ, hφm, hφb, rfl⟩, rfl⟩ le_rfl)
      (iSup₂_le fun _ ⟨_, ⟨φ, hφm, hφb, h1⟩, h2⟩ ↦
        h2 ▸ h1 ▸ le_iSup_of_le φ (le_iSup_of_le hφm (le_iSup_of_le hφb le_rfl)))
  rw [hEq]
  refine Measurable.iSup fun I ↦ Measurable.iSup fun _ ↦ measurable_iSup_mem_dyadic ?_
  set S := (⨍ y in I.toSet, W y ∂volume)⁻¹.toEuclideanLin ''
    convexBodyAvg (fun y ↦ (W y).toEuclideanLin (f y)) I.toSet
  obtain ⟨D, hDc, _, hDsup⟩ := iSup_eq_biSup_countable_dense_full S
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

/-- Measurability of `matrixConvexBodyMaximalFull W f` for any measurable matrix field `W`. -/
@[fun_prop] theorem measurable_matrixConvexBodyMaximalFull {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hW : Measurable W) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (matrixConvexBodyMaximalFull W f) := by
  rw [show matrixConvexBodyMaximalFull W f =
    fun x ↦ ⨆ n : ℕ, matrixConvexBodyMaximalFullTrunc n W f x from
    funext fun x ↦ (iSup_matrixConvexBodyMaximalFullTrunc W f x).symm]
  exact Measurable.iSup fun n ↦ measurable_matrixConvexBodyMaximalFullTrunc n hW f

end FullMaximalOperators

/-! ### Section 2: Global $L^2_W(\mathbb{R}) \to L^2(\mathbb{R})$ Boundedness and Doob's Bound -/

section FullBoundedness

variable {d : ℕ}

/-- Quantitative $L^2_W([0, 1)) \to L^2([0, 1))$ boundedness of `matrixDyadicMaximal W` with
squared operator-norm bound `C : ℝ≥0`. -/
def HasMatrixDyadicMaximalBoundOn (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f →
    ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixDyadicMaximal W f x) ^ 2 ∂volume ≤
      (C : ℝ≥0∞) * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f

@[simp, grind =] theorem hasMatrixDyadicMaximalBoundOn_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {C : ℝ≥0} :
    HasMatrixDyadicMaximalBoundOn W C ↔
      ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2On (Set.Ico (0 : ℝ) 1) W f →
        ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixDyadicMaximal W f x) ^ 2 ∂volume ≤
          (C : ℝ≥0∞) * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f := Iff.rfl

/-- Boundedness of `matrixDyadicMaximal W` from $L^2_W([0, 1))$ to $L^2([0, 1))$. -/
def IsMatrixDyadicMaximalBounded (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ C : ℝ≥0, HasMatrixDyadicMaximalBoundOn W C

@[simp, grind =] theorem isMatrixDyadicMaximalBounded_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixDyadicMaximalBounded W ↔ ∃ C : ℝ≥0, HasMatrixDyadicMaximalBoundOn W C := Iff.rfl

/-- Quantitative global $L^2_W(\mathbb{R}) \to L^2(\mathbb{R})$ boundedness of
`matrixDyadicMaximalFull W` with squared operator-norm bound `C : ℝ≥0`. -/
def HasMatrixDyadicMaximalBoundFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2 W f →
    ∫⁻ x, (matrixDyadicMaximalFull W f x) ^ 2 ∂volume ≤
      (C : ℝ≥0∞) * matrixWeightedL2ENormSq W f

@[simp, grind =] theorem hasMatrixDyadicMaximalBoundFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {C : ℝ≥0} :
    HasMatrixDyadicMaximalBoundFull W C ↔
      ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2 W f →
        ∫⁻ x, (matrixDyadicMaximalFull W f x) ^ 2 ∂volume ≤
          (C : ℝ≥0∞) * matrixWeightedL2ENormSq W f := Iff.rfl

/-- Global $L^2_W(\mathbb{R}) \to L^2(\mathbb{R})$ boundedness of `matrixDyadicMaximalFull W`. -/
def IsMatrixDyadicMaximalBoundedFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ C : ℝ≥0, HasMatrixDyadicMaximalBoundFull W C

@[simp, grind =] theorem isMatrixDyadicMaximalBoundedFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixDyadicMaximalBoundedFull W ↔ ∃ C : ℝ≥0, HasMatrixDyadicMaximalBoundFull W C := Iff.rfl

/-- Quantitative global $L^2_W(\mathbb{R}) \to L^2(\mathbb{R})$ boundedness of
`matrixConvexBodyMaximalFull W` with squared operator-norm bound `C : ℝ≥0`. -/
def HasMatrixConvexBodyMaximalBoundFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ) (C : ℝ≥0) : Prop :=
  ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2 W f →
    ∫⁻ x, (matrixConvexBodyMaximalFull W f x) ^ 2 ∂volume ≤
      (C : ℝ≥0∞) * matrixWeightedL2ENormSq W f

@[simp, grind =] theorem hasMatrixConvexBodyMaximalBoundFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {C : ℝ≥0} :
    HasMatrixConvexBodyMaximalBoundFull W C ↔
      ∀ f : ℝ → EuclideanSpace ℝ (Fin d), MemMatrixWeightedL2 W f →
        ∫⁻ x, (matrixConvexBodyMaximalFull W f x) ^ 2 ∂volume ≤
          (C : ℝ≥0∞) * matrixWeightedL2ENormSq W f := Iff.rfl

/-- Global $L^2_W(\mathbb{R}) \to L^2(\mathbb{R})$ boundedness of
`matrixConvexBodyMaximalFull W`. -/
def IsMatrixConvexBodyMaximalBoundedFull (W : ℝ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ C : ℝ≥0, HasMatrixConvexBodyMaximalBoundFull W C

@[simp, grind =] theorem isMatrixConvexBodyMaximalBoundedFull_iff
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} :
    IsMatrixConvexBodyMaximalBoundedFull W ↔
      ∃ C : ℝ≥0, HasMatrixConvexBodyMaximalBoundFull W C := Iff.rfl

/-- Global boundedness of `matrixDyadicMaximalFull W` implies `[0, 1)` boundedness of
`matrixDyadicMaximal W` with the same constant. -/
theorem HasMatrixDyadicMaximalBoundFull.on_unit {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {C : ℝ≥0}
    (h : HasMatrixDyadicMaximalBoundFull W C) : HasMatrixDyadicMaximalBoundOn W C := by
  intro f hf
  let f₀ := (Set.Ico (0 : ℝ) 1).indicator f
  have hf₀ : MemMatrixWeightedL2 W f₀ := ⟨hf.1.indicator measurableSet_Ico, by
    rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ measurableSet_Ico,
      Set.univ_inter]
    exact hf.2⟩
  have hpoint (x : ℝ) : matrixDyadicMaximal W f x = matrixDyadicMaximal W f₀ x := by
    rw [matrixDyadicMaximal_def, matrixDyadicMaximal_def]
    refine iSup_congr fun I ↦ iSup_congr fun _ ↦ ?_
    have hind : (fun y ↦ (W y).toEuclideanLin (f₀ y)) =ᵐ[volume.restrict I.toSet]
        fun y ↦ (W y).toEuclideanLin (f y) := by
      filter_upwards [ae_restrict_mem I.measurableSet_toSet] with y hy
      simp [f₀, Set.indicator_of_mem (I.toSet_subset_Ico hy)]
    have havg : (⨍ y in I.toSet, (W y).toEuclideanLin (f y) ∂volume) =
        ⨍ y in I.toSet, (W y).toEuclideanLin (f₀ y) ∂volume := by
      rw [setAverage_eq, setAverage_eq, integral_congr_ae hind.symm]
    rw [havg]
  calc ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixDyadicMaximal W f x) ^ 2 ∂volume
      = ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixDyadicMaximal W f₀ x) ^ 2 ∂volume := by
        simp_rw [hpoint]
    _ ≤ ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixDyadicMaximalFull W f₀ x) ^ 2 ∂volume :=
        lintegral_mono fun x ↦ pow_le_pow_left' (matrixDyadicMaximal_le_full W f₀ x) 2
    _ ≤ ∫⁻ x, (matrixDyadicMaximalFull W f₀ x) ^ 2 ∂volume :=
        setLIntegral_le_lintegral _ _
    _ ≤ (C : ℝ≥0∞) * matrixWeightedL2ENormSq W f₀ := h f₀ hf₀
    _ = (C : ℝ≥0∞) * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f := by
        rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ measurableSet_Ico,
          Set.univ_inter]

/-- Global boundedness of `matrixConvexBodyMaximalFull W` implies `[0, 1)` boundedness of
`matrixConvexBodyMaximal W` with the same constant. -/
theorem HasMatrixConvexBodyMaximalBoundFull.on_unit {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {C : ℝ≥0}
    (h : HasMatrixConvexBodyMaximalBoundFull W C) : HasMatrixConvexBodyMaximalBoundOn W C := by
  intro f hf
  let f₀ := (Set.Ico (0 : ℝ) 1).indicator f
  have hf₀ : MemMatrixWeightedL2 W f₀ := ⟨hf.1.indicator measurableSet_Ico, by
    rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ measurableSet_Ico,
      Set.univ_inter]
    exact hf.2⟩
  have hpoint (x : ℝ) : matrixConvexBodyMaximal W f x = matrixConvexBodyMaximal W f₀ x := by
    rw [matrixConvexBodyMaximal_def, matrixConvexBodyMaximal_def]
    refine iSup_congr fun I ↦ iSup_congr fun _ ↦ iSup_congr fun φ ↦ iSup_congr fun _ ↦
      iSup_congr fun _ ↦ ?_
    have hind : (fun y ↦ φ y • (W y).toEuclideanLin (f₀ y)) =ᵐ[volume.restrict I.toSet]
        fun y ↦ φ y • (W y).toEuclideanLin (f y) := by
      filter_upwards [ae_restrict_mem I.measurableSet_toSet] with y hy
      simp [f₀, Set.indicator_of_mem (I.toSet_subset_Ico hy)]
    have havg : (⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f y) ∂volume) =
        ⨍ y in I.toSet, φ y • (W y).toEuclideanLin (f₀ y) ∂volume := by
      rw [setAverage_eq, setAverage_eq, integral_congr_ae hind.symm]
    rw [havg]
  calc ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f x) ^ 2 ∂volume
      = ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximal W f₀ x) ^ 2 ∂volume := by
        simp_rw [hpoint]
    _ ≤ ∫⁻ x in Set.Ico (0 : ℝ) 1, (matrixConvexBodyMaximalFull W f₀ x) ^ 2 ∂volume :=
        lintegral_mono fun x ↦ pow_le_pow_left' (matrixConvexBodyMaximal_le_full W f₀ x) 2
    _ ≤ ∫⁻ x, (matrixConvexBodyMaximalFull W f₀ x) ^ 2 ∂volume :=
        setLIntegral_le_lintegral _ _
    _ ≤ (C : ℝ≥0∞) * matrixWeightedL2ENormSq W f₀ := h f₀ hf₀
    _ = (C : ℝ≥0∞) * matrixWeightedL2ENormSqOn (Set.Ico (0 : ℝ) 1) W f := by
        rw [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_indicator _ measurableSet_Ico,
          Set.univ_inter]

theorem IsMatrixConvexBodyMaximalBoundedFull.on_unit {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (h : IsMatrixConvexBodyMaximalBoundedFull W) : IsMatrixConvexBodyMaximalBounded W :=
  let ⟨C, hC⟩ := h; ⟨C, hC.on_unit⟩

theorem not_isMatrixConvexBodyMaximalBoundedFull_of_not_unit {W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (h : ¬ IsMatrixConvexBodyMaximalBounded W) : ¬ IsMatrixConvexBodyMaximalBoundedFull W :=
  fun hfull ↦ h hfull.on_unit

/-- An $L^2_W(\mathbb{R})$ function with infinite global $L^2$ norm of
`matrixConvexBodyMaximalFull W f` refutes `IsMatrixConvexBodyMaximalBoundedFull W`. -/
theorem not_isMatrixConvexBodyMaximalBoundedFull_of_lintegral_eq_top
    {W : ℝ → Matrix (Fin d) (Fin d) ℝ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : MemMatrixWeightedL2 W f)
    (htop : ∫⁻ x, (matrixConvexBodyMaximalFull W f x) ^ 2 ∂volume = ⊤) :
    ¬ IsMatrixConvexBodyMaximalBoundedFull W := fun ⟨_, hC⟩ ↦
  not_lt.mpr (htop ▸ hC f hf) (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)

/-! ### Section 3: Global Doob's Maximal Inequality on $\mathbb{R}$ for $W \equiv I_d$ -/

private noncomputable def fullSupportSet (n : ℕ) : Set ℝ :=
  ⋃ I ∈ DyadicInterval.finiteSet n, I.toSet

private lemma measurableSet_fullSupportSet (n : ℕ) : MeasurableSet (fullSupportSet n) :=
  Finset.measurableSet_biUnion _ fun I _ ↦ I.measurableSet_toSet

private lemma volume_fullSupportSet_ne_top (n : ℕ) : volume (fullSupportSet n) ≠ ⊤ :=
  ne_top_of_le_ne_top
    (ENNReal.sum_lt_top.mpr fun I _ ↦ I.volume_toSet_ne_top.lt_top).ne
    (measure_biUnion_finset_le (DyadicInterval.finiteSet n) DyadicInterval.toSet)

private noncomputable def dyadicScalarMaxFullTrunc (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (((DyadicInterval.finiteSet n).sup fun I ↦
    I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x) : ℝ≥0)

private lemma dyadicScalarMaxFullTrunc_eq_zero_of_notMem {n : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ fullSupportSet n) : dyadicScalarMaxFullTrunc n g x = 0 := by
  rw [dyadicScalarMaxFullTrunc]
  suffices ((DyadicInterval.finiteSet n).sup fun I ↦
      I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x) = 0 by
    simp [this]
  exact le_antisymm (Finset.sup_le fun I hI ↦ by
    have hxI : x ∉ I.toSet := fun h ↦ hx (Set.mem_iUnion₂.mpr ⟨I, hI, h⟩)
    simp [hxI]) bot_le

private lemma le_dyadicScalarMaxFullTrunc {n : ℕ} {g : ℝ → ℝ} {I : DyadicInterval}
    (hIn : I ∈ DyadicInterval.finiteSet n) {x : ℝ} (hx : x ∈ I.toSet) :
    ⨍ y in I.toSet, g y ∂volume ≤ dyadicScalarMaxFullTrunc n g x :=
  (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr (by
    simpa only [Set.indicator_of_mem hx] using Finset.le_sup (f := fun J : DyadicInterval ↦
      J.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in J.toSet, g y ∂volume)) x) hIn))

private lemma lt_dyadicScalarMaxFullTrunc_iff {n : ℕ} {g : ℝ → ℝ} {t x : ℝ} (ht : 0 < t) :
    t < dyadicScalarMaxFullTrunc n g x ↔
      ∃ I ∈ DyadicInterval.finiteSet n, x ∈ I.toSet ∧ t < ⨍ y in I.toSet, g y ∂volume := by
  have hlt : t < dyadicScalarMaxFullTrunc n g x ↔
      Real.toNNReal t < (DyadicInterval.finiteSet n).sup fun I ↦
        I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x := by
    rw [dyadicScalarMaxFullTrunc, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]
  rw [hlt, Finset.lt_sup_iff]
  refine exists_congr fun I ↦ and_congr_right fun _ ↦ ?_
  by_cases hx : x ∈ I.toSet
  · rw [Set.indicator_of_mem hx, Real.toNNReal_lt_toNNReal_iff_of_nonneg ht.le]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  · rw [Set.indicator_of_notMem hx]
    exact ⟨fun h ↦ (not_lt_of_ge bot_le h).elim, fun h ↦ (hx h.1).elim⟩

private lemma measurable_dyadicScalarMaxFullTrunc (n : ℕ) (g : ℝ → ℝ) :
    Measurable (dyadicScalarMaxFullTrunc n g) := by
  refine NNReal.continuous_coe.measurable.comp ?_; classical
  refine Finset.induction_on (DyadicInterval.finiteSet n) (by simp) fun a s _ ih ↦ ?_
  have hEq : (fun x ↦ (insert a s).sup fun I ↦
        I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x) =
      fun x ↦ a.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in a.toSet, g y ∂volume)) x ⊔
        s.sup fun I ↦ I.toSet.indicator (fun _ ↦ Real.toNNReal (⨍ y in I.toSet, g y ∂volume)) x :=
    funext fun _ ↦ Finset.sup_insert
  rw [hEq]; exact (measurable_const.indicator a.measurableSet_toSet).sup ih

private lemma weakType_dyadicScalarMaxFullTrunc (n : ℕ) {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g (fullSupportSet n) volume) {t : ℝ} (ht : 0 < t) :
    let μ := volume.restrict (fullSupportSet n)
    μ {x | t < dyadicScalarMaxFullTrunc n g x} * ENNReal.ofReal t ≤
      ∫⁻ x in {x | t < dyadicScalarMaxFullTrunc n g x}, ENNReal.ofReal (g x) ∂μ := by
  classical
  intro μ
  let E := {x ∈ fullSupportSet n | t < dyadicScalarMaxFullTrunc n g x}
  let 𝒜 := (DyadicInterval.finiteSet n).filter fun I ↦ t < ⨍ y in I.toSet, g y ∂volume
  let ℳ := 𝒜.filter fun I ↦ ∀ J ∈ 𝒜, I.toSet ⊆ J.toSet → J = I
  have hℳ_disj : Set.PairwiseDisjoint (ℳ : Set DyadicInterval) DyadicInterval.toSet :=
    fun I hI J hJ hne ↦ by
      rcases DyadicInterval.subset_or_disjoint I J with hIJ | hJI | hdisj
      · exact (hne ((Finset.mem_filter.mp hI).2 J (Finset.mem_filter.mp hJ).1 hIJ).symm).elim
      · exact (hne ((Finset.mem_filter.mp hJ).2 I (Finset.mem_filter.mp hI).1 hJI)).elim
      · exact hdisj
  have hE_eq : ⋃ I ∈ ℳ, I.toSet = E := by
    ext x; simp only [Set.mem_iUnion, exists_prop, E, Set.mem_ofPred_eq]
    refine ⟨fun ⟨I, hI, hxI⟩ ↦ let ⟨hIn, hgt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hI).1
      ⟨Set.mem_iUnion₂.mpr ⟨I, hIn, hxI⟩, (lt_dyadicScalarMaxFullTrunc_iff ht).mpr
        ⟨I, hIn, hxI, hgt⟩⟩,
      fun ⟨_, hlt⟩ ↦ ?_⟩
    obtain ⟨I₁, hI₁n, hxI₁, hgt₁⟩ := (lt_dyadicScalarMaxFullTrunc_iff ht).mp hlt
    obtain ⟨I₀, hI₀x, hI₀min⟩ := Finset.exists_min_image (𝒜.filter fun I ↦ x ∈ I.toSet)
      DyadicInterval.level ⟨I₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hI₁n, hgt₁⟩, hxI₁⟩⟩
    have ⟨hI₀A, hxI₀⟩ := Finset.mem_filter.mp hI₀x
    refine ⟨I₀, Finset.mem_filter.mpr ⟨hI₀A, fun J hJA hsub ↦ ?_⟩, hxI₀⟩
    have hle₁ := hI₀min J (Finset.mem_filter.mpr ⟨hJA, hsub hxI₀⟩)
    have hle₂ := DyadicInterval.level_le_of_subset hsub
    by_contra hne
    exact Set.disjoint_left.mp
      (DyadicInterval.disjoint_of_level_eq_ne (le_antisymm hle₁ hle₂) (Ne.symm hne))
      hxI₀ (hsub hxI₀)
  have hmeas_lt : MeasurableSet {x | t < dyadicScalarMaxFullTrunc n g x} :=
    measurableSet_lt measurable_const (measurable_dyadicScalarMaxFullTrunc n g)
  rw [Measure.restrict_apply hmeas_lt, Measure.restrict_restrict hmeas_lt,
    show {x | t < dyadicScalarMaxFullTrunc n g x} ∩ fullSupportSet n = E by
      ext x; simp [E, and_comm],
    ← hE_eq, measure_biUnion_finset hℳ_disj fun I _ ↦ I.measurableSet_toSet,
    lintegral_biUnion_finset hℳ_disj fun I _ ↦ I.measurableSet_toSet, Finset.sum_mul]
  refine Finset.sum_le_sum fun I hI ↦ ?_
  have ⟨hIn, hgt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hI).1
  rw [setAverage_eq, I.volume_real_toSet, smul_eq_mul, inv_mul_eq_div,
    lt_div_iff₀' I.length_pos] at hgt
  have hI_sub : I.toSet ⊆ fullSupportSet n := fun y hy ↦ Set.mem_iUnion₂.mpr ⟨I, hIn, hy⟩
  rw [I.volume_toSet, ← ENNReal.ofReal_mul I.length_pos.le,
    ← ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set hI_sub)
      (Filter.Eventually.of_forall hg_nn)]
  exact ENNReal.ofReal_le_ofReal hgt.le

private lemma lintegral_sq_dyadicScalarMaxFullTrunc_le (n : ℕ) {g : ℝ → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : IntegrableOn g (fullSupportSet n) volume) :
    ∫⁻ x, ENNReal.ofReal (dyadicScalarMaxFullTrunc n g x ^ 2) ∂volume ≤
      4 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂volume := by
  let μ := volume.restrict (fullSupportSet n)
  let M := dyadicScalarMaxFullTrunc n g
  have hM_nn : ∀ x, 0 ≤ M x := fun _ ↦ NNReal.coe_nonneg _
  have hM_meas : Measurable M := measurable_dyadicScalarMaxFullTrunc n g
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
    have hwt := weakType_dyadicScalarMaxFullTrunc n hg_nn hg_int (Set.mem_Ioi.mp ht)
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
  set B : ℝ := ↑((DyadicInterval.finiteSet n).sup fun I ↦
    Real.toNNReal (⨍ y in I.toSet, g y ∂volume))
  have hfin : ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top (b := ∫⁻ _x, ENNReal.ofReal (B ^ 2) ∂μ)
      (by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_fullSupportSet_ne_top n))
      (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hM_nn x)
        (NNReal.coe_le_coe.mpr (Finset.sup_mono_fun fun I _ ↦ by
          by_cases hx : x ∈ I.toSet <;> simp [hx])) 2))
  set I_M := ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂μ
  have hsub : (2 : ℝ≥0∞)⁻¹ * I_M ≤ 2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ :=
    (ENNReal.add_le_add_iff_left (a := (2 : ℝ≥0∞)⁻¹ * I_M)
      (ENNReal.mul_ne_top (by simp) hfin)).mp (by
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; exact h1.le.trans (h2.trans h3))
  have hI_eq : ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂volume = I_M := by
    have hind : (fun x ↦ ENNReal.ofReal (M x ^ 2)) =
        (fullSupportSet n).indicator (fun x ↦ ENNReal.ofReal (M x ^ 2)) := by
      ext x
      by_cases hx : x ∈ fullSupportSet n
      · simp [hx]
      · simp [hx, M, dyadicScalarMaxFullTrunc_eq_zero_of_notMem hx]
    rw [hind, lintegral_indicator (measurableSet_fullSupportSet n)]
  calc ∫⁻ x, ENNReal.ofReal (M x ^ 2) ∂volume
      = 2 * ((2 : ℝ≥0∞)⁻¹ * I_M) := by
          rw [hI_eq, ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ 2 * (2 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) := by gcongr
    _ = 4 * ∫⁻ x in fullSupportSet n, ENNReal.ofReal (g x ^ 2) ∂volume := by
          dsimp only [μ]; rw [← mul_assoc]; norm_num
    _ ≤ 4 * ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂volume :=
          mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Global Doob's $L^2(\mathbb{R})$ maximal inequality for the identity matrix weight
$W \equiv I_d$: $\|M_{I_d}^c f\|_{L^2(\mathbb{R})}^2 \le 4 \|f\|_{L^2(\mathbb{R})}^2$. -/
theorem hasMatrixConvexBodyMaximalBoundFull_const_one (d : ℕ) :
    HasMatrixConvexBodyMaximalBoundFull (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 4 := by
  intro f hf
  have hf_sq : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂volume < ⊤ := by
    simpa only [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_def,
      Measure.restrict_univ, Matrix.weightedNorm_one] using hf.2
  have hg_int (n : ℕ) : IntegrableOn (fun x ↦ ‖f x‖) (fullSupportSet n) volume := by
    refine ⟨hf.1.norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x ↦ norm_nonneg (f x))]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
      (show ‖f x‖ ≤ 1 + ‖f x‖ ^ 2 by nlinarith [sq_nonneg (‖f x‖ - 1)])) ?_
    simp_rw [ENNReal.ofReal_add zero_le_one (sq_nonneg _), ENNReal.ofReal_one]
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.add_lt_top.mpr
      ⟨by simpa using (volume_fullSupportSet_ne_top n).lt_top,
        lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hf_sq⟩
  have hone (v : EuclideanSpace ℝ (Fin d)) :
      (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by ext i; simp
  have htrunc_le (n : ℕ) (x : ℝ) :
      matrixConvexBodyMaximalFullTrunc n (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x ≤
        ENNReal.ofReal (dyadicScalarMaxFullTrunc n (fun y ↦ ‖f y‖) x) :=
    iSup_le fun I ↦ iSup_le fun hIn ↦ iSup_le fun hxI ↦
      iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun hφb ↦ by
        rw [setAverage_const I.volume_toSet_pos.ne' I.volume_toSet_ne_top 1, inv_one]
        simp_rw [hone, Matrix.weightedNorm_one]
        have hI_sub : I.toSet ⊆ fullSupportSet n := fun y hy ↦ Set.mem_iUnion₂.mpr ⟨I, hIn, hy⟩
        have hfI : IntegrableOn f I.toSet volume :=
          ((hg_int n).mono_set hI_sub).mono' hf.1.aestronglyMeasurable
            (Filter.Eventually.of_forall fun _ ↦ le_rfl)
        have h12 := (le_csSup (bddAbove_image_weightedNorm_convexBodyAvg
          (A := (1 : Matrix (Fin d) (Fin d) ℝ)) Matrix.PosSemidef.one hfI)
          ⟨_, ⟨φ, hφm, hφb, rfl⟩, rfl⟩).trans
          (weightedSetNorm_convexBodyAvg_le (A := (1 : Matrix (Fin d) (Fin d) ℝ))
            Matrix.PosSemidef.one hfI)
        exact ENNReal.ofReal_le_ofReal ((by
          simpa only [Matrix.weightedNorm_one, weightedSetNorm_def] using h12 :
            ‖⨍ y in I.toSet, φ y • f y ∂volume‖ ≤ ⨍ y in I.toSet, ‖f y‖ ∂volume).trans
          (le_dyadicScalarMaxFullTrunc hIn hxI))
  have hEq_iSup : (fun x ↦
        (matrixConvexBodyMaximalFull (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x) ^ 2) =
      fun x ↦ ⨆ n : ℕ,
        (matrixConvexBodyMaximalFullTrunc n (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x) ^ 2 := by
    ext x; rw [← iSup_matrixConvexBodyMaximalFullTrunc, sq, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    exact le_antisymm (iSup₂_le fun m n ↦ le_iSup_of_le (max m n) (by
      rw [sq]; exact mul_le_mul' (matrixConvexBodyMaximalFullTrunc_mono (le_max_left m n) _ _ x)
        (matrixConvexBodyMaximalFullTrunc_mono (le_max_right m n) _ _ x)))
      (iSup_le fun n ↦ le_iSup₂_of_le n n (by rw [sq]))
  rw [hEq_iSup, lintegral_iSup (fun n ↦
    (measurable_matrixConvexBodyMaximalFullTrunc n measurable_const f).pow_const 2)
    (fun _ _ hmn x ↦ pow_le_pow_left' (matrixConvexBodyMaximalFullTrunc_mono hmn _ _ x) 2)]
  refine iSup_le fun n ↦ ?_
  calc ∫⁻ x, (matrixConvexBodyMaximalFullTrunc n
          (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f x) ^ 2 ∂volume
      ≤ ∫⁻ x, ENNReal.ofReal (dyadicScalarMaxFullTrunc n (fun y ↦ ‖f y‖) x ^ 2) ∂volume :=
        lintegral_mono fun x ↦ by
          rw [ENNReal.ofReal_pow
            (show 0 ≤ dyadicScalarMaxFullTrunc n _ x from NNReal.coe_nonneg _)]
          exact pow_le_pow_left' (htrunc_le n x) 2
    _ ≤ 4 * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂volume :=
        lintegral_sq_dyadicScalarMaxFullTrunc_le n (fun x ↦ norm_nonneg (f x)) (hg_int n)
    _ = ((4 : ℝ≥0) : ℝ≥0∞) * matrixWeightedL2ENormSq
          (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) f := by
        simp [matrixWeightedL2ENormSq_def, matrixWeightedL2ENormSqOn_def, Matrix.weightedNorm_one]

/-- Global Doob's $L^2(\mathbb{R})$ bound for `matrixDyadicMaximalFull` with $W \equiv I_d$. -/
theorem hasMatrixDyadicMaximalBoundFull_const_one (d : ℕ) :
    HasMatrixDyadicMaximalBoundFull (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 4 :=
  fun f hf ↦ (lintegral_mono fun x ↦
    pow_le_pow_left' (matrixDyadicMaximalFull_le_matrixConvexBodyMaximalFull _ f x) 2).trans
      (hasMatrixConvexBodyMaximalBoundFull_const_one d f hf)

theorem isMatrixConvexBodyMaximalBoundedFull_const_one (d : ℕ) :
    IsMatrixConvexBodyMaximalBoundedFull (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  ⟨4, hasMatrixConvexBodyMaximalBoundFull_const_one d⟩

theorem isMatrixDyadicMaximalBoundedFull_const_one (d : ℕ) :
    IsMatrixDyadicMaximalBoundedFull (fun _ : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  ⟨4, hasMatrixDyadicMaximalBoundFull_const_one d⟩

/-- Nontrivial `Fin 2` witness for `HasMatrixConvexBodyMaximalBoundFull` and
`IsMatrixConvexBodyMaximalBoundedFull`, together with sharpness witnesses showing that the
constant `(1 / 2 : ℝ≥0)` fails for $W \equiv I_2$ and an indefinite constant symmetric matrix
fails global boundedness. -/
theorem matrixConvexBodyMaximalBoundedFull_fin_two_witness :
    let W₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    Nontrivial (Fin 2) ∧
      HasMatrixConvexBodyMaximalBoundFull W₁ 4 ∧
      IsMatrixConvexBodyMaximalBoundedFull W₁ ∧
      ¬ HasMatrixConvexBodyMaximalBoundFull W₁ (1 / 2) ∧
      ¬ IsMatrixConvexBodyMaximalBoundedFull W₂ := by
  dsimp only
  obtain ⟨_, _, hnotHalf, _, hnotW2⟩ := matrixConvexBodyMaximalBounded_fin_two_witness
  exact ⟨inferInstance, hasMatrixConvexBodyMaximalBoundFull_const_one 2,
    isMatrixConvexBodyMaximalBoundedFull_const_one 2,
    fun hHalf ↦ hnotHalf hHalf.on_unit,
    not_isMatrixConvexBodyMaximalBoundedFull_of_not_unit hnotW2⟩

end FullBoundedness

end MeasureTheory
