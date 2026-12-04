module

public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Universal
public import PaperLib.AlgebraicGeometry.Motives.ChowPillars
public import PaperLib.AlgebraicGeometry.MotivicHomotopy.NisnevichExcision.DistinguishedSquare
public import PaperLib.CategoryTheory.Exact.WeakIdempotent
public import PaperLib.CategoryTheory.Exact.GrothendieckGroup.Localization
public import PaperLib.CategoryTheory.Triangulated.StandardWeightStructure
public import PaperLib.Meta.Megatheorem
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Bondarko Weight Complexes, Motivic $K_0$ Trace, and Kummer--Lefschetz Period Witnesses

This module develops Bondarko's weight-complex Euler-characteristic theory on pretriangulated
categories with bounded weight structures, the Chow weight structure interface on Voevodsky's
geometric mixed motives $\mathrm{DM}_{\mathrm{gm}}(k, \mathbb{Q})$, and the explicit rank-$2$
Kummer--Lefschetz Nori period matrix witness for $(2\pi i, \log 2)$:

1. **Bounded weight uniqueness, core biproduct permanence, and weak-homotopy Euler cancellation**:
   - `bondarko_bounded_weight_unique_of_core_eq`: any two bounded weight structures on the same
     pretriangulated category sharing the same additive core coincide (`w₁ = w₂`).
   - `BondarkoWeaklyContractible` and `bondarkoEulerChar_eq_zero_of_weaklyContractible`: in any
     weakly idempotent complete additive category `A` with binary biproducts, every bounded cochain
     complex `K` whose identity endomorphism is weakly null-homotopic has vanishing Euler
     characteristic in `TauCeti.SplitK0 A`.
   - `bondarkoCoreToTriangulatedK0` and `bondarkoCoreToTriangulatedK0_surjective`: for any bounded
     weight structure `w`, the core inclusion `SplitK0 w.core.FullSubcategory →+ TriangulatedK0 C`
     is surjective via the negative-shift core filtration.
2. **Weight-complex functors and Bondarko's $K_0$ Euler-characteristic isomorphism**:
   - `BondarkoWeightComplex H w`: packages a fully faithful additive heart embedding `H ⥤ C` onto
     `w.core` together with a triangulated weight-complex functor
     `C ⥤ TauCeti.HomotopyCategory.Bounded H` and a **natural** core normalization isomorphism
     `heartEmbed ⋙ functor ≅ HomotopyCategory.Bounded.singleFunctor H 0`, instantiated canonically
     under standard Lean axioms by `bondarkoWeightComplexStandard A` on `standardWeightStructure A`.
   - `bondarkoSingleFunctor_hom_shift_eq_zero`: proves under standard Lean axioms that in
     $K^b(H)$, every nonzero-shift morphism between degree-$0$ single complexes vanishes.
   - `bondarkoWeightK0Equiv`, `bondarkoCoreWeightK0Equiv`, and
     `bondarko_bounded_weight_k0_isomorphism`: proves core presilting orthogonality
     $\mathrm{Hom}_{\mathcal{C}}(H_1, H_2[k]) = 0$ ($k \ge 1$) and the canonical two-sided additive
     group isomorphisms $K_0(\mathcal{C}) \xrightarrow{\sim} K_0^\oplus(H) \xrightarrow{\sim}
     K_0^\oplus(\mathcal{C}_{w=0})$ induced by the alternating weight-complex trace, together with
     a concrete `[Nontrivial]` evaluation on `FGModuleCat.{0} ℚ`.
3. **Concrete Kummer--Lefschetz rank-$2$ Nori period matrix**:
   - `noriLefschetzPeriod`, `noriKummerPeriodMatrix`, `noriKummerPeriodGL`, `NoriKummerBorelGroup`,
     `noriKummerCoordEval`, and `noriKummerPeriodMatrix_nondegenerate`: proves under standard Lean
     axioms that $\det\begin{pmatrix} 1 & 0 \\ \log 2 & 2\pi i \end{pmatrix} = 2\pi i \ne 0$,
     invertibility in $\mathrm{GL}_2(\mathbb{C})$ inside the Borel subgroup
     $\mathbb{G}_a \rtimes \mathbb{G}_m$, non-semisimplicity and dimension $3$ of Nori's Kummer
     coalgebra `noriCoalgebra ℚ (mixedExtensionDiagram ℚ)`, and algebraic independence over
     $\mathbb{Q}$ of the polynomial period coordinates evaluating to $(\log 2, 2\pi i)$.
4. **Published literature pillar (`bondarko_chow_weight_structure`) and corollaries**:
   - `smProjToSmoothOver`, `BondarkoChowMotivesOf k R`, and canonical
     `BondarkoChowMotives k := BondarkoChowMotivesOf k (fultonCorrespondenceRing k)`: connects
     Voevodsky's $\mathrm{DM}_{\mathrm{gm}}(k, \mathbb{Q})$ directly to `ChowMotives k` from
     `ChowPillars` and equips it with a contravariant cohomological geometric motive functor on
     `SmoothOver (Spec (.of k))` satisfying compatibility with `chowMotiveFunctorOf R`,
     $\mathbb{A}^1$-homotopy invariance, Nisnevich excision distinguished triangles, the
     $\mathbb{G}_m \hookrightarrow \mathbb{A}^1_k$ Gysin localization triangle, and Voevodsky's
     motivic $\mathrm{Ext}^1(\mathbb{Q}(0), \mathbb{Q}(1)) \cong k^\times \otimes_{\mathbb{Z}}
     \mathbb{Q}$ isomorphism; proves under standard Lean axioms
     (`bondarko_weightComplex_not_faithful_of_rat`) that over $\mathbb{Q}$ the weight-complex
     functor is strictly non-faithful (ruling out the degenerate $K^b(\mathrm{Chow})$ model).
   - Atomic single-pillar megatheorem on the connected carrier `BondarkoChowMotives k`,
     accompanied by `@[megatheorem_corollary]` consequences and a private `0`-axiom simultaneous
     hypothesis non-vacuity check over $\mathbb{Q}$.

## Main declarations

* `PaperLib.AlgebraicGeometry.Cohomology.bondarko_bounded_weight_unique_of_core_eq`
* `PaperLib.AlgebraicGeometry.Cohomology.BondarkoWeaklyContractible`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarkoEulerChar_eq_zero_of_weaklyContractible`
* `PaperLib.AlgebraicGeometry.Cohomology.bondarkoCoreToTriangulatedK0`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarkoCoreToTriangulatedK0_surjective`
* `PaperLib.AlgebraicGeometry.Cohomology.BondarkoWeightComplex`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarkoSingleFunctor_hom_shift_eq_zero`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarkoWeightComplexStandard`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarkoWeightK0Equiv`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarkoCoreWeightK0Equiv`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarko_bounded_weight_k0_isomorphism`
* `PaperLib.AlgebraicGeometry.Cohomology.noriLefschetzPeriod`,
  `PaperLib.AlgebraicGeometry.Cohomology.noriKummerPeriodMatrix`,
  `PaperLib.AlgebraicGeometry.Cohomology.noriKummerPeriodGL`,
  `PaperLib.AlgebraicGeometry.Cohomology.NoriKummerBorelGroup`,
  `PaperLib.AlgebraicGeometry.Cohomology.noriKummerPeriodMatrix_nondegenerate`
* `PaperLib.AlgebraicGeometry.Cohomology.smProjToSmoothOver`,
  `PaperLib.AlgebraicGeometry.Cohomology.BondarkoChowMotivesOf`,
  `PaperLib.AlgebraicGeometry.Cohomology.BondarkoChowMotives`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarko_weightComplex_not_faithful_of_rat`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarko_chow_weight_structure`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarkoGilletSouleMotivicK0Equiv`,
  `PaperLib.AlgebraicGeometry.Cohomology.bondarko_chow_weightComplex_not_faithful_rat`
-/

public section

open scoped BigOperators TensorProduct Matrix PaperLib.CategoryTheory.ObjectProperty
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated ZeroObject TauCeti PaperLib.CategoryTheory AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Cohomology

universe w u₁ v₁ u₂ v₂ u

/-! ### 1. Bounded Weight Uniqueness and Core $K_0$ Surjectivity -/

section BoundedWeightUniquenessAndCore

variable {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Bondarko's uniqueness theorem for bounded weight structures**: any two bounded weight
structures `w₁` and `w₂` on a pretriangulated category `C` having the same additive core
`w₁.core = w₂.core` are equal (`w₁ = w₂`). -/
theorem bondarko_bounded_weight_unique_of_core_eq {w₁ w₂ : WeightStructure C}
    (hw₁ : w₁.IsBounded) (hw₂ : w₂.IsBounded) (hcore : w₁.core = w₂.core) :
    w₁ = w₂ := by
  have hge : w₁.ge = w₂.ge := by
    rw [w₁.ge_eq_iSup_negShiftFilt_core hw₁, w₂.ge_eq_iSup_negShiftFilt_core hw₂, hcore]
  have hle : w₁.le = w₂.le := by
    ext Y
    rw [w₁.le_iff_hom_eq_zero, w₂.le_iff_hom_eq_zero, hge]
  exact WeightStructure.ext hge hle

section CoreBiproducts

/-- Binary biproduct structure on `w.core.FullSubcategory` inherited from binary product closure of
`w.core`. -/
@[expose]
noncomputable instance instHasBinaryBiproductsBondarkoCore (w : WeightStructure C) :
    HasBinaryBiproducts w.core.FullSubcategory :=
  HasBinaryBiproducts.of_hasBinaryProducts

/-- The canonical inclusion functor `w.core.ι : w.core.FullSubcategory ⥤ C` is additive. -/
@[expose]
instance instAdditiveBondarkoCoreInclusion (w : WeightStructure C) : w.core.ι.Additive where

variable [EssentiallySmall.{w} C]

/-- Canonical additive homomorphism `K_0^⊕(C_{w=0}) →+ K_0^△(C)` sending `[H] ↦ [H.obj]`. -/
@[expose]
noncomputable def bondarkoCoreToTriangulatedK0 (w : WeightStructure C) :
    SplitK0 w.core.FullSubcategory →+ TriangulatedK0 C :=
  (TriangulatedK0.fromSplit C).comp (SplitK0.map w.core.ι)

@[simp]
theorem bondarkoCoreToTriangulatedK0_of (w : WeightStructure C) (H : w.core.FullSubcategory) :
    bondarkoCoreToTriangulatedK0 w (SplitK0.of H) = TriangulatedK0.of H.obj := by
  simp [bondarkoCoreToTriangulatedK0]

private theorem mem_range_bondarkoCoreToTriangulatedK0_of_negShiftFilt (w : WeightStructure C) :
    ∀ (k : ℕ) {X : C}, w.core.negShiftFilt k X →
      TriangulatedK0.of X ∈ (bondarkoCoreToTriangulatedK0 w).range
  | 0, X, hX =>
      ⟨SplitK0.of ⟨X, hX⟩, bondarkoCoreToTriangulatedK0_of w ⟨X, hX⟩⟩
  | k + 1, X, hX => by
      let R := (bondarkoCoreToTriangulatedK0 w).range
      rcases hX with ⟨Y, Z, _, _, _, hT, hY, hZ⟩
      have hZ_mem : TriangulatedK0.of Z ∈ R :=
        mem_range_bondarkoCoreToTriangulatedK0_of_negShiftFilt w k hZ
      have heY : (Y⟦((k + 1 : ℕ) : ℤ)⟧)⟦-((k + 1 : ℕ) : ℤ)⟧ ≅ Y :=
        shiftShiftNeg Y ((k + 1 : ℕ) : ℤ)
      have hY_shift_mem : TriangulatedK0.of (Y⟦((k + 1 : ℕ) : ℤ)⟧) ∈ R :=
        ⟨SplitK0.of ⟨Y⟦((k + 1 : ℕ) : ℤ)⟧, hY⟩,
          bondarkoCoreToTriangulatedK0_of w ⟨Y⟦((k + 1 : ℕ) : ℤ)⟧, hY⟩⟩
      have hY_mem : TriangulatedK0.of Y ∈ R := by
        rw [← TriangulatedK0.of_congr heY, TriangulatedK0.of_shift]
        exact R.zsmul_mem hY_shift_mem _
      rw [TriangulatedK0.of_eq_add_of_distTriang hT]
      exact R.add_mem hY_mem hZ_mem

/-- **Surjectivity of core inclusion on $K_0$**: for every bounded weight structure `w` on `C`,
`bondarkoCoreToTriangulatedK0 w : SplitK0 w.core.FullSubcategory →+ TriangulatedK0 C` is
surjective. -/
theorem bondarkoCoreToTriangulatedK0_surjective (w : WeightStructure C) (hw : w.IsBounded) :
    Function.Surjective (bondarkoCoreToTriangulatedK0 w) := by
  let R := (bondarkoCoreToTriangulatedK0 w).range
  refine TriangulatedK0.surjective_of_forall_of_mem_range fun X ↦ ?_
  obtain ⟨n, m, _, hn, hm⟩ := hw X
  have hle_shift : w.le ((X⟦n⟧)⟦((m - n).toNat : ℤ)⟧) := by
    have he : X⟦m⟧ ≅ (X⟦n⟧)⟦((m - n).toNat : ℤ)⟧ :=
      (shiftFunctorAdd' C n ((m - n).toNat : ℤ) m (by omega)).app X
    exact w.le.prop_of_iso he hm
  have hfilt : w.core.negShiftFilt (m - n).toNat (X⟦n⟧) :=
    w.mem_negShiftFilt_core_of_ge_le (m - n).toNat (X⟦n⟧) hn hle_shift
  have hXn_mem : TriangulatedK0.of (X⟦n⟧) ∈ R :=
    mem_range_bondarkoCoreToTriangulatedK0_of_negShiftFilt w (m - n).toNat hfilt
  have heX : (X⟦n⟧)⟦-n⟧ ≅ X := shiftShiftNeg X n
  rw [← TriangulatedK0.of_congr heX, TriangulatedK0.of_shift]
  exact R.zsmul_mem hXn_mem _

end CoreBiproducts

end BoundedWeightUniquenessAndCore

/-! ### 2. Weakly Contractible Bounded Complexes and Alternating Euler Cancellation -/

section WeaklyContractibleEuler

variable {A : Type u₁} [Category.{v₁} A] [Preadditive A]

/-- Bondarko's weak contractibility ($\mathrm{id}_K \approx_{\mathfrak{w}} 0$ in
$K_{\mathfrak{w}}(A)$) on a cochain complex `K : CochainComplex A ℤ`: in every degree `i : ℤ`, the
identity morphism `𝟙 (K.X i)` decomposes as `s_i ≫ K.d (i - 1) i + K.d i (i + 1) ≫ r_i` for two
possibly distinct backward morphisms `s_i` and `r_i`. -/
@[expose]
def BondarkoWeaklyContractible (K : CochainComplex A ℤ) : Prop :=
  ∀ i : ℤ, ∃ (s : K.X i ⟶ K.X (i - 1)) (r : K.X (i + 1) ⟶ K.X i),
    𝟙 (K.X i) = s ≫ K.d (i - 1) i + K.d i (i + 1) ≫ r

theorem bondarkoWeaklyContractible_iff (K : CochainComplex A ℤ) :
    BondarkoWeaklyContractible K ↔
      ∀ i : ℤ, ∃ (s : K.X i ⟶ K.X (i - 1)) (r : K.X (i + 1) ⟶ K.X i),
        𝟙 (K.X i) = s ≫ K.d (i - 1) i + K.d i (i + 1) ≫ r :=
  Iff.rfl

/-- Every genuinely contractible cochain complex (admitting `Homotopy (𝟙 K) 0`) is weakly
contractible in Bondarko's sense. -/
theorem bondarkoWeaklyContractible_of_homotopy_zero {K : CochainComplex A ℤ}
    (ho : Homotopy (𝟙 K) 0) : BondarkoWeaklyContractible K := fun i ↦ by
  refine ⟨ho.hom i (i - 1), ho.hom (i + 1) i, ?_⟩
  have hc := ho.comm i
  rw [dNext_eq _ (by simp : (ComplexShape.up ℤ).Rel i (i + 1)),
    prevD_eq _ (by simp : (ComplexShape.up ℤ).Rel (i - 1) i),
    HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero] at hc
  rw [hc, add_comm]

variable [HasZeroObject A]

private theorem stripWeakContractibleStep [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete A]
    [HasBinaryBiproducts A]
    [EssentiallySmall.{w} A] {K : CochainComplex A ℤ} (a b : ℤ) (hab : a < b)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] (hwc : BondarkoWeaklyContractible K) :
    ∃ K' : CochainComplex A ℤ, K'.IsStrictlyGE (a + 1) ∧ K'.IsStrictlyLE b ∧
      BondarkoWeaklyContractible K' ∧
      SplitK0.eulerChar K (Finset.Icc a b) = SplitK0.eulerChar K' (Finset.Icc (a + 1) b) := by
  obtain ⟨s_a, r_a, hid_a⟩ := hwc a
  have hza : IsZero (K.X (a - 1)) := K.isZero_of_isStrictlyGE a (a - 1) (by omega)
  have hs0 : s_a ≫ K.d (a - 1) a = 0 := by
    rw [hza.eq_of_src (K.d (a - 1) a) 0, comp_zero]
  have hsplit : K.d a (a + 1) ≫ r_a = 𝟙 (K.X a) := by
    rw [hs0, zero_add] at hid_a
    exact hid_a.symm
  have : IsSplitMono (K.d a (a + 1)) := ⟨⟨r_a, hsplit⟩⟩
  obtain ⟨D, q, hq, ⟨sp⟩⟩ :=
    CategoryTheory.IsWeaklyIdempotentComplete.exists_splitting_of_isSplitMono (K.d a (a + 1))
  let X' : ℤ → A := fun i ↦ if i = a then 0 else if i = a + 1 then D else K.X i
  have hX'_a : X' a = 0 := ite_eq_left rfl
  have hX'_a1 : X' (a + 1) = D := by
    dsimp [X']; rw [ite_eq_right (by omega), ite_eq_left rfl]
  have hX'_other : ∀ {i : ℤ}, i ≠ a → i ≠ a + 1 → X' i = K.X i := fun h1 h2 ↦ by
    dsimp [X']; rw [ite_eq_right h1, ite_eq_right h2]
  let toK_f : ∀ i : ℤ, X' i ⟶ K.X i := fun i ↦
    if h1 : i = a then 0
    else if h2 : i = a + 1 then eqToHom (h2 ▸ hX'_a1) ≫ sp.s ≫ eqToHom (by rw [h2])
    else eqToHom (hX'_other h1 h2)
  let fromK_f : ∀ i : ℤ, K.X i ⟶ X' i := fun i ↦
    if h1 : i = a then 0
    else if h2 : i = a + 1 then eqToHom (by rw [h2]) ≫ q ≫ eqToHom (h2 ▸ hX'_a1).symm
    else eqToHom (hX'_other h1 h2).symm
  have htoK_a : toK_f a = 0 := dite_eq_left rfl
  have hfromK_a : fromK_f a = 0 := dite_eq_left rfl
  have htoK_a1 : toK_f (a + 1) = eqToHom hX'_a1 ≫ sp.s := by
    dsimp [toK_f]; rw [dite_eq_right (by omega), dite_eq_left rfl]; simp
  have hfromK_a1 : fromK_f (a + 1) = q ≫ eqToHom hX'_a1.symm := by
    dsimp [fromK_f]; rw [dite_eq_right (by omega), dite_eq_left rfl]; simp
  have htoK_other : ∀ {i : ℤ} (h1 : i ≠ a) (h2 : i ≠ a + 1),
      toK_f i = eqToHom (hX'_other h1 h2) := fun h1 h2 ↦ by
    dsimp [toK_f]; rw [dite_eq_right h1, dite_eq_right h2]
  have hfromK_other : ∀ {i : ℤ} (h1 : i ≠ a) (h2 : i ≠ a + 1),
      fromK_f i = eqToHom (hX'_other h1 h2).symm := fun h1 h2 ↦ by
    dsimp [fromK_f]; rw [dite_eq_right h1, dite_eq_right h2]
  have hfrom_to_other : ∀ {i : ℤ}, i ≠ a → i ≠ a + 1 → fromK_f i ≫ toK_f i = 𝟙 (K.X i) :=
    fun h1 h2 ↦ by rw [hfromK_other h1 h2, htoK_other h1 h2, eqToHom_trans, eqToHom_refl]
  have hfrom_to_a1 : fromK_f (a + 1) ≫ toK_f (a + 1) = q ≫ sp.s := by
    rw [hfromK_a1, htoK_a1, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let K' : CochainComplex A ℤ :=
    { X := X'
      d := fun i j ↦ toK_f i ≫ K.d i j ≫ fromK_f j
      shape := fun i j hij ↦ by rw [K.shape i j hij, zero_comp, comp_zero]
      d_comp_d' := fun i j k hij hjk ↦ by
        simp only [ComplexShape.up_Rel] at hij hjk
        by_cases hj1 : j = a
        · rw [hj1, hfromK_a]
          simp only [comp_zero, zero_comp]
        · by_cases hj2 : j = a + 1
          · have hi : i = a := by omega
            rw [hi, htoK_a]
            simp only [zero_comp]
          · rw [Category.assoc, Category.assoc, ← Category.assoc (fromK_f j),
              hfrom_to_other hj1 hj2, Category.id_comp, K.d_comp_d_assoc, zero_comp, comp_zero] }
  have hK'ge : K'.IsStrictlyGE (a + 1) := (K'.isStrictlyGE_iff (a + 1)).2 fun i hi ↦ by
    by_cases h1 : i = a
    · rw [h1]; exact (isZero_zero A).of_iso (eqToIso hX'_a)
    · have h2 : i ≠ a + 1 := by omega
      exact (K.isZero_of_isStrictlyGE a i (by omega)).of_iso (eqToIso (hX'_other h1 h2))
  have hK'le : K'.IsStrictlyLE b := (K'.isStrictlyLE_iff b).2 fun i hi ↦ by
    have h1 : i ≠ a := by omega
    have h2 : i ≠ a + 1 := by omega
    exact (K.isZero_of_isStrictlyLE b i hi).of_iso (eqToIso (hX'_other h1 h2))
  have hK'wc : BondarkoWeaklyContractible K' := fun i ↦ by
    by_cases hi0 : i ≤ a
    · have hz : IsZero (K'.X i) := K'.isZero_of_isStrictlyGE (a + 1) i (by omega)
      exact ⟨0, 0, hz.eq_of_src _ _⟩
    · by_cases hi1 : i = a + 1
      · subst hi1
        obtain ⟨s₁, r₁, hid₁⟩ := hwc (a + 1)
        refine ⟨0, toK_f (a + 1 + 1) ≫ r₁ ≫ q ≫ eqToHom hX'_a1.symm, ?_⟩
        rw [zero_comp, zero_add]
        dsimp [K']
        simp only [htoK_a1, Category.assoc]
        rw [← Category.assoc (fromK_f (a + 1 + 1)),
          hfrom_to_other (by omega) (by omega), Category.id_comp]
        have hd_r : sp.s ≫ K.d (a + 1) (a + 1 + 1) ≫ r₁ ≫ q = 𝟙 D := by
          have hs1_zero : s₁ ≫ K.d (a + 1 - 1) (a + 1) ≫ q = 0 := by
            have ha1 : a + 1 - 1 = a := by omega
            generalize hm : a + 1 - 1 = m at s₁ ⊢
            have hma : m = a := hm.symm.trans ha1
            subst hma
            rw [hq, comp_zero]
          have h1 := congrArg (fun m ↦ sp.s ≫ m ≫ q) hid₁
          dsimp at h1
          rw [Category.id_comp, sp.s_g, Preadditive.add_comp, Preadditive.comp_add,
            Category.assoc, hs1_zero, comp_zero, zero_add] at h1
          simpa [Category.assoc] using h1.symm
        have hassoc : eqToHom hX'_a1 ≫ sp.s ≫ K.d (a + 1) (a + 1 + 1) ≫ r₁ ≫ q ≫
            eqToHom hX'_a1.symm =
            eqToHom hX'_a1 ≫ (sp.s ≫ K.d (a + 1) (a + 1 + 1) ≫ r₁ ≫ q) ≫
            eqToHom hX'_a1.symm := by simp only [Category.assoc]
        rw [hassoc, hd_r, Category.id_comp, eqToHom_trans, eqToHom_refl]
      · by_cases hi2 : i = a + 2
        · subst hi2
          obtain ⟨s₂, r₂, hid₂⟩ := hwc (a + 2)
          have hsub : a + 2 - 1 = a + 1 := by omega
          refine ⟨toK_f (a + 2) ≫ s₂ ≫ fromK_f (a + 2 - 1),
            toK_f (a + 2 + 1) ≫ r₂ ≫ fromK_f (a + 2), ?_⟩
          dsimp [K']
          have hfactor : fromK_f (a + 2 - 1) ≫ toK_f (a + 2 - 1) ≫
              K.d (a + 2 - 1) (a + 2) ≫ fromK_f (a + 2) =
              K.d (a + 2 - 1) (a + 2) ≫ fromK_f (a + 2) := by
            rw [hsub, ← Category.assoc (fromK_f (a + 1)), hfrom_to_a1, sp.g_s,
              Preadditive.sub_comp, Category.id_comp]
            dsimp
            rw [Category.assoc, K.d_comp_d_assoc, zero_comp, comp_zero, sub_zero]
          calc
            𝟙 (X' (a + 2))
              = toK_f (a + 2) ≫ 𝟙 (K.X (a + 2)) ≫ fromK_f (a + 2) := by
                  rw [Category.id_comp, htoK_other (by omega) (by omega),
                    hfromK_other (by omega) (by omega), eqToHom_trans, eqToHom_refl]
            _ = toK_f (a + 2) ≫ (s₂ ≫ K.d (a + 2 - 1) (a + 2) +
                  K.d (a + 2) (a + 2 + 1) ≫ r₂) ≫ fromK_f (a + 2) := by rw [hid₂]
            _ = _ := by
                rw [Preadditive.add_comp, Preadditive.comp_add]
                congr 1
                · simp only [Category.assoc]
                  rw [hfactor]
                · have hnext : fromK_f (a + 2 + 1) ≫ toK_f (a + 2 + 1) = 𝟙 (K.X (a + 2 + 1)) :=
                    hfrom_to_other (by omega) (by omega)
                  simp only [Category.assoc]
                  rw [← Category.assoc (fromK_f (a + 2 + 1)), hnext, Category.id_comp]
        · obtain ⟨sᵢ, rᵢ, hidᵢ⟩ := hwc i
          refine ⟨toK_f i ≫ sᵢ ≫ fromK_f (i - 1), toK_f (i + 1) ≫ rᵢ ≫ fromK_f i, ?_⟩
          dsimp [K']
          calc
            𝟙 (X' i)
              = toK_f i ≫ 𝟙 (K.X i) ≫ fromK_f i := by
                  rw [Category.id_comp, htoK_other (by omega) (by omega),
                    hfromK_other (by omega) (by omega), eqToHom_trans, eqToHom_refl]
            _ = toK_f i ≫ (sᵢ ≫ K.d (i - 1) i + K.d i (i + 1) ≫ rᵢ) ≫ fromK_f i := by
                  rw [hidᵢ]
            _ = _ := by
                rw [Preadditive.add_comp, Preadditive.comp_add]
                congr 1
                · have hprev : fromK_f (i - 1) ≫ toK_f (i - 1) = 𝟙 (K.X (i - 1)) :=
                    hfrom_to_other (by omega) (by omega)
                  simp only [Category.assoc]
                  rw [← Category.assoc (fromK_f (i - 1)), hprev, Category.id_comp]
                · have hnext : fromK_f (i + 1) ≫ toK_f (i + 1) = 𝟙 (K.X (i + 1)) :=
                    hfrom_to_other (by omega) (by omega)
                  simp only [Category.assoc]
                  rw [← Category.assoc (fromK_f (i + 1)), hnext, Category.id_comp]
  have heuler : SplitK0.eulerChar K (Finset.Icc a b) =
      SplitK0.eulerChar K' (Finset.Icc (a + 1) b) := by
    have hsplitIso : K.X (a + 1) ≅ K.X a ⊞ D := sp.isoBinaryBiproduct
    have hD_eq : SplitK0.of (K'.X (a + 1)) = SplitK0.of D :=
      SplitK0.of_congr (eqToIso hX'_a1)
    have hK_a1 : SplitK0.of (K.X (a + 1)) = SplitK0.of (K.X a) + SplitK0.of D := by
      rw [SplitK0.of_congr hsplitIso, SplitK0.of_biprod]
    have hIcc1 : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc (a + 1) b = insert (a + 1) (Finset.Icc (a + 2) b) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [SplitK0.eulerChar_def, SplitK0.eulerChar_def, hIcc1,
      Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    have htail : ∑ n ∈ Finset.Icc (a + 2) b, (n.negOnePow : ℤ) • SplitK0.of (K.X n) =
        ∑ n ∈ Finset.Icc (a + 2) b, (n.negOnePow : ℤ) • SplitK0.of (K'.X n) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [SplitK0.of_congr (eqToIso (hX'_other (by omega) (by omega))).symm]
    rw [htail, hD_eq, hK_a1, smul_add, Int.negOnePow_add, Int.negOnePow_one, Units.val_mul,
      Units.val_neg, Units.val_one, mul_neg, mul_one, neg_zsmul]
    abel
  exact ⟨K', hK'ge, hK'le, hK'wc, heuler⟩

/-- **Weak-homotopy Euler cancellation**: in a weakly idempotent complete preadditive category `A`
with binary biproducts, every bounded cochain complex `K` that is weakly contractible
(`BondarkoWeaklyContractible K`) has vanishing alternating Euler characteristic in `SplitK0 A`. -/
theorem bondarkoEulerChar_eq_zero_of_weaklyContractible
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete A]
    [HasBinaryBiproducts A] [EssentiallySmall.{w} A] {K : CochainComplex A ℤ} {s : Finset ℤ}
    (hs : ∀ n ∉ s, IsZero (K.X n)) (hwc : BondarkoWeaklyContractible K) :
    SplitK0.eulerChar K s = 0 := by
  have hbd : CochainComplex.bounded A K :=
    (CochainComplex.bounded_iff_exists_finset_isZero_X A K).2 ⟨s, hs⟩
  obtain ⟨a, b, ha, hb⟩ := (CochainComplex.bounded_iff A K).1 hbd
  let b' := max a b
  have hb' : K.IsStrictlyLE b' := K.isStrictlyLE_of_le b b' (le_max_right a b)
  rw [SplitK0.eulerChar_eq_eulerChar_of_isZero K hs
    (t := Finset.Icc a b') (fun n hn ↦ K.isZero_X_of_notMem_Icc a b' hn)]
  suffices key : ∀ (m : ℕ) (a₀ : ℤ) (L : CochainComplex A ℤ),
      (b' - a₀).toNat = m → a₀ ≤ b' → L.IsStrictlyGE a₀ → L.IsStrictlyLE b' →
      BondarkoWeaklyContractible L → SplitK0.eulerChar L (Finset.Icc a₀ b') = 0 from
    key (b' - a).toNat a K rfl (le_max_left a b) ha hb' hwc
  intro m
  induction m with
  | zero =>
    intro a₀ L hm hab₀ hLge hLle hLwc
    have heq : a₀ = b' := by omega
    subst a₀
    obtain ⟨s₀, r₀, hid₀⟩ := hLwc b'
    have hzL : IsZero (L.X (b' - 1)) := L.isZero_of_isStrictlyGE b' (b' - 1) (by omega)
    have hzR : IsZero (L.X (b' + 1)) := L.isZero_of_isStrictlyLE b' (b' + 1) (by omega)
    have hz0 : IsZero (L.X b') := (IsZero.iff_id_eq_zero _).2 <| by
      rw [hid₀, hzL.eq_of_src (L.d (b' - 1) b') 0, hzR.eq_of_src r₀ 0,
        comp_zero, comp_zero, add_zero]
    rw [SplitK0.eulerChar_def, Finset.Icc_self, Finset.sum_singleton,
      SplitK0.of_eq_zero_of_isZero hz0, smul_zero]
  | succ m ih =>
    intro a₀ L hm hab₀ hLge hLle hLwc
    have hlt : a₀ < b' := by omega
    obtain ⟨L', hL'ge, hL'le, hL'wc, heu⟩ :=
      @stripWeakContractibleStep A _ _ _ _ _ _ L a₀ b' hlt hLge hLle hLwc
    rw [heu]
    exact ih (a₀ + 1) L' (by omega) (by omega) hL'ge hL'le hL'wc

end WeaklyContractibleEuler

/-! ### 3. Bondarko Weight-Complex Functors and Canonical $K_0$ Euler-Characteristic Isomorphism -/

section WeightComplexAndK0

/-- A **Bondarko weight-complex structure** on a pretriangulated category `C` equipped with a weight
structure `w : WeightStructure C` and additive heart model `H` consists of:
1. A fully faithful additive embedding `heartEmbed : H ⥤ C` whose essential image is `w.core`;
2. A triangulated weight-complex functor `functor : C ⥤ TauCeti.HomotopyCategory.Bounded H`; and
3. A natural core normalization isomorphism `coreIso : heartEmbed ⋙ functor ≅ singleFunctor H 0`. -/
structure BondarkoWeightComplex (H : Type u₁) [Category.{v₁} H] [Preadditive H] [HasZeroObject H]
    [HasBinaryBiproducts H] {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (w : WeightStructure C) where
  /-- Fully faithful additive embedding of the pure weight-`0` heart category `H` into `C`. -/
  heartEmbed : H ⥤ C
  [instAdditiveHeart : heartEmbed.Additive]
  [instFullHeart : heartEmbed.Full]
  [instFaithfulHeart : heartEmbed.Faithful]
  /-- Essential image of `heartEmbed` equals the core `w.core = w.ge ⊓ w.le`. -/
  essImage_eq_core : heartEmbed.essImage = w.core
  /-- Triangulated weight-complex functor into the bounded homotopy category `K^b(H)`. -/
  functor : C ⥤ HomotopyCategory.Bounded H
  [instCommShift : functor.CommShift ℤ]
  [instIsTriangulated : functor.IsTriangulated]
  /-- Canonical natural isomorphism identifying the weight complex of a pure weight-`0` object
  with its degree-`0` single complex. -/
  coreIso : heartEmbed ⋙ functor ≅ HomotopyCategory.Bounded.singleFunctor H 0

attribute [instance] BondarkoWeightComplex.instAdditiveHeart BondarkoWeightComplex.instFullHeart
  BondarkoWeightComplex.instFaithfulHeart BondarkoWeightComplex.instCommShift
  BondarkoWeightComplex.instIsTriangulated

/-- Full and faithful witness on `_root_.HomotopyCategory.singleFunctor A 0`. -/
@[expose]
noncomputable def bondarkoFullyFaithfulSingleHomotopy (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [HasZeroObject A] :
    (_root_.HomotopyCategory.singleFunctor A 0).FullyFaithful := by
  let S := CochainComplex.singleFunctor A 0
  let Q := _root_.HomotopyCategory.quotient A (.up ℤ)
  have hSQ_full : (S ⋙ Q).Full :=
    { map_surjective := fun {X Y} g ↦ by
        obtain ⟨φ, rfl⟩ := Q.map_surjective g
        obtain ⟨f, rfl⟩ := S.map_surjective φ
        exact ⟨f, rfl⟩ }
  have hSQ_faithful : (S ⋙ Q).Faithful :=
    { map_injective := fun {X Y} f₁ f₂ h ↦ by
        have ho := _root_.HomotopyCategory.homotopyOfEq _ _ h
        apply S.map_injective
        refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
        by_cases hi : i = 0
        · subst hi
          have hc := ho.comm 0
          rw [dNext_eq _ (by simp : (ComplexShape.up ℤ).Rel 0 1),
            prevD_eq _ (by simp : (ComplexShape.up ℤ).Rel (-1) 0)] at hc
          simpa [S, CochainComplex.singleFunctor_obj_d] using hc
        · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y i hi).eq_of_tgt _ _ }
  let _ : (S ⋙ Q).Full := hSQ_full
  let _ : (S ⋙ Q).Faithful := hSQ_faithful
  exact (Functor.FullyFaithful.ofFullyFaithful (S ⋙ Q)).ofIso
    (_root_.HomotopyCategory.singleFunctorPostcompQuotientIso A 0).symm

/-- In the bounded homotopy category `K^b(H)`, every nonzero-shift morphism between degree-`0`
single complexes vanishes. -/
theorem bondarkoSingleFunctor_hom_shift_eq_zero {H : Type u₁} [Category.{v₁} H]
    [Preadditive H] [HasZeroObject H] (X Y : H) {n : ℤ} (hn : n ≠ 0)
    (f : (HomotopyCategory.Bounded.singleFunctor H 0).obj X ⟶
      ((HomotopyCategory.Bounded.singleFunctor H 0).obj Y)⟦n⟧) :
    f = 0 := by
  let ι := HomotopyCategory.Bounded.ι H
  let Q := _root_.HomotopyCategory.quotient H (.up ℤ)
  let S := CochainComplex.singleFunctor H 0
  have hι : ι.map f = 0 := by
    let eX : ι.obj ((HomotopyCategory.Bounded.singleFunctor H 0).obj X) ≅ Q.obj (S.obj X) :=
      (HomotopyCategory.Bounded.singleFunctorCompιIso H 0).app X ≪≫
        (_root_.HomotopyCategory.singleFunctorPostcompQuotientIso H 0).symm.app X
    let eY : ι.obj (((HomotopyCategory.Bounded.singleFunctor H 0).obj Y)⟦n⟧) ≅
        Q.obj ((S.obj Y)⟦n⟧) :=
      (ι.commShiftIso n).app ((HomotopyCategory.Bounded.singleFunctor H 0).obj Y) ≪≫
        (shiftFunctor (_root_.HomotopyCategory H (.up ℤ)) n).mapIso
          ((HomotopyCategory.Bounded.singleFunctorCompιIso H 0).app Y ≪≫
            (_root_.HomotopyCategory.singleFunctorPostcompQuotientIso H 0).symm.app Y) ≪≫
        (Q.commShiftIso n).symm.app (S.obj Y)
    have hconj : eX.inv ≫ ι.map f ≫ eY.hom = 0 := by
      obtain ⟨φ, hφ⟩ := Q.map_surjective (eX.inv ≫ ι.map f ≫ eY.hom)
      have hφ0 : φ = 0 := by
        refine HomologicalComplex.Hom.ext (funext fun i ↦ ?_)
        by_cases hi : i = 0
        · subst hi
          have hz : IsZero (((S.obj Y)⟦n⟧).X 0) := by
            have h0 : (0 : ℤ) + n ≠ 0 := by omega
            exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 Y (0 + n) h0
          exact hz.eq_of_tgt _ _
        · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi).eq_of_src _ _
      rw [← hφ, hφ0, Q.map_zero]
    have h1 := congrArg (fun g ↦ eX.hom ≫ g ≫ eY.inv) hconj
    simpa [Category.assoc] using h1
  exact ι.map_injective (hι.trans (ι.map_zero _ _).symm)

/-- Canonical `0`-axiom `BondarkoWeightComplex` on `standardWeightStructure A` for any weakly
idempotent complete additive category `A` with binary biproducts. -/
@[expose]
noncomputable def bondarkoWeightComplexStandard (A : Type u₁) [Category.{v₁} A] [Preadditive A]
    [HasZeroObject A] [HasBinaryBiproducts A]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete A] :
    BondarkoWeightComplex A (standardWeightStructure A) :=
  let singleFF : (HomotopyCategory.Bounded.singleFunctor A 0).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := HomotopyCategory.Bounded.ι A)
      ((bondarkoFullyFaithfulSingleHomotopy A).ofIso
        (HomotopyCategory.Bounded.singleFunctorCompιIso A 0).symm)
  let _ : (HomotopyCategory.Bounded.singleFunctor A 0).Full := singleFF.full
  let _ : (HomotopyCategory.Bounded.singleFunctor A 0).Faithful := singleFF.faithful
  { heartEmbed := HomotopyCategory.Bounded.singleFunctor A 0
    essImage_eq_core := (standardWeightStructure_core_eq_essImage A).symm
    functor := 𝟭 (HomotopyCategory.Bounded A)
    coreIso := Functor.rightUnitor (HomotopyCategory.Bounded.singleFunctor A 0) }

/-- `BondarkoWeightComplex A (standardWeightStructure A)` is canonically inhabited. -/
noncomputable instance instInhabitedBondarkoWeightComplexStandard (A : Type u₁) [Category.{v₁} A]
    [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete A] :
    Inhabited (BondarkoWeightComplex A (standardWeightStructure A)) :=
  ⟨bondarkoWeightComplexStandard A⟩

@[simp]
theorem bondarkoWeightComplexStandard_functor (A : Type u₁) [Category.{v₁} A] [Preadditive A]
    [HasZeroObject A] [HasBinaryBiproducts A]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete A] :
    (bondarkoWeightComplexStandard A).functor = 𝟭 (HomotopyCategory.Bounded A) := rfl

@[simp]
theorem bondarkoWeightComplexStandard_heartEmbed (A : Type u₁) [Category.{v₁} A] [Preadditive A]
    [HasZeroObject A] [HasBinaryBiproducts A]
    [PaperLib.CategoryTheory.IsWeaklyIdempotentComplete A] :
    (bondarkoWeightComplexStandard A).heartEmbed =
      HomotopyCategory.Bounded.singleFunctor A 0 := rfl

section WeightComplexAPI

variable {H : Type u₁} [Category.{v₁} H] [Preadditive H] [HasZeroObject H] [HasBinaryBiproducts H]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {w : WeightStructure C}

/-- Every object in the image of `wt.heartEmbed` lies in the Bondarko core `w.core`. -/
theorem BondarkoWeightComplex.heartEmbed_mem_core (wt : BondarkoWeightComplex H w) (X : H) :
    w.core (wt.heartEmbed.obj X) := by
  rw [← wt.essImage_eq_core]
  exact wt.heartEmbed.obj_mem_essImage X

/-- Equivalence of categories `H ≌ w.core.FullSubcategory` induced by `wt.heartEmbed`. -/
@[expose]
noncomputable def BondarkoWeightComplex.heartEquivCore (wt : BondarkoWeightComplex H w) :
    H ≌ w.core.FullSubcategory :=
  let F : H ⥤ w.core.FullSubcategory :=
    w.core.lift wt.heartEmbed wt.heartEmbed_mem_core
  have hFF : F.FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (F := F) (G := w.core.ι)
      (Functor.FullyFaithful.ofFullyFaithful wt.heartEmbed)
  let _ : F.Full := hFF.full
  let _ : F.Faithful := hFF.faithful
  have hES : F.EssSurj :=
    { mem_essImage := fun Y ↦ by
        have hY : wt.heartEmbed.essImage Y.obj := by
          rw [wt.essImage_eq_core]; exact Y.property
        obtain ⟨X, ⟨e⟩⟩ := hY
        exact ⟨X, ⟨w.core.fullyFaithfulι.preimageIso e⟩⟩ }
  let _ : F.IsEquivalence := { faithful := hFF.faithful, full := hFF.full, essSurj := hES }
  F.asEquivalence

@[simp]
theorem BondarkoWeightComplex.heartEquivCore_functor_obj_coe (wt : BondarkoWeightComplex H w)
    (X : H) : ((wt.heartEquivCore.functor.obj X).obj : C) = wt.heartEmbed.obj X := rfl

section K0Maps

variable [EssentiallySmall.{w} H] [EssentiallySmall.{w} C]

/-- Inclusion homomorphism `K_0^⊕(H) →+ K_0^△(C)` sending `[X] ↦ [wt.heartEmbed.obj X]`. -/
@[expose]
noncomputable def BondarkoWeightComplex.toTriangulatedK0 (wt : BondarkoWeightComplex H w) :
    SplitK0 H →+ TriangulatedK0 C :=
  (TriangulatedK0.fromSplit C).comp (SplitK0.map wt.heartEmbed)

@[simp]
theorem BondarkoWeightComplex.toTriangulatedK0_of (wt : BondarkoWeightComplex H w) (X : H) :
    wt.toTriangulatedK0 (SplitK0.of X) = TriangulatedK0.of (wt.heartEmbed.obj X) := by
  simp [BondarkoWeightComplex.toTriangulatedK0]

/-- Alternating weight-complex trace homomorphism `K_0^△(C) →+ K_0^⊕(H)` sending `[M]` to the
Euler characteristic of `wt.functor.obj M` in `SplitK0 H`. -/
@[expose]
noncomputable def BondarkoWeightComplex.eulerTraceK0 (wt : BondarkoWeightComplex H w) :
    TriangulatedK0 C →+ SplitK0 H :=
  (SplitK0.boundedHomotopyEquiv H).symm.toAddMonoidHom.comp (TriangulatedK0.map wt.functor)

@[simp]
theorem BondarkoWeightComplex.eulerTraceK0_of (wt : BondarkoWeightComplex H w) (M : C) :
    wt.eulerTraceK0 (TriangulatedK0.of M) =
      (SplitK0.boundedHomotopyEquiv H).symm (TriangulatedK0.of (wt.functor.obj M)) := by
  simp [BondarkoWeightComplex.eulerTraceK0]

/-- On pure weight-`0` objects `wt.heartEmbed.obj X`, the alternating weight-complex trace recovers
`SplitK0.of X`. -/
theorem BondarkoWeightComplex.eulerTraceK0_heartEmbed_obj (wt : BondarkoWeightComplex H w)
    (X : H) :
    wt.eulerTraceK0 (TriangulatedK0.of (wt.heartEmbed.obj X)) = SplitK0.of X := by
  rw [wt.eulerTraceK0_of]
  change (SplitK0.boundedHomotopyEquiv H).symm
      (TriangulatedK0.of ((wt.heartEmbed ⋙ wt.functor).obj X)) = SplitK0.of X
  rw [TriangulatedK0.of_congr (wt.coreIso.app X),
    SplitK0.boundedHomotopyEquiv_symm_of_singleFunctor_obj 0 X,
    Int.negOnePow_zero, Units.val_one, one_smul]

/-- Left-inverse identity `wt.eulerTraceK0 ∘ wt.toTriangulatedK0 = id` on `SplitK0 H`. -/
theorem BondarkoWeightComplex.eulerTraceK0_comp_toTriangulatedK0 (wt : BondarkoWeightComplex H w) :
    wt.eulerTraceK0.comp wt.toTriangulatedK0 = AddMonoidHom.id (SplitK0 H) :=
  SplitK0.hom_ext fun X ↦ by
    rw [AddMonoidHom.comp_apply, wt.toTriangulatedK0_of, wt.eulerTraceK0_heartEmbed_obj,
      AddMonoidHom.id_apply]

section BoundedK0Equiv

/-- Surjectivity of `wt.toTriangulatedK0 : SplitK0 H →+ TriangulatedK0 C` when `w` is bounded. -/
theorem BondarkoWeightComplex.toTriangulatedK0_surjective (wt : BondarkoWeightComplex H w)
    (hw : w.IsBounded) : Function.Surjective wt.toTriangulatedK0 := by
  intro y
  obtain ⟨z, rfl⟩ := bondarkoCoreToTriangulatedK0_surjective w hw y
  refine ⟨(SplitK0.mapEquiv wt.heartEquivCore).symm z, ?_⟩
  have hcomp : wt.toTriangulatedK0.comp (SplitK0.mapEquiv wt.heartEquivCore).symm.toAddMonoidHom =
      bondarkoCoreToTriangulatedK0 w := by
    refine SplitK0.hom_ext fun Y ↦ ?_
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, SplitK0.mapEquiv_symm_of,
      wt.toTriangulatedK0_of, bondarkoCoreToTriangulatedK0_of]
    have he : wt.heartEmbed.obj (wt.heartEquivCore.inverse.obj Y) ≅ Y.obj :=
      eqToIso (by simp) ≪≫ w.core.ι.mapIso (wt.heartEquivCore.counitIso.app Y) ≪≫
        eqToIso (by simp)
    exact TriangulatedK0.of_congr he
  exact DFunLike.congr_fun hcomp z

/-- **Canonical $K_0$ Euler-characteristic isomorphism** `K_0^△(C) ≃+ K_0^⊕(H)` for a bounded
weight structure `w` equipped with `wt : BondarkoWeightComplex H w`. -/
@[expose]
noncomputable def bondarkoWeightK0Equiv (wt : BondarkoWeightComplex H w) (hw : w.IsBounded) :
    TriangulatedK0 C ≃+ SplitK0 H :=
  AddMonoidHom.toAddEquiv wt.eulerTraceK0 wt.toTriangulatedK0
    (AddMonoidHom.ext fun y ↦ by
      obtain ⟨x, rfl⟩ := wt.toTriangulatedK0_surjective hw y
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      have hl := DFunLike.congr_fun wt.eulerTraceK0_comp_toTriangulatedK0 x
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hl
      rw [hl])
    wt.eulerTraceK0_comp_toTriangulatedK0

@[simp]
theorem bondarkoWeightK0Equiv_of (wt : BondarkoWeightComplex H w) (hw : w.IsBounded) (M : C) :
    bondarkoWeightK0Equiv wt hw (TriangulatedK0.of M) =
      (SplitK0.boundedHomotopyEquiv H).symm (TriangulatedK0.of (wt.functor.obj M)) :=
  wt.eulerTraceK0_of M

@[simp]
theorem bondarkoWeightK0Equiv_symm_of (wt : BondarkoWeightComplex H w) (hw : w.IsBounded) (X : H) :
    (bondarkoWeightK0Equiv wt hw).symm (SplitK0.of X) =
      TriangulatedK0.of (wt.heartEmbed.obj X) :=
  wt.toTriangulatedK0_of X

/-- Canonical $K_0$ Euler-characteristic isomorphism `K_0^△(C) ≃+ K_0^⊕(C_{w=0})` directly onto
the split Grothendieck group of `w.core.FullSubcategory`. -/
@[expose]
noncomputable def bondarkoCoreWeightK0Equiv (wt : BondarkoWeightComplex H w) (hw : w.IsBounded) :
    TriangulatedK0 C ≃+ SplitK0 w.core.FullSubcategory :=
  (bondarkoWeightK0Equiv wt hw).trans (SplitK0.mapEquiv wt.heartEquivCore)

@[simp]
theorem bondarkoCoreWeightK0Equiv_symm_of (wt : BondarkoWeightComplex H w) (hw : w.IsBounded)
    (Y : w.core.FullSubcategory) :
    (bondarkoCoreWeightK0Equiv wt hw).symm (SplitK0.of Y) = TriangulatedK0.of Y.obj := by
  simp only [bondarkoCoreWeightK0Equiv, AddEquiv.symm_trans_apply, SplitK0.mapEquiv_symm_of,
    bondarkoWeightK0Equiv_symm_of]
  have he : wt.heartEmbed.obj (wt.heartEquivCore.inverse.obj Y) ≅ Y.obj :=
    eqToIso (by simp) ≪≫ w.core.ι.mapIso (wt.heartEquivCore.counitIso.app Y) ≪≫
      eqToIso (by simp)
  exact TriangulatedK0.of_congr he

/-- **Bondarko's Bounded Weight $K_0$ Isomorphism Theorem**: for every pretriangulated category `C`
with binary biproducts endowed with a bounded weight structure `w` and weight-complex functor
`wt : BondarkoWeightComplex H w`:
1. The additive core `w.core` satisfies presilting orthogonality $\mathrm{Hom}_C(H_1, H_2[k]) = 0$
   for all $H_1, H_2 \in \mathcal{C}_{w=0}$ and $k \ge 1$;
2. `bondarkoCoreWeightK0Equiv wt hw : TriangulatedK0 C ≃+ SplitK0 w.core.FullSubcategory` is a
   canonical additive group isomorphism inverse to `bondarkoCoreToTriangulatedK0 w`; and
3. `bondarkoWeightK0Equiv wt hw : TriangulatedK0 C ≃+ SplitK0 H` sends `[M]` to the alternating
   Euler characteristic of any bounded complex `K` representing `wt.functor.obj M`. -/
theorem bondarko_bounded_weight_k0_isomorphism (wt : BondarkoWeightComplex H w)
    (hw : w.IsBounded) :
    (∀ ⦃H₁ H₂ : C⦄, w.core H₁ → w.core H₂ → ∀ ⦃k : ℕ⦄, 1 ≤ k →
      ∀ f : H₁ ⟶ H₂⟦(k : ℤ)⟧, f = 0) ∧
    (∀ Y : w.core.FullSubcategory,
      (bondarkoCoreWeightK0Equiv wt hw).symm (SplitK0.of Y) =
        bondarkoCoreToTriangulatedK0 w (SplitK0.of Y)) ∧
    (∀ (M : C) (K : CochainComplex.Bounded H) (s : Finset ℤ),
      (∀ n ∉ s, IsZero (K.obj.X n)) →
      Nonempty (wt.functor.obj M ≅ (HomotopyCategory.Bounded.quotient H).obj K) →
      bondarkoWeightK0Equiv wt hw (TriangulatedK0.of M) = SplitK0.eulerChar K.obj s) := by
  refine ⟨fun H₁ H₂ h₁ h₂ k hk f ↦ w.hom_eq_zero_of_core_shift h₁ h₂ hk f,
    fun Y ↦ (bondarkoCoreWeightK0Equiv_symm_of wt hw Y).trans
      (bondarkoCoreToTriangulatedK0_of w Y).symm,
    fun M K s hs ⟨e⟩ ↦ ?_⟩
  rw [bondarkoWeightK0Equiv_of, TriangulatedK0.of_congr e,
    SplitK0.boundedHomotopyEquiv_symm_of_quotient_obj K hs]

end BoundedK0Equiv

end K0Maps

end WeightComplexAPI

/-- **Concrete `[Nontrivial]` witness on `FGModuleCat.{0} ℚ`**: on `standardWeightStructure
(FGModuleCat.{0} ℚ)`, `bondarkoWeightK0Equiv` composed with `SplitK0.finrankEquiv ℚ` sends the
nonzero core object `fgModuleCatRatSingleObj` to `1 : ℤ` and its shift `fgModuleCatRatSingleObj⟦1⟧`
to `-1 : ℤ`. -/
private theorem bondarkoStandardRatK0_witness :
    let wt := bondarkoWeightComplexStandard (FGModuleCat.{0} ℚ)
    let hw := standardWeightStructure_isBounded (FGModuleCat.{0} ℚ)
    let χ := (bondarkoWeightK0Equiv wt hw).trans (SplitK0.finrankEquiv.{0, 0} ℚ)
    χ (TriangulatedK0.of.{0} fgModuleCatRatSingleObj) = 1 ∧
    χ (TriangulatedK0.of.{0} (fgModuleCatRatSingleObj⟦(1 : ℤ)⟧)) = -1 := by
  dsimp
  have h1 : SplitK0.finrankEquiv.{0, 0} ℚ
      (bondarkoWeightK0Equiv (bondarkoWeightComplexStandard (FGModuleCat.{0} ℚ))
        (standardWeightStructure_isBounded (FGModuleCat.{0} ℚ))
        (TriangulatedK0.of.{0} fgModuleCatRatSingleObj)) = 1 := by
    rw [fgModuleCatRatSingleObj_def, bondarkoWeightK0Equiv_of]
    simp [Module.finrank_self]
  refine ⟨h1, ?_⟩
  rw [TriangulatedK0.of_shift_one.{0}, map_neg, map_neg, h1]

end WeightComplexAndK0

/-! ### 4. Concrete Kummer--Lefschetz Rank-$2$ Nori Period Matrix Witness $(2\pi i, \log 2)$ -/

section KummerPeriodWitness

/-- Concrete complex Lefschetz period $2\pi i = \oint_{|z|=1} \frac{dz}{z} \in \mathbb{C}^\times$
of $\mathrm{H}^1(\mathbb{G}_m) = \mathbb{Q}(-1)$. -/
@[expose]
noncomputable def noriLefschetzPeriod : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I

theorem noriLefschetzPeriod_def :
    noriLefschetzPeriod = 2 * (Real.pi : ℂ) * Complex.I := rfl

/-- Complex conjugation negates the purely imaginary Lefschetz period $2\pi i$. -/
theorem conj_noriLefschetzPeriod :
    starRingEnd ℂ noriLefschetzPeriod = -noriLefschetzPeriod := by
  simp [noriLefschetzPeriod, map_ofNat]

/-- The complex Lefschetz period $2\pi i$ is nonzero. -/
theorem noriLefschetzPeriod_ne_zero : noriLefschetzPeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private theorem noriKummerLogTwo_pos : 0 < Real.log 2 :=
  Real.log_pos one_lt_two

private theorem noriKummerLogTwo_ne_zero : (Real.log 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr noriKummerLogTwo_pos.ne'

/-- Explicit $2 \times 2$ Betti--de Rham period matrix
$\begin{pmatrix} 1 & 0 \\ \log 2 & 2\pi i \end{pmatrix}$ of the rank-$2$ Kummer Nori motive
$K_2 = \mathrm{H}^1(\mathbb{G}_{m,\mathbb{Q}}, \{1, 2\})$. -/
@[expose]
noncomputable def noriKummerPeriodMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; (Real.log 2 : ℂ), noriLefschetzPeriod]

@[simp] theorem noriKummerPeriodMatrix_00 : noriKummerPeriodMatrix 0 0 = 1 := rfl
@[simp] theorem noriKummerPeriodMatrix_01 : noriKummerPeriodMatrix 0 1 = 0 := rfl
@[simp] theorem noriKummerPeriodMatrix_10 : noriKummerPeriodMatrix 1 0 = (Real.log 2 : ℂ) := rfl
@[simp]
theorem noriKummerPeriodMatrix_11 : noriKummerPeriodMatrix 1 1 = noriLefschetzPeriod := rfl

/-- The determinant of `noriKummerPeriodMatrix` equals $2\pi i \ne 0$. -/
@[simp]
theorem det_noriKummerPeriodMatrix :
    noriKummerPeriodMatrix.det = noriLefschetzPeriod := by
  rw [noriKummerPeriodMatrix, Matrix.det_fin_two_of]
  ring

/-- `noriKummerPeriodMatrix` is invertible (`IsUnit`) in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_noriKummerPeriodMatrix : IsUnit noriKummerPeriodMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, det_noriKummerPeriodMatrix]
  exact noriLefschetzPeriod_ne_zero.isUnit

/-- `noriKummerPeriodMatrix` as an element of $\mathrm{GL}_2(\mathbb{C})$. -/
@[expose]
noncomputable def noriKummerPeriodGL : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mk'' noriKummerPeriodMatrix
    (det_noriKummerPeriodMatrix.symm ▸ noriLefschetzPeriod_ne_zero.isUnit)

@[simp]
theorem coe_noriKummerPeriodGL :
    (noriKummerPeriodGL : Matrix (Fin 2) (Fin 2) ℂ) = noriKummerPeriodMatrix := rfl

/-- The $2$-dimensional Kummer motivic Galois subgroup
$\mathbb{G}_a(R) \rtimes \mathbb{G}_m(R) = \left\{ \begin{pmatrix} 1 & 0 \\ u & \lambda
\end{pmatrix} \in \mathrm{GL}_2(R) \right\}$ stabilizing the unit subobject $\mathbb{Q}(0)$. -/
@[expose]
def NoriKummerBorelGroup (R : Type*) [CommRing R] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) R) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 ∧
    (g : Matrix (Fin 2) (Fin 2) R) 0 1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by
    have hmul : (a⁻¹ * a : Matrix.GeneralLinearGroup (Fin 2) R) = 1 := inv_mul_cancel a
    have h01 : ((a⁻¹ * a : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by rw [hmul]; rfl
    have h00 : ((a⁻¹ * a : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) 0 0 = 1 := by rw [hmul]; rfl
    have hdet : IsUnit ((a : Matrix (Fin 2) (Fin 2) R) 1 1) := by
      have hu : IsUnit (a : Matrix (Fin 2) (Fin 2) R).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp a.isUnit
      have hd : (a : Matrix (Fin 2) (Fin 2) R).det = (a : Matrix (Fin 2) (Fin 2) R) 1 1 := by
        rw [Matrix.det_fin_two, ha.1, ha.2]; ring
      rwa [hd] at hu
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2,
      mul_one, mul_zero] at h00 h01
    have hinv01 : (↑a⁻¹ : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by
      rcases hdet with ⟨u, hu⟩
      rw [← hu] at h01
      have h01' := congrArg (· * (↑u⁻¹ : R)) h01
      simpa [mul_assoc] using h01'
    rw [hinv01, zero_mul, add_zero] at h00
    exact ⟨h00, hinv01⟩

/-- Explicit parametrization of `NoriKummerBorelGroup R` by $(u, \lambda) \in R \times R^\times$. -/
@[expose]
def noriKummerBorelEntry (R : Type*) [CommRing R] (u : R) (lam : Rˣ) :
    NoriKummerBorelGroup R :=
  ⟨⟨!![1, 0; u, (lam : R)], !![1, 0; -((↑lam⁻¹ : R) * u), (↑lam⁻¹ : R)],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]⟩,
    ⟨rfl, rfl⟩⟩

@[simp]
theorem noriKummerBorelEntry_10 (R : Type*) [CommRing R] (u : R) (lam : Rˣ) :
    ((noriKummerBorelEntry R u lam : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 1 0 = u := rfl

@[simp]
theorem noriKummerBorelEntry_11 (R : Type*) [CommRing R] (u : R) (lam : Rˣ) :
    ((noriKummerBorelEntry R u lam : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) 1 1 = (lam : R) := rfl

/-- Polynomial coordinate evaluation `ℚ[X₀, X₁] →ₐ[ℚ] ℂ` sending `(X₀, X₁)` to
`(Real.log 2, 2πi)`. -/
@[expose]
noncomputable def noriKummerCoordEval : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ :=
  MvPolynomial.aeval ![(Real.log 2 : ℂ), noriLefschetzPeriod]

/-- **Non-Degenerate Kummer--Lefschetz Period Matrix (`noriKummerPeriodMatrix_nondegenerate`)**:
1. `noriKummerPeriodMatrix` has determinant $2\pi i \ne 0$, nonzero extension period $\log 2 \ne 0$,
   and belongs to `NoriKummerBorelGroup ℂ`;
2. Nori's Kummer mixed-extension coalgebra `noriCoalgebra ℚ (mixedExtensionDiagram ℚ)` has
   `ℚ`-dimension `3` and its diagram endomorphism algebra is non-semisimple; and
3. The coordinate generators `![X 0, X 1]` in `MvPolynomial (Fin 2) ℚ` are algebraically
   independent over `ℚ` and evaluate under `noriKummerCoordEval` to `(Real.log 2, 2πi)`. -/
theorem noriKummerPeriodMatrix_nondegenerate :
    noriKummerPeriodMatrix.det = 2 * (Real.pi : ℂ) * Complex.I ∧
    noriKummerPeriodMatrix.det ≠ 0 ∧
    noriKummerPeriodMatrix 1 0 ≠ 0 ∧
    noriKummerPeriodGL ∈ NoriKummerBorelGroup ℂ ∧
    Module.finrank ℚ (noriCoalgebra ℚ (mixedExtensionDiagram ℚ)) = 3 ∧
    ¬ IsSemisimpleRing (diagramEndSubalgebra ℚ (mixedExtensionDiagram ℚ)) ∧
    AlgebraicIndependent ℚ (![MvPolynomial.X 0, MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 2) ℚ) ∧
    noriKummerCoordEval (MvPolynomial.X 0) = (Real.log 2 : ℂ) ∧
    noriKummerCoordEval (MvPolynomial.X 1) = 2 * (Real.pi : ℂ) * Complex.I := by
  have hfin : Module.finrank ℚ (noriCoalgebra ℚ (mixedExtensionDiagram ℚ)) = 3 := by
    have heq : Module.finrank ℚ (noriCoalgebra ℚ (mixedExtensionDiagram ℚ)) =
        Module.finrank ℚ (Module.Dual ℚ (diagramEndSubalgebra ℚ (mixedExtensionDiagram ℚ))) :=
      (WithConv.linearEquiv ℚ
        (Module.Dual ℚ (diagramEndSubalgebra ℚ (mixedExtensionDiagram ℚ)))).finrank_eq
    rw [heq, Subspace.dual_finrank_eq, finrank_mixedDiagramEnd ℚ]
  have hind : AlgebraicIndependent ℚ (![MvPolynomial.X 0, MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 2) ℚ) := by
    have hfun : (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.X := by
      ext i; fin_cases i <;> rfl
    rw [hfun]
    exact MvPolynomial.algebraicIndependent_X (Fin 2) ℚ
  exact ⟨det_noriKummerPeriodMatrix,
    det_noriKummerPeriodMatrix.symm ▸ noriLefschetzPeriod_ne_zero,
    noriKummerLogTwo_ne_zero,
    ⟨rfl, rfl⟩,
    hfin,
    not_isSemisimpleRing_mixedDiagramEnd ℚ,
    hind,
    MvPolynomial.aeval_X _ 0,
    MvPolynomial.aeval_X _ 1⟩

end KummerPeriodWitness

/-! ### 5. Published Pillar: Bondarko Chow Weight Structure -/

section PublishedPillars

open scoped PaperLib.CategoryTheory.Idempotents.Karoubi
open PaperLib.AlgebraicGeometry (ChowCorrespondenceRing ChowMotivesOf chowMotiveFunctorOf
  motiveOf tateLineBundleOf)

/-- Canonical embedding of smooth projective `k`-schemes `SmProj k` into the smooth separated
finite-type site `SmoothOver (Spec (.of k))`. -/
@[expose]
noncomputable def smProjToSmoothOver (k : Type u) [Field k] :
    SmProj k ⥤ SmoothOver (Spec (.of k)) where
  obj X := SmoothOver.mk (X.scheme ↘ Spec (.of k))
  map {X Y} f :=
    SmoothOver.homMk (X := SmoothOver.mk (X.scheme ↘ Spec (.of k)))
      (Y := SmoothOver.mk (Y.scheme ↘ Spec (.of k))) f.hom f.isOver.1
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem smProjToSmoothOver_obj (k : Type u) [Field k] (X : SmProj k) :
    (smProjToSmoothOver k).obj X = SmoothOver.mk (X.scheme ↘ Spec (.of k)) := rfl

@[simp]
theorem smProjToSmoothOver_map (k : Type u) [Field k] {X Y : SmProj k} (f : X ⟶ Y) :
    (smProjToSmoothOver k).map f =
      SmoothOver.homMk (X := SmoothOver.mk (X.scheme ↘ Spec (.of k)))
        (Y := SmoothOver.mk (Y.scheme ↘ Spec (.of k))) f.hom f.isOver.1 := rfl

private noncomputable def ratUnitsLogAddHom : Additive ℚˣ →+ ℝ where
  toFun u := Real.log |((u.toMul : ℚ) : ℝ)|
  map_zero' := by simp
  map_add' u v := by
    have hu : |((u.toMul : ℚ) : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (Rat.cast_ne_zero.mpr u.toMul.ne_zero)
    have hv : |((v.toMul : ℚ) : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr (Rat.cast_ne_zero.mpr v.toMul.ne_zero)
    change Real.log |(((u.toMul * v.toMul : ℚˣ) : ℚ) : ℝ)| = _
    rw [Units.val_mul, Rat.cast_mul, abs_mul, Real.log_mul hu hv]

/-- Nontriviality of the rationalized unit group `ℚ ⊗[ℤ] Additive ℚˣ`, witnessed by
`1 ⊗ₜ Additive.ofMul 2 ≠ 0` under standard Lean axioms. -/
theorem rat_tensor_additive_ratUnits_ne_zero :
    (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 0 := by
  let bil : ℚ →ₗ[ℤ] Additive ℚˣ →ₗ[ℤ] ℝ :=
    { toFun := fun q ↦
        ((LinearMap.mulLeft ℝ (q : ℝ)).restrictScalars ℤ).comp
          ratUnitsLogAddHom.toIntLinearMap
      map_add' := fun q₁ q₂ ↦ by
        ext u; simp [add_mul]
      map_smul' := fun n q ↦ by
        ext u; simp }
  intro h0
  have hval := congrArg (TensorProduct.lift bil) h0
  simp only [TensorProduct.lift.tmul, map_zero, bil, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.mulLeft_apply,
    AddMonoidHom.coe_toIntLinearMap, ratUnitsLogAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Rat.cast_one, one_mul, toMul_ofMul, Units.val_mk0, Rat.cast_ofNat] at hval
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  rw [h2] at hval
  exact noriKummerLogTwo_pos.ne' hval

/-- `ℚ ⊗[ℤ] Additive ℚˣ` is nontrivial under standard Lean axioms. -/
theorem nontrivial_rat_tensor_additive_ratUnits : Nontrivial (ℚ ⊗[ℤ] Additive ℚˣ) :=
  ⟨⟨(1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero), 0,
    rat_tensor_additive_ratUnits_ne_zero⟩⟩

/-- Carrier for **Bondarko's bounded Chow weight structure on Voevodsky's $\mathrm{DM}_{\mathrm{gm}}
(k, \mathbb{Q})$** parameterized over a rational Chow correspondence ring
`R : ChowCorrespondenceRing k`: equips a `ℚ`-linear triangulated category `Obj` with a bounded
weight structure `weight` whose heart is `ChowMotivesOf R` via `weightComplex`, together with a
contravariant cohomological geometric motive functor on smooth separated finite-type `k`-schemes
`SmoothOver (Spec (.of k))` satisfying smooth-projective compatibility, $\mathbb{A}^1$-homotopy
invariance, Nisnevich excision distinguished triangles, the Gysin localization triangle for
$\mathbb{G}_m \hookrightarrow \mathbb{A}^1_k$, and Voevodsky's motivic
$\mathrm{Ext}^1(\mathbb{Q}(0), \mathbb{Q}(1)) \cong k^\times \otimes_{\mathbb{Z}} \mathbb{Q}$
identification (ruling out the degenerate pure homotopy model $K^b(\mathrm{Chow}(k, \mathbb{Q}))$).
-/
structure BondarkoChowMotivesOf (k : Type u) [Field k] (R : ChowCorrespondenceRing k) where
  /-- Ambient triangulated category $\mathrm{DM}_{\mathrm{gm}}(k, \mathbb{Q})$. -/
  Obj : Type u
  [instCategory : Category.{u} Obj]
  [instPreadditive : Preadditive Obj]
  [instLinear : Linear ℚ Obj]
  [instHasZeroObject : HasZeroObject Obj]
  [instHasBinaryBiproducts : HasBinaryBiproducts Obj]
  [instHasShift : HasShift Obj ℤ]
  [instShiftAdditive : ∀ n : ℤ, (shiftFunctor Obj n).Additive]
  [instPretriangulated : Pretriangulated Obj]
  [instIsTriangulated : CategoryTheory.IsTriangulated Obj]
  [instEssentiallySmall : EssentiallySmall.{u} Obj]
  /-- Essential smallness of the pure Chow heart `ChowMotivesOf R`. -/
  essentiallySmallChow : EssentiallySmall.{u} (ChowMotivesOf R)
  /-- Bondarko's Chow weight structure on `Obj`. -/
  weight : WeightStructure Obj
  /-- Boundedness of the Chow weight structure on geometric mixed motives. -/
  isBounded : weight.IsBounded
  /-- Weight-complex functor and fully faithful heart embedding `ChowMotivesOf R ⥤ Obj`. -/
  weightComplex : BondarkoWeightComplex (ChowMotivesOf R) weight
  [instLinearHeart : weightComplex.heartEmbed.Linear ℚ]
  /-- Contravariant cohomological geometric motive functor $X \mapsto M(X)^\vee$ on smooth
  separated finite-type `k`-schemes. -/
  cohomMotive : (SmoothOver (Spec (.of k)))ᵒᵖ ⥤ Obj
  /-- Natural compatibility identifying `cohomMotive` on smooth projective `k`-schemes with the
  pure Chow motive embedding `chowMotiveFunctorOf R ⋙ weightComplex.heartEmbed`. -/
  cohomMotiveSmProjIso :
    (smProjToSmoothOver k).op ⋙ cohomMotive ≅
      chowMotiveFunctorOf R ⋙ weightComplex.heartEmbed
  /-- $\mathbb{A}^1$-homotopy invariance of `cohomMotive`: for every smooth `k`-scheme `X`,
  pullback along `X ×_k 𝔸¹_k ⟶ X` is an isomorphism in `Obj`. -/
  isIso_cohomMotive_affineLine_fst :
    ∀ X : SmoothOver (Spec (.of k)),
      IsIso (cohomMotive.map
        (Limits.prod.fst : X ⨯ SmoothOver.affineLine (Spec (.of k)) ⟶ X).op)
  /-- Nisnevich excision / Mayer--Vietoris distinguished triangle attached to every elementary
  distinguished square in `SmoothOver (Spec (.of k))`. -/
  nisnevich_distTriang :
    ∀ {W U V X : SmoothOver (Spec (.of k))}
      {r : W ⟶ U} {q : W ⟶ V} {j : U ⟶ X} {p : V ⟶ X},
      SmoothOver.IsElementaryDistinguishedSquare r q j p →
      ∃ δ : cohomMotive.obj (.op W) ⟶ (cohomMotive.obj (.op X))⟦(1 : ℤ)⟧,
        Triangle.mk
          (biprod.lift (cohomMotive.map j.op) (cohomMotive.map p.op))
          (biprod.desc (cohomMotive.map r.op) (-cohomMotive.map q.op))
          δ ∈ distTriang Obj
  /-- Localization / Gysin distinguished triangle for `{0} ↪ 𝔸¹_k` with open complement
  `𝔾_m = 𝔸¹_k \ {0}`. -/
  gysin_multiplicativeGroup_distTriang :
    ∃ (i : weightComplex.heartEmbed.obj ((tateLineBundleOf R).line (-1)) ⟶
          cohomMotive.obj (.op (SmoothOver.affineLine (Spec (.of k)))))
      (δ : cohomMotive.obj (.op (SmoothOver.multiplicativeGroup (Spec (.of k)))) ⟶
          (weightComplex.heartEmbed.obj ((tateLineBundleOf R).line (-1)))⟦(1 : ℤ)⟧),
      Triangle.mk i
        (cohomMotive.map (SmoothOver.multiplicativeGroupι (Spec (.of k))).op)
        δ ∈ distTriang Obj
  /-- Voevodsky's motivic $\mathrm{Ext}^1(\mathbb{Q}(0), \mathbb{Q}(1)) \cong k^\times \otimes
  \mathbb{Q}$ identification: morphisms from `ℚ(0) = heartEmbed (line 0)` to
  `ℚ(1)[1] = (heartEmbed (line 1))[-1]` are `ℚ`-linearly isomorphic to `ℚ ⊗[ℤ] Additive kˣ`. -/
  motivicExtOneUnitsEquiv :
    (weightComplex.heartEmbed.obj ((tateLineBundleOf R).line 0) ⟶
      (weightComplex.heartEmbed.obj ((tateLineBundleOf R).line 1))⟦(-1 : ℤ)⟧) ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive kˣ)
  /-- Every nonempty smooth projective `k`-scheme has nonzero geometric motive in `Obj`. -/
  not_isZero_motive : ∀ (X : SmProj k) [Nonempty X.scheme],
    ¬ IsZero (weightComplex.heartEmbed.obj (motiveOf R X))

attribute [instance] BondarkoChowMotivesOf.instCategory BondarkoChowMotivesOf.instPreadditive
  BondarkoChowMotivesOf.instLinear BondarkoChowMotivesOf.instHasZeroObject
  BondarkoChowMotivesOf.instHasBinaryBiproducts BondarkoChowMotivesOf.instHasShift
  BondarkoChowMotivesOf.instShiftAdditive BondarkoChowMotivesOf.instPretriangulated
  BondarkoChowMotivesOf.instIsTriangulated BondarkoChowMotivesOf.instEssentiallySmall
  BondarkoChowMotivesOf.instLinearHeart

/-- **Anti-degeneracy theorem (standard Lean axioms)**: for any rational Chow correspondence ring
`R : ChowCorrespondenceRing ℚ` and any `M : BondarkoChowMotivesOf ℚ R`, Bondarko's weight-complex
functor `M.weightComplex.functor : M.Obj ⥤ K^b(ChowMotivesOf R)` is **not faithful** (hence not an
equivalence onto `K^b(ChowMotivesOf R)`), because it kills the nontrivial motivic extension group
`Hom(ℚ(0), ℚ(1)[1]) ≃ₗ[ℚ] ℚ ⊗[ℤ] Additive ℚˣ`. This rules out the degenerate pure homotopy model
`K^b(Chow)`. -/
theorem bondarko_weightComplex_not_faithful_of_rat {R : ChowCorrespondenceRing ℚ}
    (M : BondarkoChowMotivesOf ℚ R) :
    ¬ M.weightComplex.functor.Faithful := by
  intro hF
  let A : ChowMotivesOf R := (tateLineBundleOf R).line 0
  let B : ChowMotivesOf R := (tateLineBundleOf R).line 1
  let f : M.weightComplex.heartEmbed.obj A ⟶ (M.weightComplex.heartEmbed.obj B)⟦(-1 : ℤ)⟧ :=
    M.motivicExtOneUnitsEquiv.symm
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (Units.mk0 (2 : ℚ) two_ne_zero))
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 := congrArg M.motivicExtOneUnitsEquiv h0
    simp only [f, LinearEquiv.apply_symm_apply, map_zero] at h1
    exact rat_tensor_additive_ratUnits_ne_zero h1
  let eA : M.weightComplex.functor.obj (M.weightComplex.heartEmbed.obj A) ≅
      (HomotopyCategory.Bounded.singleFunctor (ChowMotivesOf R) 0).obj A :=
    M.weightComplex.coreIso.app A
  let eB : M.weightComplex.functor.obj ((M.weightComplex.heartEmbed.obj B)⟦(-1 : ℤ)⟧) ≅
      ((HomotopyCategory.Bounded.singleFunctor (ChowMotivesOf R) 0).obj B)⟦(-1 : ℤ)⟧ :=
    (M.weightComplex.functor.commShiftIso (-1 : ℤ)).app (M.weightComplex.heartEmbed.obj B) ≪≫
      (shiftFunctor (HomotopyCategory.Bounded (ChowMotivesOf R)) (-1 : ℤ)).mapIso
        (M.weightComplex.coreIso.app B)
  have hmap_conj : eA.inv ≫ M.weightComplex.functor.map f ≫ eB.hom = 0 :=
    bondarkoSingleFunctor_hom_shift_eq_zero A B (by decide : (-1 : ℤ) ≠ 0) _
  have hmap0 : M.weightComplex.functor.map f = 0 := by
    have h1 := congrArg (fun g ↦ eA.hom ≫ g ≫ eB.inv) hmap_conj
    simpa [Category.assoc] using h1
  exact hf_ne (M.weightComplex.functor.map_injective
    (hmap0.trans (M.weightComplex.functor.map_zero _ _).symm))

/-- Canonical **Bondarko Chow motive carrier** over a field `k`, parameterized directly over
`PaperLib.AlgebraicGeometry.fultonCorrespondenceRing k` from `ChowPillars` so its weight-`0` heart
is canonically `PaperLib.AlgebraicGeometry.ChowMotives k`. -/
@[megatheorem_corollary]
noncomputable abbrev BondarkoChowMotives (k : Type u) [Field k] :=
  BondarkoChowMotivesOf k (PaperLib.AlgebraicGeometry.fultonCorrespondenceRing k)

/-- **Bondarko's Chow Weight Structure Theorem on $\mathrm{DM}_{\mathrm{gm}}(k, \mathbb{Q})$**:
for every characteristic-zero field `k`, Voevodsky's triangulated category of geometric mixed
motives carries a bounded Chow weight structure (`BondarkoChowMotives k`, uniquely determined by
its Chow core via `bondarko_bounded_weight_unique_of_core_eq`) whose weight-`0` heart embeds
Grothendieck's canonical rational Chow motives `ChowMotives k` fully and faithfully with a
triangulated weight-complex functor into $K^b(\mathrm{Chow}(k, \mathbb{Q}))$ normalized naturally
on the core, together with the contravariant cohomological geometric motive functor on
`SmoothOver (Spec (.of k))` satisfying $\mathbb{A}^1$-invariance, Nisnevich excision, the
$\mathbb{G}_m \hookrightarrow \mathbb{A}^1_k$ Gysin triangle, and Voevodsky's motivic
$\mathrm{Ext}^1(\mathbb{Q}(0), \mathbb{Q}(1)) \cong k^\times \otimes_{\mathbb{Z}} \mathbb{Q}$.

Published source: Proved by M. V. Bondarko (2010), Weight structures vs. t-structures; weight
filtrations, spectral sequences, and complexes (for motives and in general), J. K-Theory 6(3),
387-504, Theorems 3.3.1 and 6.5.3; C. Cisinski and F. Deglise (2019), Triangulated Categories of
Mixed Motives, Springer Monographs in Mathematics, Springer, Section 16.2; C. Mazza, V. Voevodsky,
and C. Weibel (2006), Lecture Notes on Motivic Cohomology, Clay Mathematics Monographs 2, AMS,
Theorems 4.1, 14.28, and 15.15.
Justification: Constructing Voevodsky's $\mathbb{A}^1$-localized Nisnevich derived category of
smooth finite correspondences $\mathrm{DM}_{\mathrm{gm}}(k, \mathbb{Q})$, proving cancellation,
Nisnevich excision, Gysin triangles, $\mathrm{H}^{1,1}(\mathrm{Spec}\,k, \mathbb{Q}) \cong
k^\times \otimes_{\mathbb{Z}} \mathbb{Q}$, and Chow Hom-duality via Friedlander--Voevodsky
moving lemmas and Hironaka's resolution of singularities in characteristic zero exceeds >5,000 LOC.
-/
megatheorem bondarko_chow_weight_structure (k : Type u) [Field k] [CharZero k] :
    Nonempty (BondarkoChowMotives k)

/-- Canonical choice of `BondarkoChowMotives k` for `[Field k] [CharZero k]`. -/
@[expose, megatheorem_corollary]
noncomputable def bondarkoChowMotives (k : Type u) [Field k] [CharZero k] :
    BondarkoChowMotives k :=
  Classical.choice (bondarko_chow_weight_structure k)

/-- **Gillet--Soulé Motivic Weight $K_0$ Isomorphism**: for any characteristic-zero field `k`,
Bondarko's Chow weight-complex trace induces a canonical additive group isomorphism
$K_0^\triangle(\mathrm{DM}_{\mathrm{gm}}(k, \mathbb{Q})) \xrightarrow{\sim}
K_0^\oplus(\mathrm{Chow}(k, \mathbb{Q}))$ landing directly in
`SplitK0 (PaperLib.AlgebraicGeometry.ChowMotives k)`. -/
@[expose, megatheorem_corollary]
noncomputable def bondarkoGilletSouleMotivicK0Equiv (k : Type u) [Field k] [CharZero k] :
    let M := bondarkoChowMotives k
    let _ : EssentiallySmall.{u} (PaperLib.AlgebraicGeometry.ChowMotives k) :=
      M.essentiallySmallChow
    TriangulatedK0.{u} M.Obj ≃+ SplitK0.{u} (PaperLib.AlgebraicGeometry.ChowMotives k) :=
  let M := bondarkoChowMotives k
  let _ : EssentiallySmall.{u} (PaperLib.AlgebraicGeometry.ChowMotives k) :=
    M.essentiallySmallChow
  bondarkoWeightK0Equiv.{u} M.weightComplex M.isBounded

/-- Every smooth projective `X : SmProj k` over a characteristic-zero field `k` maps to a pure
weight-`0` object in `(bondarkoChowMotives k).weight.core`, and its Gillet--Soulé $K_0$ class
equals `SplitK0.of (PaperLib.AlgebraicGeometry.SmProj.chowMotive X)` in
`SplitK0 (PaperLib.AlgebraicGeometry.ChowMotives k)`. -/
@[megatheorem_corollary]
theorem bondarko_smProj_mem_chow_core_and_k0_eq (k : Type u) [Field k] [CharZero k]
    (X : SmProj k) :
    let M := bondarkoChowMotives k
    let _ : EssentiallySmall.{u} (PaperLib.AlgebraicGeometry.ChowMotives k) :=
      M.essentiallySmallChow
    let MX := M.weightComplex.heartEmbed.obj (PaperLib.AlgebraicGeometry.SmProj.chowMotive X)
    M.weight.core MX ∧
      bondarkoGilletSouleMotivicK0Equiv k (TriangulatedK0.of.{u} MX) =
        SplitK0.of.{u} (PaperLib.AlgebraicGeometry.SmProj.chowMotive X) := by
  let _ : EssentiallySmall.{u} (PaperLib.AlgebraicGeometry.ChowMotives k) :=
    (bondarkoChowMotives k).essentiallySmallChow
  dsimp [bondarkoGilletSouleMotivicK0Equiv, bondarkoWeightK0Equiv]
  exact ⟨(bondarkoChowMotives k).weightComplex.heartEmbed_mem_core _,
    (bondarkoChowMotives k).weightComplex.eulerTraceK0_heartEmbed_obj.{u} _⟩

/-- Over `ℚ`, the weight-complex functor of `bondarkoChowMotives ℚ` is not faithful (distinguishing
$\mathrm{DM}_{\mathrm{gm}}(\mathbb{Q}, \mathbb{Q})$ strictly from $K^b(\mathrm{Chow}(\mathbb{Q},
\mathbb{Q}))$). -/
@[megatheorem_corollary]
theorem bondarko_chow_weightComplex_not_faithful_rat :
    ¬ (bondarkoChowMotives ℚ).weightComplex.functor.Faithful :=
  bondarko_weightComplex_not_faithful_of_rat (bondarkoChowMotives ℚ)

/-! ### 6. Simultaneous `0`-Axiom Non-Vacuity Witness for Megatheorem Hypotheses -/

/-- **Simultaneous `0`-axiom hypothesis witness for `bondarko_chow_weight_structure`**:
instantiates `k = ℚ` (`Field ℚ`, `CharZero ℚ`) together with the concrete bounded weight-complex
model `bondarkoWeightComplexStandard (FGModuleCat.{0} ℚ)` on a nontrivial triangulated category
and nontriviality of `ℚ ⊗[ℤ] Additive ℚˣ`. -/
private theorem bondarko_chow_weight_hypotheses_witness :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k),
      Nontrivial (HomotopyCategory.Bounded (FGModuleCat.{0} k)) ∧
      (standardWeightStructure (FGModuleCat.{0} k)).IsBounded ∧
      Nonempty (BondarkoWeightComplex (FGModuleCat.{0} k)
        (standardWeightStructure (FGModuleCat.{0} k))) ∧
      Nontrivial (ℚ ⊗[ℤ] Additive kˣ) :=
  ⟨ℚ, inferInstance, inferInstance,
    instNontrivialHomotopyCategoryBoundedFGModuleCatRat,
    standardWeightStructure_isBounded (FGModuleCat.{0} ℚ),
    ⟨bondarkoWeightComplexStandard (FGModuleCat.{0} ℚ)⟩,
    nontrivial_rat_tensor_additive_ratUnits⟩

end PublishedPillars

end PaperLib.AlgebraicGeometry.Cohomology
