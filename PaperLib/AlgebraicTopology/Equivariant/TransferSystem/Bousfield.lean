module

public import PaperLib.AlgebraicTopology.Equivariant.TransferSystem.ModelStructure

import PaperLib.AlgebraicTopology.ModelCategory.Basic.Saturation

/-!
# Left and Right Bousfield Localizations and the Golden Arrows Theorem on Finite Lattices

This module develops the general theory of left and right Bousfield localizations
(`PaperLib.HomotopicalAlgebra.leftLocalization` and
`PaperLib.HomotopicalAlgebra.rightLocalization`) on finite bounded lattices
(`[Lattice L] [BoundedOrder L] [Finite L]`):

1. **Wide decomposable closures and cotransfer trivial cofibrations**:
   - `PaperLib.CategoryTheory.MorphismProperty.wideDecomposableClosure` with its Galois adjunction
     `wideDecomposableClosure_le_iff`, idempotence, and monotonicity, together with bundled
     `PaperLib.HomotopicalAlgebra.ModelCategory.trivialCofibrationCotransfer`.
2. **Fibration- and cofibration-filtered iterative closures, existence, and universal properties**:
   - Iterative sequences `rightLocalizationIterAF`, `rightLocalizationIterW`,
     `leftLocalizationIterAC`, and `leftLocalizationIterW`, finite stabilization, unconditional
     closed model structures `rightLocalization` and `leftLocalization`, uniqueness, Quillen
     universal properties on finite lattices, and preservation under left and right Quillen
     functors to preorder model categories.
3. **Union and short-arrow decompositions and Bousfield reachability**:
   - Decomposition of localizations at unions (`leftLocalization_sup`, `rightLocalization_sup`) and
     composites (`leftLocalization_comp`, `rightLocalization_comp`), together with the equivalence
     between Bousfield reachability from `ModelCategory.discrete L` via arbitrary morphism sets,
     single morphisms, and single short arrows (`IsBousfieldReachable`,
     `IsBousfieldReachableSingle`, `IsBousfieldReachableShort`,
     `isBousfieldReachable_iff_short`).
4. **The Carnero Bravo–Goyal–Martínez Alberga–Ng–Roitzheim–Tolosa Golden Arrows theorem**:
   - Maximal source and target sets `goldenTargetSet` and `goldenSourceSet`, the Golden Arrows
     morphism property `goldenArrows`, and the exact formula
     `trivialFibrationTransfer_eq_transferClosure_sup_goldenArrows`
     (`rightLocalization_trivialFibrationTransfer`).

## Main definitions

- `PaperLib.CategoryTheory.MorphismProperty.wideDecomposableClosure`: smallest wide decomposable
  morphism property containing a given class `S`.
- `PaperLib.HomotopicalAlgebra.ModelCategory.trivialCofibrationCotransfer`: bundled cotransfer
  subcategory of trivial cofibrations of a model category.
- `PaperLib.HomotopicalAlgebra.rightLocalizationIterAF`,
  `PaperLib.HomotopicalAlgebra.rightLocalizationIterW`,
  `PaperLib.HomotopicalAlgebra.leftLocalizationIterAC`,
  `PaperLib.HomotopicalAlgebra.leftLocalizationIterW`: iterative closures for Bousfield
  localizations on a finite bounded lattice.
- `PaperLib.HomotopicalAlgebra.rightLocalization`,
  `PaperLib.HomotopicalAlgebra.leftLocalization`: unconditional right and left Bousfield
  localizations on a finite bounded lattice.
- `PaperLib.HomotopicalAlgebra.IsBousfieldReachable`,
  `PaperLib.HomotopicalAlgebra.IsBousfieldReachableSingle`,
  `PaperLib.HomotopicalAlgebra.IsBousfieldReachableShort`: Bousfield reachability predicates.
- `PaperLib.HomotopicalAlgebra.goldenTargetSet`, `PaperLib.HomotopicalAlgebra.goldenSourceSet`,
  `PaperLib.HomotopicalAlgebra.goldenArrows`: maximal source/target sets and Golden Arrows.

## Main results

- `PaperLib.CategoryTheory.MorphismProperty.wideDecomposableClosure_le_iff`,
  `PaperLib.CategoryTheory.MorphismProperty.wideDecomposableClosure_mono`,
  `PaperLib.CategoryTheory.MorphismProperty.wideDecomposableClosure_eq_self`.
- `PaperLib.HomotopicalAlgebra.exists_rightLocalizationIter_stabilizes`,
  `PaperLib.HomotopicalAlgebra.exists_leftLocalizationIter_stabilizes`,
  `PaperLib.HomotopicalAlgebra.rightLocalization_weakEquivalences_le`,
  `PaperLib.HomotopicalAlgebra.rightLocalization_eq_of_universal`,
  `PaperLib.HomotopicalAlgebra.leftLocalization_weakEquivalences_le`,
  `PaperLib.HomotopicalAlgebra.leftLocalization_eq_of_universal`,
  `PaperLib.HomotopicalAlgebra.isLeftQuillen_leftLocalization_of_preorder`,
  `PaperLib.HomotopicalAlgebra.isRightQuillen_rightLocalization_of_preorder`.
- `PaperLib.HomotopicalAlgebra.leftLocalization_sup`,
  `PaperLib.HomotopicalAlgebra.rightLocalization_sup`,
  `PaperLib.HomotopicalAlgebra.leftLocalization_comp`,
  `PaperLib.HomotopicalAlgebra.rightLocalization_comp`,
  `PaperLib.HomotopicalAlgebra.isBousfieldReachable_iff_short`.
- `PaperLib.HomotopicalAlgebra.goldenArrows_le_trivialFibrations`,
  `PaperLib.HomotopicalAlgebra.trivialFibrationTransfer_eq_transferClosure_sup_goldenArrows`,
  `PaperLib.HomotopicalAlgebra.rightLocalization_trivialFibrationTransfer`.

## References

- D. G. Quillen, *Homotopical Algebra*, Lecture Notes in Mathematics 43, Springer-Verlag, 1967.
  DOI: `10.1007/bfb0097438`.
- P. S. Hirschhorn, *Model Categories and Their Localizations*, Mathematical Surveys and
  Monographs 99, American Mathematical Society, 2003. DOI: `10.1090/surv/099`.
- C. Barwick, *On left and right model categories and left and right Bousfield localizations*,
  Homology, Homotopy and Applications 12(2) (2010), 245–320. DOI: `10.4310/hha.2010.v12.n2.a9`.
- S. Balchin, K. Ormsby, A. M. Osorno, and C. Roitzheim, *Model structures on finite total
  orders*, Mathematische Zeitschrift 304 (2023), art. 40. DOI: `10.1007/s00209-023-03287-6`.
-/

public section

universe v v₁ u u₁

/-! ### Part 1: Wide Decomposable Closures -/

namespace PaperLib.CategoryTheory.MorphismProperty

open _root_.CategoryTheory _root_.CategoryTheory.MorphismProperty
open PaperLib.CategoryTheory
open scoped PaperLib.CategoryTheory.TransferSystem PaperLib.HomotopicalAlgebra.LatticeModelCategory

section WideDecomposableClosure

variable {C : Type u} [Category.{v} C]

/-- The smallest wide (multiplicative) and decomposable morphism property on `C` containing `S`. -/
def wideDecomposableClosure (S : MorphismProperty C) : MorphismProperty C :=
  ⨅ (W : MorphismProperty C) (_ : S ≤ W) (_ : W.IsMultiplicative) (_ : IsDecomposable W), W

lemma wideDecomposableClosure_def (S : MorphismProperty C) :
    wideDecomposableClosure S =
      ⨅ (W : MorphismProperty C) (_ : S ≤ W) (_ : W.IsMultiplicative) (_ : IsDecomposable W), W :=
  by rfl

/-- Every generating morphism property `S` is contained in `wideDecomposableClosure S`. -/
theorem le_wideDecomposableClosure (S : MorphismProperty C) : S ≤ wideDecomposableClosure S :=
  le_iInf₂ fun _ hW ↦ le_iInf₂ fun _ _ ↦ hW

/-- Universal property (Galois adjunction) of `wideDecomposableClosure`. -/
@[simp, grind =]
theorem wideDecomposableClosure_le_iff (S W : MorphismProperty C)
    [W.IsMultiplicative] [IsDecomposable W] :
    wideDecomposableClosure S ≤ W ↔ S ≤ W :=
  ⟨fun h ↦ (le_wideDecomposableClosure S).trans h,
    fun h ↦ iInf₂_le_of_le W h
      (iInf_le_of_le (inferInstance : W.IsMultiplicative)
        (iInf_le _ (inferInstance : IsDecomposable W)))⟩

private lemma mem_wideDecomposableClosure_iff {S : MorphismProperty C} {x y : C} (f : x ⟶ y) :
    wideDecomposableClosure S f ↔
      ∀ (W : MorphismProperty C), S ≤ W → W.IsMultiplicative → IsDecomposable W → W f :=
  ⟨fun hf W hSW hmult hdec ↦
      (single_le_iff W f).mp
        (((single_le_iff (wideDecomposableClosure S) f).mpr hf).trans
          (iInf₂_le_of_le W hSW (iInf_le_of_le hmult (iInf_le _ hdec)))),
    fun h ↦ (single_le_iff (wideDecomposableClosure S) f).mp
      (le_iInf fun W ↦ le_iInf fun hSW ↦ le_iInf fun hmult ↦ le_iInf fun hdec ↦
        (single_le_iff W f).mpr (h W hSW hmult hdec))⟩

/-- `wideDecomposableClosure S` is wide (contains identities and is closed under composition). -/
instance instIsMultiplicativeWideDecomposableClosure (S : MorphismProperty C) :
    (wideDecomposableClosure S).IsMultiplicative where
  id_mem x := (mem_wideDecomposableClosure_iff (𝟙 x)).mpr fun _ _ hmult _ ↦ hmult.id_mem x
  comp_mem f g hf hg := (mem_wideDecomposableClosure_iff (f ≫ g)).mpr fun W hSW hmult hdec ↦
    hmult.comp_mem f g ((mem_wideDecomposableClosure_iff f).mp hf W hSW hmult hdec)
      ((mem_wideDecomposableClosure_iff g).mp hg W hSW hmult hdec)

/-- `wideDecomposableClosure S` is decomposable under composition. -/
instance instIsDecomposableWideDecomposableClosure (S : MorphismProperty C) :
    IsDecomposable (wideDecomposableClosure S) where
  of_comp f g hfg :=
    ⟨(mem_wideDecomposableClosure_iff f).mpr fun W hSW hmult hdec ↦
      (hdec.of_comp f g ((mem_wideDecomposableClosure_iff (f ≫ g)).mp hfg W hSW hmult hdec)).1,
     (mem_wideDecomposableClosure_iff g).mpr fun W hSW hmult hdec ↦
      (hdec.of_comp f g ((mem_wideDecomposableClosure_iff (f ≫ g)).mp hfg W hSW hmult hdec)).2⟩

/-- Monotonicity of `wideDecomposableClosure`. -/
theorem wideDecomposableClosure_mono : Monotone (wideDecomposableClosure (C := C)) :=
  fun _ _ h ↦ (wideDecomposableClosure_le_iff _ _).mpr (h.trans (le_wideDecomposableClosure _))

/-- Idempotence of `wideDecomposableClosure` on wide decomposable properties. -/
@[simp, grind =]
theorem wideDecomposableClosure_eq_self (W : MorphismProperty C)
    [W.IsMultiplicative] [IsDecomposable W] :
    wideDecomposableClosure W = W :=
  le_antisymm ((wideDecomposableClosure_le_iff W W).mpr le_rfl) (le_wideDecomposableClosure W)

end WideDecomposableClosure

end PaperLib.CategoryTheory.MorphismProperty

/-! ### Part 2: Iterative Closures and Bousfield Localizations on Finite Bounded Lattices -/

namespace PaperLib.HomotopicalAlgebra

open _root_.HomotopicalAlgebra _root_.CategoryTheory Category Limits MorphismProperty
open PaperLib.CategoryTheory PaperLib.CategoryTheory.MorphismProperty PaperLib.HomotopicalAlgebra

section CotransferDef

variable {C : Type u} [Category.{v} C]

/-- Bundled cotransfer subcategory of trivial cofibrations associated to `M : ModelCategory C`. -/
def ModelCategory.trivialCofibrationCotransfer (M : ModelCategory C) :
    CotransferSubcategory C where
  toMorphismProperty :=
    @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences
  isMultiplicative' :=
    @IsCotransfer.isMultiplicative _ _ _ (@instIsCotransferTrivialCofibrations C _ M)
  isStableUnderCobaseChange' :=
    @IsCotransfer.isStableUnderCobaseChange _ _ _ (@instIsCotransferTrivialCofibrations C _ M)

lemma ModelCategory.trivialCofibrationCotransfer_def (M : ModelCategory C) :
    (ModelCategory.trivialCofibrationCotransfer M).toMorphismProperty =
      @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences := by rfl

@[simp, grind =]
lemma ModelCategory.trivialCofibrationCotransfer_toMorphismProperty (M : ModelCategory C) :
    (ModelCategory.trivialCofibrationCotransfer M).toMorphismProperty =
      @trivialCofibrations C _ M.categoryWithCofibrations M.categoryWithWeakEquivalences := by rfl

end CotransferDef

section FiniteBoundedLatticeBousfield

variable {L : Type u} [Lattice L] [Finite L]

/-- Fibration-filtered iterative sequence of acyclic-fibration transfer subcategories and weak
equivalence morphism properties used to construct `rightLocalization M S`. -/
@[expose]
def rightLocalizationIter (M : ModelCategory L) (S : MorphismProperty L) :
    ℕ → TransferSubcategory L × MorphismProperty L
  | 0 =>
    (ModelCategory.trivialFibrationTransfer M,
      wideDecomposableClosure (@weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S))
  | n + 1 =>
    let prev := rightLocalizationIter M S n
    let afNext :=
      prev.1 ⊔ transferClosure (prev.2 ⊓ @fibrations L _ M.categoryWithFibrations)
    let wNext :=
      wideDecomposableClosure (prev.2 ⊔
        ((@trivialCofibrations L _ M.categoryWithCofibrations M.categoryWithWeakEquivalences).comp
          afNext.toMorphismProperty))
    (afNext, wNext)

/-- Stage-`n` transfer subcategory in `rightLocalization M S`. -/
@[expose]
def rightLocalizationIterAF (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    TransferSubcategory L := (rightLocalizationIter M S n).1

/-- Stage-`n` morphism property in `rightLocalization M S`. -/
@[expose]
def rightLocalizationIterW (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    MorphismProperty L := (rightLocalizationIter M S n).2

/-- Cofibration-filtered iterative sequence of acyclic-cofibration cotransfer subcategories and
weak equivalence morphism properties used to construct `leftLocalization M S`. -/
@[expose]
def leftLocalizationIter (M : ModelCategory L) (S : MorphismProperty L) :
    ℕ → CotransferSubcategory L × MorphismProperty L
  | 0 =>
    (ModelCategory.trivialCofibrationCotransfer M,
      wideDecomposableClosure (@weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S))
  | n + 1 =>
    let prev := leftLocalizationIter M S n
    let acNext :=
      prev.1 ⊔ cotransferClosure (prev.2 ⊓ @cofibrations L _ M.categoryWithCofibrations)
    let wNext :=
      wideDecomposableClosure (prev.2 ⊔
        (acNext.toMorphismProperty.comp
          (@trivialFibrations L _ M.categoryWithFibrations
            M.categoryWithWeakEquivalences)))
    (acNext, wNext)

/-- Stage-`n` cotransfer subcategory in `leftLocalization M S`. -/
@[expose]
def leftLocalizationIterAC (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    CotransferSubcategory L := (leftLocalizationIter M S n).1

/-- Stage-`n` morphism property in `leftLocalization M S`. -/
@[expose]
def leftLocalizationIterW (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    MorphismProperty L := (leftLocalizationIter M S n).2

omit [Finite L] in
private lemma rightLocalizationIter_mono (M : ModelCategory L) (S : MorphismProperty L) :
    Monotone (rightLocalizationIter M S) :=
  monotone_nat_of_le_succ fun _ ↦ ⟨le_sup_left, le_sup_left.trans (le_wideDecomposableClosure _)⟩

omit [Finite L] in
private lemma leftLocalizationIter_mono (M : ModelCategory L) (S : MorphismProperty L) :
    Monotone (leftLocalizationIter M S) :=
  monotone_nat_of_le_succ fun _ ↦ ⟨le_sup_left, le_sup_left.trans (le_wideDecomposableClosure _)⟩

private instance instFiniteMorphismPropertyLattice : Finite (MorphismProperty L) :=
  Finite.of_injective (fun (W : MorphismProperty L) (x y : L) (g : x ⟶ y) ↦ W g) fun _ _ h ↦
    MorphismProperty.ext _ _ fun x y g ↦ iff_of_eq (congrFun (congrFun (congrFun h x) y) g)

private lemma exists_monotone_nat_stabilizes {α : Type*} [PartialOrder α] [Finite α]
    (f : ℕ → α) (hf : Monotone f) : ∃ n : ℕ, f (n + 1) = f n := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, le_antisymm ((hf (Nat.succ_le_of_lt hlt)).trans heq.symm.le) (hf (Nat.le_succ i))⟩
  · exact ⟨j, le_antisymm ((hf (Nat.succ_le_of_lt hgt)).trans heq.le) (hf (Nat.le_succ j))⟩

lemma exists_rightLocalizationIter_stabilizes (M : ModelCategory L)
    (S : MorphismProperty L) :
    ∃ n : ℕ, rightLocalizationIter M S (n + 1) = rightLocalizationIter M S n :=
  exists_monotone_nat_stabilizes (rightLocalizationIter M S) (rightLocalizationIter_mono M S)

lemma exists_leftLocalizationIter_stabilizes (M : ModelCategory L)
    (S : MorphismProperty L) :
    ∃ n : ℕ, leftLocalizationIter M S (n + 1) = leftLocalizationIter M S n :=
  exists_monotone_nat_stabilizes (leftLocalizationIter M S) (leftLocalizationIter_mono M S)

instance instIsMultiplicativeRightLocalizationIterW
    (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    (rightLocalizationIterW M S n).IsMultiplicative := by
  cases n <;> dsimp [rightLocalizationIterW, rightLocalizationIter] <;> infer_instance

instance instIsDecomposableRightLocalizationIterW
    (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    IsDecomposable (rightLocalizationIterW M S n) := by
  cases n <;> dsimp [rightLocalizationIterW, rightLocalizationIter] <;> infer_instance

instance instIsMultiplicativeLeftLocalizationIterW
    (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    (leftLocalizationIterW M S n).IsMultiplicative := by
  cases n <;> dsimp [leftLocalizationIterW, leftLocalizationIter] <;> infer_instance

instance instIsDecomposableLeftLocalizationIterW
    (M : ModelCategory L) (S : MorphismProperty L) (n : ℕ) :
    IsDecomposable (leftLocalizationIterW M S n) := by
  cases n <;> dsimp [leftLocalizationIterW, leftLocalizationIter] <;> infer_instance

omit [Finite L] in
private lemma rightLocalizationIterAF_le_fibrations (M : ModelCategory L)
    (S : MorphismProperty L) :
    ∀ n : ℕ,
      (rightLocalizationIterAF M S n).toMorphismProperty ≤
        @fibrations L _ M.categoryWithFibrations
  | 0 => inf_le_left
  | n + 1 => by
    let _ : ModelCategory L := M
    have hfib : IsTransfer (fibrations L) := by rw [← trivialCofibrations_rlp L]; infer_instance
    let FibT : TransferSubcategory L :=
      { toMorphismProperty := fibrations L
        isMultiplicative' := hfib.isMultiplicative
        isStableUnderBaseChange' := hfib.isStableUnderBaseChange }
    change ((rightLocalizationIterAF M S n ⊔
      transferClosure (rightLocalizationIterW M S n ⊓ fibrations L)).toMorphismProperty ≤
      FibT.toMorphismProperty)
    rw [TransferSubcategory.toMorphismProperty_le_iff]
    exact sup_le (rightLocalizationIterAF_le_fibrations M S n)
      ((transferClosure_le_iff _ _).mpr inf_le_right)

omit [Finite L] in
private lemma leftLocalizationIterAC_le_cofibrations (M : ModelCategory L)
    (S : MorphismProperty L) :
    ∀ n : ℕ,
      (leftLocalizationIterAC M S n).toMorphismProperty ≤
        @cofibrations L _ M.categoryWithCofibrations
  | 0 => inf_le_left
  | n + 1 => by
    let _ : ModelCategory L := M
    have hcof : IsCotransfer (cofibrations L) := by rw [← trivialFibrations_llp L]; infer_instance
    let CofK : CotransferSubcategory L :=
      { toMorphismProperty := cofibrations L
        isMultiplicative' := hcof.isMultiplicative
        isStableUnderCobaseChange' := hcof.isStableUnderCobaseChange }
    change ((leftLocalizationIterAC M S n ⊔
      cotransferClosure (leftLocalizationIterW M S n ⊓ cofibrations L)).toMorphismProperty ≤
      CofK.toMorphismProperty)
    rw [CotransferSubcategory.toMorphismProperty_le_iff]
    exact sup_le (leftLocalizationIterAC_le_cofibrations M S n)
      ((cotransferClosure_le_iff _ _).mpr inf_le_right)

lemma rightLocalization_fixedPoint_modelData (M : ModelCategory L)
    (S : MorphismProperty L) :
    let N := @Nat.find _ (Classical.decPred _) (exists_rightLocalizationIter_stabilizes M S)
    let AF_inf := rightLocalizationIterAF M S N
    let W_inf := rightLocalizationIterW M S N
    @fibrations L _ M.categoryWithFibrations ⊓ W_inf = AF_inf.toMorphismProperty ∧
      AF_inf.toMorphismProperty.llp ⊓ W_inf =
        @trivialCofibrations L _ M.categoryWithCofibrations M.categoryWithWeakEquivalences := by
  let _ : ModelCategory L := M
  let N := @Nat.find _ (Classical.decPred _) (exists_rightLocalizationIter_stabilizes M S)
  have hfix : rightLocalizationIter M S (N + 1) = rightLocalizationIter M S N :=
    @Nat.find_spec _ (Classical.decPred _) (exists_rightLocalizationIter_stabilizes M S)
  let AF_inf := rightLocalizationIterAF M S N
  let W_inf := rightLocalizationIterW M S N
  have hAF_fix : AF_inf ⊔ transferClosure (W_inf ⊓ fibrations L) = AF_inf :=
    congrArg Prod.fst hfix
  have hW_fix :
      wideDecomposableClosure (W_inf ⊔ ((trivialCofibrations L).comp
        (AF_inf ⊔
          transferClosure (W_inf ⊓ fibrations L)).toMorphismProperty)) =
      W_inf := congrArg Prod.snd hfix
  rw [hAF_fix] at hW_fix
  have hWFib : W_inf ⊓ fibrations L ≤ AF_inf.toMorphismProperty :=
    (le_transferClosure _).trans (TransferSubcategory.toMorphismProperty_le_iff.mpr
      (sup_le_iff.mp hAF_fix.le).2)
  have hCompW : (trivialCofibrations L).comp AF_inf.toMorphismProperty ≤ W_inf :=
    le_sup_right.trans ((le_wideDecomposableClosure _).trans hW_fix.le)
  have hW0 : weakEquivalences L ⊔ S ≤ W_inf :=
    (le_wideDecomposableClosure _).trans ((rightLocalizationIter_mono M S (Nat.zero_le N)).2)
  have hWComp : W_inf = (trivialCofibrations L).comp AF_inf.toMorphismProperty := by
    refine le_antisymm (fun x y h hW ↦ ?_) hCompW
    let d := factorizationData (trivialCofibrations L) (fibrations L) h
    have hpW : W_inf d.p := of_comp_right d.i d.p (d.fac.symm ▸ hW)
    exact ⟨⟨d.Z, d.i, d.p, d.fac, d.hi, hWFib d.p ⟨hpW, d.hp⟩⟩⟩
  have hFibW : fibrations L ⊓ W_inf = AF_inf.toMorphismProperty :=
    le_antisymm (by rw [inf_comm]; exact hWFib)
      (le_inf (rightLocalizationIterAF_le_fibrations M S N) fun _ _ p hp ↦
        hCompW p ⟨_, 𝟙 _, p, Category.id_comp p,
          (IsCotransfer.isomorphisms_le (trivialCofibrations L)) _ (isomorphisms.infer_property _),
          hp⟩)
  have hAC_eq : AF_inf.toMorphismProperty.llp ⊓ W_inf = trivialCofibrations L := by
    refine le_antisymm (fun x y f ⟨hf_llp, hfW⟩ ↦ ?_)
      (le_inf (by
          rw [← fibrations_llp L]
          exact antitone_llp (rightLocalizationIterAF_le_fibrations M S N))
        (fun _ _ _ hf ↦ hW0 _ (Or.inl hf.2)))
    obtain ⟨⟨z, i, p, _, hi, hp⟩⟩ : ((trivialCofibrations L).comp AF_inf.toMorphismProperty) f :=
      hWComp ▸ hfW
    have hyz : y ≤ z := (hasLiftingProperty_iff_le f p).mp (hf_llp p hp) i.le le_rfl
    obtain rfl : y = z := le_antisymm hyz p.le
    exact Subsingleton.elim f i ▸ hi
  exact ⟨hFibW, hAC_eq⟩

lemma leftLocalization_fixedPoint_modelData (M : ModelCategory L)
    (S : MorphismProperty L) :
    let N := @Nat.find _ (Classical.decPred _) (exists_leftLocalizationIter_stabilizes M S)
    let AC_inf := leftLocalizationIterAC M S N
    let W_inf := leftLocalizationIterW M S N
    @cofibrations L _ M.categoryWithCofibrations ⊓ W_inf = AC_inf.toMorphismProperty ∧
      AC_inf.toMorphismProperty.rlp ⊓ W_inf =
        @trivialFibrations L _ M.categoryWithFibrations M.categoryWithWeakEquivalences := by
  let _ : ModelCategory L := M
  let N := @Nat.find _ (Classical.decPred _) (exists_leftLocalizationIter_stabilizes M S)
  have hfix : leftLocalizationIter M S (N + 1) = leftLocalizationIter M S N :=
    @Nat.find_spec _ (Classical.decPred _) (exists_leftLocalizationIter_stabilizes M S)
  let AC_inf := leftLocalizationIterAC M S N
  let W_inf := leftLocalizationIterW M S N
  have hAC_fix : AC_inf ⊔ cotransferClosure (W_inf ⊓ cofibrations L) = AC_inf :=
    congrArg Prod.fst hfix
  have hW_fix :
      wideDecomposableClosure (W_inf ⊔
        ((AC_inf ⊔ cotransferClosure (W_inf ⊓ cofibrations L)).toMorphismProperty.comp
          (trivialFibrations L))) =
      W_inf := congrArg Prod.snd hfix
  rw [hAC_fix] at hW_fix
  have hWCof : W_inf ⊓ cofibrations L ≤ AC_inf.toMorphismProperty :=
    (le_cotransferClosure _).trans (CotransferSubcategory.toMorphismProperty_le_iff.mpr
      (sup_le_iff.mp hAC_fix.le).2)
  have hCompW : AC_inf.toMorphismProperty.comp (trivialFibrations L) ≤ W_inf :=
    le_sup_right.trans ((le_wideDecomposableClosure _).trans hW_fix.le)
  have hW0 : weakEquivalences L ⊔ S ≤ W_inf :=
    (le_wideDecomposableClosure _).trans ((leftLocalizationIter_mono M S (Nat.zero_le N)).2)
  have hWComp : W_inf = AC_inf.toMorphismProperty.comp (trivialFibrations L) := by
    refine le_antisymm (fun x y h hW ↦ ?_) hCompW
    let d := factorizationData (cofibrations L) (trivialFibrations L) h
    have hiW : W_inf d.i := of_comp_left d.i d.p (d.fac.symm ▸ hW)
    exact ⟨⟨d.Z, d.i, d.p, d.fac, hWCof d.i ⟨hiW, d.hi⟩, d.hp⟩⟩
  have hCofW : cofibrations L ⊓ W_inf = AC_inf.toMorphismProperty :=
    le_antisymm (by rw [inf_comm]; exact hWCof)
      (le_inf (leftLocalizationIterAC_le_cofibrations M S N) fun _ _ i hi ↦
        hCompW i ⟨_, i, 𝟙 _, Category.comp_id i, hi,
          (IsTransfer.isomorphisms_le (trivialFibrations L)) _ (isomorphisms.infer_property _)⟩)
  have hAF_eq : AC_inf.toMorphismProperty.rlp ⊓ W_inf = trivialFibrations L := by
    refine le_antisymm (fun x y f ⟨hf_rlp, hfW⟩ ↦ ?_)
      (le_inf (by
          rw [← cofibrations_rlp L]
          exact antitone_rlp (leftLocalizationIterAC_le_cofibrations M S N))
        (fun _ _ _ hf ↦ hW0 _ (Or.inl hf.2)))
    obtain ⟨⟨z, i, p, _, hi, hp⟩⟩ : (AC_inf.toMorphismProperty.comp (trivialFibrations L)) f :=
      hWComp ▸ hfW
    have hzx : z ≤ x := (hasLiftingProperty_iff_le i f).mp (hf_rlp i hi) le_rfl p.le
    obtain rfl : x = z := le_antisymm i.le hzx
    exact Subsingleton.elim f p ▸ hp
  exact ⟨hCofW, hAF_eq⟩

/-- **Right Bousfield localization** `rightLocalization M S` of a closed model structure `M` on a
finite bounded lattice `L` at a morphism property `S`, preserving fibrations and constructing the
smallest weak equivalence set containing `weakEquivalences M ⊔ S`. -/
@[instance_reducible]
noncomputable def rightLocalization (M : ModelCategory L) (S : MorphismProperty L) :
    ModelCategory L :=
  let N := @Nat.find _ (Classical.decPred _) (exists_rightLocalizationIter_stabilizes M S)
  let AF_inf := rightLocalizationIterAF M S N
  let W_inf := rightLocalizationIterW M S N
  let hdata := rightLocalization_fixedPoint_modelData M S
  let cwc : CategoryWithCofibrations L := ⟨AF_inf.toMorphismProperty.llp⟩
  let cww : CategoryWithWeakEquivalences L := ⟨W_inf⟩
  @ModelCategory.mk' L _ M.categoryWithFibrations cwc cww inferInstance inferInstance
    (inferInstanceAs W_inf.HasTwoOutOfThreeProperty)
    (by
      change IsWeakFactorizationSystem AF_inf.toMorphismProperty.llp
        (@fibrations L _ M.categoryWithFibrations ⊓ W_inf)
      rw [hdata.1]
      infer_instance)
    (by
      change IsWeakFactorizationSystem (AF_inf.toMorphismProperty.llp ⊓ W_inf)
        (@fibrations L _ M.categoryWithFibrations)
      rw [hdata.2]
      infer_instance)

/-- **Left Bousfield localization** `leftLocalization M S` of a closed model structure `M` on a
finite bounded lattice `L` at a morphism property `S`, preserving cofibrations and constructing the
smallest weak equivalence set containing `weakEquivalences M ⊔ S`. -/
@[instance_reducible]
noncomputable def leftLocalization (M : ModelCategory L) (S : MorphismProperty L) :
    ModelCategory L :=
  let N := @Nat.find _ (Classical.decPred _) (exists_leftLocalizationIter_stabilizes M S)
  let AC_inf := leftLocalizationIterAC M S N
  let W_inf := leftLocalizationIterW M S N
  let hdata := leftLocalization_fixedPoint_modelData M S
  let cwf : CategoryWithFibrations L := ⟨AC_inf.toMorphismProperty.rlp⟩
  let cww : CategoryWithWeakEquivalences L := ⟨W_inf⟩
  @ModelCategory.mk' L _ cwf M.categoryWithCofibrations cww inferInstance inferInstance
    (inferInstanceAs W_inf.HasTwoOutOfThreeProperty)
    (by
      change IsWeakFactorizationSystem (@cofibrations L _ M.categoryWithCofibrations)
        (AC_inf.toMorphismProperty.rlp ⊓ W_inf)
      rw [hdata.2]
      infer_instance)
    (by
      change IsWeakFactorizationSystem (@cofibrations L _ M.categoryWithCofibrations ⊓ W_inf)
        AC_inf.toMorphismProperty.rlp
      rw [hdata.1]
      infer_instance)

/-- Right Bousfield localization preserves the class of fibrations. -/
lemma rightLocalization_fibrations (M : ModelCategory L) (S : MorphismProperty L) :
    @fibrations L _ (rightLocalization M S).categoryWithFibrations =
      @fibrations L _ M.categoryWithFibrations := by rfl

/-- Left Bousfield localization preserves the class of cofibrations. -/
lemma leftLocalization_cofibrations (M : ModelCategory L) (S : MorphismProperty L) :
    @cofibrations L _ (leftLocalization M S).categoryWithCofibrations =
      @cofibrations L _ M.categoryWithCofibrations := by rfl

/-- Right Bousfield localization preserves trivial cofibrations. -/
theorem rightLocalization_trivialCofibrationCotransfer
    (M : ModelCategory L) (S : MorphismProperty L) :
    ModelCategory.trivialCofibrationCotransfer (rightLocalization M S) =
      ModelCategory.trivialCofibrationCotransfer M := by
  apply CotransferSubcategory.ext
  let _ : ModelCategory L := M
  have h1 : @trivialCofibrations L _ (rightLocalization M S).categoryWithCofibrations
      (rightLocalization M S).categoryWithWeakEquivalences =
      (@fibrations L _ (rightLocalization M S).categoryWithFibrations).llp := by
    let _ : ModelCategory L := rightLocalization M S; exact (fibrations_llp L).symm
  rw [ModelCategory.trivialCofibrationCotransfer_toMorphismProperty, h1,
    rightLocalization_fibrations, fibrations_llp L,
    ModelCategory.trivialCofibrationCotransfer_toMorphismProperty]

/-- Left Bousfield localization preserves trivial fibrations. -/
theorem leftLocalization_trivialFibrationTransfer
    (M : ModelCategory L) (S : MorphismProperty L) :
    ModelCategory.trivialFibrationTransfer (leftLocalization M S) =
      ModelCategory.trivialFibrationTransfer M := by
  apply TransferSubcategory.ext
  let _ : ModelCategory L := M
  have h1 : @trivialFibrations L _ (leftLocalization M S).categoryWithFibrations
      (leftLocalization M S).categoryWithWeakEquivalences =
      (@cofibrations L _ (leftLocalization M S).categoryWithCofibrations).rlp := by
    let _ : ModelCategory L := leftLocalization M S; exact (cofibrations_rlp L).symm
  rw [ModelCategory.trivialFibrationTransfer_toMorphismProperty, h1,
    leftLocalization_cofibrations, cofibrations_rlp L,
    ModelCategory.trivialFibrationTransfer_toMorphismProperty]

/-- Right Bousfield localization enlarges weak equivalences (`weakEquivalences M ≤ W(R_S(M))`). -/
theorem weakEquivalences_le_rightLocalization (M : ModelCategory L) (S : MorphismProperty L) :
    @weakEquivalences L _ M.categoryWithWeakEquivalences ≤
      @weakEquivalences L _ (rightLocalization M S).categoryWithWeakEquivalences :=
  le_sup_left.trans ((le_wideDecomposableClosure _).trans
    ((rightLocalizationIter_mono M S (Nat.zero_le _)).2))

/-- Right Bousfield localization inverts `S` (`S ≤ W(R_S(M))`). -/
theorem le_rightLocalization_weakEquivalences (M : ModelCategory L) (S : MorphismProperty L) :
    S ≤ @weakEquivalences L _ (rightLocalization M S).categoryWithWeakEquivalences :=
  le_sup_right.trans ((le_wideDecomposableClosure _).trans
    ((rightLocalizationIter_mono M S (Nat.zero_le _)).2))

/-- Left Bousfield localization enlarges weak equivalences (`weakEquivalences M ≤ W(L_S(M))`). -/
theorem weakEquivalences_le_leftLocalization (M : ModelCategory L) (S : MorphismProperty L) :
    @weakEquivalences L _ M.categoryWithWeakEquivalences ≤
      @weakEquivalences L _ (leftLocalization M S).categoryWithWeakEquivalences :=
  le_sup_left.trans ((le_wideDecomposableClosure _).trans
    ((leftLocalizationIter_mono M S (Nat.zero_le _)).2))

/-- Left Bousfield localization inverts `S` (`S ≤ W(L_S(M))`). -/
theorem le_leftLocalization_weakEquivalences (M : ModelCategory L) (S : MorphismProperty L) :
    S ≤ @weakEquivalences L _ (leftLocalization M S).categoryWithWeakEquivalences :=
  le_sup_right.trans ((le_wideDecomposableClosure _).trans
    ((leftLocalizationIter_mono M S (Nat.zero_le _)).2))

/-- Right Bousfield localization enlarges trivial fibrations. -/
theorem trivialFibrations_le_rightLocalization (M : ModelCategory L) (S : MorphismProperty L) :
    ModelCategory.trivialFibrationTransfer M ≤
      ModelCategory.trivialFibrationTransfer (rightLocalization M S) := by
  rw [TransferSubcategory.le_def]
  change @fibrations L _ M.categoryWithFibrations ⊓
      @weakEquivalences L _ M.categoryWithWeakEquivalences ≤
    @fibrations L _ (rightLocalization M S).categoryWithFibrations ⊓
      @weakEquivalences L _ (rightLocalization M S).categoryWithWeakEquivalences
  rw [rightLocalization_fibrations M S]
  exact inf_le_inf_left _ (weakEquivalences_le_rightLocalization M S)

/-- Right Bousfield localization shrinks cofibrations. -/
theorem cofibrations_rightLocalization_le (M : ModelCategory L) (S : MorphismProperty L) :
    @cofibrations L _ (rightLocalization M S).categoryWithCofibrations ≤
      @cofibrations L _ M.categoryWithCofibrations := by
  let _ : ModelCategory L := M
  have h1 : @cofibrations L _ (rightLocalization M S).categoryWithCofibrations =
      (ModelCategory.trivialFibrationTransfer (rightLocalization M S)).toMorphismProperty.llp := by
    let _ : ModelCategory L := rightLocalization M S; exact (trivialFibrations_llp L).symm
  rw [h1, ← trivialFibrations_llp L]
  exact antitone_llp (trivialFibrations_le_rightLocalization M S)

/-- Left Bousfield localization enlarges trivial cofibrations. -/
theorem trivialCofibrations_le_leftLocalization (M : ModelCategory L) (S : MorphismProperty L) :
    ModelCategory.trivialCofibrationCotransfer M ≤
      ModelCategory.trivialCofibrationCotransfer (leftLocalization M S) := by
  rw [CotransferSubcategory.le_def]
  change @cofibrations L _ M.categoryWithCofibrations ⊓
      @weakEquivalences L _ M.categoryWithWeakEquivalences ≤
    @cofibrations L _ (leftLocalization M S).categoryWithCofibrations ⊓
      @weakEquivalences L _ (leftLocalization M S).categoryWithWeakEquivalences
  rw [leftLocalization_cofibrations M S]
  exact inf_le_inf_left _ (weakEquivalences_le_leftLocalization M S)

/-- Left Bousfield localization shrinks fibrations. -/
theorem leftLocalization_fibrations_le (M : ModelCategory L) (S : MorphismProperty L) :
    @fibrations L _ (leftLocalization M S).categoryWithFibrations ≤
      @fibrations L _ M.categoryWithFibrations := by
  let _ : ModelCategory L := M
  have h1 : @fibrations L _ (leftLocalization M S).categoryWithFibrations =
      (ModelCategory.trivialCofibrationCotransfer
        (leftLocalization M S)).toMorphismProperty.rlp := by
    let _ : ModelCategory L := leftLocalization M S; exact (trivialCofibrations_rlp L).symm
  rw [h1, ← trivialCofibrations_rlp L]
  exact antitone_rlp (trivialCofibrations_le_leftLocalization M S)

/-- **Universal property of right Bousfield localization**: for any closed model structure `M'` on
`L` with `fibrations M ≤ fibrations M'` and `weakEquivalences M ⊔ S ≤ weakEquivalences M'`, one has
`weakEquivalences (rightLocalization M S) ≤ weakEquivalences M'`. -/
theorem rightLocalization_weakEquivalences_le (M M' : ModelCategory L) (S : MorphismProperty L)
    (hFib : @fibrations L _ M.categoryWithFibrations ≤ @fibrations L _ M'.categoryWithFibrations)
    (hWS : @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
      @weakEquivalences L _ M'.categoryWithWeakEquivalences) :
    @weakEquivalences L _ (rightLocalization M S).categoryWithWeakEquivalences ≤
      @weakEquivalences L _ M'.categoryWithWeakEquivalences := by
  classical
  let _ : ModelCategory L := M'
  have hW'_mult : (weakEquivalences L).IsMultiplicative :=
    { id_mem := fun x ↦ mem_weakEquivalences (𝟙 x)
      comp_mem := fun f g hf hg ↦ (weakEquivalences L).comp_mem f g hf hg }
  have hW'_dec : IsDecomposable (weakEquivalences L) := inferInstance
  have hstep : ∀ n : ℕ, rightLocalizationIterAF M S n ≤ ModelCategory.trivialFibrationTransfer M' ∧
      rightLocalizationIterW M S n ≤ weakEquivalences L := by
    intro n
    induction n with
    | zero =>
      exact ⟨inf_le_inf hFib (le_sup_left.trans hWS), (wideDecomposableClosure_le_iff _ _).mpr hWS⟩
    | succ n ih =>
      have hAF' : rightLocalizationIterAF M S (n + 1) ≤
          ModelCategory.trivialFibrationTransfer M' := by
        change rightLocalizationIterAF M S n ⊔
          transferClosure (rightLocalizationIterW M S n ⊓
            @fibrations L _ M.categoryWithFibrations) ≤
          ModelCategory.trivialFibrationTransfer M'
        exact sup_le ih.1 ((transferClosure_le_iff _ _).mpr
          (le_inf (inf_le_right.trans hFib) (inf_le_left.trans ih.2)))
      refine ⟨hAF', (wideDecomposableClosure_le_iff _ _).mpr (sup_le ih.2 ?_)⟩
      rintro _ _ _ ⟨z, i, p, rfl, hi, hp⟩
      exact (weakEquivalences L).comp_mem i p (le_sup_left.trans hWS i hi.2) ((hAF' p hp).2)
  change rightLocalizationIterW M S _ ≤ weakEquivalences L
  exact (hstep _).2

/-- **Uniqueness of right Bousfield localization** on a finite bounded lattice. -/
theorem rightLocalization_eq_of_universal (M M_R : ModelCategory L) (S : MorphismProperty L)
    (hFib : @fibrations L _ M_R.categoryWithFibrations = @fibrations L _ M.categoryWithFibrations)
    (hWS : @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
      @weakEquivalences L _ M_R.categoryWithWeakEquivalences)
    (hmin : ∀ M' : ModelCategory L,
      @fibrations L _ M.categoryWithFibrations ≤ @fibrations L _ M'.categoryWithFibrations →
      @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
        @weakEquivalences L _ M'.categoryWithWeakEquivalences →
      @weakEquivalences L _ M_R.categoryWithWeakEquivalences ≤
        @weakEquivalences L _ M'.categoryWithWeakEquivalences) :
    M_R = rightLocalization M S := by
  apply (ModelCategory.eq_iff_fibrations_and_weakEquivalences M_R (rightLocalization M S)).mpr
  rw [rightLocalization_fibrations M S]
  refine ⟨hFib, le_antisymm ?_ (rightLocalization_weakEquivalences_le M M_R S hFib.ge hWS)⟩
  exact hmin (rightLocalization M S) le_rfl
    (sup_le (weakEquivalences_le_rightLocalization M S) (le_rightLocalization_weakEquivalences M S))

/-- **Universal property of left Bousfield localization**: for any closed model structure `M'` on
`L` with `cofibrations M ≤ cofibrations M'` and `weakEquivalences M ⊔ S ≤ weakEquivalences M'`, one
has `weakEquivalences (leftLocalization M S) ≤ weakEquivalences M'`. -/
theorem leftLocalization_weakEquivalences_le (M M' : ModelCategory L) (S : MorphismProperty L)
    (hCof : @cofibrations L _ M.categoryWithCofibrations ≤
      @cofibrations L _ M'.categoryWithCofibrations)
    (hWS : @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
      @weakEquivalences L _ M'.categoryWithWeakEquivalences) :
    @weakEquivalences L _ (leftLocalization M S).categoryWithWeakEquivalences ≤
      @weakEquivalences L _ M'.categoryWithWeakEquivalences := by
  classical
  let _ : ModelCategory L := M'
  have hW'_mult : (weakEquivalences L).IsMultiplicative :=
    { id_mem := fun x ↦ mem_weakEquivalences (𝟙 x)
      comp_mem := fun f g hf hg ↦ (weakEquivalences L).comp_mem f g hf hg }
  have hW'_dec : IsDecomposable (weakEquivalences L) := inferInstance
  have hstep : ∀ n : ℕ,
      leftLocalizationIterAC M S n ≤ ModelCategory.trivialCofibrationCotransfer M' ∧
      leftLocalizationIterW M S n ≤ weakEquivalences L := by
    intro n
    induction n with
    | zero =>
      exact ⟨inf_le_inf hCof (le_sup_left.trans hWS), (wideDecomposableClosure_le_iff _ _).mpr hWS⟩
    | succ n ih =>
      have hAC' : leftLocalizationIterAC M S (n + 1) ≤
          ModelCategory.trivialCofibrationCotransfer M' := by
        change leftLocalizationIterAC M S n ⊔
          cotransferClosure (leftLocalizationIterW M S n ⊓
            @cofibrations L _ M.categoryWithCofibrations) ≤
          ModelCategory.trivialCofibrationCotransfer M'
        exact sup_le ih.1 ((cotransferClosure_le_iff _ _).mpr
          (le_inf (inf_le_right.trans hCof) (inf_le_left.trans ih.2)))
      refine ⟨hAC', (wideDecomposableClosure_le_iff _ _).mpr (sup_le ih.2 ?_)⟩
      rintro _ _ _ ⟨z, i, p, rfl, hi, hp⟩
      exact (weakEquivalences L).comp_mem i p ((hAC' i hi).2) (le_sup_left.trans hWS p hp.2)
  change leftLocalizationIterW M S _ ≤ weakEquivalences L
  exact (hstep _).2

/-- **Uniqueness of left Bousfield localization** on a finite bounded lattice. -/
theorem leftLocalization_eq_of_universal (M M_L : ModelCategory L) (S : MorphismProperty L)
    (hCof : @cofibrations L _ M_L.categoryWithCofibrations =
      @cofibrations L _ M.categoryWithCofibrations)
    (hWS : @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
      @weakEquivalences L _ M_L.categoryWithWeakEquivalences)
    (hmin : ∀ M' : ModelCategory L,
      @cofibrations L _ M.categoryWithCofibrations ≤ @cofibrations L _ M'.categoryWithCofibrations →
      @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
        @weakEquivalences L _ M'.categoryWithWeakEquivalences →
      @weakEquivalences L _ M_L.categoryWithWeakEquivalences ≤
        @weakEquivalences L _ M'.categoryWithWeakEquivalences) :
    M_L = leftLocalization M S := by
  apply (ModelCategory.eq_iff_cofibrations_and_weakEquivalences M_L (leftLocalization M S)).mpr
  rw [leftLocalization_cofibrations M S]
  refine ⟨hCof, le_antisymm ?_ (leftLocalization_weakEquivalences_le M M_L S hCof.ge hWS)⟩
  exact hmin (leftLocalization M S) le_rfl
    (sup_le (weakEquivalences_le_leftLocalization M S) (le_leftLocalization_weakEquivalences M S))

private lemma map_le_of_inverseImage {C : Type u} [Category.{v} C] {D : Type u₁} [Category.{v₁} D]
    (F : C ⥤ D) (P : MorphismProperty C) (Q : MorphismProperty D) [Q.IsMultiplicative]
    (hiso : isomorphisms D ≤ Q) (hPQ : P ≤ Q.inverseImage F) : P.map F ≤ Q := by
  rintro _ _ f' ⟨x, y, f, hf, ⟨e⟩⟩
  have hL1 : e.inv.left ≫ e.hom.left = 𝟙 _ := congrArg CategoryTheory.Arrow.Hom.left e.inv_hom_id
  have hL2 : e.hom.left ≫ e.inv.left = 𝟙 _ := congrArg CategoryTheory.Arrow.Hom.left e.hom_inv_id
  have hR1 : e.hom.right ≫ e.inv.right = 𝟙 _ := congrArg CategoryTheory.Arrow.Hom.right e.hom_inv_id
  have hR2 : e.inv.right ≫ e.hom.right = 𝟙 _ := congrArg CategoryTheory.Arrow.Hom.right e.inv_hom_id
  dsimp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right] at hL1 hL2 hR1 hR2
  have hfac : f' = e.inv.left ≫ F.map f ≫ e.hom.right := by
    have hw := e.hom.w
    simp only [CategoryTheory.Arrow.mk_left, CategoryTheory.Arrow.mk_right,
      CategoryTheory.Arrow.mk_hom] at hw
    calc f' = 𝟙 _ ≫ f' := (Category.id_comp _).symm
      _ = (e.inv.left ≫ e.hom.left) ≫ f' := by rw [hL1]
      _ = e.inv.left ≫ (e.hom.left ≫ f') := Category.assoc _ _ _
      _ = e.inv.left ≫ F.map f ≫ e.hom.right := by rw [hw]
  have hisoL : IsIso e.inv.left := ⟨⟨e.hom.left, hL1, hL2⟩⟩
  have hisoR : IsIso e.hom.right := ⟨⟨e.inv.right, hR1, hR2⟩⟩
  rw [hfac]
  exact Q.comp_mem _ _ (hiso _ hisoL) (Q.comp_mem _ _ (hPQ f hf) (hiso _ hisoR))

/-- **Quillen universal property of `leftLocalization` into preorder model categories**: if
`F : L ⥤ N` is a left Quillen functor from `M` to a preorder model category `N` sending `W ⊔ S`
into `weakEquivalences N`, then `F` remains left Quillen on `leftLocalization M S` and sends all
localized weak equivalences into `weakEquivalences N`. -/
theorem isLeftQuillen_leftLocalization_of_preorder (M : ModelCategory L) (S : MorphismProperty L)
    {N : Type u₁} [Preorder N] [ModelCategory N] (F : L ⥤ N) [F.IsLeftAdjoint]
    (hCof : (@cofibrations L _ M.categoryWithCofibrations).map F ≤ cofibrations N)
    (hW : (@weakEquivalences L _ M.categoryWithWeakEquivalences).map F ≤ weakEquivalences N)
    (hS : S.map F ≤ weakEquivalences N) :
    (@cofibrations L _ (leftLocalization M S).categoryWithCofibrations).map F ≤ cofibrations N ∧
      (@trivialCofibrations L _ (leftLocalization M S).categoryWithCofibrations
        (leftLocalization M S).categoryWithWeakEquivalences).map F ≤ trivialCofibrations N ∧
      (@weakEquivalences L _ (leftLocalization M S).categoryWithWeakEquivalences).map F ≤
        weakEquivalences N := by
  classical
  have hWN_mult : (weakEquivalences N).IsMultiplicative :=
    { id_mem := fun x ↦ mem_weakEquivalences (𝟙 x)
      comp_mem := fun f g hf hg ↦ (weakEquivalences N).comp_mem f g hf hg }
  have hinv_mult : ((weakEquivalences N).inverseImage F).IsMultiplicative :=
    { id_mem := fun x ↦ by
        change weakEquivalences N (F.map (𝟙 x)); rw [F.map_id]; exact mem_weakEquivalences _
      comp_mem := fun f g hf hg ↦ by
        change weakEquivalences N (F.map (f ≫ g)); rw [F.map_comp]
        exact (weakEquivalences N).comp_mem _ _ hf hg }
  have hinv_dec : IsDecomposable ((weakEquivalences N).inverseImage F) :=
    { of_comp := fun f g hfg ↦ by
        change weakEquivalences N (F.map (f ≫ g)) at hfg; rw [F.map_comp] at hfg
        exact ⟨of_comp_left (F.map f) (F.map g) hfg, of_comp_right (F.map f) (F.map g) hfg⟩ }
  have hACN_cotr : IsCotransfer (trivialCofibrations N) := instIsCotransferTrivialCofibrations
  let invACK : CotransferSubcategory L :=
    { toMorphismProperty := (trivialCofibrations N).inverseImage F
      isMultiplicative' :=
        { id_mem := fun x ↦ by
            change trivialCofibrations N (F.map (𝟙 x)); rw [F.map_id]
            exact hACN_cotr.isMultiplicative.id_mem (F.obj x)
          comp_mem := fun f g hf hg ↦ by
            change trivialCofibrations N (F.map (f ≫ g)); rw [F.map_comp]
            exact hACN_cotr.isMultiplicative.comp_mem _ _ hf hg }
      isStableUnderCobaseChange' :=
        { of_isPushout := fun sq hf ↦
            hACN_cotr.isStableUnderCobaseChange.of_isPushout (F.map_isPushout sq) hf } }
  have hWS_inv : @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
      (weakEquivalences N).inverseImage F :=
    sup_le (fun x y f hf ↦ hW (F.map f) ⟨x, y, f, hf, ⟨Iso.refl _⟩⟩)
      (fun x y f hf ↦ hS (F.map f) ⟨x, y, f, hf, ⟨Iso.refl _⟩⟩)
  have hstep : ∀ n : ℕ, leftLocalizationIterAC M S n ≤ invACK ∧
      leftLocalizationIterW M S n ≤ (weakEquivalences N).inverseImage F := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, (wideDecomposableClosure_le_iff _ _).mpr hWS_inv⟩
      intro x y f (hf : _ ∧ _)
      exact ⟨hCof (F.map f) ⟨x, y, f, hf.1, ⟨Iso.refl _⟩⟩,
        hW (F.map f) ⟨x, y, f, hf.2, ⟨Iso.refl _⟩⟩⟩
    | succ n ih =>
      have hAC' : leftLocalizationIterAC M S (n + 1) ≤ invACK := by
        change leftLocalizationIterAC M S n ⊔
          cotransferClosure (leftLocalizationIterW M S n ⊓
            @cofibrations L _ M.categoryWithCofibrations) ≤
          invACK
        refine sup_le ih.1 ((cotransferClosure_le_iff _ _).mpr fun x y f ⟨hfW, hfC⟩ ↦ ?_)
        exact ⟨hCof (F.map f) ⟨x, y, f, hfC, ⟨Iso.refl _⟩⟩, ih.2 f hfW⟩
      refine ⟨hAC', (wideDecomposableClosure_le_iff _ _).mpr (sup_le ih.2 ?_)⟩
      rintro x y _ ⟨z, i, p, rfl, hi, hp⟩
      change weakEquivalences N (F.map (i ≫ p)); rw [F.map_comp]
      exact (weakEquivalences N).comp_mem _ _ (hAC' i hi).2
        (hW (F.map p) ⟨z, y, p, hp.2, ⟨Iso.refl _⟩⟩)
  have hW_inv : @weakEquivalences L _ (leftLocalization M S).categoryWithWeakEquivalences ≤
      (weakEquivalences N).inverseImage F := by
    change leftLocalizationIterW M S _ ≤ (weakEquivalences N).inverseImage F
    exact (hstep _).2
  have hW_fin : (@weakEquivalences L _ (leftLocalization M S).categoryWithWeakEquivalences).map F ≤
      weakEquivalences N :=
    map_le_of_inverseImage F _ (weakEquivalences N)
      (fun _ _ f (he : IsIso f) ↦ let _ := he; of_isIso (P := weakEquivalences N) f) hW_inv
  refine ⟨by rw [leftLocalization_cofibrations]; exact hCof, ?_, hW_fin⟩
  refine map_le_of_inverseImage F _ (trivialCofibrations N)
    (IsCotransfer.isomorphisms_le (trivialCofibrations N)) fun x y f ⟨hfC, hfW⟩ ↦ ?_
  rw [leftLocalization_cofibrations] at hfC
  exact ⟨hCof (F.map f) ⟨x, y, f, hfC, ⟨Iso.refl _⟩⟩, hW_inv f hfW⟩

/-- **Quillen universal property of `rightLocalization` into preorder model categories**: if
`G : L ⥤ N` is a right Quillen functor from `M` to a preorder model category `N` sending `W ⊔ S`
into `weakEquivalences N`, then `G` remains right Quillen on `rightLocalization M S` and sends all
localized weak equivalences into `weakEquivalences N`. -/
theorem isRightQuillen_rightLocalization_of_preorder (M : ModelCategory L) (S : MorphismProperty L)
    {N : Type u₁} [Preorder N] [ModelCategory N] (G : L ⥤ N) [G.IsRightAdjoint]
    (hFib : (@fibrations L _ M.categoryWithFibrations).map G ≤ fibrations N)
    (hW : (@weakEquivalences L _ M.categoryWithWeakEquivalences).map G ≤ weakEquivalences N)
    (hS : S.map G ≤ weakEquivalences N) :
    (@fibrations L _ (rightLocalization M S).categoryWithFibrations).map G ≤ fibrations N ∧
      (@trivialFibrations L _ (rightLocalization M S).categoryWithFibrations
        (rightLocalization M S).categoryWithWeakEquivalences).map G ≤ trivialFibrations N ∧
      (@weakEquivalences L _ (rightLocalization M S).categoryWithWeakEquivalences).map G ≤
        weakEquivalences N := by
  classical
  have hWN_mult : (weakEquivalences N).IsMultiplicative :=
    { id_mem := fun x ↦ mem_weakEquivalences (𝟙 x)
      comp_mem := fun f g hf hg ↦ (weakEquivalences N).comp_mem f g hf hg }
  have hinv_mult : ((weakEquivalences N).inverseImage G).IsMultiplicative :=
    { id_mem := fun x ↦ by
        change weakEquivalences N (G.map (𝟙 x)); rw [G.map_id]; exact mem_weakEquivalences _
      comp_mem := fun f g hf hg ↦ by
        change weakEquivalences N (G.map (f ≫ g)); rw [G.map_comp]
        exact (weakEquivalences N).comp_mem _ _ hf hg }
  have hinv_dec : IsDecomposable ((weakEquivalences N).inverseImage G) :=
    { of_comp := fun f g hfg ↦ by
        change weakEquivalences N (G.map (f ≫ g)) at hfg; rw [G.map_comp] at hfg
        exact ⟨of_comp_left (G.map f) (G.map g) hfg, of_comp_right (G.map f) (G.map g) hfg⟩ }
  have hAFN_tr : IsTransfer (trivialFibrations N) := instIsTransferTrivialFibrations
  let invAFT : TransferSubcategory L :=
    { toMorphismProperty := (trivialFibrations N).inverseImage G
      isMultiplicative' :=
        { id_mem := fun x ↦ by
            change trivialFibrations N (G.map (𝟙 x)); rw [G.map_id]
            exact hAFN_tr.isMultiplicative.id_mem (G.obj x)
          comp_mem := fun f g hf hg ↦ by
            change trivialFibrations N (G.map (f ≫ g)); rw [G.map_comp]
            exact hAFN_tr.isMultiplicative.comp_mem _ _ hf hg }
      isStableUnderBaseChange' :=
        { of_isPullback := fun sq hf ↦
            hAFN_tr.isStableUnderBaseChange.of_isPullback (G.map_isPullback sq) hf } }
  have hWS_inv : @weakEquivalences L _ M.categoryWithWeakEquivalences ⊔ S ≤
      (weakEquivalences N).inverseImage G :=
    sup_le (fun x y f hf ↦ hW (G.map f) ⟨x, y, f, hf, ⟨Iso.refl _⟩⟩)
      (fun x y f hf ↦ hS (G.map f) ⟨x, y, f, hf, ⟨Iso.refl _⟩⟩)
  have hstep : ∀ n : ℕ, rightLocalizationIterAF M S n ≤ invAFT ∧
      rightLocalizationIterW M S n ≤ (weakEquivalences N).inverseImage G := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, (wideDecomposableClosure_le_iff _ _).mpr hWS_inv⟩
      intro x y f (hf : _ ∧ _)
      exact ⟨hFib (G.map f) ⟨x, y, f, hf.1, ⟨Iso.refl _⟩⟩,
        hW (G.map f) ⟨x, y, f, hf.2, ⟨Iso.refl _⟩⟩⟩
    | succ n ih =>
      have hAF' : rightLocalizationIterAF M S (n + 1) ≤ invAFT := by
        change rightLocalizationIterAF M S n ⊔
          transferClosure (rightLocalizationIterW M S n ⊓
            @fibrations L _ M.categoryWithFibrations) ≤
          invAFT
        refine sup_le ih.1 ((transferClosure_le_iff _ _).mpr fun x y f ⟨hfW, hfF⟩ ↦ ?_)
        exact ⟨hFib (G.map f) ⟨x, y, f, hfF, ⟨Iso.refl _⟩⟩, ih.2 f hfW⟩
      refine ⟨hAF', (wideDecomposableClosure_le_iff _ _).mpr (sup_le ih.2 ?_)⟩
      rintro x y _ ⟨z, i, p, rfl, hi, hp⟩
      change weakEquivalences N (G.map (i ≫ p)); rw [G.map_comp]
      exact (weakEquivalences N).comp_mem _ _
        (hW (G.map i) ⟨x, z, i, hi.2, ⟨Iso.refl _⟩⟩) (hAF' p hp).2
  have hW_inv : @weakEquivalences L _ (rightLocalization M S).categoryWithWeakEquivalences ≤
      (weakEquivalences N).inverseImage G := by
    change rightLocalizationIterW M S _ ≤ (weakEquivalences N).inverseImage G
    exact (hstep _).2
  have hW_fin : (@weakEquivalences L _ (rightLocalization M S).categoryWithWeakEquivalences).map G ≤
      weakEquivalences N :=
    map_le_of_inverseImage G _ (weakEquivalences N)
      (fun _ _ f (he : IsIso f) ↦ let _ := he; of_isIso (P := weakEquivalences N) f) hW_inv
  refine ⟨by rw [rightLocalization_fibrations]; exact hFib, ?_, hW_fin⟩
  refine map_le_of_inverseImage G _ (trivialFibrations N)
    (IsTransfer.isomorphisms_le (trivialFibrations N)) fun x y f ⟨hfF, hfW⟩ ↦ ?_
  rw [rightLocalization_fibrations] at hfF
  exact ⟨hFib (G.map f) ⟨x, y, f, hfF, ⟨Iso.refl _⟩⟩, hW_inv f hfW⟩

/-! ### Part 3: Union/Composite Decompositions and Bousfield Reachability -/

attribute [local irreducible] rightLocalization leftLocalization

/-- Left Bousfield localization at a union `S₁ ⊔ S₂` decomposes into sequential left localizations
at `S₁` followed by `S₂`. -/
theorem leftLocalization_sup (M : ModelCategory L) (S₁ S₂ : MorphismProperty L) :
    leftLocalization M (S₁ ⊔ S₂) = leftLocalization (leftLocalization M S₁) S₂ := by
  apply (ModelCategory.eq_iff_cofibrations_and_weakEquivalences _ _).mpr
  refine ⟨by rw [leftLocalization_cofibrations, leftLocalization_cofibrations,
    leftLocalization_cofibrations], le_antisymm ?_ ?_⟩
  · refine leftLocalization_weakEquivalences_le M (leftLocalization (leftLocalization M S₁) S₂)
      (S₁ ⊔ S₂) (by rw [leftLocalization_cofibrations, leftLocalization_cofibrations])
      (sup_le ?_ (sup_le ?_ ?_))
    · exact (weakEquivalences_le_leftLocalization M S₁).trans
        (weakEquivalences_le_leftLocalization (leftLocalization M S₁) S₂)
    · exact (le_leftLocalization_weakEquivalences M S₁).trans
        (weakEquivalences_le_leftLocalization (leftLocalization M S₁) S₂)
    · exact le_leftLocalization_weakEquivalences (leftLocalization M S₁) S₂
  · refine leftLocalization_weakEquivalences_le (leftLocalization M S₁)
      (leftLocalization M (S₁ ⊔ S₂)) S₂
      (by rw [leftLocalization_cofibrations, leftLocalization_cofibrations]) (sup_le ?_ ?_)
    · exact leftLocalization_weakEquivalences_le M (leftLocalization M (S₁ ⊔ S₂)) S₁
        (by rw [leftLocalization_cofibrations])
        (sup_le (weakEquivalences_le_leftLocalization M (S₁ ⊔ S₂))
          (le_sup_left.trans (le_leftLocalization_weakEquivalences M (S₁ ⊔ S₂))))
    · exact le_sup_right.trans (le_leftLocalization_weakEquivalences M (S₁ ⊔ S₂))

/-- Right Bousfield localization at a union `S₁ ⊔ S₂` decomposes into sequential right localizations
at `S₁` followed by `S₂`. -/
theorem rightLocalization_sup (M : ModelCategory L) (S₁ S₂ : MorphismProperty L) :
    rightLocalization M (S₁ ⊔ S₂) = rightLocalization (rightLocalization M S₁) S₂ := by
  apply (ModelCategory.eq_iff_fibrations_and_weakEquivalences _ _).mpr
  refine ⟨by rw [rightLocalization_fibrations, rightLocalization_fibrations,
    rightLocalization_fibrations], le_antisymm ?_ ?_⟩
  · refine rightLocalization_weakEquivalences_le M (rightLocalization (rightLocalization M S₁) S₂)
      (S₁ ⊔ S₂) (by rw [rightLocalization_fibrations, rightLocalization_fibrations])
      (sup_le ?_ (sup_le ?_ ?_))
    · exact (weakEquivalences_le_rightLocalization M S₁).trans
        (weakEquivalences_le_rightLocalization (rightLocalization M S₁) S₂)
    · exact (le_rightLocalization_weakEquivalences M S₁).trans
        (weakEquivalences_le_rightLocalization (rightLocalization M S₁) S₂)
    · exact le_rightLocalization_weakEquivalences (rightLocalization M S₁) S₂
  · refine rightLocalization_weakEquivalences_le (rightLocalization M S₁)
      (rightLocalization M (S₁ ⊔ S₂)) S₂
      (by rw [rightLocalization_fibrations, rightLocalization_fibrations]) (sup_le ?_ ?_)
    · exact rightLocalization_weakEquivalences_le M (rightLocalization M (S₁ ⊔ S₂)) S₁
        (by rw [rightLocalization_fibrations])
        (sup_le (weakEquivalences_le_rightLocalization M (S₁ ⊔ S₂))
          (le_sup_left.trans (le_rightLocalization_weakEquivalences M (S₁ ⊔ S₂))))
    · exact le_sup_right.trans (le_rightLocalization_weakEquivalences M (S₁ ⊔ S₂))

/-- Left Bousfield localization at a composite `f ≫ g` agrees with sequential left localizations
at `f` and `g`. -/
theorem leftLocalization_comp (M : ModelCategory L) {x y z : L} (f : x ⟶ y) (g : y ⟶ z) :
    leftLocalization M (single (f ≫ g)) =
      leftLocalization (leftLocalization M (single f)) (single g) := by
  rw [← leftLocalization_sup]
  apply (ModelCategory.eq_iff_cofibrations_and_weakEquivalences _ _).mpr
  refine ⟨by rw [leftLocalization_cofibrations, leftLocalization_cofibrations], le_antisymm ?_ ?_⟩
  · refine leftLocalization_weakEquivalences_le M (leftLocalization M (single f ⊔ single g))
      (single (f ≫ g)) (by rw [leftLocalization_cofibrations])
      (sup_le (weakEquivalences_le_leftLocalization M (single f ⊔ single g)) ?_)
    rw [single_le_iff]
    let _ : ModelCategory L := leftLocalization M (single f ⊔ single g)
    exact (weakEquivalences L).comp_mem f g
      (le_leftLocalization_weakEquivalences M (single f ⊔ single g) f (Or.inl (prop_single f)))
      (le_leftLocalization_weakEquivalences M (single f ⊔ single g) g (Or.inr (prop_single g)))
  · refine leftLocalization_weakEquivalences_le M (leftLocalization M (single (f ≫ g)))
      (single f ⊔ single g) (by rw [leftLocalization_cofibrations])
      (sup_le (weakEquivalences_le_leftLocalization M (single (f ≫ g))) (sup_le ?_ ?_))
    · rw [single_le_iff]
      let _ : ModelCategory L := leftLocalization M (single (f ≫ g))
      exact of_comp_left f g
        (le_leftLocalization_weakEquivalences M (single (f ≫ g)) (f ≫ g) (prop_single (f ≫ g)))
    · rw [single_le_iff]
      let _ : ModelCategory L := leftLocalization M (single (f ≫ g))
      exact of_comp_right f g
        (le_leftLocalization_weakEquivalences M (single (f ≫ g)) (f ≫ g) (prop_single (f ≫ g)))

/-- Right Bousfield localization at a composite `f ≫ g` agrees with sequential right localizations
at `f` and `g`. -/
theorem rightLocalization_comp (M : ModelCategory L) {x y z : L} (f : x ⟶ y) (g : y ⟶ z) :
    rightLocalization M (single (f ≫ g)) =
      rightLocalization (rightLocalization M (single f)) (single g) := by
  rw [← rightLocalization_sup]
  apply (ModelCategory.eq_iff_fibrations_and_weakEquivalences _ _).mpr
  refine ⟨by rw [rightLocalization_fibrations, rightLocalization_fibrations], le_antisymm ?_ ?_⟩
  · refine rightLocalization_weakEquivalences_le M (rightLocalization M (single f ⊔ single g))
      (single (f ≫ g)) (by rw [rightLocalization_fibrations])
      (sup_le (weakEquivalences_le_rightLocalization M (single f ⊔ single g)) ?_)
    rw [single_le_iff]
    let _ : ModelCategory L := rightLocalization M (single f ⊔ single g)
    exact (weakEquivalences L).comp_mem f g
      (le_rightLocalization_weakEquivalences M (single f ⊔ single g) f (Or.inl (prop_single f)))
      (le_rightLocalization_weakEquivalences M (single f ⊔ single g) g (Or.inr (prop_single g)))
  · refine rightLocalization_weakEquivalences_le M (rightLocalization M (single (f ≫ g)))
      (single f ⊔ single g) (by rw [rightLocalization_fibrations])
      (sup_le (weakEquivalences_le_rightLocalization M (single (f ≫ g))) (sup_le ?_ ?_))
    · rw [single_le_iff]
      let _ : ModelCategory L := rightLocalization M (single (f ≫ g))
      exact of_comp_left f g
        (le_rightLocalization_weakEquivalences M (single (f ≫ g)) (f ≫ g) (prop_single (f ≫ g)))
    · rw [single_le_iff]
      let _ : ModelCategory L := rightLocalization M (single (f ≫ g))
      exact of_comp_right f g
        (le_rightLocalization_weakEquivalences M (single (f ≫ g)) (f ≫ g) (prop_single (f ≫ g)))

/-- Left Bousfield localization at `⊥` (or at any `S ≤ weakEquivalences M`) leaves `M` unchanged. -/
theorem leftLocalization_eq_self_of_le (M : ModelCategory L) {S : MorphismProperty L}
    (hS : S ≤ @weakEquivalences L _ M.categoryWithWeakEquivalences) :
    leftLocalization M S = M := by
  apply (ModelCategory.eq_iff_cofibrations_and_weakEquivalences _ _).mpr
  refine ⟨leftLocalization_cofibrations M S,
    le_antisymm ?_ (weakEquivalences_le_leftLocalization M S)⟩
  exact leftLocalization_weakEquivalences_le M M S le_rfl (sup_le le_rfl hS)

/-- Right Bousfield localization at `⊥` (or at any `S ≤ weakEquivalences M`) leaves `M` unchanged.
-/
theorem rightLocalization_eq_self_of_le (M : ModelCategory L) {S : MorphismProperty L}
    (hS : S ≤ @weakEquivalences L _ M.categoryWithWeakEquivalences) :
    rightLocalization M S = M := by
  apply (ModelCategory.eq_iff_fibrations_and_weakEquivalences _ _).mpr
  refine ⟨rightLocalization_fibrations M S,
    le_antisymm ?_ (weakEquivalences_le_rightLocalization M S)⟩
  exact rightLocalization_weakEquivalences_le M M S le_rfl (sup_le le_rfl hS)

/-- A closed model structure `M` on `L` is `IsBousfieldReachable` if it can be obtained from
`ModelCategory.discrete L` by a finite sequence of left and right Bousfield localizations at
arbitrary morphism sets. -/
inductive IsBousfieldReachable [BoundedOrder L] : ModelCategory L → Prop
  | discrete : IsBousfieldReachable (ModelCategory.discrete L)
  | left {M : ModelCategory L} (S : MorphismProperty L) :
      IsBousfieldReachable M → IsBousfieldReachable (leftLocalization M S)
  | right {M : ModelCategory L} (S : MorphismProperty L) :
      IsBousfieldReachable M → IsBousfieldReachable (rightLocalization M S)

/-- A closed model structure `M` on `L` is `IsBousfieldReachableSingle` if it can be obtained from
`ModelCategory.discrete L` by a finite sequence of left and right Bousfield localizations at
single morphisms. -/
inductive IsBousfieldReachableSingle [BoundedOrder L] : ModelCategory L → Prop
  | discrete : IsBousfieldReachableSingle (ModelCategory.discrete L)
  | left {M : ModelCategory L} {x y : L} (f : x ⟶ y) :
      IsBousfieldReachableSingle M → IsBousfieldReachableSingle (leftLocalization M (single f))
  | right {M : ModelCategory L} {x y : L} (f : x ⟶ y) :
      IsBousfieldReachableSingle M → IsBousfieldReachableSingle (rightLocalization M (single f))

/-- A closed model structure `M` on `L` is `IsBousfieldReachableShort` if it can be obtained from
`ModelCategory.discrete L` by a finite sequence of left and right Bousfield localizations at
single short arrows. -/
inductive IsBousfieldReachableShort [BoundedOrder L] : ModelCategory L → Prop
  | discrete : IsBousfieldReachableShort (ModelCategory.discrete L)
  | left {M : ModelCategory L} {x y : L} (f : x ⟶ y) :
      IsShortArrow f → IsBousfieldReachableShort M →
        IsBousfieldReachableShort (leftLocalization M (single f))
  | right {M : ModelCategory L} {x y : L} (f : x ⟶ y) :
      IsShortArrow f → IsBousfieldReachableShort M →
        IsBousfieldReachableShort (rightLocalization M (single f))

/-- Every `IsBousfieldReachableShort` model structure is `IsBousfieldReachableSingle`. -/
theorem IsBousfieldReachableShort.toSingle [BoundedOrder L] {M : ModelCategory L}
    (h : IsBousfieldReachableShort M) : IsBousfieldReachableSingle M := by
  induction h with
  | discrete => exact .discrete
  | left f _ _ ih => exact .left f ih
  | right f _ _ ih => exact .right f ih

/-- Every `IsBousfieldReachableSingle` model structure is `IsBousfieldReachable`. -/
theorem IsBousfieldReachableSingle.toReachable [BoundedOrder L] {M : ModelCategory L}
    (h : IsBousfieldReachableSingle M) : IsBousfieldReachable M := by
  induction h with
  | discrete => exact .discrete
  | left f _ ih => exact .left (single f) ih
  | right f _ ih => exact .right (single f) ih

/-- **Singleton reduction for Bousfield reachability**: localizing at arbitrary morphism sets on
a finite bounded lattice reaches the exact same model structures as localizing at single
morphisms. -/
theorem isBousfieldReachable_iff_single [BoundedOrder L] (M : ModelCategory L) :
    IsBousfieldReachable M ↔ IsBousfieldReachableSingle M := by
  classical
  refine ⟨fun h ↦ ?_, IsBousfieldReachableSingle.toReachable⟩
  let _ : Fintype L := Fintype.ofFinite L
  let Edge := { p : L × L // p.1 ≤ p.2 }
  let edgeProp (l : List Edge) : MorphismProperty L :=
    fun x y _ ↦ ∃ hxy : x ≤ y, (⟨(x, y), hxy⟩ : Edge) ∈ l
  have hfold_left (M₀ : ModelCategory L) (l : List Edge) :
      IsBousfieldReachableSingle M₀ →
        IsBousfieldReachableSingle
          (l.foldl (fun acc e ↦ leftLocalization acc (single (homOfLE e.2))) M₀) := by
    induction l generalizing M₀ with
    | nil => exact id
    | cons e _ ih => exact fun hM₀ ↦ ih _ (.left (homOfLE e.2) hM₀)
  have hfold_right (M₀ : ModelCategory L) (l : List Edge) :
      IsBousfieldReachableSingle M₀ →
        IsBousfieldReachableSingle
          (l.foldl (fun acc e ↦ rightLocalization acc (single (homOfLE e.2))) M₀) := by
    induction l generalizing M₀ with
    | nil => exact id
    | cons e _ ih => exact fun hM₀ ↦ ih _ (.right (homOfLE e.2) hM₀)
  have hprop_of_list (l : List Edge) (M₀ : ModelCategory L) :
      leftLocalization M₀ (edgeProp l) =
        l.foldl (fun acc e ↦ leftLocalization acc (single (homOfLE e.2))) M₀ ∧
      rightLocalization M₀ (edgeProp l) =
        l.foldl (fun acc e ↦ rightLocalization acc (single (homOfLE e.2))) M₀ := by
    induction l generalizing M₀ with
    | nil =>
      have hemp : edgeProp [] = ⊥ := by
        ext x y f; exact ⟨fun ⟨_, h⟩ ↦ List.not_mem_nil h, False.elim⟩
      rw [hemp, leftLocalization_eq_self_of_le M₀ bot_le, rightLocalization_eq_self_of_le M₀ bot_le]
      exact ⟨rfl, rfl⟩
    | cons e l ih =>
      have hcons : edgeProp (e :: l) = single (homOfLE e.2) ⊔ edgeProp l := by
        ext x y f
        rcases e with ⟨⟨u, v⟩, huv⟩
        refine ⟨?_, ?_⟩
        · rintro ⟨hxy, hmem⟩
          rcases List.mem_cons.mp hmem with hEq | hmem
          · have hxu : x = u := congrArg (fun a : Edge ↦ a.1.1) hEq
            have hyv : y = v := congrArg (fun a : Edge ↦ a.1.2) hEq
            subst hxu hyv; rw [Subsingleton.elim f (homOfLE huv)]; exact Or.inl (prop_single _)
          · exact Or.inr ⟨hxy, hmem⟩
        · rintro (hs | ⟨hxy, hmem⟩)
          · cases hs; exact ⟨huv, List.mem_cons.mpr (Or.inl rfl)⟩
          · exact ⟨hxy, List.mem_cons.mpr (Or.inr hmem)⟩
      rw [hcons, leftLocalization_sup, rightLocalization_sup]
      exact ⟨(ih _).1, (ih _).2⟩
  have hS_list (S : MorphismProperty L) :
      let l : List Edge := (Finset.univ.filter fun e : Edge ↦ S (homOfLE e.2)).toList
      S = edgeProp l := by
    intro l; ext x y f
    refine ⟨fun hf ↦ ⟨f.le, ?_⟩, fun ⟨hxy, hmem⟩ ↦ ?_⟩
    · simp only [l, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Subsingleton.elim (homOfLE f.le) f ▸ hf
    · simp only [l, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Subsingleton.elim f (homOfLE hxy) ▸ hmem
  induction h with
  | discrete => exact .discrete
  | left S _ ih => rw [hS_list S, (hprop_of_list _ _).1]; exact hfold_left _ _ ih
  | right S _ ih => rw [hS_list S, (hprop_of_list _ _).2]; exact hfold_right _ _ ih

/-- **Short-arrow reduction for Bousfield reachability**: localizing at single morphisms on a finite
bounded lattice reaches the exact same model structures as localizing at single short arrows. -/
theorem isBousfieldReachableSingle_iff_short [BoundedOrder L] (M : ModelCategory L) :
    IsBousfieldReachableSingle M ↔ IsBousfieldReachableShort M := by
  refine ⟨fun h ↦ ?_, IsBousfieldReachableShort.toSingle⟩
  let chainHom {m : ℕ} (v : Fin (m + 1) → L) (hv : ∀ i : Fin m, v i.castSucc ≤ v i.succ) :
      v 0 ⟶ v (Fin.last m) :=
    homOfLE (Fin.monotone_iff_le_succ.mpr hv (Fin.zero_le (Fin.last m)))
  have hchain : ∀ {n : ℕ} (u : Fin (n + 1) → L) (hu : ∀ i : Fin n, u i.castSucc ≤ u i.succ),
      (∀ i : Fin n, IsShortArrow (homOfLE (hu i))) →
      ∀ (M₀ : ModelCategory L), IsBousfieldReachableShort M₀ →
        IsBousfieldReachableShort (leftLocalization M₀ (single (chainHom u hu))) ∧
        IsBousfieldReachableShort (rightLocalization M₀ (single (chainHom u hu))) := by
    intro n; induction n with
    | zero =>
      intro u _ _ M₀ hM₀
      have h0 : chainHom u (fun i : Fin 0 ↦ Fin.elim0 i) = 𝟙 (u 0) := Subsingleton.elim _ _
      have hidW : single (𝟙 (u 0)) ≤ @weakEquivalences L _ M₀.categoryWithWeakEquivalences := by
        rw [single_le_iff]; let _ : ModelCategory L := M₀; exact mem_weakEquivalences (𝟙 (u 0))
      rw [h0, leftLocalization_eq_self_of_le M₀ hidW, rightLocalization_eq_self_of_le M₀ hidW]
      exact ⟨hM₀, hM₀⟩
    | succ n ih =>
      intro u hu hshort M₀ hM₀
      let u' : Fin (n + 1) → L := fun i ↦ u i.castSucc
      have hu' : ∀ i : Fin n, u' i.castSucc ≤ u' i.succ := fun i ↦ hu i.castSucc
      have hshort' : ∀ i : Fin n, IsShortArrow (homOfLE (hu' i)) := fun i ↦ hshort i.castSucc
      have hfac : chainHom u hu = chainHom u' hu' ≫ homOfLE (hu (Fin.last n)) :=
        Subsingleton.elim _ _
      have hcompL : leftLocalization M₀ (single (chainHom u hu)) =
          leftLocalization (leftLocalization M₀ (single (chainHom u' hu')))
            (single (homOfLE (hu (Fin.last n)))) := by
        rw [hfac]; exact leftLocalization_comp M₀ (chainHom u' hu') (homOfLE (hu (Fin.last n)))
      have hcompR : rightLocalization M₀ (single (chainHom u hu)) =
          rightLocalization (rightLocalization M₀ (single (chainHom u' hu')))
            (single (homOfLE (hu (Fin.last n)))) := by
        rw [hfac]; exact rightLocalization_comp M₀ (chainHom u' hu') (homOfLE (hu (Fin.last n)))
      rw [hcompL, hcompR]
      obtain ⟨ihL, ihR⟩ := ih u' hu' hshort' M₀ hM₀
      exact ⟨.left _ (hshort (Fin.last n)) ihL, .right _ (hshort (Fin.last n)) ihR⟩
  induction h with
  | discrete => exact .discrete
  | left f _ ih =>
    obtain ⟨n, u, hu, hu0, hulast, hshort⟩ := exists_shortArrow_chain f.le
    have hsing : single f = single (chainHom u hu) := by
      subst hu0 hulast; rw [Subsingleton.elim f (chainHom u hu)]
    rw [hsing]; exact (hchain u hu hshort _ ih).1
  | right f _ ih =>
    obtain ⟨n, u, hu, hu0, hulast, hshort⟩ := exists_shortArrow_chain f.le
    have hsing : single f = single (chainHom u hu) := by
      subst hu0 hulast; rw [Subsingleton.elim f (chainHom u hu)]
    rw [hsing]; exact (hchain u hu hshort _ ih).2

/-- Three-way equivalence for Bousfield reachability on a finite bounded lattice. -/
theorem isBousfieldReachable_iff_short [BoundedOrder L] (M : ModelCategory L) :
    IsBousfieldReachable M ↔ IsBousfieldReachableShort M :=
  (isBousfieldReachable_iff_single M).trans (isBousfieldReachableSingle_iff_short M)

/-! ### Part 4: The Golden Arrows Theorem -/

/-- Maximal elements of the `W`-connected component of `v` in a poset `P` (`T_W(u → v)`). -/
@[expose]
def goldenTargetSet {P : Type*} [Preorder P] (W : MorphismProperty P) (v : P) : Set P :=
  { t : P | ObjEqv W v t ∧ ∀ y : P, ObjEqv W v y → t ≤ y → t = y }

/-- Maximal elements `s` of the `W`-connected component of `u` lying below some element of
`goldenTargetSet W v` (`S_W(u → v)`). -/
@[expose]
def goldenSourceSet {P : Type*} [Preorder P] (W : MorphismProperty P) (u v : P) : Set P :=
  { s : P | ObjEqv W u s ∧ (∃ t ∈ goldenTargetSet W v, s ≤ t) ∧
    ∀ z : P, ObjEqv W u z → (∃ t' ∈ goldenTargetSet W v, z ≤ t') → s ≤ z → s = z }

/-- The set of **Golden Arrows** `goldenArrows W W'` associated to a pair of morphism properties
`W ≤ W'` on a poset `P`: morphisms `s ⟶ t` with `s ∈ S_W(u → v)` and `t ∈ T_W(u → v)` for some
short arrow `u ⟶ v` in `W' \ W`. -/
def goldenArrows {P : Type*} [PartialOrder P] (W W' : MorphismProperty P) : MorphismProperty P :=
  fun s t _ ↦ ∃ (u v : P) (huv : u ≤ v),
    IsShortArrow (homOfLE huv) ∧ W' (homOfLE huv) ∧ ¬ W (homOfLE huv) ∧
      s ∈ goldenSourceSet W u v ∧ t ∈ goldenTargetSet W v

lemma goldenArrows_def {P : Type*} [PartialOrder P] (W W' : MorphismProperty P)
    {s t : P} (f : s ⟶ t) :
    goldenArrows W W' f =
      ∃ (u v : P) (huv : u ≤ v),
        IsShortArrow (homOfLE huv) ∧ W' (homOfLE huv) ∧ ¬ W (homOfLE huv) ∧
          s ∈ goldenSourceSet W u v ∧ t ∈ goldenTargetSet W v := by rfl

omit [Finite L] in
/-- Every Golden Arrow belongs to `M'.trivialFibrationTransfer` whenever `M` and `M'` share the
same fibrations and `weakEquivalences M ≤ weakEquivalences M'`. -/
theorem goldenArrows_le_trivialFibrations (M M' : ModelCategory L)
    (hFib : @fibrations L _ M'.categoryWithFibrations = @fibrations L _ M.categoryWithFibrations)
    (hWW' : @weakEquivalences L _ M.categoryWithWeakEquivalences ≤
      @weakEquivalences L _ M'.categoryWithWeakEquivalences) :
    goldenArrows (@weakEquivalences L _ M.categoryWithWeakEquivalences)
        (@weakEquivalences L _ M'.categoryWithWeakEquivalences) ≤
      (ModelCategory.trivialFibrationTransfer M').toMorphismProperty := by
  intro s t f ⟨u, v, huv, _, hσW', _, hs, ht⟩
  have hstW' : @weakEquivalences L _ M'.categoryWithWeakEquivalences s t f := by
    let _ : ModelCategory L := M'
    exact (weakEquivalence_of_objEqv
      ((hs.1.symm.mono hWW').trans
        ((ObjEqv.of_hom (homOfLE huv) hσW').trans (ht.1.mono hWW'))) f).mem
  let _ : ModelCategory L := M
  refine ⟨?_, hstW'⟩
  rw [hFib, ← trivialCofibrations_rlp L]
  intro a b i hiAC
  rw [hasLiftingProperty_iff_le]
  intro has hbt
  let d := factorizationData (trivialCofibrations L) (fibrations L) f
  have hZeq : s = d.Z := hs.2.2 d.Z (hs.1.trans (ObjEqv.of_hom d.i d.hi.2))
    ⟨t, ht, d.p.le⟩ d.i.le
  rw [hZeq] at has
  have hpFib : (trivialCofibrations L).rlp d.p := by rw [trivialCofibrations_rlp L]; exact d.hp
  exact hZeq ▸ (hasLiftingProperty_iff_le i d.p).mp (hpFib i hiAC) has hbt

/-- **Golden Arrows Theorem** (Carnero Bravo–Goyal–Martínez Alberga–Ng–Roitzheim–Tolosa):
for any two closed model category structures `M` and `M'` on a finite bounded lattice `L` sharing
the same fibrations and satisfying `weakEquivalences M ≤ weakEquivalences M'`, the acyclic
fibrations of `M'` are generated as a transfer system by the acyclic fibrations of `M` together
with the Golden Arrows. -/
theorem trivialFibrationTransfer_eq_transferClosure_sup_goldenArrows (M M' : ModelCategory L)
    (hFib : @fibrations L _ M'.categoryWithFibrations = @fibrations L _ M.categoryWithFibrations)
    (hWW' : @weakEquivalences L _ M.categoryWithWeakEquivalences ≤
      @weakEquivalences L _ M'.categoryWithWeakEquivalences) :
    ModelCategory.trivialFibrationTransfer M' =
      ModelCategory.trivialFibrationTransfer M ⊔
        transferClosure (goldenArrows (@weakEquivalences L _ M.categoryWithWeakEquivalences)
          (@weakEquivalences L _ M'.categoryWithWeakEquivalences)) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let W := @weakEquivalences L _ M.categoryWithWeakEquivalences
  let W' := @weakEquivalences L _ M'.categoryWithWeakEquivalences
  let G : TransferSubcategory L :=
    ModelCategory.trivialFibrationTransfer M ⊔ transferClosure (goldenArrows W W')
  refine le_antisymm ?_
    (sup_le (inf_le_inf hFib.ge hWW')
      ((transferClosure_le_iff _ _).mpr (goldenArrows_le_trivialFibrations M M' hFib hWW')))
  let rankAbove : L → ℕ := fun x ↦ Fintype.card { z : L // x ≤ z }
  have hrank_lt : ∀ {x y : L}, x < y → rankAbove y < rankAbove x := by
    intro x y hxy
    refine Fintype.card_lt_of_injective_not_surjective
      (fun z : { z : L // y ≤ z } ↦ (⟨z.1, hxy.le.trans z.2⟩ : { z : L // x ≤ z }))
      (fun a b h ↦ Subtype.ext (congrArg (fun s : { z : L // x ≤ z } ↦ s.1) h)) fun hsurj ↦ ?_
    obtain ⟨⟨z, hyz⟩, hzx⟩ := hsurj ⟨x, le_rfl⟩
    have hxz : x = z := (congrArg (fun s : { z : L // x ≤ z } ↦ s.1) hzx).symm
    exact hxy.not_ge (hxz ▸ hyz)
  have hind : ∀ (n : ℕ) (x y : L), rankAbove x = n → ∀ (hxy : x ≤ y),
      (ModelCategory.trivialFibrationTransfer M').toMorphismProperty (homOfLE hxy) →
      G.toMorphismProperty (homOfLE hxy) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y hrank hxy ⟨hfFib', hfW'⟩
      by_cases hfW : W (homOfLE hxy)
      · exact (TransferSubcategory.le_def.mp
          (le_sup_left : ModelCategory.trivialFibrationTransfer M ≤ G))
          (homOfLE hxy) ⟨hFib ▸ hfFib', hfW⟩
      · have hx_lt_y : x < y := lt_of_le_of_ne hxy fun hEq ↦ by
          subst hEq; exact hfW (by
            rw [Subsingleton.elim (homOfLE le_rfl) (𝟙 x)]
            let _ : ModelCategory L := M; exact mem_weakEquivalences (𝟙 x))
        let Sx : Finset L := Finset.univ.filter fun w' : L ↦ x ≤ w' ∧ w' ≤ y ∧ ObjEqv W x w'
        obtain ⟨w, hwSx, hwmax⟩ := Sx.exists_maximal
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl, hxy, .refl W x⟩⟩
        obtain ⟨_, hxw, hwy, hxw_eqv⟩ := Finset.mem_filter.mp hwSx
        by_cases hxw_lt : x < w
        · have hxw_W : W (homOfLE hxw) := by
            dsimp only [W]; let _ : ModelCategory L := M
            exact (weakEquivalence_of_objEqv hxw_eqv (homOfLE hxw)).mem
          let _ : ModelCategory L := M
          let d₁ := factorizationData (trivialCofibrations L) (fibrations L) (homOfLE hxw)
          have hFib_xy : fibrations L (homOfLE hxy) := hFib ▸ hfFib'
          have hZ1 : d₁.Z = x := le_antisymm
            (by rw [← trivialCofibrations_rlp L] at hFib_xy
                exact (hasLiftingProperty_iff_le d₁.i (homOfLE hxy)).mp
                  (hFib_xy d₁.i d₁.hi) le_rfl (d₁.p.le.trans hwy))
            d₁.i.le
          have hAF_xw :
              (ModelCategory.trivialFibrationTransfer M).toMorphismProperty (homOfLE hxw) := by
            refine ⟨?_, hxw_W⟩
            have hfac₁ : homOfLE hxw = eqToHom hZ1.symm ≫ d₁.p := Subsingleton.elim _ _
            rw [← trivialCofibrations_rlp L]
            exact hfac₁.symm ▸ (trivialCofibrations L).rlp.comp_mem _ _
              (IsTransfer.isomorphisms_le _ _ inferInstance)
              (by rw [trivialCofibrations_rlp L]; exact d₁.hp)
          have hG_xw : G.toMorphismProperty (homOfLE hxw) :=
            (TransferSubcategory.le_def.mp
              (le_sup_left : ModelCategory.trivialFibrationTransfer M ≤ G)) _ hAF_xw
          let d₂ := factorizationData (trivialCofibrations L) (fibrations L) (homOfLE hwy)
          have hz₂Sx : d₂.Z ∈ Sx := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hxw.trans d₂.i.le, d₂.p.le,
              hxw_eqv.trans (ObjEqv.of_hom d₂.i d₂.hi.2)⟩
          have hz₂_eq_w : d₂.Z = w := le_antisymm (hwmax hz₂Sx d₂.i.le) d₂.i.le
          have hFib_wy : fibrations L (homOfLE hwy) := by
            have hfac₂ : homOfLE hwy = eqToHom hz₂_eq_w.symm ≫ d₂.p := Subsingleton.elim _ _
            rw [← trivialCofibrations_rlp L]
            exact hfac₂.symm ▸ (trivialCofibrations L).rlp.comp_mem _ _
              (IsTransfer.isomorphisms_le _ _ inferInstance)
              (by rw [trivialCofibrations_rlp L]; exact d₂.hp)
          have hW'_wy : W' (homOfLE hwy) := by
            let _ : ModelCategory L := M'
            have hfac_xy : homOfLE hxy = homOfLE hxw ≫ homOfLE hwy := Subsingleton.elim _ _
            exact of_comp_right (homOfLE hxw) (homOfLE hwy) (hfac_xy ▸ hfW')
          have hG_wy : G.toMorphismProperty (homOfLE hwy) :=
            ih (rankAbove w) (hrank ▸ hrank_lt hxw_lt) w y rfl hwy
              ⟨hFib.symm ▸ hFib_wy, hW'_wy⟩
          rw [Subsingleton.elim (homOfLE hxy) (homOfLE hxw ≫ homOfLE hwy)]
          exact G.toMorphismProperty.comp_mem _ _ hG_xw hG_wy
        · have hw_eq_x : w = x := (eq_of_le_of_not_lt hxw hxw_lt).symm
          subst w
          obtain ⟨m, u, hu, hu0, hulast, hshort⟩ := exists_shortArrow_chain hx_lt_y.le
          rcases m with _ | m
          · exact False.elim (hx_lt_y.ne (hu0.symm.trans hulast))
          let u₁ : L := u 1
          have hxu₁_cov : x ⋖ u₁ := by
            have hs0 := hshort 0
            rw [isShortArrow_homOfLE_iff (hu 0)] at hs0
            exact hu0 ▸ hs0
          have hu₁y : u₁ ≤ y :=
            (Fin.monotone_iff_le_succ.mpr hu (Nat.succ_le_succ (Nat.zero_le m))).trans hulast.le
          have hσ_short : IsShortArrow (homOfLE hxu₁_cov.le) :=
            (isShortArrow_homOfLE_iff hxu₁_cov.le).mpr hxu₁_cov
          have hσ_W' : W' (homOfLE hxu₁_cov.le) := by
            let _ : ModelCategory L := M'
            have hfac_xy : homOfLE hxy = homOfLE hxu₁_cov.le ≫ homOfLE hu₁y := Subsingleton.elim _ _
            exact of_comp_left (homOfLE hxu₁_cov.le) (homOfLE hu₁y) (hfac_xy ▸ hfW')
          have hσ_not_W : ¬ W (homOfLE hxu₁_cov.le) := fun hWσ ↦ hxu₁_cov.lt.not_ge (hwmax
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu₁_cov.le, hu₁y, ObjEqv.of_hom _ hWσ⟩)
            hxu₁_cov.le)
          let Vt : Finset L := Finset.univ.filter fun y' : L ↦ ObjEqv W u₁ y' ∧ u₁ ≤ y'
          obtain ⟨t₀, ht₀Vt, ht₀max⟩ := Vt.exists_maximal
            ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl W u₁, le_rfl⟩⟩
          obtain ⟨_, ht₀_eqv, hu₁t₀⟩ := Finset.mem_filter.mp ht₀Vt
          have ht₀_target : t₀ ∈ goldenTargetSet W u₁ :=
            ⟨ht₀_eqv, fun y' hy' ht₀y' ↦ le_antisymm ht₀y'
              (ht₀max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy', hu₁t₀.trans ht₀y'⟩) ht₀y')⟩
          let Us : Finset L := Finset.univ.filter fun z : L ↦
            ObjEqv W x z ∧ (∃ t' ∈ goldenTargetSet W u₁, z ≤ t') ∧ x ≤ z
          obtain ⟨s, hsUs, hsmax⟩ := Us.exists_maximal ⟨x, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, .refl W x, ⟨t₀, ht₀_target, hxu₁_cov.le.trans hu₁t₀⟩, le_rfl⟩⟩
          obtain ⟨_, hs_eqv, ⟨t, ht_target, hst⟩, hxs⟩ := Finset.mem_filter.mp hsUs
          have hs_source : s ∈ goldenSourceSet W x u₁ :=
            ⟨hs_eqv, ⟨t, ht_target, hst⟩, fun z hz hzt hsz ↦ le_antisymm hsz
              (hsmax (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hzt, hxs.trans hsz⟩) hsz)⟩
          have hG_st : G.toMorphismProperty (homOfLE hst) :=
            (TransferSubcategory.le_def.mp (le_sup_right : transferClosure (goldenArrows W W') ≤ G))
              _ (le_transferClosure _ _ ⟨x, u₁, hxu₁_cov.le, hσ_short, hσ_W', hσ_not_W,
                hs_source, ht_target⟩)
          let _ : ModelCategory L := M
          let qu₁ := factorizationData (cofibrations L) (trivialFibrations L) (initial.to u₁)
          have hqu₁_cof : IsCofibrant qu₁.Z := by
            rw [isCofibrant_iff_of_isInitial qu₁.i initialIsInitial]; infer_instance
          let ft := factorizationData (trivialCofibrations L) (fibrations L) (terminal.from t)
          have hft_eq_t : ft.Z = t :=
            (ht_target.2 ft.Z (ht_target.1.trans (ObjEqv.of_hom ft.i ft.hi.2)) ft.i.le).symm
          have ht_fib : IsFibrant t :=
            hft_eq_t ▸ (isFibrant_iff_of_isTerminal ft.p terminalIsTerminal).mpr ⟨ft.hp⟩
          have hqu₁_le_t : qu₁.Z ≤ t := by
            dsimp only [W] at ht_target
            exact le_of_objEqv_of_isCofibrant_of_isFibrant
              ((ObjEqv.of_hom qu₁.p qu₁.hp.2).trans ht_target.1)
          have hqu₁_not_le_x : ¬ qu₁.Z ≤ x := by
            intro hle
            have hfac_qu₁ : qu₁.p = homOfLE hle ≫ homOfLE hxu₁_cov.le := Subsingleton.elim _ _
            exact hσ_not_W (of_comp_right (homOfLE hle) (homOfLE hxu₁_cov.le)
              (hfac_qu₁ ▸ qu₁.hp.2))
          have hsup_eq_u₁ : qu₁.Z ⊔ x = u₁ :=
            (hxu₁_cov.eq_or_eq le_sup_right (sup_le qu₁.p.le hxu₁_cov.le)).resolve_left fun hEq ↦
              hqu₁_not_le_x (le_sup_left.trans hEq.le)
          have hu₁_le_t : u₁ ≤ t := hsup_eq_u₁ ▸ sup_le hqu₁_le_t (hxs.trans hst)
          have hpb_G : G.toMorphismProperty (homOfLE (le_inf inf_le_right (inf_le_left.trans hst) :
              s ⊓ y ≤ y ⊓ t)) :=
            G.toMorphismProperty.pullbacks_le _ (pullbacks_monotone
              (single_le_iff G.toMorphismProperty _ |>.mpr hG_st) _
              ((pullbacks_homOfLE_iff _ _).mpr ⟨s, t, hst, prop_single _, inf_le_right,
                by rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hst)]⟩))
          have hs_inf_y_eq_x : s ⊓ y = x := by
            have hxs_W : W (homOfLE hxs) := by
              dsimp only [W]; let _ : ModelCategory L := M
              exact (weakEquivalence_of_objEqv hs_eqv (homOfLE hxs)).mem
            have hfac_xs : homOfLE hxs = homOfLE (le_inf hxs hxy) ≫ homOfLE inf_le_left :=
              Subsingleton.elim _ _
            have hW_x_sy : W (homOfLE (le_inf hxs hxy)) :=
              of_comp_left (homOfLE (le_inf hxs hxy)) (homOfLE inf_le_left) (hfac_xs ▸ hxs_W)
            exact le_antisymm
              (hwmax (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, le_inf hxs hxy, inf_le_right, ObjEqv.of_hom _ hW_x_sy⟩)
                (le_inf hxs hxy))
              (le_inf hxs hxy)
          have hG_x_yt : G.toMorphismProperty
              (homOfLE (hs_inf_y_eq_x ▸ (le_inf inf_le_right (inf_le_left.trans hst) :
                s ⊓ y ≤ y ⊓ t))) :=
            hs_inf_y_eq_x ▸ hpb_G
          have hu₁_le_yt : u₁ ≤ y ⊓ t := le_inf hu₁y hu₁_le_t
          have hyt_le_y : y ⊓ t ≤ y := inf_le_left
          have hW'_yt_y : W' (homOfLE hyt_le_y) := by
            let _ : ModelCategory L := M'
            have hfac_xy : homOfLE hxy =
                homOfLE (hxu₁_cov.le.trans hu₁_le_yt) ≫ homOfLE hyt_le_y := Subsingleton.elim _ _
            exact of_comp_right (homOfLE (hxu₁_cov.le.trans hu₁_le_yt)) (homOfLE hyt_le_y)
              (hfac_xy ▸ hfW')
          have hFib_yt_y : fibrations L (homOfLE hyt_le_y) := by
            rw [← trivialCofibrations_rlp L]; intro a b i hiAC; rw [hasLiftingProperty_iff_le]
            intro hayt hby
            have hpo : trivialCofibrations L (homOfLE (le_sup_left : t ≤ t ⊔ b)) :=
              (trivialCofibrations L).pushouts_le _
                ((pushouts_homOfLE_iff _ _).mpr ⟨a, b, i.le, hiAC, hayt.trans inf_le_right, rfl⟩)
            have htb_eq_t : t ⊔ b = t :=
              (ht_target.2 (t ⊔ b) (ht_target.1.trans (ObjEqv.of_hom _ hpo.2)) le_sup_left).symm
            exact le_inf hby (le_sup_right.trans htb_eq_t.le)
          have hG_yt_y : G.toMorphismProperty (homOfLE hyt_le_y) :=
            ih (rankAbove (y ⊓ t)) (hrank ▸ hrank_lt (lt_of_lt_of_le hxu₁_cov.lt hu₁_le_yt))
              (y ⊓ t) y rfl hyt_le_y ⟨hFib.symm ▸ hFib_yt_y, hW'_yt_y⟩
          rw [Subsingleton.elim (homOfLE hxy)
            (homOfLE (hs_inf_y_eq_x ▸ (le_inf inf_le_right (inf_le_left.trans hst) :
              s ⊓ y ≤ y ⊓ t)) ≫ homOfLE hyt_le_y)]
          exact G.toMorphismProperty.comp_mem _ _ hG_x_yt hG_yt_y
  intro x y f hf
  rw [Subsingleton.elim f (homOfLE f.le)]
  exact hind (rankAbove x) x y rfl f.le (Subsingleton.elim f (homOfLE f.le) ▸ hf)

/-- **Golden Arrows formula for right Bousfield localization**: for any closed model category
structure `M` on a finite bounded lattice `L` and any morphism property `S`,
`R_S(M).trivialFibrationTransfer` is generated by `M.trivialFibrationTransfer` and the Golden
Arrows `goldenArrows W R_S(W)`. -/
theorem rightLocalization_trivialFibrationTransfer (M : ModelCategory L) (S : MorphismProperty L) :
    ModelCategory.trivialFibrationTransfer (rightLocalization M S) =
      ModelCategory.trivialFibrationTransfer M ⊔
        transferClosure (goldenArrows (@weakEquivalences L _ M.categoryWithWeakEquivalences)
          (@weakEquivalences L _
            (rightLocalization M S).categoryWithWeakEquivalences)) :=
  trivialFibrationTransfer_eq_transferClosure_sup_goldenArrows M (rightLocalization M S)
    (rightLocalization_fibrations M S) (weakEquivalences_le_rightLocalization M S)

end FiniteBoundedLatticeBousfield
end PaperLib.HomotopicalAlgebra
