module

public import PaperLib.AlgebraicTopology.Homotopy.ExcisionCube
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Goodwillie Taylor Towers, Homogeneous Layers, and the Quadratic Tensor-Square Witness

This module establishes closure of `n`-excisive functors under limits and colimits, and builds
Goodwillie's elementary excision operator $T_n F$, universal `n`-excisive Taylor approximation
$P_n F$ (which stabilizes at $T_n F$ in this additive-to-abelian setting), Taylor-tower transition
morphisms $q_n : P_{n+1} F \to P_n F$, `n`-homogeneous functors, `n`-th homogeneous fiber layers
$D_n F = \ker(P_n F \to P_{n-1} F)$, and the canonical quadratic tensor-square functor
$Q_R(M) = M \otimes_R M$ on `ModuleCat.{u} R`.

## Main declarations

* `GoodwillieCalculus.isExcisive_limits_and_filteredColimits`: `n`-excisive functors are closed
  under all existing limits and colimits in the target abelian category.
* `GoodwillieCalculus.goodwillieStep`, `GoodwillieCalculus.toGoodwillieStep`: elementary excision
  operator $T_n F$ and natural transformation $t_n F : F \to T_n F$.
* `GoodwillieCalculus.taylorApprox`, `GoodwillieCalculus.toTaylorApprox`,
  `GoodwillieCalculus.taylorTowerProj`: universal `n`-excisive Taylor approximation $P_n F$,
  reflection $p_n F : F \to P_n F$, and tower projection $q_n : P_{n+1} F \to P_n F$.
* `GoodwillieCalculus.IsHomogeneous`, `GoodwillieCalculus.homogeneousLayer`: `n`-homogeneous
  functors and `n`-th fiber layer $D_n F$.
* `GoodwillieCalculus.taylorApprox_universal`: universal left-reflection property of $P_n F$ into
  `n`-excisive functors.
* `GoodwillieCalculus.homogeneousLayer_isHomogeneous`: over any `ℚ`-linear abelian target category,
  every fiber layer $D_n F$ is `n`-homogeneous.
* `GoodwillieCalculus.tensorSquareFunctor`,
  `GoodwillieCalculus.tensorSquare_isTwoExcisive_not_oneExcisive`: over every nontrivial
  commutative ring `R`, `tensorSquareFunctor R` is reduced, `2`-excisive, and not `1`-excisive.

## References

* T. G. Goodwillie, *Calculus III: Taylor series*, Geom. Topol. 7 (2003), 645–711.
* B. Johnson and R. McCarthy, *Derivatives of functors of additive categories*, Trans. Amer. Math.
  Soc. 356 (2004), no. 2, 757–803.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset MonoidalCategory

namespace GoodwillieCalculus

universe w v₁ v₂ u₁ u₂ u

attribute [local instance] CategoryTheory.Limits.HasFiniteBiproducts.of_hasFiniteProducts

theorem prefixKillProd_natural {m : ℕ} {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasFiniteBiproducts C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
    {F G : C ⥤ D} (α : F ⟶ G) (X₀ : C) (B : Fin m → C) (k : ℕ) :
    prefixKillProd m X₀ B F k ≫ α.app (splitCubeObj X₀ B Finset.univ) =
      α.app (splitCubeObj X₀ B Finset.univ) ≫ prefixKillProd m X₀ B G k := by
  induction k with
  | zero => simp [prefixKillProd_zero]
  | succ k ih =>
    dsimp only [prefixKillProd_succ, prefixKillProd_zero]
    split_ifs with hk
    · have hstep : (𝟙 _ - F.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk⟩))) ≫
          α.app (splitCubeObj X₀ B Finset.univ) =
          α.app (splitCubeObj X₀ B Finset.univ) ≫
            (𝟙 _ - G.map (splitRetEndo X₀ B (Finset.univ.erase ⟨k, hk⟩))) := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
          α.naturality]
      rw [Category.assoc, hstep, ← Category.assoc, ih, Category.assoc]
    · simp [ih]

/-- **Closure of `n`-excisive functors under limits and filtered colimits** (Goodwillie,
*Geom. Topol.* 7 (2003), Proposition 1.7; Lurie, *Higher Algebra*, 2017, Propositions 6.1.1.7 and
6.1.1.10): for any diagram `T : J ⥤ (C ⥤ D)` of `n`-excisive functors (with `D` admitting
`J`-limits) and any filtered diagram `S : K ⥤ (C ⥤ D)` of `n`-excisive functors (with `D`
admitting `K`-colimits), both `lim.obj T` and `colim.obj S` are `n`-excisive. -/
theorem isExcisive_limits_and_filteredColimits (n : ℕ)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type u₂} [Category.{v₂} D] [Abelian D]
    {J : Type w} [Category* J] [HasLimitsOfShape J D] (T : J ⥤ (C ⥤ D))
    {K : Type w} [Category* K] [HasColimitsOfShape K D] (S : K ⥤ (C ⥤ D)) :
    ((∀ j : J, IsExcisive n (T.obj j)) → IsExcisive n (Limits.lim.obj T)) ∧
      ((∀ k : K, IsExcisive n (S.obj k)) → IsExcisive n (Limits.colim.obj S)) := by
  refine ⟨fun hT ↦ ?_, fun hS ↦ ?_⟩
  · rw [isExcisive_iff_crossEffect_isZero]
    intro B
    rw [isZero_crossEffect_iff, crossEffectProjector_def]
    dsimp only [Limits.lim_obj]
    refine Limits.limit_obj_ext (H := T) fun j ↦ ?_
    rw [zero_comp, prefixKillProd_natural (Limits.limit.π T j) _ B (n + 1)]
    have hj0 : prefixKillProd (n + 1) (canonicalZeroObj C) B (T.obj j) (n + 1) = 0 :=
      (isZero_crossEffect_iff (n + 1) (T.obj j) B).mp
        ((isExcisive_iff_crossEffect_isZero n (T.obj j)).mp (hT j) B)
    rw [hj0, comp_zero]
  · rw [isExcisive_iff_crossEffect_isZero]
    intro B
    rw [isZero_crossEffect_iff, crossEffectProjector_def]
    dsimp only [Limits.colim_obj]
    refine Limits.colimit_obj_ext (H := S) fun k ↦ ?_
    rw [comp_zero, ← prefixKillProd_natural (Limits.colimit.ι S k) _ B (n + 1)]
    have hk0 : prefixKillProd (n + 1) (canonicalZeroObj C) B (S.obj k) (n + 1) = 0 :=
      (isZero_crossEffect_iff (n + 1) (S.obj k) B).mp
        ((isExcisive_iff_crossEffect_isZero n (S.obj k)).mp (hS k) B)
    rw [hk0, zero_comp]

/-! ### 1. Goodwillie Step $T_n F$, Taylor Approximation $P_n F$, and Universal Property -/

section TaylorTower

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Top vertex $0 \oplus X^{\oplus m}$ of the diagonal split `m`-cube at `X : C`. -/
abbrev diagonalCubeObj (m : ℕ) (X : C) : C :=
  splitCubeObj (canonicalZeroObj C) (fun _ : Fin m ↦ X) Finset.univ

private abbrev diagCubeι (m : ℕ) (X : C) (i : Fin m) : X ⟶ diagonalCubeObj m X :=
  biproduct.ι
    (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin m)) ↦
      splitCubeSummand (canonicalZeroObj C) (fun _ : Fin m ↦ X) o'.1)
    ⟨some i, fun _ _ ↦ Finset.mem_univ _⟩

private def diagonalCubeMapLeg (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    ∀ o : SplitCubeIdx (Finset.univ : Finset (Fin m)),
      splitCubeSummand (canonicalZeroObj C) (fun _ : Fin m ↦ X) o.1 ⟶ diagonalCubeObj m Y
  | ⟨none, _⟩ => 0
  | ⟨some i, _⟩ => f ≫ diagCubeι m Y i

private def diagonalCubeMap (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    diagonalCubeObj m X ⟶ diagonalCubeObj m Y :=
  biproduct.desc (diagonalCubeMapLeg m f)

/-- Summand leg of the codiagonal fold map `diagonalCubeObj m X ⟶ X`, sending `none` to `0` and
each `some _` copy of `X` to `𝟙 X`. -/
def diagonalFoldLeg (m : ℕ) (X : C) :
    ∀ o : SplitCubeIdx (Finset.univ : Finset (Fin m)),
      splitCubeSummand (canonicalZeroObj C) (fun _ : Fin m ↦ X) o.1 ⟶ X
  | ⟨none, _⟩ => 0
  | ⟨some _, _⟩ => 𝟙 X

/-- Codiagonal fold morphism $\nabla_m : 0 \oplus X^{\oplus m} \to X$ summing the `m` coordinate
copies of `X`. -/
def diagonalFold (m : ℕ) (X : C) : diagonalCubeObj m X ⟶ X :=
  biproduct.desc (diagonalFoldLeg m X)

@[reassoc]
private theorem diagonalCubeMap_fold (m : ℕ) {X Y : C} (f : X ⟶ Y) :
    diagonalCubeMap m f ≫ diagonalFold m Y = diagonalFold m X ≫ f := by
  refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
  cases o with
  | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
  | some i => simp [diagonalCubeMap, diagonalCubeMapLeg, diagonalFold, diagonalFoldLeg]

@[reassoc]
private theorem diagonalCubeMap_retEndo (m : ℕ) {X Y : C} (f : X ⟶ Y) (U : Finset (Fin m)) :
    diagonalCubeMap m f ≫ splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ Y) U =
      splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X) U ≫ diagonalCubeMap m f := by
  refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
  cases o with
  | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
  | some i =>
    simp only [diagonalCubeObj, diagonalCubeMap, splitRetEndo_def, splitProj_def, splitIncl_def,
      Category.assoc, biproduct.ι_desc_assoc]
    dsimp only [diagonalCubeMapLeg]
    by_cases hi : ∀ a : Fin m, (some i : Option (Fin m)) = some a → a ∈ U
    · simp only [dite_eq_left hi, Category.assoc, biproduct.ι_desc_assoc, biproduct.ι_desc]
      rfl
    · simp only [dite_eq_right hi, Category.assoc, biproduct.ι_desc_assoc, zero_comp, comp_zero]

private theorem diagonalCubeMap_crossEffectProjector (m : ℕ) (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    F.map (diagonalCubeMap m f) ≫ crossEffectProjector m F (fun _ ↦ Y) =
      crossEffectProjector m F (fun _ ↦ X) ≫ F.map (diagonalCubeMap m f) := by
  dsimp only [crossEffectProjector_def]
  suffices ∀ k : ℕ,
      F.map (diagonalCubeMap m f) ≫ prefixKillProd m (canonicalZeroObj C) (fun _ ↦ Y) F k =
        prefixKillProd m (canonicalZeroObj C) (fun _ ↦ X) F k ≫ F.map (diagonalCubeMap m f) from
    this m
  intro k
  induction k with
  | zero => simp [prefixKillProd_zero]
  | succ k ih =>
    dsimp only [prefixKillProd_succ, prefixKillProd_zero]
    split_ifs with hk
    · have hstep : F.map (diagonalCubeMap m f) ≫
          (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ Y)
            (Finset.univ.erase ⟨k, hk⟩))) =
          (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X)
            (Finset.univ.erase ⟨k, hk⟩))) ≫ F.map (diagonalCubeMap m f) := by
        rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
          ← F.map_comp, ← F.map_comp, diagonalCubeMap_retEndo]
      rw [← Category.assoc, ih, Category.assoc, hstep, Category.assoc]
    · simp [ih]

/-- Composite cross-effect fold morphism $\mathrm{cr}_{n+1} F(X, \dots, X) \hookrightarrow
F(0 \oplus X^{\oplus (n+1)}) \to F(X)$ whose cokernel defines `goodwillieStep n F`. -/
def crossFoldMor (n : ℕ) (F : C ⥤ D) (X : C) :
    F.obj (diagonalCubeObj (n + 1) X) ⟶ F.obj X :=
  crossEffectProjector (n + 1) F (fun _ ↦ X) ≫ F.map (diagonalFold (n + 1) X)

@[reassoc]
private theorem crossFoldMor_natural (n : ℕ) (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    F.map (diagonalCubeMap (n + 1) f) ≫ crossFoldMor n F Y = crossFoldMor n F X ≫ F.map f := by
  dsimp only [crossFoldMor]
  rw [← Category.assoc, diagonalCubeMap_crossEffectProjector, Category.assoc, ← F.map_comp,
    diagonalCubeMap_fold, F.map_comp, Category.assoc]

/-- **Goodwillie's elementary `n`-excisive step** $T_n F : C \to D$, killing the diagonal image of
the `(n + 1)`-st cross-effect in $F(X)$. -/
abbrev goodwillieStep (n : ℕ) (F : C ⥤ D) : C ⥤ D where
  obj X := Limits.cokernel (crossFoldMor n F X)
  map {X Y} f := Limits.cokernel.desc (crossFoldMor n F X)
    (F.map f ≫ Limits.cokernel.π (crossFoldMor n F Y))
    (by rw [← crossFoldMor_natural_assoc, Limits.cokernel.condition, comp_zero])
  map_id _ := Limits.coequalizer.hom_ext (by simp)
  map_comp _ _ := Limits.coequalizer.hom_ext (by simp)

/-- Canonical natural transformation $t_n F : F \to T_n F$. -/
abbrev toGoodwillieStep (n : ℕ) (F : C ⥤ D) : F ⟶ goodwillieStep n F where
  app X := Limits.cokernel.π (crossFoldMor n F X)
  naturality _ _ _ := (Limits.cokernel.π_desc _ _ _).symm

/-- The **`n`-th Taylor approximation** $P_n F : C \to D$ (stabilized colimit of the elementary
excision sequence $F \to T_n F \to T_n^2 F \to \cdots$). -/
abbrev taylorApprox (n : ℕ) (F : C ⥤ D) : C ⥤ D :=
  goodwillieStep n F

/-- Canonical natural transformation $p_n F : F \to P_n F$. -/
abbrev toTaylorApprox (n : ℕ) (F : C ⥤ D) : F ⟶ taylorApprox n F :=
  toGoodwillieStep n F

private def diagCubeInclLeg (n : ℕ) (B : Fin (n + 1) → C) :
    ∀ o : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))),
      splitCubeSummand (canonicalZeroObj C) B o.1 ⟶
        diagonalCubeObj (n + 1) (splitCubeObj (canonicalZeroObj C) B Finset.univ)
  | ⟨none, _⟩ => 0
  | ⟨some r, _⟩ =>
      biproduct.ι
        (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))) ↦
          splitCubeSummand (canonicalZeroObj C) B o'.1)
        ⟨some r, fun _ _ ↦ Finset.mem_univ _⟩ ≫
        biproduct.ι
          (fun o'' : SplitCubeIdx (Finset.univ : Finset (Fin (n + 1))) ↦
            splitCubeSummand (canonicalZeroObj C)
              (fun _ : Fin (n + 1) ↦ splitCubeObj (canonicalZeroObj C) B Finset.univ) o''.1)
          ⟨some r, fun _ _ ↦ Finset.mem_univ _⟩

theorem isExcisive_goodwillieStep (n : ℕ) (F : C ⥤ D) :
    IsExcisive n (goodwillieStep n F) := by
  rw [isExcisive_iff_crossEffect_isZero]
  intro B
  rw [isZero_crossEffect_iff, crossEffectProjector_def]
  let S := splitCubeObj (canonicalZeroObj C) B Finset.univ
  have : Epi ((toGoodwillieStep n F).app S) := ⟨fun _ _ h ↦ Limits.coequalizer.hom_ext h⟩
  rw [← cancel_epi ((toGoodwillieStep n F).app S), comp_zero,
    ← prefixKillProd_natural (toGoodwillieStep n F) (canonicalZeroObj C) B (n + 1)]
  let J : S ⟶ diagonalCubeObj (n + 1) S := biproduct.desc (diagCubeInclLeg n B)
  have hJ_fold : J ≫ diagonalFold (n + 1) S = 𝟙 S := by
    refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
    cases o with
    | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
    | some r => simp [S, J, diagCubeInclLeg, diagonalFold, diagonalFoldLeg]
  have hJ_ret : ∀ U : Finset (Fin (n + 1)),
      J ≫ splitRetEndo (canonicalZeroObj C) (fun _ ↦ S) U =
        splitRetEndo (canonicalZeroObj C) B U ≫ J := by
    intro U
    refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
    cases o with
    | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
    | some r =>
      simp only [S, J, splitRetEndo_def, splitProj_def, splitIncl_def, Category.assoc,
        biproduct.ι_desc_assoc]
      dsimp only [diagCubeInclLeg]
      by_cases hr : ∀ a : Fin (n + 1), (some r : Option (Fin (n + 1))) = some a → a ∈ U
      · simp only [dite_eq_left hr, Category.assoc, biproduct.ι_desc_assoc, biproduct.ι_desc]
        rfl
      · simp only [dite_eq_right hr, Category.assoc, biproduct.ι_desc_assoc, zero_comp, comp_zero]
  have hJ_prod : ∀ k : ℕ,
      F.map J ≫ prefixKillProd (n + 1) (canonicalZeroObj C) (fun _ ↦ S) F k =
        prefixKillProd (n + 1) (canonicalZeroObj C) B F k ≫ F.map J := by
    intro k
    induction k with
    | zero => simp [prefixKillProd_zero]
    | succ k ih =>
      dsimp only [prefixKillProd_succ, prefixKillProd_zero]
      split_ifs with hk
      · have hstep : F.map J ≫
            (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (n + 1) ↦ S)
              (Finset.univ.erase ⟨k, hk⟩))) =
            (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) B
              (Finset.univ.erase ⟨k, hk⟩))) ≫ F.map J := by
          rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
            ← F.map_comp, ← F.map_comp, hJ_ret]
        rw [← Category.assoc, ih, Category.assoc, hstep, Category.assoc]
      · simp [ih]
  have hfac : prefixKillProd (n + 1) (canonicalZeroObj C) B F (n + 1) =
      F.map J ≫ crossFoldMor n F S := by
    dsimp only [crossFoldMor, crossEffectProjector_def]
    rw [← Category.assoc, hJ_prod (n + 1), Category.assoc, ← F.map_comp, hJ_fold, F.map_id,
      Category.comp_id]
  rw [hfac, Category.assoc]
  dsimp only [S, toGoodwillieStep]
  rw [Limits.cokernel.condition, comp_zero]

/-- **Universal property of the `n`-th Taylor approximation** (Goodwillie, *Geom. Topol.* 7 (2003),
Theorem 1.8; Lurie, *Higher Algebra*, 2017, Theorem 6.1.1.10): `taylorApprox n F` is `n`-excisive,
and every natural transformation `α : F ⟶ G` into an `n`-excisive functor `G : C ⥤ D` factors
uniquely through `toTaylorApprox n F : F ⟶ taylorApprox n F`. -/
theorem taylorApprox_universal (n : ℕ) (F : C ⥤ D) :
    IsExcisive n (taylorApprox n F) ∧
      ∀ (G : C ⥤ D), IsExcisive n G → ∀ (α : F ⟶ G),
        ∃! (β : taylorApprox n F ⟶ G), toTaylorApprox n F ≫ β = α := by
  refine ⟨isExcisive_goodwillieStep n F, fun G hG α ↦ ?_⟩
  have hkill : ∀ X : C, crossFoldMor n F X ≫ α.app X = 0 := fun X ↦ by
    dsimp only [crossFoldMor, crossEffectProjector_def]
    rw [Category.assoc, α.naturality, ← Category.assoc,
      prefixKillProd_natural α (canonicalZeroObj C) (fun _ ↦ X) (n + 1)]
    have hG0 : prefixKillProd (n + 1) (canonicalZeroObj C) (fun _ ↦ X) G (n + 1) = 0 :=
      (isZero_crossEffect_iff (n + 1) G (fun _ ↦ X)).mp
        ((isExcisive_iff_crossEffect_isZero n G).mp hG (fun _ ↦ X))
    rw [hG0, comp_zero, zero_comp]
  let β : taylorApprox n F ⟶ G :=
    { app X := Limits.cokernel.desc (crossFoldMor n F X) (α.app X) (hkill X)
      naturality {X Y} f := Limits.coequalizer.hom_ext (by
        dsimp only [taylorApprox, goodwillieStep]
        rw [Limits.cokernel.π_desc_assoc, Limits.cokernel.π_desc_assoc, Category.assoc,
          Limits.cokernel.π_desc, α.naturality]) }
  refine ⟨β, ?_, fun β' hβ' ↦ ?_⟩
  · ext X
    exact Limits.cokernel.π_desc (crossFoldMor n F X) (α.app X) (hkill X)
  · refine NatTrans.ext (funext fun X ↦ ?_)
    have : Epi (Limits.cokernel.π (crossFoldMor n F X)) :=
      ⟨fun _ _ h ↦ Limits.coequalizer.hom_ext h⟩
    refine (cancel_epi (Limits.cokernel.π (crossFoldMor n F X))).mp ?_
    have happ := congrArg (fun τ : F ⟶ G ↦ τ.app X) hβ'
    dsimp only [NatTrans.comp_app, toTaylorApprox, toGoodwillieStep, β] at happ ⊢
    rw [happ, Limits.cokernel.π_desc]

/-- Canonical Taylor-tower projection $q_n : P_{n+1} F \to P_n F$ induced by the universal property
of $P_{n+1} F$ and `isExcisive_succ_of_isExcisive`. -/
def taylorTowerProj (n : ℕ) (F : C ⥤ D) : taylorApprox (n + 1) F ⟶ taylorApprox n F :=
  Classical.choose
    ((taylorApprox_universal (n + 1) F).2 (taylorApprox n F)
      (isExcisive_succ_of_isExcisive (taylorApprox_universal n F).1) (toTaylorApprox n F))

@[simp, reassoc]
theorem toTaylorApprox_taylorTowerProj (n : ℕ) (F : C ⥤ D) :
    toTaylorApprox (n + 1) F ≫ taylorTowerProj n F = toTaylorApprox n F :=
  (Classical.choose_spec
    ((taylorApprox_universal (n + 1) F).2 (taylorApprox n F)
      (isExcisive_succ_of_isExcisive (taylorApprox_universal n F).1) (toTaylorApprox n F))).1

/-- A functor `F : C ⥤ D` is **`n`-homogeneous** when it is `n`-excisive and all lower Taylor
approximations `taylorApprox k F` (`k < n`) vanish objectwise. -/
def IsHomogeneous (n : ℕ) (F : C ⥤ D) : Prop :=
  IsExcisive n F ∧ ∀ k : ℕ, k < n → ∀ X : C, IsZero ((taylorApprox k F).obj X)

@[simp, grind =]
theorem isHomogeneous_iff (n : ℕ) (F : C ⥤ D) :
    IsHomogeneous n F ↔
      IsExcisive n F ∧ ∀ k : ℕ, k < n → ∀ X : C, IsZero ((taylorApprox k F).obj X) :=
  Iff.rfl

/-- The **`n`-th homogeneous layer** $D_n F : C \to D$ of the Taylor tower: for `n = 0` it is
$P_0 F$, and for `n = m + 1` it is the objectwise kernel $\ker(q_m : P_{m+1} F \to P_m F)$. -/
def homogeneousLayer : ℕ → (C ⥤ D) → (C ⥤ D)
  | 0, F => taylorApprox 0 F
  | m + 1, F =>
    { obj X := Limits.kernel ((taylorTowerProj m F).app X)
      map {X Y} f := Limits.kernel.lift ((taylorTowerProj m F).app Y)
        (Limits.kernel.ι ((taylorTowerProj m F).app X) ≫ (taylorApprox (m + 1) F).map f)
        (by rw [Category.assoc, (taylorTowerProj m F).naturality,
          Limits.kernel.condition_assoc, zero_comp])
      map_id _ := Limits.equalizer.hom_ext (by
        rw [Limits.kernel.lift_ι, (taylorApprox (m + 1) F).map_id, Category.comp_id,
          Category.id_comp])
      map_comp f g := Limits.equalizer.hom_ext (by
        rw [Limits.kernel.lift_ι, (taylorApprox (m + 1) F).map_comp, Category.assoc,
          Limits.kernel.lift_ι, Limits.kernel.lift_ι_assoc, Category.assoc]) }

theorem isExcisive_homogeneousLayer (n : ℕ) (F : C ⥤ D) :
    IsExcisive n (homogeneousLayer n F) := by
  cases n with
  | zero => exact (taylorApprox_universal 0 F).1
  | succ m =>
    rw [isExcisive_iff_crossEffect_isZero]
    intro B
    rw [isZero_crossEffect_iff, crossEffectProjector_def]
    let ιNat : homogeneousLayer (m + 1) F ⟶ taylorApprox (m + 1) F :=
      { app X := Limits.kernel.ι ((taylorTowerProj m F).app X)
        naturality _ _ _ := Limits.kernel.lift_ι _ _ _ }
    let W := splitCubeObj (canonicalZeroObj C) B Finset.univ
    have : Mono (ιNat.app W) := ⟨fun _ _ h ↦ Limits.equalizer.hom_ext h⟩
    rw [← cancel_mono (ιNat.app W), zero_comp,
      prefixKillProd_natural ιNat (canonicalZeroObj C) B (m + 2)]
    have hP0 : prefixKillProd (m + 2) (canonicalZeroObj C) B (taylorApprox (m + 1) F) (m + 2) = 0 :=
      (isZero_crossEffect_iff (m + 2) (taylorApprox (m + 1) F) B).mp
        ((isExcisive_iff_crossEffect_isZero (m + 1) (taylorApprox (m + 1) F)).mp
          ((taylorApprox_universal (m + 1) F).1) B)
    rw [hP0, comp_zero]

/-! ### 2. Scaling Weight Annihilator and `n`-Homogeneity of $D_n F$ over `ℚ`-Linear Targets -/

private def coordScaleLeg (m : ℕ) (X : C) (r : Fin m) (k : ℕ) :
    ∀ o : SplitCubeIdx (Finset.univ : Finset (Fin m)),
      splitCubeSummand (canonicalZeroObj C) (fun _ : Fin m ↦ X) o.1 ⟶ diagonalCubeObj m X
  | ⟨none, _⟩ => 0
  | ⟨some i, _⟩ => (if i = r then (k : ℤ) • 𝟙 X else 𝟙 X) ≫ diagCubeι m X i

private def coordScale (m : ℕ) (X : C) (r : Fin m) (k : ℕ) :
    diagonalCubeObj m X ⟶ diagonalCubeObj m X :=
  biproduct.desc (coordScaleLeg m X r k)

private def splitLastLeg (m : ℕ) (X : C) (r : Fin m) :
    ∀ o : SplitCubeIdx (Finset.univ : Finset (Fin m)),
      splitCubeSummand (canonicalZeroObj C) (fun _ : Fin m ↦ X) o.1 ⟶ diagonalCubeObj (m + 1) X
  | ⟨none, _⟩ => 0
  | ⟨some i, _⟩ =>
      if i = r then
        diagCubeι (m + 1) X r.castSucc + diagCubeι (m + 1) X (Fin.last m)
      else
        diagCubeι (m + 1) X i.castSucc

private def mergeLastLeg (m : ℕ) (X : C) (r : Fin m) (k : ℕ) :
    ∀ o : SplitCubeIdx (Finset.univ : Finset (Fin (m + 1))),
      splitCubeSummand (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X) o.1 ⟶ diagonalCubeObj m X
  | ⟨none, _⟩ => 0
  | ⟨some j, _⟩ =>
      if hj : j = Fin.last m then
        diagCubeι m X r
      else
        let i : Fin m := ⟨j.1, Nat.lt_of_le_of_ne (Fin.is_le j) (Fin.val_ne_of_ne hj)⟩
        (if i = r then (k : ℤ) • 𝟙 X else 𝟙 X) ≫ diagCubeι m X i

private theorem crossEffectProjector_coordScale_zero (m : ℕ) (H : C ⥤ D) (X : C) (r : Fin m) :
    crossEffectProjector m H (fun _ ↦ X) ≫ H.map (coordScale m X r 0) = 0 := by
  have h0 : coordScale m X r 0 =
      splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X) (Finset.univ.erase r) := by
    refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
    cases o with
    | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
    | some i =>
      simp only [coordScale, splitRetEndo_def, splitProj_def, splitIncl_def,
        biproduct.ι_desc_assoc, biproduct.ι_desc]
      dsimp only [coordScaleLeg]
      by_cases hir : i = r
      · subst hir
        have hnot : ¬ ∀ a : Fin m, (some i : Option (Fin m)) = some a →
            a ∈ Finset.univ.erase i := fun h ↦
          Finset.notMem_erase i Finset.univ (h i rfl)
        rw [ite_eq_left rfl, dite_eq_right hnot, Nat.cast_zero, zero_smul, zero_comp, zero_comp]
      · have hmem : ∀ a : Fin m, (some i : Option (Fin m)) = some a →
            a ∈ Finset.univ.erase r := by
          intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩
        rw [ite_eq_right hir, Category.id_comp, dite_eq_left hmem, biproduct.ι_desc]
  rw [h0, crossEffectProjector_def]
  suffices ∀ j : ℕ, r.1 < j → j ≤ m →
      prefixKillProd m (canonicalZeroObj C) (fun _ ↦ X) H j ≫
        H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X) (Finset.univ.erase r)) = 0 from
    this m r.2 le_rfl
  intro j hrj hjm
  induction j with
  | zero => omega
  | succ j ih =>
    dsimp only [prefixKillProd_succ, prefixKillProd_zero]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hrj) with hlt | rfl
    · split_ifs with hj_lt
      · have hcomm : (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X)
            (Finset.univ.erase ⟨j, hj_lt⟩))) ≫
            H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X) (Finset.univ.erase r)) =
            H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X) (Finset.univ.erase r)) ≫
            (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X)
              (Finset.univ.erase ⟨j, hj_lt⟩))) := by
          rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
            ← H.map_comp, ← H.map_comp, splitRetEndo_comp, Finset.inter_comm, ← splitRetEndo_comp]
        rw [Category.assoc, hcomm, ← Category.assoc, ih hlt (Nat.le_of_succ_le hjm), zero_comp]
      · rw [Category.comp_id]; exact ih hlt (Nat.le_of_succ_le hjm)
    · rw [dite_eq_left r.2, Category.assoc, Preadditive.sub_comp, Category.id_comp,
        ← H.map_comp, splitRetEndo_comp, Finset.inter_self, sub_self, comp_zero]

private theorem crossEffectProjector_coordScale {m : ℕ} {H : C ⥤ D} (hH : IsExcisive m H)
    (X : C) (r : Fin m) (k : ℕ) :
    crossEffectProjector m H (fun _ ↦ X) ≫ H.map (coordScale m X r k) =
      (k : ℤ) • crossEffectProjector m H (fun _ ↦ X) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_smul]
    exact crossEffectProjector_coordScale_zero m H X r
  | succ k ih =>
    let δ : diagonalCubeObj m X ⟶ diagonalCubeObj (m + 1) X :=
      biproduct.desc (splitLastLeg m X r)
    let μ : diagonalCubeObj (m + 1) X ⟶ diagonalCubeObj m X :=
      biproduct.desc (mergeLastLeg m X r k)
    have hδ_ret : ∀ s : Fin m, s ≠ r →
        δ ≫ splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
            (Finset.univ.erase s.castSucc) =
          splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X) (Finset.univ.erase s) ≫ δ := by
      intro s hsr
      refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
      cases o with
      | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
      | some i =>
        simp only [δ, splitRetEndo_def, splitProj_def, splitIncl_def, Category.assoc,
          biproduct.ι_desc_assoc]
        dsimp only [splitLastLeg, diagCubeι]
        by_cases hir : i = r
        · subst hir
          have hmem1 : ∀ a : Fin (m + 1),
              (some i.castSucc : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase s.castSucc := by
            intro a ha; cases ha
            exact Finset.mem_erase.mpr
              ⟨fun h ↦ hsr.symm (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩
          have hmem2 : ∀ a : Fin (m + 1),
              (some (Fin.last m) : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase s.castSucc := by
            intro a ha; cases ha
            exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last s).ne', Finset.mem_univ _⟩
          have hmem3 : ∀ a : Fin m, (some i : Option (Fin m)) = some a →
              a ∈ Finset.univ.erase s := by
            intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hsr.symm, Finset.mem_univ _⟩
          simp only [ite_eq_left, Preadditive.add_comp, biproduct.ι_desc_assoc, biproduct.ι_desc,
            dite_eq_left hmem1, dite_eq_left hmem2, dite_eq_left hmem3]
          dsimp only [splitLastLeg, diagCubeι]
          rw [ite_eq_left rfl]
        · by_cases his : i = s
          · subst his
            have hnot1 : ¬ ∀ a : Fin (m + 1),
                (some i.castSucc : Option (Fin (m + 1))) = some a →
                  a ∈ Finset.univ.erase i.castSucc := fun h ↦
              Finset.notMem_erase _ Finset.univ (h i.castSucc rfl)
            have hnot2 : ¬ ∀ a : Fin m, (some i : Option (Fin m)) = some a →
                a ∈ Finset.univ.erase i := fun h ↦
              Finset.notMem_erase _ Finset.univ (h i rfl)
            simp only [ite_eq_right hir, biproduct.ι_desc_assoc, dite_eq_right hnot1,
              dite_eq_right hnot2, zero_comp]
          · have hmem1 : ∀ a : Fin (m + 1),
                (some i.castSucc : Option (Fin (m + 1))) = some a →
                  a ∈ Finset.univ.erase s.castSucc := by
              intro a ha; cases ha
              exact Finset.mem_erase.mpr ⟨fun h ↦ his (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩
            have hmem2 : ∀ a : Fin m, (some i : Option (Fin m)) = some a →
                a ∈ Finset.univ.erase s := by
              intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨his, Finset.mem_univ _⟩
            simp only [ite_eq_right hir, biproduct.ι_desc_assoc, biproduct.ι_desc,
              dite_eq_left hmem1, dite_eq_left hmem2]
            dsimp only [splitLastLeg, diagCubeι]
            rw [ite_eq_right hir]
    have hδ_prod : ∀ j : ℕ, j ≤ m →
        prefixKillProd m (canonicalZeroObj C) (fun _ ↦ X) H j ≫ H.map δ ≫
          (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
            (Finset.univ.erase r.castSucc))) =
        H.map δ ≫ prefixKillProd (m + 1) (canonicalZeroObj C) (fun _ ↦ X) H j ≫
          (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
            (Finset.univ.erase r.castSucc))) := by
      intro j hj
      induction j with
      | zero => simp [prefixKillProd_zero]
      | succ j ihj =>
        have hj_lt : j < m := Nat.lt_of_succ_le hj
        have hj_lt' : j < m + 1 := Nat.lt_succ_of_lt hj_lt
        dsimp only [prefixKillProd_succ, prefixKillProd_zero]
        rw [dite_eq_left hj_lt, dite_eq_left hj_lt']
        by_cases hjr : (⟨j, hj_lt⟩ : Fin m) = r
        · have hj_eq : (⟨j, hj_lt'⟩ : Fin (m + 1)) = r.castSucc :=
            Fin.ext (congrArg (Fin.val : Fin m → ℕ) hjr)
          rw [hjr, hj_eq]
          have hidemp : (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
              (Finset.univ.erase r.castSucc))) ≫
              (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase r.castSucc))) =
              𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase r.castSucc)) := by
            simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
              Category.comp_id, ← H.map_comp, splitRetEndo_comp, Finset.inter_self]
            abel
          have hkill_ret : H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X)
              (Finset.univ.erase r)) ≫ H.map δ ≫
              (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase r.castSucc))) = 0 := by
            rw [Preadditive.comp_sub, Category.comp_id, Preadditive.comp_sub,
              ← H.map_comp, ← H.map_comp, ← H.map_comp, sub_eq_zero]
            congr 1
            refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
            cases o with
            | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
            | some i =>
              simp only [splitRetEndo_def, splitProj_def, splitIncl_def, δ, Category.assoc,
                biproduct.ι_desc_assoc]
              by_cases hir : i = r
              · subst hir
                have hnot : ¬ ∀ a : Fin m, (some i : Option (Fin m)) = some a →
                    a ∈ Finset.univ.erase i := fun h ↦
                  Finset.notMem_erase _ Finset.univ (h i rfl)
                simp only [dite_eq_right hnot, zero_comp]
              · have hmem1 : ∀ a : Fin m, (some i : Option (Fin m)) = some a →
                    a ∈ Finset.univ.erase r := by
                  intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hir, Finset.mem_univ _⟩
                have hmem2 : ∀ a : Fin (m + 1),
                    (some i.castSucc : Option (Fin (m + 1))) = some a →
                      a ∈ Finset.univ.erase r.castSucc := by
                  intro a ha; cases ha
                  exact Finset.mem_erase.mpr
                    ⟨fun h ↦ hir (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩
                simp only [dite_eq_left hmem1, biproduct.ι_desc_assoc, biproduct.ι_desc]
                dsimp only [splitLastLeg, diagCubeι]
                simp only [ite_eq_right hir, biproduct.ι_desc_assoc, biproduct.ι_desc,
                  dite_eq_left hmem2]
          have hlhs_simp : (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X)
              (Finset.univ.erase r))) ≫ H.map δ ≫
              (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase r.castSucc))) =
              H.map δ ≫ (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase r.castSucc))) := by
            rw [Preadditive.sub_comp, Category.id_comp, hkill_ret, sub_zero]
          simp only [Category.assoc] at ihj ⊢
          rw [hlhs_simp, ihj (Nat.le_of_lt hj_lt), hidemp]
        · have hj_cast : (⟨j, hj_lt'⟩ : Fin (m + 1)) = (⟨j, hj_lt⟩ : Fin m).castSucc := rfl
          rw [hj_cast]
          have hcomm_δ : (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin m ↦ X)
              (Finset.univ.erase ⟨j, hj_lt⟩))) ≫ H.map δ =
              H.map δ ≫ (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase (⟨j, hj_lt⟩ : Fin m).castSucc))) := by
            rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
              Category.comp_id, ← H.map_comp, ← H.map_comp, ← hδ_ret ⟨j, hj_lt⟩ hjr]
          have hcomm_jr : (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
              (Finset.univ.erase (⟨j, hj_lt⟩ : Fin m).castSucc))) ≫
              (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase r.castSucc))) =
              (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase r.castSucc))) ≫
              (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
                (Finset.univ.erase (⟨j, hj_lt⟩ : Fin m).castSucc))) := by
            simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
              Category.comp_id, ← H.map_comp, splitRetEndo_comp, Finset.inter_comm]
            abel
          simp only [Category.assoc] at ihj ⊢
          rw [reassoc_of% hcomm_δ, hcomm_jr, reassoc_of% (ihj (Nat.le_of_lt hj_lt)), ← hcomm_jr]
    have hvanish : crossEffectProjector m H (fun _ ↦ X) ≫ H.map δ ≫
        (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
          (Finset.univ.erase r.castSucc))) ≫
        (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
          (Finset.univ.erase (Fin.last m)))) = 0 := by
      dsimp only [crossEffectProjector_def]
      rw [reassoc_of% (hδ_prod m le_rfl)]
      have hcomm_last : (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
          (Finset.univ.erase r.castSucc))) ≫
          (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
            (Finset.univ.erase (Fin.last m)))) =
          (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
            (Finset.univ.erase (Fin.last m)))) ≫
          (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
            (Finset.univ.erase r.castSucc))) := by
        simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
          ← H.map_comp, splitRetEndo_comp, Finset.inter_comm]
        abel
      have hH_cr0 : prefixKillProd (m + 1) (canonicalZeroObj C) (fun _ ↦ X) H (m + 1) = 0 :=
        (isZero_crossEffect_iff (m + 1) H (fun _ ↦ X)).mp
          ((isExcisive_iff_crossEffect_isZero m H).mp hH (fun _ ↦ X))
      dsimp only [prefixKillProd_succ, prefixKillProd_zero] at hH_cr0
      rw [dite_eq_left (Nat.lt_succ_self m)] at hH_cr0
      have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hlast_eq] at hH_cr0
      rw [hcomm_last, ← Category.assoc (prefixKillProd _ _ _ _ m), hH_cr0, zero_comp, comp_zero]
    have hcomp_μ := congrArg (· ≫ H.map μ) hvanish
    rw [zero_comp] at hcomp_μ
    have h1 : δ ≫ μ = coordScale m X r (k + 1) := by
      refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
      cases o with
      | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
      | some i =>
        simp only [δ, μ, coordScale, biproduct.ι_desc_assoc, biproduct.ι_desc]
        dsimp only [splitLastLeg, coordScaleLeg]
        have hne_last : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
        have hval : (⟨(i.castSucc).1,
            Nat.lt_of_le_of_ne (Fin.is_le i.castSucc) (Fin.val_ne_of_ne hne_last)⟩ : Fin m) = i :=
          Fin.ext rfl
        by_cases hir : i = r
        · subst hir
          rw [ite_eq_left rfl, ite_eq_left rfl, Preadditive.add_comp,
            biproduct.ι_desc, biproduct.ι_desc]
          dsimp only [mergeLastLeg]
          rw [dite_eq_right hne_last, dite_eq_left rfl, hval, ite_eq_left rfl]
          push_cast
          rw [add_smul, one_smul, Preadditive.add_comp, Category.id_comp]
        · rw [ite_eq_right hir, ite_eq_right hir, biproduct.ι_desc]
          dsimp only [mergeLastLeg]
          rw [dite_eq_right hne_last, hval, ite_eq_right hir]
    have h2 : δ ≫ splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
        (Finset.univ.erase r.castSucc) ≫ μ = coordScale m X r 1 := by
      refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
      cases o with
      | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
      | some i =>
        simp only [δ, μ, coordScale, splitRetEndo_def, splitProj_def, splitIncl_def, Category.assoc,
          biproduct.ι_desc_assoc, biproduct.ι_desc]
        dsimp only [splitLastLeg, coordScaleLeg]
        by_cases hir : i = r
        · subst hir
          have hnot : ¬ ∀ a : Fin (m + 1),
              (some i.castSucc : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase i.castSucc := fun h ↦
            Finset.notMem_erase _ Finset.univ (h i.castSucc rfl)
          have hmem_last : ∀ a : Fin (m + 1),
              (some (Fin.last m) : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase i.castSucc := by
            intro a ha; cases ha
            exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne', Finset.mem_univ _⟩
          simp only [ite_eq_left, Preadditive.add_comp, biproduct.ι_desc_assoc, biproduct.ι_desc,
            dite_eq_right hnot, dite_eq_left hmem_last, zero_comp, zero_add]
          dsimp only [mergeLastLeg]
          rw [dite_eq_left rfl, Nat.cast_one, one_smul, Category.id_comp]
        · have hmem : ∀ a : Fin (m + 1),
              (some i.castSucc : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase r.castSucc := by
            intro a ha; cases ha
            exact Finset.mem_erase.mpr ⟨fun h ↦ hir (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩
          have hne_last : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
          have hval : (⟨(i.castSucc).1,
              Nat.lt_of_le_of_ne (Fin.is_le i.castSucc) (Fin.val_ne_of_ne hne_last)⟩ : Fin m) = i :=
            Fin.ext rfl
          simp only [ite_eq_right hir, biproduct.ι_desc_assoc, biproduct.ι_desc, dite_eq_left hmem]
          dsimp only [mergeLastLeg]
          rw [dite_eq_right hne_last, hval, ite_eq_right hir]
    have h3 : δ ≫ splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
        (Finset.univ.erase (Fin.last m)) ≫ μ = coordScale m X r k := by
      refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
      cases o with
      | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
      | some i =>
        simp only [δ, μ, coordScale, splitRetEndo_def, splitProj_def, splitIncl_def, Category.assoc,
          biproduct.ι_desc_assoc, biproduct.ι_desc]
        dsimp only [splitLastLeg, coordScaleLeg]
        have hne_last : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
        have hmem_cast : ∀ a : Fin (m + 1),
            (some i.castSucc : Option (Fin (m + 1))) = some a →
              a ∈ Finset.univ.erase (Fin.last m) := by
          intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hne_last, Finset.mem_univ _⟩
        have hnot_last : ¬ ∀ a : Fin (m + 1),
            (some (Fin.last m) : Option (Fin (m + 1))) = some a →
              a ∈ Finset.univ.erase (Fin.last m) := fun h ↦
          Finset.notMem_erase _ Finset.univ (h (Fin.last m) rfl)
        have hval : (⟨(i.castSucc).1,
            Nat.lt_of_le_of_ne (Fin.is_le i.castSucc) (Fin.val_ne_of_ne hne_last)⟩ : Fin m) = i :=
          Fin.ext rfl
        by_cases hir : i = r
        · subst hir
          simp only [ite_eq_left, Preadditive.add_comp, biproduct.ι_desc_assoc, biproduct.ι_desc,
            dite_eq_left hmem_cast, dite_eq_right hnot_last, zero_comp, add_zero]
          dsimp only [mergeLastLeg]
          rw [dite_eq_right hne_last, hval, ite_eq_left rfl]
        · simp only [ite_eq_right hir, biproduct.ι_desc_assoc, biproduct.ι_desc,
            dite_eq_left hmem_cast]
          dsimp only [mergeLastLeg]
          rw [dite_eq_right hne_last, hval, ite_eq_right hir]
    have h4 : δ ≫ splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
        (Finset.univ.erase r.castSucc) ≫
        splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
          (Finset.univ.erase (Fin.last m)) ≫ μ = coordScale m X r 0 := by
      refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
      cases o with
      | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
      | some i =>
        simp only [δ, μ, coordScale, splitRetEndo_def, splitProj_def, splitIncl_def, Category.assoc,
          biproduct.ι_desc_assoc, biproduct.ι_desc]
        dsimp only [splitLastLeg, coordScaleLeg]
        by_cases hir : i = r
        · subst hir
          have hnot1 : ¬ ∀ a : Fin (m + 1),
              (some i.castSucc : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase i.castSucc := fun h ↦
            Finset.notMem_erase _ Finset.univ (h i.castSucc rfl)
          have hmem2 : ∀ a : Fin (m + 1),
              (some (Fin.last m) : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase i.castSucc := by
            intro a ha; cases ha
            exact Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last i).ne', Finset.mem_univ _⟩
          have hnot_last : ¬ ∀ a : Fin (m + 1),
              (some (Fin.last m) : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase (Fin.last m) := fun h ↦
            Finset.notMem_erase _ Finset.univ (h (Fin.last m) rfl)
          simp only [ite_eq_left, Preadditive.add_comp, biproduct.ι_desc_assoc,
            dite_eq_right hnot1, dite_eq_left hmem2, dite_eq_right hnot_last,
            zero_comp, zero_add, Nat.cast_zero, zero_smul]
        · have hne_last : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
          have hmem1 : ∀ a : Fin (m + 1),
              (some i.castSucc : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase r.castSucc := by
            intro a ha; cases ha
            exact Finset.mem_erase.mpr ⟨fun h ↦ hir (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩
          have hmem2 : ∀ a : Fin (m + 1),
              (some i.castSucc : Option (Fin (m + 1))) = some a →
                a ∈ Finset.univ.erase (Fin.last m) := by
            intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hne_last, Finset.mem_univ _⟩
          have hval : (⟨(i.castSucc).1,
              Nat.lt_of_le_of_ne (Fin.is_le i.castSucc) (Fin.val_ne_of_ne hne_last)⟩ : Fin m) = i :=
            Fin.ext rfl
          simp only [ite_eq_right hir, biproduct.ι_desc_assoc, biproduct.ι_desc,
            dite_eq_left hmem1, dite_eq_left hmem2]
          dsimp only [mergeLastLeg]
          rw [dite_eq_right hne_last, hval, ite_eq_right hir]
    have hscale1 : coordScale m X r 1 = 𝟙 _ := by
      refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
      cases o with
      | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
      | some i =>
        dsimp only [coordScale]
        rw [biproduct.ι_desc, Category.comp_id]
        dsimp only [coordScaleLeg]
        by_cases hir : i = r
        · rw [ite_eq_left hir, Nat.cast_one, one_smul, Category.id_comp]
        · rw [ite_eq_right hir, Category.id_comp]
    have hexp : H.map δ ≫
        (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
          (Finset.univ.erase r.castSucc))) ≫
        (𝟙 _ - H.map (splitRetEndo (canonicalZeroObj C) (fun _ : Fin (m + 1) ↦ X)
          (Finset.univ.erase (Fin.last m)))) ≫ H.map μ =
        H.map (coordScale m X r (k + 1)) - 𝟙 _ - H.map (coordScale m X r k) +
          H.map (coordScale m X r 0) := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, ← H.map_comp,
        h1, h2, h3, h4, hscale1, H.map_id]
      abel
    have h0_kill := crossEffectProjector_coordScale_zero m H X r
    rw [Category.assoc, Category.assoc, Category.assoc, hexp, Preadditive.comp_add,
      Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, h0_kill, add_zero,
      ih] at hcomp_μ
    push_cast
    rw [add_smul, one_smul]
    exact sub_eq_zero.mp (by abel_nf at hcomp_μ ⊢; exact hcomp_μ)

private def prefixCoordScaleProd (m : ℕ) (X : C) (k : ℕ) :
    ℕ → (diagonalCubeObj m X ⟶ diagonalCubeObj m X)
  | 0 => 𝟙 _
  | j + 1 =>
    prefixCoordScaleProd m X k j ≫
      if hj : j < m then coordScale m X ⟨j, hj⟩ k else 𝟙 _

private theorem prefixCoordScaleProd_all (m : ℕ) (X : C) (k : ℕ) :
    prefixCoordScaleProd m X k m = diagonalCubeMap m ((k : ℤ) • 𝟙 X) := by
  refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
  cases o with
  | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
  | some i =>
    let ιi : X ⟶ diagonalCubeObj m X :=
      biproduct.ι
        (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin m)) ↦
          splitCubeSummand (canonicalZeroObj C) (fun _ : Fin m ↦ X) o'.1)
        ⟨some i, ho⟩
    have hstep : ∀ j : ℕ, j ≤ m →
        ιi ≫ prefixCoordScaleProd m X k j =
          (if i.1 < j then (k : ℤ) • 𝟙 X else 𝟙 X) ≫ ιi := by
      intro j hj
      induction j with
      | zero => simp [prefixCoordScaleProd]
      | succ j ih =>
        have hj_lt : j < m := Nat.lt_of_succ_le hj
        dsimp only [prefixCoordScaleProd]
        rw [dite_eq_left hj_lt, ← Category.assoc, ih (Nat.le_of_lt hj_lt), Category.assoc]
        dsimp only [diagonalCubeObj, ιi, coordScale]
        rw [biproduct.ι_desc]
        dsimp only [coordScaleLeg]
        by_cases hij : i = ⟨j, hj_lt⟩
        · have hij_val : i.1 = j := congrArg Fin.val hij
          have hnot_lt : ¬ i.1 < j := by omega
          have hlt_succ : i.1 < j + 1 := by omega
          rw [ite_eq_right hnot_lt, ite_eq_left hij, ite_eq_left hlt_succ, Category.id_comp]
        · have hij_ne : i.1 ≠ j := fun h ↦ hij (Fin.ext h)
          rw [ite_eq_right hij, Category.id_comp]
          by_cases hlt : i.1 < j
          · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
          · have hnot_succ : ¬ i.1 < j + 1 := by omega
            rw [ite_eq_right hlt, ite_eq_right hnot_succ]
    change ιi ≫ prefixCoordScaleProd m X k m = ιi ≫ diagonalCubeMap m ((k : ℤ) • 𝟙 X)
    rw [hstep m le_rfl, ite_eq_left i.2]
    simp [diagonalCubeObj, ιi, diagonalCubeMap, diagonalCubeMapLeg]

private theorem crossFoldMor_scale {n : ℕ} {H : C ⥤ D} (hH : IsExcisive (n + 1) H)
    (X : C) (k : ℕ) :
    crossFoldMor n H X ≫ H.map ((k : ℤ) • 𝟙 X) =
      ((k : ℤ) ^ (n + 1)) • crossFoldMor n H X := by
  dsimp only [crossFoldMor]
  rw [Category.assoc, ← H.map_comp, ← diagonalCubeMap_fold, ← prefixCoordScaleProd_all]
  suffices ∀ j : ℕ, j ≤ n + 1 →
      crossEffectProjector (n + 1) H (fun _ ↦ X) ≫ H.map (prefixCoordScaleProd (n + 1) X k j) =
        ((k : ℤ) ^ j) • crossEffectProjector (n + 1) H (fun _ ↦ X) by
    rw [H.map_comp, ← Category.assoc, this (n + 1) le_rfl, Preadditive.zsmul_comp]
  intro j hj
  induction j with
  | zero => simp [prefixCoordScaleProd]
  | succ j ih =>
    have hj_lt : j < n + 1 := Nat.lt_of_succ_le hj
    dsimp only [prefixCoordScaleProd]
    rw [dite_eq_left hj_lt, H.map_comp, ← Category.assoc, ih (Nat.le_of_lt hj_lt),
      Preadditive.zsmul_comp, crossEffectProjector_coordScale hH X ⟨j, hj_lt⟩ k,
      smul_smul, pow_succ]

omit [HasFiniteBiproducts C] in
private def scaleTwoAnnihilator (F : C ⥤ D) (X : C) : ℕ → (F.obj X ⟶ F.obj X)
  | 0 => F.map ((2 : ℤ) • 𝟙 X) - 𝟙 (F.obj X)
  | m + 1 =>
    scaleTwoAnnihilator F X m ≫
      (F.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (F.obj X))

omit [HasFiniteBiproducts C] in
private theorem scaleTwoAnnihilator_natural {F G : C ⥤ D} (α : F ⟶ G) (X : C) (m : ℕ) :
    scaleTwoAnnihilator F X m ≫ α.app X = α.app X ≫ scaleTwoAnnihilator G X m := by
  induction m with
  | zero =>
    dsimp only [scaleTwoAnnihilator]
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      α.naturality]
  | succ m ih =>
    dsimp only [scaleTwoAnnihilator]
    have hstep : (F.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (F.obj X)) ≫ α.app X =
        α.app X ≫ (G.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (G.obj X)) := by
      rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.zsmul_comp,
        Preadditive.comp_zsmul, Category.id_comp, Category.comp_id, α.naturality]
    rw [Category.assoc, hstep, ← Category.assoc, ih, Category.assoc]

private theorem scaleTwoAnnihilator_eq_zero_of_isExcisive :
    ∀ (m : ℕ) {G : C ⥤ D}, IsExcisive m G → ∀ X : C, scaleTwoAnnihilator G X m = 0
  | 0, G, hG, X => by
    obtain ⟨Y, ⟨e⟩⟩ := (isExcisive_zero_iff_const G).mp hG
    dsimp only [scaleTwoAnnihilator]
    rw [sub_eq_zero]
    have hnat := e.hom.naturality ((2 : ℤ) • 𝟙 X)
    dsimp at hnat
    rw [Category.comp_id] at hnat
    rwa [← cancel_mono (e.hom.app X), Category.id_comp]
  | m + 1, H, hH, X => by
    have ih := scaleTwoAnnihilator_eq_zero_of_isExcisive m (taylorApprox_universal m H).1 X
    have hπ : scaleTwoAnnihilator H X m ≫ (toTaylorApprox m H).app X = 0 := by
      rw [scaleTwoAnnihilator_natural, ih, comp_zero]
    have hu : crossFoldMor m H X ≫
        (H.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (H.obj X)) = 0 := by
      have hsc : crossFoldMor m H X ≫ H.map ((2 : ℤ) • 𝟙 X) =
          ((2 : ℤ) ^ (m + 1)) • crossFoldMor m H X := by
        simpa using crossFoldMor_scale hH X 2
      rw [Preadditive.comp_sub, Preadditive.comp_zsmul, Category.comp_id, hsc, sub_self]
    let d : (taylorApprox m H).obj X ⟶ H.obj X := Limits.cokernel.desc (crossFoldMor m H X)
      (H.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (H.obj X)) hu
    have hd : (toTaylorApprox m H).app X ≫ d =
        H.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (H.obj X) := by
      dsimp only [toTaylorApprox, toGoodwillieStep, d]
      exact Limits.cokernel.π_desc _ _ _
    dsimp only [scaleTwoAnnihilator]
    rw [← hd, ← Category.assoc, hπ, zero_comp]

private def scaleTwoDiffProd (n : ℕ) : ℕ → ℤ
  | 0 => (2 : ℤ) ^ n - 1
  | k + 1 => scaleTwoDiffProd n k * ((2 : ℤ) ^ n - (2 : ℤ) ^ (k + 1))

private theorem scaleTwoDiffProd_pos {n k : ℕ} (hk : k < n) : 0 < scaleTwoDiffProd n k := by
  induction k with
  | zero =>
    dsimp only [scaleTwoDiffProd]
    have h2 : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ n := pow_le_pow_right₀ (by norm_num) hk
      simpa using this
    omega
  | succ k ih =>
    dsimp only [scaleTwoDiffProd]
    refine mul_pos (ih (Nat.lt_of_succ_lt hk)) ?_
    have hpow : (2 : ℤ) ^ (k + 1) < (2 : ℤ) ^ n :=
      pow_lt_pow_right₀ (by norm_num) hk
    omega

omit [HasFiniteBiproducts C] in
private theorem scaleTwoAnnihilator_of_eigen {G : C ⥤ D} {X : C} {n : ℕ}
    (heig : G.map ((2 : ℤ) • 𝟙 X) = ((2 : ℤ) ^ n) • 𝟙 (G.obj X)) (k : ℕ) :
    scaleTwoAnnihilator G X k = (scaleTwoDiffProd n k) • 𝟙 (G.obj X) := by
  induction k with
  | zero =>
    dsimp only [scaleTwoAnnihilator, scaleTwoDiffProd]
    rw [heig, sub_smul, one_smul]
  | succ k ih =>
    dsimp only [scaleTwoAnnihilator, scaleTwoDiffProd]
    rw [ih, heig, ← sub_smul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp,
      smul_smul]

/-- **Every Taylor-tower fiber layer $D_n F$ is `n`-homogeneous** over any `ℚ`-linear abelian
target category `D` (Goodwillie, *Geom. Topol.* 7 (2003), Theorem 1.8; Johnson–McCarthy,
*Trans. Amer. Math. Soc.* 356 (2004), Proposition 2.6): $D_n F$ is `n`-excisive and all lower
approximations $P_k(D_n F)$ ($k < n$) vanish objectwise. -/
theorem homogeneousLayer_isHomogeneous [Linear ℚ D] (n : ℕ) (F : C ⥤ D) :
    IsHomogeneous n (homogeneousLayer n F) := by
  refine ⟨isExcisive_homogeneousLayer n F, fun k hk X ↦ ?_⟩
  cases n with
  | zero => omega
  | succ m =>
    let H := taylorApprox (m + 1) F
    obtain ⟨φ, hφ, _⟩ := (taylorApprox_universal m F).2 (taylorApprox m H)
      (taylorApprox_universal m H).1 (toTaylorApprox (m + 1) F ≫ toTaylorApprox m H)
    have hcomp_proj : toTaylorApprox m H = taylorTowerProj m F ≫ φ := by
      have hunique := (taylorApprox_universal (m + 1) F).2 (taylorApprox m H)
        (isExcisive_succ_of_isExcisive (taylorApprox_universal m H).1)
        (toTaylorApprox (m + 1) F ≫ toTaylorApprox m H)
      have h1 : toTaylorApprox (m + 1) F ≫ (taylorTowerProj m F ≫ φ) =
          toTaylorApprox (m + 1) F ≫ toTaylorApprox m H := by
        rw [← Category.assoc, toTaylorApprox_taylorTowerProj, hφ]
      exact hunique.unique rfl h1
    let ιX : (homogeneousLayer (m + 1) F).obj X ⟶ H.obj X :=
      Limits.kernel.ι ((taylorTowerProj m F).app X)
    have hι_to : ιX ≫ (toTaylorApprox m H).app X = 0 :=
      calc
        ιX ≫ (toTaylorApprox m H).app X
          = ιX ≫ ((taylorTowerProj m F).app X ≫ φ.app X) := by
            rw [congrArg (fun τ ↦ τ.app X) hcomp_proj]; rfl
        _ = (ιX ≫ (taylorTowerProj m F).app X) ≫ φ.app X := (Category.assoc _ _ _).symm
        _ = 0 ≫ φ.app X := congrArg (· ≫ φ.app X)
              (Limits.kernel.condition ((taylorTowerProj m F).app X))
        _ = 0 := zero_comp
    have hu : crossFoldMor m H X ≫
        (H.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (H.obj X)) = 0 := by
      have hsc : crossFoldMor m H X ≫ H.map ((2 : ℤ) • 𝟙 X) =
          ((2 : ℤ) ^ (m + 1)) • crossFoldMor m H X := by
        simpa using crossFoldMor_scale (taylorApprox_universal (m + 1) F).1 X 2
      rw [Preadditive.comp_sub, Preadditive.comp_zsmul, Category.comp_id, hsc, sub_self]
    let d : (taylorApprox m H).obj X ⟶ H.obj X := Limits.cokernel.desc (crossFoldMor m H X)
      (H.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (H.obj X)) hu
    have hd : (toTaylorApprox m H).app X ≫ d =
        H.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (H.obj X) :=
      Limits.cokernel.π_desc _ _ _
    have hι_eig : ιX ≫ (H.map ((2 : ℤ) • 𝟙 X) - ((2 : ℤ) ^ (m + 1)) • 𝟙 (H.obj X)) = 0 := by
      rw [← hd, ← Category.assoc, hι_to, zero_comp]
    have hL_eig : (homogeneousLayer (m + 1) F).map ((2 : ℤ) • 𝟙 X) =
        ((2 : ℤ) ^ (m + 1)) • 𝟙 ((homogeneousLayer (m + 1) F).obj X) := by
      have : Mono ιX := ⟨fun _ _ h ↦ Limits.equalizer.hom_ext h⟩
      refine (cancel_mono ιX).mp ?_
      have hcomm : (homogeneousLayer (m + 1) F).map ((2 : ℤ) • 𝟙 X) ≫ ιX =
          ιX ≫ H.map ((2 : ℤ) • 𝟙 X) := Limits.kernel.lift_ι _ _ _
      rw [Preadditive.comp_sub, Preadditive.comp_zsmul, Category.comp_id] at hι_eig
      rw [hcomm, Preadditive.zsmul_comp, Category.id_comp, sub_eq_zero.mp hι_eig]
    let G := taylorApprox k (homogeneousLayer (m + 1) F)
    have hG_eig : G.map ((2 : ℤ) • 𝟙 X) = ((2 : ℤ) ^ (m + 1)) • 𝟙 (G.obj X) := by
      let qX : (homogeneousLayer (m + 1) F).obj X ⟶ G.obj X :=
        (toTaylorApprox k (homogeneousLayer (m + 1) F)).app X
      have : Epi qX := ⟨fun _ _ h ↦ Limits.coequalizer.hom_ext h⟩
      refine (cancel_epi qX).mp ?_
      rw [← (toTaylorApprox k (homogeneousLayer (m + 1) F)).naturality, hL_eig,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
    have hann0 : scaleTwoAnnihilator G X k = 0 :=
      scaleTwoAnnihilator_eq_zero_of_isExcisive k
        (taylorApprox_universal k (homogeneousLayer (m + 1) F)).1 X
    rw [scaleTwoAnnihilator_of_eigen hG_eig k] at hann0
    have hN_pos : 0 < scaleTwoDiffProd (m + 1) k := scaleTwoDiffProd_pos hk
    have hN_ne : ((scaleTwoDiffProd (m + 1) k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hqsmul : ((scaleTwoDiffProd (m + 1) k : ℤ) : ℚ) • 𝟙 (G.obj X) = 0 := by
      rwa [Int.cast_smul_eq_zsmul]
    rw [IsZero.iff_id_eq_zero]
    calc
      𝟙 (G.obj X) = (((scaleTwoDiffProd (m + 1) k : ℤ) : ℚ)⁻¹ *
          ((scaleTwoDiffProd (m + 1) k : ℤ) : ℚ)) • 𝟙 (G.obj X) := by
        rw [inv_mul_cancel₀ hN_ne, one_smul]
      _ = ((scaleTwoDiffProd (m + 1) k : ℤ) : ℚ)⁻¹ •
          (((scaleTwoDiffProd (m + 1) k : ℤ) : ℚ) • 𝟙 (G.obj X)) := mul_smul _ _ _
      _ = 0 := by rw [hqsmul, smul_zero]

end TaylorTower

/-! ### 3. Quadratic Tensor-Square Functor $Q_R(M) = M \otimes_R M$ -/

/-- The **quadratic tensor-square functor** $Q_R : \mathrm{Mod}_R \to \mathrm{Mod}_R$ sending
$M \mapsto M \otimes_R M$ and $f \mapsto f \otimes_R f$ via `MonoidalCategory` on
`ModuleCat.{u} R`. -/
abbrev tensorSquareFunctor (R : Type u) [CommRing R] : ModuleCat.{u} R ⥤ ModuleCat.{u} R where
  obj M := M ⊗ M
  map f := f ⊗ₘ f
  map_id M := MonoidalCategory.id_tensorHom_id M M
  map_comp f g := (MonoidalCategory.tensorHom_comp_tensorHom f f g g).symm

@[simp]
theorem tensorSquareFunctor_obj (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    (tensorSquareFunctor R).obj M = (M ⊗ M) :=
  rfl

@[simp]
theorem tensorSquareFunctor_map (R : Type u) [CommRing R] {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (tensorSquareFunctor R).map f = (f ⊗ₘ f) :=
  rfl

/-- `tensorSquareFunctor R` is a reduced functor on `ModuleCat.{u} R`. -/
theorem isReducedFunctor_tensorSquareFunctor (R : Type u) [CommRing R] :
    IsReducedFunctor (tensorSquareFunctor R) := by
  intro Z hZ
  rw [IsZero.iff_id_eq_zero] at hZ ⊢
  dsimp only [tensorSquareFunctor]
  rw [← MonoidalCategory.id_tensorHom_id, hZ]
  ext : 1
  refine TensorProduct.ext' fun _ _ ↦ by simp

/-- **Strict `2`-excisiveness of the tensor-square functor** (Goodwillie / Eilenberg–MacLane
quadratic benchmark): over every nontrivial commutative ring `R`, `tensorSquareFunctor R` is
`2`-excisive ($\mathrm{cr}_3 Q_R = 0$ on all triples of `R`-modules) and **not** `1`-excisive
($\mathrm{cr}_2 Q_R(R, R) \cong R \oplus R \ne 0$). -/
theorem tensorSquare_isTwoExcisive_not_oneExcisive (R : Type u) [CommRing R] [Nontrivial R] :
    IsExcisive 2 (tensorSquareFunctor R) ∧ ¬ IsExcisive 1 (tensorSquareFunctor R) := by
  refine ⟨?_, fun h1 ↦ ?_⟩
  · rw [isExcisive_iff_crossEffect_isZero]
    intro B
    rw [isZero_crossEffect_iff, crossEffectProjector_def]
    let Z₀ := canonicalZeroObj (ModuleCat.{u} R)
    have hZ₀ : IsZero Z₀ := isZero_canonicalZeroObj (ModuleCat.{u} R)
    let W := splitCubeObj Z₀ B Finset.univ
    let ιi (i : Fin 3) : B i ⟶ W :=
      biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 3)) ↦ splitCubeSummand Z₀ B o.1)
        ⟨some i, fun _ _ ↦ Finset.mem_univ _⟩
    let πi (i : Fin 3) : W ⟶ B i :=
      biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 3)) ↦ splitCubeSummand Z₀ B o.1)
        ⟨some i, fun _ _ ↦ Finset.mem_univ _⟩
    have hsum_id : ∑ i : Fin 3, πi i ≫ ιi i = 𝟙 W := by
      rw [← biproduct.total]
      symm
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 3)) ↦ o.1.isSome)]
      have hnone0 : (∑ o : {o : SplitCubeIdx (Finset.univ : Finset (Fin 3)) // ¬ o.1.isSome},
          biproduct.π
            (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin 3)) ↦ splitCubeSummand Z₀ B o'.1)
            o.1 ≫
          biproduct.ι
            (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin 3)) ↦ splitCubeSummand Z₀ B o'.1)
            o.1) = (0 : W ⟶ W) := by
        refine Finset.sum_eq_zero fun ⟨⟨o, ho⟩, hnot⟩ _ ↦ ?_
        cases o with
        | none =>
          have h0_π : biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 3)) ↦
              splitCubeSummand Z₀ B o.1) ⟨none, ho⟩ = 0 := hZ₀.eq_of_tgt _ 0
          rw [h0_π, zero_comp]
        | some a => exact absurd rfl hnot
      rw [add_comm, hnone0, zero_add]
      refine Finset.sum_bij (fun ⟨⟨o, _⟩, hs⟩ _ ↦ o.get hs)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun ⟨⟨o₁, _⟩, _⟩ _ ⟨⟨o₂, _⟩, _⟩ _ h ↦ by
          cases o₁ with
          | none => contradiction
          | some a₁ =>
            cases o₂ with
            | none => contradiction
            | some a₂ => dsimp at h; subst h; rfl)
        (fun i _ ↦ ⟨⟨⟨some i, fun _ _ ↦ Finset.mem_univ _⟩, rfl⟩, Finset.mem_univ _, rfl⟩)
        (fun ⟨⟨o, ho⟩, hs⟩ _ ↦ by
          cases o with
          | none => contradiction
          | some i => rfl)
    have hpair_zero : ∀ i j : Fin 3,
        (ιi i ⊗ₘ ιi j) ≫
          prefixKillProd 3 Z₀ B (tensorSquareFunctor R) 3 = 0 := by
      intro i j
      obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
        fin_cases i <;> fin_cases j
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨2, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨1, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
        · exact ⟨0, by decide, by decide⟩
      have hfix_l : ιi i ≫ splitRetEndo Z₀ B (Finset.univ.erase k) = ιi i := by
        dsimp only [W, ιi, splitRetEndo_def, splitProj_def, splitIncl_def, splitCube_map]
        have hmem : ∀ a : Fin 3, (some i : Option (Fin 3)) = some a →
            a ∈ Finset.univ.erase k := by
          intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩
        rw [biproduct.ι_desc_assoc, dite_eq_left hmem, biproduct.ι_desc]
      have hfix_r : ιi j ≫ splitRetEndo Z₀ B (Finset.univ.erase k) = ιi j := by
        dsimp only [W, ιi, splitRetEndo_def, splitProj_def, splitIncl_def, splitCube_map]
        have hmem : ∀ a : Fin 3, (some j : Option (Fin 3)) = some a →
            a ∈ Finset.univ.erase k := by
          intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
        rw [biproduct.ι_desc_assoc, dite_eq_left hmem, biproduct.ι_desc]
      have hfix_tensor : (ιi i ⊗ₘ ιi j) ≫
          (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B (Finset.univ.erase k))) = 0 := by
        rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero]
        dsimp only [tensorSquareFunctor]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, hfix_l, hfix_r]
      suffices ∀ m : ℕ, k.1 < m → m ≤ 3 →
          (ιi i ⊗ₘ ιi j) ≫ prefixKillProd 3 Z₀ B (tensorSquareFunctor R) m = 0 from
        this 3 k.2 le_rfl
      intro m hkm hm3
      induction m with
      | zero => omega
      | succ m ihm =>
        dsimp only [prefixKillProd_succ, prefixKillProd_zero]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hkm) with hlt | rfl
        · rw [← Category.assoc, ihm hlt (Nat.le_of_succ_le hm3), zero_comp]
        · rw [dite_eq_left k.2]
          have hcomm : prefixKillProd 3 Z₀ B (tensorSquareFunctor R) k.1 ≫
              (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B (Finset.univ.erase k))) =
              (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B (Finset.univ.erase k))) ≫
                prefixKillProd 3 Z₀ B (tensorSquareFunctor R) k.1 := by
            rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp,
              prefixKillProd_comm_map_retEndo 3 Z₀ B (tensorSquareFunctor R) k.1
                (Finset.univ.erase k)]
          dsimp only [Z₀, tensorSquareFunctor] at hcomm hfix_tensor ⊢
          rw [← Category.assoc, Category.assoc (ιi i ⊗ₘ ιi j), hcomm,
            ← Category.assoc, hfix_tensor, zero_comp]
    ext : 1
    refine TensorProduct.ext' fun x y ↦ ?_
    have hx : x = ∑ i : Fin 3, (πi i ≫ ιi i).hom x := by
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsum_id.symm) x
      simpa using this
    have hy : y = ∑ j : Fin 3, (πi j ≫ ιi j).hom y := by
      have := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsum_id.symm) y
      simpa using this
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [hx, hy, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpij := congrArg ModuleCat.Hom.hom (hpair_zero i j)
    have heval := LinearMap.congr_fun hpij
      (TensorProduct.tmul R ((πi i).hom x) ((πi j).hom y))
    simpa [tensorSquareFunctor, SemimoduleCat.MonoidalCategory.tensorHom] using heval
  · let B₂ : Fin 2 → ModuleCat.{u} R := fun _ ↦ ModuleCat.of R R
    have hcr0 : crossEffectProjector 2 (tensorSquareFunctor R) B₂ = 0 :=
      (isZero_crossEffect_iff 2 (tensorSquareFunctor R) B₂).mp
        (crossEffect_vanishes_of_isExcisive h1 B₂)
    let Z₀ := canonicalZeroObj (ModuleCat.{u} R)
    let W := splitCubeObj Z₀ B₂ Finset.univ
    let ι0 : ModuleCat.of R R ⟶ W :=
      biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦ splitCubeSummand Z₀ B₂ o.1)
        ⟨some 0, fun _ _ ↦ Finset.mem_univ _⟩
    let ι1 : ModuleCat.of R R ⟶ W :=
      biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦ splitCubeSummand Z₀ B₂ o.1)
        ⟨some 1, fun _ _ ↦ Finset.mem_univ _⟩
    let π0 : W ⟶ ModuleCat.of R R :=
      biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦ splitCubeSummand Z₀ B₂ o.1)
        ⟨some 0, fun _ _ ↦ Finset.mem_univ _⟩
    let π1 : W ⟶ ModuleCat.of R R :=
      biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦ splitCubeSummand Z₀ B₂ o.1)
        ⟨some 1, fun _ _ ↦ Finset.mem_univ _⟩
    have hι0_ret0 : ι0 ≫ splitRetEndo Z₀ B₂ (Finset.univ.erase 0) = 0 := by
      have hnot : ¬ ∀ a : Fin 2, (some (0 : Fin 2) : Option (Fin 2)) = some a →
          a ∈ Finset.univ.erase 0 := fun h ↦
        Finset.notMem_erase 0 Finset.univ (h 0 rfl)
      dsimp only [W, ι0, splitRetEndo_def, splitProj_def]
      rw [biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
    have hι1_ret1 : ι1 ≫ splitRetEndo Z₀ B₂ (Finset.univ.erase 1) = 0 := by
      have hnot : ¬ ∀ a : Fin 2, (some (1 : Fin 2) : Option (Fin 2)) = some a →
          a ∈ Finset.univ.erase 1 := fun h ↦
        Finset.notMem_erase 1 Finset.univ (h 1 rfl)
      dsimp only [W, ι1, splitRetEndo_def, splitProj_def]
      rw [biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
    have hfix0 : (ι0 ⊗ₘ ι1) ≫
        (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 0))) =
        ι0 ⊗ₘ ι1 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have hzero_t : (ι0 ⊗ₘ ι1) ≫
          (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 0)) = 0 := by
        dsimp only [tensorSquareFunctor]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, hι0_ret0]
        ext : 1; refine TensorProduct.ext' fun _ _ ↦ by simp
      rw [hzero_t, sub_zero]
    have hfix1 : (ι0 ⊗ₘ ι1) ≫
        (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 1))) =
        ι0 ⊗ₘ ι1 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have hzero_t : (ι0 ⊗ₘ ι1) ≫
          (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 1)) = 0 := by
        dsimp only [tensorSquareFunctor]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, hι1_ret1]
        ext : 1; refine TensorProduct.ext' fun _ _ ↦ by simp
      rw [hzero_t, sub_zero]
    have hproj_eval : (ι0 ⊗ₘ ι1) ≫ crossEffectProjector 2 (tensorSquareFunctor R) B₂ =
        ι0 ⊗ₘ ι1 := by
      dsimp only [crossEffectProjector_def, prefixKillProd_succ, prefixKillProd_zero]
      rw [dite_eq_left (by decide : 0 < 2), dite_eq_left (by decide : 1 < 2), Category.id_comp,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      dsimp only [Z₀, tensorSquareFunctor] at hfix0 hfix1 ⊢
      rw [← Category.assoc, hfix0, hfix1]
    rw [hcr0, comp_zero] at hproj_eval
    have hcomp_id : (ι0 ⊗ₘ ι1) ≫ (π0 ⊗ₘ π1) = 𝟙 (ModuleCat.of R R ⊗ ModuleCat.of R R) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom]
      have h0 : ι0 ≫ π0 = 𝟙 _ := biproduct.ι_π_self _ _
      have h1' : ι1 ≫ π1 = 𝟙 _ := biproduct.ι_π_self _ _
      rw [h0, h1', MonoidalCategory.id_tensorHom_id]
    have hid_zero : 𝟙 (ModuleCat.of R R ⊗ ModuleCat.of R R) = 0 := by
      rw [← hcomp_id, ← hproj_eval, zero_comp]
    have heval := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid_zero)
      (TensorProduct.tmul R (1 : R) (1 : R))
    have h1_eq_0 : (1 : R) = 0 := by
      simpa using congrArg (TensorProduct.lid R R) heval
    exact one_ne_zero h1_eq_0

end GoodwillieCalculus
