module

public import PaperLib.AlgebraicGeometry.LogGeometry.LogSmoothScheme
public import PaperLib.AlgebraicGeometry.MotivicHomotopy.FiniteCorrespondences
public import PaperLib.CategoryTheory.Sites.CdStructure
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.FieldTheory.Perfect
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic

/-!
# Log Smooth Sites, Finite Log Correspondences, and Effective Log Motives

Develops the site-theoretic, correspondence-theoretic, and homological foundations of logarithmic
motivic homotopy theory over a field `k` under standard Lean axioms:
1. Over-categories `LogSchOver S`, `LogSmoothOver S`, `SmoothLogSmoothOver S`, the non-isomorphic
   chain `(𝔸¹_k, ∅) → □̅_k → (ℙ¹_k, ∅)`, and the nine logarithmic topologies `LogTopology`.
2. Integral normalization `integralNormalization`, `ElementaryLogCorrespondence`,
   `FiniteLogCorrespondenceGroup`, `FiniteLogCor k`, and `trivToLogCor k : Cor_k ⥤ lCor_k`.
3. `PresheafWithLogTransfers`, `SheafWithLogTransfers`, `EffectiveLogMotives`, `logMotive`,
   `logEtaleRigidityPullback`, `HasResolutionOfSingularities`, and `saitoLogFunctor`.
-/
public section
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial
open TauCeti.AlgebraicGeometry
open scoped ZeroObject TensorProduct DirectSum
namespace AlgebraicGeometry
universe u w
/-! ### 1. Over-Categories of `fs` Log Schemes, Box Chain, and Logarithmic Topologies -/
section OverCategoriesAndTopologies
/-- Structure-morphism predicate for `lSch/S`: separated finite-type morphisms of `fs` logarithmic
schemes over `S`. -/
def IsLogSchOverHom (S X : LogScheme.{u}) (f : X ⟶ S) : Prop :=
  X.IsFS ∧ S.IsFS ∧ IsSeparated f.baseHom ∧ LocallyOfFiniteType f.baseHom ∧ QuasiCompact f.baseHom
theorem isLogSchOverHom_def (S X : LogScheme.{u}) (f : X ⟶ S) :
    IsLogSchOverHom S X f = (X.IsFS ∧ S.IsFS ∧ IsSeparated f.baseHom ∧
      LocallyOfFiniteType f.baseHom ∧ QuasiCompact f.baseHom) := by rfl
@[simp] theorem isLogSchOverHom_iff (S X : LogScheme.{u}) (f : X ⟶ S) :
    IsLogSchOverHom S X f ↔ X.IsFS ∧ S.IsFS ∧ IsSeparated f.baseHom ∧
      LocallyOfFiniteType f.baseHom ∧ QuasiCompact f.baseHom := by rfl
/-- Category `lSch/S` of separated finite-type `fs` logarithmic schemes over `S`. -/
@[ext] structure LogSchOver (S : LogScheme.{u}) : Type (u + 1) where
  /-- Underlying logarithmic scheme. -/
  obj : LogScheme.{u}
  /-- Structure morphism to `S`. -/
  hom : obj ⟶ S
  /-- Fine saturation, separatedness, and finite-type witness. -/
  isLogSchOver : IsLogSchOverHom S obj hom
namespace LogSchOver
/-- Morphisms in `LogSchOver S`. -/
@[ext] structure Hom {S : LogScheme.{u}} (X Y : LogSchOver S) : Type u where
  /-- Underlying morphism of logarithmic schemes. -/
  hom : X.obj ⟶ Y.obj
  /-- Commutativity over `S`. -/
  w : hom ≫ Y.hom = X.hom
instance instCategory (S : LogScheme.{u}) : Category.{u} (LogSchOver S) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)
@[simp] theorem id_hom {S : LogScheme.{u}} (X : LogSchOver S) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := by rfl
@[simp] theorem comp_hom {S : LogScheme.{u}} {X Y Z : LogSchOver S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl
@[ext] theorem hom_ext {S : LogScheme.{u}} {X Y : LogSchOver S} {f g : X ⟶ Y}
    (h : f.hom = g.hom) : f = g := Hom.ext h
end LogSchOver
/-- Structure-morphism predicate for `lSm/S`. -/
def IsLogSmoothOverHom (S X : LogScheme.{u}) (f : X ⟶ S) : Prop :=
  X.IsFS ∧ S.IsFS ∧ f.IsLogSmooth ∧ IsSeparated f.baseHom ∧
    LocallyOfFiniteType f.baseHom ∧ QuasiCompact f.baseHom
theorem isLogSmoothOverHom_def (S X : LogScheme.{u}) (f : X ⟶ S) :
    IsLogSmoothOverHom S X f = (X.IsFS ∧ S.IsFS ∧ f.IsLogSmooth ∧ IsSeparated f.baseHom ∧
      LocallyOfFiniteType f.baseHom ∧ QuasiCompact f.baseHom) := by rfl
@[simp] theorem isLogSmoothOverHom_iff (S X : LogScheme.{u}) (f : X ⟶ S) :
    IsLogSmoothOverHom S X f ↔ X.IsFS ∧ S.IsFS ∧ f.IsLogSmooth ∧ IsSeparated f.baseHom ∧
      LocallyOfFiniteType f.baseHom ∧ QuasiCompact f.baseHom := by rfl
/-- Category `lSm/S` of separated finite-type logarithmically smooth `fs` log schemes over `S`. -/
@[ext] structure LogSmoothOver (S : LogScheme.{u}) : Type (u + 1) where
  /-- Underlying `fs` logarithmic scheme. -/
  obj : LogScheme.{u}
  /-- Logarithmically smooth structure morphism to `S`. -/
  hom : obj ⟶ S
  /-- Log smoothness, separatedness, and finite-type witness. -/
  isLogSmooth : IsLogSmoothOverHom S obj hom
namespace LogSmoothOver
/-- Morphisms in `LogSmoothOver S`. -/
@[ext] structure Hom {S : LogScheme.{u}} (X Y : LogSmoothOver S) : Type u where
  /-- Underlying morphism of logarithmic schemes. -/
  hom : X.obj ⟶ Y.obj
  /-- Commutativity over `S`. -/
  w : hom ≫ Y.hom = X.hom
instance instCategory (S : LogScheme.{u}) : Category.{u} (LogSmoothOver S) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)
@[simp] theorem id_hom {S : LogScheme.{u}} (X : LogSmoothOver S) :
    (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := by rfl
@[simp] theorem comp_hom {S : LogScheme.{u}} {X Y Z : LogSmoothOver S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl
@[ext] theorem hom_ext {S : LogScheme.{u}} {X Y : LogSmoothOver S} {f g : LogSmoothOver.Hom X Y}
    (h : f.hom = g.hom) : f = g := Hom.ext h
/-- Forgetful functor `lSm/S ⥤ LogScheme` sending `X` to `X.obj`. -/
def forgetToLogScheme (S : LogScheme.{u}) : LogSmoothOver S ⥤ LogScheme.{u} :=
  { obj := fun X ↦ X.obj, map := fun f ↦ f.hom }
/-- Forgetful functor `lSm/S ⥤ Scheme` sending `X` to `X.obj.base`. -/
def forgetToScheme (S : LogScheme.{u}) : LogSmoothOver S ⥤ Scheme.{u} :=
  forgetToLogScheme S ⋙ LogScheme.forget
/-- Canonical inclusion `lSm/S ⥤ lSch/S`. -/
def toLogSchOver (S : LogScheme.{u}) : LogSmoothOver S ⥤ LogSchOver S :=
  { obj := fun X ↦ ⟨X.obj, X.hom, ⟨X.isLogSmooth.1, X.isLogSmooth.2.1, X.isLogSmooth.2.2.2.1,
      X.isLogSmooth.2.2.2.2.1, X.isLogSmooth.2.2.2.2.2⟩⟩, map := fun f ↦ ⟨f.hom, f.w⟩ }
instance instIsFSObj {S : LogScheme.{u}} (X : LogSmoothOver S) : Fact X.obj.IsFS :=
  ⟨X.isLogSmooth.1⟩
instance instIsSeparatedHom {S : LogScheme.{u}} (X : LogSmoothOver S) :
    IsSeparated X.hom.baseHom := X.isLogSmooth.2.2.2.1
instance instLocallyOfFiniteTypeHom {S : LogScheme.{u}} (X : LogSmoothOver S) :
    LocallyOfFiniteType X.hom.baseHom := X.isLogSmooth.2.2.2.2.1
instance instQuasiCompactHom {S : LogScheme.{u}} (X : LogSmoothOver S) :
    QuasiCompact X.hom.baseHom := X.isLogSmooth.2.2.2.2.2
end LogSmoothOver
/-- Object property on `LogSmoothOver S` cutting out `SmlSm/S`. -/
@[expose] def isSmoothBaseLogSmooth (S : LogScheme.{u}) : ObjectProperty (LogSmoothOver S) :=
  fun X ↦ Smooth X.hom.baseHom
/-- Full subcategory `SmlSm/S` of `lSm/S` with smooth underlying scheme over `S.base`. -/
abbrev SmoothLogSmoothOver (S : LogScheme.{u}) : Type (u + 1) :=
  (isSmoothBaseLogSmooth S).FullSubcategory
/-- Canonical fully faithful inclusion `ι : SmlSm/S ⥤ lSm/S`. -/
abbrev smlSmInclusion (S : LogScheme.{u}) : SmoothLogSmoothOver S ⥤ LogSmoothOver S :=
  (isSmoothBaseLogSmooth S).ι
/-- Canonical fully faithful embedding `Sm/S ⥤ lSm/(S, ∅)`. -/
def smoothToLogSmooth (S : Scheme.{u}) : SmoothOver S ⥤ LogSmoothOver (LogScheme.trivial S) where
  obj X := ⟨LogScheme.trivial ((SmoothOver.forget S).obj X).left,
    LogScheme.trivialFunctor.map ((SmoothOver.forget S).obj X).hom,
    ⟨LogScheme.isFS_trivial _, LogScheme.isFS_trivial S,
      @LogScheme.Hom.isLogSmooth_trivialFunctor_map _ _ ((SmoothOver.forget S).obj X).hom
        (SmoothOver.instSmoothHom S X),
      SmoothOver.instIsSeparatedHom S X, SmoothOver.instLocallyOfFiniteTypeHom S X,
      SmoothOver.instQuasiCompactHom S X⟩⟩
  map f := ⟨LogScheme.trivialFunctor.map ((SmoothOver.forget S).map f).left, by
    dsimp only; rw [← LogScheme.trivialFunctor.map_comp, Over.w ((SmoothOver.forget S).map f)]⟩
  map_id _ := LogSmoothOver.hom_ext (by
    change LogScheme.trivialFunctor.map ((SmoothOver.forget S).map (𝟙 _)).left = 𝟙 _
    rw [(SmoothOver.forget S).map_id, Over.id_left, LogScheme.trivialFunctor.map_id])
  map_comp f g := LogSmoothOver.hom_ext (by
    change LogScheme.trivialFunctor.map ((SmoothOver.forget S).map (f ≫ g)).left =
      LogScheme.trivialFunctor.map ((SmoothOver.forget S).map f).left ≫
      LogScheme.trivialFunctor.map ((SmoothOver.forget S).map g).left
    rw [(SmoothOver.forget S).map_comp, Over.comp_left, LogScheme.trivialFunctor.map_comp])
instance instFullSmoothToLogSmooth (S : Scheme.{u}) : (smoothToLogSmooth S).Full where
  map_surjective g :=
    ⟨MorphismProperty.Over.homMk g.hom.baseHom (congrArg LogScheme.Hom.baseHom g.w),
      LogSmoothOver.hom_ext ((LogScheme.forgetTrivialHomEquiv _ _).symm_apply_apply g.hom)⟩
instance instFaithfulSmoothToLogSmooth (S : Scheme.{u}) : (smoothToLogSmooth S).Faithful where
  map_injective h := (SmoothOver.forget S).map_injective
    (Over.OverMorphism.ext (congrArg (fun m ↦ m.hom.baseHom) h))
/-- Terminal object `(Spec k, ∅)` of `lSm/(Spec k, ∅)`. -/
def terminalLogSmooth (k : Type u) [Field k] : LogSmoothOver (LogScheme.trivial (Spec (.of k))) :=
  (smoothToLogSmooth (Spec (.of k))).obj (SmoothOver.base (Spec (.of k)))
/-- `terminalLogSmooth k` is terminal in `LogSmoothOver (LogScheme.trivial (Spec (.of k)))`. -/
def isTerminalTerminalLogSmooth (k : Type u) [Field k] : IsTerminal (terminalLogSmooth k) := by
  have h0 : (terminalLogSmooth k).hom = 𝟙 (LogScheme.trivial (Spec (.of k))) := by
    dsimp [terminalLogSmooth, smoothToLogSmooth]
    change LogScheme.trivialFunctor.map (𝟙 (Spec (.of k))) = 𝟙 _
    exact LogScheme.trivialFunctor.map_id (Spec (.of k))
  exact IsTerminal.ofUniqueHom
    (fun X ↦ ⟨X.hom, (congrArg (X.hom ≫ ·) h0).trans (Category.comp_id X.hom)⟩)
    (fun X m ↦ LogSmoothOver.hom_ext
      ((Category.comp_id m.hom).symm.trans ((congrArg (m.hom ≫ ·) h0.symm).trans m.w)))
/-- Compactified projective box `□̅_k = (ℙ¹_k, {∞})` as an object of `lSm/(Spec k, ∅)`. -/
@[expose] def boxLogSmoothObj (k : Type u) [Field k] :
    LogSmoothOver (LogScheme.trivial (Spec (.of k))) where
  obj := LogScheme.boxInterval k
  hom := LogScheme.boxOverSpec k
  isLogSmooth := by
    rw [isLogSmoothOverHom_iff]
    refine ⟨LogScheme.isFS_boxInterval k, LogScheme.isFS_trivial _,
      LogScheme.isLogSmooth_boxOverSpec k, ?_, ?_, ?_⟩ <;>
      (rw [LogScheme.boxOverSpec_baseHom]; infer_instance)
theorem boxLogSmoothObj_hom (k : Type u) [Field k] :
    (boxLogSmoothObj k).hom = LogScheme.boxOverSpec k := by rfl
/-- Canonical structure morphism `□̅_k ⟶ (Spec k, ∅)` in `lSm/k`. -/
def boxToTerminal (k : Type u) [Field k] : boxLogSmoothObj k ⟶ terminalLogSmooth k where
  hom := LogScheme.boxOverSpec k
  w := by
    dsimp [terminalLogSmooth, smoothToLogSmooth, boxLogSmoothObj]
    change LogScheme.boxOverSpec k ≫ LogScheme.trivialFunctor.map (𝟙 (Spec (.of k))) = _
    rw [LogScheme.trivialFunctor.map_id, Category.comp_id]
private theorem quasiCompact_to_spec_field {k : Type u} [Field k] {X : Scheme.{u}}
    [CompactSpace X] (f : X ⟶ Spec (.of k)) : QuasiCompact f :=
  ⟨fun U _ _ ↦ by
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx⟩ := hU
      have htop : U = Set.univ := Set.eq_univ_of_forall fun y ↦ by rwa [Subsingleton.elim y x]
      rw [htop, Set.preimage_univ]; exact isCompact_univ
    · rw [Set.not_nonempty_iff_eq_empty.mp hU, Set.preimage_empty]; exact isCompact_empty⟩
/-- Standard `0`-chart affine line `(𝔸¹_k, ∅) = (Spec k[X], ∅)` in `lSm/k`. -/
def affineLineChartLogSmoothObj (k : Type u) [Field k] :
    LogSmoothOver (LogScheme.trivial (Spec (.of k))) :=
  have _ : Smooth (projectiveLine k ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  let p : Spec (.of k[X]) ⟶ Spec (.of k) :=
    projectiveLine.polynomialChartι k 0 ≫ (projectiveLine k ↘ Spec (.of k))
  { obj := LogScheme.trivial (Spec (.of k[X]))
    hom := LogScheme.trivialFunctor.map p
    isLogSmooth := ⟨LogScheme.isFS_trivial _, LogScheme.isFS_trivial _,
      LogScheme.Hom.isLogSmooth_trivialFunctor_map p,
      inferInstanceAs (IsSeparated p), inferInstanceAs (LocallyOfFiniteType p),
      quasiCompact_to_spec_field p⟩ }
/-- Projective line `(ℙ¹_k, ∅)` equipped with the trivial log structure in `lSm/k`. -/
def projectiveLineTrivialLogSmoothObj (k : Type u) [Field k] :
    LogSmoothOver (LogScheme.trivial (Spec (.of k))) :=
  have _ : Smooth (projectiveLine k ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 _
  { obj := LogScheme.trivial (projectiveLine k)
    hom := LogScheme.trivialFunctor.map (projectiveLine k ↘ Spec (.of k))
    isLogSmooth := ⟨LogScheme.isFS_trivial _, LogScheme.isFS_trivial _,
      LogScheme.Hom.isLogSmooth_trivialFunctor_map _,
      inferInstanceAs (IsSeparated (projectiveLine k ↘ Spec (.of k))),
      inferInstanceAs (LocallyOfFiniteType (projectiveLine k ↘ Spec (.of k))),
      inferInstanceAs (QuasiCompact (projectiveLine k ↘ Spec (.of k)))⟩ }
/-- Canonical interior inclusion `(𝔸¹_k, ∅) ⟶ □̅_k` in `lSm/k`. -/
def affineToBoxLogSmooth (k : Type u) [Field k] :
    affineLineChartLogSmoothObj k ⟶ boxLogSmoothObj k where
  hom := LogScheme.boxIntervalAffineLift k
  w := by
    apply (LogScheme.forgetTrivialHomEquiv _ _).injective
    change (LogScheme.boxIntervalAffineLift k).baseHom ≫ (LogScheme.boxOverSpec k).baseHom = _
    rw [LogScheme.boxIntervalAffineLift_baseHom, LogScheme.boxOverSpec_baseHom]; rfl
/-- Canonical log-forgetting morphism `□̅_k ⟶ (ℙ¹_k, ∅)` in `lSm/k`. -/
def boxToProjectiveLineLogSmooth (k : Type u) [Field k] :
    boxLogSmoothObj k ⟶ projectiveLineTrivialLogSmoothObj k where
  hom := LogScheme.toTrivial (LogScheme.boxInterval k)
  w := by
    apply (LogScheme.forgetTrivialHomEquiv _ _).injective
    change (LogScheme.toTrivial (LogScheme.boxInterval k)).baseHom ≫ _ =
      (LogScheme.boxOverSpec k).baseHom
    rw [LogScheme.boxOverSpec_baseHom]; exact Category.id_comp _
/-- `0`-section `(Spec k, ∅) ⟶ □̅_k` in `lSm/k`. -/
def boxZeroSection (k : Type u) [Field k] : terminalLogSmooth k ⟶ boxLogSmoothObj k :=
  let s0 : Spec (.of k) ⟶ Spec (.of k[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)))
  have hs0 : s0 ≫ (affineLineChartLogSmoothObj k).hom.baseHom =
      (terminalLogSmooth k).hom.baseHom := by
    dsimp [affineLineChartLogSmoothObj, terminalLogSmooth, smoothToLogSmooth, s0]
    change s0 ≫ projectiveLine.polynomialChartι k 0 ≫ projectiveLine k ↘ Spec (.of k) = 𝟙 _
    rw [projectiveLine.polynomialChartι_over k 0, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp : (Polynomial.evalRingHom (0 : k)).comp (algebraMap k k[X]) = RingHom.id k :=
      RingHom.ext fun _ ↦ Polynomial.eval_C
    rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]
  (⟨LogScheme.trivialFunctor.map s0,
      (LogScheme.forgetTrivialHomEquiv _ _).injective hs0⟩ :
    terminalLogSmooth k ⟶ affineLineChartLogSmoothObj k) ≫ affineToBoxLogSmooth k
/-- `1`-section `(Spec k, ∅) ⟶ □̅_k` in `lSm/k`. -/
def boxOneSection (k : Type u) [Field k] : terminalLogSmooth k ⟶ boxLogSmoothObj k :=
  let s1 : Spec (.of k) ⟶ Spec (.of k[X]) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : k)))
  have hs1 : s1 ≫ (affineLineChartLogSmoothObj k).hom.baseHom =
      (terminalLogSmooth k).hom.baseHom := by
    dsimp [affineLineChartLogSmoothObj, terminalLogSmooth, smoothToLogSmooth, s1]
    change s1 ≫ projectiveLine.polynomialChartι k 0 ≫ projectiveLine k ↘ Spec (.of k) = 𝟙 _
    rw [projectiveLine.polynomialChartι_over k 0, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hcomp : (Polynomial.evalRingHom (1 : k)).comp (algebraMap k k[X]) = RingHom.id k :=
      RingHom.ext fun _ ↦ Polynomial.eval_C
    rw [hcomp, CommRingCat.ofHom_id, Spec.map_id]
  (⟨LogScheme.trivialFunctor.map s1,
      (LogScheme.forgetTrivialHomEquiv _ _).injective hs1⟩ :
    terminalLogSmooth k ⟶ affineLineChartLogSmoothObj k) ≫ affineToBoxLogSmooth k
theorem not_isIso_affineToBoxLogSmooth (k : Type u) [Field k] :
    ¬ IsIso (affineToBoxLogSmooth k) := fun _ ↦
  LogScheme.not_isIso_boxInterval_affineLift k
    (inferInstanceAs (IsIso ((LogSmoothOver.forgetToLogScheme _).map (affineToBoxLogSmooth k))))
theorem not_isIso_boxToProjectiveLineLogSmooth (k : Type u) [Field k] :
    ¬ IsIso (boxToProjectiveLineLogSmooth k) := fun _ ↦
  LogScheme.not_isIso_boxInterval_toTrivial k (inferInstanceAs
    (IsIso ((LogSmoothOver.forgetToLogScheme _).map (boxToProjectiveLineLogSmooth k))))
private theorem isEmpty_iso_boxInterval_trivial (k : Type u) [Field k] (X₀ : Scheme.{u}) :
    IsEmpty (LogScheme.boxInterval k ≅ LogScheme.trivial X₀) :=
  ⟨fun e ↦ by
    have h1 : e.hom.IsStrict := LogScheme.Hom.IsStrict.of_isIso e.hom
    have h2 : (LogScheme.trivialFunctor.map e.inv.baseHom).IsStrict :=
      LogScheme.Hom.isStrict_trivialFunctor_map _
    have heq : e.hom ≫ LogScheme.trivialFunctor.map e.inv.baseHom =
        LogScheme.toTrivial (LogScheme.boxInterval k) :=
      (LogScheme.forgetTrivialHomEquiv _ _).injective (by
        change e.hom.baseHom ≫ e.inv.baseHom = 𝟙 _
        exact congrArg LogScheme.Hom.baseHom e.hom_inv_id)
    have h3 := h1.comp h2; rw [heq] at h3
    exact LogScheme.not_isStrict_boxInterval_toTrivial k h3⟩
/-- `(𝔸¹_k, ∅)` and `□̅_k` are non-isomorphic in `lSm/k`. -/
theorem isEmpty_iso_affine_box (k : Type u) [Field k] :
    IsEmpty (affineLineChartLogSmoothObj k ≅ boxLogSmoothObj k) :=
  ⟨fun e ↦ (isEmpty_iso_boxInterval_trivial k (Spec (.of k[X]))).false
    ((LogSmoothOver.forgetToLogScheme _).mapIso e.symm)⟩
/-- `□̅_k` and `(ℙ¹_k, ∅)` are non-isomorphic in `lSm/k`. -/
theorem isEmpty_iso_box_projectiveLine (k : Type u) [Field k] :
    IsEmpty (boxLogSmoothObj k ≅ projectiveLineTrivialLogSmoothObj k) :=
  ⟨fun e ↦ (isEmpty_iso_boxInterval_trivial k (projectiveLine k)).false
    ((LogSmoothOver.forgetToLogScheme _).mapIso e)⟩
/-- `(𝔸¹_k, ∅)` and `(ℙ¹_k, ∅)` are non-isomorphic in `lSm/k`. -/
theorem isEmpty_iso_affine_projectiveLine (k : Type u) [Field k] :
    IsEmpty (affineLineChartLogSmoothObj k ≅ projectiveLineTrivialLogSmoothObj k) :=
  ⟨fun e ↦ by
    let _ : _root_.AlgebraicGeometry.IsIntegral (projectiveLine k) := projectiveLine.isIntegral k
    have hfP : IsField Γ(projectiveLine k, ⊤) :=
      isField_of_universallyClosed k (projectiveLine k ↘ Spec (.of k))
    let e₀ : Spec (.of k[X]) ≅ projectiveLine k := (LogSmoothOver.forgetToScheme _).mapIso e
    let er : Γ(projectiveLine k, ⊤) ≃+* k[X] :=
      ((Scheme.Γ.mapIso e₀.op) ≪≫ Scheme.ΓSpecIso (.of k[X])).commRingCatIsoToRingEquiv
    exact Polynomial.not_isField k (er.symm.toMulEquiv.isField hfP)⟩
/-- Nine Grothendieck topologies on `lSm/S` studied in logarithmic motivic homotopy theory. -/
inductive LogTopology : Type
  | zar | sNis | div | dZar | dNis | sEt | kEt | lEt | dEt
  deriving DecidableEq, Repr
/-- Strict Zariski precoverage on `LogSmoothOver S`. -/
@[expose] def strictZariskiPrecoverage (S : LogScheme.{u}) : Precoverage (LogSmoothOver S) where
  coverings X := { R : Presieve X | (∀ ⦃Y : LogSmoothOver S⦄ ⦃f : Y ⟶ X⦄, R f → f.hom.IsStrict) ∧
    R.map (LogSmoothOver.forgetToScheme S) ∈
      Scheme.zariskiPrecoverage ((LogSmoothOver.forgetToScheme S).obj X) }
/-- Strict Nisnevich precoverage on `LogSmoothOver S`. -/
@[expose] def strictNisnevichPrecoverage (S : LogScheme.{u}) : Precoverage (LogSmoothOver S) where
  coverings X := { R : Presieve X | (∀ ⦃Y : LogSmoothOver S⦄ ⦃f : Y ⟶ X⦄, R f → f.hom.IsStrict) ∧
    R.map (LogSmoothOver.forgetToScheme S) ∈
      Scheme.nisnevichPrecoverage ((LogSmoothOver.forgetToScheme S).obj X) }
/-- Dividing precoverage on `LogSmoothOver S` generated by single log modifications. -/
@[expose] def dividingPrecoverage (S : LogScheme.{u}) : Precoverage (LogSmoothOver S) where
  coverings X := { R : Presieve X | ∃ (Y : LogSmoothOver S) (f : Y ⟶ X), R = Presieve.singleton f ∧
    f.hom.IsLogModification }
/-- Strict étale precoverage on `LogSmoothOver S`. -/
@[expose] def strictEtalePrecoverage (S : LogScheme.{u}) : Precoverage (LogSmoothOver S) where
  coverings X := { R : Presieve X | (∀ ⦃Y : LogSmoothOver S⦄ ⦃f : Y ⟶ X⦄, R f → f.hom.IsStrict) ∧
    R.map (LogSmoothOver.forgetToScheme S) ∈
      Scheme.etalePrecoverage ((LogSmoothOver.forgetToScheme S).obj X) }
/-- Kummer étale precoverage on `LogSmoothOver S`. -/
@[expose] def kummerEtalePrecoverage (S : LogScheme.{u}) : Precoverage (LogSmoothOver S) where
  coverings X := { R : Presieve X |
    (∀ ⦃Y : LogSmoothOver S⦄ ⦃f : Y ⟶ X⦄, R f → f.hom.IsKummerLogEtale) ∧
    ∀ x : X.obj.base, ∃ (Y : LogSmoothOver S) (f : Y ⟶ X) (_ : R f) (y : Y.obj.base),
      f.hom.baseHom y = x }
/-- Grothendieck topology on `LogSmoothOver S` attached to `t : LogTopology`. -/
@[expose] def logGrothendieckTopology (S : LogScheme.{u}) :
    LogTopology → GrothendieckTopology (LogSmoothOver S)
  | .zar => (strictZariskiPrecoverage S).toGrothendieck
  | .sNis => (strictNisnevichPrecoverage S).toGrothendieck
  | .div => (dividingPrecoverage S).toGrothendieck
  | .dZar => (strictZariskiPrecoverage S ⊔ dividingPrecoverage S).toGrothendieck
  | .dNis => (strictNisnevichPrecoverage S ⊔ dividingPrecoverage S).toGrothendieck
  | .sEt => (strictEtalePrecoverage S).toGrothendieck
  | .kEt => (kummerEtalePrecoverage S).toGrothendieck
  | .lEt => (kummerEtalePrecoverage S ⊔ dividingPrecoverage S).toGrothendieck
  | .dEt => (strictEtalePrecoverage S ⊔ dividingPrecoverage S).toGrothendieck
theorem logGrothendieckTopology_dZar (S : LogScheme.{u}) : logGrothendieckTopology S .dZar =
    logGrothendieckTopology S .zar ⊔ logGrothendieckTopology S .div :=
  Precoverage.toGrothendieck_sup _ _
theorem logGrothendieckTopology_dNis (S : LogScheme.{u}) : logGrothendieckTopology S .dNis =
    logGrothendieckTopology S .sNis ⊔ logGrothendieckTopology S .div :=
  Precoverage.toGrothendieck_sup _ _
theorem logGrothendieckTopology_lEt (S : LogScheme.{u}) : logGrothendieckTopology S .lEt =
    logGrothendieckTopology S .kEt ⊔ logGrothendieckTopology S .div :=
  Precoverage.toGrothendieck_sup _ _
theorem logGrothendieckTopology_dEt (S : LogScheme.{u}) : logGrothendieckTopology S .dEt =
    logGrothendieckTopology S .sEt ⊔ logGrothendieckTopology S .div :=
  Precoverage.toGrothendieck_sup _ _
theorem logGrothendieckTopology_sNis_le_dNis (S : LogScheme.{u}) :
    logGrothendieckTopology S .sNis ≤ logGrothendieckTopology S .dNis := by
  rw [logGrothendieckTopology_dNis]; exact le_sup_left
theorem logGrothendieckTopology_div_le_dNis (S : LogScheme.{u}) :
    logGrothendieckTopology S .div ≤ logGrothendieckTopology S .dNis := by
  rw [logGrothendieckTopology_dNis]; exact le_sup_right
theorem logGrothendieckTopology_kEt_le_lEt (S : LogScheme.{u}) :
    logGrothendieckTopology S .kEt ≤ logGrothendieckTopology S .lEt := by
  rw [logGrothendieckTopology_lEt]; exact le_sup_left
theorem logGrothendieckTopology_div_le_lEt (S : LogScheme.{u}) :
    logGrothendieckTopology S .div ≤ logGrothendieckTopology S .lEt := by
  rw [logGrothendieckTopology_lEt]; exact le_sup_right
end OverCategoriesAndTopologies
/-! ### 2. Normalization of Integral Subschemes and Finite Log Correspondences -/
section FiniteLogCorrespondences
private theorem quasiCompact_of_subsingleton_dom {A B : Scheme.{u}} [Subsingleton A]
    (g : A ⟶ B) : QuasiCompact g :=
  ⟨fun _ _ _ ↦ (Set.Subsingleton.finite Set.subsingleton_of_subsingleton).isCompact⟩
instance instQuasiCompactFromSpecFunctionField (Z : Scheme.{u})
    [_root_.AlgebraicGeometry.IsIntegral Z] : QuasiCompact (Z.fromSpecStalk (genericPoint Z)) :=
  have _ : Subsingleton ↥(Spec Z.functionField) := inferInstance
  quasiCompact_of_subsingleton_dom _
instance instQuasiSeparatedFromSpecFunctionField (Z : Scheme.{u})
    [_root_.AlgebraicGeometry.IsIntegral Z] : QuasiSeparated (Z.fromSpecStalk (genericPoint Z)) :=
  have _ : Subsingleton ↥(Spec Z.functionField) := inferInstance
  ⟨quasiCompact_of_subsingleton_dom _⟩
/-- Integral normalization `Z^N` of an integral scheme `Z` inside `Spec (Z.functionField)`. -/
def integralNormalization (Z : Scheme.{u}) [_root_.AlgebraicGeometry.IsIntegral Z] : Scheme.{u} :=
  (Z.fromSpecStalk (genericPoint Z)).normalization
/-- Canonical integral normalization morphism `ν : Z^N ⟶ Z`. -/
def integralNormalizationMap (Z : Scheme.{u}) [_root_.AlgebraicGeometry.IsIntegral Z] :
    integralNormalization Z ⟶ Z := (Z.fromSpecStalk (genericPoint Z)).fromNormalization
variable (k : Type u) [Field k]
/-- Underlying scheme fiber product `X ×_k Y` for `X, Y ∈ lSm/k`. -/
abbrev logFiberProd (X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) : Scheme.{u} :=
  Limits.pullback X.hom.baseHom Y.hom.baseHom
/-- First projection `X ×_k Y ⟶ X.obj.base`. -/
abbrev logFiberProdFst (X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
    logFiberProd k X Y ⟶ X.obj.base := Limits.pullback.fst X.hom.baseHom Y.hom.baseHom
/-- Second projection `X ×_k Y ⟶ Y.obj.base`. -/
abbrev logFiberProdSnd (X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
    logFiberProd k X Y ⟶ Y.obj.base := Limits.pullback.snd X.hom.baseHom Y.hom.baseHom
/-- Normalization log-lift condition: on the normalization `Z^N` of `I.subscheme ⊆ X ×_k Y`, the
pullback log structure `p_{log}^* ℳ_X` is `fs` and admits a log lift `(Z^N, L) ⟶ Y`. -/
def HasNormalizationLogLift (X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k))))
    (I : (logFiberProd k X Y).IdealSheafData)
    (hInt : _root_.AlgebraicGeometry.IsIntegral I.subscheme) : Prop :=
  let _ := hInt; let ZN := integralNormalization I.subscheme
  let ν := integralNormalizationMap I.subscheme
  ∃ (L : ZN.LogStructure) (π : (⟨ZN, L⟩ : LogScheme.{u}) ⟶ X.obj)
    (q : (⟨ZN, L⟩ : LogScheme.{u}) ⟶ Y.obj), (⟨ZN, L⟩ : LogScheme.{u}).IsFS ∧
    π.baseHom = ν ≫ I.subschemeι ≫ logFiberProdFst k X Y ∧ π.IsStrict ∧
    q.baseHom = ν ≫ I.subschemeι ≫ logFiberProdSnd k X Y
theorem hasNormalizationLogLift_def (X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k))))
    (I : (logFiberProd k X Y).IdealSheafData)
    (hInt : _root_.AlgebraicGeometry.IsIntegral I.subscheme) :
    HasNormalizationLogLift k X Y I hInt =
      (let _ := hInt; let ZN := integralNormalization I.subscheme
       let ν := integralNormalizationMap I.subscheme
       ∃ (L : ZN.LogStructure) (π : (⟨ZN, L⟩ : LogScheme.{u}) ⟶ X.obj)
         (q : (⟨ZN, L⟩ : LogScheme.{u}) ⟶ Y.obj), (⟨ZN, L⟩ : LogScheme.{u}).IsFS ∧
         π.baseHom = ν ≫ I.subschemeι ≫ logFiberProdFst k X Y ∧ π.IsStrict ∧
         q.baseHom = ν ≫ I.subschemeι ≫ logFiberProdSnd k X Y) := by rfl
/-- `HasNormalizationLogLift` holds automatically when `X` and `Y` have trivial log structures. -/
theorem hasNormalizationLogLift_trivial {X₀ Y₀ : SmoothOver (Spec (.of k))}
    (I : (logFiberProd k ((smoothToLogSmooth (Spec (.of k))).obj X₀)
      ((smoothToLogSmooth (Spec (.of k))).obj Y₀)).IdealSheafData)
    (hInt : _root_.AlgebraicGeometry.IsIntegral I.subscheme) :
    HasNormalizationLogLift k ((smoothToLogSmooth (Spec (.of k))).obj X₀)
      ((smoothToLogSmooth (Spec (.of k))).obj Y₀) I hInt := by
  let _ := hInt; let ZN := integralNormalization I.subscheme
  let ν := integralNormalizationMap I.subscheme
  exact ⟨Scheme.LogStructure.trivial ZN,
    LogScheme.trivialFunctor.map (ν ≫ I.subschemeι ≫ logFiberProdFst k _ _),
    LogScheme.trivialFunctor.map (ν ≫ I.subschemeι ≫ logFiberProdSnd k _ _),
    LogScheme.isFS_trivial ZN, rfl, LogScheme.Hom.isStrict_trivialFunctor_map _, rfl⟩
/-- An *elementary finite log correspondence* from `X` to `Y` in `lSm/k`: an integral closed
subscheme `Z ⊆ X ×_k Y` finite and surjective over an irreducible component of `X`, with an `fs`
pullback log structure on `Z^N` admitting a log morphism `Z^N ⟶ Y`. -/
@[ext] structure ElementaryLogCorrespondence
    (X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) : Type u where
  /-- Defining ideal sheaf of `Z ⊆ X ×_k Y`. -/
  ideal : (logFiberProd k X Y).IdealSheafData
  /-- `Z` is an integral scheme. -/
  isIntegral_subscheme : _root_.AlgebraicGeometry.IsIntegral ideal.subscheme
  /-- `Z ⟶ X` is finite. -/
  isFinite_fst : IsFinite (ideal.subschemeι ≫ logFiberProdFst k X Y)
  /-- `Z ⟶ X` surjects onto an irreducible component of `X`. -/
  surj_irreducibleComponent :
    Set.range (ideal.subschemeι ≫ logFiberProdFst k X Y) ∈ irreducibleComponents X.obj.base
  /-- Normalization log-lift witness `Z^N ⟶ Y`. -/
  hasNormalizationLift : HasNormalizationLogLift k X Y ideal isIntegral_subscheme
/-- Group `lCor_k(X, Y)` of finite logarithmic correspondences from `X` to `Y` in `lSm/k`. -/
abbrev FiniteLogCorrespondenceGroup
    (X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) : Type u :=
  FreeAbelianGroup (ElementaryLogCorrespondence k X Y)
/-- Bijection between elementary log correspondences on trivial log schemes and `ElemCor_k`. -/
def trivialLogCorrespondenceEquiv (X₀ Y₀ : SmoothOver (Spec (.of k))) :
    ElementaryLogCorrespondence k ((smoothToLogSmooth (Spec (.of k))).obj X₀)
      ((smoothToLogSmooth (Spec (.of k))).obj Y₀) ≃
    MotivicHomotopy.ElementaryCorrespondence k X₀ Y₀ where
  toFun V := ⟨V.ideal, V.isIntegral_subscheme, V.isFinite_fst, V.surj_irreducibleComponent⟩
  invFun W := ⟨W.ideal, W.isIntegral_subscheme, W.isFinite_fst, W.surj_irreducibleComponent,
    hasNormalizationLogLift_trivial k W.ideal W.isIntegral_subscheme⟩
  left_inv _ := ElementaryLogCorrespondence.ext rfl
  right_inv _ := MotivicHomotopy.ElementaryCorrespondence.ext rfl
/-- Canonical isomorphism `lCor_k((X₀, ∅), (Y₀, ∅)) ≃+ Cor_k(X₀, Y₀)`. -/
def trivialFiniteLogCorrespondenceAddEquiv (X₀ Y₀ : SmoothOver (Spec (.of k))) :
    FiniteLogCorrespondenceGroup k ((smoothToLogSmooth (Spec (.of k))).obj X₀)
      ((smoothToLogSmooth (Spec (.of k))).obj Y₀) ≃+
    MotivicHomotopy.FiniteCorrespondenceGroup k X₀ Y₀ :=
  FreeAbelianGroup.equivOfEquiv (trivialLogCorrespondenceEquiv k X₀ Y₀)
/-- Identity elementary log correspondence on `(Spec k, ∅)`. -/
def idElementaryLogCorrespondenceBase :
    ElementaryLogCorrespondence k (terminalLogSmooth k) (terminalLogSmooth k) :=
  (trivialLogCorrespondenceEquiv k (SmoothOver.base (Spec (.of k)))
    (SmoothOver.base (Spec (.of k)))).symm (MotivicHomotopy.idElementaryCorrespondence k)
/-- `lCor_k((Spec k, ∅), (Spec k, ∅))` is nontrivial. -/
theorem nontrivial_finiteLogCorrespondenceGroup_base :
    Nontrivial (FiniteLogCorrespondenceGroup k (terminalLogSmooth k) (terminalLogSmooth k)) :=
  ⟨0, FreeAbelianGroup.of (idElementaryLogCorrespondenceBase k),
    (FreeAbelianGroup.of_ne_zero _).symm⟩
/-- Generating quiver vertices for `FiniteLogCor k`. -/
structure LogCorQuiverObj : Type (u + 1) where
  /-- Wrap `X ∈ lSm/k` into the logarithmic correspondence quiver. -/
  mk ::
  /-- Underlying object of `lSm/k`. -/
  asLogSmooth : LogSmoothOver (LogScheme.trivial (Spec (.of k)))
/-- Generating arrows of `LogCorQuiverObj k`. -/
abbrev LogCorGenHom (X Y : LogCorQuiverObj k) : Type u :=
  (X.asLogSmooth ⟶ Y.asLogSmooth) ⊕ ElementaryLogCorrespondence k X.asLogSmooth Y.asLogSmooth
instance instQuiverLogCorQuiverObj : Quiver (LogCorQuiverObj k) := ⟨LogCorGenHom k⟩
/-- Free preadditive path category generated by `LogCorQuiverObj k`. -/
abbrev FreeLogCorCat : Type (u + 1) := FreePreadditive (Paths (LogCorQuiverObj k))
/-- Path-category object wrapper for `X ∈ lSm/k`. -/
abbrev logPathObj (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
    Paths (LogCorQuiverObj k) := (Paths.of (LogCorQuiverObj k)).obj ⟨X⟩
/-- Free-preadditive object wrapper for `X ∈ lSm/k`. -/
abbrev logFreeObj (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) : FreeLogCorCat k :=
  (FreePreadditive.of (Paths (LogCorQuiverObj k))).obj (logPathObj k X)
/-- Single graph generator in `FreeLogCorCat k`. -/
def singleLogGraph {X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} (f : X ⟶ Y) :
    logFreeObj k X ⟶ logFreeObj k Y :=
  (FreePreadditive.of (Paths (LogCorQuiverObj k))).map ((Paths.of (LogCorQuiverObj k)).map
    (@Sum.inl _ (ElementaryLogCorrespondence k X Y) f : LogCorGenHom k ⟨X⟩ ⟨Y⟩))
/-- Single elementary log-correspondence generator in `FreeLogCorCat k`. -/
def singleLogElem {X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))}
    (V : ElementaryLogCorrespondence k X Y) : logFreeObj k X ⟶ logFreeObj k Y :=
  (FreePreadditive.of (Paths (LogCorQuiverObj k))).map
    ((Paths.of (LogCorQuiverObj k)).map (@Sum.inr (X ⟶ Y) _ V : LogCorGenHom k ⟨X⟩ ⟨Y⟩))
/-- Linear embedding of `FiniteLogCorrespondenceGroup k X Y` into `FreeLogCorCat k`. -/
def embedFreeLogCycle {X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} :
    FiniteLogCorrespondenceGroup k X Y →+ (logFreeObj k X ⟶ logFreeObj k Y) :=
  FreeAbelianGroup.lift (singleLogElem k)
/-- Linear embedding of Voevodsky's `FiniteCorrespondenceGroup k X₀ Y₀` into `FreeLogCorCat k`. -/
def embedClassicalCycle {X₀ Y₀ : SmoothOver (Spec (.of k))} :
    MotivicHomotopy.FiniteCorrespondenceGroup k X₀ Y₀ →+
      (logFreeObj k ((smoothToLogSmooth (Spec (.of k))).obj X₀) ⟶
        logFreeObj k ((smoothToLogSmooth (Spec (.of k))).obj Y₀)) :=
  (embedFreeLogCycle k).comp (trivialFiniteLogCorrespondenceAddEquiv k X₀ Y₀).symm.toAddMonoidHom
/-- Defining relations of the preadditive finite logarithmic correspondence category `lCor/k`. -/
inductive LogCorRel : HomRel (FreeLogCorCat k)
  | id_graph (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
      LogCorRel (singleLogGraph k (𝟙 X)) (𝟙 (logFreeObj k X))
  | comp_graph {X Y Z : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} (f : X ⟶ Y) (g : Y ⟶ Z) :
      LogCorRel (singleLogGraph k (f ≫ g)) (singleLogGraph k f ≫ singleLogGraph k g)
  | triv_graph_eq_cycle {X₀ Y₀ : SmoothOver (Spec (.of k))} (f : X₀ ⟶ Y₀) :
      LogCorRel (singleLogGraph k ((smoothToLogSmooth (Spec (.of k))).map f))
        (embedClassicalCycle k (MotivicHomotopy.graphCorrespondence k f))
  | triv_comp_elem {X₀ Y₀ Z₀ : SmoothOver (Spec (.of k))}
      (W₁ : MotivicHomotopy.ElementaryCorrespondence k X₀ Y₀)
      (W₂ : MotivicHomotopy.ElementaryCorrespondence k Y₀ Z₀) :
      LogCorRel (singleLogElem k ((trivialLogCorrespondenceEquiv k X₀ Y₀).symm W₁) ≫
          singleLogElem k ((trivialLogCorrespondenceEquiv k Y₀ Z₀).symm W₂))
        (embedClassicalCycle k (MotivicHomotopy.serreElementaryComp k W₁ W₂))
/-- Preadditive category `lCor/k` of finite logarithmic correspondences over `k`. -/
abbrev FiniteLogCor : Type (u + 1) := CategoryTheory.Quotient (AddCongruence (LogCorRel k))
instance instPreadditiveFiniteLogCor : Preadditive (FiniteLogCor k) :=
  instPreadditiveQuotientAddCongruence (LogCorRel k)
/-- Object constructor `lSm/k → lCor/k`. -/
abbrev FiniteLogCor.of (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) : FiniteLogCor k :=
  (CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))).obj (logFreeObj k X)
/-- Canonical graph functor `lSm/k ⥤ lCor/k`. -/
@[expose] def logGraphFunctor :
    LogSmoothOver (LogScheme.trivial (Spec (.of k))) ⥤ FiniteLogCor k where
  obj X := FiniteLogCor.of k X
  map f := (CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))).map (singleLogGraph k f)
  map_id X := CategoryTheory.Quotient.sound (AddCongruence (LogCorRel k))
    (AddCongruence.of_rel (LogCorRel.id_graph X))
  map_comp f g := CategoryTheory.Quotient.sound (AddCongruence (LogCorRel k))
    (AddCongruence.of_rel (LogCorRel.comp_graph f g))
@[simp] theorem logGraphFunctor_obj (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
    (logGraphFunctor k).obj X = FiniteLogCor.of k X := by rfl
/-- Canonical additive homomorphism `lCor_k(X, Y) →+ Hom_{lCor/k}(X, Y)`. -/
def logCycleToHom {X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} :
    FiniteLogCorrespondenceGroup k X Y →+ (FiniteLogCor.of k X ⟶ FiniteLogCor.of k Y) :=
  have _ : (CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))).Additive :=
    CategoryTheory.Quotient.functor_additive (AddCongruence (LogCorRel k))
      (fun _ _ _ _ _ _ h1 h2 ↦ AddCongruence.add h1 h2)
  ((CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))).mapAddHom).comp
    (embedFreeLogCycle k)
private def trivToLogQuiverPrefunctor :
    MotivicHomotopy.CorQuiverObj k ⥤q Paths (LogCorQuiverObj k) where
  obj U := logPathObj k ((smoothToLogSmooth (Spec (.of k))).obj U.asSmooth)
  map {U V} e := Sum.elim
    (fun f ↦ (Paths.of (LogCorQuiverObj k)).map
      (@Sum.inl _ (ElementaryLogCorrespondence k _ _) ((smoothToLogSmooth (Spec (.of k))).map f) :
        LogCorGenHom k ⟨_⟩ ⟨_⟩))
    (fun W ↦ (Paths.of (LogCorQuiverObj k)).map
      (@Sum.inr (_ ⟶ _) _ ((trivialLogCorrespondenceEquiv k U.asSmooth V.asSmooth).symm W) :
        LogCorGenHom k ⟨_⟩ ⟨_⟩)) e
private def trivToLogFreeLift : MotivicHomotopy.FreeCorCat k ⥤ FreeLogCorCat k :=
  FreePreadditive.liftFunctor
    (Paths.lift (trivToLogQuiverPrefunctor k) ⋙ FreePreadditive.of (Paths (LogCorQuiverObj k)))
private def trivToLogFreeComp : MotivicHomotopy.FreeCorCat k ⥤ FiniteLogCor k :=
  trivToLogFreeLift k ⋙ CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))
private instance instAdditiveTrivToLogFreeComp : (trivToLogFreeComp k).Additive :=
  have _ : (trivToLogFreeLift k).Additive := by dsimp [trivToLogFreeLift]; infer_instance
  have _ : (CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))).Additive :=
    CategoryTheory.Quotient.functor_additive (AddCongruence (LogCorRel k))
      (fun _ _ _ _ _ _ h1 h2 ↦ AddCongruence.add h1 h2)
  inferInstanceAs (trivToLogFreeLift k ⋙
    CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))).Additive
private theorem trivToLogFreeLift_singleGraph {U V : SmoothOver (Spec (.of k))} (f : U ⟶ V) :
    (trivToLogFreeLift k).map (MotivicHomotopy.singleGraph k f) =
      singleLogGraph k ((smoothToLogSmooth (Spec (.of k))).map f) := by
  rw [MotivicHomotopy.singleGraph_def]; dsimp only [trivToLogFreeLift, singleLogGraph]
  rw [FreePreadditive.liftFunctor_map_of]; dsimp [Functor.comp]
  exact congrArg (FreePreadditive.of _).map (Paths.lift_toPath (trivToLogQuiverPrefunctor k)
    (@Sum.inl _ (MotivicHomotopy.ElementaryCorrespondence k U V) f))
private theorem trivToLogFreeLift_singleElem {U V : SmoothOver (Spec (.of k))}
    (W : MotivicHomotopy.ElementaryCorrespondence k U V) :
    (trivToLogFreeLift k).map (MotivicHomotopy.singleElem k W) =
      singleLogElem k ((trivialLogCorrespondenceEquiv k U V).symm W) := by
  rw [MotivicHomotopy.singleElem_def]; dsimp only [trivToLogFreeLift, singleLogElem]
  rw [FreePreadditive.liftFunctor_map_of]; dsimp [Functor.comp]
  exact congrArg (FreePreadditive.of _).map
    (Paths.lift_toPath (trivToLogQuiverPrefunctor k) (@Sum.inr (U ⟶ V) _ W))
private theorem trivToLogFreeLift_embedFreeCycle {U V : SmoothOver (Spec (.of k))}
    (c : MotivicHomotopy.FiniteCorrespondenceGroup k U V) :
    (trivToLogFreeLift k).map (MotivicHomotopy.embedFreeCycle k c) = embedClassicalCycle k c := by
  have _ : (trivToLogFreeLift k).Additive := by dsimp [trivToLogFreeLift]; infer_instance
  induction c using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero, (trivToLogFreeLift k).map_zero, map_zero]; rfl
  | of W =>
    have h1 : MotivicHomotopy.embedFreeCycle k (FreeAbelianGroup.of W) =
        MotivicHomotopy.singleElem k W := FreeAbelianGroup.lift_apply_of _ W
    rw [h1, trivToLogFreeLift_singleElem]
    exact (FreeAbelianGroup.lift_apply_of (singleLogElem k)
      ((trivialLogCorrespondenceEquiv k U V).symm W)).symm
  | neg c ih => rw [map_neg, (trivToLogFreeLift k).map_neg, ih, map_neg]; rfl
  | add a b iha ihb => rw [map_add, (trivToLogFreeLift k).map_add, iha, ihb, map_add]; rfl
private theorem trivToLogFreeComp_rel ⦃A B : MotivicHomotopy.FreeCorCat k⦄ (u v : A ⟶ B)
    (hr : MotivicHomotopy.CorRel k u v) :
    (trivToLogFreeComp k).map u = (trivToLogFreeComp k).map v := by
  dsimp [trivToLogFreeComp]
  cases hr with
  | id_graph U =>
    rw [trivToLogFreeLift_singleGraph, (smoothToLogSmooth (Spec (.of k))).map_id,
      (trivToLogFreeLift k).map_id]
    exact CategoryTheory.Quotient.sound _ (AddCongruence.of_rel (LogCorRel.id_graph _))
  | comp_graph f g =>
    rw [(trivToLogFreeLift k).map_comp, trivToLogFreeLift_singleGraph,
      trivToLogFreeLift_singleGraph, trivToLogFreeLift_singleGraph,
      (smoothToLogSmooth (Spec (.of k))).map_comp]
    exact (CategoryTheory.Quotient.sound _ (AddCongruence.of_rel (LogCorRel.comp_graph _ _))).symm
  | graph_eq_cycle f =>
    rw [trivToLogFreeLift_singleGraph, trivToLogFreeLift_embedFreeCycle]
    exact CategoryTheory.Quotient.sound _ (AddCongruence.of_rel (LogCorRel.triv_graph_eq_cycle f))
  | comp_elem W₁ W₂ =>
    rw [(trivToLogFreeLift k).map_comp, trivToLogFreeLift_singleElem,
      trivToLogFreeLift_singleElem, trivToLogFreeLift_embedFreeCycle]
    exact CategoryTheory.Quotient.sound _ (AddCongruence.of_rel (LogCorRel.triv_comp_elem W₁ W₂))
/-- Canonical additive functor `ω : Cor_k ⥤ lCor_k` induced by equipping smooth `k`-schemes with
the trivial logarithmic structure. -/
def trivToLogCor : MotivicHomotopy.FiniteCor k ⥤ FiniteLogCor k :=
  CategoryTheory.Quotient.lift (AddCongruence (MotivicHomotopy.CorRel k)) (trivToLogFreeComp k)
    (fun _ _ _ _ huv ↦ map_eq_of_addCongruence (trivToLogFreeComp k) (trivToLogFreeComp_rel k) huv)
instance instAdditiveTrivToLogCor : (trivToLogCor k).Additive where
  map_add {_ _ α β} := by
    obtain ⟨u, rfl⟩ :=
      (CategoryTheory.Quotient.functor (AddCongruence (MotivicHomotopy.CorRel k))).map_surjective α
    obtain ⟨v, rfl⟩ :=
      (CategoryTheory.Quotient.functor (AddCongruence (MotivicHomotopy.CorRel k))).map_surjective β
    have _ : (CategoryTheory.Quotient.functor
        (AddCongruence (MotivicHomotopy.CorRel k))).Additive :=
      CategoryTheory.Quotient.functor_additive (AddCongruence (MotivicHomotopy.CorRel k))
        (fun _ _ _ _ _ _ h1 h2 ↦ AddCongruence.add h1 h2)
    rw [← (CategoryTheory.Quotient.functor (AddCongruence (MotivicHomotopy.CorRel k))).map_add]
    exact (trivToLogFreeComp k).map_add
/-- Compatibility of `trivToLogCor` with graph functors on `Sm/k` and `lSm/k`. -/
theorem graphFunctor_comp_trivToLogCor :
    MotivicHomotopy.graphFunctor k ⋙ trivToLogCor k =
      smoothToLogSmooth (Spec (.of k)) ⋙ logGraphFunctor k := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  simp only [Functor.comp_map]
  change (CategoryTheory.Quotient.functor (AddCongruence (LogCorRel k))).map
      ((trivToLogFreeLift k).map (MotivicHomotopy.singleGraph k f)) = _
  rw [trivToLogFreeLift_singleGraph]; rfl
end FiniteLogCorrespondences
/-! ### 3. Effective Log Motives, Rigidity Pullback, ROS, and Saito's Functor -/
section EffectiveLogMotives
variable (k : Type u) [Field k] (Λ : Type w) [CommRing Λ]
/-- Abelian category `PSh^ltr(k, Λ)` of additive contravariant functors from `FiniteLogCor k` to
`ModuleCat.{max (u + 1) w} Λ`. -/
abbrev PresheafWithLogTransfers : Type (max (u + 1) w + 1) :=
  (FiniteLogCor k)ᵒᵖ ⥤+ ModuleCat.{max (u + 1) w} Λ
instance instHasDerivedCategoryPresheafWithLogTransfers :
    HasDerivedCategory.{max (u + 1) w + 1} (PresheafWithLogTransfers k Λ) :=
  HasDerivedCategory.standard (PresheafWithLogTransfers k Λ)
instance instHasDerivedCategoryLogPresheaf :
    HasDerivedCategory.{max (u + 1) w + 1}
      ((LogSmoothOver (LogScheme.trivial (Spec (.of k))))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ) :=
  HasDerivedCategory.standard _
/-- Exact forgetful functor `PSh^ltr(k, Λ) ⥤ PSh(lSm/k, Λ)` along `logGraphFunctor k`. -/
def forgetLogTransfers :
    PresheafWithLogTransfers k Λ ⥤
      (LogSmoothOver (LogScheme.trivial (Spec (.of k))))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ :=
  AdditiveFunctor.forget _ _ ⋙
    ((Functor.whiskeringLeft _ _ (ModuleCat.{max (u + 1) w} Λ)).obj (logGraphFunctor k).op)
instance instAdditiveForgetLogTransfers : (forgetLogTransfers k Λ).Additive := by
  dsimp [forgetLogTransfers]; infer_instance
instance instPreservesFiniteLimitsForgetLogTransfers :
    PreservesFiniteLimits (forgetLogTransfers k Λ) := by
  dsimp [forgetLogTransfers]; exact comp_preservesFiniteLimits _ _
instance instPreservesFiniteColimitsForgetLogTransfers :
    PreservesFiniteColimits (forgetLogTransfers k Λ) := by
  dsimp [forgetLogTransfers]; exact comp_preservesFiniteColimits _ _
/-- Restriction functor `ω^* : PSh^ltr(k, Λ) ⥤ PSh^tr(k, Λ)` along `trivToLogCor k`. -/
def restrictLogTransfers :
    PresheafWithLogTransfers k Λ ⥤ MotivicHomotopy.PresheafWithTransfers k Λ where
  obj G := ⟨(trivToLogCor k).op ⋙ G.obj,
    have _ := G.property; inferInstanceAs ((trivToLogCor k).op ⋙ G.obj).Additive⟩
  map α := ObjectProperty.homMk (Functor.whiskerLeft (trivToLogCor k).op α.hom)
/-- Object property on `PresheafWithLogTransfers k Λ` cutting out `t`-sheaves with log transfers. -/
@[expose] def isSheafWithLogTransfers (t : LogTopology) :
    ObjectProperty (PresheafWithLogTransfers k Λ) :=
  fun G ↦ Presheaf.IsSheaf (logGrothendieckTopology (LogScheme.trivial (Spec (.of k))) t)
    ((forgetLogTransfers k Λ).obj G)
/-- Category `Shv_t^ltr(k, Λ)` of `t`-sheaves of `Λ`-modules with log transfers on `lSm/k`. -/
abbrev SheafWithLogTransfers (t : LogTopology) : Type (max (u + 1) w + 1) :=
  (isSheafWithLogTransfers k Λ t).FullSubcategory
/-- Zero object in `Shv_t^ltr(k, Λ)`. -/
def zeroSheafWithLogTransfers (t : LogTopology) : SheafWithLogTransfers k Λ t :=
  ⟨0, by
    let C := (LogSmoothOver (LogScheme.trivial (Spec (.of k))))ᵒᵖ
    have hZ : IsZero ((forgetLogTransfers k Λ).obj 0) :=
      Functor.map_isZero (forgetLogTransfers k Λ) (Limits.isZero_zero _)
    have hZc : IsZero ((Functor.const C).obj (0 : ModuleCat.{max (u + 1) w} Λ)) :=
      Functor.map_isZero (Functor.const C) (Limits.isZero_zero _)
    exact (Presheaf.isSheaf_of_iso_iff (hZ.iso hZc)).mpr
      (Presheaf.isSheaf_of_isTerminal _
        (Limits.isZero_zero (ModuleCat.{max (u + 1) w} Λ)).isTerminal)⟩
instance instInhabitedZeroSheafWithLogTransfers (t : LogTopology) :
    Zero (SheafWithLogTransfers k Λ t) := ⟨zeroSheafWithLogTransfers k Λ t⟩
/-- Exact composite `a_t^* ∘ γ^* : PSh^ltr(k, Λ) ⥤ Shv_t(lSm/k, Λ)`. -/
def sheafifyForgetLogTransfers (t : LogTopology) :
    PresheafWithLogTransfers k Λ ⥤
      Sheaf (logGrothendieckTopology (LogScheme.trivial (Spec (.of k))) t)
        (ModuleCat.{max (u + 1) w} Λ) :=
  forgetLogTransfers k Λ ⋙
    presheafToSheaf (logGrothendieckTopology (LogScheme.trivial (Spec (.of k))) t)
      (ModuleCat.{max (u + 1) w} Λ)
instance instAdditiveSheafifyForgetLogTransfers (t : LogTopology) :
    (sheafifyForgetLogTransfers k Λ t).Additive := by
  dsimp [sheafifyForgetLogTransfers]; infer_instance
instance instPreservesFiniteLimitsSheafifyForgetLogTransfers (t : LogTopology) :
    PreservesFiniteLimits (sheafifyForgetLogTransfers k Λ t) := by
  dsimp [sheafifyForgetLogTransfers]; exact comp_preservesFiniteLimits _ _
instance instPreservesFiniteColimitsSheafifyForgetLogTransfers (t : LogTopology) :
    PreservesFiniteColimits (sheafifyForgetLogTransfers k Λ t) := by
  dsimp [sheafifyForgetLogTransfers]; exact comp_preservesFiniteColimits _ _
private def logPrecompLinear {A₁ A₂ B : FiniteLogCor k} (f : A₁ ⟶ A₂) : (A₂ ⟶ B) →ₗ[ℤ] (A₁ ⟶ B) :=
  { toFun := (f ≫ ·), map_add' := fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _,
    map_smul' := fun _ _ ↦ by simp }
private def logPostcompLinear {A B₁ B₂ : FiniteLogCor k} (g : B₁ ⟶ B₂) : (A ⟶ B₁) →ₗ[ℤ] (A ⟶ B₂) :=
  { toFun := (· ≫ g), map_add' := fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _,
    map_smul' := fun _ _ ↦ by simp }
private abbrev LogRepCarrier (Z : FiniteLogCor k) (X : (FiniteLogCor k)ᵒᵖ) :
    ModuleCat.{max (u + 1) w} Λ := ModuleCat.of Λ (Λ ⊗[ℤ] (X.unop ⟶ Z))
/-- Representable presheaf with log transfers `Λ_ltr(Z)` sending `X ↦ Λ ⊗_ℤ Hom_{lCor_k}(X, Z)`. -/
def representableWithLogTransfersObj (Z : FiniteLogCor k) : PresheafWithLogTransfers k Λ :=
  let F : (FiniteLogCor k)ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ :=
    { obj := LogRepCarrier k Λ Z
      map := fun f ↦ ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.lTensor Λ Λ (logPrecompLinear k f.unop))
      map_id := fun _ ↦ by
        ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_; simp [logPrecompLinear]
      map_comp := fun _ _ ↦ by
        ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
        simp [logPrecompLinear, Category.assoc] }
  ⟨F, { map_add := fun {_ _ _ _} ↦ by
          ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
          dsimp only [F, logPrecompLinear]; simp [Preadditive.add_comp, TensorProduct.tmul_add] }⟩
/-- Additive Yoneda functor `Λ_ltr : lCor_k ⥤ PSh^ltr(k, Λ)`. -/
def representableWithLogTransfersFunctor : FiniteLogCor k ⥤ PresheafWithLogTransfers k Λ where
  obj Z := representableWithLogTransfersObj k Λ Z
  map g := ObjectProperty.homMk
    { app := fun _ ↦ ModuleCat.ofHom
        (TensorProduct.AlgebraTensorModule.lTensor Λ Λ (logPostcompLinear k g))
      naturality := fun {_ _} _ ↦ by
        dsimp only [representableWithLogTransfersObj]; ext1
        refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
        simp [logPrecompLinear, logPostcompLinear, Category.assoc] }
  map_id _ := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [representableWithLogTransfersObj, AdditiveFunctor.forget]
    ext1; refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_; simp [logPostcompLinear]
  map_comp _ _ := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [representableWithLogTransfersObj, AdditiveFunctor.forget]; ext1
    refine TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ ?_
    simp [logPostcompLinear, Category.assoc]
/-- Free presheaf with log transfers `Λ_ltr(X)` represented by `X ∈ lSm/k`. -/
def representableWithLogTransfers (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
    PresheafWithLogTransfers k Λ :=
  (representableWithLogTransfersFunctor k Λ).obj ((logGraphFunctor k).obj X)
/-- Functorial action `Λ_ltr(f) : Λ_ltr(X) ⟶ Λ_ltr(Y)` for `f : X ⟶ Y` in `lSm/k`. -/
def representableWithLogTransfersMap {X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))}
    (f : X ⟶ Y) : representableWithLogTransfers k Λ X ⟶ representableWithLogTransfers k Λ Y :=
  (representableWithLogTransfersFunctor k Λ).map ((logGraphFunctor k).map f)
/-- Free presheaf of `Λ`-modules `Λ(X)` without transfers represented by `X ∈ lSm/k`. -/
@[expose] def freeLogPresheaf (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
    (LogSmoothOver (LogScheme.trivial (Spec (.of k))))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ where
  obj U := ModuleCat.of Λ (ULift.{max (u + 1) w} ((U.unop ⟶ X) →₀ Λ))
  map f := ModuleCat.ofHom
    { toFun := fun v ↦ ⟨Finsupp.mapDomain (fun g ↦ f.unop ≫ g) v.down⟩
      map_add' := fun _ _ ↦ ULift.ext Finsupp.mapDomain_add
      map_smul' := fun r a ↦ ULift.ext (Finsupp.mapDomain_smul r a.down) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨v⟩ ↦ ULift.ext (by simp))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext fun ⟨v⟩ ↦ ULift.ext (by
    dsimp; rw [← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · v) (funext fun h ↦ Category.assoc _ _ h)))
/-- Functorial map `Λ(f) : Λ(X) ⟶ Λ(Y)` on free presheaves without transfers. -/
def freeLogPresheafMap {X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} (f : X ⟶ Y) :
    freeLogPresheaf k Λ X ⟶ freeLogPresheaf k Λ Y where
  app _ := ModuleCat.ofHom
    { toFun := fun v ↦ ⟨Finsupp.mapDomain (fun g ↦ g ≫ f) v.down⟩
      map_add' := fun _ _ ↦ ULift.ext Finsupp.mapDomain_add
      map_smul' := fun r a ↦ ULift.ext (Finsupp.mapDomain_smul r a.down) }
  naturality {_ _} u := ModuleCat.hom_ext (LinearMap.ext fun ⟨v⟩ ↦ ULift.ext (by
    change Finsupp.mapDomain (fun g ↦ g ≫ f) (Finsupp.mapDomain (fun g ↦ u.unop ≫ g) v) =
      Finsupp.mapDomain (fun g ↦ u.unop ≫ g) (Finsupp.mapDomain (fun g ↦ g ≫ f) v)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · v) (funext fun _ ↦ Category.assoc _ _ _)))
/-- A morphism `p : P ⟶ X` in `lSm/k` is a *`□̅`-projection* if `P ≅ X ×_k □̅_k` over `p`. -/
def IsBoxProjection {P X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} (p : P ⟶ X) : Prop :=
  ∃ q : P ⟶ boxLogSmoothObj k, Nonempty (IsLimit (BinaryFan.mk p q))
theorem isBoxProjection_def {P X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} (p : P ⟶ X) :
    IsBoxProjection k p = ∃ q : P ⟶ boxLogSmoothObj k, Nonempty (IsLimit (BinaryFan.mk p q)) := by
  rfl
/-- `boxToTerminal k : □̅_k ⟶ (Spec k, ∅)` is a `□̅`-projection. -/
theorem isBoxProjection_boxToTerminal : IsBoxProjection k (boxToTerminal k) :=
  ⟨𝟙 (boxLogSmoothObj k), ⟨BinaryFan.IsLimit.mk _ (fun _ g ↦ g)
    (fun _ _ ↦ (isTerminalTerminalLogSmooth k).hom_ext _ _) (fun _ g ↦ Category.comp_id g)
    (fun _ _ m _ h2 ↦ (Category.comp_id m).symm.trans h2)⟩⟩
/-- Generating morphism property in `D(PSh^ltr(k, Λ))` inverted to construct `logDM^eff_t(k, Λ)`. -/
@[expose] def effectiveLogMotivesW (t : LogTopology) :
    MorphismProperty (DerivedCategory (PresheafWithLogTransfers k Λ)) :=
  fun _ _ u ↦ IsIso ((sheafifyForgetLogTransfers k Λ t).mapDerivedCategory.map u) ∨
    ∃ (P X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) (p : P ⟶ X), IsBoxProjection k p ∧
      Nonempty (Arrow.mk u ≅ Arrow.mk ((DerivedCategory.singleFunctor _ 0).map
        (representableWithLogTransfersMap k Λ p)))
/-- Triangulated category `logDM^eff_t(k, Λ)` of effective logarithmic motives with transfers. -/
abbrev EffectiveLogMotives (t : LogTopology) : Type (max (u + 1) w + 1) :=
  (effectiveLogMotivesW k Λ t).VerdierLocalization
/-- Canonical Verdier localization functor `D(PSh^ltr(k, Λ)) ⥤ logDM^eff_t(k, Λ)`. -/
abbrev effectiveLogMotivesLocalizationFunctor (t : LogTopology) :
    DerivedCategory (PresheafWithLogTransfers k Λ) ⥤ EffectiveLogMotives k Λ t :=
  (effectiveLogMotivesW k Λ t).verdierLocalizationFunctor
/-- Generating morphism property in `D(PSh(lSm/k, Λ))` inverted to construct `logDA^eff_t(k, Λ)`. -/
@[expose] def effectiveLogMotivesWithoutTransfersW (t : LogTopology) :
    MorphismProperty (DerivedCategory ((LogSmoothOver (LogScheme.trivial (Spec (.of k))))ᵒᵖ ⥤
      ModuleCat.{max (u + 1) w} Λ)) :=
  fun _ _ u ↦ IsIso ((presheafToSheaf
      (logGrothendieckTopology (LogScheme.trivial (Spec (.of k))) t)
      (ModuleCat.{max (u + 1) w} Λ)).mapDerivedCategory.map u) ∨
    ∃ (P X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) (p : P ⟶ X), IsBoxProjection k p ∧
      Nonempty (Arrow.mk u ≅ Arrow.mk
        ((DerivedCategory.singleFunctor _ 0).map (freeLogPresheafMap k Λ p)))
/-- Triangulated category `logDA^eff_t(k, Λ)` of effective logarithmic motives without transfers. -/
abbrev EffectiveLogMotivesWithoutTransfers (t : LogTopology) : Type (max (u + 1) w + 1) :=
  (effectiveLogMotivesWithoutTransfersW k Λ t).VerdierLocalization
/-- Effective logarithmic motive `M(X) ∈ logDM^eff_t(k, Λ)` of `X ∈ lSm/k`. -/
def logMotive (t : LogTopology) (X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))) :
    EffectiveLogMotives k Λ t :=
  (effectiveLogMotivesLocalizationFunctor k Λ t).obj
    ((DerivedCategory.singleFunctor _ 0).obj (representableWithLogTransfers k Λ X))
/-- Functorial action `M(f) : M(X) ⟶ M(Y)` on effective logarithmic motives. -/
def logMotiveMap (t : LogTopology) {X Y : LogSmoothOver (LogScheme.trivial (Spec (.of k)))}
    (f : X ⟶ Y) : logMotive k Λ t X ⟶ logMotive k Λ t Y :=
  (effectiveLogMotivesLocalizationFunctor k Λ t).map
    ((DerivedCategory.singleFunctor _ 0).map (representableWithLogTransfersMap k Λ f))
/-- **Unconditional `□̅`-homotopy invariance**: every `□̅`-projection induces `M(P) ≅ M(X)`. -/
def logMotiveBoxProjectionIso (t : LogTopology)
    {P X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))} (p : P ⟶ X)
    (hp : IsBoxProjection k p) : logMotive k Λ t P ≅ logMotive k Λ t X :=
  have _ : IsIso (logMotiveMap k Λ t p) :=
    (effectiveLogMotivesW k Λ t).verdierLocalizationFunctor_inverts
      (Or.inr ⟨P, X, p, hp, ⟨Iso.refl _⟩⟩)
  asIso (logMotiveMap k Λ t p)
/-- **Unconditional contractibility of `□̅_k`**: `M(□̅_k) ≅ M(Spec k)` in `logDM^eff_t(k, Λ)`. -/
def logMotiveBoxIsoTerminal (t : LogTopology) :
    logMotive k Λ t (boxLogSmoothObj k) ≅ logMotive k Λ t (terminalLogSmooth k) :=
  logMotiveBoxProjectionIso k Λ t (boxToTerminal k) (isBoxProjection_boxToTerminal k)
/-- Proper generator predicate on `logDM^eff_t(k, Λ)`. -/
@[expose] def isProperLogMotiveGenerator (t : LogTopology) :
    ObjectProperty (EffectiveLogMotives k Λ t) :=
  fun M ↦ ∃ X : LogSmoothOver (LogScheme.trivial (Spec (.of k))),
    IsProper X.hom.baseHom ∧ Nonempty (M ≅ logMotive k Λ t X)
/-- Full localizing subcategory `logDM^eff_{t, prop}(k, Λ)` generated by proper log smooth
schemes over `k`. -/
abbrev ProperEffectiveLogMotives (t : LogTopology) : Type (max (u + 1) w + 1) :=
  (isProperLogMotiveGenerator k Λ t).localizingClosure.FullSubcategory
/-- Strict `□̅`-invariance predicate on `Shv_t^ltr(k, Λ)`. -/
@[expose] def IsStrictlyBoxInvariant (t : LogTopology) (G : SheafWithLogTransfers k Λ t) : Prop :=
  ∀ ⦃P X : LogSmoothOver (LogScheme.trivial (Spec (.of k)))⦄ (p : P ⟶ X),
    IsBoxProjection k p → ∀ i : ℤ,
      Function.Bijective (fun (α :
          ((sheafifyForgetLogTransfers k Λ t).mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor _ 0).obj (representableWithLogTransfers k Λ X))) ⟶
          ((sheafifyForgetLogTransfers k Λ t).mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor _ 0).obj G.obj))⟦i⟧) ↦
        ((sheafifyForgetLogTransfers k Λ t).mapDerivedCategory.map
          ((DerivedCategory.singleFunctor _ 0).map (representableWithLogTransfersMap k Λ p))) ≫ α)
theorem isStrictlyBoxInvariant_of_isZero (t : LogTopology) {G : SheafWithLogTransfers k Λ t}
    (hG : IsZero G.obj) : IsStrictlyBoxInvariant k Λ t G := fun _ _ _ _ i ↦ by
  have hZi : IsZero (((sheafifyForgetLogTransfers k Λ t).mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor _ 0).obj G.obj))⟦i⟧) :=
    Functor.map_isZero (shiftFunctor _ i) (Functor.map_isZero _ (Functor.map_isZero _ hG))
  exact ⟨fun _ _ _ ↦ hZi.eq_of_tgt _ _, fun β ↦ ⟨0, hZi.eq_of_tgt _ β⟩⟩
theorem isStrictlyBoxInvariant_zero (t : LogTopology) :
    IsStrictlyBoxInvariant k Λ t (zeroSheafWithLogTransfers k Λ t) :=
  isStrictlyBoxInvariant_of_isZero k Λ t (by
    dsimp [zeroSheafWithLogTransfers]; exact Limits.isZero_zero _)
/-- Canonical functor `k_ét ⥤ lCor_k` from the small étale site of `k` into `FiniteLogCor k`. -/
def smallEtaleToLogCor : SmallEtaleOver (Spec (.of k)) ⥤ FiniteLogCor k :=
  MotivicHomotopy.smallEtaleToFiniteCor k ⋙ trivToLogCor k
private abbrev RawLogCoendTerm (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteLogCor k) (U : SmallEtaleOver (Spec (.of k))) : Type (max (u + 1) w) :=
  ↥(P.obj (op U)) ⊗[ℤ] (X ⟶ (smallEtaleToLogCor k).obj U)
private abbrev RawLogCoendSum (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteLogCor k) : Type (max (u + 1) w) :=
  ⨁ U : SmallEtaleOver (Spec (.of k)), RawLogCoendTerm k Λ P X U
private def rawLogCoendRelSubmodule
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteLogCor k) : Submodule Λ (RawLogCoendSum k Λ P X) := by
  classical
  exact Submodule.span Λ { z : RawLogCoendSum k Λ P X |
    ∃ (U V : SmallEtaleOver (Spec (.of k))) (g : U ⟶ V) (c : X ⟶ (smallEtaleToLogCor k).obj U)
      (s : P.obj (op V)),
      z = DirectSum.lof Λ _ (fun W ↦ RawLogCoendTerm k Λ P X W) V
            (s ⊗ₜ[ℤ] (c ≫ (smallEtaleToLogCor k).map g)) -
          DirectSum.lof Λ _ (fun W ↦ RawLogCoendTerm k Λ P X W) U ((P.map g.op).hom s ⊗ₜ[ℤ] c) }
private def rawLogCoendPrecomp (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    {X₁ X₂ : FiniteLogCor k} (f : X₁ ⟶ X₂) :
    RawLogCoendSum k Λ P X₂ →ₗ[Λ] RawLogCoendSum k Λ P X₁ := by
  classical
  exact DirectSum.toModule Λ _ _ fun U ↦
    (DirectSum.lof Λ _ (fun W ↦ RawLogCoendTerm k Λ P X₁ W) U).comp
      (TensorProduct.AlgebraTensorModule.lTensor Λ ↥(P.obj (op U)) (logPrecompLinear k f))
private theorem rawLogCoendRel_map_precomp
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    {X₁ X₂ : FiniteLogCor k} (f : X₁ ⟶ X₂) :
    Submodule.map (rawLogCoendPrecomp k Λ P f) (rawLogCoendRelSubmodule k Λ P X₂) ≤
      rawLogCoendRelSubmodule k Λ P X₁ := by
  classical
  rw [rawLogCoendRelSubmodule, rawLogCoendRelSubmodule, Submodule.map_span_le]
  rintro _ ⟨U, V, g, c, s, rfl⟩; rw [map_sub]
  refine Submodule.subset_span ⟨U, V, g, f ≫ c, s, ?_⟩
  simp [rawLogCoendPrecomp, logPrecompLinear, Category.assoc]
private abbrev LogCoendQuotCarrier
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ)
    (X : FiniteLogCor k) : ModuleCat.{max (u + 1) w} Λ :=
  ModuleCat.of Λ (RawLogCoendSum k Λ P X ⧸ rawLogCoendRelSubmodule k Λ P X)
private def logCoendMk {P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    {X : FiniteLogCor k} (U : SmallEtaleOver (Spec (.of k))) (s : P.obj (op U))
    (c : X ⟶ (smallEtaleToLogCor k).obj U) : LogCoendQuotCarrier k Λ P X := by
  classical
  exact Submodule.Quotient.mk
    (DirectSum.lof Λ _ (fun W ↦ RawLogCoendTerm k Λ P X W) U (s ⊗ₜ[ℤ] c))
private theorem logCoendQuot_hom_ext
    {P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    {X : FiniteLogCor k} {N : ModuleCat.{max (u + 1) w} Λ}
    {f₁ f₂ : LogCoendQuotCarrier k Λ P X ⟶ N}
    (h : ∀ (U : SmallEtaleOver (Spec (.of k))) (s : P.obj (op U))
        (c : X ⟶ (smallEtaleToLogCor k).obj U),
      f₁.hom (logCoendMk k Λ U s c) = f₂.hom (logCoendMk k Λ U s c)) : f₁ = f₂ := by
  classical
  ext1; apply Submodule.linearMap_qext (rawLogCoendRelSubmodule k Λ P X)
  apply DirectSum.linearMap_ext; intro U
  refine TensorProduct.AlgebraTensorModule.ext fun s c ↦ ?_; simpa [logCoendMk] using h U s c
/-- Left Kan extension coend equipping presheaves on `k_ét` with universal finite log transfers. -/
def smallEtalePresheafToLogTransfersObj
    (P : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ) :
    PresheafWithLogTransfers k Λ :=
  let F : (FiniteLogCor k)ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ :=
    { obj := fun X ↦ LogCoendQuotCarrier k Λ P X.unop
      map := fun f ↦ ModuleCat.ofHom
        (Submodule.mapQ _ _ (rawLogCoendPrecomp k Λ P f.unop)
          (Submodule.map_le_iff_le_comap.mp (rawLogCoendRel_map_precomp k Λ P f.unop)))
      map_id := fun _ ↦ logCoendQuot_hom_ext k Λ fun _ _ _ ↦ by
        simp [logCoendMk, rawLogCoendPrecomp, logPrecompLinear]
      map_comp := fun _ _ ↦ logCoendQuot_hom_ext k Λ fun _ _ _ ↦ by
        simp [logCoendMk, rawLogCoendPrecomp, logPrecompLinear, Category.assoc] }
  ⟨F, { map_add := fun {_ _ _ _} ↦ logCoendQuot_hom_ext k Λ fun _ _ _ ↦ by
          dsimp only [F]
          simp [logCoendMk, rawLogCoendPrecomp, logPrecompLinear, Preadditive.add_comp,
            TensorProduct.tmul_add] }⟩
private def rawLogCoendPostMap
    {P₁ P₂ : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    (α : P₁ ⟶ P₂) (X : FiniteLogCor k) :
    RawLogCoendSum k Λ P₁ X →ₗ[Λ] RawLogCoendSum k Λ P₂ X := by
  classical
  exact DirectSum.toModule Λ _ _ fun U ↦
    (DirectSum.lof Λ _ (fun W ↦ RawLogCoendTerm k Λ P₂ X W) U).comp
      (TensorProduct.AlgebraTensorModule.map (α.app (op U)).hom LinearMap.id)
private theorem rawLogCoendRel_map_post
    {P₁ P₂ : (SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ}
    (α : P₁ ⟶ P₂) (X : FiniteLogCor k) :
    Submodule.map (rawLogCoendPostMap k Λ α X) (rawLogCoendRelSubmodule k Λ P₁ X) ≤
      rawLogCoendRelSubmodule k Λ P₂ X := by
  classical
  rw [rawLogCoendRelSubmodule, rawLogCoendRelSubmodule, Submodule.map_span_le]
  rintro _ ⟨U, V, g, c, s, rfl⟩; rw [map_sub]
  have hnat := ConcreteCategory.congr_hom (α.naturality g.op) s
  change (α.app (op U)).hom ((P₁.map g.op).hom s) = (P₂.map g.op).hom ((α.app (op V)).hom s) at hnat
  refine Submodule.subset_span ⟨U, V, g, c, (α.app (op V)).hom s, ?_⟩
  simp [rawLogCoendPostMap, hnat]
/-- Additive functor `PSh(k_ét, Λ) ⥤ PSh^ltr(k, Λ)`. -/
def smallEtalePresheafToLogTransfers :
    ((SmallEtaleOver (Spec (.of k)))ᵒᵖ ⥤ ModuleCat.{max (u + 1) w} Λ) ⥤
      PresheafWithLogTransfers k Λ where
  obj P := smallEtalePresheafToLogTransfersObj k Λ P
  map α := ObjectProperty.homMk
    { app := fun X ↦ ModuleCat.ofHom
        (Submodule.mapQ _ _ (rawLogCoendPostMap k Λ α X.unop)
          (Submodule.map_le_iff_le_comap.mp (rawLogCoendRel_map_post k Λ α X.unop)))
      naturality := fun {_ _} f ↦ by
        dsimp only [smallEtalePresheafToLogTransfersObj]
        exact logCoendQuot_hom_ext k Λ fun _ _ _ ↦ by
          simp [logCoendMk, rawLogCoendPrecomp, rawLogCoendPostMap] }
  map_id _ := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [smallEtalePresheafToLogTransfersObj, AdditiveFunctor.forget]
    exact logCoendQuot_hom_ext k Λ fun _ _ _ ↦ by simp [logCoendMk, rawLogCoendPostMap]
  map_comp _ _ := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext X : 2
    dsimp [smallEtalePresheafToLogTransfersObj, AdditiveFunctor.forget]
    exact logCoendQuot_hom_ext k Λ fun _ _ _ ↦ by simp [logCoendMk, rawLogCoendPostMap]
instance instAdditiveSmallEtalePresheafToLogTransfers :
    (smallEtalePresheafToLogTransfers k Λ).Additive where
  map_add {P₁ P₂ α β} := by
    apply (AdditiveFunctor.forget _ _).map_injective
    rw [(AdditiveFunctor.forget _ _).map_add]; ext X : 2; rw [NatTrans.app_add]
    exact logCoendQuot_hom_ext k Λ fun U s c ↦ by
      let p := rawLogCoendRelSubmodule k Λ P₁ X.unop
      let q := rawLogCoendRelSubmodule k Λ P₂ X.unop
      let h1 := Submodule.map_le_iff_le_comap.mp (rawLogCoendRel_map_post k Λ (α + β) X.unop)
      let h2 := Submodule.map_le_iff_le_comap.mp (rawLogCoendRel_map_post k Λ α X.unop)
      let h3 := Submodule.map_le_iff_le_comap.mp (rawLogCoendRel_map_post k Λ β X.unop)
      change p.mapQ q (rawLogCoendPostMap k Λ (α + β) X.unop) h1 (logCoendMk k Λ U s c) =
        p.mapQ q (rawLogCoendPostMap k Λ α X.unop) h2 (logCoendMk k Λ U s c) +
        p.mapQ q (rawLogCoendPostMap k Λ β X.unop) h3 (logCoendMk k Λ U s c)
      simp [p, q, logCoendMk, rawLogCoendPostMap, TensorProduct.add_tmul]
/-- Additive functor `Shv(k_ét, Λ) ⥤ PSh^ltr(k, Λ)`. -/
def smallEtaleSheafToLogTransfersPresheaf :
    Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ) ⥤
      PresheafWithLogTransfers k Λ :=
  sheafToPresheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ) ⋙
    smallEtalePresheafToLogTransfers k Λ
instance instAdditiveSmallEtaleSheafToLogTransfersPresheaf :
    (smallEtaleSheafToLogTransfersPresheaf k Λ).Additive := by
  have _ : (sheafToPresheaf (smallEtaleOverTopology (Spec (.of k)))
      (ModuleCat.{max (u + 1) w} Λ)).Additive :=
    Functor.additive_of_preserves_binary_products _
  dsimp [smallEtaleSheafToLogTransfersPresheaf]; infer_instance
/-- Cochain-level functor `C(Shv(k_ét, Λ)) ⥤ logDM^eff_lét(k, Λ)`. -/
def logEtaleRigidityCochainFunctor :
    CochainComplex (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)) ℤ ⥤
      EffectiveLogMotives k Λ .lEt :=
  (smallEtaleSheafToLogTransfersPresheaf k Λ).mapHomologicalComplex (.up ℤ) ⋙
    DerivedCategory.Q ⋙ effectiveLogMotivesLocalizationFunctor k Λ .lEt
/-- Canonical pullback functor `η_♯ : D(k_ét, Λ) ⥤ logDM^eff_lét(k, Λ)`. -/
def logEtaleRigidityPullback :
    DerivedCategory (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)) ⥤
      EffectiveLogMotives k Λ .lEt := by
  classical
  exact if h : (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ))
      (.up ℤ)).IsInvertedBy (logEtaleRigidityCochainFunctor k Λ) then
    Localization.lift (logEtaleRigidityCochainFunctor k Λ) h DerivedCategory.Q
  else (Functor.const _).obj 0
private theorem isZero_logTransfers_of_subsingleton [Subsingleton Λ]
    (X : PresheafWithLogTransfers k Λ) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]; ext U m
  exact @Subsingleton.elim _ (Module.subsingleton Λ ↥(X.obj.obj U)) _ _
private theorem isZero_smallEtaleSheaf_of_subsingleton [Subsingleton Λ]
    (X : Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)) :
    IsZero X := by
  rw [IsZero.iff_id_eq_zero]; apply (sheafToPresheaf _ _).map_injective; ext U m
  exact @Subsingleton.elim _ (Module.subsingleton Λ ↥(((sheafToPresheaf _ _).obj X).obj U)) _ _
/-- **Base-case log étale rigidity under standard Lean axioms**: when `Λ` is a subsingleton,
`logEtaleRigidityCochainFunctor k Λ` inverts quasi-isomorphisms and `logEtaleRigidityPullback k Λ`
is an equivalence. -/
theorem isEquivalence_logEtaleRigidityPullback_of_subsingleton [Subsingleton Λ] :
    (HomologicalComplex.quasiIso
      (Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ))
      (.up ℤ)).IsInvertedBy (logEtaleRigidityCochainFunctor k Λ) ∧
    (logEtaleRigidityPullback k Λ).IsEquivalence := by
  let S := Sheaf (smallEtaleOverTopology (Spec (.of k))) (ModuleCat.{max (u + 1) w} Λ)
  have hZeroLog : ∀ Y : EffectiveLogMotives k Λ .lEt, IsZero Y := fun Y ↦ by
    let W := effectiveLogMotivesW k Λ .lEt
    have _ := Localization.essSurj W.verdierLocalizationFunctor W.localizingSubcategory.trW
    let K0 := W.verdierLocalizationFunctor.objPreimage Y
    have _ := Localization.essSurj (DerivedCategory.Q (C := PresheafWithLogTransfers k Λ))
      (HomologicalComplex.quasiIso _ (.up ℤ))
    let C0 := (DerivedCategory.Q (C := PresheafWithLogTransfers k Λ)).objPreimage K0
    have hC0 : IsZero C0 := by
      rw [IsZero.iff_id_eq_zero]; apply HomologicalComplex.hom_ext
      exact fun n ↦ (isZero_logTransfers_of_subsingleton k Λ (C0.X n)).eq_of_src _ _
    have hK0 := IsZero.of_iso (Functor.map_isZero DerivedCategory.Q hC0)
      (DerivedCategory.Q.objObjPreimageIso K0).symm
    exact IsZero.of_iso (Functor.map_isZero W.verdierLocalizationFunctor hK0)
      (W.verdierLocalizationFunctor.objObjPreimageIso Y).symm
  have hZeroD : ∀ X : DerivedCategory S, IsZero X := fun X ↦ by
    have _ := Localization.essSurj (DerivedCategory.Q (C := S))
      (HomologicalComplex.quasiIso S (.up ℤ))
    let C0 := (DerivedCategory.Q (C := S)).objPreimage X
    have hC0 : IsZero C0 := by
      rw [IsZero.iff_id_eq_zero]; apply HomologicalComplex.hom_ext
      exact fun n ↦ (isZero_smallEtaleSheaf_of_subsingleton k Λ (C0.X n)).eq_of_src _ _
    exact IsZero.of_iso (Functor.map_isZero DerivedCategory.Q hC0)
      (DerivedCategory.Q.objObjPreimageIso X).symm
  have hInv : (HomologicalComplex.quasiIso S (.up ℤ)).IsInvertedBy
      (logEtaleRigidityCochainFunctor k Λ) :=
    fun _ _ _ _ ↦ ⟨0, (hZeroLog _).eq_of_src _ _, (hZeroLog _).eq_of_src _ _⟩
  let eqv : DerivedCategory S ≌ EffectiveLogMotives k Λ .lEt :=
    { functor := logEtaleRigidityPullback k Λ, inverse := (Functor.const _).obj 0
      unitIso := NatIso.ofComponents (fun X ↦ (hZeroD X).isoZero)
        (fun _ ↦ (hZeroD _).eq_of_tgt _ _)
      counitIso := NatIso.ofComponents
        (fun Y ↦ (hZeroLog ((logEtaleRigidityPullback k Λ).obj 0)).isoZero ≪≫
          (hZeroLog Y).isoZero.symm) (fun _ ↦ (hZeroLog _).eq_of_tgt _ _)
      functor_unitIso_comp := fun _ ↦ (hZeroLog _).eq_of_src _ _ }
  exact ⟨hInv, eqv.isEquivalence_functor⟩
/-- Conditional comparison equivalence `DM^eff_ét(k, Λ) ≌ logDM^eff_lét(k, Λ)` induced by
small-étale rigidity `π_♯ : D(k_ét, Λ) ⥤ DM^eff_ét(k, Λ)` and logarithmic small-étale rigidity
`η_♯ : D(k_ét, Λ) ⥤ logDM^eff_lét(k, Λ)`. -/
def logEtaleComparisonEquivalence
    (hSV : (MotivicHomotopy.etaleRigidityPullback k Λ).IsEquivalence)
    (hLog : (logEtaleRigidityPullback k Λ).IsEquivalence) :
    MotivicHomotopy.EffectiveEtaleMotives k Λ ≌ EffectiveLogMotives k Λ .lEt :=
  let _ := hSV; let _ := hLog
  (MotivicHomotopy.etaleRigidityPullback k Λ).asEquivalence.symm.trans
    (logEtaleRigidityPullback k Λ).asEquivalence
/-- Birationality predicate for morphisms of integral schemes. -/
@[expose] def IsBirationalMorphism {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  _root_.AlgebraicGeometry.IsIntegral Y ∧ _root_.AlgebraicGeometry.IsIntegral X ∧
    ∃ U : X.Opens, Nonempty U ∧ IsIso (f ∣_ U)
theorem isBirationalMorphism_id (X : Scheme.{u}) [hX : _root_.AlgebraicGeometry.IsIntegral X] :
    IsBirationalMorphism (𝟙 X : X ⟶ X) :=
  ⟨hX, hX, ⊤, ⟨⟨Nonempty.some inferInstance, Opens.mem_top _⟩⟩,
    inferInstanceAs (IsIso ((𝟙 X : X ⟶ X) ∣_ ⊤))⟩
/-- Elementary strict-normal-crossing boundary blow-up step in `SmlSm/k`. -/
@[expose] def IsElementarySNCBlowup
    {X' X : SmoothLogSmoothOver (LogScheme.trivial (Spec (.of k)))} (π : X' ⟶ X) : Prop :=
  π.hom.hom.IsLogModification ∧
    ∃ W : X.obj.obj.base.IdealSheafData,
      Smooth (W.subschemeι ≫ X.obj.hom.baseHom) ∧
      (W.support : Set X.obj.obj.base) ⊆ X.obj.obj.boundary ∧
      (W.comap π.hom.hom.baseHom).IsEffectiveCartier
/-- **Definition**: A field `k` *admits resolution of singularities* if every integral finite-type
`k`-scheme admits a smooth proper birational resolution over `k` and every proper birational
morphism into an integral object of `SmlSm/k` that is an isomorphism over the open logarithmic
interior is dominated by iterated strict-normal-crossing boundary blow-ups in `SmlSm/k`. -/
@[expose] def HasResolutionOfSingularities : Prop :=
  (∀ (X : Scheme.{u}) (_ : _root_.AlgebraicGeometry.IsIntegral X) (pX : X ⟶ Spec (.of k)),
    LocallyOfFiniteType pX → QuasiCompact pX →
      ∃ (Y : Scheme.{u}) (pY : Y ⟶ Spec (.of k)) (f : Y ⟶ X),
        f ≫ pX = pY ∧ Smooth pY ∧ IsProper f ∧ IsBirationalMorphism f) ∧
  ∀ (X : SmoothLogSmoothOver (LogScheme.trivial (Spec (.of k))))
    (_ : _root_.AlgebraicGeometry.IsIntegral X.obj.obj.base)
    (Y : Scheme.{u}) (f : Y ⟶ X.obj.obj.base) (U : X.obj.obj.base.Opens),
    IsProper f → IsBirationalMorphism f → (U : Set X.obj.obj.base) = X.obj.obj.boundaryᶜ →
      IsIso (f ∣_ U) →
      ∃ (X_n : SmoothLogSmoothOver (LogScheme.trivial (Spec (.of k))))
        (g : X_n ⟶ X) (h : X_n.obj.obj.base ⟶ Y),
        Relation.ReflTransGen (fun A B ↦ ∃ π : A ⟶ B, IsElementarySNCBlowup k π) X_n X ∧
        h ≫ f = g.hom.hom.baseHom
/-- Object property `HI_Nis(k)` of `𝔸¹`-invariant Nisnevich sheaves with transfers on `Sm/k`. -/
@[expose] def isAffineLineInvariant :
    ObjectProperty (MotivicHomotopy.SheafWithTransfers k ℤ
      (SmoothOver.smoothNisnevichTopology (Spec (.of k)))) :=
  fun F ↦ ∀ X : SmoothOver (Spec (.of k)),
    IsIso (F.obj.obj.map ((MotivicHomotopy.graphFunctor k).map
      (MotivicHomotopy.affineLineProjection k X)).op)
private def affineLineChartHom :
    SmoothOver.affineLine (Spec (.of k)) ⟶ SmoothOver.projectiveLineOverRing k :=
  let Y : Scheme.{u} := 𝔸(PUnit.{u + 1}; Spec (.of k))
  let π : Y ⟶ Spec (.of k) := Y ↘ Spec (.of k)
  let φ : k[X] →+* Γ(Y, ⊤) := Polynomial.eval₂RingHom
    (π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    (AffineSpace.coord (Spec (.of k)) PUnit.unit)
  SmoothOver.homMk
    (Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ projectiveLine.polynomialChartι k 0)
    (by
      change Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫
          projectiveLine.polynomialChartι k 0 ≫ projectiveLine k ↘ Spec (.of k) = π
      rw [projectiveLine.polynomialChartι_over k 0, ← Spec.map_comp]
      have hring : CommRingCat.ofHom (algebraMap k k[X]) ≫ CommRingCat.ofHom φ =
          (Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop := by
        ext x; exact Polynomial.eval₂_C _ _
      rw [hring, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality π,
        Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id])
private def reciprocityAmbientMap (S U : SmoothOver (Spec (.of k))) (P : Scheme.{u})
    (pP : P ⟶ Spec (.of k)) (j : MotivicHomotopy.smoothScheme k U ⟶ P)
    (hj : j ≫ pP = MotivicHomotopy.smoothHom k U)
    (W : MotivicHomotopy.ElementaryCorrespondence k
      (Limits.prod S (SmoothOver.affineLine (Spec (.of k)))) U) :
    W.ideal.subscheme ⟶ Limits.pullback
      (MotivicHomotopy.smoothHom k (Limits.prod S (SmoothOver.projectiveLineOverRing k))) pP :=
  Limits.pullback.lift
    (W.ideal.subschemeι ≫ MotivicHomotopy.fiberProdFst k _ U ≫
      (SmoothOver.forgetToScheme (Spec (.of k))).map (Limits.prod.map (𝟙 S) (affineLineChartHom k)))
    (W.ideal.subschemeι ≫ MotivicHomotopy.fiberProdSnd k _ U ≫ j) (by
      have hw : (SmoothOver.forgetToScheme (Spec (.of k))).map
          (Limits.prod.map (𝟙 S) (affineLineChartHom k)) ≫
          MotivicHomotopy.smoothHom k (Limits.prod S (SmoothOver.projectiveLineOverRing k)) =
          MotivicHomotopy.smoothHom k (Limits.prod S (SmoothOver.affineLine (Spec (.of k)))) :=
        Over.w ((SmoothOver.forget (Spec (.of k))).map _)
      simp only [Category.assoc]; rw [hw, Limits.pullback.condition, hj])
private def reciprocityModulusCond (S U : SmoothOver (Spec (.of k))) (P : Scheme.{u})
    (pP : P ⟶ Spec (.of k)) (j : MotivicHomotopy.smoothScheme k U ⟶ P)
    (hj : j ≫ pP = MotivicHomotopy.smoothHom k U) (D : P.IdealSheafData)
    (W : MotivicHomotopy.ElementaryCorrespondence k
      (Limits.prod S (SmoothOver.affineLine (Spec (.of k)))) U) : Prop :=
  let _ := W.isIntegral_subscheme; let ιW := reciprocityAmbientMap k S U P pP j hj W
  let ηW := W.ideal.subscheme.fromSpecStalk (genericPoint W.ideal.subscheme) ≫ ιW.toImage
  have _ : QuasiCompact ηW := quasiCompact_of_subsingleton_dom ηW
  have _ : QuasiSeparated ηW := ⟨quasiCompact_of_subsingleton_dom _⟩
  let ZbarHom := ηW.fromNormalization ≫ ιW.imageι
  let prP1 := ZbarHom ≫ Limits.pullback.fst _ _ ≫
    (SmoothOver.forgetToScheme (Spec (.of k))).map Limits.prod.snd
  ((projectiveLine.infinitySection k).ker).comap prP1 ≤ D.comap (ZbarHom ≫ Limits.pullback.snd _ _)
/-- Kahn–Saito–Yamazaki reciprocity condition (`RSC_Nis(k)`). -/
def isReciprocitySheaf :
    ObjectProperty (MotivicHomotopy.SheafWithTransfers k ℤ
      (SmoothOver.smoothNisnevichTopology (Spec (.of k)))) :=
  fun F ↦ ∀ (U : SmoothOver (Spec (.of k)))
    (a : F.obj.obj.obj (op ((MotivicHomotopy.graphFunctor k).obj U)))
    (P : Scheme.{u}) (pP : P ⟶ Spec (.of k)) (_ : IsProper pP)
    (j : MotivicHomotopy.smoothScheme k U ⟶ P) (_ : IsOpenImmersion j)
    (hj : j ≫ pP = MotivicHomotopy.smoothHom k U)
    (D₀ : P.IdealSheafData) (_ : D₀.IsEffectiveCartier)
    (_ : Set.range j.base = (D₀.support : Set P)ᶜ),
    ∃ D : P.IdealSheafData, D.IsEffectiveCartier ∧ Set.range j.base = (D.support : Set P)ᶜ ∧
      ∀ (S : SmoothOver (Spec (.of k)))
        (s0 s1 : S ⟶ Limits.prod S (SmoothOver.affineLine (Spec (.of k))))
        (_ : s0 ≫ MotivicHomotopy.affineLineProjection k S = 𝟙 S)
        (_ : s1 ≫ MotivicHomotopy.affineLineProjection k S = 𝟙 S)
        (W : MotivicHomotopy.ElementaryCorrespondence k
          (Limits.prod S (SmoothOver.affineLine (Spec (.of k)))) U),
        reciprocityModulusCond k S U P pP j hj D W →
          (F.obj.obj.map (((MotivicHomotopy.graphFunctor k).map s0 ≫
            MotivicHomotopy.cycleToHom k (FreeAbelianGroup.of W))).op).hom a =
          (F.obj.obj.map (((MotivicHomotopy.graphFunctor k).map s1 ≫
            MotivicHomotopy.cycleToHom k (FreeAbelianGroup.of W))).op).hom a
/-- Category `RSC_Nis(k)` of Nisnevich reciprocity sheaves over `k`. -/
abbrev ReciprocitySheaf : Type (u + 2) := (isReciprocitySheaf k).FullSubcategory
/-- **Constructive inclusion `HI_Nis(k) ⊆ RSC_Nis(k)`**: every `𝔸¹`-invariant Nisnevich sheaf with
transfers is a reciprocity sheaf. -/
theorem isReciprocitySheaf_of_isAffineLineInvariant
    {F : MotivicHomotopy.SheafWithTransfers k ℤ
      (SmoothOver.smoothNisnevichTopology (Spec (.of k)))}
    (hF : isAffineLineInvariant k F) : isReciprocitySheaf k F := by
  rw [isReciprocitySheaf]; intro U a P _ _ j _ _ D₀ hD₀cart hD₀
  refine ⟨D₀, hD₀cart, hD₀, fun S s0 s1 hs0 hs1 W _ ↦ ?_⟩
  let p := MotivicHomotopy.affineLineProjection k S
  have _ : IsIso (F.obj.obj.map ((MotivicHomotopy.graphFunctor k).map p).op) := hF S
  let mp := F.obj.obj.map ((MotivicHomotopy.graphFunctor k).map p).op
  let ms0 := F.obj.obj.map ((MotivicHomotopy.graphFunctor k).map s0).op
  let ms1 := F.obj.obj.map ((MotivicHomotopy.graphFunctor k).map s1).op
  have h0 : mp ≫ ms0 = 𝟙 _ := by
    rw [← F.obj.obj.map_comp, ← op_comp, ← (MotivicHomotopy.graphFunctor k).map_comp, hs0,
      (MotivicHomotopy.graphFunctor k).map_id, op_id, F.obj.obj.map_id]
  have h1 : mp ≫ ms1 = 𝟙 _ := by
    rw [← F.obj.obj.map_comp, ← op_comp, ← (MotivicHomotopy.graphFunctor k).map_comp, hs1,
      (MotivicHomotopy.graphFunctor k).map_id, op_id, F.obj.obj.map_id]
  have hs01 : ms0 = ms1 := (cancel_epi mp).mp (h0.trans h1.symm)
  let γ : (MotivicHomotopy.graphFunctor k).obj _ ⟶ (MotivicHomotopy.graphFunctor k).obj U :=
    MotivicHomotopy.cycleToHom k (FreeAbelianGroup.of W)
  change (F.obj.obj.map (((MotivicHomotopy.graphFunctor k).map s0 ≫ γ).op)).hom a =
    (F.obj.obj.map (((MotivicHomotopy.graphFunctor k).map s1 ≫ γ).op)).hom a
  rw [op_comp, F.obj.obj.map_comp, op_comp, F.obj.obj.map_comp]
  exact ConcreteCategory.congr_hom (congrArg (F.obj.obj.map γ.op ≫ ·) hs01) a
/-- Zero reciprocity sheaf `0 ∈ RSC_Nis(k)`. -/
def zeroReciprocitySheaf : ReciprocitySheaf k :=
  ⟨⟨0, by
      let C := (SmoothOver (Spec (.of k)))ᵒᵖ
      have hZ : IsZero ((MotivicHomotopy.forgetTransfers k ℤ).obj 0) :=
        Functor.map_isZero (MotivicHomotopy.forgetTransfers k ℤ) (Limits.isZero_zero _)
      have hZc : IsZero ((Functor.const C).obj (0 : ModuleCat.{u + 1} ℤ)) :=
        Functor.map_isZero (Functor.const C) (Limits.isZero_zero _)
      exact (Presheaf.isSheaf_of_iso_iff (hZ.iso hZc)).mpr
        (Presheaf.isSheaf_of_isTerminal _ (Limits.isZero_zero (ModuleCat.{u + 1} ℤ)).isTerminal)⟩,
    isReciprocitySheaf_of_isAffineLineInvariant k fun _ ↦ by
      have h0 : ∀ U, IsZero (((0 : MotivicHomotopy.PresheafWithTransfers k ℤ).obj).obj U) :=
        fun U ↦ Functor.map_isZero ((evaluation _ _).obj U)
          (Functor.map_isZero (AdditiveFunctor.forget _ _) (Limits.isZero_zero _))
      exact ⟨0, (h0 _).eq_of_src _ _, (h0 _).eq_of_src _ _⟩⟩
private def saitoCubeSubmodule (F : MotivicHomotopy.PresheafWithTransfers k ℤ)
    (Z : FiniteLogCor k) :
    Submodule ℤ (((restrictLogTransfers k ℤ).obj
      ((representableWithLogTransfersFunctor k ℤ).obj Z)) ⟶ F) where
  carrier := { α | ∀ (S : SmoothOver (Spec (.of k)))
      (P : LogSmoothOver (LogScheme.trivial (Spec (.of k))))
      (p : P ⟶ (smoothToLogSmooth (Spec (.of k))).obj S) (q : P ⟶ boxLogSmoothObj k)
      (_ : IsLimit (BinaryFan.mk p q)) (i0 i1 : (smoothToLogSmooth (Spec (.of k))).obj S ⟶ P)
      (_ : i0 ≫ p = 𝟙 _) (_ : i0 ≫ q = (isTerminalTerminalLogSmooth k).from _ ≫ boxZeroSection k)
      (_ : i1 ≫ p = 𝟙 _) (_ : i1 ≫ q = (isTerminalTerminalLogSmooth k).from _ ≫ boxOneSection k)
      (H : (logGraphFunctor k).obj P ⟶ Z),
      let eS := Functor.congr_obj (graphFunctor_comp_trivToLogCor k) S
      (α.hom.app (op ((MotivicHomotopy.graphFunctor k).obj S))).hom
        ((1 : ℤ) ⊗ₜ[ℤ] (eqToHom eS ≫ (logGraphFunctor k).map i0 ≫ H)) =
      (α.hom.app (op ((MotivicHomotopy.graphFunctor k).obj S))).hom
        ((1 : ℤ) ⊗ₜ[ℤ] (eqToHom eS ≫ (logGraphFunctor k).map i1 ≫ H)) }
  zero_mem' := fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl
  add_mem' {_ _} hα hβ S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H :=
    congrArg₂ (· + ·) (hα S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H)
      (hβ S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H)
  smul_mem' c {_} hα S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H :=
    congrArg (c • ·) (hα S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H)
private theorem restrict_rep_map_tmul {Z₁ Z₂ : FiniteLogCor k} (g : Z₁ ⟶ Z₂)
    (X : MotivicHomotopy.FiniteCor k) (c : (trivToLogCor k).obj X ⟶ Z₁) :
    ((((restrictLogTransfers k ℤ).map
      ((representableWithLogTransfersFunctor k ℤ).map g)).hom.app (op X)).hom)
      ((1 : ℤ) ⊗ₜ[ℤ] c) = (1 : ℤ) ⊗ₜ[ℤ] (c ≫ g) := rfl
private def saitoCubeMapLinear (F : MotivicHomotopy.PresheafWithTransfers k ℤ)
    {Z₁ Z₂ : FiniteLogCor k} (g : Z₂ ⟶ Z₁) :
    ↥(saitoCubeSubmodule k F Z₁) →ₗ[ℤ] ↥(saitoCubeSubmodule k F Z₂) where
  toFun x :=
    ⟨(restrictLogTransfers k ℤ).map ((representableWithLogTransfersFunctor k ℤ).map g) ≫ x.1,
     fun S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H ↦ by
       have h0 := x.2 S P p q hlim i0 i1 hi0p hi0q hi1p hi1q (H ≫ g)
       let r := (restrictLogTransfers k ℤ).map ((representableWithLogTransfersFunctor k ℤ).map g)
       let XS := op ((MotivicHomotopy.graphFunctor k).obj S)
       change (x.1.hom.app XS).hom ((r.hom.app XS).hom
           ((1 : ℤ) ⊗ₜ[ℤ] (eqToHom _ ≫ (logGraphFunctor k).map i0 ≫ H))) =
         (x.1.hom.app XS).hom ((r.hom.app XS).hom
           ((1 : ℤ) ⊗ₜ[ℤ] (eqToHom _ ≫ (logGraphFunctor k).map i1 ≫ H)))
       dsimp only [r, XS]; rw [restrict_rep_map_tmul, restrict_rep_map_tmul]
       simpa only [Category.assoc] using h0⟩
  map_add' _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)
  map_smul' c x := Subtype.ext (Preadditive.comp_zsmul _ x.1 c)
private theorem saitoCubeMapLinear_val (F : MotivicHomotopy.PresheafWithTransfers k ℤ)
    {Z₁ Z₂ : FiniteLogCor k} (g : Z₂ ⟶ Z₁) (x : ↥(saitoCubeSubmodule k F Z₁)) :
    (saitoCubeMapLinear k F g x).1 =
      (restrictLogTransfers k ℤ).map ((representableWithLogTransfersFunctor k ℤ).map g) ≫ x.1 := rfl
private theorem saitoCube_hom_ext {F₁ F₂ : MotivicHomotopy.PresheafWithTransfers k ℤ}
    {Z₁ Z₂ : FiniteLogCor k}
    {u v : ModuleCat.of ℤ ↥(saitoCubeSubmodule k F₁ Z₁) ⟶
      ModuleCat.of ℤ ↥(saitoCubeSubmodule k F₂ Z₂)}
    (h : ∀ x : ↥(saitoCubeSubmodule k F₁ Z₁), (u.hom x).1 = (v.hom x).1) : u = v :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (h x))
private def saitoCubesPresheafObj (F : MotivicHomotopy.PresheafWithTransfers k ℤ) :
    PresheafWithLogTransfers k ℤ :=
  let preF : (FiniteLogCor k)ᵒᵖ ⥤ ModuleCat.{u + 1} ℤ :=
    { obj := fun Z ↦ ModuleCat.of ℤ ↥(saitoCubeSubmodule k F Z.unop)
      map := fun f ↦ ModuleCat.ofHom (saitoCubeMapLinear k F f.unop)
      map_id := fun _ ↦ saitoCube_hom_ext k fun x ↦ by
        change (saitoCubeMapLinear k F _ x).1 = x.1
        rw [saitoCubeMapLinear_val, unop_id, (representableWithLogTransfersFunctor k ℤ).map_id,
          (restrictLogTransfers k ℤ).map_id, Category.id_comp]
      map_comp := fun f g ↦ saitoCube_hom_ext k fun x ↦ by
        change (saitoCubeMapLinear k F (f ≫ g).unop x).1 =
          (saitoCubeMapLinear k F g.unop (saitoCubeMapLinear k F f.unop x)).1
        rw [saitoCubeMapLinear_val, saitoCubeMapLinear_val, saitoCubeMapLinear_val, unop_comp,
          (representableWithLogTransfersFunctor k ℤ).map_comp,
          (restrictLogTransfers k ℤ).map_comp, Category.assoc] }
  ⟨preF, { map_add := fun {Z₁ Z₂ f g} ↦ saitoCube_hom_ext k fun x ↦ by
             let Y := representableWithLogTransfersFunctor k ℤ ⋙ restrictLogTransfers k ℤ
             have hfg : Y.map (f.unop + g.unop) = Y.map f.unop + Y.map g.unop := by
               apply (AdditiveFunctor.forget _ _).map_injective
               rw [(AdditiveFunctor.forget _ _).map_add]; ext U : 2; rw [NatTrans.app_add]
               refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
               have hl : logPostcompLinear k (A := (trivToLogCor k).obj U.unop) (f.unop + g.unop) =
                   logPostcompLinear k f.unop + logPostcompLinear k g.unop :=
                 LinearMap.ext fun c ↦ Preadditive.comp_add _ _ _ c f.unop g.unop
               exact DFunLike.congr_fun
                 ((congrArg (TensorProduct.AlgebraTensorModule.lTensor ℤ ℤ) hl).trans
                   (map_add (TensorProduct.AlgebraTensorModule.lTensor ℤ ℤ) _ _)) t
             change (saitoCubeMapLinear k F (f + g).unop x).1 =
               (saitoCubeMapLinear k F f.unop x).1 + (saitoCubeMapLinear k F g.unop x).1
             rw [saitoCubeMapLinear_val, saitoCubeMapLinear_val, saitoCubeMapLinear_val, unop_add]
             exact (congrArg (· ≫ x.1) hfg).trans (Preadditive.add_comp _ _ _ _ _ _) }⟩
private def saitoCubePostLinear {F₁ F₂ : MotivicHomotopy.PresheafWithTransfers k ℤ}
    (φ : F₁ ⟶ F₂) (Z : FiniteLogCor k) :
    ↥(saitoCubeSubmodule k F₁ Z) →ₗ[ℤ] ↥(saitoCubeSubmodule k F₂ Z) where
  toFun x := ⟨x.1 ≫ φ, fun S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H ↦
    congrArg (φ.hom.app _).hom (x.2 S P p q hlim i0 i1 hi0p hi0q hi1p hi1q H)⟩
  map_add' _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  map_smul' c x := Subtype.ext (Preadditive.zsmul_comp x.1 φ c)
/-- Saito's cube-invariant right Kan extension functor `ω^CI : PSh^tr(k, ℤ) ⥤ PSh^ltr(k, ℤ)`. -/
def saitoCubesPresheaf :
    MotivicHomotopy.PresheafWithTransfers k ℤ ⥤ PresheafWithLogTransfers k ℤ where
  obj F := saitoCubesPresheafObj k F
  map φ := ObjectProperty.homMk
    { app := fun Z ↦ ModuleCat.ofHom (saitoCubePostLinear k φ Z.unop)
      naturality := fun {_ _} _ ↦ saitoCube_hom_ext k fun _ ↦ Category.assoc _ _ _ }
  map_id _ := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext Z : 2
    exact saitoCube_hom_ext k fun x ↦ Category.comp_id x.1
  map_comp _ _ := by
    apply (AdditiveFunctor.forget _ _).map_injective; ext Z : 2
    exact saitoCube_hom_ext k fun x ↦ (Category.assoc x.1 _ _).symm
/-- Saito's logarithmic reciprocity functor `Log : RSC_Nis(k) ⥤ Shv_dNis^ltr(k, ℤ)`. -/
def saitoLogFunctor : ReciprocitySheaf k ⥤ SheafWithLogTransfers k ℤ .dNis := by
  classical
  exact if h : ∀ F : ReciprocitySheaf k,
      isSheafWithLogTransfers k ℤ .dNis ((saitoCubesPresheaf k).obj F.obj.obj) then
    { obj := fun F ↦ ⟨(saitoCubesPresheaf k).obj F.obj.obj, h F⟩
      map := fun f ↦ ObjectProperty.homMk ((saitoCubesPresheaf k).map f.hom.hom)
      map_id := fun F ↦ ObjectProperty.hom_ext _ ((saitoCubesPresheaf k).map_id F.obj.obj)
      map_comp := fun f g ↦ ObjectProperty.hom_ext _
        ((saitoCubesPresheaf k).map_comp f.hom.hom g.hom.hom) }
  else (Functor.const _).obj (zeroSheafWithLogTransfers k ℤ .dNis)
theorem isZero_saitoLogFunctor_zero :
    IsZero (((saitoLogFunctor k).obj (zeroReciprocitySheaf k)).obj) := by
  have hZ_F : IsZero (zeroReciprocitySheaf k).obj.obj := by
    dsimp [zeroReciprocitySheaf]; exact Limits.isZero_zero _
  have hZ_cube0 : IsZero ((saitoCubesPresheaf k).obj (zeroReciprocitySheaf k).obj.obj) := by
    rw [IsZero.iff_id_eq_zero]; apply (AdditiveFunctor.forget _ _).map_injective; ext Z : 2
    exact saitoCube_hom_ext k fun _ ↦ hZ_F.eq_of_tgt _ _
  classical
  dsimp [saitoLogFunctor]; split_ifs with h
  · exact hZ_cube0
  · exact Limits.isZero_zero _
/-- Nisnevich cohomology group `H^i_Nis(X, F_X)`. -/
abbrev nisnevichCohomologyGroup (F : ReciprocitySheaf k) (X : SmoothOver (Spec (.of k)))
    (i : ℤ) : Type (u + 2) :=
  ((MotivicHomotopy.sheafifyForgetTransfers k ℤ
      (SmoothOver.smoothNisnevichTopology (Spec (.of k)))).mapDerivedCategory.obj
    ((DerivedCategory.singleFunctor _ 0).obj (MotivicHomotopy.representableWithTransfers k ℤ X))) ⟶
  (((MotivicHomotopy.sheafifyForgetTransfers k ℤ
      (SmoothOver.smoothNisnevichTopology (Spec (.of k)))).mapDerivedCategory.obj
    ((DerivedCategory.singleFunctor _ 0).obj F.obj.obj))⟦i⟧)
/-- Logarithmic motivic cohomology group `Hom_{logDM^eff(k, ℤ)}(M(X), G[i])`. -/
abbrev logMotivicCohomologyGroup (G : SheafWithLogTransfers k ℤ .dNis)
    (X : SmoothOver (Spec (.of k))) (i : ℤ) : Type (u + 2) :=
  logMotive k ℤ .dNis ((smoothToLogSmooth (Spec (.of k))).obj X) ⟶
    ((effectiveLogMotivesLocalizationFunctor k ℤ .dNis).obj
      ((DerivedCategory.singleFunctor _ 0).obj G.obj))⟦i⟧
/-- **Base-case verification of Saito's theorem on `zeroReciprocitySheaf k`**. -/
def saitoZeroCohomologyEquiv (X : SmoothOver (Spec (.of k))) (i : ℤ) :
    nisnevichCohomologyGroup k (zeroReciprocitySheaf k) X i ≃+
      logMotivicCohomologyGroup k ((saitoLogFunctor k).obj (zeroReciprocitySheaf k)) X i := by
  have hZ_F : IsZero (zeroReciprocitySheaf k).obj.obj := by
    dsimp [zeroReciprocitySheaf]; exact Limits.isZero_zero _
  have hZ_nis : IsZero (((MotivicHomotopy.sheafifyForgetTransfers k ℤ
      (SmoothOver.smoothNisnevichTopology (Spec (.of k)))).mapDerivedCategory.obj
    ((DerivedCategory.singleFunctor _ 0).obj (zeroReciprocitySheaf k).obj.obj))⟦i⟧) :=
    Functor.map_isZero (shiftFunctor _ i) (Functor.map_isZero _ (Functor.map_isZero _ hZ_F))
  have hZ_log : IsZero (((effectiveLogMotivesLocalizationFunctor k ℤ .dNis).obj
      ((DerivedCategory.singleFunctor _ 0).obj
        ((saitoLogFunctor k).obj (zeroReciprocitySheaf k)).obj))⟦i⟧) :=
    Functor.map_isZero (shiftFunctor _ i)
      (Functor.map_isZero _ (Functor.map_isZero _ (isZero_saitoLogFunctor_zero k)))
  exact
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun x ↦ hZ_nis.eq_of_tgt 0 x
      right_inv := fun y ↦ hZ_log.eq_of_tgt 0 y
      map_add' := fun _ _ ↦ (add_zero 0).symm }
end EffectiveLogMotives
end AlgebraicGeometry
