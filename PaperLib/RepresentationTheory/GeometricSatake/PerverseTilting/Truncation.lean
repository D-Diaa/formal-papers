module

public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Perverse Truncation $\mathrm{Ext}^1$ Injectivity and Even-Tail Isomorphisms

This module develops degree-`1` shifted-Hom injectivity and even-tail isomorphism theorems along
distinguished truncation triangles for an arbitrary `t`-structure on a pretriangulated category:

1. **Bundled shifted-Hom transition maps**:
   `CategoryTheory.costandardTruncShiftOnePostcomp F ι` (postcomposition with `ι⟦1⟧'`) and
   `CategoryTheory.standardTruncShiftOnePrecomp p F` (precomposition with `p`).
2. **Degree-`1` injectivity and even-tail additive equivalences**:
   Given a distinguished costandard-type triangle `N ⟶[ι] P ⟶[π] A ⟶[δ] N⟦1⟧` and `F` in `t.le 0`,
   postcomposition with `ι⟦1⟧'` is injective whenever `t.IsGE A 1`, and upgrades to an explicit
   additive isomorphism `CategoryTheory.costandardTruncShiftOneHomAddEquiv` whenever `t.IsGE A 2`.
   Dual results hold for precomposition along a distinguished standard-type triangle
   `B ⟶[j] Q ⟶[p] M ⟶[η] B⟦1⟧` when `t.IsGE F 0` and `t.IsLE B (-1)` or `t.IsLE B (-2)`,
   including specializations to `t.heart` and to the canonical truncation triangles
   `(t.triangleLTGE 1).obj P` and `(t.triangleLTGE 0).obj Q`.

## Main declarations

- `CategoryTheory.costandardTruncShiftOnePostcomp`,
  `CategoryTheory.costandardTruncShiftOneHomAddEquiv`,
  `CategoryTheory.standardTruncShiftOnePrecomp`,
  `CategoryTheory.standardTruncShiftOneHomAddEquiv`.
- `CategoryTheory.injective_comp_shift_one_of_distTriang`,
  `CategoryTheory.eq_zero_of_costandard_trunc_shift_one`,
  `CategoryTheory.forall_eq_zero_costandard_trunc_shift_one_iff`,
  `CategoryTheory.injective_precomp_of_distTriang`,
  `CategoryTheory.eq_zero_of_standard_trunc_shift_one`,
  `CategoryTheory.forall_eq_zero_standard_trunc_shift_one_iff`.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open Limits Pretriangulated

/-! ### Perverse `t`-structure truncation $\mathrm{Ext}^1$ injectivity and isomorphism -/

section TruncationHomMaps

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- Bundled additive homomorphism `(F ⟶ N⟦1⟧) →+ (F ⟶ P⟦1⟧)` given by postcomposing with
`ι⟦1⟧'` for a morphism `ι : N ⟶ P`. -/
def costandardTruncShiftOnePostcomp {N P : C} (F : C) (ι : N ⟶ P) :
    (F ⟶ N⟦(1 : ℤ)⟧) →+ (F ⟶ P⟦(1 : ℤ)⟧) where
  toFun f := f ≫ ι⟦(1 : ℤ)⟧'
  map_zero' := Limits.zero_comp
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _

/-- Definitional unfolding of `CategoryTheory.costandardTruncShiftOnePostcomp`. -/
theorem costandardTruncShiftOnePostcomp_def {N P : C} (F : C) (ι : N ⟶ P) :
    costandardTruncShiftOnePostcomp F ι =
      AddMonoidHom.mk' (fun f : F ⟶ N⟦(1 : ℤ)⟧ ↦ f ≫ ι⟦(1 : ℤ)⟧')
        (fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _) :=
  rfl

/-- Evaluation of `costandardTruncShiftOnePostcomp F ι` at a morphism `f : F ⟶ N⟦1⟧`. -/
@[simp, grind =]
theorem costandardTruncShiftOnePostcomp_apply {N P : C} (F : C) (ι : N ⟶ P)
    (f : F ⟶ N⟦(1 : ℤ)⟧) :
    costandardTruncShiftOnePostcomp F ι f = f ≫ ι⟦(1 : ℤ)⟧' :=
  rfl

/-- Postcomposition with `(𝟙 N)⟦1⟧'` is the identity additive homomorphism on `F ⟶ N⟦1⟧`. -/
@[simp]
theorem costandardTruncShiftOnePostcomp_id (F N : C) :
    costandardTruncShiftOnePostcomp F (𝟙 N) = AddMonoidHom.id (F ⟶ N⟦(1 : ℤ)⟧) := by
  ext f
  simp

/-- Bundled additive homomorphism `(M ⟶ F⟦1⟧) →+ (Q ⟶ F⟦1⟧)` given by precomposing with
`p : Q ⟶ M`. -/
def standardTruncShiftOnePrecomp {Q M : C} (p : Q ⟶ M) (F : C) :
    (M ⟶ F⟦(1 : ℤ)⟧) →+ (Q ⟶ F⟦(1 : ℤ)⟧) where
  toFun f := p ≫ f
  map_zero' := Limits.comp_zero
  map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _

/-- Definitional unfolding of `CategoryTheory.standardTruncShiftOnePrecomp`. -/
theorem standardTruncShiftOnePrecomp_def {Q M : C} (p : Q ⟶ M) (F : C) :
    standardTruncShiftOnePrecomp p F =
      AddMonoidHom.mk' (fun f : M ⟶ F⟦(1 : ℤ)⟧ ↦ p ≫ f)
        (fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _) :=
  rfl

/-- Evaluation of `standardTruncShiftOnePrecomp p F` at a morphism `f : M ⟶ F⟦1⟧`. -/
@[simp, grind =]
theorem standardTruncShiftOnePrecomp_apply {Q M : C} (p : Q ⟶ M) (F : C)
    (f : M ⟶ F⟦(1 : ℤ)⟧) :
    standardTruncShiftOnePrecomp p F f = p ≫ f :=
  rfl

/-- Precomposition with `𝟙 M` is the identity additive homomorphism on `M ⟶ F⟦1⟧`. -/
@[simp]
theorem standardTruncShiftOnePrecomp_id (M F : C) :
    standardTruncShiftOnePrecomp (𝟙 M) F = AddMonoidHom.id (M ⟶ F⟦(1 : ℤ)⟧) := by
  ext f
  simp

end TruncationHomMaps

section TruncationExt

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] (t : Triangulated.TStructure C)

/-- Injectivity of the bundled postcomposition homomorphism `costandardTruncShiftOnePostcomp F ι`
along a distinguished triangle `N ⟶[ι] P ⟶[π] A ⟶[δ] N⟦1⟧` when `t.IsLE F 0` and `t.IsGE A 1`. -/
theorem costandardTruncShiftOnePostcomp_injective {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) (F : C)
    [t.IsLE F 0] [t.IsGE A 1] :
    Function.Injective (costandardTruncShiftOnePostcomp F ι) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [costandardTruncShiftOnePostcomp_apply] at hf
  have hf' : f ≫ (Triangle.mk ι π δ).rotate.rotate.mor₂ = 0 := by
    change f ≫ (-ι⟦(1 : ℤ)⟧') = 0
    rw [Preadditive.comp_neg, neg_eq_zero]
    exact hf
  obtain ⟨g : F ⟶ A, hg⟩ :=
    Triangle.coyoneda_exact₂ _ (rot_of_distTriang _ (rot_of_distTriang _ hT)) f hf'
  have hg₀ : g = 0 := t.zero g 0 1 (by omega)
  exact hg.trans (by rw [hg₀]; exact Limits.zero_comp)

/-- Along a distinguished triangle `N ⟶[ι] P ⟶[π] A ⟶[δ] N⟦1⟧` with `t.IsGE A 1`, postcomposition
with `ι⟦1⟧'` on `F ⟶ N⟦1⟧` is injective for every `F` satisfying `t.IsLE F 0`. -/
theorem injective_comp_shift_one_of_distTriang {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) (F : C)
    [t.IsLE F 0] [t.IsGE A 1] :
    Function.Injective (fun f : F ⟶ N⟦(1 : ℤ)⟧ ↦ f ≫ ι⟦(1 : ℤ)⟧') :=
  costandardTruncShiftOnePostcomp_injective t hT F

/-- Along a distinguished triangle `N ⟶[ι] P ⟶[π] A ⟶[δ] N⟦1⟧` with `t.IsLE F 0` and `t.IsGE A 1`,
vanishing of `F ⟶ P⟦1⟧` forces vanishing of `F ⟶ N⟦1⟧`. -/
theorem eq_zero_of_costandard_trunc_shift_one {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) {F : C}
    [t.IsLE F 0] [t.IsGE A 1] (hP : ∀ h : F ⟶ P⟦(1 : ℤ)⟧, h = 0) (f : F ⟶ N⟦(1 : ℤ)⟧) :
    f = 0 :=
  injective_comp_shift_one_of_distTriang t hT F
    ((hP (f ≫ ι⟦(1 : ℤ)⟧')).trans Limits.zero_comp.symm)

/-- Specialization of `injective_comp_shift_one_of_distTriang` to objects `F` in `t.heart`. -/
theorem injective_comp_shift_one_of_heart {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) {F : C}
    (hF : t.heart F) [t.IsGE A 1] :
    Function.Injective (fun f : F ⟶ N⟦(1 : ℤ)⟧ ↦ f ≫ ι⟦(1 : ℤ)⟧') := by
  have : t.IsLE F 0 := ((t.mem_heart_iff F).mp hF).1
  exact injective_comp_shift_one_of_distTriang t hT F

/-- Specialization of `eq_zero_of_costandard_trunc_shift_one` to objects `F` in `t.heart`. -/
theorem eq_zero_of_costandard_trunc_shift_one_of_heart {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) {F : C}
    (hF : t.heart F) [t.IsGE A 1] (hP : ∀ h : F ⟶ P⟦(1 : ℤ)⟧, h = 0)
    (f : F ⟶ N⟦(1 : ℤ)⟧) :
    f = 0 := by
  have : t.IsLE F 0 := ((t.mem_heart_iff F).mp hF).1
  exact eq_zero_of_costandard_trunc_shift_one t hT hP f

/-- Canonical truncation specialization along `(t.triangleLTGE 1).obj P`: for `t.IsLE F 0`,
postcomposition with `((t.truncLTι 1).app P)⟦1⟧'` is injective. -/
theorem injective_comp_truncLTι_one_shift_one (P F : C) [t.IsLE F 0] :
    Function.Injective
      (fun f : F ⟶ ((t.truncLT 1).obj P)⟦(1 : ℤ)⟧ ↦ f ≫ ((t.truncLTι 1).app P)⟦(1 : ℤ)⟧') :=
  injective_comp_shift_one_of_distTriang t (t.triangleLTGE_distinguished 1 P) F

/-- Canonical truncation zero-transfer along `(t.triangleLTGE 1).obj P`: if `t.IsLE F 0` and every
morphism `F ⟶ P⟦1⟧` vanishes, then every morphism `F ⟶ ((t.truncLT 1).obj P)⟦1⟧` vanishes. -/
theorem eq_zero_to_truncLT_one_shift_one {P F : C} [t.IsLE F 0]
    (hP : ∀ h : F ⟶ P⟦(1 : ℤ)⟧, h = 0) (f : F ⟶ ((t.truncLT 1).obj P)⟦(1 : ℤ)⟧) :
    f = 0 :=
  eq_zero_of_costandard_trunc_shift_one t (t.triangleLTGE_distinguished 1 P) hP f

/-- Even-tail additive isomorphism `(F ⟶ N⟦1⟧) ≃+ (F ⟶ P⟦1⟧)` given by postcomposing with `ι⟦1⟧'`
along a distinguished triangle `N ⟶[ι] P ⟶[π] A ⟶[δ] N⟦1⟧` when `t.IsLE F 0` and `t.IsGE A 2`. -/
noncomputable def costandardTruncShiftOneHomAddEquiv {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) (F : C)
    [t.IsLE F 0] [t.IsGE A 2] :
    (F ⟶ N⟦(1 : ℤ)⟧) ≃+ (F ⟶ P⟦(1 : ℤ)⟧) :=
  AddEquiv.ofBijective (costandardTruncShiftOnePostcomp F ι) <| by
    have : t.IsGE A 1 := t.isGE_of_ge A 1 2 (by omega)
    refine ⟨costandardTruncShiftOnePostcomp_injective t hT F, fun h ↦ ?_⟩
    have hGE1 : t.IsGE (A⟦(1 : ℤ)⟧) 1 := ⟨t.ge_shift 2 1 1 (by omega) A (t.ge_of_isGE A 2)⟩
    let T₃ : Triangle C := (Triangle.mk ι π δ).rotate.rotate.rotate
    have hT₃ : T₃ ∈ distTriang C :=
      rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _ hT))
    have hcomp : h ≫ T₃.mor₂ = 0 :=
      t.zero_of_isLE_of_isGE (h ≫ (-π⟦(1 : ℤ)⟧')) 0 1 (by omega) inferInstance hGE1
    obtain ⟨f₀ : F ⟶ N⟦(1 : ℤ)⟧, hf₀⟩ := Triangle.coyoneda_exact₂ T₃ hT₃ h hcomp
    have hf₀' : h = f₀ ≫ (-ι⟦(1 : ℤ)⟧') := hf₀
    refine ⟨-f₀, ?_⟩
    rw [costandardTruncShiftOnePostcomp_apply, Preadditive.neg_comp, hf₀', Preadditive.comp_neg]

/-- Evaluation of `costandardTruncShiftOneHomAddEquiv t hT F` at a morphism `f : F ⟶ N⟦1⟧`. -/
@[simp, grind =]
theorem costandardTruncShiftOneHomAddEquiv_apply {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) (F : C)
    [t.IsLE F 0] [t.IsGE A 2] (f : F ⟶ N⟦(1 : ℤ)⟧) :
    costandardTruncShiftOneHomAddEquiv t hT F f = f ≫ ι⟦(1 : ℤ)⟧' :=
  rfl

/-- Right-inverse composition identity for `(costandardTruncShiftOneHomAddEquiv t hT F).symm`. -/
@[simp]
theorem costandardTruncShiftOneHomAddEquiv_symm_comp {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) (F : C)
    [t.IsLE F 0] [t.IsGE A 2] (h : F ⟶ P⟦(1 : ℤ)⟧) :
    (costandardTruncShiftOneHomAddEquiv t hT F).symm h ≫ ι⟦(1 : ℤ)⟧' = h :=
  (costandardTruncShiftOneHomAddEquiv t hT F).apply_symm_apply h

/-- Along a distinguished triangle `N ⟶[ι] P ⟶[π] A ⟶[δ] N⟦1⟧` with `t.IsLE F 0` and `t.IsGE A 2`,
`F ⟶ N⟦1⟧` vanishes if and only if `F ⟶ P⟦1⟧` vanishes. -/
theorem forall_eq_zero_costandard_trunc_shift_one_iff {N P A : C} {ι : N ⟶ P} {π : P ⟶ A}
    {δ : A ⟶ N⟦(1 : ℤ)⟧} (hT : Triangle.mk ι π δ ∈ distTriang C) (F : C)
    [t.IsLE F 0] [t.IsGE A 2] :
    (∀ f : F ⟶ N⟦(1 : ℤ)⟧, f = 0) ↔ (∀ h : F ⟶ P⟦(1 : ℤ)⟧, h = 0) := by
  let e := costandardTruncShiftOneHomAddEquiv t hT F
  refine ⟨fun hN h ↦ ?_, fun hP f ↦ e.injective ((hP (e f)).trans (map_zero e).symm)⟩
  rw [← e.apply_symm_apply h, hN (e.symm h), map_zero]

/-- Injectivity of the bundled precomposition homomorphism `standardTruncShiftOnePrecomp p F`
along a distinguished triangle `B ⟶[j] Q ⟶[p] M ⟶[η] B⟦1⟧` when `t.IsGE F 0` and
`t.IsLE B (-1)`. -/
theorem standardTruncShiftOnePrecomp_injective {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) (F : C)
    [t.IsGE F 0] [t.IsLE B (-1)] :
    Function.Injective (standardTruncShiftOnePrecomp p F) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  rw [standardTruncShiftOnePrecomp_apply] at hf
  obtain ⟨g : B⟦(1 : ℤ)⟧ ⟶ F⟦(1 : ℤ)⟧, hg⟩ :=
    Triangle.yoneda_exact₂ _ (rot_of_distTriang _ hT) f hf
  have : t.IsLE (B⟦(1 : ℤ)⟧) (-2) := t.isLE_shift B (-1) 1 (-2) (by omega)
  have : t.IsGE (F⟦(1 : ℤ)⟧) (-1) := t.isGE_shift F 0 1 (-1) (by omega)
  have hg₀ : g = 0 := t.zero g (-2) (-1) (by omega)
  exact hg.trans (by rw [hg₀]; exact Limits.comp_zero)

/-- Along a distinguished triangle `B ⟶[j] Q ⟶[p] M ⟶[η] B⟦1⟧` with `t.IsLE B (-1)`,
precomposition with `p` on `M ⟶ F⟦1⟧` is injective for every `F` satisfying `t.IsGE F 0`. -/
theorem injective_precomp_of_distTriang {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) (F : C)
    [t.IsGE F 0] [t.IsLE B (-1)] :
    Function.Injective (fun f : M ⟶ F⟦(1 : ℤ)⟧ ↦ p ≫ f) :=
  standardTruncShiftOnePrecomp_injective t hT F

/-- Along a distinguished triangle `B ⟶[j] Q ⟶[p] M ⟶[η] B⟦1⟧` with `t.IsGE F 0` and
`t.IsLE B (-1)`, vanishing of `Q ⟶ F⟦1⟧` forces vanishing of `M ⟶ F⟦1⟧`. -/
theorem eq_zero_of_standard_trunc_shift_one {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) {F : C}
    [t.IsGE F 0] [t.IsLE B (-1)] (hQ : ∀ h : Q ⟶ F⟦(1 : ℤ)⟧, h = 0) (f : M ⟶ F⟦(1 : ℤ)⟧) :
    f = 0 :=
  injective_precomp_of_distTriang t hT F ((hQ (p ≫ f)).trans Limits.comp_zero.symm)

/-- Specialization of `injective_precomp_of_distTriang` to objects `F` in `t.heart`. -/
theorem injective_precomp_of_heart {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) {F : C}
    (hF : t.heart F) [t.IsLE B (-1)] :
    Function.Injective (fun f : M ⟶ F⟦(1 : ℤ)⟧ ↦ p ≫ f) := by
  have : t.IsGE F 0 := ((t.mem_heart_iff F).mp hF).2
  exact injective_precomp_of_distTriang t hT F

/-- Specialization of `eq_zero_of_standard_trunc_shift_one` to objects `F` in `t.heart`. -/
theorem eq_zero_of_standard_trunc_shift_one_of_heart {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) {F : C}
    (hF : t.heart F) [t.IsLE B (-1)] (hQ : ∀ h : Q ⟶ F⟦(1 : ℤ)⟧, h = 0)
    (f : M ⟶ F⟦(1 : ℤ)⟧) :
    f = 0 := by
  have : t.IsGE F 0 := ((t.mem_heart_iff F).mp hF).2
  exact eq_zero_of_standard_trunc_shift_one t hT hQ f

/-- Canonical truncation specialization along `(t.triangleLTGE 0).obj Q`: for `t.IsGE F 0`,
precomposition with `(t.truncGEπ 0).app Q` on `(t.truncGE 0).obj Q ⟶ F⟦1⟧` is injective. -/
theorem injective_precomp_truncGEπ_zero (Q F : C) [t.IsGE F 0] :
    Function.Injective
      (fun f : (t.truncGE 0).obj Q ⟶ F⟦(1 : ℤ)⟧ ↦ (t.truncGEπ 0).app Q ≫ f) := by
  have : t.IsLE ((t.truncLT 0).obj Q) (-1) := t.isLE_truncLT_obj Q 0 (-1) (by omega)
  exact injective_precomp_of_distTriang t (t.triangleLTGE_distinguished 0 Q) F

/-- Canonical truncation zero-transfer along `(t.triangleLTGE 0).obj Q`: if `t.IsGE F 0` and every
morphism `Q ⟶ F⟦1⟧` vanishes, then every morphism `(t.truncGE 0).obj Q ⟶ F⟦1⟧` vanishes. -/
theorem eq_zero_from_truncGE_zero_shift_one {Q F : C} [t.IsGE F 0]
    (hQ : ∀ h : Q ⟶ F⟦(1 : ℤ)⟧, h = 0) (f : (t.truncGE 0).obj Q ⟶ F⟦(1 : ℤ)⟧) :
    f = 0 := by
  have : t.IsLE ((t.truncLT 0).obj Q) (-1) := t.isLE_truncLT_obj Q 0 (-1) (by omega)
  exact eq_zero_of_standard_trunc_shift_one t (t.triangleLTGE_distinguished 0 Q) hQ f

/-- Even-tail additive isomorphism `(M ⟶ F⟦1⟧) ≃+ (Q ⟶ F⟦1⟧)` given by precomposing with `p`
along a distinguished triangle `B ⟶[j] Q ⟶[p] M ⟶[η] B⟦1⟧` when `t.IsGE F 0` and
`t.IsLE B (-2)`. -/
noncomputable def standardTruncShiftOneHomAddEquiv {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) (F : C)
    [t.IsGE F 0] [t.IsLE B (-2)] :
    (M ⟶ F⟦(1 : ℤ)⟧) ≃+ (Q ⟶ F⟦(1 : ℤ)⟧) :=
  AddEquiv.ofBijective (standardTruncShiftOnePrecomp p F) <| by
    have : t.IsLE B (-1) := t.isLE_of_le B (-2) (-1) (by omega)
    refine ⟨standardTruncShiftOnePrecomp_injective t hT F, fun h ↦ ?_⟩
    have : t.IsGE (F⟦(1 : ℤ)⟧) (-1) := t.isGE_shift F 0 1 (-1) (by omega)
    have hj : j ≫ h = 0 := t.zero (j ≫ h) (-2) (-1) (by omega)
    obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ (Triangle.mk j p η) hT h hj
    exact ⟨f, hf.symm⟩

/-- Evaluation of `standardTruncShiftOneHomAddEquiv t hT F` at a morphism `f : M ⟶ F⟦1⟧`. -/
@[simp, grind =]
theorem standardTruncShiftOneHomAddEquiv_apply {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) (F : C)
    [t.IsGE F 0] [t.IsLE B (-2)] (f : M ⟶ F⟦(1 : ℤ)⟧) :
    standardTruncShiftOneHomAddEquiv t hT F f = p ≫ f :=
  rfl

/-- Right-inverse composition identity for `(standardTruncShiftOneHomAddEquiv t hT F).symm`. -/
@[simp]
theorem comp_standardTruncShiftOneHomAddEquiv_symm {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) (F : C)
    [t.IsGE F 0] [t.IsLE B (-2)] (h : Q ⟶ F⟦(1 : ℤ)⟧) :
    p ≫ (standardTruncShiftOneHomAddEquiv t hT F).symm h = h :=
  (standardTruncShiftOneHomAddEquiv t hT F).apply_symm_apply h

/-- Along a distinguished triangle `B ⟶[j] Q ⟶[p] M ⟶[η] B⟦1⟧` with `t.IsGE F 0` and
`t.IsLE B (-2)`, `M ⟶ F⟦1⟧` vanishes if and only if `Q ⟶ F⟦1⟧` vanishes. -/
theorem forall_eq_zero_standard_trunc_shift_one_iff {B Q M : C} {j : B ⟶ Q} {p : Q ⟶ M}
    {η : M ⟶ B⟦(1 : ℤ)⟧} (hT : Triangle.mk j p η ∈ distTriang C) (F : C)
    [t.IsGE F 0] [t.IsLE B (-2)] :
    (∀ f : M ⟶ F⟦(1 : ℤ)⟧, f = 0) ↔ (∀ h : Q ⟶ F⟦(1 : ℤ)⟧, h = 0) := by
  let e := standardTruncShiftOneHomAddEquiv t hT F
  refine ⟨fun hM h ↦ ?_, fun hQ f ↦ e.injective ((hQ (e f)).trans (map_zero e).symm)⟩
  rw [← e.apply_symm_apply h, hM (e.symm h), map_zero]

end TruncationExt

end CategoryTheory
