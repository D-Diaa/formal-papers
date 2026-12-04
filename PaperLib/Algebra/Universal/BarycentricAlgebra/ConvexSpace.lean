module

public import PaperLib.Algebra.Universal.BarycentricAlgebra.Basic

/-!
# Barycentric Algebras and Abstract Convex Spaces

Bridge between real barycentric algebras (`PaperLib.BarycentricAlgebra`) and Mathlib's abstract
convex spaces (`Convexity.ConvexSpace ℝ`), iterated binary weight calculus, Eilenberg--Moore
equivalence over `Convexity.StdSimplex ℝ`, cancellative covers, and non-preservation of
cancellativity under surjective homomorphisms.

## Main definitions

- `PaperLib.Convexity.ConvexSpace.toBarycentricAlgebra`,
  `PaperLib.Convexity.StdSimplex.instBarycentricAlgebra`,
  `PaperLib.Convexity.IsAffineMap.toBarycentricHom`, `PaperLib.BarycentricHom.toAffineMapOfModule`,
  `PaperLib.Convexity.ConvexSpace.barycentricEquiv`, `PaperLib.BarycentricAlgebra.iterOp`,
  `PaperLib.BarycentricAlgebra.toConvexSpace`, `PaperLib.BarycentricAlgebra.sConvexCombHom`.

## Main results

- `PaperLib.Convexity.StdSimplex.instIsCancellative`,
  `PaperLib.BarycentricAlgebra.iterWeightsLeft_iterParamsLeft`,
  `PaperLib.BarycentricHom.map_sum_smul_ofModule`,
  `PaperLib.BarycentricAlgebra.toBarycentricAlgebra_toConvexSpace_op`,
  `PaperLib.BarycentricAlgebra.toConvexSpace_toBarycentricAlgebra_sConvexComb`,
  `PaperLib.BarycentricHom.affineMapEquiv`,
  `PaperLib.BarycentricAlgebra.exists_surjective_hom_isCancellative`,
  `PaperLib.BarycentricAlgebra.exists_surjective_hom_isCancellative_to_not_isCancellative`.

## References

- M. H. Stone, *Postulates for the barycentric calculus*, Ann. Mat. Pura Appl. 29 (1949), 25–30;
  T. Świrszcz, *Monadic functors and convexity*, Bull. Acad. Polon. Sci. 22 (1974), 39–42;
  A. B. Romanowska and J. D. H. Smith, *Modes*, World Scientific, 2002.
-/

public section

namespace PaperLib

universe u

section StdSimplexHelpers

open _root_.Convexity

private lemma convexCombPair_congr_weights {X : Type*} [ConvexSpace ℝ X]
    {s₁ t₁ s₂ t₂ : ℝ} (hs : s₁ = s₂) (ht : t₁ = t₂)
    (hs₁ : 0 ≤ s₁) (ht₁ : 0 ≤ t₁) (hst₁ : s₁ + t₁ = 1)
    (hs₂ : 0 ≤ s₂) (ht₂ : 0 ≤ t₂) (hst₂ : s₂ + t₂ = 1) (x y : X) :
    convexCombPair s₁ t₁ hs₁ ht₁ hst₁ x y = convexCombPair s₂ t₂ hs₂ ht₂ hst₂ x y := by
  subst hs; subst ht; rfl

private lemma duple_eq_convexCombPair_single {X : Type*}
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (x y : X) :
    StdSimplex.duple x y hs ht hst =
      convexCombPair s t hs ht hst (StdSimplex.single x) (StdSimplex.single y) := by
  classical
  ext a
  simp only [StdSimplex.weights_duple, StdSimplex.weights_convexCombPair,
    StdSimplex.weights_single, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy]

private lemma filter_singleton_sum {X : Type*} (w : StdSimplex ℝ X) (x : X)
    [DecidablePred (· ∈ ({x} : Set X))] :
    (w.weights.filter (· ∈ ({x} : Set X))).sum (fun _ k ↦ k) = w.weights x := by
  classical
  have hfx : w.weights.filter (· ∈ ({x} : Set X)) = Finsupp.single x (w.weights x) := by
    ext z; by_cases hz : z = x <;> simp [hz]
  rw [hfx, Finsupp.sum_single_index rfl]

private lemma filter_compl_singleton_sum {X : Type*} (w : StdSimplex ℝ X) (x : X)
    [DecidablePred (· ∈ ({x} : Set X))] :
    (w.weights.filter (· ∉ ({x} : Set X))).sum (fun _ k ↦ k) = 1 - w.weights x := by
  classical
  have hsum_add : (w.weights.filter (· ∈ ({x} : Set X))).sum (fun _ k ↦ k) +
      (w.weights.filter (· ∉ ({x} : Set X))).sum (fun _ k ↦ k) =
      (w.weights.filter (· ∈ ({x} : Set X)) +
        w.weights.filter (· ∉ ({x} : Set X))).sum (fun _ k ↦ k) :=
    (Finsupp.sum_add_index (by simp) (by simp)).symm
  rw [Finsupp.filter_add_filter_not, w.total] at hsum_add
  linarith [filter_singleton_sum w x]

private lemma one_sub_weight_mem_Ioo {X : Type*} (w : StdSimplex ℝ X) {x y : X}
    (hx : w.weights x ≠ 0) (hyx : y ≠ x) (hy : w.weights y ≠ 0) :
    1 - w.weights x ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have hsum : w.weights x + w.weights y ≤ 1 := by
    rw [← Finset.sum_pair hyx.symm, ← w.total, Finsupp.sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ w.weights_nonneg _
    intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz'
    · exact Finsupp.mem_support_iff.2 hx
    · exact Finset.mem_singleton.1 hz' ▸ Finsupp.mem_support_iff.2 hy
  exact ⟨by linarith [(w.weights_nonneg y).lt_of_ne' hy, hsum],
    sub_lt_self 1 ((w.weights_nonneg x).lt_of_ne' hx)⟩

private lemma eq_convexCombPair_single_restrict_compl {X : Type*} (w : StdSimplex ℝ X)
    {x : X} (hx : w.weights x ≠ 0) (hs' : ∃ z ∉ ({x} : Set X), w.weights z ≠ 0)
    (hp : 1 - w.weights x ∈ Set.Ioo (0 : ℝ) 1) :
    convexCombPair (1 - (1 - w.weights x)) (1 - w.weights x) (sub_nonneg.2 hp.2.le) hp.1.le
        (sub_add_cancel 1 (1 - w.weights x)) (StdSimplex.single x)
        (w.restrict ({x} : Set X)ᶜ hs') = w := by
  classical
  have hdecomp := StdSimplex.convexCombPair_restrict_restrict_compl w {x} ⟨x, rfl, hx⟩ hs'
  rw [StdSimplex.restrict_singleton] at hdecomp
  refine (convexCombPair_congr_weights
    (by rw [filter_singleton_sum]; ring) (filter_compl_singleton_sum w x).symm
    (sub_nonneg.2 hp.2.le) hp.1.le (sub_add_cancel 1 (1 - w.weights x))
    (Finsupp.sum_nonneg fun _ _ ↦ by simp [Finsupp.filter_apply]; split_ifs <;> simp)
    (Finsupp.sum_nonneg fun _ _ ↦ by simp [Finsupp.filter_apply]; split_ifs <;> simp)
    (by rw [filter_singleton_sum, filter_compl_singleton_sum]; ring)
    (StdSimplex.single x) (w.restrict ({x} : Set X)ᶜ hs')).trans hdecomp

private lemma stdSimplex_induction {X : Type*} {P : StdSimplex ℝ X → Prop}
    (hsingle : ∀ x : X, P (StdSimplex.single x))
    (hcomb : ∀ (p : Set.Ioo (0 : ℝ) 1) (x : X) (w' : StdSimplex ℝ X),
      P w' → P (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
        (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single x) w'))
    (w : StdSimplex ℝ X) : P w := by
  classical
  set t := w.weights.support with hsw
  have ht : t.Nonempty := w.support_weights_nonempty
  clear_value t
  induction ht using Finset.Nonempty.cons_induction generalizing w with
  | singleton x => exact (StdSimplex.support_weights_eq_singleton.1 hsw.symm) ▸ hsingle x
  | cons x t hx ht ih =>
    have hwx : w.weights x ≠ 0 := by
      have : x ∈ w.weights.support := hsw ▸ Finset.mem_cons_self x t; simpa using this
    obtain ⟨y, hy⟩ := ht
    have hyx : y ≠ x := ne_of_mem_of_not_mem hy hx
    have hwy : w.weights y ≠ 0 := by
      have : y ∈ w.weights.support := hsw ▸ Finset.mem_cons_of_mem hy; simpa using this
    have hs' : ∃ z ∉ ({x} : Set X), w.weights z ≠ 0 := ⟨y, hyx, hwy⟩
    have hp_mem := one_sub_weight_mem_Ioo w hwx hyx hwy
    let p : Set.Ioo (0 : ℝ) 1 := ⟨1 - w.weights x, hp_mem⟩
    let w' : StdSimplex ℝ X := w.restrict ({x} : Set X)ᶜ hs'
    have hw'_supp : w'.weights.support = t := by
      change (w.restrict ({x} : Set X)ᶜ hs').weights.support = t
      rw [StdSimplex.support_weights_restrict, ← hsw]
      ext z
      simp only [Finset.mem_filter, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_cons]
      exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨Or.inr hz, ne_of_mem_of_not_mem hz hx⟩⟩
    exact (eq_convexCombPair_single_restrict_compl w hwx hs' hp_mem) ▸
      hcomb p x w' (ih w' hw'_supp.symm)

end StdSimplexHelpers

/-! ### 1. Convex Spaces to Barycentric Algebras and Module Bridges -/

namespace Convexity

open _root_.Convexity

namespace ConvexSpace

/-- Every `Convexity.ConvexSpace ℝ A` carries a `BarycentricAlgebra` structure with
`op p x y = convexCombPair (1 - p) p ... x y`. Kept non-global to avoid instance loops with
`BarycentricAlgebra.toConvexSpace` and diamonds on modules. -/
@[expose, implicit_reducible]
noncomputable def toBarycentricAlgebra {A : Type*} [ConvexSpace ℝ A] : BarycentricAlgebra A where
  op p x y :=
    convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
      (sub_add_cancel 1 (p : ℝ)) x y
  op_self p x := convexCombPair_same _ _ _
  op_symm p x y := by
    rw [convexCombPair_symm]
    refine convexCombPair_congr_weights ?_ (BarycentricAlgebra.coe_compl p).symm _ _ _ _ _ _ y x
    rw [BarycentricAlgebra.coe_compl]; ring
  op_assoc p r x y z := by
    have hd : (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ) ≠ 0 := by
      simpa only [BarycentricAlgebra.coe_dualMul] using (BarycentricAlgebra.dualMul r p).2.1.ne'
    have hH : (p : ℝ) * (1 - (BarycentricAlgebra.divDualMul p r : ℝ)) =
        (1 - (p : ℝ)) * (r : ℝ) * (BarycentricAlgebra.divDualMul p r : ℝ) := by
      simp only [BarycentricAlgebra.coe_divDualMul]
      rw [mul_div_assoc', eq_div_iff hd,
        show (p : ℝ) * (1 - (p : ℝ) / ((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ))) *
              ((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)) =
            (p : ℝ) * (((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)) -
              (p : ℝ) / ((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)) *
              ((r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ))) by ring,
        div_mul_cancel₀ _ hd]
      ring
    rw [convexCombPair_convexCombPair_assoc_left (H := hH)]
    exact convexCombPair_congr_weights (by simp only [BarycentricAlgebra.coe_dualMul]; ring)
      (by simp only [BarycentricAlgebra.coe_dualMul]; ring) _ _ _ _ _ _ x _

@[simp, grind =] theorem toBarycentricAlgebra_op {A : Type*} [ConvexSpace ℝ A]
    (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    @BarycentricAlgebra.op A toBarycentricAlgebra p x y =
      convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
        (sub_add_cancel 1 (p : ℝ)) x y := by rfl

/-- Any map between real convex spaces that preserves `convexCombPair (1 - p) p` for all
`p ∈ (0, 1)` is an affine map of convex spaces (`IsAffineMap ℝ f`). -/
theorem isAffineMap_of_map_convexCombPair {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y]
    {f : X → Y}
    (hf : ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X),
      f (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) x y) =
        convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) (f x) (f y)) :
    IsAffineMap ℝ f := by
  refine ⟨fun w ↦ stdSimplex_induction (P := fun v ↦ f v.sConvexComb = (v.map f).sConvexComb)
    (fun x ↦ by simp) (fun p x w' ih ↦ ?_) w⟩
  rw [sConvexComb_convexCombPair, sConvexComb_single, hf p x w'.sConvexComb, ih,
    (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair, StdSimplex.map_single,
    sConvexComb_convexCombPair, sConvexComb_single]

/-- A map between real convex spaces is `IsAffineMap ℝ` iff it preserves the binary barycentric
operations `ConvexSpace.toBarycentricAlgebra`. -/
theorem isAffineMap_iff_map_op {X Y : Type*} [ConvexSpace ℝ X] [ConvexSpace ℝ Y] (f : X → Y) :
    IsAffineMap ℝ f ↔
      ∀ (p : Set.Ioo (0 : ℝ) 1) (x y : X),
        f (@BarycentricAlgebra.op X toBarycentricAlgebra p x y) =
          @BarycentricAlgebra.op Y toBarycentricAlgebra p (f x) (f y) :=
  ⟨fun hf _ x y ↦ hf.map_convexCombPair _ _ _ x y, isAffineMap_of_map_convexCombPair⟩

end ConvexSpace

namespace StdSimplex

/-- Canonical barycentric algebra instance on `Convexity.StdSimplex ℝ X` induced from its
`ConvexSpace ℝ` structure. -/
noncomputable instance instBarycentricAlgebra (X : Type*) : BarycentricAlgebra (StdSimplex ℝ X) :=
  ConvexSpace.toBarycentricAlgebra

@[grind =] theorem weights_op {X : Type*} (p : Set.Ioo (0 : ℝ) 1)
    (w₁ w₂ : StdSimplex ℝ X) :
    (BarycentricAlgebra.op p w₁ w₂).weights = (1 - (p : ℝ)) • w₁.weights + (p : ℝ) • w₂.weights :=
  _root_.Convexity.StdSimplex.weights_convexCombPair w₁ w₂ (1 - (p : ℝ)) (p : ℝ) _ _ _

@[grind =] theorem weights_op_apply {X : Type*} (p : Set.Ioo (0 : ℝ) 1)
    (w₁ w₂ : StdSimplex ℝ X) (x : X) :
    (BarycentricAlgebra.op p w₁ w₂).weights x =
      (1 - (p : ℝ)) * w₁.weights x + (p : ℝ) * w₂.weights x := by simp

/-- `Convexity.StdSimplex ℝ X` is a cancellative barycentric algebra. -/
instance instIsCancellative (X : Type*) : BarycentricAlgebra.IsCancellative (StdSimplex ℝ X) where
  cancel_left {p x y z} h := by
    ext a; have ha := congrArg (fun w : StdSimplex ℝ X ↦ w.weights a) h
    simp only [weights_op_apply] at ha; exact mul_left_cancel₀ p.2.1.ne' (add_left_cancel ha)

end StdSimplex

section AffineToBarycentric

attribute [local instance] ConvexSpace.toBarycentricAlgebra

/-- Upgrade a `Convexity.IsAffineMap ℝ f` to a `BarycentricHom` with respect to
`ConvexSpace.toBarycentricAlgebra`. -/
noncomputable def IsAffineMap.toBarycentricHom {A B : Type*} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    {f : A → B} (hf : IsAffineMap ℝ f) : BarycentricHom A B where
  toFun := f
  map_op' _ x y := hf.map_convexCombPair _ _ _ x y

/-- Definitional unfolding of `IsAffineMap.toBarycentricHom`. -/
theorem IsAffineMap.toBarycentricHom_def {A B : Type*} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    {f : A → B} (hf : IsAffineMap ℝ f) :
    IsAffineMap.toBarycentricHom hf = ⟨f, fun _ x y ↦ hf.map_convexCombPair _ _ _ x y⟩ := by rfl

@[simp, grind =]
theorem IsAffineMap.toBarycentricHom_apply {A B : Type*} [ConvexSpace ℝ A] [ConvexSpace ℝ B]
    {f : A → B} (hf : IsAffineMap ℝ f) (x : A) :
    IsAffineMap.toBarycentricHom hf x = f x := by rfl

/-- Convert a bundled `ConvexSpace.AffineMap ℝ A B` to a `BarycentricHom` with respect to
`ConvexSpace.toBarycentricAlgebra`. -/
noncomputable def ConvexSpace.AffineMap.toBarycentricHom {A B : Type*} [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (f : ConvexSpace.AffineMap ℝ A B) : BarycentricHom A B :=
  IsAffineMap.toBarycentricHom f.isAffineMap

/-- Definitional unfolding of `ConvexSpace.AffineMap.toBarycentricHom`. -/
theorem ConvexSpace.AffineMap.toBarycentricHom_def {A B : Type*} [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (f : ConvexSpace.AffineMap ℝ A B) :
    ConvexSpace.AffineMap.toBarycentricHom f = IsAffineMap.toBarycentricHom f.isAffineMap := by rfl

@[simp, grind =]
theorem ConvexSpace.AffineMap.toBarycentricHom_apply {A B : Type*} [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (f : ConvexSpace.AffineMap ℝ A B) (x : A) :
    ConvexSpace.AffineMap.toBarycentricHom f x = f x := by rfl

/-- Canonical equivalence between barycentric homomorphisms (under
`ConvexSpace.toBarycentricAlgebra`) and bundled affine maps of real convex spaces. -/
noncomputable def ConvexSpace.AffineMap.barycentricHomEquiv (A B : Type*) [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] : BarycentricHom A B ≃ ConvexSpace.AffineMap ℝ A B where
  toFun f := ⟨f, (ConvexSpace.isAffineMap_iff_map_op f).2 f.map_op⟩
  invFun f := ConvexSpace.AffineMap.toBarycentricHom f
  left_inv _ := BarycentricHom.ext fun _ ↦ rfl
  right_inv _ := ConvexSpace.AffineMap.ext rfl

@[simp, grind =]
theorem ConvexSpace.AffineMap.barycentricHomEquiv_apply {A B : Type*} [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (f : BarycentricHom A B) (x : A) :
    ConvexSpace.AffineMap.barycentricHomEquiv A B f x = f x := by rfl

@[simp, grind =]
theorem ConvexSpace.AffineMap.barycentricHomEquiv_symm_apply {A B : Type*} [ConvexSpace ℝ A]
    [ConvexSpace ℝ B] (f : ConvexSpace.AffineMap ℝ A B) (x : A) :
    (ConvexSpace.AffineMap.barycentricHomEquiv A B).symm f x = f x := by rfl

end AffineToBarycentric

end Convexity

namespace BarycentricAlgebra

/-- Under `IsModuleConvexSpace ℝ` on real semimodules `E` and `F`, any map preserving binary
barycentric combinations `(1 - p) • u + p • v` for `p ∈ (0, 1)` is `Convexity.IsAffineMap ℝ f`. -/
theorem isAffineMap_of_isModule {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [Convexity.ConvexSpace ℝ E] [Convexity.IsModuleConvexSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Convexity.ConvexSpace ℝ F] [Convexity.IsModuleConvexSpace ℝ F]
    {f : E → F}
    (hf : ∀ (p : Set.Ioo (0 : ℝ) 1) (u v : E),
      f ((1 - (p : ℝ)) • u + (p : ℝ) • v) = (1 - (p : ℝ)) • f u + (p : ℝ) • f v) :
    Convexity.IsAffineMap ℝ f := by
  refine Convexity.ConvexSpace.isAffineMap_of_map_convexCombPair fun p x y ↦ ?_
  rw [Convexity.convexCombPair_eq_sum, Convexity.convexCombPair_eq_sum]
  exact hf p x y

end BarycentricAlgebra

namespace BarycentricHom

section OfModule
attribute [local instance] BarycentricAlgebra.ofModule

/-- Convert a `BarycentricHom E F` (for `BarycentricAlgebra.ofModule`) between real semimodules
carrying `Convexity.IsModuleConvexSpace ℝ` instances to a `Convexity.ConvexSpace.AffineMap`. -/
def toAffineMapOfModule {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [Convexity.ConvexSpace ℝ E] [Convexity.IsModuleConvexSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Convexity.ConvexSpace ℝ F] [Convexity.IsModuleConvexSpace ℝ F]
    (f : BarycentricHom E F) : Convexity.ConvexSpace.AffineMap ℝ E F where
  toFun := f
  isAffineMap_toFun := BarycentricAlgebra.isAffineMap_of_isModule f.map_op

/-- Definitional unfolding of `BarycentricHom.toAffineMapOfModule`. -/
theorem toAffineMapOfModule_def {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [Convexity.ConvexSpace ℝ E] [Convexity.IsModuleConvexSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Convexity.ConvexSpace ℝ F] [Convexity.IsModuleConvexSpace ℝ F]
    (f : BarycentricHom E F) :
    toAffineMapOfModule f = ⟨f, BarycentricAlgebra.isAffineMap_of_isModule f.map_op⟩ := by rfl

@[simp, grind =] theorem toAffineMapOfModule_apply {E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [Convexity.ConvexSpace ℝ E] [Convexity.IsModuleConvexSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [Convexity.ConvexSpace ℝ F] [Convexity.IsModuleConvexSpace ℝ F]
    (f : BarycentricHom E F) (x : E) : toAffineMapOfModule f x = f x := by rfl

end OfModule
end BarycentricHom

namespace Convexity.ConvexSpace

open _root_.Convexity

/-- For any real semimodule with `IsModuleConvexSpace ℝ E`, the barycentric structure induced by
`ConvexSpace.toBarycentricAlgebra` is barycentrically isomorphic via `id` to
`BarycentricAlgebra.ofModule E`. -/
noncomputable def barycentricEquivOfIsModule (E : Type*) [AddCommMonoid E] [Module ℝ E]
    [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E] :
    @BarycentricEquiv E E (BarycentricAlgebra.ofModule E) toBarycentricAlgebra :=
  @BarycentricEquiv.mk E E (BarycentricAlgebra.ofModule E) toBarycentricAlgebra
    (Equiv.refl E) fun p x y ↦ by
      change (1 - (p : ℝ)) • x + (p : ℝ) • y = @BarycentricAlgebra.op E toBarycentricAlgebra p x y
      rw [toBarycentricAlgebra_op, convexCombPair_eq_sum]

/-- `BarycentricAlgebra.ofModule E` matches `ConvexSpace.toBarycentricAlgebra` (for
`ConvexSpace.ofModule`) via the identity barycentric isomorphism. -/
noncomputable def barycentricEquiv (E : Type*) [AddCommMonoid E] [Module ℝ E] :
    @BarycentricEquiv E E (BarycentricAlgebra.ofModule E)
      (@toBarycentricAlgebra E ConvexSpace.ofModule) :=
  @barycentricEquivOfIsModule E _ _ ConvexSpace.ofModule IsModuleConvexSpace.of_module

@[simp, grind =] theorem barycentricEquiv_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : E) : barycentricEquiv E x = x := by rfl

@[simp, grind =] theorem barycentricEquiv_symm_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (x : E) : (@BarycentricEquiv.symm E E (BarycentricAlgebra.ofModule E)
      (@toBarycentricAlgebra E ConvexSpace.ofModule) (barycentricEquiv E)) x = x :=
  (@BarycentricEquiv.symm_apply_eq E E (BarycentricAlgebra.ofModule E)
    (@toBarycentricAlgebra E ConvexSpace.ofModule) (barycentricEquiv E) x x).2
    (barycentricEquiv_apply x).symm

end Convexity.ConvexSpace

/-! ### 2. Iterated Binary Operations, Weight Calculus, and Convex Combinations -/

namespace BarycentricAlgebra

section IterOp

variable {A : Type*} [BarycentricAlgebra A]

/-- Left-nested iterated binary barycentric operation on `r + 1` points with weights
`p : Fin r → Set.Ioo (0 : ℝ) 1`. -/
def iterOp : (r : ℕ) → (Fin r → Set.Ioo (0 : ℝ) 1) → (Fin (r + 1) → A) → A
  | 0, _, v => v 0
  | r + 1, p, v =>
    op (p (Fin.last r)) (iterOp r (p ∘ Fin.castSucc) (v ∘ Fin.castSucc)) (v (Fin.last (r + 1)))

@[simp, grind =] theorem iterOp_zero (p : Fin 0 → Set.Ioo (0 : ℝ) 1) (v : Fin 1 → A) :
    iterOp 0 p v = v 0 := by rfl

/-- One-step left-nested unfolding of `BarycentricAlgebra.iterOp`. -/
theorem iterOp_succ (r : ℕ) (p : Fin (r + 1) → Set.Ioo (0 : ℝ) 1) (v : Fin (r + 2) → A) :
    iterOp (r + 1) p v =
      op (p (Fin.last r)) (iterOp r (p ∘ Fin.castSucc) (v ∘ Fin.castSucc))
        (v (Fin.last (r + 1))) := by rfl

@[simp] theorem iterOp_one (p : Fin 1 → Set.Ioo (0 : ℝ) 1) (v : Fin 2 → A) :
    iterOp 1 p v = op (p 0) (v 0) (v 1) := by rfl

/-- Left-nested iterated operation on a constant family returns that point. -/
@[simp] theorem iterOp_const (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (a : A) :
    iterOp r p (fun _ ↦ a) = a := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [iterOp_succ]
    change op (p (Fin.last r)) (iterOp r (p ∘ Fin.castSucc) (fun _ ↦ a)) a = a
    rw [ih (p ∘ Fin.castSucc), op_self]

end IterOp

/-- Forward convex weights corresponding to `BarycentricAlgebra.iterOp r p`:
`iterWeightsLeft r p 0 = ∏ k : Fin r, (1 - p k)` and
`iterWeightsLeft r p (j.succ) = p j * ∏ k ∈ Finset.Ioi j, (1 - p k)`. -/
noncomputable def iterWeightsLeft (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (i : Fin (r + 1)) : ℝ :=
  Fin.cases (∏ k : Fin r, (1 - (p k : ℝ)))
    (fun j ↦ (p j : ℝ) * ∏ k ∈ Finset.Ioi j, (1 - (p k : ℝ))) i

@[simp, grind =] theorem iterWeightsLeft_zero_length (p : Fin 0 → Set.Ioo (0 : ℝ) 1)
    (i : Fin 1) : iterWeightsLeft 0 p i = 1 := by fin_cases i; simp [iterWeightsLeft]

/-- Value of `iterWeightsLeft r p` at index `0`. -/
theorem iterWeightsLeft_zero (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) :
    iterWeightsLeft r p 0 = ∏ k : Fin r, (1 - (p k : ℝ)) := by rfl

/-- Value of `iterWeightsLeft r p` at successor index `j.succ`. -/
theorem iterWeightsLeft_succ {r : ℕ} (p : Fin r → Set.Ioo (0 : ℝ) 1) (j : Fin r) :
    iterWeightsLeft r p j.succ = (p j : ℝ) * ∏ k ∈ Finset.Ioi j, (1 - (p k : ℝ)) := by rfl

/-- Value of `iterWeightsLeft (r + 1) p` at the last index `Fin.last (r + 1)`. -/
@[simp] theorem iterWeightsLeft_last (r : ℕ) (p : Fin (r + 1) → Set.Ioo (0 : ℝ) 1) :
    iterWeightsLeft (r + 1) p (Fin.last (r + 1)) = (p (Fin.last r) : ℝ) := by
  change iterWeightsLeft (r + 1) p (Fin.last r).succ = (p (Fin.last r) : ℝ)
  rw [iterWeightsLeft_succ]
  have hIoi : Finset.Ioi (Fin.last r) = ∅ := by ext k; simp [Fin.not_lt.2 (Fin.le_last k)]
  rw [hIoi, Finset.prod_empty, mul_one]

private lemma prod_Ioi_castSucc {r : ℕ} (m : Fin r) (g : Fin (r + 1) → ℝ) :
    ∏ k ∈ Finset.Ioi m.castSucc, g k = g (Fin.last r) * ∏ k ∈ Finset.Ioi m, g k.castSucc := by
  classical
  have hmem : Fin.last r ∈ Finset.Ioi m.castSucc := Finset.mem_Ioi.2 (Fin.castSucc_lt_last m)
  have herase :
      (Finset.Ioi m.castSucc).erase (Fin.last r) = (Finset.Ioi m).map Fin.castSuccEmb := by
    ext k; induction k using Fin.lastCases with
    | last => simp
    | cast i =>
      simp only [Finset.mem_erase, Finset.mem_Ioi, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right, ne_eq]
      exact ⟨fun h ↦ Fin.castSucc_lt_castSucc_iff.1 h.2,
        fun h ↦ ⟨(Fin.castSucc_lt_last i).ne, Fin.castSucc_lt_castSucc_iff.2 h⟩⟩
  rw [← Finset.mul_prod_erase (Finset.Ioi m.castSucc) g hmem, herase, Finset.prod_map]; rfl

/-- Recursive scaling relation for `iterWeightsLeft (r + 1) p` on `j.castSucc`. -/
theorem iterWeightsLeft_castSucc (r : ℕ) (p : Fin (r + 1) → Set.Ioo (0 : ℝ) 1) (j : Fin (r + 1)) :
    iterWeightsLeft (r + 1) p j.castSucc =
      (1 - (p (Fin.last r) : ℝ)) * iterWeightsLeft r (p ∘ Fin.castSucc) j := by
  induction j using Fin.cases with
  | zero =>
    change iterWeightsLeft (r + 1) p 0 =
      (1 - (p (Fin.last r) : ℝ)) * iterWeightsLeft r (p ∘ Fin.castSucc) 0
    rw [iterWeightsLeft_zero, iterWeightsLeft_zero, Fin.prod_univ_castSucc, mul_comm]; rfl
  | succ m =>
    change iterWeightsLeft (r + 1) p (m.castSucc).succ =
      (1 - (p (Fin.last r) : ℝ)) * iterWeightsLeft r (p ∘ Fin.castSucc) m.succ
    rw [iterWeightsLeft_succ, iterWeightsLeft_succ, prod_Ioi_castSucc]
    simp only [Function.comp_apply]; ring

/-- Every forward weight `iterWeightsLeft r p i` is strictly positive. -/
theorem iterWeightsLeft_pos (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (i : Fin (r + 1)) :
    0 < iterWeightsLeft r p i := by
  induction r with
  | zero => rw [iterWeightsLeft_zero_length]; exact zero_lt_one
  | succ r ih =>
    induction i using Fin.lastCases with
    | last => rw [iterWeightsLeft_last]; exact (p (Fin.last r)).2.1
    | cast j =>
      rw [iterWeightsLeft_castSucc]
      exact mul_pos (sub_pos.2 (p (Fin.last r)).2.2) (ih (p ∘ Fin.castSucc) j)

/-- Every forward weight `iterWeightsLeft r p i` is nonnegative. -/
theorem iterWeightsLeft_nonneg (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (i : Fin (r + 1)) :
    0 ≤ iterWeightsLeft r p i := (iterWeightsLeft_pos r p i).le

/-- The forward weights `iterWeightsLeft r p` sum to `1`. -/
@[simp] theorem sum_iterWeightsLeft_eq_one (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) :
    ∑ i : Fin (r + 1), iterWeightsLeft r p i = 1 := by
  induction r with
  | zero => rw [Fin.sum_univ_one, iterWeightsLeft_zero_length]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc, iterWeightsLeft_last]; simp_rw [iterWeightsLeft_castSucc]
    rw [← Finset.mul_sum, ih (p ∘ Fin.castSucc), mul_one, sub_add_cancel]

/-- In any real semimodule under `BarycentricAlgebra.ofModule`, `iterOp r p v` equals the linear
combination `∑ i, iterWeightsLeft r p i • v i`. -/
theorem iterOp_ofModule_eq_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (v : Fin (r + 1) → E) :
    @iterOp E (ofModule E) r p v = ∑ i : Fin (r + 1), iterWeightsLeft r p i • v i := by
  let _ := ofModule E
  induction r with
  | zero => rw [iterOp_zero, Fin.sum_univ_one, iterWeightsLeft_zero_length, one_smul]
  | succ r ih =>
    rw [iterOp_succ, ofModule_op, ih (p ∘ Fin.castSucc) (v ∘ Fin.castSucc), Finset.smul_sum]
    conv_rhs => rw [Fin.sum_univ_castSucc, iterWeightsLeft_last]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterWeightsLeft_castSucc, mul_smul]; rfl

/-- Backward parameters `pᵢ = w_{i+1} / ∑_{k=0}^{i+1} wₖ` in `(0, 1)` for a positive weight
family `w : Fin (r + 1) → ℝ`. Works uniformly for all `r : ℕ` (vacuously when `r = 0`). -/
noncomputable def iterParamsLeft {r : ℕ} (w : Fin (r + 1) → ℝ) (hw_pos : ∀ i, 0 < w i)
    (i : Fin r) : Set.Ioo (0 : ℝ) 1 :=
  ⟨w i.succ / ∑ k ∈ Finset.Iic i.succ, w k, by
    have hsub : ({0, i.succ} : Finset (Fin (r + 1))) ⊆ Finset.Iic i.succ := by
      intro k hk; rcases Finset.mem_insert.1 hk with rfl | hk'
      · exact Finset.mem_Iic.2 (Fin.zero_le _)
      · rw [Finset.mem_singleton.1 hk']; exact Finset.mem_Iic.2 le_rfl
    have hle : w 0 + w i.succ ≤ ∑ k ∈ Finset.Iic i.succ, w k := by
      rw [← Finset.sum_pair (Fin.succ_ne_zero i).symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hw_pos k).le
    have hden_pos : 0 < ∑ k ∈ Finset.Iic i.succ, w k :=
      lt_of_lt_of_le (add_pos (hw_pos 0) (hw_pos i.succ)) hle
    exact ⟨div_pos (hw_pos i.succ) hden_pos,
      (div_lt_one hden_pos).2 (lt_of_lt_of_le (lt_add_of_pos_left _ (hw_pos 0)) hle)⟩⟩

@[simp, norm_cast, grind =] theorem coe_iterParamsLeft {r : ℕ} (w : Fin (r + 1) → ℝ)
    (hw_pos : ∀ i, 0 < w i) (i : Fin r) :
    (iterParamsLeft w hw_pos i : ℝ) = w i.succ / ∑ k ∈ Finset.Iic i.succ, w k := by rfl

private lemma sum_Iic_castSucc {r : ℕ} (j : Fin (r + 1)) (g : Fin (r + 2) → ℝ) :
    ∑ k ∈ Finset.Iic j.castSucc, g k = ∑ k ∈ Finset.Iic j, g k.castSucc := by
  have hmap : Finset.Iic j.castSucc = (Finset.Iic j).map Fin.castSuccEmb := by
    ext k; induction k using Fin.lastCases with
    | last => simp [(Fin.castSucc_lt_last j).not_ge]
    | cast m =>
      simp only [Finset.mem_Iic, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
        exists_eq_right]
      exact Fin.castSucc_le_castSucc_iff
  rw [hmap, Finset.sum_map]; rfl

/-- Forward weights of backward parameters recover the original normalized positive weights. -/
theorem iterWeightsLeft_iterParamsLeft {r : ℕ} (w : Fin (r + 1) → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hw_sum : ∑ i, w i = 1) (i : Fin (r + 1)) :
    iterWeightsLeft r (iterParamsLeft w hw_pos) i = w i := by
  induction r with
  | zero =>
    fin_cases i; rw [iterWeightsLeft_zero_length]; simpa [Fin.sum_univ_one] using hw_sum.symm
  | succ r ih =>
    have hlast_eq : (iterParamsLeft w hw_pos (Fin.last r) : ℝ) = w (Fin.last (r + 1)) := by
      rw [coe_iterParamsLeft]
      change w (Fin.last (r + 1)) / ∑ k ∈ Finset.Iic (Fin.last (r + 1)), w k = _
      have hIic : Finset.Iic (Fin.last (r + 1)) = Finset.univ := by ext k; simp [Fin.le_last]
      rw [hIic, hw_sum, div_one]
    induction i using Fin.lastCases with
    | last => rw [iterWeightsLeft_last, hlast_eq]
    | cast j =>
      let s : ℝ := ∑ k : Fin (r + 1), w k.castSucc
      have hs_eq : s = 1 - w (Fin.last (r + 1)) :=
        eq_sub_of_add_eq (by simpa [s, Fin.sum_univ_castSucc] using hw_sum)
      have hs_pos : 0 < s := lt_of_lt_of_le (hw_pos 0)
        (Finset.single_le_sum (fun k _ ↦ (hw_pos k.castSucc).le)
          (Finset.mem_univ (0 : Fin (r + 1))))
      let w' : Fin (r + 1) → ℝ := fun k ↦ w k.castSucc / s
      have hw'_pos : ∀ k, 0 < w' k := fun k ↦ div_pos (hw_pos k.castSucc) hs_pos
      have hw'_sum : ∑ k : Fin (r + 1), w' k = 1 := by
        change ∑ k : Fin (r + 1), w k.castSucc / s = 1; rw [← Finset.sum_div, div_self hs_pos.ne']
      have hp_eq : (iterParamsLeft w hw_pos) ∘ Fin.castSucc = iterParamsLeft w' hw'_pos := by
        ext k; simp only [Function.comp_apply, coe_iterParamsLeft]
        change w (k.succ).castSucc / ∑ m ∈ Finset.Iic (k.succ).castSucc, w m =
          (w (k.succ).castSucc / s) / ∑ m ∈ Finset.Iic k.succ, w m.castSucc / s
        rw [sum_Iic_castSucc, ← Finset.sum_div, div_div_div_cancel_right₀ hs_pos.ne']
      rw [iterWeightsLeft_castSucc, hlast_eq, hp_eq, ih w' hw'_pos hw'_sum j]
      dsimp [w']; rw [← hs_eq, mul_div_cancel₀ _ hs_pos.ne']

/-- Backward parameters of forward weights recover the original parameter tuple. -/
theorem iterParamsLeft_iterWeightsLeft {r : ℕ} (p : Fin r → Set.Ioo (0 : ℝ) 1) (i : Fin r) :
    iterParamsLeft (iterWeightsLeft r p) (iterWeightsLeft_pos r p) i = p i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    induction i using Fin.lastCases with
    | last =>
      apply Subtype.ext; rw [coe_iterParamsLeft]
      change iterWeightsLeft (r + 1) p (Fin.last (r + 1)) /
          ∑ k ∈ Finset.Iic (Fin.last (r + 1)), iterWeightsLeft (r + 1) p k = (p (Fin.last r) : ℝ)
      have hIic : Finset.Iic (Fin.last (r + 1)) = Finset.univ := by ext k; simp [Fin.le_last]
      rw [hIic, sum_iterWeightsLeft_eq_one, div_one, iterWeightsLeft_last]
    | cast j =>
      apply Subtype.ext; rw [coe_iterParamsLeft]
      change iterWeightsLeft (r + 1) p (j.succ).castSucc /
          ∑ k ∈ Finset.Iic (j.succ).castSucc, iterWeightsLeft (r + 1) p k = (p j.castSucc : ℝ)
      rw [sum_Iic_castSucc]; simp_rw [iterWeightsLeft_castSucc]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ (sub_pos.2 (p (Fin.last r)).2.2).ne']
      exact congrArg Subtype.val (ih (p ∘ Fin.castSucc) j)

/-- In any real semimodule under `BarycentricAlgebra.ofModule`, `iterOp` applied with backward
parameters `iterParamsLeft w` reconstructs `∑ i, w i • v i`. -/
theorem iterOp_iterParamsLeft_ofModule {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {r : ℕ} (w : Fin (r + 1) → ℝ) (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (v : Fin (r + 1) → E) :
    @iterOp E (ofModule E) r (iterParamsLeft w hw_pos) v = ∑ i : Fin (r + 1), w i • v i := by
  rw [iterOp_ofModule_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterWeightsLeft_iterParamsLeft w hw_pos hw_sum i]

end BarycentricAlgebra

namespace BarycentricHom

/-- Every barycentric homomorphism commutes with the left-nested iterated operation `iterOp`. -/
@[simp, grind =] theorem map_iterOp {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (f : BarycentricHom A B) (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (v : Fin (r + 1) → A) :
    f (BarycentricAlgebra.iterOp r p v) = BarycentricAlgebra.iterOp r p (f ∘ v) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [BarycentricAlgebra.iterOp_succ, map_op, ih]; rfl

end BarycentricHom

private lemma exists_pos_fin_weights {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    ∃ (r : ℕ) (e : Fin (r + 1) ≃ {i // i ∈ s.filter (fun j ↦ w j ≠ 0)}),
      (∀ k, 0 < w (e k).1) ∧ (∑ k, w (e k).1 = 1) := by
  classical
  let t : Finset ι := s.filter (fun j ↦ w j ≠ 0)
  have ht_ne : t.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hzero : ∀ i ∈ s, w i = 0 := fun i hi ↦ by_contra fun hne ↦ by
      have him : i ∈ t := Finset.mem_filter.2 ⟨hi, hne⟩
      rw [h] at him; exact Finset.notMem_empty i him
    linarith [hw_sum, Finset.sum_eq_zero hzero]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero ht_ne.card_pos.ne'
  let e : Fin (r + 1) ≃ t := (t.equivFinOfCardEq hr).symm
  refine ⟨r, e, fun k ↦ (hw_nonneg _ (Finset.mem_filter.1 (e k).2).1).lt_of_ne'
    (Finset.mem_filter.1 (e k).2).2, ?_⟩
  change ∑ k : Fin (r + 1), w (e k).1 = 1
  rw [Equiv.sum_comp e fun x : t ↦ w x.1, Finset.sum_coe_sort t w, ← hw_sum]
  refine Finset.sum_subset (Finset.filter_subset (fun j ↦ w j ≠ 0) s) fun i hi hni ↦ ?_
  by_contra hne; exact hni (Finset.mem_filter.2 ⟨hi, hne⟩)

private lemma sum_smul_eq_fin_filter {ι M : Type*} [AddCommMonoid M] [Module ℝ M]
    (s : Finset ι) (w : ι → ℝ) {r : ℕ}
    (e : Fin (r + 1) ≃ {i // i ∈ s.filter (fun j ↦ w j ≠ 0)}) (g : ι → M) :
    ∑ i ∈ s, w i • g i = ∑ k : Fin (r + 1), w (e k).1 • g (e k).1 := by
  classical
  have h1 : ∑ i ∈ s, w i • g i = ∑ i ∈ s.filter (fun j ↦ w j ≠ 0), w i • g i := by
    refine (Finset.sum_subset (Finset.filter_subset (fun j ↦ w j ≠ 0) s) fun i hi hni ↦ ?_).symm
    have hwi : w i = 0 := by_contra fun hne ↦ hni (Finset.mem_filter.2 ⟨hi, hne⟩)
    rw [hwi, zero_smul]
  rw [h1, ← Finset.sum_coe_sort (s.filter (fun j ↦ w j ≠ 0)) (fun i ↦ w i • g i)]
  exact (Equiv.sum_comp e fun x ↦ w x.1 • g x.1).symm

namespace BarycentricSubalgebra

/-- Every barycentric subalgebra is closed under `BarycentricAlgebra.iterOp`. -/
theorem iterOp_mem {A : Type*} [BarycentricAlgebra A] (S : BarycentricSubalgebra A)
    (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) {v : Fin (r + 1) → A} (hv : ∀ i, v i ∈ S) :
    BarycentricAlgebra.iterOp r p v ∈ S := by
  induction r with
  | zero => exact hv 0
  | succ r ih =>
    exact S.op_mem _ (ih (p ∘ Fin.castSucc) fun i ↦ hv i.castSucc) (hv (Fin.last (r + 1)))

@[simp, norm_cast, grind =] theorem coe_iterOp {A : Type*} [BarycentricAlgebra A]
    (S : BarycentricSubalgebra A) (r : ℕ) (p : Fin r → Set.Ioo (0 : ℝ) 1) (v : Fin (r + 1) → S) :
    ((BarycentricAlgebra.iterOp r p v : S) : A) =
      BarycentricAlgebra.iterOp r p (fun i ↦ (v i : A)) := by
  have hcomp : (⇑S.subtypeHom ∘ v) = fun i ↦ (v i : A) :=
    funext fun i ↦ S.subtypeHom_apply (v i)
  simpa only [BarycentricSubalgebra.subtypeHom_apply, hcomp] using S.subtypeHom.map_iterOp r p v

section ModuleConvexComb
attribute [local instance] BarycentricAlgebra.ofModule

/-- Every barycentric subalgebra of a real semimodule under `BarycentricAlgebra.ofModule` is
closed under finite convex combinations. -/
theorem sum_smul_mem {E ι : Type*} [AddCommMonoid E] [Module ℝ E] (S : BarycentricSubalgebra E)
    (s : Finset ι) (w : ι → ℝ) (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    {v : ι → E} (hv : ∀ i ∈ s, v i ∈ S) : (∑ i ∈ s, w i • v i) ∈ S := by
  classical
  obtain ⟨r, e, hw'_pos, hw'_sum⟩ := exists_pos_fin_weights s w hw_nonneg hw_sum
  rw [sum_smul_eq_fin_filter s w e v, ← BarycentricAlgebra.iterOp_iterParamsLeft_ofModule
    (fun k ↦ w (e k).1) hw'_pos hw'_sum (fun k ↦ v (e k).1)]
  exact S.iterOp_mem r _ fun k ↦ hv (e k).1 (Finset.filter_subset (fun j ↦ w j ≠ 0) s (e k).2)

end ModuleConvexComb

end BarycentricSubalgebra

namespace BarycentricHom

section ModuleConvexComb
attribute [local instance] BarycentricAlgebra.ofModule

/-- A barycentric homomorphism from a barycentric subalgebra `S` of a real semimodule `E` into a
real semimodule `F` (under `BarycentricAlgebra.ofModule`) preserves all finite convex combinations
of elements of `S`. -/
theorem map_convex_combination_module {E F ι : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    {S : BarycentricSubalgebra E} (f : BarycentricHom S F)
    (s : Finset ι) (w : ι → ℝ) (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (v : ι → S) :
    f ⟨∑ i ∈ s, w i • (v i : E), S.sum_smul_mem s w hw_nonneg hw_sum fun i _ ↦ (v i).2⟩ =
      ∑ i ∈ s, w i • f (v i) := by
  classical
  obtain ⟨r, e, hw'_pos, hw'_sum⟩ := exists_pos_fin_weights s w hw_nonneg hw_sum
  let w' : Fin (r + 1) → ℝ := fun k ↦ w (e k).1
  let u : Fin (r + 1) → S := fun k ↦ v (e k).1
  let p : Fin r → Set.Ioo (0 : ℝ) 1 := BarycentricAlgebra.iterParamsLeft w' hw'_pos
  have hiter_sub : (⟨∑ i ∈ s, w i • (v i : E),
      S.sum_smul_mem s w hw_nonneg hw_sum fun i _ ↦ (v i).2⟩ : S) =
      BarycentricAlgebra.iterOp r p u := by
    apply Subtype.ext; change ∑ i ∈ s, w i • (v i : E) = _
    rw [BarycentricSubalgebra.coe_iterOp, sum_smul_eq_fin_filter s w e (fun i ↦ (v i : E))]
    exact (BarycentricAlgebra.iterOp_iterParamsLeft_ofModule w' hw'_pos hw'_sum _).symm
  rw [hiter_sub, f.map_iterOp, BarycentricAlgebra.iterOp_iterParamsLeft_ofModule w' hw'_pos hw'_sum]
  exact (sum_smul_eq_fin_filter s w e (fun i ↦ f (v i))).symm

/-- A barycentric homomorphism between real semimodules (under `BarycentricAlgebra.ofModule`)
preserves every finite convex combination `∑ i ∈ s, w i • v i`. -/
theorem map_convex_combination_ofModule {E F ι : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (f : BarycentricHom E F) (s : Finset ι) (w : ι → ℝ)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (v : ι → E) :
    f (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i • f (v i) := by
  let g : BarycentricHom (⊤ : BarycentricSubalgebra E) F :=
    f.comp (BarycentricSubalgebra.subtypeHom (⊤ : BarycentricSubalgebra E))
  simpa [g] using g.map_convex_combination_module s w hw_nonneg hw_sum fun i ↦ ⟨v i, trivial⟩

/-- A barycentric homomorphism between real semimodules (under `BarycentricAlgebra.ofModule`)
preserves every finite `Fintype`-indexed convex combination `∑ i, w i • v i`. -/
theorem map_sum_smul_ofModule {E F ι : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (f : BarycentricHom E F) (w : ι → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (v : ι → E) :
    f (∑ i : ι, w i • v i) = ∑ i : ι, w i • f (v i) :=
  map_convex_combination_ofModule f Finset.univ w (fun i _ ↦ hw_nonneg i) hw_sum v

end ModuleConvexComb

end BarycentricHom

/-! ### 3. Barycentric Algebras to Convex Spaces (Eilenberg--Moore Equivalence) -/

namespace BarycentricAlgebra

open _root_.Convexity

private lemma weights_restrict_apply {X : Type*} (w : StdSimplex ℝ X) (s : Set X)
    (hs : ∃ x ∈ s, w.weights x ≠ 0) [DecidablePred (· ∈ s)] (y : X) :
    (w.restrict s hs).weights y =
      if y ∈ s then w.weights y / (w.weights.filter (· ∈ s)).sum (fun _ k ↦ k) else 0 := by
  rw [StdSimplex.weights_restrict]; simp [Finsupp.filter_apply, div_eq_inv_mul]

private lemma weights_restrict_compl_singleton {X : Type*} (w : StdSimplex ℝ X) {x y : X}
    (hs' : ∃ z ∉ ({x} : Set X), w.weights z ≠ 0) (hy : y ≠ x) :
    (w.restrict ({x} : Set X)ᶜ hs').weights y = w.weights y / (1 - w.weights x) := by
  classical
  rw [weights_restrict_apply,
    ite_eq_left_iff.2 (fun h ↦ absurd (show y ∈ ({x} : Set X)ᶜ from hy) h)]
  congr 1
  rw [show w.weights.filter (· ∈ ({x} : Set X)ᶜ) = w.weights.filter (· ∉ ({x} : Set X)) from
    by ext z; by_cases hz : z = x <;> simp [hz]]
  convert filter_compl_singleton_sum w x

private lemma restrict_compl_singleton_card_lt {X : Type*} (w : StdSimplex ℝ X) {x : X}
    (hx : w.weights x ≠ 0) (hs' : ∃ z ∉ ({x} : Set X), w.weights z ≠ 0) :
    (w.restrict ({x} : Set X)ᶜ hs').weights.support.card < w.weights.support.card := by
  classical
  rw [StdSimplex.support_weights_restrict, show w.weights.support.filter (· ∈ ({x} : Set X)ᶜ) =
    w.weights.support.erase x by ext z; simp [Finset.mem_erase, and_comm]]
  exact Finset.card_erase_lt_of_mem (Finsupp.mem_support_iff.2 hx)

private lemma restrict_compl_gt_one {X : Type*} (w : StdSimplex ℝ X) {x : X}
    (hx : x ∈ w.weights.support) (hcard : 3 ≤ w.weights.support.card)
    (hs' : ∃ z ∉ ({x} : Set X), w.weights z ≠ 0) :
    1 < (w.restrict ({x} : Set X)ᶜ hs').weights.support.card := by
  classical
  rw [StdSimplex.support_weights_restrict, show w.weights.support.filter (· ∈ ({x} : Set X)ᶜ) =
    w.weights.support.erase x by ext u; simp [Finset.mem_erase, and_comm],
    Finset.card_erase_of_mem hx]; omega

private lemma restrict_compl_swap {X : Type*} (w : StdSimplex ℝ X) {x y : X} (hyx : y ≠ x)
    (hx' : ∃ z ∉ ({x} : Set X), w.weights z ≠ 0) (hy' : ∃ z ∉ ({y} : Set X), w.weights z ≠ 0)
    (hxy' : ∃ z ∉ ({y} : Set X), (w.restrict ({x} : Set X)ᶜ hx').weights z ≠ 0)
    (hyx' : ∃ z ∉ ({x} : Set X), (w.restrict ({y} : Set X)ᶜ hy').weights z ≠ 0)
    (h1x : 1 - w.weights x ≠ 0) (h1y : 1 - w.weights y ≠ 0) :
    (w.restrict ({x} : Set X)ᶜ hx').restrict ({y} : Set X)ᶜ hxy' =
      (w.restrict ({y} : Set X)ᶜ hy').restrict ({x} : Set X)ᶜ hyx' := by
  classical
  ext z
  by_cases hzx : z = x
  · subst hzx; rw [weights_restrict_apply, weights_restrict_apply]
    simp [weights_restrict_apply, hyx.symm]
  · by_cases hzy : z = y
    · subst hzy; rw [weights_restrict_apply, weights_restrict_apply]
      simp [weights_restrict_apply, hyx]
    · rw [weights_restrict_compl_singleton _ hxy' hzy, weights_restrict_compl_singleton _ hyx' hzx,
        weights_restrict_compl_singleton w hx' hzx, weights_restrict_compl_singleton w hy' hzy,
        weights_restrict_compl_singleton w hx' hyx, weights_restrict_compl_singleton w hy' hyx.symm]
      have hL : 1 - w.weights y / (1 - w.weights x) =
          (1 - w.weights x - w.weights y) / (1 - w.weights x) := by
        rw [eq_comm, div_eq_iff h1x, sub_mul, one_mul, div_mul_cancel₀ _ h1x]
      have hR : 1 - w.weights x / (1 - w.weights y) =
          (1 - w.weights x - w.weights y) / (1 - w.weights y) := by
        rw [eq_comm, div_eq_iff h1y, sub_mul, one_mul, div_mul_cancel₀ _ h1y]; ring
      rw [hL, hR, div_div_div_cancel_right₀ h1x, div_div_div_cancel_right₀ h1y]

private lemma op_swap_extract {A : Type*} [BarycentricAlgebra A]
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1) (x y z : A) :
    op ⟨1 - a, by linarith, by linarith⟩ x
        (op ⟨c / (1 - a), div_pos hc (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
          y z) =
      op ⟨a + b, by linarith, by linarith⟩ z
        (op ⟨b / (a + b), div_pos hb (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
          x y) := by
  let p₁ : Set.Ioo (0 : ℝ) 1 := ⟨1 - a, by linarith, by linarith⟩
  let p₂ : Set.Ioo (0 : ℝ) 1 :=
    ⟨c / (1 - a), div_pos hc (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  let q₁ : Set.Ioo (0 : ℝ) 1 := ⟨a + b, by linarith, by linarith⟩
  let q₂ : Set.Ioo (0 : ℝ) 1 :=
    ⟨b / (a + b), div_pos hb (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have h1a : 1 - a ≠ 0 := by linarith
  have hab : a + b ≠ 0 := by linarith
  have hdual : dualMul (compl p₁) (compl p₂) = q₁ := by
    apply Subtype.ext; simp only [coe_dualMul, coe_compl]; dsimp [p₁, p₂, q₁]
    have hc_eq : 1 - c / (1 - a) = b / (1 - a) := by
      rw [eq_comm, div_eq_iff h1a, sub_mul, one_mul, div_mul_cancel₀ _ h1a]; linarith
    rw [sub_sub_cancel, hc_eq]
    calc a + b / (1 - a) - a * (b / (1 - a)) = a + (b / (1 - a)) * (1 - a) := by ring
      _ = a + b := by rw [div_mul_cancel₀ _ h1a]
  have hdiv : compl (divDualMul (compl p₁) (compl p₂)) = q₂ := by
    apply Subtype.ext
    have hden : (dualMul (compl p₂) (compl p₁) : ℝ) = a + b := by rw [dualMul_comm, hdual]
    rw [coe_compl, coe_divDualMul_eq, hden, coe_compl]; dsimp [p₁, q₂]
    rw [sub_sub_cancel, eq_comm, div_eq_iff hab, sub_mul, one_mul, div_mul_cancel₀ _ hab]; ring
  calc op p₁ x (op p₂ y z) = op (compl p₁) (op p₂ y z) x := op_symm p₁ x (op p₂ y z)
    _ = op (compl p₁) (op (compl p₂) z y) x := by rw [op_symm p₂ y z]
    _ = op (dualMul (compl p₁) (compl p₂)) z
          (op (divDualMul (compl p₁) (compl p₂)) y x) := op_assoc (compl p₁) (compl p₂) z y x
    _ = op q₁ z (op q₂ x y) := by rw [hdual, op_symm _ y x, hdiv]

/-- Canonical finite convex combination `StdSimplex ℝ A → A` in a real barycentric algebra `A`,
defined by strong induction on `w.weights.support.card`. -/
noncomputable def simplexComb {A : Type*} [BarycentricAlgebra A] (w : StdSimplex ℝ A) : A :=
  let _ := Classical.propDecidable
  if h1 : w.weights.support.card ≤ 1 then w.support_weights_nonempty.choose
  else
    let x := w.support_weights_nonempty.choose
    have hx_mem : x ∈ w.weights.support := w.support_weights_nonempty.choose_spec
    have hx : w.weights x ≠ 0 := Finsupp.mem_support_iff.1 hx_mem
    have hex : ∃ y ∈ w.weights.support, y ≠ x := Finset.exists_mem_ne (Nat.lt_of_not_le h1) x
    let y := hex.choose; have hy_mem := hex.choose_spec.1; have hyx := hex.choose_spec.2
    have hy : w.weights y ≠ 0 := Finsupp.mem_support_iff.1 hy_mem
    have hs' : ∃ z ∉ ({x} : Set A), w.weights z ≠ 0 := ⟨y, hyx, hy⟩
    have hsum : w.weights x + w.weights y ≤ 1 := by
      rw [← Finset.sum_pair hyx.symm, ← w.total, Finsupp.sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ w.weights_nonneg _
      intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact hx_mem
      · exact Finset.mem_singleton.1 hz' ▸ hy_mem
    have hp_mem : 1 - w.weights x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [(w.weights_nonneg y).lt_of_ne' hy, hsum],
        sub_lt_self 1 ((w.weights_nonneg x).lt_of_ne' hx)⟩
    op ⟨1 - w.weights x, hp_mem⟩ x (simplexComb (w.restrict ({x} : Set A)ᶜ hs'))
termination_by w.weights.support.card
decreasing_by exact restrict_compl_singleton_card_lt w hx _

private lemma simplexComb_single {A : Type*} [BarycentricAlgebra A] (x : A) :
    simplexComb (StdSimplex.single x) = x := by
  classical
  rw [simplexComb]; split_ifs with h1
  · simpa using (StdSimplex.single (R := ℝ) x).support_weights_nonempty.choose_spec
  · exfalso; apply h1; simp

private lemma simplexComb_extract_strong {A : Type*} [BarycentricAlgebra A] :
    ∀ (n : ℕ) (w : StdSimplex ℝ A), w.weights.support.card ≤ n →
      ∀ (y : A), w.weights y ≠ 0 → (∃ z ∉ ({y} : Set A), w.weights z ≠ 0) →
        1 - w.weights y ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ (hy' : ∃ z ∉ ({y} : Set A), w.weights z ≠ 0)
          (hp : 1 - w.weights y ∈ Set.Ioo (0 : ℝ) 1),
          simplexComb w = op ⟨1 - w.weights y, hp⟩ y
            (simplexComb (w.restrict ({y} : Set A)ᶜ hy')) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hle y hy _ _ hy' hp
    have hy'_save : ∃ z ∉ ({y} : Set A), w.weights z ≠ 0 := hy'
    obtain ⟨z, hzy, hz⟩ := hy'
    have hcard_gt1 : 1 < w.weights.support.card :=
      Finset.one_lt_card.2 ⟨y, Finsupp.mem_support_iff.2 hy,
        z, Finsupp.mem_support_iff.2 hz, fun h ↦ hzy h.symm⟩
    have hn1 : ¬ (w.weights.support.card ≤ 1) := not_le.2 hcard_gt1
    rw [simplexComb, dite_eq_right hn1]
    let x₀ := w.support_weights_nonempty.choose
    have hx₀_mem : x₀ ∈ w.weights.support := w.support_weights_nonempty.choose_spec
    have hx₀ : w.weights x₀ ≠ 0 := Finsupp.mem_support_iff.1 hx₀_mem
    have hex₀ : ∃ u ∈ w.weights.support, u ≠ x₀ := Finset.exists_mem_ne hcard_gt1 x₀
    have hs' : ∃ u ∉ ({x₀} : Set A), w.weights u ≠ 0 :=
      ⟨hex₀.choose, hex₀.choose_spec.2, Finsupp.mem_support_iff.1 hex₀.choose_spec.1⟩
    by_cases hyx₀ : y = x₀
    · subst hyx₀; rfl
    · let w₀ := w.restrict ({x₀} : Set A)ᶜ hs'
      let w₁ := w.restrict ({y} : Set A)ᶜ hy'_save
      have hw₀_card := restrict_compl_singleton_card_lt w hx₀ hs'
      have hw₁_card := restrict_compl_singleton_card_lt w hy hy'_save
      by_cases hcard2 : w.weights.support.card = 2
      · obtain ⟨u, v, _, hsupp⟩ := Finset.card_eq_two.1 hcard2
        have hx₀_uv : x₀ = u ∨ x₀ = v := by simpa [hsupp] using hx₀_mem
        have hy_uv : y = u ∨ y = v := by simpa [hsupp] using Finsupp.mem_support_iff.2 hy
        have hsupp_eq : w.weights.support = {x₀, y} := by
          rw [hsupp]; rcases hx₀_uv with rfl | rfl <;> rcases hy_uv with rfl | rfl
          · exact (hyx₀ rfl).elim
          · rfl
          · exact Finset.pair_comm _ _
          · exact (hyx₀ rfl).elim
        have hsum2 : w.weights x₀ + w.weights y = 1 := by
          have := w.total
          rw [Finsupp.sum, hsupp_eq, Finset.sum_pair (Ne.symm hyx₀)] at this; exact this
        have hw₀_single : w₀ = StdSimplex.single y := by
          rw [← StdSimplex.support_weights_eq_singleton, StdSimplex.support_weights_restrict,
            hsupp_eq]
          ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_compl_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨Or.inr h, h ▸ hyx₀⟩⟩
        have hw₁_single : w₁ = StdSimplex.single x₀ := by
          rw [← StdSimplex.support_weights_eq_singleton, StdSimplex.support_weights_restrict,
            hsupp_eq]
          ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Set.mem_compl_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_right hne, fun h ↦ ⟨Or.inl h, h ▸ Ne.symm hyx₀⟩⟩
        change op _ x₀ (simplexComb w₀) = op ⟨1 - w.weights y, hp⟩ y (simplexComb w₁)
        rw [hw₀_single, simplexComb_single, hw₁_single, simplexComb_single, op_symm]
        congr 1; exact Subtype.ext (by simp only [coe_compl]; linarith)
      · have hge3 : 3 ≤ w.weights.support.card := by omega
        have hw₀_gt1 := restrict_compl_gt_one w hx₀_mem hge3 hs'
        have hw₁_gt1 := restrict_compl_gt_one w (Finsupp.mem_support_iff.2 hy) hge3 hy'_save
        have h1x₀ := one_sub_weight_mem_Ioo w hx₀ hyx₀ hy
        have hy_w₀ : w₀.weights y ≠ 0 := by
          rw [weights_restrict_compl_singleton w hs' hyx₀]; exact div_ne_zero hy h1x₀.1.ne'
        have hx₀_w₁ : w₁.weights x₀ ≠ 0 := by
          rw [weights_restrict_compl_singleton w hy'_save (Ne.symm hyx₀)]
          exact div_ne_zero hx₀ hp.1.ne'
        have hy'_w₀ : ∃ u ∉ ({y} : Set A), w₀.weights u ≠ 0 := by
          obtain ⟨u, hu_mem, huy⟩ := Finset.exists_mem_ne hw₀_gt1 y
          exact ⟨u, huy, Finsupp.mem_support_iff.1 hu_mem⟩
        have hx₀'_w₁ : ∃ u ∉ ({x₀} : Set A), w₁.weights u ≠ 0 := by
          obtain ⟨u, hu_mem, hux₀⟩ := Finset.exists_mem_ne hw₁_gt1 x₀
          exact ⟨u, hux₀, Finsupp.mem_support_iff.1 hu_mem⟩
        have hy'_w₀_ex := hy'_w₀
        obtain ⟨u, huy, hu_w₀⟩ := hy'_w₀_ex
        have hu_mem_w : u ∈ w.weights.support ∧ u ≠ x₀ := by
          have := Finsupp.mem_support_iff.2 hu_w₀
          rw [StdSimplex.support_weights_restrict] at this; simpa using this
        have hpw₀ := one_sub_weight_mem_Ioo w₀ hy_w₀ huy hu_w₀
        have hpw₁ : 1 - w₁.weights x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
          obtain ⟨v, hv_ne, hv⟩ := hx₀'_w₁; exact one_sub_weight_mem_Ioo w₁ hx₀_w₁ hv_ne hv
        have ih₀ := ih w₀.weights.support.card (lt_of_lt_of_le hw₀_card hle)
          w₀ le_rfl y hy_w₀ hy'_w₀ hpw₀ hy'_w₀ hpw₀
        have ih₁ := ih w₁.weights.support.card (lt_of_lt_of_le hw₁_card hle)
          w₁ le_rfl x₀ hx₀_w₁ hx₀'_w₁ hpw₁ hx₀'_w₁ hpw₁
        let a := w.weights x₀; let b := w.weights y; let c := 1 - a - b
        have ha : 0 < a := (w.nonneg x₀).lt_of_ne' hx₀
        have hb : 0 < b := (w.nonneg y).lt_of_ne' hy
        have hc : 0 < c := by
          have hsub3 : ({x₀, y, u} : Finset A) ⊆ w.weights.support := by
            intro v hv; rcases Finset.mem_insert.1 hv with rfl | hv'
            · exact hx₀_mem
            · rcases Finset.mem_insert.1 hv' with rfl | hv''
              · exact Finsupp.mem_support_iff.2 hy
              · exact Finset.mem_singleton.1 hv'' ▸ hu_mem_w.1
          have hsum3 : ∑ v ∈ ({x₀, y, u} : Finset A), w.weights v ≤ 1 := by
            rw [← w.total, Finsupp.sum]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun v _ _ ↦ w.nonneg v
          have hu_ne_xy : x₀ ∉ ({y, u} : Finset A) := by simp [Ne.symm hyx₀, hu_mem_w.2.symm]
          rw [Finset.sum_insert hu_ne_xy, Finset.sum_pair (Ne.symm huy)] at hsum3
          have hu_pos : 0 < w.weights u :=
            (w.nonneg u).lt_of_ne' (Finsupp.mem_support_iff.1 hu_mem_w.1)
          dsimp [c]; linarith
        have hrest_eq : w₀.restrict ({y} : Set A)ᶜ hy'_w₀ =
            w₁.restrict ({x₀} : Set A)ᶜ hx₀'_w₁ :=
          restrict_compl_swap w hyx₀ hs' hy'_save hy'_w₀ hx₀'_w₁ h1x₀.1.ne' hp.1.ne'
        have hw₀_val : 1 - w₀.weights y = c / (1 - a) := by
          rw [weights_restrict_compl_singleton w hs' hyx₀, eq_comm, div_eq_iff h1x₀.1.ne',
            sub_mul, one_mul, div_mul_cancel₀ _ h1x₀.1.ne']
        have hw₁_val : 1 - w₁.weights x₀ = c / (1 - b) := by
          rw [weights_restrict_compl_singleton w hy'_save (Ne.symm hyx₀), eq_comm,
            div_eq_iff hp.1.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp.1.ne']
          change c = 1 - b - a; change 1 - a - b = 1 - b - a; ring
        let Z := simplexComb (w₀.restrict ({y} : Set A)ᶜ hy'_w₀)
        have hLHS : simplexComb w₀ = op ⟨c / (1 - a), by rw [← hw₀_val]; exact hpw₀⟩ y Z := by
          rw [ih₀]; congr 1; exact Subtype.ext hw₀_val
        have hRHS : simplexComb w₁ = op ⟨c / (1 - b), by rw [← hw₁_val]; exact hpw₁⟩ x₀ Z := by
          rw [ih₁, ← hrest_eq]; congr 1; exact Subtype.ext hw₁_val
        change op _ x₀ (simplexComb w₀) = op ⟨1 - b, hp⟩ y (simplexComb w₁)
        rw [hLHS, hRHS]
        let p_ab : Set.Ioo (0 : ℝ) 1 :=
          ⟨a / (b + a), div_pos ha (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
        let p_ba : Set.Ioo (0 : ℝ) 1 :=
          ⟨b / (a + b), div_pos hb (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
        have hcompl : compl p_ba = p_ab := by
          apply Subtype.ext; rw [coe_compl]; dsimp [p_ba, p_ab]
          have hab' : a + b ≠ 0 := by linarith
          rw [show b + a = a + b by ring, eq_comm, div_eq_iff hab', sub_mul, one_mul,
            div_mul_cancel₀ _ hab']; ring
        have hswap1 := op_swap_extract ha hb hc (by dsimp [c]; ring) x₀ y Z
        have hswap2 := op_swap_extract hb ha hc (by dsimp [c]; ring) y x₀ Z
        have hmid : op ⟨a + b, by linarith, by linarith⟩ Z (op p_ba x₀ y) =
            op ⟨b + a, by linarith, by linarith⟩ Z (op p_ab y x₀) := by
          rw [op_symm p_ba x₀ y, hcompl]; congr 1; exact Subtype.ext (by ring)
        exact hswap1.trans (hmid.trans hswap2.symm)

private lemma simplexComb_extract {A : Type*} [BarycentricAlgebra A]
    (w : StdSimplex ℝ A) (y : A) (hy : w.weights y ≠ 0)
    (hy' : ∃ z ∉ ({y} : Set A), w.weights z ≠ 0)
    (hp : 1 - w.weights y ∈ Set.Ioo (0 : ℝ) 1) :
    simplexComb w = op ⟨1 - w.weights y, hp⟩ y
      (simplexComb (w.restrict ({y} : Set A)ᶜ hy')) :=
  simplexComb_extract_strong w.weights.support.card w le_rfl y hy hy' hp hy' hp

private lemma simplexComb_convexCombPair_single {A : Type*} [BarycentricAlgebra A]
    (p : Set.Ioo (0 : ℝ) 1) (μ : StdSimplex ℝ A) (b : A) :
    simplexComb (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
        (sub_add_cancel 1 (p : ℝ)) μ (StdSimplex.single b)) = op p (simplexComb μ) b := by
  classical
  let ρ := convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
    (sub_add_cancel 1 (p : ℝ)) μ (StdSimplex.single b)
  by_cases hμ : μ = StdSimplex.single b
  · subst hμ
    have hρ : ρ = StdSimplex.single b := convexCombPair_same _ _ _
    rw [show simplexComb ρ = simplexComb (StdSimplex.single b) from congrArg simplexComb hρ,
      simplexComb_single, op_self]
  · have hex : ∃ a ≠ b, μ.weights a ≠ 0 := by
      by_contra h; push Not at h; apply hμ
      rw [← StdSimplex.support_weights_eq_singleton]; ext z
      simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
      refine ⟨fun hz ↦ by_contra fun hzb ↦ hz (h z hzb), fun hzb ↦ by_contra fun hb0 ↦ ?_⟩
      obtain ⟨a, ha⟩ := μ.support_weights_nonempty
      exact Finsupp.mem_support_iff.1 ha
        (h a fun h_eq ↦ hb0 (hzb ▸ h_eq ▸ Finsupp.mem_support_iff.1 ha))
    obtain ⟨a, hab, ha⟩ := hex
    have hρ_b_val : ρ.weights b = (1 - (p : ℝ)) * μ.weights b + (p : ℝ) := by simp [ρ]
    have hρ_b_pos : 0 < ρ.weights b := by
      rw [hρ_b_val]; nlinarith [μ.weights_nonneg b, p.2.1, p.2.2]
    have hρ_a_ne : ρ.weights a ≠ 0 := by
      have hρ_a_val : ρ.weights a = (1 - (p : ℝ)) * μ.weights a := by simp [ρ, hab]
      rw [hρ_a_val]; exact mul_ne_zero (sub_pos.2 p.2.2).ne' ha
    have hρ_compl : ∃ z ∉ ({b} : Set A), ρ.weights z ≠ 0 := ⟨a, hab, hρ_a_ne⟩
    have hpρ : 1 - ρ.weights b ∈ Set.Ioo (0 : ℝ) 1 :=
      one_sub_weight_mem_Ioo ρ hρ_b_pos.ne' hab hρ_a_ne
    have hρ_ex := simplexComb_extract ρ b hρ_b_pos.ne' hρ_compl hpρ
    by_cases hμb : μ.weights b = 0
    · have hρ_b_eq : ρ.weights b = (p : ℝ) := by rw [hρ_b_val, hμb, mul_zero, zero_add]
      have hρ_rest : ρ.restrict ({b} : Set A)ᶜ hρ_compl = μ := by
        ext z; by_cases hzb : z = b
        · subst hzb; rw [weights_restrict_apply]; simp [hμb]
        · rw [weights_restrict_compl_singleton ρ hρ_compl hzb, hρ_b_eq]
          simp only [ρ, StdSimplex.weights_convexCombPair, StdSimplex.weights_single,
            Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finsupp.single_eq_of_ne hzb, mul_zero, add_zero,
            mul_div_cancel_left₀ _ (sub_pos.2 p.2.2).ne']
      rw [show simplexComb _ = _ from hρ_ex, hρ_rest, op_symm]
      congr 1; exact Subtype.ext (by simp [hρ_b_eq])
    · have hμb_pos : 0 < μ.weights b := (μ.nonneg b).lt_of_ne' hμb
      have hμ_compl : ∃ z ∉ ({b} : Set A), μ.weights z ≠ 0 := ⟨a, hab, ha⟩
      have hq_mem := one_sub_weight_mem_Ioo μ hμb hab ha
      let q : Set.Ioo (0 : ℝ) 1 := ⟨μ.weights b, hμb_pos, sub_pos.1 hq_mem.1⟩
      have hμ_ex : simplexComb μ =
          op q (simplexComb (μ.restrict ({b} : Set A)ᶜ hμ_compl)) b := by
        rw [simplexComb_extract μ b hμb hμ_compl hq_mem, op_symm]
        congr 1; exact Subtype.ext (by simp [q])
      have hrest_eq : ρ.restrict ({b} : Set A)ᶜ hρ_compl = μ.restrict ({b} : Set A)ᶜ hμ_compl := by
        ext z; by_cases hzb : z = b
        · subst hzb; rw [weights_restrict_apply, weights_restrict_apply]; simp
        · rw [weights_restrict_compl_singleton ρ hρ_compl hzb,
            weights_restrict_compl_singleton μ hμ_compl hzb, hρ_b_val]
          simp only [ρ, StdSimplex.weights_convexCombPair, StdSimplex.weights_single,
            Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finsupp.single_eq_of_ne hzb, mul_zero, add_zero,
            show 1 - ((1 - (p : ℝ)) * μ.weights b + (p : ℝ)) = (1 - (p : ℝ)) * (1 - μ.weights b)
              by ring,
            mul_div_mul_left _ _ (sub_pos.2 p.2.2).ne']
      have hc_eq : compl ⟨1 - ρ.weights b, hpρ⟩ = dualMul p q := by
        apply Subtype.ext; rw [coe_compl, coe_dualMul]; dsimp; rw [hρ_b_val]
        change 1 - (1 - ((1 - (p : ℝ)) * μ.weights b + (p : ℝ))) =
          (p : ℝ) + μ.weights b - (p : ℝ) * μ.weights b; ring
      rw [show simplexComb _ = _ from hρ_ex, hrest_eq, hμ_ex, op_symm, hc_eq,
        ← op_op_right p q (simplexComb (μ.restrict ({b} : Set A)ᶜ hμ_compl)) b]

private lemma simplexComb_convexCombPair_strong {A : Type*} [BarycentricAlgebra A] :
    ∀ (n : ℕ) (ν : StdSimplex ℝ A), ν.weights.support.card ≤ n →
      ∀ (p : Set.Ioo (0 : ℝ) 1) (μ : StdSimplex ℝ A),
        simplexComb (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
            (sub_add_cancel 1 (p : ℝ)) μ ν) = op p (simplexComb μ) (simplexComb ν) := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ν hle p μ
    by_cases h1 : ν.weights.support.card ≤ 1
    · obtain ⟨b, hb⟩ : ∃ b, ν = StdSimplex.single b := by
        simp_rw [← StdSimplex.support_weights_eq_singleton]
        exact Finset.card_eq_one.1 (le_antisymm h1 ν.support_weights_nonempty.card_pos)
      subst hb; rw [simplexComb_convexCombPair_single, simplexComb_single]
    · have hgt1 : 1 < ν.weights.support.card := Nat.lt_of_not_le h1
      let b := ν.support_weights_nonempty.choose
      have hb : ν.weights b ≠ 0 := Finsupp.mem_support_iff.1 ν.support_weights_nonempty.choose_spec
      obtain ⟨a, ha_mem, hab⟩ := Finset.exists_mem_ne hgt1 b
      have ha : ν.weights a ≠ 0 := Finsupp.mem_support_iff.1 ha_mem
      have hb' : ∃ z ∉ ({b} : Set A), ν.weights z ≠ 0 := ⟨a, hab, ha⟩
      have hq_compl_mem := one_sub_weight_mem_Ioo ν hb hab ha
      let q : Set.Ioo (0 : ℝ) 1 :=
        ⟨ν.weights b, (ν.nonneg b).lt_of_ne' hb, sub_pos.1 hq_compl_mem.1⟩
      let ν' := ν.restrict ({b} : Set A)ᶜ hb'
      have hν_decomp : convexCombPair (1 - (q : ℝ)) (q : ℝ) (sub_nonneg.2 q.2.2.le) q.2.1.le
          (sub_add_cancel 1 (q : ℝ)) ν' (StdSimplex.single b) = ν := by
        rw [convexCombPair_symm]
        exact (convexCombPair_congr_weights (by simp [q]) rfl _ _ _ _ _ _ _ _).trans
          (eq_convexCombPair_single_restrict_compl ν hb hb' hq_compl_mem)
      have hν_ex : simplexComb ν = op q (simplexComb ν') b := by
        rw [simplexComb_extract ν b hb hb' hq_compl_mem, op_symm]
        congr 1; exact Subtype.ext (by simp [q])
      let s : Set.Ioo (0 : ℝ) 1 := ⟨(p : ℝ) * (q : ℝ),
        mul_pos p.2.1 q.2.1, by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]⟩
      have h1s_pos : 0 < 1 - (s : ℝ) := sub_pos.2 s.2.2
      have hr_lt : (p : ℝ) * (1 - (q : ℝ)) / (1 - (s : ℝ)) < 1 := by
        refine (div_lt_one h1s_pos).2 ?_
        change (p : ℝ) * (1 - (q : ℝ)) < 1 - (p : ℝ) * (q : ℝ); linarith [p.2.2]
      let r : Set.Ioo (0 : ℝ) 1 := ⟨(p : ℝ) * (1 - (q : ℝ)) / (1 - (s : ℝ)),
        div_pos (mul_pos p.2.1 (sub_pos.2 q.2.2)) h1s_pos, hr_lt⟩
      have hdual : dualMul s r = p := by
        apply Subtype.ext; rw [coe_dualMul]
        change (s : ℝ) + (p : ℝ) * (1 - (q : ℝ)) / (1 - (s : ℝ)) -
            (s : ℝ) * ((p : ℝ) * (1 - (q : ℝ)) / (1 - (s : ℝ))) = (p : ℝ)
        rw [show (s : ℝ) + (p : ℝ) * (1 - (q : ℝ)) / (1 - (s : ℝ)) -
              (s : ℝ) * ((p : ℝ) * (1 - (q : ℝ)) / (1 - (s : ℝ))) =
            (s : ℝ) + (1 - (s : ℝ)) * ((p : ℝ) * (1 - (q : ℝ)) / (1 - (s : ℝ))) by ring,
          mul_div_cancel₀ _ h1s_pos.ne']
        change (p : ℝ) * (q : ℝ) + (p : ℝ) * (1 - (q : ℝ)) = (p : ℝ); ring
      have hdiv : divDualMul s r = q := by
        apply Subtype.ext; rw [coe_divDualMul_eq, dualMul_comm, hdual]
        exact mul_div_cancel_left₀ _ p.2.1.ne'
      have hcomb_eq : convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
            (sub_add_cancel 1 (p : ℝ)) μ ν =
          convexCombPair (1 - (s : ℝ)) (s : ℝ) (sub_nonneg.2 s.2.2.le) s.2.1.le
            (sub_add_cancel 1 (s : ℝ))
            (convexCombPair (1 - (r : ℝ)) (r : ℝ) (sub_nonneg.2 r.2.2.le) r.2.1.le
              (sub_add_cancel 1 (r : ℝ)) μ ν') (StdSimplex.single b) := by
        ext z; conv_lhs => rw [← hν_decomp]
        simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h1mr : (1 - (s : ℝ)) * (1 - (r : ℝ)) = 1 - (p : ℝ) := by
          dsimp [r]; rw [mul_sub, mul_one, mul_div_cancel₀ _ h1s_pos.ne']
          change 1 - (p : ℝ) * (q : ℝ) - (p : ℝ) * (1 - (q : ℝ)) = 1 - (p : ℝ); ring
        have hsr : (1 - (s : ℝ)) * (r : ℝ) = (p : ℝ) * (1 - (q : ℝ)) := by
          dsimp [r]; exact mul_div_cancel₀ _ h1s_pos.ne'
        calc (1 - (p : ℝ)) * μ.weights z + (p : ℝ) * ((1 - (q : ℝ)) * ν'.weights z +
                (q : ℝ) * (StdSimplex.single (R := ℝ) b).weights z)
            = (1 - (p : ℝ)) * μ.weights z + (p : ℝ) * (1 - (q : ℝ)) * ν'.weights z +
                (s : ℝ) * (StdSimplex.single (R := ℝ) b).weights z := by dsimp [s]; ring
          _ = (1 - (s : ℝ)) * ((1 - (r : ℝ)) * μ.weights z + (r : ℝ) * ν'.weights z) +
                (s : ℝ) * (StdSimplex.single (R := ℝ) b).weights z := by rw [← h1mr, ← hsr]; ring
      have hν'_lt : ν'.weights.support.card < n :=
        lt_of_lt_of_le (restrict_compl_singleton_card_lt ν hb hb') hle
      rw [hcomb_eq, simplexComb_convexCombPair_single, ih ν'.weights.support.card hν'_lt ν'
        le_rfl r μ, op_assoc, hdual, hdiv, hν_ex]

private lemma simplexComb_convexCombPair {A : Type*} [BarycentricAlgebra A]
    (p : Set.Ioo (0 : ℝ) 1) (μ ν : StdSimplex ℝ A) :
    simplexComb (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
        (sub_add_cancel 1 (p : ℝ)) μ ν) = op p (simplexComb μ) (simplexComb ν) :=
  simplexComb_convexCombPair_strong ν.weights.support.card ν le_rfl p μ

private lemma simplexComb_assoc {A : Type*} [BarycentricAlgebra A]
    (f : StdSimplex ℝ (StdSimplex ℝ A)) :
    simplexComb (f.map simplexComb) = simplexComb f.join := by
  have hsingle : ∀ μ : StdSimplex ℝ A, (StdSimplex.single (R := ℝ) μ).join = μ := fun μ ↦ by
    ext a; simp [StdSimplex.join]
  refine stdSimplex_induction (P := fun g ↦ simplexComb (g.map simplexComb) = simplexComb g.join)
    (fun μ ↦ by rw [StdSimplex.map_single, simplexComb_single, hsingle]) (fun p μ f' ih ↦ ?_) f
  rw [(StdSimplex.isAffineMap_map ℝ simplexComb).map_convexCombPair, StdSimplex.map_single,
    simplexComb_convexCombPair, simplexComb_single, ih]
  conv_rhs =>
    change simplexComb (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
        (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single μ) f').sConvexComb
    rw [sConvexComb_convexCombPair]
    change simplexComb (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
        (sub_add_cancel 1 (p : ℝ)) (StdSimplex.single (R := ℝ) μ).join f'.join)
  rw [hsingle, simplexComb_convexCombPair]

/-- Every real barycentric algebra `A` carries a canonical abstract convex space structure
(`Convexity.ConvexSpace ℝ A`) over `StdSimplex ℝ`, constructed by strong induction on
`w.weights.support.card`. Kept non-global to avoid instance loops with
`Convexity.ConvexSpace.toBarycentricAlgebra` and diamonds on modules. -/
@[expose, implicit_reducible]
noncomputable def toConvexSpace (A : Type*) [BarycentricAlgebra A] : Convexity.ConvexSpace ℝ A where
  sConvexComb := simplexComb
  sConvexComb_single x := by exact simplexComb_single x
  assoc f := by exact simplexComb_assoc f

theorem toConvexSpace_sConvexComb_convexCombPair {A : Type*} [BarycentricAlgebra A]
    (p : Set.Ioo (0 : ℝ) 1) (μ ν : StdSimplex ℝ A) :
    @Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A)
        (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) μ ν) =
      op p (@Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A) μ)
        (@Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A) ν) :=
  simplexComb_convexCombPair p μ ν

theorem toConvexSpace_sConvexComb_duple {A : Type*} [BarycentricAlgebra A]
    (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    @Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A)
        (StdSimplex.duple x y (sub_nonneg.2 p.2.2.le) p.2.1.le (sub_add_cancel 1 (p : ℝ))) =
      op p x y := by
  change simplexComb (StdSimplex.duple x y _ _ _) = op p x y
  rw [duple_eq_convexCombPair_single, simplexComb_convexCombPair, simplexComb_single,
    simplexComb_single]

theorem toConvexSpace_convexCombPair {A : Type*} [BarycentricAlgebra A]
    (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    @Convexity.convexCombPair ℝ A _ _ _ (toConvexSpace A) (1 - (p : ℝ)) (p : ℝ)
        (sub_nonneg.2 p.2.2.le) p.2.1.le (sub_add_cancel 1 (p : ℝ)) x y = op p x y :=
  toConvexSpace_sConvexComb_duple p x y

/-- Uniqueness of the `StdSimplex ℝ A`-algebra structure extending binary operations `op`: any
map `β : StdSimplex ℝ A → A` satisfying `β (.single a) = a` and preserving
`convexCombPair (1 - p) p` agrees with `sConvexComb` of `toConvexSpace A`. -/
theorem eq_sConvexComb_of_single_of_convexCombPair {A : Type*} [BarycentricAlgebra A]
    (β : StdSimplex ℝ A → A) (hsingle : ∀ a : A, β (StdSimplex.single a) = a)
    (hpair : ∀ (p : Set.Ioo (0 : ℝ) 1) (μ ν : StdSimplex ℝ A),
      β (convexCombPair (1 - (p : ℝ)) (p : ℝ) (sub_nonneg.2 p.2.2.le) p.2.1.le
          (sub_add_cancel 1 (p : ℝ)) μ ν) = op p (β μ) (β ν))
    (w : StdSimplex ℝ A) : β w = @Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A) w := by
  refine stdSimplex_induction
    (P := fun v ↦ β v = @Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A) v)
    (fun x ↦ ?_) (fun p x w' ih ↦ ?_) w
  · rw [hsingle]; exact (simplexComb_single x).symm
  · rw [hpair p, hsingle, ih]
    conv_rhs => rw [toConvexSpace_sConvexComb_convexCombPair p (StdSimplex.single x) w']
    congr 1; exact (simplexComb_single x).symm

/-- Roundtrip from `BarycentricAlgebra A` to `ConvexSpace ℝ A` and back recovers `op`. -/
theorem toBarycentricAlgebra_toConvexSpace_op {A : Type*} [BarycentricAlgebra A]
    (p : Set.Ioo (0 : ℝ) 1) (x y : A) :
    @op A (@PaperLib.Convexity.ConvexSpace.toBarycentricAlgebra A (toConvexSpace A)) p x y =
      op p x y :=
  toConvexSpace_convexCombPair p x y

/-- Roundtrip from `ConvexSpace ℝ A` to `BarycentricAlgebra A` and back recovers `sConvexComb`. -/
@[simp] theorem toConvexSpace_toBarycentricAlgebra_sConvexComb {A : Type*} [ConvexSpace ℝ A]
    (w : StdSimplex ℝ A) :
    @Convexity.sConvexComb ℝ A _ _ _
      (@toConvexSpace A PaperLib.Convexity.ConvexSpace.toBarycentricAlgebra) w =
      Convexity.sConvexComb w := by
  refine (@eq_sConvexComb_of_single_of_convexCombPair A
    PaperLib.Convexity.ConvexSpace.toBarycentricAlgebra
    Convexity.sConvexComb sConvexComb_single (fun p μ ν ↦ ?_) w).symm
  rw [sConvexComb_convexCombPair]; rfl

/-- Extensionality for `BarycentricAlgebra A`: two structures are equal iff their `op` agree. -/
theorem ext_barycentricAlgebra {A : Type u} {B₁ B₂ : BarycentricAlgebra A}
    (h : ∀ p x y, @op A B₁ p x y = @op A B₂ p x y) : B₁ = B₂ := by
  cases B₁; cases B₂; congr 1; funext p x y; exact h p x y

/-- Under `BarycentricAlgebra.ofModule` and `IsModuleConvexSpace ℝ`, `toConvexSpace`'s
`sConvexComb` agrees with the weighted sum `w.weights.sum (fun m r ↦ r • m)`. -/
theorem toConvexSpace_ofModule_sConvexComb {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [ConvexSpace ℝ E] [IsModuleConvexSpace ℝ E] (w : StdSimplex ℝ E) :
    @Convexity.sConvexComb ℝ E _ _ _ (@toConvexSpace E (ofModule E)) w =
      w.weights.sum (fun m r ↦ r • m) := by
  rw [← IsModuleConvexSpace.sConvexComb_eq_sum (R := ℝ) w]
  refine (@eq_sConvexComb_of_single_of_convexCombPair E (ofModule E)
    Convexity.sConvexComb sConvexComb_single (fun p μ ν ↦ ?_) w).symm
  rw [sConvexComb_convexCombPair, convexCombPair_eq_sum, ofModule_op]

end BarycentricAlgebra

namespace BarycentricHom

section ToConvexSpace
open _root_.Convexity
attribute [local instance] BarycentricAlgebra.toConvexSpace

/-- Every `BarycentricHom A B` is an affine map (`Convexity.IsAffineMap ℝ`) with respect to
`BarycentricAlgebra.toConvexSpace`. -/
theorem isAffineMap {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (f : BarycentricHom A B) : IsAffineMap ℝ f := by
  refine PaperLib.Convexity.ConvexSpace.isAffineMap_of_map_convexCombPair fun p x y ↦ ?_
  rw [BarycentricAlgebra.toConvexSpace_convexCombPair,
    BarycentricAlgebra.toConvexSpace_convexCombPair]
  exact f.map_op p x y

/-- Upgrade a `BarycentricHom A B` to a bundled `ConvexSpace.AffineMap ℝ A B` under
`BarycentricAlgebra.toConvexSpace`. -/
noncomputable def toAffineMap {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (f : BarycentricHom A B) : ConvexSpace.AffineMap ℝ A B := ⟨f, f.isAffineMap⟩

/-- Definitional unfolding of `BarycentricHom.toAffineMap`. -/
theorem toAffineMap_def {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (f : BarycentricHom A B) : f.toAffineMap = ⟨f, f.isAffineMap⟩ := by rfl

@[simp, grind =] theorem toAffineMap_apply {A B : Type*} [BarycentricAlgebra A]
    [BarycentricAlgebra B] (f : BarycentricHom A B) (x : A) : f.toAffineMap x = f x := by rfl

/-- Convert a `ConvexSpace.AffineMap ℝ A B` (under `BarycentricAlgebra.toConvexSpace`) back to a
`BarycentricHom A B`. -/
noncomputable def ofAffineMap {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (f : ConvexSpace.AffineMap ℝ A B) : BarycentricHom A B where
  toFun := f
  map_op' p x y := by
    rw [← BarycentricAlgebra.toConvexSpace_convexCombPair,
      ← BarycentricAlgebra.toConvexSpace_convexCombPair]
    exact f.isAffineMap.map_convexCombPair _ _ _ x y

/-- Definitional unfolding of `BarycentricHom.ofAffineMap`. -/
theorem ofAffineMap_def {A B : Type*} [BarycentricAlgebra A] [BarycentricAlgebra B]
    (f : ConvexSpace.AffineMap ℝ A B) :
    ofAffineMap f = ⟨f, fun p x y ↦ by
      rw [← BarycentricAlgebra.toConvexSpace_convexCombPair,
        ← BarycentricAlgebra.toConvexSpace_convexCombPair]
      exact f.isAffineMap.map_convexCombPair _ _ _ x y⟩ := by rfl

@[simp, grind =] theorem ofAffineMap_apply {A B : Type*} [BarycentricAlgebra A]
    [BarycentricAlgebra B] (f : ConvexSpace.AffineMap ℝ A B) (x : A) :
    ofAffineMap f x = f x := by rfl

/-- Equivalence between `BarycentricHom A B` and `ConvexSpace.AffineMap ℝ A B` (with respect to
`BarycentricAlgebra.toConvexSpace`). -/
noncomputable def affineMapEquiv (A B : Type*) [BarycentricAlgebra A] [BarycentricAlgebra B] :
    BarycentricHom A B ≃ ConvexSpace.AffineMap ℝ A B where
  toFun := toAffineMap; invFun := ofAffineMap
  left_inv _ := ext fun _ ↦ rfl; right_inv _ := ConvexSpace.AffineMap.ext rfl

@[simp, grind =] theorem affineMapEquiv_apply {A B : Type*} [BarycentricAlgebra A]
    [BarycentricAlgebra B] (f : BarycentricHom A B) (x : A) :
    affineMapEquiv A B f x = f x := by rfl

@[simp, grind =] theorem affineMapEquiv_symm_apply {A B : Type*} [BarycentricAlgebra A]
    [BarycentricAlgebra B] (f : ConvexSpace.AffineMap ℝ A B) (x : A) :
    (affineMapEquiv A B).symm f x = f x := by rfl

end ToConvexSpace

section SubalgebraGeneral
open _root_.Convexity
attribute [local instance] BarycentricAlgebra.ofModule

/-- A barycentric homomorphism from a subalgebra `S` of a real semimodule `E` into an arbitrary
`BarycentricAlgebra B` preserves `StdSimplex`-weighted convex combinations via
`BarycentricAlgebra.toConvexSpace B`. -/
theorem map_convex_combination_subalgebra {E B ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [BarycentricAlgebra B] {S : BarycentricSubalgebra E} (f : BarycentricHom S B)
    (w : StdSimplex ℝ ι) (v : ι → S) :
    f ⟨w.weights.sum (fun i r ↦ r • (v i : E)),
        S.sum_smul_mem w.weights.support w.weights (fun _ _ ↦ w.weights_nonneg _) w.total
          fun _ _ ↦ (v _).2⟩ =
      @iConvexComb ℝ B ι _ _ _ (BarycentricAlgebra.toConvexSpace B) w (fun i ↦ f (v i)) := by
  classical
  let _ := BarycentricAlgebra.toConvexSpace S
  let _ := BarycentricAlgebra.toConvexSpace E
  let _ := BarycentricAlgebra.toConvexSpace B
  have hsub : (⟨w.weights.sum (fun i r ↦ r • (v i : E)),
      S.sum_smul_mem w.weights.support w.weights (fun _ _ ↦ w.weights_nonneg _) w.total
        fun _ _ ↦ (v _).2⟩ : S) = w.iConvexComb v := by
    apply Subtype.ext
    rw [← BarycentricSubalgebra.subtypeHom_apply S (w.iConvexComb v),
      (S.subtypeHom.isAffineMap).map_iConvexComb w v,
      show (⇑S.subtypeHom ∘ v) = fun i ↦ (v i : E) from funext fun i ↦ S.subtypeHom_apply (v i)]
    change w.weights.sum (fun i r ↦ r • (v i : E)) =
      @sConvexComb ℝ E _ _ _ (BarycentricAlgebra.toConvexSpace E) (w.map fun i ↦ (v i : E))
    let _ := ConvexSpace.ofModule (R := ℝ) (M := E)
    rw [BarycentricAlgebra.toConvexSpace_ofModule_sConvexComb, StdSimplex.weights_map]
    symm
    exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul ℝ _) (fun _ _ _ ↦ add_smul _ _ _)
  rw [hsub]
  exact (f.isAffineMap).map_iConvexComb w v

end SubalgebraGeneral
end BarycentricHom

/-! ### 4. Cancellative Cover and Non-Preservation of Cancellativity -/

namespace BarycentricAlgebra
open _root_.Convexity

/-- Canonical evaluation homomorphism `StdSimplex ℝ A → A` sending a finitely supported
probability distribution to its convex combination in `A`. -/
noncomputable def sConvexCombHom (A : Type*) [BarycentricAlgebra A] :
    BarycentricHom (StdSimplex ℝ A) A where
  toFun := @Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A)
  map_op' p μ ν := by
    change simplexComb
      (@op (StdSimplex ℝ A) (PaperLib.Convexity.StdSimplex.instBarycentricAlgebra A) p μ ν) =
      op p (simplexComb μ) (simplexComb ν)
    rw [PaperLib.Convexity.ConvexSpace.toBarycentricAlgebra_op]
    exact simplexComb_convexCombPair p μ ν

/-- Definitional unfolding of `BarycentricAlgebra.sConvexCombHom`. -/
theorem sConvexCombHom_def (A : Type*) [BarycentricAlgebra A] :
    sConvexCombHom A =
      ⟨@Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A), fun p μ ν ↦ by
        change simplexComb
          (@op (StdSimplex ℝ A) (PaperLib.Convexity.StdSimplex.instBarycentricAlgebra A) p μ ν) =
          op p (simplexComb μ) (simplexComb ν)
        rw [PaperLib.Convexity.ConvexSpace.toBarycentricAlgebra_op]
        exact simplexComb_convexCombPair p μ ν⟩ := by rfl

@[simp, grind =] theorem sConvexCombHom_apply {A : Type*} [BarycentricAlgebra A]
    (w : StdSimplex ℝ A) :
    sConvexCombHom A w = @Convexity.sConvexComb ℝ A _ _ _ (toConvexSpace A) w := by rfl

theorem sConvexCombHom_single {A : Type*} [BarycentricAlgebra A] (a : A) :
    sConvexCombHom A (StdSimplex.single a) = a := by exact simplexComb_single a

/-- `BarycentricAlgebra.sConvexCombHom A : StdSimplex ℝ A → A` is surjective (with right inverse
`StdSimplex.single`). -/
theorem sConvexCombHom_surjective (A : Type*) [BarycentricAlgebra A] :
    Function.Surjective (sConvexCombHom A) := fun a ↦ ⟨StdSimplex.single a, sConvexCombHom_single a⟩

/-- Every real barycentric algebra `A` is a surjective homomorphic image of a cancellative
barycentric algebra (namely `Convexity.StdSimplex ℝ A`). -/
theorem exists_surjective_hom_isCancellative (A : Type u) [BarycentricAlgebra A] :
    ∃ (C : Type u) (_ : BarycentricAlgebra C) (_ : IsCancellative C)
      (f : BarycentricHom C A), Function.Surjective f :=
  ⟨StdSimplex ℝ A, inferInstance, inferInstance, sConvexCombHom A, sConvexCombHom_surjective A⟩

/-- Surjective barycentric homomorphism from the cancellative closed unit interval
`Set.Icc (0 : ℝ) 1` onto the non-cancellative join-semilattice `BarycentricAlgebra.boolOr`,
sending `0 ↦ false` and `(0, 1] ↦ true`. -/
noncomputable def unitIntervalToBoolOrHom :
    @BarycentricHom (Set.Icc (0 : ℝ) 1) Bool instBarycentricAlgebraUnitInterval boolOr :=
  @BarycentricHom.mk (Set.Icc (0 : ℝ) 1) Bool instBarycentricAlgebraUnitInterval boolOr
    (fun x ↦ @decide (0 < (x : ℝ)) (Classical.propDecidable _)) fun p x y ↦ by
      classical
      change decide (0 < ((op p x y : Set.Icc (0 : ℝ) 1) : ℝ)) =
        (@op Bool boolOr p (decide (0 < (x : ℝ))) (decide (0 < (y : ℝ))))
      rw [boolOr_op]; apply Bool.eq_iff_iff.2
      simp only [Bool.or_eq_true, decide_eq_true_eq, coe_op_unitInterval]
      have h1p : 0 < 1 - (p : ℝ) := sub_pos.2 p.2.2; have hp : 0 < (p : ℝ) := p.2.1
      constructor
      · intro _; by_contra hnot; rw [not_or, not_lt, not_lt] at hnot; nlinarith
      · rintro (hx_pos | hy_pos)
        · exact add_pos_of_pos_of_nonneg (mul_pos h1p hx_pos) (mul_nonneg hp.le y.2.1)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg h1p.le x.2.1) (mul_pos hp hy_pos)

@[simp, grind =] theorem unitIntervalToBoolOrHom_eq_true_iff (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalToBoolOrHom x = true ↔ 0 < (x : ℝ) := by
  classical
  exact (@decide_eq_true_eq (0 < (x : ℝ)) (Classical.propDecidable _)).to_iff

@[simp, grind =] theorem unitIntervalToBoolOrHom_eq_false_iff (x : Set.Icc (0 : ℝ) 1) :
    unitIntervalToBoolOrHom x = false ↔ x = 0 := by
  classical
  change @decide (0 < (x : ℝ)) (Classical.propDecidable _) = false ↔ x = 0
  rw [@decide_eq_false_iff_not (0 < (x : ℝ)) (Classical.propDecidable _), not_lt]
  exact ⟨fun h ↦ Subtype.ext (le_antisymm h x.2.1), fun h ↦ by simp [h]⟩

@[simp] theorem unitIntervalToBoolOrHom_zero : unitIntervalToBoolOrHom 0 = false :=
  (unitIntervalToBoolOrHom_eq_false_iff 0).2 rfl

@[simp] theorem unitIntervalToBoolOrHom_one : unitIntervalToBoolOrHom 1 = true :=
  (unitIntervalToBoolOrHom_eq_true_iff 1).2 zero_lt_one

/-- `unitIntervalToBoolOrHom` sends every positive point `x ∈ (0, 1]` to `true`. -/
theorem unitIntervalToBoolOrHom_of_pos {x : Set.Icc (0 : ℝ) 1} (hx : 0 < (x : ℝ)) :
    unitIntervalToBoolOrHom x = true := (unitIntervalToBoolOrHom_eq_true_iff x).2 hx

/-- `BarycentricAlgebra.unitIntervalToBoolOrHom` is surjective onto `Bool`. -/
theorem unitIntervalToBoolOrHom_surjective : Function.Surjective unitIntervalToBoolOrHom
  | false => ⟨0, unitIntervalToBoolOrHom_zero⟩
  | true => ⟨1, unitIntervalToBoolOrHom_one⟩

/-- Cancellativity is not preserved under surjective barycentric homomorphisms:
`unitIntervalToBoolOrHom : Set.Icc (0 : ℝ) 1 → Bool` maps a cancellative barycentric algebra
surjectively onto the non-cancellative algebra `boolOr`. -/
theorem exists_surjective_hom_isCancellative_to_not_isCancellative :
    ∃ (A B : Type) (instA : BarycentricAlgebra A) (instB : BarycentricAlgebra B)
      (f : @BarycentricHom A B instA instB),
      @IsCancellative A instA ∧ Function.Surjective f ∧ ¬ @IsCancellative B instB :=
  ⟨Set.Icc (0 : ℝ) 1, Bool, instBarycentricAlgebraUnitInterval, boolOr,
    unitIntervalToBoolOrHom, instIsCancellativeUnitInterval, unitIntervalToBoolOrHom_surjective,
    not_isCancellative_boolOr⟩

end BarycentricAlgebra

end PaperLib
