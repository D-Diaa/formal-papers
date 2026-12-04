/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.FuzzyOrder.Ideals

/-!
# Way-Below Approximation and Pointwise Completeness

Continuous quantitative domains via the way-below degree (`PaperLib.Order.wayBelowDeg`), external
tensor products of forward-Cauchy ideals and Fubini weighted suprema, and pointwise Yoneda
completeness of products, tensor products, finite separated fuzzy ordered sets, and continuous
function spaces.

## Main definitions

- `PaperLib.Order.wayBelowDeg`, `PaperLib.Order.wayBelowLowerSet`,
  `PaperLib.Order.IsContinuousFuzzyOrder`: way-below degree, way-below slices, and continuous
  quantitative domains.
- `PaperLib.Order.FuzzyLowerSet.tensor`, `PaperLib.Order.FuzzyIdeal.tensor`,
  `PaperLib.Order.FuzzyOrderHom.curryLeft`, `PaperLib.Order.FuzzyOrderHom.curryRight`,
  `PaperLib.Order.FuzzyOrderHom.supLeft`, `PaperLib.Order.FuzzyOrderHom.supRight`,
  `PaperLib.Order.instIsYonedaCompleteFuzzyTensor`: external tensor products of ideals, slicewise
  weighted suprema, and Yoneda completeness of `FuzzyTensor T A B`.
- `PaperLib.Order.instIsYonedaCompleteProd`, `PaperLib.Order.instIsYonedaCompleteFuzzyContHom`,
  `PaperLib.Order.FuzzyContHom.evalAtCont`, `PaperLib.Order.FuzzyContHom.precomp`,
  `PaperLib.Order.FuzzyContHom.postcomp`, `PaperLib.Order.FuzzyContHom.eval`,
  `PaperLib.Order.FuzzyContHom.tensorMap`, `PaperLib.Order.FuzzyContHom.curry`,
  `PaperLib.Order.FuzzyContHom.uncurry`: Yoneda completeness of products and continuous function
  spaces, evaluation, composition, currying, and uncurrying.

## Main results

- `PaperLib.Order.wayBelowDeg_le_hom`, `PaperLib.Order.hom_mul_wayBelowDeg_le`,
  `PaperLib.Order.isContinuousFuzzyOrder_iff`: basic calculus of the way-below degree and
  characterization of continuous quantitative domains.
- `PaperLib.Order.isCanonicalIdeal_tensor`, `PaperLib.Order.isFuzzyIdeal_tensor`,
  `PaperLib.Order.idealSup_tensor_eq_left`, `PaperLib.Order.idealSup_tensor_eq_right`,
  `PaperLib.Order.idealSup_fuzzyTensor`: Fubini iterated weighted supremum identities and
  coordinatewise ideal suprema on `FuzzyTensor`.
- `PaperLib.Order.idealSup_prod`, `PaperLib.Order.fst_idealSup`, `PaperLib.Order.snd_idealSup`,
  `PaperLib.Order.isYonedaContinuous_fst`, `PaperLib.Order.isYonedaContinuous_snd`,
  `PaperLib.Order.isYonedaContinuous_prodMk`, `PaperLib.Order.idealSup_fuzzyContHom`,
  `PaperLib.Order.isYonedaContinuous_evalAt`, `PaperLib.Order.isYonedaContinuous_precomp`,
  `PaperLib.Order.isYonedaContinuous_postcomp`, `PaperLib.Order.isYonedaContinuous_eval`,
  `PaperLib.Order.isYonedaContinuous_tensorMap`, `PaperLib.Order.isYonedaComplete_of_finite`,
  `PaperLib.Order.isContinuousFuzzyOrder_of_finite`,
  `PaperLib.Order.isYonedaContinuous_of_finite`: pointwise completeness, Yoneda continuity of
  evaluation/currying, and finiteness criteria.

## References

- Qi-Ye Zhang and Lei Fan, *Continuity in quantitative domains*, Fuzzy Sets and Systems (2005),
  `doi:10.1016/j.fss.2005.01.007`.
- Wei Yao, *Quantitative domains via fuzzy sets: Part I: Continuity of fuzzy directed complete
  posets*, Fuzzy Sets and Systems (2009), `doi:10.1016/j.fss.2009.06.018`.
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael W. Mislove, and
  Dana S. Scott, *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin, 1980,
  `doi:10.1007/978-3-642-67678-9`.
-/

public section

open unitInterval Filter
open scoped Topology

universe u

namespace PaperLib.Order

section WayBelowAndContinuous

section

variable (T : TNorm) {X : Type*} [FuzzyRel X] [IsFuzzyOrder T X] [IsYonedaComplete T X]

/-- Way-below degree $w_X(z, x) = \bigwedge_{\varphi \in \mathcal{I} X}
R_T(X(x, \sup_X \varphi), \varphi(z))$. -/
@[expose] noncomputable def wayBelowDeg (z x : X) : unitInterval :=
  ⨅ φ : FuzzyIdeal T X, T.resid (FuzzyRel.hom x (idealSup T φ)) (φ z)

/-- Unfolding formula for `wayBelowDeg`. -/
lemma wayBelowDeg_def (z x : X) :
    wayBelowDeg T z x = ⨅ φ : FuzzyIdeal T X, T.resid (FuzzyRel.hom x (idealSup T φ)) (φ z) :=
  rfl

/-- The way-below slice $\Downarrow_X x = w_X(-, x)$ as a $T$-fuzzy lower set on $X$. -/
@[expose] noncomputable def wayBelowLowerSet (hT : PaperLib.TNorm.IsContinuous T) (x : X) :
    FuzzyLowerSet T X where
  toFun z := wayBelowDeg T z x
  mul_hom_le' z₁ z₂ := by
    rw [wayBelowDeg_def]; refine le_iInf fun φ ↦ (T.mono le_rfl (iInf_le _ φ)).trans ?_
    rw [hT.le_resid_iff, T.assoc, T.comm _ (FuzzyRel.hom x _)]
    exact (T.mono le_rfl (hT.mul_resid_le _ _)).trans (φ.mul_hom_le z₁ z₂)

@[simp, grind =] lemma wayBelowLowerSet_apply (hT : PaperLib.TNorm.IsContinuous T) (x z : X) :
    wayBelowLowerSet T hT x z = wayBelowDeg T z x := rfl

/-- The way-below degree is bounded above by the fuzzy order degree: $w_X(z, x) \le X(z, x)$. -/
theorem wayBelowDeg_le_hom (hT : PaperLib.TNorm.IsContinuous T) (z x : X) :
    wayBelowDeg T z x ≤ FuzzyRel.hom z x :=
  (iInf_le _ (FuzzyIdeal.principal T hT x)).trans (by
    rw [idealSup_principal T hT x, IsFuzzyOrder.hom_self (T := T) x, hT.one_resid,
      FuzzyIdeal.principal_apply])

/-- Monotonicity of `wayBelowDeg` in the second variable:
$T(X(x, x'), w_X(z, x)) \le w_X(z, x')$. -/
theorem hom_mul_wayBelowDeg_le (hT : PaperLib.TNorm.IsContinuous T) (z x x' : X) :
    T (FuzzyRel.hom x x') (wayBelowDeg T z x) ≤ wayBelowDeg T z x' := by
  conv_rhs => rw [wayBelowDeg_def]
  refine le_iInf fun φ ↦ ?_
  rw [hT.le_resid_iff, T.assoc, T.comm (wayBelowDeg T z x) _, ← T.assoc]
  exact (T.mono (IsFuzzyOrder.mul_hom_le (T := T) x x' (idealSup T φ)) le_rfl).trans
    ((T.mono le_rfl (by rw [wayBelowDeg_def]; exact iInf_le _ φ)).trans (hT.mul_resid_le _ _))

end

/-- A Yoneda-complete $T$-fuzzy ordered set $X$ is a continuous quantitative domain if every
way-below slice $\Downarrow_X x$ is a forward-Cauchy ideal with fuzzy supremum $x$. -/
class IsContinuousFuzzyOrder (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (X : Type*)
  [FuzzyRel X]
    [IsFuzzyOrder T X] [IsYonedaComplete T X] : Prop where
  /-- Every way-below slice $\Downarrow_X x$ is a forward-Cauchy ideal. -/
  isFuzzyIdeal_wayBelow : ∀ x : X, IsFuzzyIdeal T hT (wayBelowLowerSet T hT x)
  /-- Every element $x$ is the fuzzy supremum of $\Downarrow_X x$. -/
  isFuzzySup_wayBelow : ∀ x : X, IsFuzzySup T (wayBelowLowerSet T hT x) x

@[grind =] lemma isContinuousFuzzyOrder_iff (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
  (X : Type*)
    [FuzzyRel X] [IsFuzzyOrder T X] [IsYonedaComplete T X] :
    IsContinuousFuzzyOrder T hT X ↔
      ∀ x : X, IsFuzzyIdeal T hT (wayBelowLowerSet T hT x) ∧
        IsFuzzySup T (wayBelowLowerSet T hT x) x :=
  ⟨fun h x ↦ ⟨h.isFuzzyIdeal_wayBelow x, h.isFuzzySup_wayBelow x⟩,
   fun h ↦ ⟨fun x ↦ (h x).1, fun x ↦ (h x).2⟩⟩

end WayBelowAndContinuous

section ExternalIdealSuprema

/-- External tensor product $(\alpha \otimes \beta)(a, b) = T(\alpha(a), \beta(b))$. -/
@[expose] def FuzzyLowerSet.tensor (T : TNorm) {A B : Type*} [FuzzyRel A] [FuzzyRel B]
    (α : FuzzyLowerSet T A) (β : FuzzyLowerSet T B) : FuzzyLowerSet T (FuzzyTensor T A B) where
  toFun p := T (α p.fst) (β p.snd)
  mul_hom_le' p q := by
    rw [tensor_hom_apply, T.assoc, ← T.assoc (FuzzyRel.hom p.snd q.snd),
      T.comm (FuzzyRel.hom p.snd q.snd) (α q.fst), T.assoc (α q.fst),
      ← T.assoc (FuzzyRel.hom p.fst q.fst)]
    exact T.mono (α.mul_hom_le p.fst q.fst) (β.mul_hom_le p.snd q.snd)

@[simp, grind =] lemma FuzzyLowerSet.tensor_apply (T : TNorm) {A B : Type*} [FuzzyRel A]
    [FuzzyRel B] (α : FuzzyLowerSet T A) (β : FuzzyLowerSet T B) (p : FuzzyTensor T A B) :
    (α.tensor T β) p = T (α p.fst) (β p.snd) := rfl

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
include hT

private lemma isForwardCauchy_tensorProd {A B ι κ : Type*} [FuzzyRel A] [FuzzyRel B] [Preorder ι]
    [Preorder κ] {a : ι → A} {b : κ → B} (ha : IsForwardCauchy a) (hb : IsForwardCauchy b) :
    @IsForwardCauchy (FuzzyTensor T A B) (ι × κ) _ _
      (fun k ↦ FuzzyTensor.of (a k.1) (b k.2)) := by
  rw [@isForwardCauchy_iff_forall_lt (FuzzyTensor T A B) (ι × κ) _ _]; intro r hr
  obtain ⟨s, hs1, hrs⟩ := hT.exists_pow_two_gt hr
  obtain ⟨i₀, hi₀⟩ := (isForwardCauchy_iff_forall_lt a).mp ha s hs1
  obtain ⟨j₀, hj₀⟩ := (isForwardCauchy_iff_forall_lt b).mp hb s hs1
  exact ⟨(i₀, j₀), fun k₁ k₂ hk₁ hk₂ ↦ hrs.trans_le
    (T.mono (hi₀ k₁.1 k₂.1 hk₁.1 hk₂.1).le (hj₀ k₁.2 k₂.2 hk₁.2 hk₂.2).le)⟩

private lemma generatedLowerSet_tensor {A B ι κ : Type*} [FuzzyRel A] [FuzzyRel B]
    [IsFuzzyOrder T A] [IsFuzzyOrder T B] [Preorder ι] [Preorder κ] {a : ι → A} {b : κ → B} :
    (generatedLowerSet T hT a).tensor T (generatedLowerSet T hT b) =
      generatedLowerSet T hT (fun k : ι × κ ↦ FuzzyTensor.of (a k.1) (b k.2)) :=
  FuzzyLowerSet.ext_coe fun q ↦ by
  simp only [FuzzyLowerSet.tensor_apply, generatedLowerSet_apply, hT.iSup_mul]
  calc ⨆ i : ι, T (⨅ (i' : ι) (_ : i ≤ i'), FuzzyRel.hom q.fst (a i'))
        (⨆ j : κ, ⨅ (j' : κ) (_ : j ≤ j'), FuzzyRel.hom q.snd (b j'))
      = ⨆ k : ι × κ, T (⨅ (i' : ι) (_ : k.1 ≤ i'), FuzzyRel.hom q.fst (a i'))
          (⨅ (j' : κ) (_ : k.2 ≤ j'), FuzzyRel.hom q.snd (b j')) := by
        rw [iSup_congr fun _ ↦ hT.mul_iSup _ _]
        exact (iSup_prod (f := fun k : ι × κ ↦
          T (⨅ (i' : ι) (_ : k.1 ≤ i'), FuzzyRel.hom q.fst (a i'))
            (⨅ (j' : κ) (_ : k.2 ≤ j'), FuzzyRel.hom q.snd (b j')))).symm
    _ = ⨆ i : ι × κ, ⨅ (j : ι × κ) (_ : i ≤ j),
          T (FuzzyRel.hom q.fst (a j.1)) (FuzzyRel.hom q.snd (b j.2)) :=
        iSup_congr fun ⟨i, j⟩ ↦ by
          have : Nonempty {i' : ι // i ≤ i'} := ⟨⟨i, le_rfl⟩⟩
          have : Nonempty {j' : κ // j ≤ j'} := ⟨⟨j, le_rfl⟩⟩
          simp only [iInf_subtype']; rw [hT.iInf_mul_iInf]
          exact le_antisymm
            (le_iInf fun l ↦ iInf_le_of_le ⟨l.1.1, l.2.1⟩
              (iInf_le_of_le ⟨l.1.2, l.2.2⟩ le_rfl))
            (le_iInf fun i' ↦ le_iInf fun j' ↦
              iInf_le_of_le ⟨(i'.1, j'.1), i'.2, j'.2⟩ le_rfl)

/-- The external tensor product of two canonical ideals is a canonical ideal on
`FuzzyTensor T A B`. -/
theorem isCanonicalIdeal_tensor {A B : Type*} [FuzzyRel A] [FuzzyRel B] [IsFuzzyOrder T A]
    [IsFuzzyOrder T B] {α : FuzzyLowerSet T A} {β : FuzzyLowerSet T B}
    (hα : IsCanonicalIdeal T α) (hβ : IsCanonicalIdeal T β) :
    IsCanonicalIdeal T (α.tensor T β) := by
  obtain ⟨ι, _, hDirI, _, a, ha_fc, ha_gen⟩ := exists_forwardCauchy_of_isCanonicalIdeal hT hα
  obtain ⟨κ, _, hDirK, _, b, hb_fc, hb_gen⟩ := exists_forwardCauchy_of_isCanonicalIdeal hT hβ
  have : IsDirected (ι × κ) (· ≤ ·) := ⟨fun p q ↦
    let ⟨i, hi₁, hi₂⟩ := hDirI.directed p.1 q.1
    let ⟨j, hj₁, hj₂⟩ := hDirK.directed p.2 q.2
    ⟨(i, j), ⟨hi₁, hj₁⟩, ⟨hi₂, hj₂⟩⟩⟩
  rw [ha_gen, hb_gen, generatedLowerSet_tensor hT]
  exact isCanonicalIdeal_generatedLowerSet hT (isForwardCauchy_tensorProd hT ha_fc hb_fc)

/-- The external tensor product of two forward-Cauchy ideals in the same universe is a
forward-Cauchy ideal on `FuzzyTensor T A B`. -/
theorem isFuzzyIdeal_tensor {A B : Type u} [FuzzyRel A] [FuzzyRel B] [IsFuzzyOrder T A]
    [IsFuzzyOrder T B] {α : FuzzyLowerSet T A} {β : FuzzyLowerSet T B}
    (hα : IsFuzzyIdeal T hT α) (hβ : IsFuzzyIdeal T hT β) :
    IsFuzzyIdeal T hT (α.tensor T β) :=
  (isFuzzyIdeal_iff_isCanonicalIdeal hT _).mpr (isCanonicalIdeal_tensor hT
    ((isFuzzyIdeal_iff_isCanonicalIdeal hT α).mp hα)
    ((isFuzzyIdeal_iff_isCanonicalIdeal hT β).mp hβ))

end

section

variable (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {A B : Type*} [FuzzyRel A] [FuzzyRel B]
  [IsFuzzyOrder T A] [IsFuzzyOrder T B]
include hT

/-- External tensor product $\alpha \otimes \beta \in \mathcal{I}(A \otimes_T B)$. -/
@[expose] def FuzzyIdeal.tensor (α : FuzzyIdeal T A) (β : FuzzyIdeal T B) :
    FuzzyIdeal T (FuzzyTensor T A B) :=
  mk (α.toLowerSet.tensor T β.toLowerSet)
    (isCanonicalIdeal_tensor hT α.isCanonical β.isCanonical)

@[simp, grind =] lemma FuzzyIdeal.tensor_toLowerSet (α : FuzzyIdeal T A) (β : FuzzyIdeal T B) :
    (tensor T hT α β).toLowerSet = α.toLowerSet.tensor T β.toLowerSet := rfl

@[simp, grind =] lemma FuzzyIdeal.tensor_apply (α : FuzzyIdeal T A) (β : FuzzyIdeal T B)
    (p : FuzzyTensor T A B) : tensor T hT α β p = T (α p.fst) (β p.snd) := rfl

end

namespace FuzzyOrderHom

lemma tensor_hom_le_left {T : TNorm} {A B Z : Type*} [FuzzyRel A] [FuzzyRel B] [FuzzyRel Z]
    [IsFuzzyOrder T A] (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (a : A) (b₁ b₂ : B) :
    FuzzyRel.hom b₁ b₂ ≤
      FuzzyRel.hom (F (FuzzyTensor.of a b₁)) (F (FuzzyTensor.of a b₂)) :=
  (by rw [IsFuzzyOrder.hom_self (T := T) a, T.one_left] :
    FuzzyRel.hom b₁ b₂ = T (FuzzyRel.hom a a) (FuzzyRel.hom b₁ b₂)).symm ▸
    F.hom_le_hom (FuzzyTensor.of a b₁) (FuzzyTensor.of a b₂)

lemma tensor_hom_le_right {T : TNorm} {A B Z : Type*} [FuzzyRel A] [FuzzyRel B] [FuzzyRel Z]
    [IsFuzzyOrder T B] (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (b : B) (a₁ a₂ : A) :
    FuzzyRel.hom a₁ a₂ ≤
      FuzzyRel.hom (F (FuzzyTensor.of a₁ b)) (F (FuzzyTensor.of a₂ b)) :=
  (by rw [IsFuzzyOrder.hom_self (T := T) b, T.one_right] :
    FuzzyRel.hom a₁ a₂ = T (FuzzyRel.hom a₁ a₂) (FuzzyRel.hom b b)).symm ▸
    F.hom_le_hom (FuzzyTensor.of a₁ b) (FuzzyTensor.of a₂ b)

section

variable (T : TNorm) {A B Z : Type*} [FuzzyRel A] [FuzzyRel B] [FuzzyRel Z]

/-- Left-curried slice map $F(a, -) : B \to Z$. -/
@[expose] def curryLeft [IsFuzzyOrder T A] (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (a : A) :
    FuzzyOrderHom B Z :=
  ⟨fun b ↦ F (FuzzyTensor.of a b), fun b₁ b₂ ↦ tensor_hom_le_left F a b₁ b₂⟩

@[simp, grind =] lemma curryLeft_apply [IsFuzzyOrder T A]
    (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (a : A) (b : B) :
    F.curryLeft T a b = F (FuzzyTensor.of a b) := rfl

/-- Right-curried slice map $F(-, b) : A \to Z$. -/
@[expose] def curryRight [IsFuzzyOrder T B] (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (b : B) :
    FuzzyOrderHom A Z :=
  ⟨fun a ↦ F (FuzzyTensor.of a b), fun a₁ a₂ ↦ tensor_hom_le_right F b a₁ a₂⟩

@[simp, grind =] lemma curryRight_apply [IsFuzzyOrder T B]
    (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (b : B) (a : A) :
    F.curryRight T b a = F (FuzzyTensor.of a b) := rfl

end

lemma supSlice_hom_le {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {P Q Z : Type*} [FuzzyRel P]
    [FuzzyRel Q]
    [FuzzyRel Z] [IsFuzzyOrder T Z] [IsYonedaComplete T Z] (s : P → FuzzyOrderHom Q Z)
    (γ : FuzzyIdeal T Q) (hs : ∀ p₁ p₂ q, FuzzyRel.hom p₁ p₂ ≤ FuzzyRel.hom (s p₁ q) (s p₂ q))
    (p₁ p₂ : P) :
    FuzzyRel.hom p₁ p₂ ≤ FuzzyRel.hom (idealSup T ((s p₁).directImageIdeal T hT γ))
      (idealSup T ((s p₂).directImageIdeal T hT γ)) := by
  rw [(isWeightedSup_iff T hT γ.toLowerSet (s p₁)
    (idealSup T ((s p₁).directImageIdeal T hT γ))).mp (isFuzzySup_idealSup T _) _]
  refine le_iInf fun q ↦ (hT.le_resid_iff _ _ _).mpr ((T.mono (hs p₁ p₂ q) ?_).trans
    (IsFuzzyOrder.mul_hom_le (T := T) _ _ _))
  have hdir := (isFuzzySup_idealSup T ((s p₂).directImageIdeal T hT γ)).le_hom hT (s p₂ q)
  rw [directImageIdeal_toLowerSet, directImage_apply] at hdir
  exact (le_iSup_of_le q (by rw [IsFuzzyOrder.hom_self (T := T), T.one_right])).trans hdir

section

variable (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {A B Z : Type*} [FuzzyRel A] [FuzzyRel B]
  [FuzzyRel Z]
  [IsFuzzyOrder T A] [IsFuzzyOrder T B] [IsFuzzyOrder T Z] [IsYonedaComplete T Z]
include hT

/-- Slicewise weighted supremum map $a \mapsto \sup_\beta F(a, -)$. -/
@[expose] noncomputable def supLeft (F : FuzzyOrderHom (FuzzyTensor T A B) Z)
    (β : FuzzyIdeal T B) : FuzzyOrderHom A Z :=
  ⟨fun a ↦ idealSup T ((F.curryLeft T a).directImageIdeal T hT β),
    supSlice_hom_le hT (F.curryLeft T) β fun a₁ a₂ b ↦ tensor_hom_le_right F b a₁ a₂⟩

@[simp, grind =] lemma supLeft_apply (F : FuzzyOrderHom (FuzzyTensor T A B) Z)
    (β : FuzzyIdeal T B) (a : A) :
    F.supLeft T hT β a = idealSup T ((F.curryLeft T a).directImageIdeal T hT β) := rfl

/-- Slicewise weighted supremum map $b \mapsto \sup_\alpha F(-, b)$. -/
@[expose] noncomputable def supRight (F : FuzzyOrderHom (FuzzyTensor T A B) Z)
    (α : FuzzyIdeal T A) : FuzzyOrderHom B Z :=
  ⟨fun b ↦ idealSup T ((F.curryRight T b).directImageIdeal T hT α),
    supSlice_hom_le hT (F.curryRight T) α fun b₁ b₂ a ↦ tensor_hom_le_left F a b₁ b₂⟩

@[simp, grind =] lemma supRight_apply (F : FuzzyOrderHom (FuzzyTensor T A B) Z)
    (α : FuzzyIdeal T A) (b : B) :
    F.supRight T hT α b = idealSup T ((F.curryRight T b).directImageIdeal T hT α) := rfl

end

end FuzzyOrderHom

private lemma eq_of_hom_eq {T : TNorm} {Z : Type*} [FuzzyRel Z] [IsFuzzyOrder T Z] {lhs rhs : Z}
    (h : ∀ z : Z, FuzzyRel.hom lhs z = FuzzyRel.hom rhs z) : lhs = rhs :=
  IsFuzzyOrder.eq_of_hom_eq_one (T := T) (by rw [h rhs, IsFuzzyOrder.hom_self (T := T) rhs])
    (by rw [← h lhs, IsFuzzyOrder.hom_self (T := T) lhs])

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
include hT

/-- Fubini iterated weighted supremum identity (left-then-right). -/
theorem idealSup_tensor_eq_left {A B Z : Type*} [FuzzyRel A] [FuzzyRel B] [FuzzyRel Z]
    [IsFuzzyOrder T A] [IsFuzzyOrder T B] [IsFuzzyOrder T Z] [IsYonedaComplete T Z]
    (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (α : FuzzyIdeal T A) (β : FuzzyIdeal T B) :
    idealSup T (F.directImageIdeal T hT (FuzzyIdeal.tensor T hT α β)) =
      idealSup T ((F.supLeft T hT β).directImageIdeal T hT α) :=
  @eq_of_hom_eq T Z _ _ _ _ fun z ↦ by
  rw [(isWeightedSup_iff T hT (FuzzyIdeal.tensor T hT α β).toLowerSet F _).mp
      (isFuzzySup_idealSup T (F.directImageIdeal T hT _)) z,
    (isWeightedSup_iff T hT α.toLowerSet (F.supLeft T hT β) _).mp
      (isFuzzySup_idealSup T ((F.supLeft T hT β).directImageIdeal T hT _)) z]
  calc ⨅ p : FuzzyTensor T A B, T.resid (FuzzyIdeal.tensor T hT α β p) (FuzzyRel.hom (F p) z)
      = ⨅ q : A × B,
          T.resid (T (α q.1) (β q.2)) (FuzzyRel.hom (F (FuzzyTensor.of q.1 q.2)) z) :=
        Equiv.iInf_congr (FuzzyTensor.equivProd T A B) fun _ ↦ rfl
    _ = ⨅ a : A, ⨅ b : B,
          T.resid (T (α a) (β b)) (FuzzyRel.hom (F (FuzzyTensor.of a b)) z) := iInf_prod
    _ = ⨅ a : A, T.resid (α a) (FuzzyRel.hom (F.supLeft T hT β a) z) := iInf_congr fun a ↦ by
        rw [(isWeightedSup_iff T hT β.toLowerSet (F.curryLeft T a) (F.supLeft T hT β a)).mp
          (isFuzzySup_idealSup T _) z, hT.resid_iInf]
        exact iInf_congr fun b ↦ (hT.resid_resid_eq_mul_resid _ _ _).symm

/-- Fubini iterated weighted supremum identity (right-then-left). -/
theorem idealSup_tensor_eq_right {A B Z : Type*} [FuzzyRel A] [FuzzyRel B] [FuzzyRel Z]
    [IsFuzzyOrder T A] [IsFuzzyOrder T B] [IsFuzzyOrder T Z] [IsYonedaComplete T Z]
    (F : FuzzyOrderHom (FuzzyTensor T A B) Z) (α : FuzzyIdeal T A) (β : FuzzyIdeal T B) :
    idealSup T (F.directImageIdeal T hT (FuzzyIdeal.tensor T hT α β)) =
      idealSup T ((F.supRight T hT α).directImageIdeal T hT β) :=
  @eq_of_hom_eq T Z _ _ _ _ fun z ↦ by
  rw [(isWeightedSup_iff T hT (FuzzyIdeal.tensor T hT α β).toLowerSet F _).mp
      (isFuzzySup_idealSup T (F.directImageIdeal T hT _)) z,
    (isWeightedSup_iff T hT β.toLowerSet (F.supRight T hT α) _).mp
      (isFuzzySup_idealSup T ((F.supRight T hT α).directImageIdeal T hT _)) z]
  calc ⨅ p : FuzzyTensor T A B, T.resid (FuzzyIdeal.tensor T hT α β p) (FuzzyRel.hom (F p) z)
      = ⨅ q : A × B,
          T.resid (T (α q.1) (β q.2)) (FuzzyRel.hom (F (FuzzyTensor.of q.1 q.2)) z) :=
        Equiv.iInf_congr (FuzzyTensor.equivProd T A B) fun _ ↦ rfl
    _ = ⨅ b : B, ⨅ a : A,
          T.resid (T (α a) (β b)) (FuzzyRel.hom (F (FuzzyTensor.of a b)) z) := by
        rw [iInf_comm]
        exact iInf_prod (f := fun p : A × B ↦
          T.resid (T (α p.1) (β p.2)) (FuzzyRel.hom (F (FuzzyTensor.of p.1 p.2)) z))
    _ = ⨅ b : B, T.resid (β b) (FuzzyRel.hom (F.supRight T hT α b) z) := iInf_congr fun b ↦ by
        rw [(isWeightedSup_iff T hT α.toLowerSet (F.curryRight T b) (F.supRight T hT α b)).mp
          (isFuzzySup_idealSup T _) z, hT.resid_iInf]
        exact iInf_congr fun a ↦ by
          rw [T.comm (α a) (β b)]; exact (hT.resid_resid_eq_mul_resid _ _ _).symm

private lemma tendsto_of_isYonedaLimit {X ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {x : ι → X} (hx : IsForwardCauchy x) {c : X}
    (hc : IsYonedaLimit x c) (z : X) :
    Tendsto (fun j ↦ FuzzyRel.hom (x j) z) atTop (𝓝 (FuzzyRel.hom c z)) := by
  simpa only [← (isYonedaLimit_iff_isFuzzySup T hT hx c).mp hc z, FuzzyLowerSet.principal_apply]
    using tendsto_apply_of_isForwardCauchy hT hx (FuzzyLowerSet.principal T z)

private lemma tendsto_of_isFuzzySup {X ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {x : ι → X} (hx : IsForwardCauchy x) {c : X}
    (hc : IsFuzzySup T (generatedLowerSet T hT x) c) (z : X) :
    Tendsto (fun j ↦ FuzzyRel.hom (x j) z) atTop (𝓝 (FuzzyRel.hom c z)) :=
  tendsto_of_isYonedaLimit hT hx ((isYonedaLimit_iff_isFuzzySup T hT hx c).mpr hc) z

private lemma tendsto_hom_of_gen {X ι : Type*} [FuzzyRel X] [IsFuzzyOrder T X] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {x : ι → X} (hx : IsForwardCauchy x)
    {φ : FuzzyLowerSet T X} (hgen : φ = generatedLowerSet T hT x) (z : X) :
    Tendsto (fun j ↦ FuzzyRel.hom (x j) z) atTop
      (𝓝 (FuzzyLowerSet.subdeg φ (FuzzyLowerSet.principal T z))) := by
  simpa only [hgen, FuzzyLowerSet.principal_apply] using
    tendsto_apply_of_isForwardCauchy hT hx (FuzzyLowerSet.principal T z)

omit hT in
private lemma isForwardCauchy_proj {A B ι : Type*} [FuzzyRel A] [FuzzyRel B] [Preorder ι]
    (π : A → B) (hπ : ∀ x y : A, FuzzyRel.hom x y ≤ FuzzyRel.hom (π x) (π y))
    {p : ι → A} (hp : IsForwardCauchy p) : IsForwardCauchy (fun i ↦ π (p i)) := by
  rw [isForwardCauchy_iff_forall_lt] at hp ⊢; intro r hr; obtain ⟨i, hi⟩ := hp r hr
  exact ⟨i, fun j k hij hjk ↦ (hi j k hij hjk).trans_le (hπ (p j) (p k))⟩

/-- The $T$-tensor product of two Yoneda-complete $T$-fuzzy ordered sets is Yoneda complete. -/
lemma instIsYonedaCompleteFuzzyTensor {A B : Type*} [FuzzyRel A] [FuzzyRel B] [IsFuzzyOrder T A]
    [IsFuzzyOrder T B] [IsYonedaComplete T A] [IsYonedaComplete T B] :
    IsYonedaComplete T (FuzzyTensor T A B) := ⟨fun γ ↦ by
  obtain ⟨ι, _, _, _, p, hp_fc, hp_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT γ.isCanonical
  have hf := isForwardCauchy_proj (fun q : FuzzyTensor T A B ↦ q.fst)
    (fun _ _ ↦ T.le_left _ _) hp_fc
  have hs := isForwardCauchy_proj (fun q : FuzzyTensor T A B ↦ q.snd)
    (fun _ _ ↦ T.le_right _ _) hp_fc
  obtain ⟨aInf, haInf⟩ := IsYonedaComplete.exists_isYonedaLimit hT hf
  obtain ⟨bInf, hbInf⟩ := IsYonedaComplete.exists_isYonedaLimit hT hs
  exact ⟨FuzzyTensor.of aInf bInf, fun z ↦ tendsto_nhds_unique (hT.tendsto_mul
    (tendsto_of_isYonedaLimit hT hf haInf z.fst) (tendsto_of_isYonedaLimit hT hs hbInf z.snd))
    (tendsto_hom_of_gen hT hp_fc hp_gen z)⟩⟩

/-- Coordinatewise ideal suprema in `FuzzyTensor T A B`. -/
theorem idealSup_fuzzyTensor {A B : Type*} [FuzzyRel A] [FuzzyRel B] [IsFuzzyOrder T A]
    [IsFuzzyOrder T B] [IsYonedaComplete T A] [IsYonedaComplete T B]
    [IsYonedaComplete T (FuzzyTensor T A B)] (α : FuzzyIdeal T A) (β : FuzzyIdeal T B) :
    idealSup T (FuzzyIdeal.tensor T hT α β) = FuzzyTensor.of (idealSup T α) (idealSup T β) := by
  obtain ⟨ι, _, hDirI, _, a, ha_fc, ha_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT α.isCanonical
  obtain ⟨κ, _, hDirK, _, b, hb_fc, hb_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT β.isCanonical
  have : IsDirected (ι × κ) (· ≤ ·) := ⟨fun p q ↦
    let ⟨i, hi₁, hi₂⟩ := hDirI.directed p.1 q.1
    let ⟨j, hj₁, hj₂⟩ := hDirK.directed p.2 q.2
    ⟨(i, j), ⟨hi₁, hj₁⟩, ⟨hi₂, hj₂⟩⟩⟩
  let p : ι × κ → FuzzyTensor T A B := fun k ↦ FuzzyTensor.of (a k.1) (b k.2)
  have hp_gen : (FuzzyIdeal.tensor T hT α β).toLowerSet = generatedLowerSet T hT p := by
    rw [FuzzyIdeal.tensor_toLowerSet, ha_gen, hb_gen, generatedLowerSet_tensor hT]
  refine idealSup_eq_of_isFuzzySup fun z ↦ tendsto_nhds_unique (hT.tendsto_mul
    ((tendsto_of_isFuzzySup hT ha_fc (ha_gen ▸ isFuzzySup_idealSup T α) z.fst).comp
      (Filter.tendsto_atTop_atTop.mpr fun i₀ ↦
        ⟨(i₀, Classical.arbitrary κ), fun _ hk ↦ (Prod.le_def.mp hk).1⟩))
    ((tendsto_of_isFuzzySup hT hb_fc (hb_gen ▸ isFuzzySup_idealSup T β) z.snd).comp
      (Filter.tendsto_atTop_atTop.mpr fun j₀ ↦
        ⟨(Classical.arbitrary ι, j₀), fun _ hk ↦ (Prod.le_def.mp hk).2⟩)))
    (tendsto_hom_of_gen hT (isForwardCauchy_tensorProd hT ha_fc hb_fc) hp_gen z)

end

end ExternalIdealSuprema

section PointwiseCompleteness

private lemma isFuzzySup_prod_of_nets {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X Y ι : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {p : ι → X × Y} (hp_fc : IsForwardCauchy p)
    {c₁ : X} {c₂ : Y} (hc₁ : IsYonedaLimit (fun i ↦ (p i).1) c₁)
    (hc₂ : IsYonedaLimit (fun i ↦ (p i).2) c₂) :
    IsFuzzySup T (generatedLowerSet T hT p) (c₁, c₂) :=
  fun z ↦ tendsto_nhds_unique ((tendsto_of_isYonedaLimit hT
    (isForwardCauchy_proj Prod.fst (fun _ _ ↦ min_le_left _ _) hp_fc) hc₁ z.1).min
    (tendsto_of_isYonedaLimit hT
      (isForwardCauchy_proj Prod.snd (fun _ _ ↦ min_le_right _ _) hp_fc) hc₂ z.2))
    (tendsto_hom_of_gen hT hp_fc rfl z)

private lemma subdeg_directImage_eq_iSup_iInf {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X Y ι : Type*}
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [Preorder ι]
    [IsDirected ι (· ≤ ·)] {p : ι → X} (hp_fc : IsForwardCauchy p)
    {φ : FuzzyIdeal T X} (hp_gen : φ.toLowerSet = generatedLowerSet T hT p)
    (f : FuzzyOrderHom X Y) (z : Y) :
    FuzzyLowerSet.subdeg (f.directImageIdeal T hT φ).toLowerSet (FuzzyLowerSet.principal T z) =
      ⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom (f (p j)) z := by
  rw [FuzzyOrderHom.directImageIdeal_toLowerSet, FuzzyOrderHom.subdeg_directImage T hT]
  simpa only [FuzzyIdeal.toLowerSet_apply, hp_gen, FuzzyOrderHom.inverseImage_apply,
    FuzzyLowerSet.principal_apply] using (iSup_iInf_eq_subdeg_of_isForwardCauchy hT hp_fc
      (f.inverseImage T (FuzzyLowerSet.principal T z))).symm

private lemma directImageIdeal_comp_eq {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {A B C : Type*}
    [FuzzyRel A] [FuzzyRel B] [FuzzyRel C] [IsFuzzyOrder T B] [IsFuzzyOrder T C]
    (g : FuzzyOrderHom B C) (f : FuzzyOrderHom A B) (φ : FuzzyIdeal T A) :
    (g.comp f).directImageIdeal T hT φ = g.directImageIdeal T hT (f.directImageIdeal T hT φ) :=
  FuzzyIdeal.ext
    (by simp only [FuzzyOrderHom.directImageIdeal_toLowerSet, FuzzyOrderHom.directImage_comp])

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
  [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsYonedaComplete T X] [IsYonedaComplete T Y]
include hT

/-- The Cartesian product of two Yoneda-complete $T$-fuzzy ordered sets is Yoneda complete. -/
lemma instIsYonedaCompleteProd : IsYonedaComplete T (X × Y) := ⟨fun ψ ↦ by
  obtain ⟨ι, _, _, _, p, hp_fc, hp_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT ψ.isCanonical
  obtain ⟨c₁, hc₁⟩ := IsYonedaComplete.exists_isYonedaLimit hT
    (isForwardCauchy_proj Prod.fst (fun _ _ ↦ min_le_left _ _) hp_fc)
  obtain ⟨c₂, hc₂⟩ := IsYonedaComplete.exists_isYonedaLimit hT
    (isForwardCauchy_proj Prod.snd (fun _ _ ↦ min_le_right _ _) hp_fc)
  exact ⟨(c₁, c₂), by simpa only [FuzzyIdeal.toLowerSet_apply, hp_gen] using
    isFuzzySup_prod_of_nets hT hp_fc hc₁ hc₂⟩⟩

/-- Ideal suprema in a Cartesian product are computed coordinatewise via direct images. -/
theorem idealSup_prod [IsYonedaComplete T (X × Y)] (ψ : FuzzyIdeal T (X × Y)) :
    idealSup T ψ = (idealSup T (FuzzyOrderHom.fst.directImageIdeal T hT ψ),
      idealSup T (FuzzyOrderHom.snd.directImageIdeal T hT ψ)) := by
  obtain ⟨ι, _, _, _, p, hp_fc, hp_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT ψ.isCanonical
  obtain ⟨c₁, hc₁⟩ := IsYonedaComplete.exists_isYonedaLimit hT
    (isForwardCauchy_proj Prod.fst (fun _ _ ↦ min_le_left _ _) hp_fc)
  obtain ⟨c₂, hc₂⟩ := IsYonedaComplete.exists_isYonedaLimit hT
    (isForwardCauchy_proj Prod.snd (fun _ _ ↦ min_le_right _ _) hp_fc)
  have heq : idealSup T ψ = (c₁, c₂) := idealSup_eq_of_isFuzzySup
    (by simpa only [FuzzyIdeal.toLowerSet_apply, hp_gen] using
      isFuzzySup_prod_of_nets hT hp_fc hc₁ hc₂)
  refine Prod.ext (idealSup_eq_of_isFuzzySup fun z₁ ↦ ?_).symm
    (idealSup_eq_of_isFuzzySup fun z₂ ↦ ?_).symm
  · rw [subdeg_directImage_eq_iSup_iInf hT hp_fc hp_gen FuzzyOrderHom.fst z₁, heq]
    exact hc₁ z₁
  · rw [subdeg_directImage_eq_iSup_iInf hT hp_fc hp_gen FuzzyOrderHom.snd z₂, heq]
    exact hc₂ z₂

/-- First projection commutes with `idealSup`. -/
theorem fst_idealSup [IsYonedaComplete T (X × Y)] (ψ : FuzzyIdeal T (X × Y)) :
    (idealSup T ψ).1 = idealSup T (FuzzyOrderHom.fst.directImageIdeal T hT ψ) :=
  congrArg Prod.fst (idealSup_prod hT ψ)

/-- Second projection commutes with `idealSup`. -/
theorem snd_idealSup [IsYonedaComplete T (X × Y)] (ψ : FuzzyIdeal T (X × Y)) :
    (idealSup T ψ).2 = idealSup T (FuzzyOrderHom.snd.directImageIdeal T hT ψ) :=
  congrArg Prod.snd (idealSup_prod hT ψ)

/-- First projection `FuzzyOrderHom.fst` is Yoneda continuous. -/
theorem isYonedaContinuous_fst :
    IsYonedaContinuous T (FuzzyOrderHom.fst : FuzzyOrderHom (X × Y) X) := by
  let _ := instIsYonedaCompleteProd hT (X := X) (Y := Y)
  rw [isYonedaContinuous_iff_idealSup hT]; exact fst_idealSup hT

/-- Second projection `FuzzyOrderHom.snd` is Yoneda continuous. -/
theorem isYonedaContinuous_snd :
    IsYonedaContinuous T (FuzzyOrderHom.snd : FuzzyOrderHom (X × Y) Y) := by
  let _ := instIsYonedaCompleteProd hT (X := X) (Y := Y)
  rw [isYonedaContinuous_iff_idealSup hT]; exact snd_idealSup hT

end

/-- Pairing of two Yoneda-continuous maps into a Cartesian product is Yoneda continuous. -/
theorem isYonedaContinuous_prodMk {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {Z X Y : Type*}
    [FuzzyRel Z]
    [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T Z] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    [IsYonedaComplete T Z] [IsYonedaComplete T X] [IsYonedaComplete T Y] {f : FuzzyOrderHom Z X}
    {g : FuzzyOrderHom Z Y} (hf : IsYonedaContinuous T f) (hg : IsYonedaContinuous T g) :
    IsYonedaContinuous T (FuzzyOrderHom.prodMk f g) := by
  let _ := instIsYonedaCompleteProd hT (X := X) (Y := Y)
  rw [isYonedaContinuous_iff_idealSup hT]; intro φ; rw [idealSup_prod hT]; refine Prod.ext ?_ ?_
  · rw [FuzzyOrderHom.prodMk_apply, (isYonedaContinuous_iff_idealSup hT f).mp hf φ,
      ← directImageIdeal_comp_eq hT FuzzyOrderHom.fst (f.prodMk g) φ]; rfl
  · rw [FuzzyOrderHom.prodMk_apply, (isYonedaContinuous_iff_idealSup hT g).mp hg φ,
      ← directImageIdeal_comp_eq hT FuzzyOrderHom.snd (f.prodMk g) φ]; rfl

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
  [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsYonedaComplete T Y]
include hT

private noncomputable def pointwiseContSup (ρ : FuzzyIdeal T (FuzzyContHom T X Y)) :
    FuzzyContHom T X Y :=
  let s : FuzzyOrderHom X Y :=
    { toFun := fun x ↦ idealSup T ((FuzzyContHom.evalAt T X Y x).directImageIdeal T hT ρ)
      hom_le_hom' := FuzzyOrderHom.supSlice_hom_le hT (FuzzyContHom.evalAt T X Y) ρ
        fun x x' h ↦ h.hom_le_hom x x' }
  FuzzyContHom.mk s fun φ c hc z ↦ by
    rw [(isWeightedSup_iff T hT ρ.toLowerSet (FuzzyContHom.evalAt T X Y c) (s c)).mp
      (isFuzzySup_idealSup T _) z]
    calc ⨅ h : FuzzyContHom T X Y, T.resid (ρ h) (FuzzyRel.hom (h c) z)
        = ⨅ h : FuzzyContHom T X Y,
            T.resid (ρ h) (⨅ x : X, T.resid (φ x) (FuzzyRel.hom (h x) z)) :=
          iInf_congr fun h ↦ congrArg (T.resid (ρ.toLowerSet h)) (h.isContinuous φ c hc z)
      _ = ⨅ x : X,
            T.resid (φ x) (⨅ h : FuzzyContHom T X Y, T.resid (ρ h) (FuzzyRel.hom (h x) z)) := by
          simp_rw [hT.resid_iInf]; rw [iInf_comm]
          exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ hT.resid_comm _ _ _
      _ = ⨅ x : X, T.resid (φ x) (FuzzyRel.hom (s x) z) := iInf_congr fun x ↦
          congrArg (T.resid (φ.toLowerSet x))
            ((isWeightedSup_iff T hT ρ.toLowerSet (FuzzyContHom.evalAt T X Y x) (s x)).mp
              (isFuzzySup_idealSup T _) z).symm

private lemma isFuzzySup_pointwiseContSup (ρ : FuzzyIdeal T (FuzzyContHom T X Y)) :
    IsFuzzySup T ρ.toLowerSet (pointwiseContSup hT ρ) := fun g ↦ by
  rw [fuzzyContHom_hom_apply]
  calc _ = ⨅ x : X, ⨅ h : FuzzyContHom T X Y, T.resid (ρ h) (FuzzyRel.hom (h x) (g x)) :=
        iInf_congr fun x ↦ (isWeightedSup_iff T hT ρ.toLowerSet (FuzzyContHom.evalAt T X Y x)
          (pointwiseContSup hT ρ x)).mp (isFuzzySup_idealSup T _) (g x)
    _ = _ := by rw [iInf_comm]; exact iInf_congr fun h ↦ (hT.resid_iInf (ρ h) _).symm

/-- The continuous function space `[X, Y]_I` is Yoneda complete whenever `Y` is Yoneda complete. -/
lemma instIsYonedaCompleteFuzzyContHom : IsYonedaComplete T (FuzzyContHom T X Y) :=
  ⟨fun ρ ↦ ⟨pointwiseContSup hT ρ, isFuzzySup_pointwiseContSup hT ρ⟩⟩

/-- Pointwise formula for ideal suprema in `FuzzyContHom T X Y`. -/
theorem idealSup_fuzzyContHom [IsYonedaComplete T (FuzzyContHom T X Y)]
    (ρ : FuzzyIdeal T (FuzzyContHom T X Y)) (x : X) :
    idealSup T ρ x = idealSup T ((FuzzyContHom.evalAt T X Y x).directImageIdeal T hT ρ) := by
  rw [idealSup_eq_of_isFuzzySup (isFuzzySup_pointwiseContSup hT ρ)]; rfl

end

/-- Pointwise evaluation `FuzzyContHom.evalAt T X Y x` is Yoneda continuous. -/
theorem isYonedaContinuous_evalAt (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (X Y : Type*)
    [FuzzyRel X]
    [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsYonedaComplete T Y] (x : X) :
    IsYonedaContinuous T (FuzzyContHom.evalAt T X Y x) := by
  let _ := instIsYonedaCompleteFuzzyContHom hT (X := X) (Y := Y)
  rw [isYonedaContinuous_iff_idealSup hT]; exact fun ρ ↦ idealSup_fuzzyContHom hT ρ x

/-- Pointwise evaluation at $x \in X$ as a Yoneda-continuous map $[X, Y]_{\mathcal{I}} \to Y$. -/
@[expose] noncomputable def FuzzyContHom.evalAtCont (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    (X Y : Type*) [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    [IsYonedaComplete T Y] (x : X) : FuzzyContHom T (FuzzyContHom T X Y) Y :=
  mk (evalAt T X Y x) (isYonedaContinuous_evalAt T hT X Y x)

@[simp, grind =] lemma FuzzyContHom.evalAtCont_toOrderHom (T : TNorm)
  (hT : PaperLib.TNorm.IsContinuous T)
    (X Y : Type*) [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    [IsYonedaComplete T Y] (x : X) : (evalAtCont T hT X Y x).toOrderHom = evalAt T X Y x := rfl

@[simp, grind =] lemma FuzzyContHom.evalAtCont_apply (T : TNorm)
  (hT : PaperLib.TNorm.IsContinuous T)
    {X Y : Type*} [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
    [IsYonedaComplete T Y] (x : X) (f : FuzzyContHom T X Y) : evalAtCont T hT X Y x f = f x := rfl

namespace FuzzyOrderHom

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X' X Y Z : Type*} [FuzzyRel X']
  [FuzzyRel X]
  [FuzzyRel Y] [FuzzyRel Z] [IsFuzzyOrder T X'] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
  [IsFuzzyOrder T Z]
include hT

/-- Precomposition $(-) \circ g : [X, Y]_{\mathcal{I}} \to [X', Y]_{\mathcal{I}}$. -/
@[expose] noncomputable def precomp (g : FuzzyContHom T X' X) :
    FuzzyOrderHom (FuzzyContHom T X Y) (FuzzyContHom T X' Y) where
  toFun f := f.comp hT g; hom_le_hom' _ _ := le_iInf fun x' ↦ iInf_le _ (g x')

@[simp, grind =] lemma precomp_apply (g : FuzzyContHom T X' X) (f : FuzzyContHom T X Y) :
    precomp hT g f = f.comp hT g := rfl

/-- Postcomposition $h \circ (-) : [X, Y]_{\mathcal{I}} \to [X, Z]_{\mathcal{I}}$. -/
@[expose] noncomputable def postcomp (h : FuzzyContHom T Y Z) :
    FuzzyOrderHom (FuzzyContHom T X Y) (FuzzyContHom T X Z) where
  toFun f := h.comp hT f
  hom_le_hom' f₁ f₂ := le_iInf fun x ↦ (iInf_le _ x).trans (h.hom_le_hom (f₁ x) (f₂ x))

@[simp, grind =] lemma postcomp_apply (h : FuzzyContHom T Y Z) (f : FuzzyContHom T X Y) :
    postcomp hT h f = h.comp hT f := rfl

end

/-- Full evaluation map $\mathrm{ev} : [X, Y]_{\mathcal{I}} \otimes_T X \to Y$. -/
@[expose] def eval (T : TNorm) (X Y : Type*) [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X]
    [IsFuzzyOrder T Y] : FuzzyOrderHom (FuzzyTensor T (FuzzyContHom T X Y) X) Y where
  toFun p := p.fst p.snd
  hom_le_hom' p q := (tensor_hom_apply p q).symm ▸
    ((T.mono (iInf_le _ p.snd) (q.fst.hom_le_hom p.snd q.snd)).trans
      (IsFuzzyOrder.mul_hom_le (T := T) _ _ _))

@[simp, grind =] lemma eval_apply (T : TNorm) {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]
    [IsFuzzyOrder T X] [IsFuzzyOrder T Y] (p : FuzzyTensor T (FuzzyContHom T X Y) X) :
    eval T X Y p = p.fst p.snd := rfl

end FuzzyOrderHom

/-- Precomposition along a Yoneda-continuous map is Yoneda continuous on $[X, Y]_{\mathcal{I}}$. -/
theorem isYonedaContinuous_precomp {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X' X Y : Type*}
    [FuzzyRel X'] [FuzzyRel X] [FuzzyRel Y] [IsFuzzyOrder T X'] [IsFuzzyOrder T X]
    [IsFuzzyOrder T Y] [IsYonedaComplete T Y] (g : FuzzyContHom T X' X) :
    IsYonedaContinuous T (FuzzyOrderHom.precomp hT g (Y := Y)) := by
  let _ := instIsYonedaCompleteFuzzyContHom hT (X := X) (Y := Y)
  let _ := instIsYonedaCompleteFuzzyContHom hT (X := X') (Y := Y)
  rw [isYonedaContinuous_iff_idealSup hT]; intro ρ; ext x'
  rw [FuzzyOrderHom.precomp_apply, FuzzyContHom.comp_apply, idealSup_fuzzyContHom hT,
    idealSup_fuzzyContHom hT, ← directImageIdeal_comp_eq]; rfl

/-- Postcomposition along a Yoneda-continuous map is Yoneda continuous on $[X, Y]_{\mathcal{I}}$. -/
theorem isYonedaContinuous_postcomp {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y Z : Type*}
    [FuzzyRel X]
    [FuzzyRel Y] [FuzzyRel Z] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsFuzzyOrder T Z]
    [IsYonedaComplete T Y] [IsYonedaComplete T Z] (h : FuzzyContHom T Y Z) :
    IsYonedaContinuous T (FuzzyOrderHom.postcomp hT h (X := X)) := by
  let _ := instIsYonedaCompleteFuzzyContHom hT (X := X) (Y := Y)
  let _ := instIsYonedaCompleteFuzzyContHom hT (X := X) (Y := Z)
  rw [isYonedaContinuous_iff_idealSup hT]; intro ρ; ext x
  rw [FuzzyOrderHom.postcomp_apply, FuzzyContHom.comp_apply, idealSup_fuzzyContHom hT,
    idealSup_fuzzyContHom hT]
  change h.toOrderHom (idealSup T _) = _
  rw [(isYonedaContinuous_iff_idealSup hT h.toOrderHom).mp h.isContinuous]
  exact congrArg (idealSup T) ((directImageIdeal_comp_eq hT h.toOrderHom
    (FuzzyContHom.evalAt T X Y x) ρ).symm.trans (directImageIdeal_comp_eq hT
    (FuzzyContHom.evalAt T X Z x) (FuzzyOrderHom.postcomp hT h (X := X)) ρ))

private lemma iSup_unitInterval_lt_one : (⨆ r : {r : unitInterval // r < 1}, r.1) = 1 := by
  refine le_antisymm (iSup_le fun _ ↦ le_one') ?_; by_contra hnot
  set s := ⨆ r : {r : unitInterval // r < 1}, r.1
  have hs : (s : ℝ) < 1 := lt_of_le_of_ne le_one' fun h1 ↦ hnot (Subtype.ext h1).symm.le
  let m : unitInterval := ⟨((s : ℝ) + 1) / 2, by linarith [s.2.1], by linarith⟩
  exact absurd ((Subtype.coe_lt_coe.mp (by dsimp [m]; linarith) : s < m).trans_le
    (le_iSup (fun r : {r : unitInterval // r < 1} ↦ r.1)
      ⟨m, Subtype.coe_lt_coe.mp (by dsimp [m]; linarith)⟩))
    (lt_irrefl s)

/-- Full evaluation `FuzzyOrderHom.eval` on $[X, Y]_{\mathcal{I}} \otimes_T X$ is Yoneda
continuous. -/
theorem isYonedaContinuous_eval (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (X Y : Type*)
    [FuzzyRel X]
    [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsYonedaComplete T X]
    [IsYonedaComplete T Y] : IsYonedaContinuous T (FuzzyOrderHom.eval T X Y) := by
  let _ := instIsYonedaCompleteFuzzyContHom hT (X := X) (Y := Y)
  let _ := instIsYonedaCompleteFuzzyTensor hT (A := FuzzyContHom T X Y) (B := X)
  rw [isYonedaContinuous_iff_idealSup hT]; intro γ
  obtain ⟨ι, _, _, _, p, hp_fc, hp_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT γ.isCanonical
  let h : ι → FuzzyContHom T X Y := fun i ↦ (p i).fst; let x : ι → X := fun i ↦ (p i).snd
  have hh_fc := isForwardCauchy_proj (fun q : FuzzyTensor T (FuzzyContHom T X Y) X ↦ q.fst)
    (fun _ _ ↦ T.le_left _ _) hp_fc
  have hx_fc := isForwardCauchy_proj (fun q : FuzzyTensor T (FuzzyContHom T X Y) X ↦ q.snd)
    (fun _ _ ↦ T.le_right _ _) hp_fc
  let hInf := idealSup T (FuzzyIdeal.ofGenerated T hT hh_fc)
  let xInf := idealSup T (FuzzyIdeal.ofGenerated T hT hx_fc)
  have hc_sup : idealSup T γ = FuzzyTensor.of hInf xInf := idealSup_eq_of_isFuzzySup fun z ↦
    tendsto_nhds_unique (hT.tendsto_mul
      (tendsto_of_isFuzzySup hT hh_fc
        (isFuzzySup_idealSup T (FuzzyIdeal.ofGenerated T hT hh_fc)) z.fst)
      (tendsto_of_isFuzzySup hT hx_fc
        (isFuzzySup_idealSup T (FuzzyIdeal.ofGenerated T hT hx_fc)) z.snd))
      (tendsto_hom_of_gen hT hp_fc hp_gen z)
  rw [hc_sup, FuzzyOrderHom.eval_apply]; refine (idealSup_eq_of_isFuzzySup fun z ↦ ?_).symm
  have hsub := subdeg_directImage_eq_iSup_iInf hT hp_fc hp_gen (FuzzyOrderHom.eval T X Y) z
  rw [FuzzyOrderHom.directImageIdeal_toLowerSet] at hsub ⊢; rw [hsub]; refine le_antisymm ?_ ?_
  · have hle_p : (FuzzyOrderHom.eval T X Y).directImage T hT γ.toLowerSet ≤
        FuzzyLowerSet.principal T (hInf xInf) := fun y ↦ by
      rw [FuzzyOrderHom.directImage_apply, FuzzyLowerSet.principal_apply]
      refine iSup_le fun q ↦ ?_
      refine (T.mono (hc_sup ▸ (isFuzzySup_idealSup T γ).le_hom hT q) le_rfl).trans ?_
      rw [T.comm]
      exact (T.mono le_rfl ((FuzzyOrderHom.eval T X Y).hom_le_hom q _)).trans
        (IsFuzzyOrder.mul_hom_le (T := T) y _ _)
    have hsub' := FuzzyLowerSet.subdeg_antitone_left hT hle_p (FuzzyLowerSet.principal T z)
    rwa [FuzzyLowerSet.subdeg_principal_principal hT, hsub] at hsub'
  · have hhInf : FuzzyRel.hom (hInf xInf) z =
        ⨆ k : ι, ⨅ (j : ι) (_ : k ≤ j), FuzzyRel.hom (h j xInf) z := by
      have hev := (isYonedaContinuous_iff_idealSup hT _).mp
        (isYonedaContinuous_evalAt T hT X Y xInf) (FuzzyIdeal.ofGenerated T hT hh_fc)
      have hsup := isFuzzySup_idealSup T ((FuzzyContHom.evalAt T X Y xInf).directImageIdeal T hT
        (FuzzyIdeal.ofGenerated T hT hh_fc)) z
      rw [← hev, FuzzyContHom.evalAt_apply] at hsup
      exact hsup.trans (subdeg_directImage_eq_iSup_iInf hT hh_fc rfl _ z)
    have hxj : ∀ j : ι, FuzzyRel.hom (h j xInf) z =
        ⨆ m : ι, ⨅ (l : ι) (_ : m ≤ l), FuzzyRel.hom (h j (x l)) z := fun j ↦ by
      have hsup := (isYonedaContinuous_iff_idealSup hT (h j).toOrderHom).mp (h j).isContinuous
        (FuzzyIdeal.ofGenerated T hT hx_fc)
      have hev := isFuzzySup_idealSup T
        ((h j).toOrderHom.directImageIdeal T hT (FuzzyIdeal.ofGenerated T hT hx_fc)) z
      rw [← hsup] at hev; exact hev.trans (subdeg_directImage_eq_iSup_iInf hT hx_fc rfl _ z)
    refine iSup_le fun i ↦ ?_; set L := ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom (h j (x j)) z
    calc L = T 1 L := (T.one_left L).symm
      _ = ⨆ r : {r : unitInterval // r < 1}, T r.1 L := by
          rw [← hT.iSup_mul _ L, iSup_unitInterval_lt_one]
      _ ≤ FuzzyRel.hom (hInf xInf) z := iSup_le fun ⟨r, hr⟩ ↦ by
          obtain ⟨k₀, hk₀⟩ := (isForwardCauchy_iff_forall_lt h).mp hh_fc r hr
          obtain ⟨k, hik, hk₀k⟩ := directed_of (· ≤ ·) i k₀; rw [hhInf]
          refine le_iSup_of_le k (le_iInf fun j ↦ le_iInf fun hkj ↦ ?_)
          rw [hxj j]; refine le_iSup_of_le j (le_iInf fun l ↦ le_iInf fun hjl ↦ ?_)
          exact (T.mono (hk₀ j l (hk₀k.trans hkj) hjl).le
            (iInf₂_le l (hik.trans (hkj.trans hjl)))).trans
            ((T.mono (iInf_le _ (x l)) le_rfl).trans (IsFuzzyOrder.mul_hom_le (T := T) _ _ _))

private lemma isYonedaLimit_tensor_proj_fst {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {A B ι : Type*}
    [FuzzyRel A] [FuzzyRel B] [IsFuzzyOrder T A] [IsFuzzyOrder T B] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {p : ι → FuzzyTensor T A B}
    (hp_fc : IsForwardCauchy p) {c : FuzzyTensor T A B}
    (hc : IsFuzzySup T (generatedLowerSet T hT p) c) :
    IsYonedaLimit (fun i ↦ (p i).fst) c.fst := fun a' ↦ by
  have ha_fc := isForwardCauchy_proj (fun q : FuzzyTensor T A B ↦ q.fst)
    (fun _ _ ↦ T.le_left _ _) hp_fc
  have hb_fc := isForwardCauchy_proj (fun q : FuzzyTensor T A B ↦ q.snd)
    (fun _ _ ↦ T.le_right _ _) hp_fc
  have ha_t : Tendsto (fun j ↦ FuzzyRel.hom (p j).fst a') atTop
      (𝓝 (⨆ i : ι, ⨅ (j : ι) (_ : i ≤ j), FuzzyRel.hom (p j).fst a')) := by
    rw [iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT ha_fc]
    exact tendsto_apply_of_isForwardCauchy hT ha_fc (FuzzyLowerSet.principal T a')
  have hb_t : Tendsto (fun j ↦ FuzzyRel.hom (p j).snd c.snd) atTop (𝓝 1) := by
    have hsup := hc c
    rw [IsFuzzyOrder.hom_self (T := T) c,
      ← iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT hp_fc] at hsup
    rw [← le_antisymm le_one'
        (hsup ▸ iSup_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ T.le_right _ _),
      iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT hb_fc]
    exact tendsto_apply_of_isForwardCauchy hT hb_fc (FuzzyLowerSet.principal T c.snd)
  simpa only [T.one_right] using (tendsto_nhds_unique (hT.tendsto_mul ha_t hb_t) (by
    simpa only [tensor_hom_apply, IsFuzzyOrder.hom_self (T := T) c.snd, T.one_right] using
      tendsto_of_isFuzzySup hT hp_fc hc (FuzzyTensor.of a' c.snd))).symm

private lemma isYonedaLimit_tensor_proj_snd {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {A B ι : Type*}
    [FuzzyRel A] [FuzzyRel B] [IsFuzzyOrder T A] [IsFuzzyOrder T B] [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] {p : ι → FuzzyTensor T A B}
    (hp_fc : IsForwardCauchy p) {c : FuzzyTensor T A B}
    (hc : IsFuzzySup T (generatedLowerSet T hT p) c) :
    IsYonedaLimit (fun i ↦ (p i).snd) c.snd := by
  let q : ι → FuzzyTensor T B A := fun i ↦ FuzzyTensor.of (p i).snd (p i).fst
  have hq_fc : IsForwardCauchy q :=
    isForwardCauchy_proj (fun r : FuzzyTensor T A B ↦ FuzzyTensor.of r.snd r.fst)
      (fun _ _ ↦ by rw [tensor_hom_apply, tensor_hom_apply, T.comm]) hp_fc
  exact isYonedaLimit_tensor_proj_fst hT hq_fc (c := FuzzyTensor.of c.snd c.fst) fun z ↦ by
    have h := hc (FuzzyTensor.of z.snd z.fst)
    rw [← iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT hp_fc] at h
    rw [← iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT hq_fc]
    simpa only [q, tensor_hom_apply, T.comm] using h

/-- Tensor product of two Yoneda-continuous maps is Yoneda continuous. -/
theorem isYonedaContinuous_tensorMap {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {A A' B B' : Type*}
    [FuzzyRel A] [FuzzyRel A'] [FuzzyRel B] [FuzzyRel B'] [IsFuzzyOrder T A] [IsFuzzyOrder T A']
    [IsFuzzyOrder T B] [IsFuzzyOrder T B'] (f : FuzzyContHom T A A') (g : FuzzyContHom T B B') :
    IsYonedaContinuous T (FuzzyOrderHom.tensorMap T f.toOrderHom g.toOrderHom) := by
  intro γ c hc z
  obtain ⟨ι, _, _, _, p, hp_fc, hp_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT γ.isCanonical
  have ha_fc := isForwardCauchy_proj (fun q : FuzzyTensor T A B ↦ q.fst)
    (fun _ _ ↦ T.le_left _ _) hp_fc
  have hb_fc := isForwardCauchy_proj (fun q : FuzzyTensor T A B ↦ q.snd)
    (fun _ _ ↦ T.le_right _ _) hp_fc
  have hp_lim : Tendsto
      (fun j ↦ FuzzyRel.hom (FuzzyOrderHom.tensorMap T f.toOrderHom g.toOrderHom (p j)) z) atTop
      (𝓝 (FuzzyLowerSet.subdeg γ.toLowerSet
        ((FuzzyOrderHom.tensorMap T f.toOrderHom g.toOrderHom).inverseImage T
          (FuzzyLowerSet.principal T z)))) := by
    rw [hp_gen, ← iSup_iInf_eq_subdeg_of_isForwardCauchy hT hp_fc]
    have hgen := tendsto_hom_of_gen hT
      (hp_fc.comp (FuzzyOrderHom.tensorMap T f.toOrderHom g.toOrderHom)) rfl z
    rwa [← iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT
      (hp_fc.comp (FuzzyOrderHom.tensorMap T f.toOrderHom g.toOrderHom)) z] at hgen
  exact tendsto_nhds_unique (hT.tendsto_mul
    (tendsto_of_isYonedaLimit hT (ha_fc.comp f.toOrderHom)
      (fun w ↦ f.isContinuous.isYonedaLimit hT ha_fc
        (isYonedaLimit_tensor_proj_fst hT hp_fc (hp_gen ▸ hc)) w) z.fst)
    (tendsto_of_isYonedaLimit hT (hb_fc.comp g.toOrderHom)
      (fun w ↦ g.isContinuous.isYonedaLimit hT hb_fc
        (isYonedaLimit_tensor_proj_snd hT hp_fc (hp_gen ▸ hc)) w) z.snd))
    hp_lim

namespace FuzzyContHom

section

variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X' X Y Z : Type*} [FuzzyRel X']
  [FuzzyRel X]
  [FuzzyRel Y] [FuzzyRel Z] [IsFuzzyOrder T X'] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
  [IsFuzzyOrder T Z]
include hT

/-- Precomposition $(-) \circ g : [X, Y]_{\mathcal{I}} \to [X', Y]_{\mathcal{I}}$. -/
@[expose] noncomputable def precomp [IsYonedaComplete T Y] (g : FuzzyContHom T X' X) :
    FuzzyContHom T (FuzzyContHom T X Y) (FuzzyContHom T X' Y) :=
  mk (FuzzyOrderHom.precomp hT g) (isYonedaContinuous_precomp hT g)

@[simp, grind =] lemma precomp_apply [IsYonedaComplete T Y] (g : FuzzyContHom T X' X)
    (f : FuzzyContHom T X Y) : precomp hT g f = f.comp hT g := rfl

/-- Postcomposition $h \circ (-) : [X, Y]_{\mathcal{I}} \to [X, Z]_{\mathcal{I}}$. -/
@[expose] noncomputable def postcomp [IsYonedaComplete T Y] [IsYonedaComplete T Z]
    (h : FuzzyContHom T Y Z) :
    FuzzyContHom T (FuzzyContHom T X Y) (FuzzyContHom T X Z) :=
  mk (FuzzyOrderHom.postcomp hT h) (isYonedaContinuous_postcomp hT h)

@[simp, grind =] lemma postcomp_apply [IsYonedaComplete T Y] [IsYonedaComplete T Z]
    (h : FuzzyContHom T Y Z) (f : FuzzyContHom T X Y) : postcomp hT h f = h.comp hT f := rfl

end

/-- Full evaluation map $\mathrm{ev} : [X, Y]_{\mathcal{I}} \otimes_T X \to Y$. -/
@[expose] noncomputable def eval (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) (X Y : Type*)
  [FuzzyRel X]
    [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsYonedaComplete T X]
    [IsYonedaComplete T Y] : FuzzyContHom T (FuzzyTensor T (FuzzyContHom T X Y) X) Y :=
  mk (FuzzyOrderHom.eval T X Y) (isYonedaContinuous_eval T hT X Y)

@[simp, grind =] lemma eval_apply (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*}
  [FuzzyRel X]
    [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [IsYonedaComplete T X]
    [IsYonedaComplete T Y] (p : FuzzyTensor T (FuzzyContHom T X Y) X) :
    eval T hT X Y p = p.fst p.snd := rfl

/-- Functoriality on $T$-tensor products for Yoneda-continuous maps. -/
@[expose] def tensorMap (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {A A' B B' : Type*}
  [FuzzyRel A]
    [FuzzyRel A'] [FuzzyRel B] [FuzzyRel B'] [IsFuzzyOrder T A] [IsFuzzyOrder T A']
    [IsFuzzyOrder T B] [IsFuzzyOrder T B'] (f : FuzzyContHom T A A')
    (g : FuzzyContHom T B B') : FuzzyContHom T (FuzzyTensor T A B) (FuzzyTensor T A' B') :=
  mk (FuzzyOrderHom.tensorMap T f.toOrderHom g.toOrderHom) (isYonedaContinuous_tensorMap hT f g)

@[simp, grind =] lemma tensorMap_apply (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
  {A A' B B' : Type*}
    [FuzzyRel A] [FuzzyRel A'] [FuzzyRel B] [FuzzyRel B'] [IsFuzzyOrder T A] [IsFuzzyOrder T A']
    [IsFuzzyOrder T B] [IsFuzzyOrder T B'] (f : FuzzyContHom T A A') (g : FuzzyContHom T B B')
    (p : FuzzyTensor T A B) :
    tensorMap T hT f g p = FuzzyTensor.of (f p.fst) (g p.snd) := rfl

section

variable (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) {Z X Y : Type*} [FuzzyRel Z] [FuzzyRel X]
  [FuzzyRel Y]
  [IsFuzzyOrder T Z] [IsFuzzyOrder T X] [IsFuzzyOrder T Y]
include T hT

private lemma mul_iInf_tail {ι : Type*} [Preorder ι] (i : ι) (a : unitInterval)
    (g : ι → unitInterval) :
    T a (⨅ (j : ι) (_ : i ≤ j), g j) = ⨅ (j : ι) (_ : i ≤ j), T a (g j) := by
  have : Nonempty {j : ι // i ≤ j} := ⟨⟨i, le_rfl⟩⟩
  simp only [iInf_subtype']; exact hT.mul_iInf_nonempty a _

lemma isYonedaContinuous_curryLeft (b : FuzzyContHom T (FuzzyTensor T Z X) Y) (z : Z) :
    IsYonedaContinuous T (b.toOrderHom.curryLeft T z) := by
  intro φ c hc y
  obtain ⟨ι, _, _, _, x, hx_fc, hx_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT φ.isCanonical
  let p : ι → FuzzyTensor T Z X := fun i ↦ FuzzyTensor.of z (x i)
  have hp_fc := isForwardCauchy_proj (fun w ↦ FuzzyTensor.of z w)
    (fun _ _ ↦ by rw [tensor_hom_apply, IsFuzzyOrder.hom_self (T := T) z, T.one_left]) hx_fc
  have hp_gen : generatedLowerSet T hT p =
      (FuzzyIdeal.principal T hT z).toLowerSet.tensor T φ.toLowerSet :=
    FuzzyLowerSet.ext_coe fun q ↦ by
      rw [generatedLowerSet_apply, FuzzyLowerSet.tensor_apply, FuzzyIdeal.principal_toLowerSet,
        FuzzyLowerSet.principal_apply, congrArg (· q.snd) hx_gen, generatedLowerSet_apply,
        hT.mul_iSup]
      exact iSup_congr fun i ↦ by
        simp only [p, tensor_hom_apply]; exact (mul_iInf_tail T hT i _ _).symm
  have hsup_p : IsFuzzySup T (generatedLowerSet T hT p) (FuzzyTensor.of z c) := fun q ↦ by
    rw [← iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT hp_fc]
    have hsub := hc q.snd
    rw [congrArg (fun l ↦ FuzzyLowerSet.subdeg l (FuzzyLowerSet.principal T q.snd)) hx_gen,
      ← iSup_iInf_hom_eq_subdeg_principal_of_isForwardCauchy hT hx_fc] at hsub
    rw [tensor_hom_apply, hsub, hT.mul_iSup]; exact iSup_congr fun i ↦ mul_iInf_tail T hT i _ _
  rw [FuzzyOrderHom.curryLeft_apply,
    b.isContinuous (FuzzyIdeal.ofGenerated T hT hp_fc) (FuzzyTensor.of z c) hsup_p y,
    FuzzyIdeal.ofGenerated_toLowerSet, hp_gen, FuzzyLowerSet.subdeg_def, FuzzyLowerSet.subdeg_def]
  calc ⨅ q : FuzzyTensor T Z X,
        T.resid (T (FuzzyRel.hom q.fst z) (φ q.snd)) (FuzzyRel.hom (b q) y)
      = ⨅ q : Z × X, T.resid (T (FuzzyRel.hom q.1 z) (φ q.2))
          (FuzzyRel.hom (b (FuzzyTensor.of q.1 q.2)) y) :=
        Equiv.iInf_congr (FuzzyTensor.equivProd T Z X) fun _ ↦ rfl
    _ = ⨅ w : X, ⨅ a : Z, T.resid (T (FuzzyRel.hom a z) (φ w))
          (FuzzyRel.hom (b (FuzzyTensor.of a w)) y) := by
        rw [iInf_comm]
        exact iInf_prod (f := fun q : Z × X ↦
          T.resid (T (FuzzyRel.hom q.1 z) (φ q.2)) (FuzzyRel.hom (b (FuzzyTensor.of q.1 q.2)) y))
    _ = ⨅ w : X, T.resid (φ w) (FuzzyRel.hom (b (FuzzyTensor.of z w)) y) :=
        iInf_congr fun w ↦ by
        rw [show (⨅ a : Z, T.resid (T (FuzzyRel.hom a z) (φ w))
              (FuzzyRel.hom (b (FuzzyTensor.of a w)) y)) =
            T.resid (φ w) (⨅ a : Z, T.resid (FuzzyRel.hom a z)
              (FuzzyRel.hom (b (FuzzyTensor.of a w)) y)) by
          rw [hT.resid_iInf]; exact iInf_congr fun a ↦ by
            rw [T.comm (FuzzyRel.hom a z) (φ w), ← hT.resid_resid_eq_mul_resid]]
        exact congrArg (T.resid (φ w)) (FuzzyLowerSet.subdeg_principal hT
          { toFun := fun a ↦ FuzzyRel.hom (b (FuzzyTensor.of a w)) y
            mul_hom_le' := fun a₁ a₂ ↦
              (T.mono (b.toOrderHom.tensor_hom_le_right w a₁ a₂) le_rfl).trans
                (IsFuzzyOrder.mul_hom_le (T := T) _ _ _) } z)

lemma isYonedaContinuous_curryRight (b : FuzzyContHom T (FuzzyTensor T Z X) Y) (x : X) :
    IsYonedaContinuous T (b.toOrderHom.curryRight T x) := by
  let swap : FuzzyOrderHom (FuzzyTensor T X Z) (FuzzyTensor T Z X) :=
    ⟨fun p ↦ FuzzyTensor.of p.snd p.fst,
      fun _ _ ↦ by rw [tensor_hom_apply, tensor_hom_apply, T.comm]⟩
  exact isYonedaContinuous_curryLeft T hT (b.comp hT (mk swap fun γ c hc q ↦ by
    have hinv : swap.inverseImage T (FuzzyLowerSet.principal T q) =
        FuzzyLowerSet.principal T (FuzzyTensor.of q.snd q.fst) := by
      ext u; simp only [FuzzyOrderHom.inverseImage_apply, FuzzyLowerSet.principal_apply, swap,
        FuzzyOrderHom.coe_mk, tensor_hom_apply, T.comm]
    rw [show FuzzyRel.hom (swap c) q = FuzzyRel.hom c (FuzzyTensor.of q.snd q.fst) by
        simp only [swap, FuzzyOrderHom.coe_mk, tensor_hom_apply, T.comm],
      hc (FuzzyTensor.of q.snd q.fst), hinv])) x

/-- Currying in `FuzzyContHom`: sends $b : Z \otimes_T X \to Y$ to
$Z \to [X, Y]_{\mathcal{I}}$. -/
@[expose] noncomputable def curry (b : FuzzyContHom T (FuzzyTensor T Z X) Y) :
    FuzzyContHom T Z (FuzzyContHom T X Y) :=
  mk { toFun := fun z ↦ mk (b.toOrderHom.curryLeft T z) (isYonedaContinuous_curryLeft T hT b z)
       hom_le_hom' :=
         fun z₁ z₂ ↦ le_iInf fun x ↦ b.toOrderHom.tensor_hom_le_right x z₁ z₂ }
    fun ψ c hc g ↦ by
    rw [fuzzyContHom_hom_apply]
    calc _ = ⨅ x : X, ⨅ z : Z, T.resid (ψ z) (FuzzyRel.hom (b (FuzzyTensor.of z x)) (g x)) :=
          iInf_congr fun x ↦ isYonedaContinuous_curryRight T hT b x ψ c hc (g x)
      _ = _ := by rw [iInf_comm]; exact iInf_congr fun z ↦ (hT.resid_iInf (ψ z) _).symm

@[simp, grind =] lemma curry_apply (b : FuzzyContHom T (FuzzyTensor T Z X) Y) (z : Z) (x : X) :
    curry T hT b z x = b (FuzzyTensor.of z x) := rfl

/-- Uncurrying in `FuzzyContHom`: sends $f : Z \to [X, Y]_{\mathcal{I}}$ to
$Z \otimes_T X \to Y$. -/
@[expose] noncomputable def uncurry [IsYonedaComplete T X] [IsYonedaComplete T Y]
    (f : FuzzyContHom T Z (FuzzyContHom T X Y)) : FuzzyContHom T (FuzzyTensor T Z X) Y :=
  (eval T hT X Y).comp hT (tensorMap T hT f (id T X))

@[simp, grind =] lemma uncurry_apply [IsYonedaComplete T X] [IsYonedaComplete T Y]
    (f : FuzzyContHom T Z (FuzzyContHom T X Y)) (p : FuzzyTensor T Z X) :
    uncurry T hT f p = f p.fst p.snd := rfl

end

end FuzzyContHom

private lemma exists_principal_of_finite {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    {X : Type*} [FuzzyRel X]
    [IsFuzzyOrder T X] [Finite X] (φ : FuzzyIdeal T X) :
    ∃ c : X, φ = FuzzyIdeal.principal T hT c := by
  classical have : Fintype X := Fintype.ofFinite X
  obtain ⟨ι, _, _, _, x, hx_fc, hx_gen⟩ :=
    exists_forwardCauchy_of_isCanonicalIdeal hT φ.isCanonical
  let m := Finset.univ.sup
    (fun p : X × X ↦ if FuzzyRel.hom p.1 p.2 < 1 then FuzzyRel.hom p.1 p.2 else 0)
  have hm_lt : m < 1 := (Finset.sup_lt_iff zero_lt_one).mpr fun p _ ↦ by split_ifs <;> simp [*]
  obtain ⟨i₀, hi₀⟩ := (isForwardCauchy_iff_forall_lt x).mp hx_fc m hm_lt
  have hhom1 : ∀ j k : ι, i₀ ≤ j → j ≤ k → FuzzyRel.hom (x j) (x k) = 1 :=
    fun j k hij hjk ↦ by
    by_contra hne; have hlt := lt_of_le_of_ne le_one' hne
    exact absurd ((hi₀ j k hij hjk).trans_le ((by simp only [hlt, ↓reduceIte, le_rfl] :
      FuzzyRel.hom (x j) (x k) ≤ _).trans
      (Finset.le_sup (Finset.mem_univ (x j, x k))))) (lt_irrefl m)
  let _ := underlyingPartialOrder T X
  obtain ⟨c, ⟨j₀, hj₀, rfl⟩, hc_max⟩ :=
    (Set.toFinite {y : X | ∃ j : ι, i₀ ≤ j ∧ x j = y}).exists_maximal
      ⟨x i₀, i₀, le_rfl, rfl⟩
  have hev : ∀ k : ι, j₀ ≤ k → x k = x j₀ := fun k hjk ↦
    IsFuzzyOrder.eq_of_hom_eq_one (T := T)
      (hc_max ⟨k, hj₀.trans hjk, rfl⟩ (hhom1 j₀ k hj₀ hjk)) (hhom1 j₀ k hj₀ hjk)
  refine ⟨x j₀, FuzzyIdeal.ext (FuzzyLowerSet.ext_coe fun z ↦ ?_)⟩
  rw [hx_gen, generatedLowerSet_apply, FuzzyIdeal.principal_toLowerSet,
    FuzzyLowerSet.principal_apply]
  exact le_antisymm (iSup_le fun i ↦ let ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j₀
      (iInf₂_le k hik).trans (by rw [hev k hjk]))
    (le_iSup_of_le j₀ (le_iInf fun k ↦ le_iInf fun hjk ↦ by rw [hev k hjk]))

/-- Every finite $T$-fuzzy ordered set is Yoneda complete. -/
theorem isYonedaComplete_of_finite {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) (X : Type*)
    [FuzzyRel X]
    [IsFuzzyOrder T X] [Finite X] : IsYonedaComplete T X :=
  ⟨fun φ ↦
    let ⟨c, hc⟩ := exists_principal_of_finite hT φ
    ⟨c, hc ▸ IsFuzzySup.principal T hT c⟩⟩

/-- Every fuzzy-order-preserving map out of a finite $T$-fuzzy ordered set is Yoneda
continuous. -/
theorem isYonedaContinuous_of_finite {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T) {X Y : Type*}
    [FuzzyRel X]
    [FuzzyRel Y] [IsFuzzyOrder T X] [IsFuzzyOrder T Y] [Finite X] (f : FuzzyOrderHom X Y) :
    IsYonedaContinuous T f := by
  rw [isYonedaContinuous_iff_directImage hT]; intro φ c hc
  obtain ⟨c₀, hc₀⟩ := exists_principal_of_finite hT φ; subst hc₀
  rw [hc.unique (IsFuzzySup.principal T hT c₀)]
  simpa only [FuzzyIdeal.principal_toLowerSet, f.directImage_principal T hT c₀] using
    IsFuzzySup.principal T hT (f c₀)

/-- Every finite $T$-fuzzy ordered set is a continuous quantitative domain. -/
theorem isContinuousFuzzyOrder_of_finite {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
    (X : Type*) [FuzzyRel X]
    [IsFuzzyOrder T X] [Finite X] :
    @IsContinuousFuzzyOrder T hT X _ _ (isYonedaComplete_of_finite hT X) := by
  let _ := isYonedaComplete_of_finite hT X
  have heq : ∀ x : X, wayBelowLowerSet T hT x = FuzzyLowerSet.principal T x := fun x ↦
    FuzzyLowerSet.ext_coe fun z ↦ le_antisymm (wayBelowDeg_le_hom T hT z x) (by
      rw [wayBelowLowerSet_apply, wayBelowDeg_def]; refine le_iInf fun φ ↦ ?_
      obtain ⟨c, rfl⟩ := exists_principal_of_finite hT φ
      rw [idealSup_principal T hT c, FuzzyIdeal.principal_apply, hT.le_resid_iff]
      exact IsFuzzyOrder.mul_hom_le (T := T) z x c)
  exact ⟨fun x ↦ (heq x) ▸ isFuzzyIdeal_principal T hT x,
    fun x ↦ (heq x) ▸ IsFuzzySup.principal T hT x⟩

end PointwiseCompleteness

end PaperLib.Order
