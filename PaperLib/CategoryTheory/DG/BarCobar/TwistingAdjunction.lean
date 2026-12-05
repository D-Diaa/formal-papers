/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.DifferentialGraded.MaurerCartan
public import PaperLib.CategoryTheory.DG.BarCobar.CobarCoalgebra
public import TauCeti.Algebra.Homology.AInfinity.Algebra.Augmentation

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Homology.AInfinity.Algebra.Cobar
import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Extension
import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Grading

/-!
# Convolution DG Algebra and Maurer--Cartan Twisting Morphisms

This module constructs the convolution differential graded algebra `ConvHom(C, A)` from a
coaugmented DG coalgebra `C` to a DG algebra `A`, characterizes Maurer--Cartan elements as twisting
morphisms `Tw(C, A)`, and establishes the bijection between twisting morphisms on `C` and twisting
cochains on the reduced coalgebra `ker ε`, under standard Lean axioms.

## Main definitions

* `PaperLib.BarCobar.ConvHom`, `PaperLib.BarCobar.ConvHom.grading`,
  `PaperLib.BarCobar.convMul`, `PaperLib.BarCobar.convDiff`: the convolution differential graded
  algebra `Hom(C, A)`.
* `PaperLib.BarCobar.IsTwistingMorphism`, `PaperLib.BarCobar.IsAugmentedTwistingMorphism`:
  degree-one twisting morphisms `C → A` and their augmented counterparts.

## Main results

* `PaperLib.BarCobar.isDGAlgebra_convDiff`: `ConvHom` is a differential graded algebra.
* `PaperLib.BarCobar.isTwistingMorphism_iff_isMaurerCartan`: twisting morphisms coincide with
  Maurer--Cartan elements of `ConvHom` annihilating the coaugmentation unit.
* `PaperLib.BarCobar.twistingMorphismEquivTwistingCochain`: twisting morphisms on `C`
  correspond bijectively to twisting cochains on `ker ε`.
* `PaperLib.BarCobar.augmentedTwistingMorphismEquiv`: augmented twisting morphisms correspond
  bijectively to augmented twisting cochains on `ker ε`.

## References

* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften
  346, Springer (2012), Chapter 2 (Section 2.2), ISBN 978-3-642-30361-6.

## Tags

convolution algebra, twisting morphism, Maurer--Cartan, twisting cochain
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace PaperLib.BarCobar

universe uR uC uD uE uA uB

/-! ### 2. Convolution DG algebra and Maurer--Cartan twisting morphisms -/

section ConvolutionAlgebra

variable {R : Type uR} {C : Type uC} {A : Type uA}
  [CommRing R] [AddCommGroup C] [Module R C] [AddCommGroup A] [Module R A]

/-- The degree-`p` homogeneous linear maps `C →ₗ[R] A` as a submodule of `C →ₗ[R] A`. -/
def convHomPiece (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A) (p : ℤ) :
    Submodule R (C →ₗ[R] A) :=
  TauCeti.LinearMap.homogeneousSubmodule G.piece 𝒜 p

@[simp] theorem mem_convHomPiece {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}
    {p : ℤ} {f : C →ₗ[R] A} :
    f ∈ convHomPiece G 𝒜 p ↔ TauCeti.LinearMap.IsHomogeneous f G.piece 𝒜 p :=
  TauCeti.LinearMap.mem_homogeneousSubmodule

/-- Distinct degree pieces of `convHomPiece G 𝒜` are supremum-independent. -/
theorem iSupIndep_convHomPiece (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] : iSupIndep (convHomPiece G 𝒜) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum p hp
  refine G.linearMap_ext fun q c hc ↦ ?_
  have hdec := congrArg (fun a : A ↦ (DirectSum.decompose 𝒜 a (q + p) : A))
    (LinearMap.congr_fun hsum c)
  rw [LinearMap.sum_apply, LinearMap.zero_apply, DirectSum.decompose_sum,
    DirectSum.decompose_zero, DirectSum.sum_apply, DirectSum.zero_apply,
    ZeroMemClass.coe_zero, Submodule.coe_sum] at hdec
  have hsingle : (∑ r ∈ s, (DirectSum.decompose 𝒜 (f r c) (q + p) : A)) = f p c := by
    rw [Finset.sum_eq_single p]
    · exact DirectSum.decompose_of_mem_same 𝒜 ((mem_convHomPiece.mp (hf p hp)).map_mem hc)
    · intro r hr hrp
      exact DirectSum.decompose_of_mem_ne 𝒜 ((mem_convHomPiece.mp (hf r hr)).map_mem hc)
        fun heq ↦ hrp (add_left_cancel heq)
    · exact fun hnot ↦ (hnot hp).elim
  exact hsingle.symm.trans hdec

/-- The **convolution graded module** `ConvHom G 𝒜`: the `R`-linear span inside `C →ₗ[R] A` of
all homogeneous linear maps `C →ₗ[R] A`. -/
structure ConvHom (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A) where
  /-- Underlying `R`-linear map `C →ₗ[R] A`. -/
  toLinearMap : C →ₗ[R] A
  /-- Membership in the span of the homogeneous pieces `convHomPiece G 𝒜 p`. -/
  mem_span' : toLinearMap ∈ ⨆ p : ℤ, convHomPiece G 𝒜 p

namespace ConvHom

variable {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}

/-- Coercion from `ConvHom G 𝒜` to `C →ₗ[R] A` is injective. -/
theorem toLinearMap_injective :
    Function.Injective (toLinearMap : ConvHom G 𝒜 → C →ₗ[R] A) := by
  rintro ⟨f, _⟩ ⟨g, _⟩ rfl
  rfl

instance : FunLike (ConvHom G 𝒜) C A where
  coe f := f.toLinearMap
  coe_injective _ _ h := toLinearMap_injective (LinearMap.coe_injective h)

instance : LinearMapClass (ConvHom G 𝒜) R C A where
  map_add f := map_add f.toLinearMap
  map_smulₛₗ f := map_smul f.toLinearMap

/-- Two convolution homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : ConvHom G 𝒜} (h : ∀ c, f c = g c) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_toLinearMap (f : ConvHom G 𝒜) : ⇑f.toLinearMap = f := rfl

@[simp] theorem coe_mk (f : C →ₗ[R] A) (hf) : ⇑(ConvHom.mk f hf : ConvHom G 𝒜) = f := rfl

/-- Any element of `ConvHom G 𝒜` lies in the direct sum span of homogeneous maps. -/
theorem mem_span (f : ConvHom G 𝒜) : f.toLinearMap ∈ ⨆ p : ℤ, convHomPiece G 𝒜 p :=
  f.mem_span'

instance instAddCommGroup : AddCommGroup (ConvHom G 𝒜) where
  zero := ⟨0, zero_mem _⟩
  add f g := ⟨f.toLinearMap + g.toLinearMap, add_mem f.mem_span' g.mem_span'⟩
  neg f := ⟨-f.toLinearMap, neg_mem f.mem_span'⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap, sub_mem f.mem_span' g.mem_span'⟩
  nsmul n f := ⟨n • f.toLinearMap, nsmul_mem f.mem_span' n⟩
  zsmul z f := ⟨z • f.toLinearMap, zsmul_mem f.mem_span' z⟩
  add_assoc f g h := toLinearMap_injective (add_assoc _ _ _)
  zero_add f := toLinearMap_injective (zero_add _)
  add_zero f := toLinearMap_injective (add_zero _)
  neg_add_cancel f := toLinearMap_injective (neg_add_cancel _)
  add_comm f g := toLinearMap_injective (add_comm _ _)
  sub_eq_add_neg f g := toLinearMap_injective (sub_eq_add_neg _ _)
  nsmul_zero f := toLinearMap_injective (zero_smul ℕ _)
  nsmul_succ n f := toLinearMap_injective (succ_nsmul _ _)
  zsmul_zero' f := toLinearMap_injective (zero_smul ℤ _)
  zsmul_succ' n f := toLinearMap_injective (by
    change (↑n.succ : ℤ) • f.toLinearMap = (↑n : ℤ) • f.toLinearMap + f.toLinearMap
    rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n f := toLinearMap_injective (by
    change (Int.negSucc n) • f.toLinearMap = -((↑(n + 1) : ℤ) • f.toLinearMap)
    rw [Int.negSucc_eq, Nat.cast_add, Nat.cast_one, neg_smul])

instance instModule : Module R (ConvHom G 𝒜) where
  smul r f := ⟨r • f.toLinearMap, Submodule.smul_mem _ r f.mem_span'⟩
  one_smul _f := toLinearMap_injective (one_smul R _)
  mul_smul r s _f := toLinearMap_injective (mul_smul r s _)
  smul_zero r := toLinearMap_injective (smul_zero r)
  smul_add r _f _g := toLinearMap_injective (smul_add r _ _)
  add_smul r s _f := toLinearMap_injective (add_smul r s _)
  zero_smul _f := toLinearMap_injective (zero_smul R _)

@[simp] theorem toLinearMap_zero : (0 : ConvHom G 𝒜).toLinearMap = 0 := rfl

@[simp] theorem toLinearMap_add (f g : ConvHom G 𝒜) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp] theorem toLinearMap_neg (f : ConvHom G 𝒜) : (-f).toLinearMap = -f.toLinearMap := rfl

@[simp] theorem toLinearMap_sub (f g : ConvHom G 𝒜) :
    (f - g).toLinearMap = f.toLinearMap - g.toLinearMap := rfl

@[simp] theorem toLinearMap_smul (r : R) (f : ConvHom G 𝒜) :
    (r • f).toLinearMap = r • f.toLinearMap := rfl

@[simp] theorem toLinearMap_zsmul (z : ℤ) (f : ConvHom G 𝒜) :
    (z • f).toLinearMap = z • f.toLinearMap := rfl

@[simp] theorem zero_apply (c : C) : (0 : ConvHom G 𝒜) c = 0 := rfl

@[simp] theorem add_apply (f g : ConvHom G 𝒜) (c : C) : (f + g) c = f c + g c := rfl

@[simp] theorem neg_apply (f : ConvHom G 𝒜) (c : C) : (-f) c = -f c := rfl

@[simp] theorem sub_apply (f g : ConvHom G 𝒜) (c : C) : (f - g) c = f c - g c := rfl

@[simp] theorem smul_apply (r : R) (f : ConvHom G 𝒜) (c : C) : (r • f) c = r • f c := rfl

@[simp] theorem zsmul_apply (z : ℤ) (f : ConvHom G 𝒜) (c : C) : (z • f) c = z • f c := rfl

/-- Coercion from `ConvHom G 𝒜` to `C →ₗ[R] A` as an `R`-linear map. -/
@[expose] def toLinearMapHom (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A) :
    ConvHom G 𝒜 →ₗ[R] (C →ₗ[R] A) where
  toFun := toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coe_toLinearMapHom (f : ConvHom G 𝒜) :
    toLinearMapHom G 𝒜 f = f.toLinearMap := rfl

/-- Embed a homogeneous linear map of degree `p` into `ConvHom G 𝒜`. -/
@[expose] def ofHomogeneous {p : ℤ} (f : C →ₗ[R] A)
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece 𝒜 p) : ConvHom G 𝒜 :=
  ⟨f, Submodule.mem_iSup_of_mem p (mem_convHomPiece.mpr hf)⟩

@[simp] theorem toLinearMap_ofHomogeneous {p : ℤ} (f : C →ₗ[R] A)
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece 𝒜 p) :
    (ofHomogeneous f hf).toLinearMap = f := rfl

@[simp] theorem ofHomogeneous_apply {p : ℤ} (f : C →ₗ[R] A)
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece 𝒜 p) (c : C) :
    ofHomogeneous f hf c = f c := rfl

/-- The `ℤ`-grading on `ConvHom G 𝒜` given by homogeneous maps `C →ₗ[R] A` of degree `p`. -/
def grading (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A) :
    ℤ → Submodule R (ConvHom G 𝒜) :=
  fun p ↦ (convHomPiece G 𝒜 p).comap (toLinearMapHom G 𝒜)

@[simp] theorem mem_grading_iff {p : ℤ} {f : ConvHom G 𝒜} :
    f ∈ grading G 𝒜 p ↔ TauCeti.LinearMap.IsHomogeneous f.toLinearMap G.piece 𝒜 p := by
  rw [grading, Submodule.mem_comap, coe_toLinearMapHom, mem_convHomPiece]

/-- Embedding a degree-`p` homogeneous linear map places it in `ConvHom.grading G 𝒜 p`. -/
theorem ofHomogeneous_mem_grading {p : ℤ} (f : C →ₗ[R] A)
    (hf : TauCeti.LinearMap.IsHomogeneous f G.piece 𝒜 p) :
    ofHomogeneous f hf ∈ grading G 𝒜 p := by
  rw [mem_grading_iff, toLinearMap_ofHomogeneous]
  exact hf

/-- The grading `ConvHom.grading G 𝒜` forms an internal direct sum decomposition of
`ConvHom G 𝒜`. -/
theorem isInternal_grading (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A)
    [DirectSum.Decomposition 𝒜] : DirectSum.IsInternal (grading G 𝒜) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s f hf hsum p hp
    have hinj := iSupIndep_convHomPiece G 𝒜
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hinj
    have hf' : ∀ q ∈ s, (f q).toLinearMap ∈ convHomPiece G 𝒜 q := fun q hq ↦ hf q hq
    have hsum' : ∑ q ∈ s, (f q).toLinearMap = 0 := by
      have := congrArg (toLinearMapHom G 𝒜) hsum
      simpa only [map_sum, map_zero, coe_toLinearMapHom] using this
    exact toLinearMap_injective (hinj s (fun q ↦ (f q).toLinearMap) hf' hsum' p hp)
  · refine eq_top_iff.mpr fun f _ ↦ ?_
    obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp f.mem_span'
    let gf : ℤ →₀ ConvHom G 𝒜 :=
      { support := g.support
        toFun := fun p ↦ ⟨g p, Submodule.mem_iSup_of_mem p (hg p)⟩
        mem_support_toFun := fun p ↦ by
          change p ∈ g.support ↔ (⟨g p, Submodule.mem_iSup_of_mem p (hg p)⟩ : ConvHom G 𝒜) ≠ 0
          rw [ne_eq, ← toLinearMap_injective.eq_iff, toLinearMap_zero]
          exact g.mem_support_toFun p }
    have hfg : gf.sum (fun _ x ↦ x) = f := by
      apply toLinearMap_injective
      rw [← coe_toLinearMapHom, map_finsuppSum]
      exact hsum
    rw [← hfg]
    exact sum_mem fun p _ ↦ Submodule.mem_iSup_of_mem p (hg p)

noncomputable instance instDecomposition [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition (grading G 𝒜) :=
  (isInternal_grading G 𝒜).chooseDecomposition

end ConvHom

end ConvolutionAlgebra

section ConvAlgebra

variable {R : Type uR} {C : Type uC} {A : Type uA}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [Ring A] [Algebra R A]

private noncomputable def convMulOfDegree (G : TauCeti.InternalGrading R C ℤ)
    (f : C →ₗ[R] A) (q : ℤ) (g : C →ₗ[R] A) : C →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map (f ∘ₗ G.koszulTwist q) g ∘ₗ
    Coalgebra.comul (R := R) (A := C)

private theorem convMulOfDegree_mem_piece {G : TauCeti.InternalGrading R C ℤ}
    [IsGradedCoalgebra G] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
    {p q : ℤ} {f g : C →ₗ[R] A} (hf : f ∈ convHomPiece G 𝒜 p) (hg : g ∈ convHomPiece G 𝒜 q) :
    convMulOfDegree G f q g ∈ convHomPiece G 𝒜 (p + q) := by
  rw [mem_convHomPiece, TauCeti.LinearMap.isHomogeneous_def]
  intro d c hc
  have hΔ : Coalgebra.comul (R := R) c ∈ (G.tensorProduct G).piece (d + 0) :=
    IsGradedCoalgebra.isHomogeneous_comul.map_mem hc
  rw [add_zero] at hΔ
  refine G.tensorProduct_piece_le G (C := (𝒜 (d + (p + q))).comap
      (LinearMap.mul' R A ∘ₗ TensorProduct.map (f ∘ₗ G.koszulTwist q) g)) (fun r x hx y hy ↦ ?_) hΔ
  rw [Submodule.mem_comap, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    LinearMap.comp_apply]
  have hfx : f (G.koszulTwist q x) ∈ 𝒜 (r + p) :=
    (mem_convHomPiece.mp hf).map_mem (G.koszulTwist_mem_piece hx q)
  have hgy : g y ∈ 𝒜 (d - r + q) := (mem_convHomPiece.mp hg).map_mem hy
  have hdeg : r + p + (d - r + q) = d + (p + q) := by ring
  exact hdeg ▸ SetLike.mul_mem_graded hfx hgy

private noncomputable def convMulHomRight (G : TauCeti.InternalGrading R C ℤ)
    [IsGradedCoalgebra G] (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (q : ℤ)
    (g : ConvHom.grading G 𝒜 q) : ConvHom G 𝒜 →ₗ[R] ConvHom G 𝒜 where
  toFun f :=
    ⟨convMulOfDegree G f.toLinearMap q g.1.toLinearMap, by
      obtain ⟨s, hs, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp f.mem_span'
      have hconv : convMulOfDegree G f.toLinearMap q g.1.toLinearMap =
          s.sum fun p fp ↦ convMulOfDegree G fp q g.1.toLinearMap := by
        let φ : (C →ₗ[R] A) →+ (C →ₗ[R] A) :=
          { toFun := fun u ↦ convMulOfDegree G u q g.1.toLinearMap
            map_zero' := LinearMap.ext fun c ↦ by simp [convMulOfDegree]
            map_add' := fun u v ↦ LinearMap.ext fun c ↦ by
              simp [convMulOfDegree, LinearMap.add_comp, TensorProduct.map_add_left] }
        change φ f.toLinearMap = s.sum fun p fp ↦ φ fp
        rw [← hsum]; exact map_finsuppSum φ s fun _ xi ↦ xi
      rw [hconv]
      exact sum_mem fun p _ ↦ Submodule.mem_iSup_of_mem (p + q)
        (convMulOfDegree_mem_piece (hs p) g.2)⟩
  map_add' f₁ f₂ := ConvHom.toLinearMap_injective <| LinearMap.ext fun c ↦ by
    simp [convMulOfDegree, LinearMap.add_comp, TensorProduct.map_add_left]
  map_smul' r f := ConvHom.toLinearMap_injective <| LinearMap.ext fun c ↦ by
    simp [convMulOfDegree, LinearMap.smul_comp, TensorProduct.map_smul_left]

/-- Convolution multiplication on `ConvHom G 𝒜`. -/
noncomputable def convMul (G : TauCeti.InternalGrading R C ℤ)
    (𝒜 : ℤ → Submodule R A) [IsGradedCoalgebra G] [GradedAlgebra 𝒜] :
    ConvHom G 𝒜 →ₗ[R] ConvHom G 𝒜 →ₗ[R] ConvHom G 𝒜 :=
  (DirectSum.toModule R ℤ (ConvHom G 𝒜 →ₗ[R] ConvHom G 𝒜) (fun q ↦
    { toFun := fun g ↦ convMulHomRight G 𝒜 q g
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun f ↦ ConvHom.toLinearMap_injective <|
        LinearMap.ext fun c ↦ by
          change convMulOfDegree G f.toLinearMap q (g₁.1.toLinearMap + g₂.1.toLinearMap) c =
            convMulOfDegree G f.toLinearMap q g₁.1.toLinearMap c +
              convMulOfDegree G f.toLinearMap q g₂.1.toLinearMap c
          simp only [convMulOfDegree, LinearMap.comp_apply, TensorProduct.map_add_right,
            LinearMap.add_apply, map_add]
      map_smul' := fun r g ↦ LinearMap.ext fun f ↦ ConvHom.toLinearMap_injective <|
        LinearMap.ext fun c ↦ by
          change convMulOfDegree G f.toLinearMap q (r • g.1.toLinearMap) c =
            r • convMulOfDegree G f.toLinearMap q g.1.toLinearMap c
          simp only [convMulOfDegree, LinearMap.comp_apply, TensorProduct.map_smul_right,
            LinearMap.smul_apply, map_smul] }) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ConvHom.grading G 𝒜)).toLinearMap).flip

/-- Convolution unit `algebraMap R A ∘ₗ Coalgebra.counit` in `ConvHom G 𝒜`. -/
noncomputable def convOne (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A)
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] : ConvHom G 𝒜 :=
  ConvHom.ofHomogeneous (p := 0)
    (Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R) (A := C)) <| by
    rw [TauCeti.LinearMap.isHomogeneous_def]
    intro p c hc
    rw [add_zero, LinearMap.comp_apply, Algebra.linearMap_apply]
    by_cases hp : p = 0
    · subst hp
      rw [Algebra.algebraMap_eq_smul_one]
      exact (𝒜 0).smul_mem _ (SetLike.one_mem_graded 𝒜)
    · rw [IsGradedCoalgebra.counit_eq_zero_of_mem (G := G) inferInstance hc hp, map_zero]
      exact zero_mem _

private theorem convOne_mem_zero {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] :
    convOne G 𝒜 ∈ ConvHom.grading G 𝒜 0 :=
  ConvHom.ofHomogeneous_mem_grading _ _

private theorem convMul_apply_of_mem_aux {G : TauCeti.InternalGrading R C ℤ}
    {𝒜 : ℤ → Submodule R A} [IsGradedCoalgebra G] [GradedAlgebra 𝒜]
    (f : ConvHom G 𝒜) {q : ℤ} {g : ConvHom G 𝒜}
    (hg : g ∈ ConvHom.grading G 𝒜 q) (c : C) :
    convMul G 𝒜 f g c = LinearMap.mul' R A
      (TensorProduct.map (f.toLinearMap ∘ₗ G.koszulTwist q) g.toLinearMap
        (Coalgebra.comul (R := R) c)) := by
  rw [convMul, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hg,
    ← DirectSum.lof_eq_of R ℤ (fun i ↦ ConvHom.grading G 𝒜 i), DirectSum.toModule_lof]
  rfl

private theorem convMul_mem_grading {G : TauCeti.InternalGrading R C ℤ}
    {𝒜 : ℤ → Submodule R A} [IsGradedCoalgebra G] [GradedAlgebra 𝒜]
    {p q : ℤ} {f g : ConvHom G 𝒜}
    (hf : f ∈ ConvHom.grading G 𝒜 p) (hg : g ∈ ConvHom.grading G 𝒜 q) :
    convMul G 𝒜 f g ∈ ConvHom.grading G 𝒜 (p + q) := by
  rw [ConvHom.mem_grading_iff, ← mem_convHomPiece]
  have heq : (convMul G 𝒜 f g).toLinearMap =
      convMulOfDegree G f.toLinearMap q g.toLinearMap :=
    LinearMap.ext fun c ↦ convMul_apply_of_mem_aux f hg c
  rw [heq]
  exact convMulOfDegree_mem_piece hf hg

omit [Coalgebra R C] in
private theorem mul'_assoc_tensorProduct (G : TauCeti.InternalGrading R C ℤ)
    {F₁ F₂ F₃ : C →ₗ[R] A} (w : (C ⊗[R] C) ⊗[R] C) :
    let _ := G
    LinearMap.mul' R A (TensorProduct.map (LinearMap.mul' R A ∘ₗ TensorProduct.map F₁ F₂) F₃ w) =
      LinearMap.mul' R A (TensorProduct.map F₁ (LinearMap.mul' R A ∘ₗ TensorProduct.map F₂ F₃)
        (TensorProduct.assoc R C C C w)) := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u c₃ =>
    induction u using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul c₁ c₂ => simp [mul_assoc]

/-- Convolution multiplication on `ConvHom G 𝒜` is associative. -/
theorem convMul_assoc {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] (f g h : ConvHom G 𝒜) :
    convMul G 𝒜 (convMul G 𝒜 f g) h = convMul G 𝒜 f (convMul G 𝒜 g h) := by
  induction h using DirectSum.Decomposition.inductionOn (ConvHom.grading G 𝒜) with
  | zero => simp
  | add h₁ h₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | @homogeneous r h =>
    obtain ⟨h, hh⟩ := h
    dsimp only
    induction g using DirectSum.Decomposition.inductionOn (ConvHom.grading G 𝒜) with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ =>
      simp only [LinearMap.map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | @homogeneous q g =>
      obtain ⟨g, hg⟩ := g
      dsimp only
      ext c
      have hgh : convMul G 𝒜 g h ∈ ConvHom.grading G 𝒜 (q + r) :=
        convMul_mem_grading hg hh
      rw [convMul_apply_of_mem_aux _ hh c, convMul_apply_of_mem_aux _ hgh c]
      have hfg_twist : (convMul G 𝒜 f g).toLinearMap ∘ₗ G.koszulTwist r =
          (LinearMap.mul' R A ∘ₗ TensorProduct.map (f.toLinearMap ∘ₗ G.koszulTwist (q + r))
            (g.toLinearMap ∘ₗ G.koszulTwist r)) ∘ₗ Coalgebra.comul (R := R) (A := C) := by
        refine LinearMap.ext fun x ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, ConvHom.coe_toLinearMap,
          convMul_apply_of_mem_aux f hg, IsGradedCoalgebra.comul_koszulTwist (G := G) inferInstance,
          TensorProduct.map_map, LinearMap.comp_assoc, G.koszulTwist_comp]
        rfl
      have hgh_map : (convMul G 𝒜 g h).toLinearMap =
          (LinearMap.mul' R A ∘ₗ TensorProduct.map (g.toLinearMap ∘ₗ G.koszulTwist r)
            h.toLinearMap) ∘ₗ Coalgebra.comul (R := R) (A := C) :=
        LinearMap.ext fun x ↦ convMul_apply_of_mem_aux g hh x
      rw [hfg_twist, hgh_map]
      have hl : TensorProduct.map ((LinearMap.mul' R A ∘ₗ
            TensorProduct.map (f.toLinearMap ∘ₗ G.koszulTwist (q + r))
              (g.toLinearMap ∘ₗ G.koszulTwist r)) ∘ₗ Coalgebra.comul) h.toLinearMap
            (Coalgebra.comul (R := R) c) =
          TensorProduct.map (LinearMap.mul' R A ∘ₗ
            TensorProduct.map (f.toLinearMap ∘ₗ G.koszulTwist (q + r))
              (g.toLinearMap ∘ₗ G.koszulTwist r)) h.toLinearMap
            ((Coalgebra.comul (R := R) (A := C)).rTensor C (Coalgebra.comul (R := R) c)) := by
        conv_rhs =>
          rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
            LinearMap.comp_id]
      have hr : TensorProduct.map (f.toLinearMap ∘ₗ G.koszulTwist (q + r))
            ((LinearMap.mul' R A ∘ₗ TensorProduct.map (g.toLinearMap ∘ₗ G.koszulTwist r)
              h.toLinearMap) ∘ₗ Coalgebra.comul) (Coalgebra.comul (R := R) c) =
          TensorProduct.map (f.toLinearMap ∘ₗ G.koszulTwist (q + r))
            (LinearMap.mul' R A ∘ₗ TensorProduct.map (g.toLinearMap ∘ₗ G.koszulTwist r)
              h.toLinearMap)
            ((Coalgebra.comul (R := R) (A := C)).lTensor C (Coalgebra.comul (R := R) c)) := by
        conv_rhs =>
          rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
            LinearMap.comp_id]
      rw [hl, hr, mul'_assoc_tensorProduct G, Coalgebra.coassoc_apply]

/-- `convOne G 𝒜` is a left identity for convolution multiplication. -/
theorem convOne_mul {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] (g : ConvHom G 𝒜) :
    convMul G 𝒜 (convOne G 𝒜) g = g := by
  induction g using DirectSum.Decomposition.inductionOn (ConvHom.grading G 𝒜) with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | @homogeneous q g =>
    obtain ⟨g, hg⟩ := g
    dsimp only
    ext c
    rw [convMul_apply_of_mem_aux _ hg c]
    have h1 : (convOne G 𝒜).toLinearMap ∘ₗ G.koszulTwist q =
        Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R) (A := C) := by
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.comp_apply, ConvHom.coe_toLinearMap, convOne, ConvHom.ofHomogeneous_apply,
        LinearMap.comp_apply, Algebra.linearMap_apply,
        IsGradedCoalgebra.counit_koszulTwist (G := G) inferInstance]
      rfl
    have hlid : LinearMap.mul' R A ∘ₗ TensorProduct.map (Algebra.linearMap R A) g.toLinearMap =
        g.toLinearMap ∘ₗ (TensorProduct.lid R C).toLinearMap :=
      TensorProduct.ext' fun r x ↦ by
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
          Algebra.linearMap_apply, Algebra.smul_def, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
          map_smul]
    have hcomp : TensorProduct.map (Algebra.linearMap R A ∘ₗ Coalgebra.counit (R := R) (A := C))
          g.toLinearMap =
        TensorProduct.map (Algebra.linearMap R A) g.toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := C)).rTensor C := by
      rw [LinearMap.rTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
    rw [h1, hcomp, ← LinearMap.comp_apply (LinearMap.mul' R A), ← LinearMap.comp_assoc, hlid,
      LinearMap.comp_assoc, LinearMap.comp_apply, LinearMap.comp_apply,
      Coalgebra.rTensor_counit_comul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]
    rfl

/-- `convOne G 𝒜` is a right identity for convolution multiplication. -/
theorem convMul_one {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] (f : ConvHom G 𝒜) :
    convMul G 𝒜 f (convOne G 𝒜) = f := by
  ext c
  rw [convMul_apply_of_mem_aux f convOne_mem_zero c, G.koszulTwist_zero, LinearMap.comp_id]
  have hrid : LinearMap.mul' R A ∘ₗ TensorProduct.map f.toLinearMap (Algebra.linearMap R A) =
      f.toLinearMap ∘ₗ (TensorProduct.rid R C).toLinearMap :=
    TensorProduct.ext' fun x r ↦ by
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        Algebra.linearMap_apply, ← Algebra.commutes, ← Algebra.smul_def, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, map_smul]
  have hone : (convOne G 𝒜).toLinearMap = Algebra.linearMap R A ∘ₗ Coalgebra.counit := by
    rw [convOne, ConvHom.toLinearMap_ofHomogeneous]
  have hcomp : TensorProduct.map f.toLinearMap (Algebra.linearMap R A ∘ₗ Coalgebra.counit) =
      TensorProduct.map f.toLinearMap (Algebra.linearMap R A) ∘ₗ
        (Coalgebra.counit (R := R) (A := C)).lTensor C := by
    rw [LinearMap.lTensor_def, ← TensorProduct.map_comp, LinearMap.comp_id]
  rw [hone, hcomp, ← LinearMap.comp_apply (LinearMap.mul' R A), ← LinearMap.comp_assoc, hrid,
    LinearMap.comp_assoc, LinearMap.comp_apply, LinearMap.comp_apply,
    Coalgebra.lTensor_counit_comul, LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul]
  rfl

/-- Convolution semiring structure on `ConvHom G 𝒜`. -/
@[expose, instance_reducible]
noncomputable def convSemiring (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A)
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] : Semiring (ConvHom G 𝒜) where
  toAddCommMonoid := ConvHom.instAddCommGroup.toAddCommMonoid
  mul f g := convMul G 𝒜 f g
  mul_assoc := convMul_assoc
  one := convOne G 𝒜
  one_mul := convOne_mul
  mul_one := convMul_one
  left_distrib f g h := map_add (convMul G 𝒜 f) g h
  right_distrib f g h := LinearMap.congr_fun (map_add (convMul G 𝒜) f g) h
  zero_mul g := by change convMul G 𝒜 0 g = 0; simp
  mul_zero f := by change convMul G 𝒜 f 0 = 0; simp
  natCast n := (n : R) • convOne G 𝒜
  natCast_zero := by simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : R) • convOne G 𝒜 = (n : R) • convOne G 𝒜 + convOne G 𝒜
    simp [add_smul]

/-- Convolution ring structure on `ConvHom G 𝒜`. -/
@[expose, instance_reducible]
noncomputable def convRing (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A)
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] : Ring (ConvHom G 𝒜) :=
  { toSemiring := convSemiring G 𝒜
    toNeg := ConvHom.instAddCommGroup.toNeg
    toSub := ConvHom.instAddCommGroup.toSub
    toZSMul := ConvHom.instAddCommGroup.toZSMul
    neg_add_cancel := ConvHom.instAddCommGroup.neg_add_cancel
    sub_eq_add_neg := ConvHom.instAddCommGroup.sub_eq_add_neg
    zsmul_zero' := ConvHom.instAddCommGroup.zsmul_zero'
    zsmul_succ' := ConvHom.instAddCommGroup.zsmul_succ'
    zsmul_neg' := ConvHom.instAddCommGroup.zsmul_neg'
    intCast := fun z ↦ (z : R) • convOne G 𝒜
    intCast_ofNat := fun n ↦ by
      change ((n : ℤ) : R) • convOne G 𝒜 = ((n : ℕ) : R) • convOne G 𝒜
      simp
    intCast_negSucc := fun n ↦ by
      change ((Int.negSucc n : ℤ) : R) • convOne G 𝒜 = -(((n + 1 : ℕ) : R) • convOne G 𝒜)
      rw [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one, neg_smul] }

@[instance_reducible]
noncomputable instance instRingConvHom {G : TauCeti.InternalGrading R C ℤ}
    {𝒜 : ℤ → Submodule R A} [IsGradedCoalgebra G] [GradedAlgebra 𝒜] : Ring (ConvHom G 𝒜) :=
  convRing G 𝒜

/-- Convolution `R`-algebra structure on `ConvHom G 𝒜`. -/
@[expose, instance_reducible]
noncomputable def convAlgebra (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A)
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] : Algebra R (ConvHom G 𝒜) :=
  Algebra.ofModule (R := R) (A := ConvHom G 𝒜)
    (fun r f g ↦ by
      change convMul G 𝒜 (r • f) g = r • convMul G 𝒜 f g
      simp)
    (fun r f g ↦ by
      change convMul G 𝒜 f (r • g) = r • convMul G 𝒜 f g
      simp)

@[instance_reducible]
noncomputable instance instAlgebraConvHom {G : TauCeti.InternalGrading R C ℤ}
    {𝒜 : ℤ → Submodule R A} [IsGradedCoalgebra G] [GradedAlgebra 𝒜] :
    Algebra R (ConvHom G 𝒜) :=
  convAlgebra G 𝒜

noncomputable instance instSetLikeGradedMonoidConvHom {G : TauCeti.InternalGrading R C ℤ}
    {𝒜 : ℤ → Submodule R A} [IsGradedCoalgebra G] [GradedAlgebra 𝒜] :
    SetLike.GradedMonoid (ConvHom.grading G 𝒜) where
  one_mem := convOne_mem_zero
  mul_mem _ _ _ _ hf hg := convMul_mem_grading hf hg

/-- Graded `R`-algebra structure on `ConvHom.grading G 𝒜`. -/
@[instance_reducible]
noncomputable def convGradedAlgebra (G : TauCeti.InternalGrading R C ℤ) (𝒜 : ℤ → Submodule R A)
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] : GradedAlgebra (ConvHom.grading G 𝒜) :=
  GradedRing.mk

noncomputable instance instGradedAlgebraConvHom {G : TauCeti.InternalGrading R C ℤ}
    {𝒜 : ℤ → Submodule R A} [IsGradedCoalgebra G] [GradedAlgebra 𝒜] :
    GradedAlgebra (ConvHom.grading G 𝒜) :=
  convGradedAlgebra G 𝒜

@[simp] theorem convOne_apply {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] (c : C) :
    (1 : ConvHom G 𝒜) c = algebraMap R A (Coalgebra.counit (R := R) c) := by
  change convOne G 𝒜 c = _
  rw [convOne, ConvHom.ofHomogeneous_apply]
  rfl

/-- Explicit convolution product formula when the right factor is homogeneous of degree `q`. -/
theorem convMul_apply_of_mem {G : TauCeti.InternalGrading R C ℤ} {𝒜 : ℤ → Submodule R A}
    [IsGradedCoalgebra G] [GradedAlgebra 𝒜] (f : ConvHom G 𝒜) {q : ℤ} {g : ConvHom G 𝒜}
    (hg : g ∈ ConvHom.grading G 𝒜 q) (c : C) :
    (f * g) c = LinearMap.mul' R A
      (TensorProduct.map (f.toLinearMap ∘ₗ G.koszulTwist q) g.toLinearMap
        (Coalgebra.comul (R := R) c)) :=
  convMul_apply_of_mem_aux f hg c

end ConvAlgebra

section ConvDifferential

variable {R : Type uR} {C : Type uC} {A : Type uA}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [Coalgebra.Coaugmented R C]
  {G : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}
  [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}

private def convDiffOfDegree (dC : C →ₗ[R] C) (dA : A →ₗ[R] A) (p : ℤ) (f : C →ₗ[R] A) :
    C →ₗ[R] A :=
  dA ∘ₗ f - p.negOnePow • (f ∘ₗ dC)

private theorem convDiffOfDegree_mem_piece (hC : IsCoaugDGCoalgebra G dC)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) {p : ℤ} {f : C →ₗ[R] A} (hf : f ∈ convHomPiece G 𝒜 p) :
    convDiffOfDegree dC dA p f ∈ convHomPiece G 𝒜 (p + 1) := by
  rw [mem_convHomPiece, TauCeti.LinearMap.isHomogeneous_def]
  intro d c hc
  rw [convDiffOfDegree, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  have h1 : dA (f c) ∈ 𝒜 (d + (p + 1)) := by
    simpa only [add_assoc] using hA.map_mem ((mem_convHomPiece.mp hf).map_mem hc)
  have h2 : f (dC c) ∈ 𝒜 (d + (p + 1)) := by
    have hdc := (mem_convHomPiece.mp hf).map_mem (hC.map_mem hc)
    rw [add_assoc, add_comm 1 p] at hdc
    exact hdc
  have hsmul : (p.negOnePow : ℤ) • f (dC c) ∈ 𝒜 (d + (p + 1)) := zsmul_mem h2 _
  exact sub_mem h1 ((Units.smul_def p.negOnePow (f (dC c))).symm ▸ hsmul)

/-- The **convolution differential** on `ConvHom G 𝒜`, sending a degree-`p` homogeneous map `f`
to `dA ∘ₗ f - (-1)^p • (f ∘ₗ dC)`. -/
noncomputable def convDiff (hC : IsCoaugDGCoalgebra G dC) (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    ConvHom G 𝒜 →ₗ[R] ConvHom G 𝒜 :=
  DirectSum.toModule R ℤ (ConvHom G 𝒜) (fun p ↦
    { toFun := fun f ↦
        ConvHom.ofHomogeneous (convDiffOfDegree dC dA p f.1.toLinearMap)
          (mem_convHomPiece.mp (convDiffOfDegree_mem_piece hC hA f.2))
      map_add' := fun f₁ f₂ ↦ ConvHom.toLinearMap_injective <| LinearMap.ext fun c ↦ by
        simp [convDiffOfDegree]; abel
      map_smul' := fun r f ↦ ConvHom.toLinearMap_injective <| LinearMap.ext fun c ↦ by
        simp [convDiffOfDegree, smul_sub, smul_comm r p.negOnePow] }) ∘ₗ
    (DirectSum.decomposeLinearEquiv (ConvHom.grading G 𝒜)).toLinearMap

/-- On a homogeneous map `f ∈ ConvHom.grading G 𝒜 p`, `convDiff` satisfies
`convDiff hC hA f c = dA (f c) - p.negOnePow • f (dC c)`. -/
theorem convDiff_apply_of_mem (hC : IsCoaugDGCoalgebra G dC) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    {p : ℤ} {f : ConvHom G 𝒜} (hf : f ∈ ConvHom.grading G 𝒜 p) (c : C) :
    convDiff hC hA f c = dA (f c) - p.negOnePow • f (dC c) := by
  rw [convDiff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hf,
    ← DirectSum.lof_eq_of R ℤ (fun i ↦ ConvHom.grading G 𝒜 i), DirectSum.toModule_lof]
  rfl

private theorem convDiff_mem_of_mem (hC : IsCoaugDGCoalgebra G dC) (hA : TauCeti.IsDGAlgebra 𝒜 dA)
    {p : ℤ} {f : ConvHom G 𝒜} (hf : f ∈ ConvHom.grading G 𝒜 p) :
    convDiff hC hA f ∈ ConvHom.grading G 𝒜 (p + 1) := by
  rw [ConvHom.mem_grading_iff, ← mem_convHomPiece]
  have heq : (convDiff hC hA f).toLinearMap = convDiffOfDegree dC dA p f.toLinearMap :=
    LinearMap.ext fun c ↦ convDiff_apply_of_mem hC hA hf c
  rw [heq]
  exact convDiffOfDegree_mem_piece hC hA hf

/-- The convolution algebra `(ConvHom G 𝒜, convDiff hC hA)` is a differential graded algebra. -/
theorem isDGAlgebra_convDiff (hC : IsCoaugDGCoalgebra G dC) (hA : TauCeti.IsDGAlgebra 𝒜 dA) :
    let _ : IsGradedCoalgebra G := hC.toIsGradedCoalgebra
    TauCeti.IsDGAlgebra (ConvHom.grading G 𝒜) (convDiff hC hA) := by
  let _ : IsGradedCoalgebra G := hC.toIsGradedCoalgebra
  refine ⟨fun {p f} hf ↦ convDiff_mem_of_mem hC hA hf, fun f ↦ ?_, fun {p f} hf g ↦ ?_⟩
  · induction f using DirectSum.Decomposition.inductionOn (ConvHom.grading G 𝒜) with
    | zero => simp
    | add f₁ f₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, add_zero]
    | @homogeneous p f =>
      obtain ⟨f, hf⟩ := f
      dsimp only
      ext c
      rw [ConvHom.zero_apply, convDiff_apply_of_mem hC hA (convDiff_mem_of_mem hC hA hf) c,
        convDiff_apply_of_mem hC hA hf c, convDiff_apply_of_mem hC hA hf (dC c),
        map_sub, LinearMap.map_smul_of_tower, hA.sq_zero, hC.sq_zero, map_zero, smul_zero,
        sub_zero, zero_sub, Int.negOnePow_succ, Units.neg_smul, sub_neg_eq_add, neg_add_cancel]
  · induction g using DirectSum.Decomposition.inductionOn (ConvHom.grading G 𝒜) with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂, smul_add]; abel
    | @homogeneous q g =>
      obtain ⟨g, hg⟩ := g
      dsimp only
      ext c
      have hfg : f * g ∈ ConvHom.grading G 𝒜 (p + q) := SetLike.mul_mem_graded hf hg
      have hdf : convDiff hC hA f ∈ ConvHom.grading G 𝒜 (p + 1) := convDiff_mem_of_mem hC hA hf
      have hdg : convDiff hC hA g ∈ ConvHom.grading G 𝒜 (q + 1) := convDiff_mem_of_mem hC hA hg
      have huz (u : ℤˣ) (h : ConvHom G 𝒜) (x : C) : (u • h) x = u • h x := by
        rw [Units.smul_def, ConvHom.zsmul_apply, ← Units.smul_def]
      rw [convDiff_apply_of_mem hC hA hfg c, convMul_apply_of_mem f hg c,
        convMul_apply_of_mem f hg (dC c), hC.comul_diff_apply c, map_add, map_add,
        ConvHom.add_apply, huz, convMul_apply_of_mem (convDiff hC hA f) hg c,
        convMul_apply_of_mem f hdg c]
      have hσf (x : C) : (TauCeti.InternalGrading.ofDecomposition 𝒜).koszulTwist 1
          (f (G.koszulTwist q x)) = p.negOnePow • f (G.koszulTwist (q + 1) x) := by
        have hhom : TauCeti.LinearMap.IsHomogeneous f.toLinearMap G.piece
            (TauCeti.InternalGrading.ofDecomposition 𝒜).piece p := by
          rw [TauCeti.InternalGrading.ofDecomposition_piece]
          exact ConvHom.mem_grading_iff.mp hf
        rw [← ConvHom.coe_toLinearMap f, hhom.koszulTwist_apply 1 (G.koszulTwist q x), one_mul,
          ← LinearMap.comp_apply (G.koszulTwist 1), G.koszulTwist_comp, add_comm 1 q,
          Units.smul_def, Int.cast_smul_eq_zsmul]
      have hqdc (x : C) : G.koszulTwist q (dC x) = q.negOnePow • dC (G.koszulTwist q x) := by
        rw [hC.isHomogeneous_diff.koszulTwist_apply q x, mul_one, Units.smul_def,
          Int.cast_smul_eq_zsmul]
      have hq1 (x : C) : G.koszulTwist q (G.koszulTwist 1 x) = G.koszulTwist (q + 1) x := by
        rw [← LinearMap.comp_apply (G.koszulTwist q), G.koszulTwist_comp]
      have hf_z (z : ℤˣ) (x : C) : f (z • x) = z • f x := by
        rw [Units.smul_def, map_zsmul, ← Units.smul_def]
      induction Coalgebra.comul (R := R) c using TensorProduct.inductionOn with
      | add x y hx hy =>
        have hsum := congrArg₂ (· + ·) hx hy
        simp only [map_add, smul_add] at hsum ⊢
        abel_nf at hsum ⊢
        exact hsum
      | tmul a b =>
        simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
          LinearMap.comp_apply, ConvHom.coe_toLinearMap,
          hA.toIsNonUnitalDGAlgebra.leibniz_koszulTwist, hσf, hqdc, hq1,
          convDiff_apply_of_mem hC hA hf, convDiff_apply_of_mem hC hA hg]
        simp only [hf_z, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
          Int.negOnePow_add, mul_smul]
        have hqcancel (u : A) : q.negOnePow • (q.negOnePow • u) = u := by
          rw [← mul_smul, Int.units_mul_self, one_smul]
        rw [hqcancel]
        abel

end ConvDifferential

/-! #### Maurer--Cartan twisting morphisms -/

section TwistingMorphism

variable {R : Type uR} {C : Type uC} {A : Type uA}
  [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C] [Coalgebra.Coaugmented R C]
  [Ring A] [Algebra R A]

/-- A **twisting morphism** `τ : C →ₗ[R] A` from a coaugmented DG coalgebra `(C, G, dC)` to a
DG algebra `(A, 𝒜, dA)`: a degree-one homogeneous linear map annihilating `coaugUnit R C` and
satisfying the Maurer--Cartan equation `dA (τ c) + τ (dC c) + μ ((τ ∘ σ_C) ⊗ τ) (Δ c) = 0`. -/
structure IsTwistingMorphism (G : TauCeti.InternalGrading R C ℤ) (dC : C →ₗ[R] C)
    (𝒜 : ℤ → Submodule R A) (dA : A →ₗ[R] A) (τ : C →ₗ[R] A) : Prop where
  /-- `τ` raises homogeneous degree by one. -/
  isHomogeneous : TauCeti.LinearMap.IsHomogeneous τ G.piece 𝒜 1
  /-- `τ` annihilates the coaugmentation unit. -/
  map_coaugUnit : τ (Coalgebra.coaugUnit R C) = 0
  /-- `τ` satisfies the twisting equation. -/
  equation (c : C) : dA (τ c) + τ (dC c) +
    LinearMap.mul' R A (TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Coalgebra.comul (R := R) c)) = 0

/-- An **augmented twisting morphism** into an augmented DG algebra `(A, dA, eA)`: a twisting
morphism taking values in the augmentation ideal `eA.augmentationIdeal`. -/
structure IsAugmentedTwistingMorphism (G : TauCeti.InternalGrading R C ℤ) (dC : C →ₗ[R] C)
    {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {dA : A →ₗ[R] A}
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA)
    (τ : C →ₗ[R] A) : Prop extends IsTwistingMorphism G dC 𝒜 dA τ where
  /-- Every value of `τ` lies in `eA.augmentationIdeal`. -/
  mem_augmentationIdeal (c : C) : τ c ∈ eA.augmentationIdeal

section TwistingCorrespondence

variable {G : TauCeti.InternalGrading R C ℤ} {dC : C →ₗ[R] C}
  {𝒜 : ℤ → Submodule R A} {dA : A →ₗ[R] A}

/-- A homogeneous map `τ : ConvHom G 𝒜` is a twisting morphism if and only if it is a
Maurer--Cartan element of `(ConvHom G 𝒜, convDiff hC hA)` annihilating `coaugUnit R C`. -/
theorem isTwistingMorphism_iff_isMaurerCartan [GradedAlgebra 𝒜] (hC : IsCoaugDGCoalgebra G dC)
    (hA : TauCeti.IsDGAlgebra 𝒜 dA) (τ : ConvHom G 𝒜) :
    let _ : IsGradedCoalgebra G := hC.toIsGradedCoalgebra
    IsTwistingMorphism G dC 𝒜 dA τ.toLinearMap ↔
      TauCeti.IsMaurerCartan (ConvHom.grading G 𝒜) (convDiff hC hA) τ ∧
        τ (Coalgebra.coaugUnit R C) = 0 := by
  let _ : IsGradedCoalgebra G := hC.toIsGradedCoalgebra
  refine ⟨fun hτ ↦ ?_, fun ⟨hmc, hunit⟩ ↦ ?_⟩
  · have hmem : τ ∈ ConvHom.grading G 𝒜 1 := ConvHom.mem_grading_iff.mpr hτ.isHomogeneous
    refine ⟨⟨hmem, ConvHom.ext fun c ↦ ?_⟩, hτ.map_coaugUnit⟩
    rw [TauCeti.mcCurvature_eq_add_mul_self, ConvHom.add_apply, ConvHom.zero_apply,
      convDiff_apply_of_mem hC hA hmem c, convMul_apply_of_mem τ hmem c, Int.negOnePow_one,
      Units.neg_smul, one_smul, sub_neg_eq_add]
    exact hτ.equation c
  · refine ⟨ConvHom.mem_grading_iff.mp hmc.1, hunit, fun c ↦ ?_⟩
    have heq := congrArg (fun f : ConvHom G 𝒜 ↦ f c) hmc.2
    rw [TauCeti.mcCurvature_eq_add_mul_self, ConvHom.add_apply, ConvHom.zero_apply,
      convDiff_apply_of_mem hC hA hmc.1 c, convMul_apply_of_mem τ hmc.1 c, Int.negOnePow_one,
      Units.neg_smul, one_smul, sub_neg_eq_add] at heq
    exact heq

private theorem map_ker_quadratic_eq (hC : IsCoaugDGCoalgebra G dC) {τ : C →ₗ[R] A}
    (hunit : τ (Coalgebra.coaugUnit R C) = 0)
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    TensorProduct.map
        ((τ ∘ₗ (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype) ∘ₗ
          (reducedCoalgebraGrading hC).koszulTwist 1)
        (τ ∘ₗ (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype)
        (Coalgebra.kerCounitComul R C x) =
      TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Coalgebra.comul (R := R) x.1) := by
  let ι := (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype
  have hsub_twist : (τ ∘ₗ ι) ∘ₗ (reducedCoalgebraGrading hC).koszulTwist 1 =
      (τ ∘ₗ G.koszulTwist 1) ∘ₗ ι := LinearMap.ext fun y ↦ by
    dsimp only [ι]
    simp only [LinearMap.comp_apply, Submodule.coe_subtype,
      coe_koszulTwist_reducedCoalgebraGrading]
  have hmap : TensorProduct.map ((τ ∘ₗ ι) ∘ₗ (reducedCoalgebraGrading hC).koszulTwist 1) (τ ∘ₗ ι)
      (Coalgebra.kerCounitComul R C x) =
      TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ
        (TensorProduct.map ι ι (Coalgebra.kerCounitComul R C x)) := by
    rw [TensorProduct.map_map, hsub_twist]
  rw [hmap, ← LinearMap.comp_apply (TensorProduct.map ι ι),
    Coalgebra.map_subtype_comp_kerCounitComul, LinearMap.comp_apply, Submodule.coe_subtype,
    Coalgebra.reducedComul_apply, map_sub, map_sub, TensorProduct.map_tmul,
    TensorProduct.map_tmul, LinearMap.comp_apply,
    G.koszulTwist_apply_of_mem_zero hC.coaugUnit_mem_zero 1, hunit,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, sub_zero]

/-- Twisting morphisms `C →ₗ[R] A` correspond bijectively via
`Coalgebra.mapCoaugUnitZeroLinearEquiv` to TauCeti twisting cochains on `ker ε`. -/
noncomputable def twistingMorphismEquivTwistingCochain (hC : IsCoaugDGCoalgebra G dC) :
    {τ : C →ₗ[R] A // IsTwistingMorphism G dC 𝒜 dA τ} ≃
      {τ₀ : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R] A //
        TauCeti.IsTwistingCochain (reducedCoalgebraGrading hC)
          (Coalgebra.kerCounitComul R C) (reducedCoalgebraDiff hC) 𝒜 dA τ₀} where
  toFun τ :=
    ⟨Coalgebra.mapCoaugUnitZeroLinearEquiv R C A ⟨τ.1, LinearMap.mem_ker.mpr τ.2.map_coaugUnit⟩,
      { isHomogeneous := TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
          rw [Coalgebra.mapCoaugUnitZeroLinearEquiv_apply, LinearMap.comp_apply,
            Submodule.coe_subtype]
          exact τ.2.isHomogeneous.map_mem ((mem_reducedCoalgebraGrading_piece hC).mp hx)
        equation := fun x ↦ by
          simpa only [Coalgebra.mapCoaugUnitZeroLinearEquiv_apply, LinearMap.comp_apply,
            Submodule.coe_subtype, coe_reducedCoalgebraDiff_apply,
            map_ker_quadratic_eq hC τ.2.map_coaugUnit x] using τ.2.equation x.1 }⟩
  invFun τ₀ :=
    ⟨((Coalgebra.mapCoaugUnitZeroLinearEquiv R C A).symm τ₀.1).1,
      { isHomogeneous := by
          rw [Coalgebra.mapCoaugUnitZeroLinearEquiv_symm_apply]
          simpa only [zero_add] using τ₀.2.isHomogeneous.comp (isHomogeneous_coaugProjKer hC)
        map_coaugUnit := by
          rw [Coalgebra.mapCoaugUnitZeroLinearEquiv_symm_apply, LinearMap.comp_apply,
            Coalgebra.coaugProjKer_coaugUnit, map_zero]
        equation := fun c ↦ by
          have hsplit : c = Coalgebra.counit (R := R) c • Coalgebra.coaugUnit R C +
              (Coalgebra.coaugProjKer R C c : C) := by simp [Coalgebra.coaugProj_apply]
          let τ := ((Coalgebra.mapCoaugUnitZeroLinearEquiv R C A).symm τ₀.1).1
          have hτeq : τ = τ₀.1 ∘ₗ Coalgebra.coaugProjKer R C :=
            Coalgebra.mapCoaugUnitZeroLinearEquiv_symm_apply R C τ₀.1
          have hunit : τ (Coalgebra.coaugUnit R C) = 0 := by
            rw [hτeq, LinearMap.comp_apply, Coalgebra.coaugProjKer_coaugUnit, map_zero]
          have hτc : τ c = τ₀.1 (Coalgebra.coaugProjKer R C c) := by
            rw [hτeq, LinearMap.comp_apply]
          have hτdc : τ (dC c) =
              τ₀.1 (reducedCoalgebraDiff hC (Coalgebra.coaugProjKer R C c)) := by
            conv_lhs => rw [hsplit]
            rw [map_add, map_smul, hC.map_coaugUnit, smul_zero, zero_add, hτeq,
              LinearMap.comp_apply]
            congr 1
            exact Subtype.ext <| by
              rw [Coalgebra.coe_coaugProjKer_apply, coe_reducedCoalgebraDiff_apply,
                (Coalgebra.coaugProj_eq_self_iff_mem_ker_counit R C).mpr
                  (hC.diff_mem_ker_counit _)]
          have hΔ : TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ (Coalgebra.comul (R := R) c) =
              TensorProduct.map (τ ∘ₗ G.koszulTwist 1) τ
                (Coalgebra.comul (R := R) (Coalgebra.coaugProjKer R C c).1) := by
            conv_lhs => rw [hsplit]
            rw [map_add, map_smul, Coalgebra.comul_coaugUnit, map_add, map_smul,
              TensorProduct.map_tmul, LinearMap.comp_apply,
              G.koszulTwist_apply_of_mem_zero hC.coaugUnit_mem_zero 1, hunit,
              TensorProduct.zero_tmul, smul_zero, zero_add]
          have hτ_ker : τ ∘ₗ (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).subtype =
              τ₀.1 := by
            rw [hτeq, LinearMap.comp_assoc, Coalgebra.coaugProjKer_comp_subtype, LinearMap.comp_id]
          rw [hτc, hτdc, hΔ, ← map_ker_quadratic_eq hC hunit, hτ_ker]
          exact τ₀.2.equation (Coalgebra.coaugProjKer R C c) }⟩
  left_inv τ := Subtype.ext <| by
    have h := congrArg Subtype.val
      ((Coalgebra.mapCoaugUnitZeroLinearEquiv R C A).left_inv
        ⟨τ.1, LinearMap.mem_ker.mpr τ.2.map_coaugUnit⟩)
    exact h
  right_inv τ₀ := Subtype.ext <| (Coalgebra.mapCoaugUnitZeroLinearEquiv R C A).right_inv τ₀.1

@[simp] theorem twistingMorphismEquivTwistingCochain_apply (hC : IsCoaugDGCoalgebra G dC)
    (τ : {τ : C →ₗ[R] A // IsTwistingMorphism G dC 𝒜 dA τ})
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    (twistingMorphismEquivTwistingCochain hC τ).val x = τ.1 x.1 := by
  rw [twistingMorphismEquivTwistingCochain]
  simp only [Equiv.coe_fn_mk, Coalgebra.mapCoaugUnitZeroLinearEquiv_apply, LinearMap.comp_apply,
    Submodule.coe_subtype]

@[simp] theorem twistingMorphismEquivTwistingCochain_symm_apply (hC : IsCoaugDGCoalgebra G dC)
    (τ₀ : {τ₀ : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R] A //
      TauCeti.IsTwistingCochain (reducedCoalgebraGrading hC)
        (Coalgebra.kerCounitComul R C) (reducedCoalgebraDiff hC) 𝒜 dA τ₀}) (c : C) :
    ((twistingMorphismEquivTwistingCochain hC).symm τ₀).val c =
      τ₀.1 (Coalgebra.coaugProjKer R C c) := by
  rw [twistingMorphismEquivTwistingCochain]
  simp only [Equiv.coe_fn_symm_mk, Coalgebra.mapCoaugUnitZeroLinearEquiv_symm_apply,
    LinearMap.comp_apply]

/-- Augmented twisting morphisms `C →ₗ[R] A` correspond bijectively to TauCeti twisting cochains
on `ker ε` taking values in `eA.augmentationIdeal`. -/
noncomputable def augmentedTwistingMorphismEquiv [GradedAlgebra 𝒜] (hC : IsCoaugDGCoalgebra G dC)
    {hA : TauCeti.IsDGAlgebra 𝒜 dA} (eA : TauCeti.DGAlgAugmentation hA) :
    {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ} ≃
      {τ₀ : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R] A //
        TauCeti.IsTwistingCochain (reducedCoalgebraGrading hC)
          (Coalgebra.kerCounitComul R C) (reducedCoalgebraDiff hC) 𝒜 dA τ₀ ∧
          ∀ x, τ₀ x ∈ eA.augmentationIdeal} where
  toFun τ :=
    ⟨(twistingMorphismEquivTwistingCochain hC ⟨τ.1, τ.2.toIsTwistingMorphism⟩).val,
      (twistingMorphismEquivTwistingCochain hC ⟨τ.1, τ.2.toIsTwistingMorphism⟩).property,
      fun x ↦ by
        rw [twistingMorphismEquivTwistingCochain_apply]
        exact τ.2.mem_augmentationIdeal x.1⟩
  invFun τ₀ :=
    ⟨((twistingMorphismEquivTwistingCochain hC).symm ⟨τ₀.1, τ₀.2.1⟩).val,
      ⟨((twistingMorphismEquivTwistingCochain hC).symm ⟨τ₀.1, τ₀.2.1⟩).property,
        fun c ↦ by
          rw [twistingMorphismEquivTwistingCochain_symm_apply]
          exact τ₀.2.2 (Coalgebra.coaugProjKer R C c)⟩⟩
  left_inv τ := Subtype.ext <| by
    have h := congrArg (fun z ↦ z.1)
      ((twistingMorphismEquivTwistingCochain hC).left_inv ⟨τ.1, τ.2.toIsTwistingMorphism⟩)
    exact h
  right_inv τ₀ := Subtype.ext <| by
    have h := congrArg (fun z ↦ z.1)
      ((twistingMorphismEquivTwistingCochain hC).right_inv ⟨τ₀.1, τ₀.2.1⟩)
    exact h

@[simp] theorem augmentedTwistingMorphismEquiv_apply [GradedAlgebra 𝒜]
    (hC : IsCoaugDGCoalgebra G dC) {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA)
    (τ : {τ : C →ₗ[R] A // IsAugmentedTwistingMorphism G dC eA τ})
    (x : LinearMap.ker (Coalgebra.counit (R := R) (A := C))) :
    (augmentedTwistingMorphismEquiv hC eA τ).val x = τ.1 x.1 := by
  rw [augmentedTwistingMorphismEquiv]
  simp only [Equiv.coe_fn_mk, twistingMorphismEquivTwistingCochain_apply]

@[simp] theorem augmentedTwistingMorphismEquiv_symm_apply [GradedAlgebra 𝒜]
    (hC : IsCoaugDGCoalgebra G dC) {hA : TauCeti.IsDGAlgebra 𝒜 dA}
    (eA : TauCeti.DGAlgAugmentation hA)
    (τ₀ : {τ₀ : LinearMap.ker (Coalgebra.counit (R := R) (A := C)) →ₗ[R] A //
      TauCeti.IsTwistingCochain (reducedCoalgebraGrading hC)
        (Coalgebra.kerCounitComul R C) (reducedCoalgebraDiff hC) 𝒜 dA τ₀ ∧
        ∀ x, τ₀ x ∈ eA.augmentationIdeal}) (c : C) :
    ((augmentedTwistingMorphismEquiv hC eA).symm τ₀).val c =
      τ₀.1 (Coalgebra.coaugProjKer R C c) := by
  rw [augmentedTwistingMorphismEquiv]
  simp only [Equiv.coe_fn_symm_mk, twistingMorphismEquivTwistingCochain_symm_apply]

end TwistingCorrespondence

end TwistingMorphism

end PaperLib.BarCobar
