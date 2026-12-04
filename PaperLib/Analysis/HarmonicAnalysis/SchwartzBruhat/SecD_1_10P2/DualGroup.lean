/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.DualSymbol
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.ElementaryModel
public import TauCeti.Analysis.Fourier.Pontryagin.Torus
public import TauCeti.Topology.Algebra.PontryaginDual
public import TauCeti.Topology.Circle.AddCircle
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Functorial Pontryagin Duality, Invariant Differential Operators, and Model Duals

This module establishes functoriality of `DualAddGroup`, `smoothSubalgebra`, and `InvariantDiffOp`
under topological additive group isomorphisms, proves naturality of `charFrequency` and
`dualSymbol`, explicitly computes the Pontryagin dual
`DualAddGroup (ModelGroup m n r F) ≃ₜ+ ModelGroup m r n (DualAddGroup F)`, constructs the
standard dual Lie basis `modelDualLieBasis`, and identifies `dualSymbol` on dual basis monomials
with nonzero complex scalar multiples of `realMonomial γ x * intMonomial δ a`.

## Main declarations

* Functoriality and naturality: `SchwartzBruhat.prodAddCongr`, `SchwartzBruhat.dualAddMap`,
  `SchwartzBruhat.dualAddCongr`, `SchwartzBruhat.dualAddProdEquiv`,
  `SchwartzBruhat.smoothSubalgebraCongr`, `SchwartzBruhat.invariantDiffOpCongr`,
  `SchwartzBruhat.charFrequency_congr_dualAddCongr`,
  `SchwartzBruhat.dualSymbol_invariantDiffOpCongr`,
  `SchwartzBruhat.dualSymbol_invariantDiffOpCongr_symm`.
* Dual symbol algebraic API: `SchwartzBruhat.dualSymbol_zero`, `SchwartzBruhat.dualSymbol_one`,
  `SchwartzBruhat.dualSymbol_add`, `SchwartzBruhat.dualSymbol_smul`.
* Explicit factor and model duals: `SchwartzBruhat.dualEuclidEquiv`,
  `SchwartzBruhat.dualTorusEquiv`, `SchwartzBruhat.dualDiscreteIntEquiv`,
  `SchwartzBruhat.modelDualEquiv`, `SchwartzBruhat.modelDualLieBasis`,
  `SchwartzBruhat.charFrequency_modelDualLieBasis_inl`,
  `SchwartzBruhat.charFrequency_modelDualLieBasis_inr`,
  `SchwartzBruhat.modelDualCoeff`, `SchwartzBruhat.dualSymbol_basisDiffOp_modelDualLieBasis`.

## Source correspondence

* Functorial Pontryagin duality
  $\widehat{\mathbb{R}^m \times \mathbb{T}^n \times \mathbb{Z}^r \times F} \simeq
  \mathbb{R}^m \times \mathbb{T}^r \times \mathbb{Z}^n \times \widehat{F}$,
  naturality of $\mathrm{Diff}(G)$ and dual symbols $p(D')$, and coordinate formula for
  $p(\partial'^{(\gamma,\delta)})$ used in Proposition D.1.10.6.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators

namespace SchwartzBruhat

/-! ### 1. Functoriality of `DualAddGroup`, `smoothSubalgebra`, and `InvariantDiffOp` -/

section Functoriality

/-- Product of two continuous additive group isomorphisms `G₁ × G₂ ≃ₜ+ H₁ × H₂`. -/
def prodAddCongr {G₁ H₁ G₂ H₂ : Type*}
    [AddCommGroup G₁] [TopologicalSpace G₁] [AddCommGroup H₁] [TopologicalSpace H₁]
    [AddCommGroup G₂] [TopologicalSpace G₂] [AddCommGroup H₂] [TopologicalSpace H₂]
    (e₁ : G₁ ≃ₜ+ H₁) (e₂ : G₂ ≃ₜ+ H₂) : G₁ × G₂ ≃ₜ+ H₁ × H₂ where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_add' x y := Prod.ext (map_add e₁ x.1 y.1) (map_add e₂ x.2 y.2)
  continuous_toFun :=
    (e₁.continuous.comp continuous_fst).prodMk (e₂.continuous.comp continuous_snd)
  continuous_invFun :=
    (e₁.symm.continuous.comp continuous_fst).prodMk (e₂.symm.continuous.comp continuous_snd)

@[simp, grind =]
theorem prodAddCongr_apply {G₁ H₁ G₂ H₂ : Type*}
    [AddCommGroup G₁] [TopologicalSpace G₁] [AddCommGroup H₁] [TopologicalSpace H₁]
    [AddCommGroup G₂] [TopologicalSpace G₂] [AddCommGroup H₂] [TopologicalSpace H₂]
    (e₁ : G₁ ≃ₜ+ H₁) (e₂ : G₂ ≃ₜ+ H₂) (p : G₁ × G₂) :
    prodAddCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

@[simp, grind =]
theorem prodAddCongr_symm_apply {G₁ H₁ G₂ H₂ : Type*}
    [AddCommGroup G₁] [TopologicalSpace G₁] [AddCommGroup H₁] [TopologicalSpace H₁]
    [AddCommGroup G₂] [TopologicalSpace G₂] [AddCommGroup H₂] [TopologicalSpace H₂]
    (e₁ : G₁ ≃ₜ+ H₁) (e₂ : G₂ ≃ₜ+ H₂) (q : H₁ × H₂) :
    (prodAddCongr e₁ e₂).symm q = (e₁.symm q.1, e₂.symm q.2) := rfl

/-- Contravariant functoriality of `DualAddGroup` along a continuous additive homomorphism. -/
noncomputable def dualAddMap {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (f : G →ₜ+ H) :
    DualAddGroup H →ₜ+ DualAddGroup G :=
  let fm : Multiplicative G →ₜ* Multiplicative H :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f (Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [map_add]
      continuous_toFun := continuous_ofAdd.comp ((map_continuous f).comp continuous_toAdd) }
  { toFun := fun χ ↦ Additive.ofMul (PontryaginDual.map fm (Additive.toMul χ))
    map_zero' := by
      apply Additive.toMul.injective
      refine PontryaginDual.ext fun x ↦ ?_
      simp [fm]
    map_add' := fun χ ψ ↦ by
      apply Additive.toMul.injective
      refine PontryaginDual.ext fun x ↦ ?_
      simp [fm]
    continuous_toFun := continuous_ofMul.comp
      ((map_continuous (PontryaginDual.map fm)).comp continuous_toMul) }

@[simp, grind =]
theorem dualAddMap_apply_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (f : G →ₜ+ H) (χ : DualAddGroup H) (g : G) :
    (Additive.toMul (dualAddMap f χ)) (Multiplicative.ofAdd g) =
      (Additive.toMul χ) (Multiplicative.ofAdd (f g)) := rfl

/-- Contravariant topological additive group isomorphism on `DualAddGroup` induced by
`e : G ≃ₜ+ H`. -/
noncomputable def dualAddCongr {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (e : G ≃ₜ+ H) :
    DualAddGroup H ≃ₜ+ DualAddGroup G :=
  let ef : G →ₜ+ H := ⟨e.toAddEquiv.toAddMonoidHom, e.continuous⟩
  let eb : H →ₜ+ G := ⟨e.symm.toAddEquiv.toAddMonoidHom, e.symm.continuous⟩
  { toFun := dualAddMap ef
    invFun := dualAddMap eb
    left_inv := fun χ ↦ by
      apply Additive.toMul.injective
      refine PontryaginDual.ext fun x ↦ ?_
      change (Additive.toMul χ)
          (Multiplicative.ofAdd (e (e.symm (Multiplicative.toAdd x)))) = _
      simp
    right_inv := fun ψ ↦ by
      apply Additive.toMul.injective
      refine PontryaginDual.ext fun x ↦ ?_
      change (Additive.toMul ψ)
          (Multiplicative.ofAdd (e.symm (e (Multiplicative.toAdd x)))) = _
      simp
    map_add' := fun χ ψ ↦ map_add (dualAddMap ef) χ ψ
    continuous_toFun := map_continuous (dualAddMap ef)
    continuous_invFun := map_continuous (dualAddMap eb) }

@[simp, grind =]
theorem dualAddCongr_apply_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (e : G ≃ₜ+ H) (χ : DualAddGroup H) (g : G) :
    (Additive.toMul (dualAddCongr e χ)) (Multiplicative.ofAdd g) =
      (Additive.toMul χ) (Multiplicative.ofAdd (e g)) := rfl

@[simp, grind =]
theorem dualAddCongr_symm_apply_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (e : G ≃ₜ+ H) (ψ : DualAddGroup G) (h : H) :
    (Additive.toMul ((dualAddCongr e).symm ψ)) (Multiplicative.ofAdd h) =
      (Additive.toMul ψ) (Multiplicative.ofAdd (e.symm h)) := rfl

/-- Topological additive group isomorphism
`DualAddGroup (G × H) ≃ₜ+ DualAddGroup G × DualAddGroup H` for locally compact additive
groups. -/
noncomputable def dualAddProdEquiv (G H : Type*) [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [AddCommGroup H] [TopologicalSpace H] [LocallyCompactSpace H] :
    DualAddGroup (G × H) ≃ₜ+ DualAddGroup G × DualAddGroup H where
  toFun χ :=
    (dualAddMap (ContinuousAddMonoidHom.inl G H) χ,
      dualAddMap (ContinuousAddMonoidHom.inr G H) χ)
  invFun P := Additive.ofMul
    ⟨{ toFun := fun xy ↦
          (Additive.toMul P.1) (Multiplicative.ofAdd (Multiplicative.toAdd xy).1) *
            (Additive.toMul P.2) (Multiplicative.ofAdd (Multiplicative.toAdd xy).2)
       map_one' := by simp
       map_mul' := fun xy₁ xy₂ ↦ by
         simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
         exact mul_mul_mul_comm _ _ _ _ },
     ((map_continuous (Additive.toMul P.1)).comp (continuous_ofAdd.comp
        (continuous_fst.comp continuous_toAdd))).mul
       ((map_continuous (Additive.toMul P.2)).comp (continuous_ofAdd.comp
        (continuous_snd.comp continuous_toAdd)))⟩
  left_inv χ := by
    apply Additive.toMul.injective
    refine PontryaginDual.ext fun xy ↦ ?_
    rcases xy with ⟨g, h⟩
    change (Additive.toMul χ) (Multiplicative.ofAdd (g, (0 : H))) *
        (Additive.toMul χ) (Multiplicative.ofAdd ((0 : G), h)) =
      (Additive.toMul χ) (Multiplicative.ofAdd (g, h))
    rw [← map_mul, ← ofAdd_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv P := Prod.ext
    (Additive.toMul.injective <| PontryaginDual.ext fun g ↦ by
      change (Additive.toMul P.1) (Multiplicative.ofAdd (Multiplicative.toAdd g, (0 : H)).1) *
          (Additive.toMul P.2) (Multiplicative.ofAdd (Multiplicative.toAdd g, (0 : H)).2) = _
      simp)
    (Additive.toMul.injective <| PontryaginDual.ext fun h ↦ by
      change (Additive.toMul P.1) (Multiplicative.ofAdd ((0 : G), Multiplicative.toAdd h).1) *
          (Additive.toMul P.2) (Multiplicative.ofAdd ((0 : G), Multiplicative.toAdd h).2) = _
      simp)
  map_add' χ₁ χ₂ := Prod.ext
    (map_add (dualAddMap (ContinuousAddMonoidHom.inl G H)) χ₁ χ₂)
    (map_add (dualAddMap (ContinuousAddMonoidHom.inr G H)) χ₁ χ₂)
  continuous_toFun :=
    (map_continuous (dualAddMap (ContinuousAddMonoidHom.inl G H))).prodMk
      (map_continuous (dualAddMap (ContinuousAddMonoidHom.inr G H)))
  continuous_invFun := by
    refine continuous_ofMul.comp ?_
    have hcont : Continuous
        (fun P : DualAddGroup G × DualAddGroup H ↦
          ({ toFun := fun xy : Multiplicative (G × H) ↦
              (Additive.toMul P.1) (Multiplicative.ofAdd (Multiplicative.toAdd xy).1) *
                (Additive.toMul P.2) (Multiplicative.ofAdd (Multiplicative.toAdd xy).2)
             map_one' := by simp
             map_mul' := fun xy₁ xy₂ ↦ by
               simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
               exact mul_mul_mul_comm _ _ _ _
             continuous_toFun :=
               ((map_continuous (Additive.toMul P.1)).comp (continuous_ofAdd.comp
                  (continuous_fst.comp continuous_toAdd))).mul
                 ((map_continuous (Additive.toMul P.2)).comp (continuous_ofAdd.comp
                  (continuous_snd.comp continuous_toAdd))) } :
            PontryaginDual (Multiplicative (G × H)))) := by
      refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
      let evG :
          (DualAddGroup G × DualAddGroup H) × Multiplicative (G × H) → Circle :=
        fun p ↦ (Additive.toMul p.1.1) (Multiplicative.ofAdd (Multiplicative.toAdd p.2).1)
      let evH :
          (DualAddGroup G × DualAddGroup H) × Multiplicative (G × H) → Circle :=
        fun p ↦ (Additive.toMul p.1.2) (Multiplicative.ofAdd (Multiplicative.toAdd p.2).2)
      have hG : Continuous evG :=
        (continuous_eval (F := Multiplicative G →ₜ* Circle)).comp
          ((continuous_toMul.comp (continuous_fst.comp continuous_fst)).prodMk
            (continuous_ofAdd.comp (continuous_fst.comp (continuous_toAdd.comp continuous_snd))))
      have hH : Continuous evH :=
        (continuous_eval (F := Multiplicative H →ₜ* Circle)).comp
          ((continuous_toMul.comp (continuous_snd.comp continuous_fst)).prodMk
            (continuous_ofAdd.comp (continuous_snd.comp (continuous_toAdd.comp continuous_snd))))
      exact hG.mul hH
    exact hcont

@[simp, grind =]
theorem dualAddProdEquiv_apply_fst (G H : Type*) [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [AddCommGroup H] [TopologicalSpace H] [LocallyCompactSpace H]
    (χ : DualAddGroup (G × H)) (g : G) :
    (Additive.toMul (dualAddProdEquiv G H χ).1) (Multiplicative.ofAdd g) =
      (Additive.toMul χ) (Multiplicative.ofAdd (g, (0 : H))) := rfl

@[simp, grind =]
theorem dualAddProdEquiv_apply_snd (G H : Type*) [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [AddCommGroup H] [TopologicalSpace H] [LocallyCompactSpace H]
    (χ : DualAddGroup (G × H)) (h : H) :
    (Additive.toMul (dualAddProdEquiv G H χ).2) (Multiplicative.ofAdd h) =
      (Additive.toMul χ) (Multiplicative.ofAdd ((0 : G), h)) := rfl

@[simp, grind =]
theorem dualAddProdEquiv_symm_apply_apply (G H : Type*) [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [AddCommGroup H] [TopologicalSpace H] [LocallyCompactSpace H]
    (P : DualAddGroup G × DualAddGroup H) (g : G) (h : H) :
    (Additive.toMul ((dualAddProdEquiv G H).symm P)) (Multiplicative.ofAdd (g, h)) =
      (Additive.toMul P.1) (Multiplicative.ofAdd g) *
        (Additive.toMul P.2) (Multiplicative.ofAdd h) := rfl

/-- Functorial `ℂ`-algebra isomorphism `smoothSubalgebra H ≃ₐ[ℂ] smoothSubalgebra G` induced by
precomposition with `e : G ≃ₜ+ H`. -/
def smoothSubalgebraCongr {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) : smoothSubalgebra H ≃ₐ[ℂ] smoothSubalgebra G where
  toFun f :=
    ⟨f ∘ e, by exact (groupSmooth_comp_continuousAddEquiv e).mpr (mem_smoothSubalgebra.mp f.2)⟩
  invFun f :=
    ⟨f ∘ e.symm,
      by exact (groupSmooth_comp_continuousAddEquiv e.symm).mpr (mem_smoothSubalgebra.mp f.2)⟩
  left_inv f := by ext h; simp
  right_inv f := by ext g; simp
  map_mul' _ _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl

@[simp, grind =]
theorem smoothSubalgebraCongr_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (f : smoothSubalgebra H) (g : G) :
    (smoothSubalgebraCongr e f : G → ℂ) g = (f : H → ℂ) (e g) := rfl

@[simp, grind =]
theorem smoothSubalgebraCongr_symm_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (f : smoothSubalgebra G) (h : H) :
    ((smoothSubalgebraCongr e).symm f : H → ℂ) h = (f : G → ℂ) (e.symm h) := rfl

private lemma conj_lieDerivEnd {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (X : ElemLieAlgebra G) :
    (smoothSubalgebraCongr e).symm.toLinearMap.comp
        ((lieDerivEnd X).comp (smoothSubalgebraCongr e).toLinearMap) =
      lieDerivEnd (ElemLieAlgebra.congr e X) := by
  ext h y
  change deriv (fun t : ℝ ↦ (h : H → ℂ) (e (e.symm y + X t))) 0 =
    deriv (fun t : ℝ ↦ (h : H → ℂ) (y + e (X t))) 0
  have hfun : (fun t : ℝ ↦ (h : H → ℂ) (e (e.symm y + X t))) =
      fun t : ℝ ↦ (h : H → ℂ) (y + e (X t)) := by
    funext t; rw [map_add, e.apply_symm_apply]
  rw [hfun]

private lemma conj_invariantDiffOp_mem {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) {E : Module.End ℂ (smoothSubalgebra G)} (hE : E ∈ InvariantDiffOp G) :
    (smoothSubalgebraCongr e).symm.toLinearMap.comp
        (E.comp (smoothSubalgebraCongr e).toLinearMap) ∈
      InvariantDiffOp H := by
  let φ : smoothSubalgebra H ≃ₐ[ℂ] smoothSubalgebra G := smoothSubalgebraCongr e
  let conj : Module.End ℂ (smoothSubalgebra G) →ₐ[ℂ] Module.End ℂ (smoothSubalgebra H) :=
    { toFun := fun T ↦ φ.symm.toLinearMap.comp (T.comp φ.toLinearMap)
      map_one' := by ext f; simp [φ]
      map_mul' := fun T₁ T₂ ↦ by ext f; simp [φ]
      map_zero' := by ext f; simp [φ]
      map_add' := fun T₁ T₂ ↦ by ext f; simp [φ]
      commutes' := fun c ↦ by ext f; simp [Algebra.algebraMap_eq_smul_one, φ] }
  have hle : InvariantDiffOp G ≤ (InvariantDiffOp H).comap conj := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨X, rfl⟩
    change conj (lieDerivEnd X) ∈ InvariantDiffOp H
    rw [show conj (lieDerivEnd X) = lieDerivEnd (ElemLieAlgebra.congr e X) from
      conj_lieDerivEnd e X]
    exact Algebra.subset_adjoin ⟨ElemLieAlgebra.congr e X, rfl⟩
  exact hle hE

/-- Covariant `ℂ`-algebra isomorphism `InvariantDiffOp G ≃ₐ[ℂ] InvariantDiffOp H` induced by
`e : G ≃ₜ+ H`. -/
noncomputable def invariantDiffOpCongr {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) : InvariantDiffOp G ≃ₐ[ℂ] InvariantDiffOp H where
  toFun D := ⟨(smoothSubalgebraCongr e).symm.toLinearMap.comp
    (D.1.comp (smoothSubalgebraCongr e).toLinearMap), by exact conj_invariantDiffOp_mem e D.2⟩
  invFun E := ⟨(smoothSubalgebraCongr e.symm).symm.toLinearMap.comp
    (E.1.comp (smoothSubalgebraCongr e.symm).toLinearMap),
    by exact conj_invariantDiffOp_mem e.symm E.2⟩
  left_inv D := Subtype.ext <| by
    ext f g
    have hf : smoothSubalgebraCongr e (smoothSubalgebraCongr e.symm f) = f := by
      ext x; simp
    change ((D.1 (smoothSubalgebraCongr e (smoothSubalgebraCongr e.symm f)) : G → ℂ)
      (e.symm (e g))) = _
    rw [hf, e.symm_apply_apply]
  right_inv E := Subtype.ext <| by
    ext h y
    have hh : smoothSubalgebraCongr e.symm (smoothSubalgebraCongr e h) = h := by
      ext x; simp
    change ((E.1 (smoothSubalgebraCongr e.symm (smoothSubalgebraCongr e h)) : H → ℂ)
      (e (e.symm y))) = _
    rw [hh, e.apply_symm_apply]
  map_mul' D₁ D₂ := Subtype.ext <| by ext h; simp
  map_add' D₁ D₂ := Subtype.ext <| by ext h; simp
  commutes' c := Subtype.ext <| by ext h; simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =]
theorem invariantDiffOpCongr_apply_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (D : InvariantDiffOp G) (h : smoothSubalgebra H) (y : H) :
    ((invariantDiffOpCongr e D).1 h : H → ℂ) y =
      (D.1 (smoothSubalgebraCongr e h) : G → ℂ) (e.symm y) := rfl

@[simp, grind =]
theorem invariantDiffOpCongr_symm_apply_apply {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (E : InvariantDiffOp H) (f : smoothSubalgebra G) (g : G) :
    (((invariantDiffOpCongr e).symm E).1 f : G → ℂ) g =
      (E.1 (smoothSubalgebraCongr e.symm f) : H → ℂ) (e g) := rfl

@[simp, grind =]
theorem invariantDiffOpCongr_lieDerivOp {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (X : ElemLieAlgebra G) :
    invariantDiffOpCongr e (lieDerivOp X) = lieDerivOp (ElemLieAlgebra.congr e X) :=
  Subtype.ext (conj_lieDerivEnd e X)

@[simp, grind =]
theorem invariantDiffOpCongr_basisDiffOp {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) {ι : Type*} [Fintype ι] (X : ι → ElemLieAlgebra G) (α : ι → ℕ) :
    invariantDiffOpCongr e (basisDiffOp X α) =
      basisDiffOp (fun i ↦ ElemLieAlgebra.congr e (X i)) α := by
  simp [basisDiffOp_def, map_prod]

/-- Naturality of `charFrequency` under `e : G ≃ₜ+ H`. -/
theorem charFrequency_congr_dualAddCongr {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H]
    (e : G ≃ₜ+ H) (Y' : ElemLieAlgebra (DualAddGroup H)) (g : G) :
    charFrequency (ElemLieAlgebra.congr (dualAddCongr e) Y') g = charFrequency Y' (e g) := by
  let Y'' : ElemLieAlgebra (DualAddGroup G) := ElemLieAlgebra.congr (dualAddCongr e) Y'
  let ray : Multiplicative ℝ →ₜ* Circle :=
    ⟨{ toFun := fun t ↦
          (Additive.toMul (Y'' (Multiplicative.toAdd t))) (Multiplicative.ofAdd g)
       map_one' := by
         change (Additive.toMul (Y'' 0)) _ = 1
         rw [map_zero]; rfl
       map_mul' := fun s t ↦ by
         change (Additive.toMul (Y'' (Multiplicative.toAdd s + Multiplicative.toAdd t))) _ = _
         rw [map_add]; rfl },
     (continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd g)).comp
       ((map_continuous Y'').comp continuous_toAdd)⟩
  refine (existsUnique_freq_of_real_circle_hom ray).unique
    (fun t ↦ exp_charFrequency_mul Y'' g t) (fun t ↦ ?_)
  change (Additive.toMul (dualAddCongr e (Y' t))) (Multiplicative.ofAdd g) =
    Circle.exp (charFrequency Y' (e g) * t)
  rw [dualAddCongr_apply_apply, exp_charFrequency_mul]

/-- Naturality of `dualSymbol` under `e : G ≃ₜ+ H`. -/
theorem dualSymbol_invariantDiffOpCongr {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (D' : InvariantDiffOp (DualAddGroup H)) (g : G) :
    dualSymbol (invariantDiffOpCongr (dualAddCongr e) D') g = dualSymbol D' (e g) := by
  let f₁ : InvariantDiffOp (DualAddGroup H) →ₐ[ℂ] smoothSubalgebra G :=
    dualSymbolAlgHom.comp (invariantDiffOpCongr (dualAddCongr e)).toAlgHom
  let f₂ : InvariantDiffOp (DualAddGroup H) →ₐ[ℂ] smoothSubalgebra G :=
    (smoothSubalgebraCongr e).toAlgHom.comp dualSymbolAlgHom
  have heq : f₁ = f₂ := by
    refine AlgHom.ext fun E' ↦ ?_
    obtain ⟨E', hE'⟩ := E'
    refine Algebra.adjoin_induction (s := Set.range (lieDerivEnd (G := DualAddGroup H)))
      (p := fun T hT ↦ f₁ ⟨T, hT⟩ = f₂ ⟨T, hT⟩)
      (by
        rintro _ ⟨Y', rfl⟩
        ext x
        change dualSymbol (invariantDiffOpCongr (dualAddCongr e) (lieDerivOp Y')) x =
          dualSymbol (lieDerivOp Y') (e x)
        rw [invariantDiffOpCongr_lieDerivOp, dualSymbol_lieDerivOp, dualSymbol_lieDerivOp,
          charFrequency_congr_dualAddCongr])
      (fun c ↦ by
        let cOp : InvariantDiffOp (DualAddGroup H) := algebraMap ℂ _ c
        change f₁ cOp = f₂ cOp
        rw [AlgHom.commutes, AlgHom.commutes])
      (fun T₁ T₂ h₁ h₂ ih₁ ih₂ ↦ by
        let a : InvariantDiffOp (DualAddGroup H) := ⟨T₁, h₁⟩
        let b : InvariantDiffOp (DualAddGroup H) := ⟨T₂, h₂⟩
        have ha1 := map_add f₁ a b
        have ha2 := map_add f₂ a b
        change f₁ (a + b) = f₂ (a + b)
        rw [ha1, ha2, ih₁, ih₂])
      (fun T₁ T₂ h₁ h₂ ih₁ ih₂ ↦ by
        let a : InvariantDiffOp (DualAddGroup H) := ⟨T₁, h₁⟩
        let b : InvariantDiffOp (DualAddGroup H) := ⟨T₂, h₂⟩
        have hm1 := map_mul f₁ a b
        have hm2 := map_mul f₂ a b
        change f₁ (a * b) = f₂ (a * b)
        rw [hm1, hm2, ih₁, ih₂])
      hE'
  exact congrArg (fun h : smoothSubalgebra G ↦ (h : G → ℂ) g) (AlgHom.congr_fun heq D')

/-- Inverse naturality of `dualSymbol` under `e : G ≃ₜ+ H`. -/
theorem dualSymbol_invariantDiffOpCongr_symm {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) (D' : InvariantDiffOp (DualAddGroup G)) (g : G) :
    dualSymbol ((invariantDiffOpCongr (dualAddCongr e)).symm D') (e g) = dualSymbol D' g := by
  let E' := (invariantDiffOpCongr (dualAddCongr e)).symm D'
  have h := (dualSymbol_invariantDiffOpCongr e E' g).symm
  rwa [AlgEquiv.apply_symm_apply] at h

@[simp]
theorem dualSymbol_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G] (g : G) :
    dualSymbol (0 : InvariantDiffOp (DualAddGroup G)) g = 0 := by
  have hz := map_zero (dualSymbolAlgHom (G := G))
  exact congrArg (fun h : smoothSubalgebra G ↦ (h : G → ℂ) g) hz

@[simp]
theorem dualSymbol_one {G : Type*} [AddCommGroup G] [TopologicalSpace G] (g : G) :
    dualSymbol (1 : InvariantDiffOp (DualAddGroup G)) g = 1 := by
  have ho := map_one (dualSymbolAlgHom (G := G))
  exact congrArg (fun h : smoothSubalgebra G ↦ (h : G → ℂ) g) ho

@[simp]
theorem dualSymbol_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (D₁' D₂' : InvariantDiffOp (DualAddGroup G)) (g : G) :
    dualSymbol (D₁' + D₂') g = dualSymbol D₁' g + dualSymbol D₂' g := by
  have ha := map_add (dualSymbolAlgHom (G := G)) D₁' D₂'
  exact congrArg (fun h : smoothSubalgebra G ↦ (h : G → ℂ) g) ha

@[simp]
theorem dualSymbol_smul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (c : ℂ) (D' : InvariantDiffOp (DualAddGroup G)) (g : G) :
    dualSymbol (c • D') g = c * dualSymbol D' g := by
  have hs := map_smul (dualSymbolAlgHom (G := G)) c D'
  exact congrArg (fun h : smoothSubalgebra G ↦ (h : G → ℂ) g) hs

end Functoriality

/-! ### 2. Explicit duals of model factors and `modelDualLieBasis` -/

section ModelDuals

/-- Coordinate frequency `ξ i : ℝ` of a character `χ : DualAddGroup (Fin m → ℝ)` along the
`i`-th coordinate ray. -/
noncomputable def euclidCoordFreq (m : ℕ) (χ : DualAddGroup (Fin m → ℝ)) (i : Fin m) : ℝ :=
  (existsUnique_freq_of_real_circle_hom
    ⟨{ toFun := fun t ↦
          (Additive.toMul χ) (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd t)))
       map_one' := by simp
       map_mul' := fun s t ↦ by simp [toAdd_mul, Pi.single_add, ofAdd_add, map_mul] },
     (map_continuous (Additive.toMul χ)).comp
       (continuous_ofAdd.comp ((continuous_single i).comp continuous_toAdd))⟩).choose

/-- Exponential formula for `χ` along the `i`-th Euclidean coordinate axis. -/
theorem exp_euclidCoordFreq_mul (m : ℕ) (χ : DualAddGroup (Fin m → ℝ)) (i : Fin m) (t : ℝ) :
    (Additive.toMul χ) (Multiplicative.ofAdd (Pi.single i t)) =
      Circle.exp (euclidCoordFreq m χ i * t) := by
  let φ : Multiplicative ℝ →ₜ* Circle :=
    ⟨{ toFun := fun s ↦
          (Additive.toMul χ) (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd s)))
       map_one' := by simp
       map_mul' := fun s₁ s₂ ↦ by simp [toAdd_mul, Pi.single_add, ofAdd_add, map_mul] },
     (map_continuous (Additive.toMul χ)).comp
       (continuous_ofAdd.comp ((continuous_single i).comp continuous_toAdd))⟩
  exact (existsUnique_freq_of_real_circle_hom φ).choose_spec.1 t

/-- Canonical topological additive isomorphism `DualAddGroup (Fin m → ℝ) ≃ₜ+ (Fin m → ℝ)`. -/
noncomputable def dualEuclidEquiv (m : ℕ) : DualAddGroup (Fin m → ℝ) ≃ₜ+ (Fin m → ℝ) where
  toFun χ := euclidCoordFreq m χ
  invFun ξ := Additive.ofMul
    ⟨{ toFun := fun x ↦ Circle.exp (∑ i : Fin m, ξ i * Multiplicative.toAdd x i)
       map_one' := by simp
       map_mul' := fun x y ↦ by
         simp only [toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, Circle.exp_add] },
     Circle.exp.continuous.comp
       (continuous_finsetSum _ fun i _ ↦
         continuous_const.mul ((continuous_apply i).comp continuous_toAdd))⟩
  left_inv χ := by
    apply Additive.toMul.injective
    refine PontryaginDual.ext fun x ↦ ?_
    have hx : x = Multiplicative.ofAdd (∑ i : Fin m, Pi.single i (Multiplicative.toAdd x i)) := by
      rw [Finset.univ_sum_single (Multiplicative.toAdd x), ofAdd_toAdd]
    conv_rhs => rw [hx, ofAdd_sum, map_prod]
    simp_rw [exp_euclidCoordFreq_mul]
    have hprod : ∀ s : Finset (Fin m),
        ∏ i ∈ s, Circle.exp (euclidCoordFreq m χ i * Multiplicative.toAdd x i) =
          Circle.exp (∑ i ∈ s, euclidCoordFreq m χ i * Multiplicative.toAdd x i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Circle.exp_add]
    exact (hprod Finset.univ).symm
  right_inv ξ := funext fun i ↦ by
    let φ : Multiplicative ℝ →ₜ* Circle :=
      ⟨{ toFun := fun s ↦
            Circle.exp (∑ j : Fin m, ξ j * (Pi.single i (Multiplicative.toAdd s) : Fin m → ℝ) j)
         map_one' := by simp
         map_mul' := fun s₁ s₂ ↦ by simp [toAdd_mul, Pi.single_add, mul_add, Finset.sum_add_distrib,
           Circle.exp_add] },
       Circle.exp.continuous.comp
         (continuous_finsetSum _ fun j _ ↦
           continuous_const.mul
             ((continuous_apply j).comp ((continuous_single i).comp continuous_toAdd)))⟩
    refine (existsUnique_freq_of_real_circle_hom φ).unique
      (existsUnique_freq_of_real_circle_hom φ).choose_spec.1 (fun t ↦ ?_)
    change Circle.exp (∑ j : Fin m, ξ j * (Pi.single i t : Fin m → ℝ) j) = Circle.exp (ξ i * t)
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  map_add' χ₁ χ₂ := funext fun i ↦ by
    let φ : Multiplicative ℝ →ₜ* Circle :=
      ⟨{ toFun := fun s ↦
            (Additive.toMul (χ₁ + χ₂)) (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd s)))
         map_one' := by simp
         map_mul' := fun s₁ s₂ ↦ by simp [toAdd_mul, Pi.single_add, ofAdd_add, map_mul] },
       (map_continuous (Additive.toMul (χ₁ + χ₂))).comp
         (continuous_ofAdd.comp ((continuous_single i).comp continuous_toAdd))⟩
    refine (existsUnique_freq_of_real_circle_hom φ).unique
      (existsUnique_freq_of_real_circle_hom φ).choose_spec.1 (fun t ↦ ?_)
    change (Additive.toMul (χ₁ + χ₂)) (Multiplicative.ofAdd (Pi.single i t)) =
      Circle.exp ((euclidCoordFreq m χ₁ i + euclidCoordFreq m χ₂ i) * t)
    rw [toMul_add, PontryaginDual.mul_apply, exp_euclidCoordFreq_mul, exp_euclidCoordFreq_mul,
      ← Circle.exp_add, add_mul]
  continuous_toFun := by
    let hom : DualAddGroup (Fin m → ℝ) →+ (Fin m → ℝ) :=
      { toFun := euclidCoordFreq m
        map_zero' := funext fun i ↦ by
          let φ : Multiplicative ℝ →ₜ* Circle :=
            ⟨{ toFun := fun s ↦
                  (Additive.toMul (0 : DualAddGroup (Fin m → ℝ)))
                    (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd s)))
               map_one' := by simp
               map_mul' := fun _ _ ↦ by simp },
             continuous_const⟩
          refine (existsUnique_freq_of_real_circle_hom φ).unique
            (existsUnique_freq_of_real_circle_hom φ).choose_spec.1 (fun t ↦ ?_)
          change (1 : Circle) = Circle.exp (0 * t)
          simp
        map_add' := fun χ₁ χ₂ ↦ funext fun i ↦ by
          let φ : Multiplicative ℝ →ₜ* Circle :=
            ⟨{ toFun := fun s ↦
                  (Additive.toMul (χ₁ + χ₂))
                    (Multiplicative.ofAdd (Pi.single i (Multiplicative.toAdd s)))
               map_one' := by simp
               map_mul' := fun s₁ s₂ ↦ by simp [toAdd_mul, Pi.single_add, ofAdd_add, map_mul] },
             (map_continuous (Additive.toMul (χ₁ + χ₂))).comp
               (continuous_ofAdd.comp ((continuous_single i).comp continuous_toAdd))⟩
          refine (existsUnique_freq_of_real_circle_hom φ).unique
            (existsUnique_freq_of_real_circle_hom φ).choose_spec.1 (fun t ↦ ?_)
          change (Additive.toMul (χ₁ + χ₂)) (Multiplicative.ofAdd (Pi.single i t)) =
            Circle.exp ((euclidCoordFreq m χ₁ i + euclidCoordFreq m χ₂ i) * t)
          rw [toMul_add, PontryaginDual.mul_apply, exp_euclidCoordFreq_mul, exp_euclidCoordFreq_mul,
            ← Circle.exp_add, add_mul] }
    refine continuous_of_continuousAt_zero hom (continuousAt_pi.mpr fun i ↦ ?_)
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let t₀ : ℝ := Real.pi / ε
    have ht₀ : 0 < t₀ := div_pos Real.pi_pos hε
    let K : Set (Multiplicative (Fin m → ℝ)) :=
      (fun r : ℝ ↦ Multiplicative.ofAdd (Pi.single i r)) '' Set.Icc (0 : ℝ) t₀
    have hK : IsCompact K :=
      isCompact_Icc.image (continuous_ofAdd.comp
        (continuous_single (A := fun _ : Fin m ↦ ℝ) i))
    let V : Set (DualAddGroup (Fin m → ℝ)) :=
      Additive.toMul ⁻¹' {ψ : PontryaginDual (Multiplicative (Fin m → ℝ)) |
        Set.MapsTo ψ K (Circle.centeredArc (Real.pi / 2))}
    have hV_open : IsOpen V :=
      (isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK
        (Circle.isOpen_centeredArc (Real.pi / 2)))).preimage continuous_toMul
    have h0V : (0 : DualAddGroup (Fin m → ℝ)) ∈ V := by
      intro x _
      rw [toMul_zero, PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    refine eventually_nhds_iff.mpr ⟨V, fun χ hχV ↦ ?_, hV_open, h0V⟩
    have h0_eq : hom 0 i = 0 := by simp [hom.map_zero]
    rw [Real.dist_eq, h0_eq, sub_zero]
    have hlt : |euclidCoordFreq m χ i * t₀| < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      let w : ℝ := euclidCoordFreq m χ i
      have hw_ne : w ≠ 0 := by intro hw0; simp [w, hw0] at hge; linarith [Real.pi_pos]
      let τ : ℝ := (Real.pi / 2) / |w|
      have hτle : τ ≤ t₀ := by
        rw [abs_mul, abs_of_pos ht₀] at hge
        exact (div_le_iff₀ (abs_pos.mpr hw_ne)).mpr (by simpa [mul_comm] using hge)
      have hmem : (Additive.toMul χ) (Multiplicative.ofAdd (Pi.single i τ)) ∈
          Circle.centeredArc (Real.pi / 2) :=
        hχV ⟨τ, ⟨by positivity, hτle⟩, rfl⟩
      rw [exp_euclidCoordFreq_mul, Circle.mem_centeredArc (by linarith [Real.pi_pos])] at hmem
      have hval : |w * τ| = Real.pi / 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ τ)]
        exact mul_div_cancel₀ (Real.pi / 2) (abs_ne_zero.mpr hw_ne)
      have harg : |Complex.arg (Circle.exp (w * τ))| = Real.pi / 2 := by
        rw [Circle.arg_exp (by linarith [neg_abs_le (w * τ), Real.pi_pos])
          (by linarith [le_abs_self (w * τ), Real.pi_pos]), hval]
      exact lt_irrefl _ (harg ▸ hmem)
    rw [abs_mul, abs_of_pos ht₀] at hlt
    have hdiv : |euclidCoordFreq m χ i| < (Real.pi / 2) / t₀ := (lt_div_iff₀ ht₀).mpr hlt
    have heq : (Real.pi / 2) / t₀ = ε / 2 := by
      dsimp [t₀]; field_simp [Real.pi_pos.ne', hε.ne']
    rw [heq] at hdiv
    exact hdiv.trans (half_lt_self hε)
  continuous_invFun := by
    refine continuous_ofMul.comp (ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_)
    exact Circle.exp.continuous.comp
      (continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).mul
          ((continuous_apply i).comp (continuous_toAdd.comp continuous_snd)))

@[simp, grind =]
theorem dualEuclidEquiv_symm_apply_apply (m : ℕ) (ξ x : Fin m → ℝ) :
    (Additive.toMul ((dualEuclidEquiv m).symm ξ)) (Multiplicative.ofAdd x) =
      Circle.exp (∑ i : Fin m, ξ i * x i) := rfl

/-- Compactness of `UnitAddTorus (Fin n)` via `TauCeti.unitAddTorusEquivPiCircle`. -/
theorem compactSpace_unitAddTorus (n : ℕ) : CompactSpace (UnitAddTorus (Fin n)) :=
  TauCeti.unitAddTorusEquivPiCircle.symm.compactSpace

/-- Local compactness of `UnitAddTorus (Fin n)`. -/
theorem locallyCompactSpace_unitAddTorus (n : ℕ) :
    LocallyCompactSpace (UnitAddTorus (Fin n)) :=
  let _ := compactSpace_unitAddTorus n
  inferInstance

/-- Canonical topological additive isomorphism
`DualAddGroup (UnitAddTorus (Fin n)) ≃ₜ+ (Fin n → ℤ)`. -/
noncomputable def dualTorusEquiv (n : ℕ) :
    DualAddGroup (UnitAddTorus (Fin n)) ≃ₜ+ (Fin n → ℤ) := by
  let toCircleProd (χ : DualAddGroup (UnitAddTorus (Fin n))) : PontryaginDual (Fin n → Circle) :=
    ⟨{ toFun := fun z ↦ (Additive.toMul χ)
          (Multiplicative.ofAdd (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z)))
       map_one' := by simp
       map_mul' := fun z₁ z₂ ↦ by simp [ofMul_mul, map_add, ofAdd_add] },
     (map_continuous (Additive.toMul χ)).comp
       (continuous_ofAdd.comp ((map_continuous TauCeti.unitAddTorusEquivPiCircle.symm).comp
         continuous_ofMul))⟩
  let fromIntProd (k : Fin n → ℤ) : DualAddGroup (UnitAddTorus (Fin n)) :=
    Additive.ofMul
      ({ toFun := fun z ↦ ∏ j : Fin n, AddCircle.toCircle (Multiplicative.toAdd z j) ^ k j
         map_one' := by simp
         map_mul' := fun z₁ z₂ ↦ by
           simp only [toAdd_mul, Pi.add_apply, AddCircle.toCircle_add, mul_zpow,
             Finset.prod_mul_distrib]
         continuous_toFun := continuous_finsetProd (Finset.univ : Finset (Fin n))
           (f := fun j (z : Multiplicative (UnitAddTorus (Fin n))) ↦
             AddCircle.toCircle (Multiplicative.toAdd z j) ^ k j)
           fun j _ ↦ (AddCircle.continuous_toCircle.comp
             ((continuous_apply j).comp continuous_toAdd)).zpow (k j) } :
        PontryaginDual (Multiplicative (UnitAddTorus (Fin n))))
  have hcomp : CompactSpace (Multiplicative (UnitAddTorus (Fin n))) :=
    let _ := compactSpace_unitAddTorus n
    inferInstanceAs (CompactSpace (UnitAddTorus (Fin n)))
  have hdisc : DiscreteTopology (DualAddGroup (UnitAddTorus (Fin n))) := by
    have _ : CompactSpace (Multiplicative (UnitAddTorus (Fin n))) := hcomp
    exact inferInstanceAs
      (DiscreteTopology (PontryaginDual (Multiplicative (UnitAddTorus (Fin n)))))
  exact
    { toFun := fun χ ↦ (TauCeti.finiteProductCircleCharacters.symm (toCircleProd χ)).toAdd
      invFun := fromIntProd
      left_inv := fun χ ↦ by
        apply Additive.toMul.injective
        refine PontryaginDual.ext fun x ↦ ?_
        have hx := DFunLike.congr_fun
          (TauCeti.circleProductCharacter_finiteProductCircleCharacters_symm (toCircleProd χ))
          (Additive.toMul (TauCeti.unitAddTorusEquivPiCircle (Multiplicative.toAdd x)))
        have hlhs :
            (Additive.toMul (fromIntProd
              (TauCeti.finiteProductCircleCharacters.symm (toCircleProd χ)).toAdd)) x =
              TauCeti.circleProductCharacter
                (TauCeti.finiteProductCircleCharacters.symm (toCircleProd χ)).toAdd
                (Additive.toMul (TauCeti.unitAddTorusEquivPiCircle (Multiplicative.toAdd x))) := by
          rw [TauCeti.circleProductCharacter_apply]
          change (∏ j : Fin n, AddCircle.toCircle (Multiplicative.toAdd x j) ^
              (TauCeti.finiteProductCircleCharacters.symm (toCircleProd χ)).toAdd j) =
            ∏ j : Fin n,
              (Additive.toMul (TauCeti.unitAddTorusEquivPiCircle (Multiplicative.toAdd x))) j ^
                (TauCeti.finiteProductCircleCharacters.symm (toCircleProd χ)).toAdd j
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [TauCeti.toMul_unitAddTorusEquivPiCircle_apply]
        have hrhs :
            (toCircleProd χ)
                (Additive.toMul (TauCeti.unitAddTorusEquivPiCircle (Multiplicative.toAdd x))) =
              (Additive.toMul χ) x := by
          change (Additive.toMul χ) (Multiplicative.ofAdd
            (TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul
              (Additive.toMul (TauCeti.unitAddTorusEquivPiCircle (Multiplicative.toAdd x)))))) = _
          rw [ofMul_toMul, ContinuousAddEquiv.symm_apply_apply, ofAdd_toAdd]
        exact hlhs.trans (hx.trans hrhs)
      right_inv := fun k ↦ by
        have hψ : toCircleProd (fromIntProd k) = TauCeti.circleProductCharacter k := by
          refine PontryaginDual.ext fun z ↦ ?_
          rw [TauCeti.circleProductCharacter_apply]
          change ∏ j : Fin n, AddCircle.toCircle
              ((TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z)) j) ^ k j =
            ∏ j : Fin n, z j ^ k j
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← TauCeti.toMul_unitAddTorusEquivPiCircle_apply,
            ContinuousAddEquiv.apply_symm_apply, toMul_ofMul]
        change (TauCeti.finiteProductCircleCharacters.symm (toCircleProd (fromIntProd k))).toAdd = k
        rw [hψ, TauCeti.finiteProductCircleCharacters_symm_circleProductCharacter]
      map_add' := fun χ₁ χ₂ ↦ by
        have hmul : toCircleProd (χ₁ + χ₂) = toCircleProd χ₁ * toCircleProd χ₂ := by
          refine PontryaginDual.ext fun z ↦ ?_; rfl
        rw [hmul, map_mul, toAdd_mul]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

@[simp, grind =]
theorem dualTorusEquiv_symm_apply_apply (n : ℕ) (k : Fin n → ℤ) (z : UnitAddTorus (Fin n)) :
    (Additive.toMul ((dualTorusEquiv n).symm k)) (Multiplicative.ofAdd z) =
      ∏ j : Fin n, AddCircle.toCircle (z j) ^ k j := by
  change ∏ j : Fin n, AddCircle.toCircle (z j) ^ k j = _
  rfl

/-- Canonical topological additive isomorphism
`DualAddGroup (Fin r → ℤ) ≃ₜ+ UnitAddTorus (Fin r)`. -/
noncomputable def dualDiscreteIntEquiv (r : ℕ) :
    DualAddGroup (Fin r → ℤ) ≃ₜ+ UnitAddTorus (Fin r) :=
  let _ : DiscreteTopology (Multiplicative (Fin r → ℤ)) :=
    inferInstanceAs (DiscreteTopology (Fin r → ℤ))
  let fromTorusHom (w : UnitAddTorus (Fin r)) : PontryaginDual (Multiplicative (Fin r → ℤ)) :=
    ⟨{ toFun := fun a ↦ ∏ l : Fin r, AddCircle.toCircle (w l) ^ Multiplicative.toAdd a l
       map_one' := by simp
       map_mul' := fun a₁ a₂ ↦ by
         simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] },
     continuous_of_discreteTopology⟩
  { toFun := fun χ l ↦ (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
      ((Additive.toMul χ) (Multiplicative.ofAdd (Pi.single l (1 : ℤ) : Fin r → ℤ)))
    invFun := fun w ↦ Additive.ofMul (fromTorusHom w)
    left_inv := fun χ ↦ by
      apply Additive.toMul.injective
      refine PontryaginDual.ext fun a ↦ ?_
      have hsum : Multiplicative.toAdd a =
          ∑ l : Fin r, Multiplicative.toAdd a l • Pi.single l (1 : ℤ) := by
        ext l'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [← ofAdd_toAdd a, hsum, ofAdd_sum, map_prod]
      change (∏ l : Fin r, AddCircle.toCircle
          ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
            ((Additive.toMul χ) (Multiplicative.ofAdd (Pi.single l (1 : ℤ) : Fin r → ℤ)))) ^
            Multiplicative.toAdd a l) =
        ∏ l : Fin r, (Additive.toMul χ)
          (Multiplicative.ofAdd (Multiplicative.toAdd a l • (Pi.single l (1 : ℤ) : Fin r → ℤ)))
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [ofAdd_zsmul, map_zpow, ← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0),
        Homeomorph.apply_symm_apply]
    right_inv := fun w ↦ funext fun l ↦ by
      have hprod : ∏ l' : Fin r,
          AddCircle.toCircle (w l') ^ (Pi.single l (1 : ℤ) : Fin r → ℤ) l' =
          AddCircle.toCircle (w l) := by
        rw [Finset.prod_eq_single l]
        · simp
        · intro l' _ hl'; simp [Pi.single_eq_of_ne hl']
        · intro hl; exact absurd (Finset.mem_univ l) hl
      change (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
        (∏ l' : Fin r, AddCircle.toCircle (w l') ^ (Pi.single l (1 : ℤ) : Fin r → ℤ) l') = w l
      rw [hprod, ← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0),
        Homeomorph.symm_apply_apply]
    map_add' := fun χ₁ χ₂ ↦ funext fun l ↦ by
      apply (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).injective
      let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
      let g := Multiplicative.ofAdd (Pi.single l (1 : ℤ) : Fin r → ℤ)
      change e (e.symm ((Additive.toMul (χ₁ + χ₂)) g)) =
        e (e.symm ((Additive.toMul χ₁) g) + e.symm ((Additive.toMul χ₂) g))
      rw [e.apply_symm_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
      have h1 : AddCircle.toCircle (e.symm ((Additive.toMul χ₁) g)) = (Additive.toMul χ₁) g := by
        rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0)]
        exact e.apply_symm_apply _
      have h2 : AddCircle.toCircle (e.symm ((Additive.toMul χ₂) g)) = (Additive.toMul χ₂) g := by
        rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0)]
        exact e.apply_symm_apply _
      rw [h1, h2]
      rfl
    continuous_toFun := continuous_pi fun l ↦ by
      have hcont : Continuous fun χ : DualAddGroup (Fin r → ℤ) ↦
          (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
            ((Additive.toMul χ) (Multiplicative.ofAdd (Pi.single l (1 : ℤ) : Fin r → ℤ))) :=
        (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm.continuous.comp
          ((continuous_eval_const (F := Multiplicative (Fin r → ℤ) →ₜ* Circle)
            (Multiplicative.ofAdd (Pi.single l (1 : ℤ) : Fin r → ℤ))).comp continuous_toMul)
      exact hcont
    continuous_invFun := by
      refine continuous_ofMul.comp
        (ContinuousMonoidHom.continuous_of_continuous_uncurry fromTorusHom ?_)
      refine continuous_prod_of_discrete_right.mpr fun a ↦ ?_
      exact continuous_finsetProd (Finset.univ : Finset (Fin r))
        (f := fun l (w : UnitAddTorus (Fin r)) ↦
          AddCircle.toCircle (w l) ^ Multiplicative.toAdd a l)
        fun l _ ↦ (AddCircle.continuous_toCircle.comp (continuous_apply l)).zpow
          (Multiplicative.toAdd a l) }

@[simp, grind =]
theorem dualDiscreteIntEquiv_symm_apply_apply (r : ℕ) (w : UnitAddTorus (Fin r)) (a : Fin r → ℤ) :
    (Additive.toMul ((dualDiscreteIntEquiv r).symm w)) (Multiplicative.ofAdd a) =
      ∏ l : Fin r, AddCircle.toCircle (w l) ^ a l := rfl

/-- Canonical topological additive group isomorphism
`DualAddGroup (ModelGroup m n r F) ≃ₜ+ ModelGroup m r n (DualAddGroup F)` for a discrete
abelian group `F`. -/
noncomputable def modelDualEquiv (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    DualAddGroup (ModelGroup m n r F) ≃ₜ+ ModelGroup m r n (DualAddGroup F) :=
  let _ : LocallyCompactSpace (UnitAddTorus (Fin n)) := locallyCompactSpace_unitAddTorus n
  let step1 := dualAddProdEquiv (Fin m → ℝ) (UnitAddTorus (Fin n) × (Fin r → ℤ) × F)
  let step2 := prodAddCongr (ContinuousAddEquiv.refl (DualAddGroup (Fin m → ℝ)))
    (dualAddProdEquiv (UnitAddTorus (Fin n)) ((Fin r → ℤ) × F))
  let step3 := prodAddCongr (ContinuousAddEquiv.refl (DualAddGroup (Fin m → ℝ)))
    (prodAddCongr (ContinuousAddEquiv.refl (DualAddGroup (UnitAddTorus (Fin n))))
      (dualAddProdEquiv (Fin r → ℤ) F))
  let step4 := prodAddCongr (dualEuclidEquiv m)
    (prodAddCongr (dualTorusEquiv n)
      (prodAddCongr (dualDiscreteIntEquiv r) (ContinuousAddEquiv.refl (DualAddGroup F))))
  let swapMid :
      (Fin n → ℤ) × UnitAddTorus (Fin r) × DualAddGroup F ≃ₜ+
        UnitAddTorus (Fin r) × (Fin n → ℤ) × DualAddGroup F :=
    { toFun := fun p ↦ (p.2.1, p.1, p.2.2)
      invFun := fun q ↦ (q.2.1, q.1, q.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      continuous_invFun := (continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)) }
  let step5 := prodAddCongr (ContinuousAddEquiv.refl (Fin m → ℝ)) swapMid
  step1.trans (step2.trans (step3.trans (step4.trans step5)))

@[simp, grind =]
theorem modelDualEquiv_symm_apply_apply {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    (ξ : Fin m → ℝ) (w : UnitAddTorus (Fin r)) (k : Fin n → ℤ) (ψ : DualAddGroup F)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    (Additive.toMul ((modelDualEquiv m n r F).symm (ξ, w, k, ψ)))
        (Multiplicative.ofAdd (x, z, a, b)) =
      Circle.exp (∑ i : Fin m, ξ i * x i) *
        (∏ j : Fin n, AddCircle.toCircle (z j) ^ k j) *
          (∏ l : Fin r, AddCircle.toCircle (w l) ^ a l) *
            (Additive.toMul ψ) (Multiplicative.ofAdd b) := by
  let _ : LocallyCompactSpace (UnitAddTorus (Fin n)) := locallyCompactSpace_unitAddTorus n
  have hL :
      (modelDualEquiv m n r F).symm (ξ, w, k, ψ) =
        (dualAddProdEquiv (Fin m → ℝ) (UnitAddTorus (Fin n) × (Fin r → ℤ) × F)).symm
          ((dualEuclidEquiv m).symm ξ,
            (dualAddProdEquiv (UnitAddTorus (Fin n)) ((Fin r → ℤ) × F)).symm
              ((dualTorusEquiv n).symm k,
                (dualAddProdEquiv (Fin r → ℤ) F).symm ((dualDiscreteIntEquiv r).symm w, ψ))) :=
    rfl
  rw [hL, dualAddProdEquiv_symm_apply_apply, dualEuclidEquiv_symm_apply_apply,
    dualAddProdEquiv_symm_apply_apply, dualTorusEquiv_symm_apply_apply,
    dualAddProdEquiv_symm_apply_apply, dualDiscreteIntEquiv_symm_apply_apply]
  simp only [mul_assoc]

/-- The Pontryagin dual of a finite discrete additive group is discrete. -/
theorem discreteTopology_dualAddGroup_of_finite (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] :
    DiscreteTopology (DualAddGroup F) := by
  have _ : CompactSpace F := Finite.compactSpace
  have _ : CompactSpace (Multiplicative F) := inferInstanceAs (CompactSpace F)
  exact inferInstanceAs (DiscreteTopology (PontryaginDual (Multiplicative F)))

/-- Standard `(Fin m ⊕ Fin r)`-indexed `ℝ`-basis of
`ElemLieAlgebra (DualAddGroup (ModelGroup m n r F))` transported along
`(modelDualEquiv m n r F).symm`. -/
noncomputable def modelDualLieBasis (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F] :
    Module.Basis (Fin m ⊕ Fin r) ℝ (ElemLieAlgebra (DualAddGroup (ModelGroup m n r F))) :=
  let _ : DiscreteTopology (DualAddGroup F) := discreteTopology_dualAddGroup_of_finite F
  (modelLieBasis m r n (DualAddGroup F)).map (ElemLieAlgebra.congr (modelDualEquiv m n r F).symm)

@[simp, grind =]
theorem modelDualLieBasis_apply {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (idx : Fin m ⊕ Fin r) (t : ℝ) :
    modelDualLieBasis m n r F idx t =
      let _ : DiscreteTopology (DualAddGroup F) := discreteTopology_dualAddGroup_of_finite F
      (modelDualEquiv m n r F).symm (modelLieBasis m r n (DualAddGroup F) idx t) := by
  let _ : DiscreteTopology (DualAddGroup F) := discreteTopology_dualAddGroup_of_finite F
  change (ElemLieAlgebra.congr (modelDualEquiv m n r F).symm)
      (modelLieBasis m r n (DualAddGroup F) idx) t = _
  rfl

/-- Evaluation of `charFrequency` on the real generators `Sum.inl i` of `modelDualLieBasis`. -/
@[simp, grind =]
theorem charFrequency_modelDualLieBasis_inl {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (i : Fin m) (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    charFrequency (modelDualLieBasis m n r F (Sum.inl i)) (x, z, a, b) = x i := by
  let _ : DiscreteTopology (DualAddGroup F) := discreteTopology_dualAddGroup_of_finite F
  let X' := modelDualLieBasis m n r F (Sum.inl i)
  let φ : Multiplicative ℝ →ₜ* Circle :=
    ⟨{ toFun := fun t ↦
          (Additive.toMul (X' (Multiplicative.toAdd t))) (Multiplicative.ofAdd (x, z, a, b))
       map_one' := by change (Additive.toMul (X' 0)) _ = 1; rw [map_zero]; rfl
       map_mul' := fun s t ↦ by
         change (Additive.toMul (X' (Multiplicative.toAdd s + Multiplicative.toAdd t))) _ = _
         rw [map_add]; rfl },
     (continuous_eval_const (F := Multiplicative (ModelGroup m n r F) →ₜ* Circle)
        (Multiplicative.ofAdd (x, z, a, b))).comp ((map_continuous X').comp continuous_toAdd)⟩
  refine (existsUnique_freq_of_real_circle_hom φ).unique
    (fun t ↦ exp_charFrequency_mul X' (x, z, a, b) t) (fun t ↦ ?_)
  change (Additive.toMul (modelDualLieBasis m n r F (Sum.inl i) t))
      (Multiplicative.ofAdd (x, z, a, b)) = Circle.exp (x i * t)
  rw [modelDualLieBasis_apply]; dsimp only
  rw [modelLieBasis_inl_apply, modelDualEquiv_symm_apply_apply]
  simp only [Pi.zero_apply, zpow_zero, AddCircle.toCircle_zero, one_zpow, Finset.prod_const_one,
    mul_one, toMul_zero, PontryaginDual.one_apply]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Evaluation of `charFrequency` on the torus generators `Sum.inr l` of `modelDualLieBasis`. -/
@[simp, grind =]
theorem charFrequency_modelDualLieBasis_inr {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (l : Fin r) (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    charFrequency (modelDualLieBasis m n r F (Sum.inr l)) (x, z, a, b) =
      2 * Real.pi * (a l : ℝ) := by
  let _ : DiscreteTopology (DualAddGroup F) := discreteTopology_dualAddGroup_of_finite F
  let X' := modelDualLieBasis m n r F (Sum.inr l)
  let φ : Multiplicative ℝ →ₜ* Circle :=
    ⟨{ toFun := fun t ↦
          (Additive.toMul (X' (Multiplicative.toAdd t))) (Multiplicative.ofAdd (x, z, a, b))
       map_one' := by change (Additive.toMul (X' 0)) _ = 1; rw [map_zero]; rfl
       map_mul' := fun s t ↦ by
         change (Additive.toMul (X' (Multiplicative.toAdd s + Multiplicative.toAdd t))) _ = _
         rw [map_add]; rfl },
     (continuous_eval_const (F := Multiplicative (ModelGroup m n r F) →ₜ* Circle)
        (Multiplicative.ofAdd (x, z, a, b))).comp ((map_continuous X').comp continuous_toAdd)⟩
  refine (existsUnique_freq_of_real_circle_hom φ).unique
    (fun t ↦ exp_charFrequency_mul X' (x, z, a, b) t) (fun t ↦ ?_)
  change (Additive.toMul (modelDualLieBasis m n r F (Sum.inr l) t))
      (Multiplicative.ofAdd (x, z, a, b)) = Circle.exp (2 * Real.pi * (a l : ℝ) * t)
  rw [modelDualLieBasis_apply]; dsimp only
  rw [modelLieBasis_inr_apply, modelDualEquiv_symm_apply_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Circle.exp_zero, one_mul, zpow_zero,
    Finset.prod_const_one, toMul_zero, PontryaginDual.one_apply, mul_one]
  rw [Finset.prod_eq_single l]
  · simp only [Pi.single_eq_same, mul_one, AddCircle.toCircle_apply_mk, div_one]
    apply Circle.coe_injective
    rw [Circle.coe_zpow, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  · intro l' _ hl'
    simp [Pi.single_eq_of_ne hl']
  · intro hl; exact absurd (Finset.mem_univ l) hl

/-- Nonzero complex scaling constant `(∏ i, i ^ γ_i) * (∏ l, (2πi) ^ δ_l)` appearing in the
coordinate dual symbol `p(∂'^{(γ,δ)})` on `ModelGroup m n r F`. -/
noncomputable def modelDualCoeff {m r : ℕ} (γ : Fin m → ℕ) (δ : Fin r → ℕ) : ℂ :=
  (∏ i : Fin m, Complex.I ^ γ i) * ∏ l : Fin r, (2 * Real.pi * Complex.I) ^ δ l

/-- Definitional unfolding of `modelDualCoeff`. -/
theorem modelDualCoeff_def {m r : ℕ} (γ : Fin m → ℕ) (δ : Fin r → ℕ) :
    modelDualCoeff γ δ =
      (∏ i : Fin m, Complex.I ^ γ i) * ∏ l : Fin r, (2 * Real.pi * Complex.I) ^ δ l := rfl

/-- `modelDualCoeff γ δ` is always nonzero. -/
theorem modelDualCoeff_ne_zero {m r : ℕ} (γ : Fin m → ℕ) (δ : Fin r → ℕ) :
    modelDualCoeff γ δ ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ Complex.I_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ ?_)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

/-- Exact coordinate formula for the dual symbol of a basis monomial differential operator
`basisDiffOp (modelDualLieBasis m n r F) (Sum.elim γ δ)` on `ModelGroup m n r F`. -/
@[grind =]
theorem dualSymbol_basisDiffOp_modelDualLieBasis {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    (γ : Fin m → ℕ) (δ : Fin r → ℕ)
    (x : Fin m → ℝ) (z : UnitAddTorus (Fin n)) (a : Fin r → ℤ) (b : F) :
    dualSymbol (basisDiffOp (modelDualLieBasis m n r F) (Sum.elim γ δ)) (x, z, a, b) =
      modelDualCoeff γ δ * realMonomial γ x * intMonomial δ a := by
  rw [dualSymbol_basisDiffOp, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, charFrequency_modelDualLieBasis_inl,
    charFrequency_modelDualLieBasis_inr]
  have hL : (∏ i : Fin m, (Complex.I * (x i : ℂ)) ^ γ i) =
      (∏ i : Fin m, Complex.I ^ γ i) * realMonomial γ x := by
    rw [realMonomial_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow]
  have hR : (∏ l : Fin r, (Complex.I * ((2 * Real.pi * (a l : ℝ) : ℝ) : ℂ)) ^ δ l) =
      (∏ l : Fin r, (2 * Real.pi * Complex.I) ^ δ l) * intMonomial δ a := by
    rw [intMonomial_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [← mul_pow]; congr 1; push_cast; ring
  rw [hL, hR, modelDualCoeff_def]
  ring

end ModelDuals

end SchwartzBruhat
