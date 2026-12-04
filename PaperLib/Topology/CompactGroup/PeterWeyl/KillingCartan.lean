module

public import PaperLib.Algebra.Lie.Compact
public import PaperLib.Topology.CompactGroup.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Algebra.Lie.Weights.Diagonalizable
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
public import TauCeti.Geometry.Lie.Subgroup.Weyl.Group
public import TauCeti.LinearAlgebra.Complex.Conjugation

import PaperLib.Geometry.Lie.CompactLieAlgebra
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Algebra.Lie.InvariantForm.Positive
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.Center

/-!
# Complexified Maximal Tori, Killing Root Reflections, and Birkhoff Lie Differentials

This module establishes the Lie-algebraic and root-reflection foundations for outer automorphism
splitting on center-free compact connected Lie groups:

1. Functorial Lie-algebra equivalences `bAutLieEquiv` induced by `BirkhoffAut L` via automatic
   smoothness of continuous Lie group automorphisms.
2. Two-plane orthogonal exponential rotation `Ad_lieExp_twoPlane_rotation` and positive-definiteness
   plus automorphism invariance of `-killingForm` on center-free compact Lie algebras.
3. Complexified maximal-torus Cartan subalgebras `complexifiedTorusSubalgebra`, purely imaginary
   root evaluation `torusWeightIm`, exponential root-space action, and explicit group-level Weyl
   reflections `exists_weyl_reflection_of_root`.

## Main declarations

- `TopologicalGroup.bAutLieEquiv`
- `TopologicalGroup.killingForm_neg_posDef_and_aut_invariant`
- `TopologicalGroup.complexifiedTorusSubalgebra`
- `TopologicalGroup.isCartanSubalgebra_complexifiedTorusSubalgebra`
- `TopologicalGroup.torusWeightIm`
- `TopologicalGroup.exists_weyl_reflection_of_root`
-/

@[expose] public section

noncomputable section

open Complex Filter Function LieAlgebra LieModule Set Topology
open TauCeti TauCeti.Lie
open scoped BigOperators ContDiff Manifold Pointwise TensorProduct

universe u

namespace TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section BirkhoffAutDifferential

/-- Smooth group automorphism associated to `φ : BirkhoffAut L` on a finite-dimensional smooth real
Lie group `L`. -/
def bAutSmoothHom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    (φ : BirkhoffAut L) : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ L L :=
  (⟨φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom,
    φ.toContinuousMulEquiv.continuous⟩ : L →ₜ* L).toContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E)

/-- Lie algebra automorphism of `LeftInvariantDerivation 𝓘(ℝ, E) L` induced by `φ : BirkhoffAut L`.
-/
def bAutLieEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    (φ : BirkhoffAut L) :
    LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let f := bAutSmoothHom (E := E) φ
  let g := bAutSmoothHom (E := E) φ⁻¹
  have hfg : f.comp g = ContMDiffMonoidMorphism.id :=
    DFunLike.ext _ _ fun x ↦ by simp [f, g, bAutSmoothHom, φ.apply_inv_self x]
  have hgf : g.comp f = ContMDiffMonoidMorphism.id :=
    DFunLike.ext _ _ fun x ↦ by simp [f, g, bAutSmoothHom, φ.inv_apply_self x]
  have hlfg : (lieMap f).comp (lieMap g) = LieHom.id := by
    rw [← lieMap_comp, hfg, lieMap_id]
    rfl
  have hlgf : (lieMap g).comp (lieMap f) = LieHom.id := by
    rw [← lieMap_comp, hgf, lieMap_id]
    rfl
  exact
    { lieMap f with
      invFun := lieMap g
      left_inv := fun X ↦ LieHom.congr_fun hlgf X
      right_inv := fun X ↦ LieHom.congr_fun hlfg X }

theorem bAutLieEquiv_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L] :
    bAutLieEquiv (E := E) (1 : BirkhoffAut L) = LieEquiv.refl := by
  refine LieEquiv.ext fun X ↦ ?_
  have hid : bAutSmoothHom (E := E) (1 : BirkhoffAut L) = ContMDiffMonoidMorphism.id :=
    DFunLike.ext _ _ fun _ ↦ by simp [bAutSmoothHom]
  change lieMap (bAutSmoothHom (E := E) (1 : BirkhoffAut L)) X = X
  rw [hid, lieMap_id]
  rfl

theorem bAutLieEquiv_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    (φ ψ : BirkhoffAut L) (X : LeftInvariantDerivation 𝓘(ℝ, E) L) :
    bAutLieEquiv (E := E) (φ * ψ) X = bAutLieEquiv (E := E) φ (bAutLieEquiv (E := E) ψ X) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hmul : bAutSmoothHom (E := E) (φ * ψ) =
      (bAutSmoothHom (E := E) φ).comp (bAutSmoothHom (E := E) ψ) :=
    DFunLike.ext _ _ fun _ ↦ by simp [bAutSmoothHom]
  change lieMap (bAutSmoothHom (E := E) (φ * ψ)) X =
    lieMap (bAutSmoothHom (E := E) φ) (lieMap (bAutSmoothHom (E := E) ψ) X)
  rw [hmul, lieMap_comp]
  rfl

theorem bAutLieEquiv_inv_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    (φ : BirkhoffAut L) :
    bAutLieEquiv (E := E) φ⁻¹ = (bAutLieEquiv (E := E) φ).symm := by
  refine LieEquiv.ext fun X ↦ ?_
  change lieMap (bAutSmoothHom (E := E) φ⁻¹) X = lieMap (bAutSmoothHom (E := E) φ⁻¹) X
  rfl

theorem map_lieExp_bAutLieEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] (φ : BirkhoffAut L) (X : LeftInvariantDerivation 𝓘(ℝ, E) L) :
    φ (lieExp (I := 𝓘(ℝ, E)) X) = lieExp (I := 𝓘(ℝ, E)) (bAutLieEquiv (E := E) φ X) := by
  have h := map_lieExp (bAutSmoothHom (E := E) φ) X
  rw [bAutSmoothHom, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] at h
  exact h

theorem bAutLieEquiv_conj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [IsTopologicalGroup L] (g : L) :
    bAutLieEquiv (E := E) (BirkhoffAut.conj g) = Ad (I := 𝓘(ℝ, E)) g := by
  let _ : ContMDiffMul 𝓘(ℝ, E) 1 L := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  refine LieEquiv.ext fun X ↦ ?_
  apply oneParameterSubgroup_injective (I := 𝓘(ℝ, E)) (G := L)
  ext s
  obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective s
  rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← map_lieExp_bAutLieEquiv, BirkhoffAut.conj_apply, conj_lieExp, map_smul]

theorem eq_one_of_bAutLieEquiv_eq_refl
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [ConnectedSpace L] {φ : BirkhoffAut L}
    (hφ : ∀ X : LeftInvariantDerivation 𝓘(ℝ, E) L, bAutLieEquiv (E := E) φ X = X) :
    φ = 1 := by
  let S : Subgroup L :=
    { carrier := {x : L | φ x = x}
      one_mem' := map_one φ
      mul_mem' := fun {a b} ha hb ↦ by
        change φ (a * b) = a * b
        rw [map_mul, ha, hb]
      inv_mem' := fun {a} ha ↦ by
        change φ a⁻¹ = a⁻¹
        rw [map_inv, ha] }
  have hle : Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := L))) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    change φ (lieExp (I := 𝓘(ℝ, E)) X) = lieExp (I := 𝓘(ℝ, E)) X
    rw [map_lieExp_bAutLieEquiv, hφ X]
  rw [closure_range_lieExp_eq_top (I := 𝓘(ℝ, E)) (G := L)] at hle
  refine BirkhoffAut.ext fun x ↦ ?_
  have hx : x ∈ S := hle (Subgroup.mem_top x)
  exact hx

theorem map_lieSubalgebraOfSubgroup_bAutLieEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] {T : Subgroup L} (hT_cl : IsClosed (T : Set L)) (φ : BirkhoffAut L)
    (hT_map : T.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom = T) :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T).map (bAutLieEquiv (E := E) φ).toLieHom =
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T := by
  ext Y
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [mem_lieSubalgebraOfSubgroup hT_cl] at hX ⊢
    intro t
    change lieExp (I := 𝓘(ℝ, E)) (t • bAutLieEquiv (E := E) φ X) ∈ T
    rw [← map_smul, ← map_lieExp_bAutLieEquiv]
    exact hT_map.le ⟨lieExp (I := 𝓘(ℝ, E)) (t • X), hX t, rfl⟩
  · intro hY
    refine ⟨(bAutLieEquiv (E := E) φ).symm Y, ?_, (bAutLieEquiv (E := E) φ).apply_symm_apply Y⟩
    rw [mem_lieSubalgebraOfSubgroup hT_cl] at hY ⊢
    intro t
    rw [← bAutLieEquiv_inv_symm, ← map_smul, ← map_lieExp_bAutLieEquiv]
    obtain ⟨z, hz, hφz⟩ := hT_map.ge (hY t)
    have hinv : φ⁻¹ (lieExp (I := 𝓘(ℝ, E)) (t • Y)) = z := by
      rw [← hφz]
      exact φ.inv_apply_self z
    exact hinv ▸ hz

end BirkhoffAutDifferential

section TwoPlaneAndKilling

/-- Orthogonal 2-plane rotation formula for `Ad (lieExp A)` under an `ad`-invariant symmetric
positive-definite bilinear form. -/
theorem Ad_lieExp_twoPlane_rotation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G]
    (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G))
    (hsymm : B.IsSymm)
    (hpos : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) G, x ≠ 0 → 0 < B x x)
    (hinv : B.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) G))
    {A U V : LeftInvariantDerivation 𝓘(ℝ, E) G} {θ : ℝ}
    (hAU : ⁅A, U⁆ = -θ • V) (hAV : ⁅A, V⁆ = θ • U) :
    Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) A) U = Real.cos θ • U - Real.sin θ • V := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := G)
    BoundarylessManifold.isInteriorPoint
  let eMod : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ[ℝ] E :=
    groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, E)) (G := G)
  let A' := eLie A
  let u' := eLie U
  let v' := eLie V
  let uE : E := eMod u'
  let vE : E := eMod v'
  let B_tan : LinearMap.BilinForm ℝ E :=
    B.compl₁₂ (eLie.symm.toLinearMap.comp eMod.symm.toLinearMap)
      (eLie.symm.toLinearMap.comp eMod.symm.toLinearMap)
  let b_clm : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp B_tan)
  let A_op : E →L[ℝ] E := (Module.End.toContinuousLinearMap E)
    (eMod.conj (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) A'))
  have hA_apply : ∀ y : GroupLieAlgebra 𝓘(ℝ, E) G, A_op (eMod y) = eMod ⁅A', y⁆ := fun y ↦ by
    change (eMod.conj (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) A')) (eMod y) = eMod ⁅A', y⁆
    simp [LinearEquiv.conj_apply]
  have hb_eq : ∀ x y : E, b_clm x y = B (eLie.symm (eMod.symm x)) (eLie.symm (eMod.symm y)) :=
    fun x y ↦ by simp [b_clm, B_tan]
  have hA_skew : ∀ w : E, b_clm (A_op w) w = 0 := fun w ↦ by
    let y : GroupLieAlgebra 𝓘(ℝ, E) G := eMod.symm w
    have hw : w = eMod y := (eMod.apply_symm_apply w).symm
    rw [hb_eq, hw, hA_apply y, eMod.symm_apply_apply, eMod.symm_apply_apply,
      eLie.symm.map_lie, eLie.symm_apply_apply]
    have hi := hinv A (eLie.symm y) (eLie.symm y)
    linarith [hsymm.eq ⁅A, eLie.symm y⁆ (eLie.symm y)]
  let f_orb : ℝ → E := fun s ↦
    (show E from tangentAd (I := 𝓘(ℝ, E)) (mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) (s • A')) u')
  let g_trig : ℝ → E := fun s ↦ Real.cos (θ * s) • uE - Real.sin (θ * s) • vE
  let diff_fn : ℝ → E := fun s ↦ f_orb s - g_trig s
  have hdiff_deriv : ∀ s : ℝ, HasDerivAt diff_fn (A_op (diff_fn s)) s := fun s ↦ by
    have hf := hasDerivAt_tangentAd_mulInvariantExp_smul_apply (I := 𝓘(ℝ, E)) (G := G) A' u' s
    have hlin : HasDerivAt (fun r : ℝ ↦ θ * r) θ s := by
      simpa using (hasDerivAt_id s).const_mul θ
    have hg1 := ((Real.hasDerivAt_cos (θ * s)).comp s hlin).smul_const uE
    have hg2 := ((Real.hasDerivAt_sin (θ * s)).comp s hlin).smul_const vE
    have hg := hg1.sub hg2
    have hau : A_op uE = (-θ) • vE := by
      dsimp only [uE, vE, A', u', v']
      rw [hA_apply, ← eLie.map_lie, hAU, neg_smul, map_neg, map_smul, map_neg, map_smul, neg_smul]
    have hav : A_op vE = θ • uE := by
      dsimp only [uE, vE, A', u', v']
      rw [hA_apply, ← eLie.map_lie, hAV, map_smul, map_smul]
    have hAg : A_op (g_trig s) =
        (-Real.sin (θ * s) * θ) • uE - (Real.cos (θ * s) * θ) • vE := by
      dsimp only [g_trig]
      rw [map_sub, map_smul, map_smul, hau, hav, smul_smul, smul_smul]
      have hc1 : Real.cos (θ * s) * (-θ) = -(Real.cos (θ * s) * θ) := by ring
      have hc2 : -Real.sin (θ * s) * θ = -(Real.sin (θ * s) * θ) := by ring
      rw [hc1, hc2, neg_smul, neg_smul]
      abel
    have hsub := hf.sub (hg.congr_deriv hAg.symm)
    rwa [← map_sub A_op (f_orb s) (g_trig s)] at hsub
  let E_fn : ℝ → ℝ := fun s ↦ b_clm (diff_fn s) (diff_fn s)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E_fn 0 s := fun s ↦ by
    have hd := (ContinuousLinearMap.isBoundedBilinearMap b_clm).hasFDerivAt (diff_fn s, diff_fn s)
    have hp := (hdiff_deriv s).hasFDerivAt.prodMk (hdiff_deriv s).hasFDerivAt
    refine ((hd.comp s hp).hasDerivAt).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    change b_clm (diff_fn s) (A_op (diff_fn s)) + b_clm (A_op (diff_fn s)) (diff_fn s) = 0
    have hsymm_b : b_clm (diff_fn s) (A_op (diff_fn s)) = b_clm (A_op (diff_fn s)) (diff_fn s) := by
      rw [hb_eq, hb_eq]
      exact hsymm.eq _ _
    linarith [hA_skew (diff_fn s)]
  have hE_const : E_fn 1 = E_fn 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
      (fun s ↦ (hE_deriv s).deriv) 1 0
  have hdiff0 : diff_fn 0 = 0 := by
    have hf0 : f_orb 0 = uE := by
      dsimp only [f_orb]
      rw [zero_smul, mulInvariantExp_zero, tangentAd_one, LieEquiv.refl_apply]
      rfl
    have hg0 : g_trig 0 = uE := by simp [g_trig]
    change f_orb 0 - g_trig 0 = 0
    rw [hf0, hg0, sub_self]
  have hE1 : E_fn 1 = 0 := by
    rw [hE_const]
    simp [E_fn, hdiff0]
  have hdiff1 : diff_fn 1 = 0 := by
    by_contra hne
    have hne' : eLie.symm (eMod.symm (diff_fn 1)) ≠ 0 := fun h0 ↦
      hne (eMod.symm.injective (eLie.symm.injective (h0.trans (map_zero _).symm)))
    have hE1' : B (eLie.symm (eMod.symm (diff_fn 1))) (eLie.symm (eMod.symm (diff_fn 1))) = 0 := by
      simpa [E_fn, hb_eq] using hE1
    exact (hpos _ hne').ne' hE1'
  have htan : f_orb 1 = g_trig 1 := sub_eq_zero.mp hdiff1
  dsimp only [f_orb, g_trig] at htan
  rw [one_smul, mul_one] at htan
  have hexp_eq : lieExp (I := 𝓘(ℝ, E)) A = mulInvariantExp (I := 𝓘(ℝ, E)) (G := G) A' := by
    dsimp only [A']
    rw [lieExp_eq_mulInvariantExp,
      ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply BoundarylessManifold.isInteriorPoint]
  refine EquivLike.injective eLie (EquivLike.injective eMod ?_)
  rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
  dsimp only [eLie]
  rw [leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, hexp_eq]
  exact htan

/-- On a compact real Lie algebra with trivial center, `𝔤` is Killing and `-killingForm ℝ 𝔤` is
symmetric, strictly positive-definite, `ad`-invariant, and invariant under every Lie algebra
automorphism. -/
theorem killingForm_neg_posDef_and_aut_invariant
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [LieAlgebra.IsCompact 𝔤]
    (hcent : LieAlgebra.center ℝ 𝔤 = ⊥) :
    LieAlgebra.IsKilling ℝ 𝔤 ∧
      (-killingForm ℝ 𝔤).IsSymm ∧
      (∀ x : 𝔤, x ≠ 0 → 0 < (-killingForm ℝ 𝔤) x x) ∧
      (-killingForm ℝ 𝔤).lieInvariant 𝔤 ∧
      (∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤),
        (-killingForm ℝ 𝔤) (σ x) (σ y) = (-killingForm ℝ 𝔤) x y) := by
  let _ : FiniteDimensional ℝ 𝔤 := LieAlgebra.IsCompact.finiteDimensional
  have hrad_cent : LieAlgebra.radical ℝ 𝔤 = LieAlgebra.center ℝ 𝔤 :=
    LieAlgebra.HasCentralRadical.radical_eq_center
  have _ : LieAlgebra.HasTrivialRadical ℝ 𝔤 := ⟨hrad_cent.trans hcent⟩
  have hKill : LieAlgebra.IsKilling ℝ 𝔤 := inferInstance
  let BK : LinearMap.BilinForm ℝ 𝔤 := -killingForm ℝ 𝔤
  have hsymm : BK.IsSymm :=
    ⟨fun x y ↦ congrArg Neg.neg ((LieModule.traceForm_isSymm ℝ 𝔤 𝔤).eq x y)⟩
  have hnonneg : ∀ z : 𝔤, 0 ≤ BK z z := fun z ↦
    neg_nonneg.mpr (LieAlgebra.IsCompact.killingForm_self_nonpos z)
  have hpos : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x := fun x hx ↦ by
    refine lt_of_le_of_ne (hnonneg x) fun hzero ↦ hx ?_
    have hker : x ∈ LinearMap.ker (killingForm ℝ 𝔤) := by
      rw [LinearMap.mem_ker]
      ext y
      have hsq : BK y x ^ 2 ≤ 0 := by
        have hsymm' : LinearMap.IsSymm BK := ⟨fun a b ↦ hsymm.eq a b⟩
        simpa [← hzero, hsymm.eq x y] using BK.apply_sq_le_of_symm hnonneg hsymm' x y
      have h0 : BK y x = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      have hsymm0 : BK x y = 0 := (hsymm.eq x y).trans h0
      exact neg_eq_zero.mp hsymm0
    rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot, Submodule.mem_bot] at hker
    exact hker
  have hinv : BK.lieInvariant 𝔤 := fun x y z ↦ by
    dsimp only [BK, LinearMap.neg_apply, LinearMap.BilinForm.neg_left]
    have h1 := LieModule.traceForm_lieInvariant ℝ 𝔤 𝔤 x y z
    linarith
  have haut : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y := fun σ x y ↦ by
    dsimp only [BK, LinearMap.neg_apply]
    congr 1
    rw [LieModule.traceForm_apply_apply, LieModule.traceForm_apply_apply]
    have hconj : LieModule.toEnd ℝ 𝔤 𝔤 (σ x) ∘ₗ LieModule.toEnd ℝ 𝔤 𝔤 (σ y) =
        σ.toLinearEquiv.conj (LieModule.toEnd ℝ 𝔤 𝔤 x ∘ₗ LieModule.toEnd ℝ 𝔤 𝔤 y) := by
      ext z
      simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap,
        LieEquiv.coe_toLinearEquiv, LieModule.toEnd_apply_apply]
      have hz : z = σ (σ.symm z) := (σ.apply_symm_apply z).symm
      conv_lhs => rw [hz]
      rw [← σ.map_lie, ← σ.map_lie]
      rfl
    rw [hconj, LinearMap.trace_conj']
  exact ⟨hKill, hsymm, hpos, hinv, haut⟩

theorem complex_smul_tmul_parts {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    (c : ℂ) (X Y : 𝔤) :
    c • ((1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y) =
      (1 : ℂ) ⊗ₜ[ℝ] (c.re • X - c.im • Y) + Complex.I ⊗ₜ[ℝ] (c.re • Y + c.im • X) := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
  have hre1 : (c.re : ℂ) = c.re • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
  have him1 : (c.im : ℂ) = c.im • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
  have hreI : (c.re : ℂ) * Complex.I = c.re • Complex.I := (Complex.real_smul).symm
  have himI : (c.im : ℂ) * Complex.I = c.im • Complex.I := (Complex.real_smul).symm
  conv_lhs => rw [hc]
  rw [add_smul, smul_add, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    mul_assoc (c.im : ℂ) Complex.I Complex.I, Complex.I_mul_I, mul_neg, mul_one,
    TensorProduct.neg_tmul, ← TensorProduct.tmul_neg, hreI, himI, hre1, him1,
    TensorProduct.smul_tmul, TensorProduct.smul_tmul,
    TensorProduct.smul_tmul, TensorProduct.smul_tmul, smul_neg]
  have h1 : (1 : ℂ) ⊗ₜ[ℝ] (c.re • X - c.im • Y) =
      (1 : ℂ) ⊗ₜ[ℝ] (c.re • X) + (1 : ℂ) ⊗ₜ[ℝ] (-(c.im • Y)) := by
    rw [sub_eq_add_neg, TensorProduct.tmul_add]
  rw [h1, TensorProduct.tmul_add]
  abel

theorem tmulConj_lie {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (u v : ℂ ⊗[ℝ] 𝔤) :
    TauCeti.tmulConj 𝔤 ⁅u, v⁆ = ⁅TauCeti.tmulConj 𝔤 u, TauCeti.tmulConj 𝔤 v⁆ := by
  induction u with
  | tmul c x =>
    induction v with
    | tmul d y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul,
        TauCeti.tmulConj_tmul, LieAlgebra.ExtendScalars.bracket_tmul, map_mul]
    | add v₁ v₂ hv₁ hv₂ =>
      rw [lie_add, map_add, hv₁, hv₂, map_add, lie_add]
  | add u₁ u₂ hu₁ hu₂ =>
    rw [add_lie, map_add, hu₁, hu₂, map_add, add_lie]

/-- Hermitian squared norm on `ℂ ⊗[ℝ] 𝔤` associated to a bilinear form `BK` on `𝔤`. -/
def complexBilinNormSq {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (u : ℂ ⊗[ℝ] 𝔤) : ℝ :=
  BK (TauCeti.realPart 𝔤 u) (TauCeti.realPart 𝔤 u) +
    BK (TauCeti.imaginaryPart 𝔤 u) (TauCeti.imaginaryPart 𝔤 u)

@[simp]
theorem complexBilinNormSq_zero {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) :
    complexBilinNormSq BK 0 = 0 := by
  simp [complexBilinNormSq]

theorem complexBilinNormSq_props {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm : BK.IsSymm)
    (hpos : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x)
    (haut : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y) :
    (∀ u, 0 ≤ complexBilinNormSq BK u) ∧
    (∀ u, complexBilinNormSq BK u = 0 ↔ u = 0) ∧
    (∀ (c : ℂ) (u : ℂ ⊗[ℝ] 𝔤), complexBilinNormSq BK (c • u) = ‖c‖ ^ 2 * complexBilinNormSq BK u) ∧
    (∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (u : ℂ ⊗[ℝ] 𝔤),
      complexBilinNormSq BK (σ.baseChange ℂ u) = complexBilinNormSq BK u) := by
  have hnonneg_BK : ∀ x : 𝔤, 0 ≤ BK x x := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact (hpos x hx).le
  have hnn : ∀ u, 0 ≤ complexBilinNormSq BK u :=
    fun u ↦ add_nonneg (hnonneg_BK _) (hnonneg_BK _)
  have hzero : ∀ u, complexBilinNormSq BK u = 0 ↔ u = 0 := fun u ↦ by
    constructor
    · intro h0
      dsimp only [complexBilinNormSq] at h0
      have hr0 : TauCeti.realPart 𝔤 u = 0 := by
        by_contra hne
        linarith [hpos _ hne, hnonneg_BK (TauCeti.imaginaryPart 𝔤 u)]
      have hi0 : TauCeti.imaginaryPart 𝔤 u = 0 := by
        by_contra hne
        linarith [hpos _ hne, hnonneg_BK (TauCeti.realPart 𝔤 u)]
      rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 u, hr0, hi0,
        TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
    · rintro rfl
      simp [complexBilinNormSq]
  have hsmul : ∀ (c : ℂ) (u : ℂ ⊗[ℝ] 𝔤),
      complexBilinNormSq BK (c • u) = ‖c‖ ^ 2 * complexBilinNormSq BK u := fun c u ↦ by
    let X := TauCeti.realPart 𝔤 u
    let Y := TauCeti.imaginaryPart 𝔤 u
    have hcu : c • u = (1 : ℂ) ⊗ₜ[ℝ] (c.re • X - c.im • Y) +
        Complex.I ⊗ₜ[ℝ] (c.re • Y + c.im • X) := by
      conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 u]
      exact complex_smul_tmul_parts c X Y
    have hre : TauCeti.realPart 𝔤 (c • u) = c.re • X - c.im • Y := by
      rw [hcu]
      simp
    have him : TauCeti.imaginaryPart 𝔤 (c • u) = c.re • Y + c.im • X := by
      rw [hcu]
      simp
    dsimp only [complexBilinNormSq]
    rw [hre, him, Complex.sq_norm, Complex.normSq_apply]
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    have hXY : BK Y X = BK X Y := hsymm.eq Y X
    dsimp only [X, Y] at hXY ⊢
    rw [hXY]
    ring
  have hinv_aut : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (u : ℂ ⊗[ℝ] 𝔤),
      complexBilinNormSq BK (σ.baseChange ℂ u) = complexBilinNormSq BK u := fun σ u ↦ by
    let X := TauCeti.realPart 𝔤 u
    let Y := TauCeti.imaginaryPart 𝔤 u
    have hsu : σ.baseChange ℂ u = (1 : ℂ) ⊗ₜ[ℝ] (σ X) + Complex.I ⊗ₜ[ℝ] (σ Y) := by
      conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 u]
      rw [map_add, LieEquiv.baseChange_tmul, LieEquiv.baseChange_tmul]
    have hre : TauCeti.realPart 𝔤 (σ.baseChange ℂ u) = σ X := by
      rw [hsu]
      simp
    have him : TauCeti.imaginaryPart 𝔤 (σ.baseChange ℂ u) = σ Y := by
      rw [hsu]
      simp
    dsimp only [complexBilinNormSq]
    rw [hre, him, haut σ X X, haut σ Y Y]
  exact ⟨hnn, hzero, hsmul, hinv_aut⟩

end TwoPlaneAndKilling

section ComplexifiedTorusAndWeylReflections

/-- Complexified Lie subalgebra `(LieHom.baseChange ℂ 𝔱.incl).range` inside `ℂ ⊗[ℝ] 𝔤`. -/
def complexifiedTorusSubalgebra {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔱 : LieSubalgebra ℝ 𝔤) : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤) :=
  (LieHom.baseChange ℂ 𝔱.incl).range

theorem mem_complexifiedTorusSubalgebra_iff {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔱 : LieSubalgebra ℝ 𝔤) (z : ℂ ⊗[ℝ] 𝔤) :
    z ∈ complexifiedTorusSubalgebra 𝔱 ↔
      TauCeti.realPart 𝔤 z ∈ 𝔱 ∧ TauCeti.imaginaryPart 𝔤 z ∈ 𝔱 := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul w
    change TauCeti.realPart 𝔤 (LieHom.baseChange ℂ 𝔱.incl ((1 : ℂ) ⊗ₜ[ℝ] x +
        Complex.I ⊗ₜ[ℝ] y)) ∈ 𝔱 ∧
      TauCeti.imaginaryPart 𝔤 (LieHom.baseChange ℂ 𝔱.incl ((1 : ℂ) ⊗ₜ[ℝ] x +
        Complex.I ⊗ₜ[ℝ] y)) ∈ 𝔱
    rw [map_add, LieHom.baseChange_tmul, LieHom.baseChange_tmul]
    change TauCeti.realPart 𝔤 ((1 : ℂ) ⊗ₜ[ℝ] x.1 + Complex.I ⊗ₜ[ℝ] y.1) ∈ 𝔱 ∧
      TauCeti.imaginaryPart 𝔤 ((1 : ℂ) ⊗ₜ[ℝ] x.1 + Complex.I ⊗ₜ[ℝ] y.1) ∈ 𝔱
    simp [x.2, y.2]
  · rintro ⟨hr, hi⟩
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨TauCeti.realPart 𝔤 z, hr⟩ : 𝔱) +
      Complex.I ⊗ₜ[ℝ] (⟨TauCeti.imaginaryPart 𝔤 z, hi⟩ : 𝔱), ?_⟩
    change LieHom.baseChange ℂ 𝔱.incl ((1 : ℂ) ⊗ₜ[ℝ] ⟨TauCeti.realPart 𝔤 z, hr⟩ +
      Complex.I ⊗ₜ[ℝ] ⟨TauCeti.imaginaryPart 𝔤 z, hi⟩) = z
    rw [map_add, LieHom.baseChange_tmul, LieHom.baseChange_tmul]
    exact TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z

theorem one_tmul_mem_complexifiedTorusSubalgebra {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {𝔱 : LieSubalgebra ℝ 𝔤} {A : 𝔤} (hA : A ∈ 𝔱) :
    (1 : ℂ) ⊗ₜ[ℝ] A ∈ complexifiedTorusSubalgebra 𝔱 :=
  (mem_complexifiedTorusSubalgebra_iff 𝔱 _).mpr ⟨by simp [hA], by simp [𝔱.zero_mem]⟩

theorem map_complexifiedTorusSubalgebra_baseChange {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {𝔱 : LieSubalgebra ℝ 𝔤} (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (hσ : 𝔱.map σ.toLieHom = 𝔱) :
    (complexifiedTorusSubalgebra 𝔱).map (σ.baseChange ℂ).toLieHom =
      complexifiedTorusSubalgebra 𝔱 := by
  ext w
  rw [LieSubalgebra.mem_map, mem_complexifiedTorusSubalgebra_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hr, hi⟩ := (mem_complexifiedTorusSubalgebra_iff 𝔱 z).mp hz
    change TauCeti.realPart 𝔤 (σ.baseChange ℂ z) ∈ 𝔱 ∧
      TauCeti.imaginaryPart 𝔤 (σ.baseChange ℂ z) ∈ 𝔱
    have hsz : σ.baseChange ℂ z =
        (1 : ℂ) ⊗ₜ[ℝ] (σ (TauCeti.realPart 𝔤 z)) +
          Complex.I ⊗ₜ[ℝ] (σ (TauCeti.imaginaryPart 𝔤 z)) := by
      conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z]
      rw [map_add, LieEquiv.baseChange_tmul, LieEquiv.baseChange_tmul]
    rw [hsz]
    exact ⟨by simpa using hσ.le ⟨_, hr, rfl⟩, by simpa using hσ.le ⟨_, hi, rfl⟩⟩
  · rintro ⟨hr, hi⟩
    obtain ⟨x, hx, hsx⟩ := hσ.ge hr
    obtain ⟨y, hy, hsy⟩ := hσ.ge hi
    have hx' : TauCeti.realPart 𝔤 ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) ∈ 𝔱 := by
      simpa using (show x ∈ 𝔱 from hx)
    have hy' : TauCeti.imaginaryPart 𝔤 ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) ∈ 𝔱 := by
      simpa using (show y ∈ 𝔱 from hy)
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y,
      (mem_complexifiedTorusSubalgebra_iff 𝔱 _).mpr ⟨hx', hy'⟩, ?_⟩
    change σ.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y) = w
    rw [map_add, LieEquiv.baseChange_tmul, LieEquiv.baseChange_tmul]
    change (1 : ℂ) ⊗ₜ[ℝ] (σ x) + Complex.I ⊗ₜ[ℝ] (σ y) = w
    change σ x = _ at hsx
    change σ y = _ at hsy
    rw [hsx, hsy, TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 w]

/-- If `T` is a maximal torus of a Lie group `L` whose Lie algebra `𝔤` admits a symmetric
positive-definite `ad`-invariant bilinear form `BK`, then the complexification of `Lie(T)` is a
Cartan subalgebra of `ℂ ⊗[ℝ] 𝔤`. -/
theorem isCartanSubalgebra_complexifiedTorusSubalgebra
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [CompactSpace L] {T : Subgroup L} (hT : IsMaximalTorus T)
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (_hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L)) :
    (complexifiedTorusSubalgebra
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra := by
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  have _ : IsMulCommutative T := hT.isTorus.isMulCommutative
  have h𝔱_ab : ∀ A ∈ 𝔱, ∀ B ∈ 𝔱, ⁅A, B⁆ = 0 := fun A hA B hB ↦
    lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hA hB
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  have h𝔥_ab_elem : ∀ u ∈ 𝔥_ℂ, ∀ v ∈ 𝔥_ℂ, ⁅u, v⁆ = 0 := fun u hu v hv ↦ by
    obtain ⟨hr_u, hi_u⟩ := (mem_complexifiedTorusSubalgebra_iff 𝔱 u).mp hu
    obtain ⟨hr_v, hi_v⟩ := (mem_complexifiedTorusSubalgebra_iff 𝔱 v).mp hv
    rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 u,
      ← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 v]
    simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul]
    rw [h𝔱_ab _ hr_u _ hr_v, h𝔱_ab _ hr_u _ hi_v, h𝔱_ab _ hi_u _ hr_v, h𝔱_ab _ hi_u _ hi_v]
    simp
  have _ : IsLieAbelian 𝔥_ℂ := ⟨fun u v ↦ Subtype.ext (h𝔥_ab_elem u.1 u.2 v.1 v.2)⟩
  have _ : LieRing.IsNilpotent 𝔥_ℂ := inferInstance
  refine
    { nilpotent := inferInstance
      self_normalizing := le_antisymm (fun z hz ↦ ?_) 𝔥_ℂ.le_normalizer }
  let X := TauCeti.realPart 𝔤 z
  let Y := TauCeti.imaginaryPart 𝔤 z
  have hz_eq : z = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y :=
    (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z).symm
  have hAX_AY : ∀ A ∈ 𝔱, ⁅A, X⁆ ∈ 𝔱 ∧ ⁅A, Y⁆ ∈ 𝔱 := fun A hA ↦ by
    have hbr : ⁅(1 : ℂ) ⊗ₜ[ℝ] A, z⁆ ∈ 𝔥_ℂ :=
      (𝔥_ℂ.mem_normalizer_iff' z).mp hz _ (one_tmul_mem_complexifiedTorusSubalgebra hA)
    have hbr_eq : ⁅(1 : ℂ) ⊗ₜ[ℝ] A, z⁆ = (1 : ℂ) ⊗ₜ[ℝ] ⁅A, X⁆ + Complex.I ⊗ₜ[ℝ] ⁅A, Y⁆ := by
      rw [hz_eq, lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
        LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul]
    rw [hbr_eq, mem_complexifiedTorusSubalgebra_iff] at hbr
    simpa using hbr
  have hX_mem : X ∈ 𝔱 := by
    refine hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero fun A hA ↦ ?_
    have hmemA : ⁅A, X⁆ ∈ 𝔱 := (hAX_AY A hA).1
    rw [← lie_skew X A, neg_eq_zero]
    by_contra hne
    have h0 : BK ⁅A, X⁆ ⁅A, X⁆ = 0 := by
      rw [hinv_BK A X ⁅A, X⁆, h𝔱_ab A hA ⁅A, X⁆ hmemA, map_zero, neg_zero]
    exact (hpos_BK ⁅A, X⁆ hne).ne' h0
  have hY_mem : Y ∈ 𝔱 := by
    refine hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero fun A hA ↦ ?_
    have hmemA : ⁅A, Y⁆ ∈ 𝔱 := (hAX_AY A hA).2
    rw [← lie_skew Y A, neg_eq_zero]
    by_contra hne
    have h0 : BK ⁅A, Y⁆ ⁅A, Y⁆ = 0 := by
      rw [hinv_BK A Y ⁅A, Y⁆, h𝔱_ab A hA ⁅A, Y⁆ hmemA, map_zero, neg_zero]
    exact (hpos_BK ⁅A, Y⁆ hne).ne' h0
  exact (mem_complexifiedTorusSubalgebra_iff 𝔱 z).mpr ⟨hX_mem, hY_mem⟩

/-- Real linear functional `A ↦ Im (α (1 ⊗ A))` on a real Lie subalgebra `𝔱` associated to a weight
`α` of `complexifiedTorusSubalgebra 𝔱` on `ℂ ⊗[ℝ] 𝔤`. -/
def torusWeightIm {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (𝔱 : LieSubalgebra ℝ 𝔤)
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    (α : LieModule.Weight ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)) : 𝔱 →ₗ[ℝ] ℝ where
  toFun A := (α ⟨(1 : ℂ) ⊗ₜ[ℝ] A.1, one_tmul_mem_complexifiedTorusSubalgebra A.2⟩).im
  map_add' A B := by
    have h1 : (⟨(1 : ℂ) ⊗ₜ[ℝ] (A + B).1,
        one_tmul_mem_complexifiedTorusSubalgebra (A + B).2⟩ : complexifiedTorusSubalgebra 𝔱) =
        ⟨(1 : ℂ) ⊗ₜ[ℝ] A.1, one_tmul_mem_complexifiedTorusSubalgebra A.2⟩ +
          ⟨(1 : ℂ) ⊗ₜ[ℝ] B.1, one_tmul_mem_complexifiedTorusSubalgebra B.2⟩ := by
      refine Subtype.ext ?_
      change (1 : ℂ) ⊗ₜ[ℝ] (A.1 + B.1) = (1 : ℂ) ⊗ₜ[ℝ] A.1 + (1 : ℂ) ⊗ₜ[ℝ] B.1
      rw [TensorProduct.tmul_add]
    rw [h1, ← LieModule.Weight.toLinear_apply, map_add, LieModule.Weight.toLinear_apply,
      LieModule.Weight.toLinear_apply, Complex.add_im]
  map_smul' r A := by
    have h1 : (⟨(1 : ℂ) ⊗ₜ[ℝ] (r • A).1,
        one_tmul_mem_complexifiedTorusSubalgebra (r • A).2⟩ : complexifiedTorusSubalgebra 𝔱) =
        (r : ℂ) • ⟨(1 : ℂ) ⊗ₜ[ℝ] A.1, one_tmul_mem_complexifiedTorusSubalgebra A.2⟩ := by
      refine Subtype.ext ?_
      change (1 : ℂ) ⊗ₜ[ℝ] (r • A.1) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] A.1)
      conv_rhs => rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
    rw [h1, ← LieModule.Weight.toLinear_apply, map_smul, LieModule.Weight.toLinear_apply,
      smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, RingHom.id_apply, smul_eq_mul]

theorem torusWeight_apply_one_tmul {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (α : LieModule.Weight ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)) (A : 𝔱) :
    α ⟨(1 : ℂ) ⊗ₜ[ℝ] A.1, one_tmul_mem_complexifiedTorusSubalgebra A.2⟩ =
      (torusWeightIm 𝔱 α A : ℂ) * Complex.I := by
  obtain ⟨_, hzero_C, _, _⟩ := complexBilinNormSq_props BK hsymm_BK hpos_BK haut_BK
  obtain ⟨z, hz, hz_ne⟩ := α.exists_ne_zero
  let a_el : complexifiedTorusSubalgebra 𝔱 :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] A.1, one_tmul_mem_complexifiedTorusSubalgebra A.2⟩
  have hlie_z : ⁅(a_el : ℂ ⊗[ℝ] 𝔤), z⁆ = α a_el • z :=
    (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hz) a_el
  let X := TauCeti.realPart 𝔤 z
  let Y := TauCeti.imaginaryPart 𝔤 z
  let c := α a_el
  have hz_eq : z = (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y :=
    (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z).symm
  have hlhs : ⁅(1 : ℂ) ⊗ₜ[ℝ] A.1, z⁆ = (1 : ℂ) ⊗ₜ[ℝ] ⁅A.1, X⁆ + Complex.I ⊗ₜ[ℝ] ⁅A.1, Y⁆ := by
    rw [hz_eq, lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul]
  have hrhs : c • z = (1 : ℂ) ⊗ₜ[ℝ] (c.re • X - c.im • Y) +
      Complex.I ⊗ₜ[ℝ] (c.re • Y + c.im • X) := by
    rw [hz_eq]
    exact complex_smul_tmul_parts c X Y
  have heq_re : ⁅A.1, X⁆ = c.re • X - c.im • Y := by
    have h1 := congrArg (TauCeti.realPart 𝔤) hlie_z
    change TauCeti.realPart 𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] A.1, z⁆ = TauCeti.realPart 𝔤 (c • z) at h1
    rw [hlhs, hrhs] at h1
    simpa using h1
  have heq_im : ⁅A.1, Y⁆ = c.re • Y + c.im • X := by
    have h1 := congrArg (TauCeti.imaginaryPart 𝔤) hlie_z
    change TauCeti.imaginaryPart 𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] A.1, z⁆ = TauCeti.imaginaryPart 𝔤 (c • z) at h1
    rw [hlhs, hrhs] at h1
    simpa using h1
  have hskewX : BK X ⁅A.1, X⁆ = 0 := by
    have hi : BK ⁅A.1, X⁆ X = -BK X ⁅A.1, X⁆ := hinv_BK A.1 X X
    have hs : BK ⁅A.1, X⁆ X = BK X ⁅A.1, X⁆ := hsymm_BK.eq ⁅A.1, X⁆ X
    linarith
  have hskewY : BK Y ⁅A.1, Y⁆ = 0 := by
    have hi : BK ⁅A.1, Y⁆ Y = -BK Y ⁅A.1, Y⁆ := hinv_BK A.1 Y Y
    have hs : BK ⁅A.1, Y⁆ Y = BK Y ⁅A.1, Y⁆ := hsymm_BK.eq ⁅A.1, Y⁆ Y
    linarith
  have hre0 : (α a_el).re = 0 := by
    have h0 : BK X ⁅A.1, X⁆ + BK Y ⁅A.1, Y⁆ = 0 := by rw [hskewX, hskewY, add_zero]
    rw [heq_re, heq_im] at h0
    simp only [map_sub, map_add, map_smul, smul_eq_mul] at h0
    have hXY : BK Y X = BK X Y := hsymm_BK.eq Y X
    dsimp only [X, Y] at h0 hXY
    rw [hXY] at h0
    have hsum0 : c.re * complexBilinNormSq BK z = 0 := by
      dsimp only [complexBilinNormSq]
      linarith
    have hnorm_ne : complexBilinNormSq BK z ≠ 0 := fun h ↦ hz_ne ((hzero_C z).mp h)
    exact (mul_eq_zero.mp hsum0).resolve_right hnorm_ne
  conv_lhs => rw [← Complex.re_add_im (α a_el)]
  rw [hre0, Complex.ofReal_zero, zero_add]
  rfl

theorem torusWeight_apply_full {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (α : LieModule.Weight ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤))
    (h : complexifiedTorusSubalgebra 𝔱) :
    α h =
      (torusWeightIm 𝔱 α
          ⟨TauCeti.realPart 𝔤 h.1, ((mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2).1⟩ : ℂ) *
        Complex.I -
      (torusWeightIm 𝔱 α
          ⟨TauCeti.imaginaryPart 𝔤 h.1, ((mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2).2⟩ :
        ℂ) := by
  let X : 𝔱 := ⟨TauCeti.realPart 𝔤 h.1, ((mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2).1⟩
  let Y : 𝔱 :=
    ⟨TauCeti.imaginaryPart 𝔤 h.1, ((mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2).2⟩
  have hh : h = ⟨(1 : ℂ) ⊗ₜ[ℝ] X.1, one_tmul_mem_complexifiedTorusSubalgebra X.2⟩ +
      Complex.I • ⟨(1 : ℂ) ⊗ₜ[ℝ] Y.1, one_tmul_mem_complexifiedTorusSubalgebra Y.2⟩ := by
    refine Subtype.ext ?_
    change h.1 = (1 : ℂ) ⊗ₜ[ℝ] X.1 + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] Y.1)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 h.1).symm
  conv_lhs => rw [hh, ← LieModule.Weight.toLinear_apply]
  rw [map_add, map_smul, LieModule.Weight.toLinear_apply, LieModule.Weight.toLinear_apply,
    smul_eq_mul,
    torusWeight_apply_one_tmul BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 α X,
    torusWeight_apply_one_tmul BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 α Y,
    mul_left_comm Complex.I _ Complex.I, Complex.I_mul_I]
  ring

theorem tmulConj_mem_rootSpace_neg {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (α : LieModule.Weight ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)) {z : ℂ ⊗[ℝ] 𝔤}
    (hz : z ∈ LieAlgebra.rootSpace (complexifiedTorusSubalgebra 𝔱) α) :
    TauCeti.tmulConj 𝔤 z ∈ LieAlgebra.rootSpace (complexifiedTorusSubalgebra 𝔱) (-α) := by
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  let τ := TauCeti.tmulConj 𝔤
  rw [LieAlgebra.rootSpace, TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul] at hz ⊢
  intro h
  let X : 𝔱 := ⟨TauCeti.realPart 𝔤 h.1, ((mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2).1⟩
  let Y : 𝔱 :=
    ⟨TauCeti.imaginaryPart 𝔤 h.1, ((mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2).2⟩
  have hτh : τ h.1 = (1 : ℂ) ⊗ₜ[ℝ] X.1 - Complex.I ⊗ₜ[ℝ] Y.1 := by
    conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 h.1]
    rw [map_add, TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul, map_one,
      Complex.conj_I, TensorProduct.neg_tmul, sub_eq_add_neg]
  let h_conj : 𝔥_ℂ := ⟨τ h.1, by
    rw [hτh, sub_eq_add_neg, ← TensorProduct.tmul_neg]
    have hx' : TauCeti.realPart 𝔤 ((1 : ℂ) ⊗ₜ[ℝ] X.1 + Complex.I ⊗ₜ[ℝ] (-Y.1)) ∈ 𝔱 := by simp
    have hy' : TauCeti.imaginaryPart 𝔤 ((1 : ℂ) ⊗ₜ[ℝ] X.1 + Complex.I ⊗ₜ[ℝ] (-Y.1)) ∈ 𝔱 := by
      simp
    exact (mem_complexifiedTorusSubalgebra_iff 𝔱 _).mpr ⟨hx', hy'⟩⟩
  have hlie1 : ⁅(h : ℂ ⊗[ℝ] 𝔤), τ z⁆ = τ ⁅(h_conj : ℂ ⊗[ℝ] 𝔤), z⁆ := by
    rw [tmulConj_lie, TauCeti.tmulConj_involutive 𝔤 h.1]
  rw [hlie1, hz h_conj, map_smulₛₗ τ, Pi.neg_apply]
  congr 1
  have hval1 := torusWeight_apply_full BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 α h
  have hval2 := torusWeight_apply_full BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 α h_conj
  have hr_c :
      (⟨TauCeti.realPart 𝔤 h_conj.1,
        ((mem_complexifiedTorusSubalgebra_iff 𝔱 h_conj.1).mp h_conj.2).1⟩ : 𝔱) = X := by
    refine Subtype.ext ?_
    change TauCeti.realPart 𝔤 (τ h.1) = X.1
    rw [hτh, sub_eq_add_neg, ← TensorProduct.tmul_neg]
    simp
  have hi_c :
      (⟨TauCeti.imaginaryPart 𝔤 h_conj.1,
        ((mem_complexifiedTorusSubalgebra_iff 𝔱 h_conj.1).mp h_conj.2).2⟩ : 𝔱) = -Y := by
    refine Subtype.ext ?_
    change TauCeti.imaginaryPart 𝔤 (τ h.1) = -Y.1
    rw [hτh, sub_eq_add_neg, ← TensorProduct.tmul_neg]
    simp
  rw [hval2, hr_c, hi_c, map_neg, hval1]
  rw [Complex.ofReal_neg, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg,
    Complex.conj_ofReal]
  ring

theorem rootSpace_real_imag_brackets {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (α : LieModule.Weight ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)) {z : ℂ ⊗[ℝ] 𝔤}
    (hz : z ∈ LieAlgebra.rootSpace (complexifiedTorusSubalgebra 𝔱) α) (A : 𝔱) :
    ⁅A.1, TauCeti.realPart 𝔤 z⁆ = -(torusWeightIm 𝔱 α A) • TauCeti.imaginaryPart 𝔤 z ∧
      ⁅A.1, TauCeti.imaginaryPart 𝔤 z⁆ = (torusWeightIm 𝔱 α A) • TauCeti.realPart 𝔤 z := by
  have hlie := (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hz)
    ⟨(1 : ℂ) ⊗ₜ[ℝ] A.1, one_tmul_mem_complexifiedTorusSubalgebra A.2⟩
  rw [torusWeight_apply_one_tmul BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 α A] at hlie
  let u := TauCeti.realPart 𝔤 z
  let v := TauCeti.imaginaryPart 𝔤 z
  let θ := torusWeightIm 𝔱 α A
  have hlhs : ⁅(1 : ℂ) ⊗ₜ[ℝ] A.1, z⁆ = (1 : ℂ) ⊗ₜ[ℝ] ⁅A.1, u⁆ + Complex.I ⊗ₜ[ℝ] ⁅A.1, v⁆ := by
    conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z]
    rw [lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul]
  have hrhs : ((θ : ℂ) * Complex.I) • z =
      (1 : ℂ) ⊗ₜ[ℝ] ((-θ) • v) + Complex.I ⊗ₜ[ℝ] (θ • u) := by
    conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z]
    rw [complex_smul_tmul_parts]
    have hre : ((θ : ℂ) * Complex.I).re = 0 := by simp
    have him : ((θ : ℂ) * Complex.I).im = θ := by simp
    rw [hre, him, zero_smul, zero_sub, zero_smul, zero_add, neg_smul]
  have h1 := congrArg (TauCeti.realPart 𝔤) hlie
  have h2 := congrArg (TauCeti.imaginaryPart 𝔤) hlie
  change TauCeti.realPart 𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] A.1, z⁆ =
    TauCeti.realPart 𝔤 (((θ : ℂ) * Complex.I) • z) at h1
  change TauCeti.imaginaryPart 𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] A.1, z⁆ =
    TauCeti.imaginaryPart 𝔤 (((θ : ℂ) * Complex.I) • z) at h2
  rw [hlhs, hrhs] at h1 h2
  exact ⟨by simpa [neg_smul] using h1, by simpa using h2⟩

theorem Ad_lieExp_baseChange_of_mem_rootSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L]
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (haut_BK : ∀ (σ : LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L)
      (x y : LeftInvariantDerivation 𝓘(ℝ, E) L), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱)
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (α : LieModule.Weight ℂ (complexifiedTorusSubalgebra 𝔱)
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L))
    {z : ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L}
    (hz : z ∈ LieAlgebra.rootSpace (complexifiedTorusSubalgebra 𝔱) α) (X : 𝔱) :
    ((Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) X.1)).baseChange ℂ) z =
      Complex.exp ((torusWeightIm 𝔱 α X : ℂ) * Complex.I) • z := by
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let u := TauCeti.realPart 𝔤 z
  let v := TauCeti.imaginaryPart 𝔤 z
  let θ := torusWeightIm 𝔱 α X
  obtain ⟨hXu, hXv⟩ := rootSpace_real_imag_brackets BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 α hz X
  have hrot_u : Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) X.1) u =
      Real.cos θ • u - Real.sin θ • v :=
    Ad_lieExp_twoPlane_rotation BK hsymm_BK hpos_BK hinv_BK hXu hXv
  have hX_neg_u : ⁅X.1, -u⁆ = θ • v := by rw [lie_neg, hXu, neg_smul, neg_neg]
  have hXv' : ⁅X.1, v⁆ = -θ • (-u) := by rw [smul_neg, neg_smul, neg_neg, hXv]
  have hrot_v : Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) X.1) v =
      Real.sin θ • u + Real.cos θ • v := by
    have h := Ad_lieExp_twoPlane_rotation BK hsymm_BK hpos_BK hinv_BK hXv' hX_neg_u
    rw [smul_neg, sub_neg_eq_add, add_comm] at h
    exact h
  conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z]
  rw [map_add, LieEquiv.baseChange_tmul, LieEquiv.baseChange_tmul, hrot_u, hrot_v]
  conv_rhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z]
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp, complex_smul_tmul_parts]
  have hre : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).re = Real.cos θ := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I).im = Real.sin θ := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  rw [hre, him]
  dsimp only [u, v]
  rw [add_comm (Real.sin θ • u) (Real.cos θ • v)]

/-- Group-level Weyl reflection in `N_L(T)` associated to each root `β` of the complexified maximal
torus `complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup T)`. -/
theorem exists_weyl_reflection_of_root
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [CompactSpace L] {T : Subgroup L} (hT : IsMaximalTorus T)
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (haut_BK : ∀ (σ : LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L)
      (x y : LeftInvariantDerivation 𝓘(ℝ, E) L), BK (σ x) (σ y) = BK x y)
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (β : (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).root) :
    let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
    ∃ (H_β : 𝔱) (r_β : ℝ) (n_β : L),
      H_β.1 ≠ 0 ∧ 0 < r_β ∧ n_β ∈ Subgroup.normalizer (T : Set L) ∧
      (∀ A : 𝔱, BK H_β.1 A.1 = -(torusWeightIm 𝔱 β.1 A * r_β)) ∧
      (∀ A : 𝔱, Ad (I := 𝓘(ℝ, E)) n_β A.1 =
        A.1 - (2 * BK A.1 H_β.1 / BK H_β.1 H_β.1) • H_β.1) := by
  let _ : ContMDiffMul 𝓘(ℝ, E) 1 L := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let _ : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  have hβ_nz : β.1.IsNonZero := 𝔥_ℂ.isNonZero_coe_root β
  obtain ⟨z, hz, hz_ne⟩ := β.1.exists_ne_zero
  let u := TauCeti.realPart 𝔤 z
  let v := TauCeti.imaginaryPart 𝔤 z
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : 𝔱, torusWeightIm 𝔱 β.1 A₀ ≠ 0 := by
    by_contra! hall
    apply hβ_nz
    change (β.1 : 𝔥_ℂ → ℂ) = 0
    ext h
    rw [torusWeight_apply_full BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 h, hall _, hall _]
    simp
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hu_ne : u ≠ 0 := fun hu0 ↦ hz_ne (by
      rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 z]
      change (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v = 0
      rw [hu0, hv0]
      simp)
    obtain ⟨_, hAv⟩ :=
      rootSpace_real_imag_brackets BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 hz A₀
    change ⁅A₀.1, v⁆ = torusWeightIm 𝔱 β.1 A₀ • u at hAv
    rw [hv0, lie_zero] at hAv
    exact hu_ne ((smul_eq_zero.mp hAv.symm).resolve_left hA₀)
  have hr_pos : 0 < BK v v := hpos_BK v hv_ne
  let H_raw : 𝔤 := ⁅u, v⁆
  have hH_mem : H_raw ∈ 𝔱 := by
    refine hT.mem_lieSubalgebraOfSubgroup_of_forall_lie_eq_zero fun A hA ↦ ?_
    obtain ⟨hAu, hAv⟩ :=
      rootSpace_real_imag_brackets BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 hz ⟨A, hA⟩
    have hjac := leibniz_lie A u v
    change ⁅A, ⁅u, v⁆⁆ = ⁅⁅A, u⁆, v⁆ + ⁅u, ⁅A, v⁆⁆ at hjac
    change ⁅A, u⁆ = -(torusWeightIm 𝔱 β.1 ⟨A, hA⟩) • v at hAu
    change ⁅A, v⁆ = torusWeightIm 𝔱 β.1 ⟨A, hA⟩ • u at hAv
    rw [hAu, hAv, neg_smul, neg_lie, smul_lie, lie_self, smul_zero, neg_zero, zero_add,
      lie_smul, lie_self, smul_zero] at hjac
    rw [← lie_skew H_raw A, hjac, neg_zero]
  let H_β : 𝔱 := ⟨H_raw, hH_mem⟩
  have hBK_H : ∀ A : 𝔱, BK H_β.1 A.1 = -(torusWeightIm 𝔱 β.1 A * BK v v) := fun A ↦ by
    obtain ⟨hAu, _⟩ := rootSpace_real_imag_brackets BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 hz A
    change ⁅A.1, u⁆ = -(torusWeightIm 𝔱 β.1 A) • v at hAu
    have h1 : BK ⁅u, v⁆ A.1 = -BK v ⁅u, A.1⁆ := hinv_BK u v A.1
    have h2 : ⁅u, A.1⁆ = (torusWeightIm 𝔱 β.1 A) • v := by
      rw [← lie_skew u A.1, hAu, neg_smul, neg_neg]
    change BK ⁅u, v⁆ A.1 = -(torusWeightIm 𝔱 β.1 A * BK v v)
    rw [h1, h2, map_smul, smul_eq_mul]
  have hH_ne : H_β.1 ≠ 0 := fun h0 ↦ by
    have hb := hBK_H A₀
    rw [h0, map_zero, LinearMap.zero_apply] at hb
    exact mul_ne_zero hA₀ hr_pos.ne' (neg_eq_zero.mp hb.symm)
  have hBH_pos : 0 < BK H_β.1 H_β.1 := hpos_BK H_β.1 hH_ne
  let r₀ : ℝ := -torusWeightIm 𝔱 β.1 H_β
  have hr₀_eq : r₀ * BK v v = BK H_β.1 H_β.1 := by
    dsimp only [r₀]
    linarith [hBK_H H_β]
  have hr₀_pos : 0 < r₀ := by
    by_contra! hle
    have hnp : r₀ * BK v v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hr_pos.le
    linarith
  let c : ℝ := Real.pi / Real.sqrt r₀
  have hc_sqrt : c * Real.sqrt r₀ = Real.pi :=
    div_mul_cancel₀ Real.pi (Real.sqrt_pos.mpr hr₀_pos).ne'
  have hc_r0 : c * r₀ = Real.pi * Real.sqrt r₀ := by
    calc
      c * r₀ = c * (Real.sqrt r₀ * Real.sqrt r₀) := by rw [Real.mul_self_sqrt hr₀_pos.le]
      _ = (c * Real.sqrt r₀) * Real.sqrt r₀ := by ring
      _ = Real.pi * Real.sqrt r₀ := by rw [hc_sqrt]
  let n_β : L := lieExp (I := 𝓘(ℝ, E)) (c • u)
  have hcu_H : ⁅c • u, H_β.1⁆ = -Real.pi • (Real.sqrt r₀ • v) := by
    obtain ⟨hHu, _⟩ :=
      rootSpace_real_imag_brackets BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 hz H_β
    change ⁅H_β.1, u⁆ = -(torusWeightIm 𝔱 β.1 H_β) • v at hHu
    have huH : ⁅u, H_β.1⁆ = -(r₀ • v) := by
      rw [← lie_skew u H_β.1, hHu, neg_smul, neg_neg]
    rw [smul_lie, huH, smul_neg, smul_smul, hc_r0, neg_smul, smul_smul]
  have hcu_V : ⁅c • u, Real.sqrt r₀ • v⁆ = Real.pi • H_β.1 := by
    rw [smul_lie, lie_smul, smul_smul, hc_sqrt]
  have hAd_H : Ad (I := 𝓘(ℝ, E)) n_β H_β.1 = -H_β.1 := by
    have h := Ad_lieExp_twoPlane_rotation BK hsymm_BK hpos_BK hinv_BK hcu_H hcu_V
    rw [Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, sub_zero] at h
    exact h
  have hAd_refl : ∀ A : 𝔱, Ad (I := 𝓘(ℝ, E)) n_β A.1 =
      A.1 - (2 * BK A.1 H_β.1 / BK H_β.1 H_β.1) • H_β.1 := fun A ↦ by
    let q : ℝ := BK A.1 H_β.1 / BK H_β.1 H_β.1
    let K : 𝔱 := A - q • H_β
    have hBK_K : BK H_β.1 K.1 = 0 := by
      change BK H_β.1 (A.1 - q • H_β.1) = 0
      rw [map_sub, map_smul, smul_eq_mul, hsymm_BK.eq H_β.1 A.1]
      dsimp only [q]
      rw [div_mul_cancel₀ _ hBH_pos.ne', sub_self]
    have him_K : torusWeightIm 𝔱 β.1 K = 0 := by
      have h1 := hBK_H K
      rw [hBK_K] at h1
      exact (mul_eq_zero.mp (neg_eq_zero.mp h1.symm)).resolve_right hr_pos.ne'
    have hcu_K : ⁅c • u, K.1⁆ = -(0 : ℝ) • (0 : 𝔤) := by
      obtain ⟨hKu, _⟩ :=
        rootSpace_real_imag_brackets BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 hz K
      change ⁅K.1, u⁆ = -(torusWeightIm 𝔱 β.1 K) • v at hKu
      rw [smul_lie, ← lie_skew u K.1, hKu, him_K, neg_zero, zero_smul, neg_zero, smul_zero,
        smul_zero]
    have hcu_0 : ⁅c • u, (0 : 𝔤)⁆ = (0 : ℝ) • K.1 := by rw [lie_zero, zero_smul]
    have hAd_K : Ad (I := 𝓘(ℝ, E)) n_β K.1 = K.1 := by
      have h := Ad_lieExp_twoPlane_rotation BK hsymm_BK hpos_BK hinv_BK hcu_K hcu_0
      rw [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] at h
      exact h
    have hK_coe : K.1 = A.1 - q • H_β.1 := rfl
    have hA_eq : A.1 = K.1 + q • H_β.1 := by
      rw [hK_coe]
      abel
    conv_lhs => rw [hA_eq]
    rw [map_add, map_smul, hAd_K, hAd_H, smul_neg, hK_coe]
    have h2q : 2 * BK A.1 H_β.1 / BK H_β.1 H_β.1 = 2 * q := by
      dsimp only [q]
      ring
    rw [h2q, two_mul, add_smul]
    abel
  have hn_norm : n_β ∈ Subgroup.normalizer (T : Set L) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      rw [← SetLike.mem_coe, ← hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))]
        at hx ⊢
      obtain ⟨X, hX, rfl⟩ := hx
      refine ⟨Ad (I := 𝓘(ℝ, E)) n_β X, ?_, (conj_lieExp n_β X).symm⟩
      rw [hAd_refl ⟨X, hX⟩]
      exact 𝔱.sub_mem hX (𝔱.smul_mem _ H_β.2)
    · intro hx
      rw [← SetLike.mem_coe, ← hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))]
        at hx ⊢
      obtain ⟨Y, hY, hy_eq⟩ := hx
      let Y' : 𝔤 := Y - (2 * BK Y H_β.1 / BK H_β.1 H_β.1) • H_β.1
      have hY'_mem : Y' ∈ 𝔱 := 𝔱.sub_mem hY (𝔱.smul_mem _ H_β.2)
      have hinv_Y : Ad (I := 𝓘(ℝ, E)) n_β Y' = Y := by
        rw [hAd_refl ⟨Y', hY'_mem⟩]
        dsimp only [Y']
        have h1 : BK (Y - (2 * BK Y H_β.1 / BK H_β.1 H_β.1) • H_β.1) H_β.1 = -BK Y H_β.1 := by
          rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            div_mul_cancel₀ _ hBH_pos.ne']
          ring
        rw [h1]
        have h2 : 2 * (-BK Y H_β.1) / BK H_β.1 H_β.1 =
            -(2 * BK Y H_β.1 / BK H_β.1 H_β.1) := by ring
        rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]
      have hconj_Y' : n_β * lieExp (I := 𝓘(ℝ, E)) Y' * n_β⁻¹ = n_β * x * n_β⁻¹ := by
        rw [conj_lieExp, hinv_Y, hy_eq]
      have hx_eq : lieExp (I := 𝓘(ℝ, E)) Y' = x := by
        have hmul := congrArg (fun g ↦ n_β⁻¹ * g * n_β) hconj_Y'
        have hl : n_β⁻¹ * (n_β * lieExp (I := 𝓘(ℝ, E)) Y' * n_β⁻¹) * n_β =
            lieExp (I := 𝓘(ℝ, E)) Y' := by group
        have hr : n_β⁻¹ * (n_β * x * n_β⁻¹) * n_β = x := by group
        rwa [hl, hr] at hmul
      exact ⟨Y', hY'_mem, hx_eq⟩
  exact ⟨H_β, BK v v, n_β, hH_ne, hr_pos, hn_norm, hBK_H, hAd_refl⟩

end ComplexifiedTorusAndWeylReflections

end TopologicalGroup
