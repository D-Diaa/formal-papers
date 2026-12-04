module

public import PaperLib.Analysis.Bifurcation.LyapunovSchmidt
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Banach-Space Schur-Complement Reduction, Linearized Families, and Sphere Cokernels

1. **General topological-splitting Schur reduction (`ContinuousLinearMap.schurComplement`)**:
   for $X = K \oplus X'$, $Y = C \oplus Y'$, and $D : X \to_L[\mathbb{K}] Y$ with $Y' \leftarrow X'$
   block `e : X' ≃L[𝕜] Y'`, we define $S(D) : K \to_L[\mathbb{K}] C$, prove triangular block
   diagonalization, construct `schurKerEquiv` and `schurCokerEquiv` with `@[simp]` evaluation rules,
   and deduce Fredholm, index, injectivity/surjectivity/invertibility, and equivariance results.
2. **Differentiable operator-family linearization, Kuranishi reduced derivatives, and symmetry**:
   we define `familyLinearization`, prove section-extension invariance and equivariance, identify
   the base-point derivative of `schurComplement` with `familyLinearization`, and prove the
   Schur-complement derivative formula and equivariance for nonlinear Lyapunov–Schmidt reductions.
3. **Oriented sphere tangent-bundle cokernel isomorphism**:
   for an oriented $(m + 1)$-dimensional inner product space $V$ and $T : V \xrightarrow{\sim} W$,
   we construct `sphereCokerEquivOrthogonal` and `unitSphereCokerEquivTangentSpace`, prove
   orientation transport and sign reversal, prove straight-line homotopy nonvanishing under small
   perturbations, and bridge with `schurCokerEquiv`.

## Main declarations

- `ContinuousLinearMap.schurComplement`, `ContinuousLinearMap.schurDomainEquiv`,
  `ContinuousLinearMap.schurCodomainEquiv`, `ContinuousLinearMap.schurKerEquiv`,
  `ContinuousLinearMap.schurCokerEquiv`: Banach-space Schur-complement reduction and kernel/cokernel
  equivalences.
- `ContinuousLinearMap.isFredholm_iff_isFredholm_schurComplement`,
  `ContinuousLinearMap.index_eq_index_schurComplement`: Fredholmness and index preservation under
  Schur reduction.
- `ContinuousLinearMap.familyLinearization`,
  `ContinuousLinearMap.hasFDerivAt_schurComplement_at_base`,
  `Bifurcation.hasFDerivAt_reducedMap_schurComplement`: intrinsic family linearization and
  Lyapunov–Schmidt reduced derivative formulas.
- `Orientation.unitSphereCokerEquivTangentSpace`,
  `Orientation.map_unitSphereCokerEquivTangentSpace`,
  `Orientation.spherePerturbationHomotopy_ne_zero`,
  `ContinuousLinearMap.schurCokerEquivTangentSpaceOfRangeEqSpan`: oriented unit-sphere cokernel to
  tangent-space equivalence and perturbation homotopy nonvanishing.
-/

@[expose] public section

open Filter Metric Module Set Submodule Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace ContinuousLinearMap

/-! ### 1. General Topological-Splitting Schur Complement Reduction -/

section SchurDefs

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {X' : Submodule 𝕜 X} {C Y' : Submodule 𝕜 Y} (hY : C.IsTopCompl Y')

/-- The Schur complement $S(D) = P_C D \iota_K - P_C D \iota_{X'} e^{-1} P_{Y'} D \iota_K :
K \to_L[\mathbb{K}] C$ of $D : X \to_L[\mathbb{K}] Y$ relative to $K \subseteq X$,
codomain splitting $Y = C \oplus Y'$, and invertible block $e : X' \simeq_L Y'$. -/
noncomputable def schurComplement (K : Submodule 𝕜 X) (D : X →L[𝕜] Y)
    (e : X' ≃L[𝕜] Y') : K →L[𝕜] C :=
  C.projectionOntoL Y' hY ∘L D ∘L K.subtypeL -
    (C.projectionOntoL Y' hY ∘L D ∘L X'.subtypeL) ∘L (e.symm : Y' →L[𝕜] X') ∘L
      (Y'.projectionOntoL C hY.symm ∘L D ∘L K.subtypeL)

/-- Definitional unfolding of `ContinuousLinearMap.schurComplement`. -/
theorem schurComplement_def (K : Submodule 𝕜 X) (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') :
    schurComplement hY K D e =
      C.projectionOntoL Y' hY ∘L D ∘L K.subtypeL -
        (C.projectionOntoL Y' hY ∘L D ∘L X'.subtypeL) ∘L (e.symm : Y' →L[𝕜] X') ∘L
          (Y'.projectionOntoL C hY.symm ∘L D ∘L K.subtypeL) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.schurComplement`. -/
@[simp, grind =]
theorem schurComplement_apply (K : Submodule 𝕜 X) (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (k : K) :
    schurComplement hY K D e k =
      C.projectionOntoL Y' hY (D k) -
        C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm (D k)))) := rfl

/-- Left Schur row projection $L_L : Y \to_L[\mathbb{K}] C$,
$y \mapsto P_C y - P_C D e^{-1} P_{Y'} y$. -/
noncomputable def schurLeftProj (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') : Y →L[𝕜] C :=
  C.projectionOntoL Y' hY -
    (C.projectionOntoL Y' hY ∘L D ∘L X'.subtypeL) ∘L (e.symm : Y' →L[𝕜] X') ∘L
      Y'.projectionOntoL C hY.symm

/-- Definitional unfolding of `ContinuousLinearMap.schurLeftProj`. -/
theorem schurLeftProj_def (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') :
    schurLeftProj hY D e =
      C.projectionOntoL Y' hY -
        (C.projectionOntoL Y' hY ∘L D ∘L X'.subtypeL) ∘L (e.symm : Y' →L[𝕜] X') ∘L
          Y'.projectionOntoL C hY.symm := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.schurLeftProj`. -/
@[simp, grind =]
theorem schurLeftProj_apply (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') (y : Y) :
    schurLeftProj hY D e y =
      C.projectionOntoL Y' hY y -
        C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm y))) := rfl

/-- Upper-triangular codomain shear $U_L : Y \simeq_L[\mathbb{K}] C \times Y'$ mapping
$y$ to $(L_L y, P_{Y'} y) = (P_C y - P_C D e^{-1} P_{Y'} y, P_{Y'} y)$, with inverse
$(c, y') \mapsto c + P_C D e^{-1} y' + y'$. -/
noncomputable def schurCodomainEquiv (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') :
    Y ≃L[𝕜] C × Y' :=
  let G : Y' →L[𝕜] C :=
    C.projectionOntoL Y' hY ∘L D ∘L X'.subtypeL ∘L (e.symm : Y' →L[𝕜] X')
  let fwd : Y →L[𝕜] C × Y' :=
    (schurLeftProj hY D e).prod (Y'.projectionOntoL C hY.symm)
  let inv : C × Y' →L[𝕜] Y :=
    C.subtypeL.coprod (C.subtypeL ∘L G + Y'.subtypeL)
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun y ↦ by
      simp only [fwd, inv, prod_apply, coprod_apply, add_apply, comp_apply, schurLeftProj_apply,
        Submodule.subtypeL_apply, G, ContinuousLinearEquiv.coe_coe, Submodule.coe_sub]
      have hy := Submodule.projectionL_add_projectionL_eq_self hY y
      simp only [← Submodule.coe_projectionOntoL_apply] at hy
      calc
        (C.projectionOntoL Y' hY y : Y) -
            (C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm y))) : Y) +
            ((C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm y))) : Y) +
              (Y'.projectionOntoL C hY.symm y : Y))
          = (C.projectionOntoL Y' hY y : Y) + (Y'.projectionOntoL C hY.symm y : Y) := by abel
        _ = y := hy)
    (fun ⟨c, y'⟩ ↦ by
      refine Prod.ext ?_ ?_
      · simp only [fwd, inv, prod_apply, coprod_apply, add_apply, comp_apply, schurLeftProj_apply,
          Submodule.subtypeL_apply, G, ContinuousLinearEquiv.coe_coe, map_add,
          Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right,
          Prod.fst_add, map_zero, ZeroMemClass.coe_zero]
        abel_nf
      · simp only [fwd, inv, prod_apply, coprod_apply, add_apply, comp_apply,
          Submodule.subtypeL_apply, map_add, Submodule.projectionOntoL_apply_left,
          Submodule.projectionOntoL_apply_right, Prod.snd_add, zero_add])

/-- Definitional unfolding of the forward map of `schurCodomainEquiv`. -/
@[simp, grind =]
theorem schurCodomainEquiv_apply (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') (y : Y) :
    schurCodomainEquiv hY D e y =
      (schurLeftProj hY D e y, Y'.projectionOntoL C hY.symm y) := rfl

/-- Definitional unfolding of the inverse map of `schurCodomainEquiv`. -/
@[simp, grind =]
theorem schurCodomainEquiv_symm_apply (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') (q : C × Y') :
    (schurCodomainEquiv hY D e).symm q =
      (q.1 : Y) + ((C.projectionOntoL Y' hY (D (e.symm q.2)) : Y) + (q.2 : Y)) := rfl

end SchurDefs

private lemma projectionOntoL_comp_equiv {𝕜 Y : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {C Y' : Submodule 𝕜 Y} (hY : C.IsTopCompl Y') (gY : Y ≃L[𝕜] Y)
    (hC : ∀ c : C, gY c ∈ C) (hY' : ∀ y' : Y', gY y' ∈ Y') (y : Y) :
    (C.projectionOntoL Y' hY (gY y) : Y) = gY (C.projectionOntoL Y' hY y : Y) := by
  have hsplit := Submodule.projectionL_add_projectionL_eq_self hY y
  simp only [← Submodule.coe_projectionOntoL_apply] at hsplit
  have hgy : gY y =
      gY (C.projectionOntoL Y' hY y : Y) + gY (Y'.projectionOntoL C hY.symm y : Y) := by
    conv_lhs => rw [← hsplit]; exact map_add gY _ _
  rw [hgy, map_add, Submodule.coe_add,
    Submodule.projectionOntoL_apply_left hY ⟨gY (C.projectionOntoL Y' hY y : Y), hC _⟩,
    Submodule.projectionOntoL_apply_right hY ⟨gY (Y'.projectionOntoL C hY.symm y : Y), hY' _⟩]
  simp

section SchurAlgebra

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {K X' : Submodule 𝕜 X} {C Y' : Submodule 𝕜 Y}
  (hX : K.IsTopCompl X') (hY : C.IsTopCompl Y')

/-- Right Schur column lift $L_R : K \to_L[\mathbb{K}] X$, $k \mapsto k - e^{-1}(P_{Y'} D k)$. -/
noncomputable def schurRightLift (K : Submodule 𝕜 X) (D : X →L[𝕜] Y)
    (e : X' ≃L[𝕜] Y') : K →L[𝕜] X :=
  K.subtypeL - X'.subtypeL ∘L (e.symm : Y' →L[𝕜] X') ∘L
    (Y'.projectionOntoL C hY.symm ∘L D ∘L K.subtypeL)

/-- Definitional unfolding of `ContinuousLinearMap.schurRightLift`. -/
theorem schurRightLift_def (K : Submodule 𝕜 X) (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') :
    schurRightLift hY K D e =
      K.subtypeL - X'.subtypeL ∘L (e.symm : Y' →L[𝕜] X') ∘L
        (Y'.projectionOntoL C hY.symm ∘L D ∘L K.subtypeL) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.schurRightLift`. -/
@[simp, grind =]
theorem schurRightLift_apply (K : Submodule 𝕜 X) (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (k : K) :
    schurRightLift hY K D e k =
      (k : X) - (e.symm (Y'.projectionOntoL C hY.symm (D k)) : X) := rfl

/-- Lower-triangular domain shear $U_R : X \simeq_L[\mathbb{K}] K \times X'$ mapping
$x = k + x'$ to $(k, x' + e^{-1} P_{Y'} D k)$, with inverse
$(k, x') \mapsto k - e^{-1} P_{Y'} D k + x'$. -/
noncomputable def schurDomainEquiv (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') :
    X ≃L[𝕜] K × X' :=
  let B : K →L[𝕜] X' :=
    (e.symm : Y' →L[𝕜] X') ∘L Y'.projectionOntoL C hY.symm ∘L D ∘L K.subtypeL
  let fwd : X →L[𝕜] K × X' :=
    (K.projectionOntoL X' hX).prod
      (X'.projectionOntoL K hX.symm + B ∘L K.projectionOntoL X' hX)
  let inv : K × X' →L[𝕜] X :=
    (K.subtypeL - X'.subtypeL ∘L B).coprod X'.subtypeL
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun x ↦ by
      simp only [fwd, inv, prod_apply, coprod_apply, add_apply, comp_apply, sub_apply,
        Submodule.subtypeL_apply, Submodule.coe_add]
      have hx := Submodule.projectionL_add_projectionL_eq_self hX x
      simp only [← Submodule.coe_projectionOntoL_apply] at hx
      calc
        (K.projectionOntoL X' hX x : X) - (B (K.projectionOntoL X' hX x) : X) +
            ((X'.projectionOntoL K hX.symm x : X) + (B (K.projectionOntoL X' hX x) : X))
          = (K.projectionOntoL X' hX x : X) + (X'.projectionOntoL K hX.symm x : X) := by abel
        _ = x := hx)
    (fun ⟨k, x'⟩ ↦ by
      refine Prod.ext ?_ ?_
      · simp only [fwd, inv, prod_apply, coprod_apply, sub_apply, comp_apply,
          Submodule.subtypeL_apply, map_add, map_sub, Submodule.projectionOntoL_apply_left,
          Submodule.projectionOntoL_apply_right, Prod.fst_add, Prod.fst_sub, sub_zero, add_zero]
      · simp only [fwd, inv, prod_apply, coprod_apply, add_apply, sub_apply, comp_apply,
          Submodule.subtypeL_apply, map_add, map_sub, Submodule.projectionOntoL_apply_left,
          Submodule.projectionOntoL_apply_right, Prod.snd_add, Prod.snd_sub, map_zero]
        abel_nf)

/-- Definitional unfolding of the forward map of `schurDomainEquiv`. -/
@[simp, grind =]
theorem schurDomainEquiv_apply (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') (x : X) :
    schurDomainEquiv hX hY D e x =
      (K.projectionOntoL X' hX x,
        X'.projectionOntoL K hX.symm x +
          e.symm (Y'.projectionOntoL C hY.symm (D (K.projectionOntoL X' hX x)))) := rfl

/-- Definitional unfolding of the inverse map of `schurDomainEquiv`. -/
@[simp, grind =]
theorem schurDomainEquiv_symm_apply (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y') (p : K × X') :
    (schurDomainEquiv hX hY D e).symm p =
      (p.1 : X) - (e.symm (Y'.projectionOntoL C hY.symm (D p.1)) : X) + (p.2 : X) := rfl

/-- **Block Diagonalization Identity**: when $P_{Y'} D|_{X'} = e$, the triangular shears
`schurCodomainEquiv` and `schurDomainEquiv` intertwine $D$ with the block-diagonal operator
`(schurComplement hY K D e).prodMap e`. -/
theorem schur_block_factorization (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    (schurCodomainEquiv hY D e : Y →L[𝕜] C × Y').comp D =
      ((schurComplement hY K D e).prodMap (e : X' →L[𝕜] Y')).comp
        (schurDomainEquiv hX hY D e : X →L[𝕜] K × X') := by
  ext x
  · simp only [comp_apply, ContinuousLinearEquiv.coe_coe, schurCodomainEquiv_apply,
      schurLeftProj_apply, coe_prodMap', Prod.map_apply, schurDomainEquiv_apply,
      schurComplement_apply]
    have hx := (Submodule.projectionL_add_projectionL_eq_self hX x).symm
    simp only [← Submodule.coe_projectionOntoL_apply] at hx
    set k := K.projectionOntoL X' hX x
    set x' := X'.projectionOntoL K hX.symm x
    have hDx : D x = D k + D x' := by conv_lhs => rw [hx]; exact map_add D _ _
    have hDsum : D ↑(e.symm (Y'.projectionOntoL C hY.symm (D k)) + x') =
        D (e.symm (Y'.projectionOntoL C hY.symm (D k))) + D x' := by
      rw [Submodule.coe_add, map_add]
    rw [hDx, map_add, map_add, he x', map_add, e.symm_apply_apply, hDsum, map_add]
    simp only [Submodule.coe_add, Submodule.coe_sub]
    abel
  · simp only [comp_apply, ContinuousLinearEquiv.coe_coe, schurCodomainEquiv_apply,
      coe_prodMap', Prod.map_apply, schurDomainEquiv_apply]
    have hx := (Submodule.projectionL_add_projectionL_eq_self hX x).symm
    simp only [← Submodule.coe_projectionOntoL_apply] at hx
    set k := K.projectionOntoL X' hX x
    set x' := X'.projectionOntoL K hX.symm x
    have hDx : D x = D k + D x' := by conv_lhs => rw [hx]; exact map_add D _ _
    rw [hDx, map_add, he x', map_add, e.apply_symm_apply, add_comm]

/-- Right triangular intertwining: $D \circ L_R = \iota_C \circ S(D)$ when $P_{Y'} D|_{X'} = e$. -/
theorem comp_schurRightLift_eq (K : Submodule 𝕜 X) (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    D.comp (schurRightLift hY K D e) = C.subtypeL.comp (schurComplement hY K D e) := by
  ext k
  simp only [comp_apply, schurRightLift_apply, Submodule.subtypeL_apply, schurComplement_apply]
  have h1 : Y'.projectionOntoL C hY.symm
      (D ((k : X) - (e.symm (Y'.projectionOntoL C hY.symm (D k)) : X))) = 0 := by
    rw [map_sub, map_sub, he, e.apply_symm_apply, sub_self]
  have h2 : C.projectionOntoL Y' hY
      (D ((k : X) - (e.symm (Y'.projectionOntoL C hY.symm (D k)) : X))) =
        schurComplement hY K D e k := by
    simp only [map_sub, schurComplement_apply]
  have hsplit := Submodule.projectionL_add_projectionL_eq_self hY
    (D ((k : X) - (e.symm (Y'.projectionOntoL C hY.symm (D k)) : X)))
  simp only [← Submodule.coe_projectionOntoL_apply] at hsplit
  rw [← hsplit, h1, h2, ZeroMemClass.coe_zero, add_zero]
  rfl

/-- Left triangular intertwining: $L_L \circ D = S(D) \circ P_K$ when $P_{Y'} D|_{X'} = e$. -/
theorem schurLeftProj_comp_eq (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    (schurLeftProj hY D e).comp D = (schurComplement hY K D e).comp (K.projectionOntoL X' hX) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hfac := congrArg Prod.fst (DFunLike.congr_fun (schur_block_factorization hX hY D e he) x)
  simpa only [comp_apply, ContinuousLinearEquiv.coe_coe, schurCodomainEquiv_apply,
    coe_prodMap', Prod.map_apply, schurDomainEquiv_apply] using hfac

/-- **Explicit Kernel Linear Equivalence**: $\ker D \simeq_{\mathbb{K}} \ker S(D)$ sending
$x \in \ker D$ to $P_K x$ and $k \in \ker S(D)$ to $k - e^{-1}(P_{Y'} D k)$. -/
noncomputable def schurKerEquiv (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    ↥(LinearMap.ker (D : X →ₗ[𝕜] Y)) ≃ₗ[𝕜]
      ↥(LinearMap.ker ((schurComplement hY K D e : K →L[𝕜] C) : K →ₗ[𝕜] C)) where
  toFun x := ⟨K.projectionOntoL X' hX x.1, by
    rw [LinearMap.mem_ker, coe_coe]
    have h := DFunLike.congr_fun (schurLeftProj_comp_eq hX hY D e he) x.1
    simp only [comp_apply] at h
    rw [← h, show D x.1 = 0 from LinearMap.mem_ker.mp x.2, map_zero]⟩
  invFun k := ⟨schurRightLift hY K D e k.1, by
    rw [LinearMap.mem_ker, coe_coe]
    have h := DFunLike.congr_fun (comp_schurRightLift_eq hY K D e he) k.1
    simp only [comp_apply, Submodule.subtypeL_apply] at h
    rw [h, show schurComplement hY K D e k.1 = 0 from LinearMap.mem_ker.mp k.2,
      ZeroMemClass.coe_zero]⟩
  left_inv x := Subtype.ext <| by
    have hDx : D x.1 = 0 := LinearMap.mem_ker.mp x.2
    have hfac := congrArg Prod.snd (DFunLike.congr_fun (schur_block_factorization hX hY D e he) x.1)
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, hDx, map_zero,
      coe_prodMap', Prod.map_apply, schurDomainEquiv_apply] at hfac
    have hsum : X'.projectionOntoL K hX.symm x.1 +
        e.symm (Y'.projectionOntoL C hY.symm (D (K.projectionOntoL X' hX x.1))) = 0 :=
      e.injective (by rw [map_zero]; exact hfac.symm)
    have hx' : X'.projectionOntoL K hX.symm x.1 =
        -e.symm (Y'.projectionOntoL C hY.symm (D (K.projectionOntoL X' hX x.1))) :=
      eq_neg_of_add_eq_zero_left hsum
    have hsplit := Submodule.projectionL_add_projectionL_eq_self hX x.1
    simp only [← Submodule.coe_projectionOntoL_apply] at hsplit
    simp only [schurRightLift_apply]
    rw [sub_eq_add_neg, ← Submodule.coe_neg, ← hx', hsplit]
  right_inv k := Subtype.ext <| by
    simp only [schurRightLift_apply, map_sub, Submodule.projectionOntoL_apply_left,
      Submodule.projectionOntoL_apply_right, sub_zero]
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)

/-- Forward evaluation of `schurKerEquiv`: `x ↦ P_K x`. -/
@[simp, grind =]
theorem schurKerEquiv_apply (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x')
    (x : ↥(LinearMap.ker (D : X →ₗ[𝕜] Y))) :
    (schurKerEquiv hX hY D e he x : K) = K.projectionOntoL X' hX x.1 := rfl

/-- Inverse evaluation of `schurKerEquiv`: `k ↦ k - e⁻¹ (P_{Y'} (D k))`. -/
@[simp, grind =]
theorem schurKerEquiv_symm_apply (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x')
    (k : ↥(LinearMap.ker ((schurComplement hY K D e : K →L[𝕜] C) : K →ₗ[𝕜] C))) :
    ((schurKerEquiv hX hY D e he).symm k : X) =
      (k.1 : X) - (e.symm (Y'.projectionOntoL C hY.symm (D k.1)) : X) := rfl

/-- **Explicit Cokernel Linear Equivalence**: $(Y / \mathrm{ran}\, D) \simeq_{\mathbb{K}}
(C / \mathrm{ran}\, S(D))$ induced by $y \mapsto [L_L y]$ with inverse $[c] \mapsto [c]$. -/
noncomputable def schurCokerEquiv (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    (Y ⧸ LinearMap.range (D : X →ₗ[𝕜] Y)) ≃ₗ[𝕜]
      (C ⧸ LinearMap.range ((schurComplement hY K D e : K →L[𝕜] C) : K →ₗ[𝕜] C)) := by
  let S := schurComplement hY K D e
  let fwd : (Y ⧸ LinearMap.range (D : X →ₗ[𝕜] Y)) →ₗ[𝕜]
      (C ⧸ LinearMap.range (S : K →ₗ[𝕜] C)) :=
    Submodule.liftQ _
      ((LinearMap.range (S : K →ₗ[𝕜] C)).mkQ.comp (schurLeftProj hY D e : Y →ₗ[𝕜] C))
      (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
        refine ⟨K.projectionOntoL X' hX x, ?_⟩
        exact (DFunLike.congr_fun (schurLeftProj_comp_eq hX hY D e he) x).symm)
  let inv : (C ⧸ LinearMap.range (S : K →ₗ[𝕜] C)) →ₗ[𝕜]
      (Y ⧸ LinearMap.range (D : X →ₗ[𝕜] Y)) :=
    Submodule.liftQ _ ((LinearMap.range (D : X →ₗ[𝕜] Y)).mkQ.comp C.subtype)
      (by
        rintro _ ⟨k, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
        refine ⟨schurRightLift hY K D e k, ?_⟩
        exact DFunLike.congr_fun (comp_schurRightLift_eq hY K D e he) k)
  refine LinearEquiv.ofLinearMap fwd inv ?_ ?_
  · apply Submodule.linearMap_qext
    ext c
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, fwd, inv, Submodule.liftQ_apply,
      Submodule.coe_subtype, LinearMap.id_apply, coe_coe, schurLeftProj_apply,
      Submodule.projectionOntoL_apply_left, Submodule.projectionOntoL_apply_right,
      ZeroMemClass.coe_zero, map_zero, sub_zero]
  · apply Submodule.linearMap_qext
    ext y
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, fwd, inv, Submodule.liftQ_apply,
      Submodule.coe_subtype, LinearMap.id_apply, coe_coe]
    rw [Submodule.Quotient.eq]
    have hsplit := Submodule.projectionL_add_projectionL_eq_self hY y
    simp only [← Submodule.coe_projectionOntoL_apply] at hsplit
    refine ⟨-e.symm (Y'.projectionOntoL C hY.symm y), ?_⟩
    have hD := Submodule.projectionL_add_projectionL_eq_self hY
      (D (e.symm (Y'.projectionOntoL C hY.symm y)))
    simp only [← Submodule.coe_projectionOntoL_apply, he, e.apply_symm_apply] at hD
    simp only [coe_coe, map_neg, schurLeftProj_apply, Submodule.coe_sub]
    have h1 : (C.projectionOntoL Y' hY y : Y) -
        (C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm y))) : Y) - y =
        -D (e.symm (Y'.projectionOntoL C hY.symm y)) := by
      calc
        (C.projectionOntoL Y' hY y : Y) -
            (C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm y))) : Y) - y
          = (C.projectionOntoL Y' hY y : Y) -
              (C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm y))) : Y) -
              ((C.projectionOntoL Y' hY y : Y) + (Y'.projectionOntoL C hY.symm y : Y)) := by
            rw [hsplit]
        _ = -((C.projectionOntoL Y' hY (D (e.symm (Y'.projectionOntoL C hY.symm y))) : Y) +
              (Y'.projectionOntoL C hY.symm y : Y)) := by abel
        _ = -D (e.symm (Y'.projectionOntoL C hY.symm y)) := by rw [hD]
    exact h1.symm

/-- Forward evaluation of `schurCokerEquiv` on quotient classes:
`[y] ↦ [P_C y - P_C D e⁻¹ P_{Y'} y]`. -/
@[simp, grind =]
theorem schurCokerEquiv_mk (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') (y : Y) :
    schurCokerEquiv hX hY D e he (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (schurLeftProj hY D e y) := rfl

/-- Inverse evaluation of `schurCokerEquiv` on quotient classes: `[c] ↦ [(c : Y)]`. -/
@[simp, grind =]
theorem schurCokerEquiv_symm_mk (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') (c : C) :
    (schurCokerEquiv hX hY D e he).symm (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (c : Y) := rfl

include hX in
/-- Kernel dimension invariance under Schur reduction: $\dim \ker D = \dim \ker S(D)$. -/
theorem finrank_ker_eq_finrank_ker_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    Module.finrank 𝕜 (LinearMap.ker (D : X →ₗ[𝕜] Y)) =
      Module.finrank 𝕜
        (LinearMap.ker ((schurComplement hY K D e : K →L[𝕜] C) : K →ₗ[𝕜] C)) :=
  (schurKerEquiv hX hY D e he).finrank_eq

include hX in
/-- Cokernel dimension invariance under Schur reduction:
$\dim(Y / \mathrm{ran}\, D) = \dim(C / \mathrm{ran}\, S(D))$. -/
theorem finrank_coker_eq_finrank_coker_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    Module.finrank 𝕜 (Y ⧸ LinearMap.range (D : X →ₗ[𝕜] Y)) =
      Module.finrank 𝕜
        (C ⧸ LinearMap.range ((schurComplement hY K D e : K →L[𝕜] C) : K →ₗ[𝕜] C)) :=
  (schurCokerEquiv hX hY D e he).finrank_eq

include hX in
/-- **Index Invariance under Schur Reduction**: $\mathrm{ind}(D) = \mathrm{ind}(S(D))$. -/
theorem index_eq_index_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    D.index = (schurComplement hY K D e).index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    finrank_ker_eq_finrank_ker_schurComplement hX hY D e he,
    finrank_coker_eq_finrank_coker_schurComplement hX hY D e he]

include hX in
/-- **Fredholm Equivalence under Schur Reduction**: $D$ is Fredholm iff $S(D)$ is Fredholm. -/
theorem isFredholm_iff_isFredholm_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    D.IsFredholm ↔ (schurComplement hY K D e).IsFredholm := by
  have hfac := schur_block_factorization hX hY D e he
  rw [isFredholm_iff_of_comp_eq (schurDomainEquiv hX hY D e) (schurCodomainEquiv hY D e) hfac,
    isFredholm_prodMap_iff, and_iff_left e.isFredholm]

include hX in
/-- **Injectivity Equivalence under Schur Reduction**: $D$ is injective iff $S(D)$ is injective. -/
theorem injective_iff_injective_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    Function.Injective D ↔ Function.Injective (schurComplement hY K D e) := by
  change Function.Injective (D : X →ₗ[𝕜] Y) ↔
    Function.Injective ((schurComplement hY K D e : K →L[𝕜] C) : K →ₗ[𝕜] C)
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff,
    Submodule.eq_bot_iff]
  refine ⟨fun h k hk ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h _ ((schurKerEquiv hX hY D e he).symm ⟨k, hk⟩).2
    have h1 := congrArg (K.projectionOntoL X' hX) h0
    simpa [schurKerEquiv_symm_apply] using h1
  · have h0 := h _ (schurKerEquiv hX hY D e he ⟨x, hx⟩).2
    have h1 : schurKerEquiv hX hY D e he ⟨x, hx⟩ = 0 := Subtype.ext h0
    exact congrArg Subtype.val ((schurKerEquiv hX hY D e he).injective (h1.trans (map_zero _).symm))

include hX in
/-- **Surjectivity Equivalence under Schur Reduction**:
$D$ is surjective iff $S(D)$ is surjective. -/
theorem surjective_iff_surjective_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    Function.Surjective D ↔ Function.Surjective (schurComplement hY K D e) := by
  change Function.Surjective (D : X →ₗ[𝕜] Y) ↔
    Function.Surjective ((schurComplement hY K D e : K →L[𝕜] C) : K →ₗ[𝕜] C)
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  exact (schurCokerEquiv hX hY D e he).toEquiv.subsingleton_congr

include hX in
/-- **Bijectivity Equivalence under Schur Reduction**: $D$ is bijective iff $S(D)$ is bijective. -/
theorem bijective_iff_bijective_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    Function.Bijective D ↔ Function.Bijective (schurComplement hY K D e) :=
  and_congr (injective_iff_injective_schurComplement hX hY D e he)
    (surjective_iff_surjective_schurComplement hX hY D e he)

include hX in
/-- **Invertibility Equivalence under Schur Reduction**:
$D$ is invertible as a continuous linear map iff $S(D)$ is invertible. -/
theorem isInvertible_iff_isInvertible_schurComplement (D : X →L[𝕜] Y) (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x') :
    D.IsInvertible ↔ (schurComplement hY K D e).IsInvertible := by
  have hfac := schur_block_factorization hX hY D e he
  have hconj : D = (schurCodomainEquiv hY D e).symm.toContinuousLinearMap ∘L
      ((schurComplement hY K D e).prodMap (e : X' →L[𝕜] Y')) ∘L
        (schurDomainEquiv hX hY D e).toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have h := DFunLike.congr_fun hfac x
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h ⊢
    rw [← h, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨fun hD ↦ ?_, fun hS ↦ ?_⟩
  · have hprod : ((schurComplement hY K D e).prodMap (e : X' →L[𝕜] Y')).IsInvertible := by
      have h' : (schurComplement hY K D e).prodMap (e : X' →L[𝕜] Y') =
          (schurCodomainEquiv hY D e).toContinuousLinearMap ∘L D ∘L
            (schurDomainEquiv hX hY D e).symm.toContinuousLinearMap := by
        refine ContinuousLinearMap.ext fun p ↦ ?_
        have h := DFunLike.congr_fun hfac ((schurDomainEquiv hX hY D e).symm p)
        simpa only [comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply] using h.symm
      rw [h', isInvertible_equiv_comp, isInvertible_comp_equiv]
      exact hD
    obtain ⟨E, hE⟩ := hprod
    refine IsInvertible.of_inverse
      (g := fst 𝕜 K X' ∘L (E.symm : C × Y' →L[𝕜] K × X') ∘L inl 𝕜 C Y') ?_ ?_
    · refine ContinuousLinearMap.ext fun c ↦ ?_
      have h2 := DFunLike.congr_fun hE (E.symm (c, 0))
      have h2fst : ((schurComplement hY K D e) (E.symm (c, 0)).1, e (E.symm (c, 0)).2) =
          (c, 0) := by
        calc
          ((schurComplement hY K D e) (E.symm (c, 0)).1, e (E.symm (c, 0)).2)
            = ((schurComplement hY K D e).prodMap (e : X' →L[𝕜] Y')) (E.symm (c, 0)) := rfl
          _ = E (E.symm (c, 0)) := by rw [← hE]; rfl
          _ = (c, 0) := E.apply_symm_apply (c, 0)
      exact congrArg Prod.fst h2fst
    · refine ContinuousLinearMap.ext fun k ↦ ?_
      have h1 : E (k, 0) = (schurComplement hY K D e k, 0) := by
        have h2 := DFunLike.congr_fun hE (k, 0)
        simpa only [coe_prodMap', Prod.map_apply, ContinuousLinearEquiv.coe_coe, map_zero] using h2
      have h3 := congrArg Prod.fst (E.symm_apply_apply (k, 0))
      simp only [comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply,
        ContinuousLinearEquiv.coe_coe, id_apply]
      rw [← h1]
      exact h3
  · obtain ⟨eS, heS⟩ := hS
    have hprod : ((schurComplement hY K D e).prodMap (e : X' →L[𝕜] Y')).IsInvertible := by
      refine ⟨eS.prodCongr e, ContinuousLinearMap.ext fun ⟨k, x'⟩ ↦
        Prod.ext (DFunLike.congr_fun heS k) rfl⟩
    rw [hconj, isInvertible_equiv_comp, isInvertible_comp_equiv]
    exact hprod

omit [IsTopologicalAddGroup X] in
/-- **Linear Equivariance of the Schur Complement**: if continuous linear automorphisms
$g_X \in \mathrm{GL}(X)$ and $g_Y \in \mathrm{GL}(Y)$ preserve $K, X', C, Y'$ and intertwine $D$
($g_Y \circ D = D \circ g_X$), then $S(D)$ intertwines the restricted actions on $K$ and $C$. -/
theorem schurComplement_equivariant (K : Submodule 𝕜 X) (D : X →L[𝕜] Y)
    (e : X' ≃L[𝕜] Y') (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x')
    (gX : X ≃L[𝕜] X) (gY : Y ≃L[𝕜] Y)
    (hK : ∀ k : K, gX k ∈ K) (hX' : ∀ x' : X', gX x' ∈ X')
    (hC : ∀ c : C, gY c ∈ C) (hY' : ∀ y' : Y', gY y' ∈ Y')
    (heq : ∀ x : X, gY (D x) = D (gX x)) (k : K) :
    (schurComplement hY K D e ⟨gX k, hK k⟩ : Y) = gY (schurComplement hY K D e k : Y) := by
  have hPC := projectionOntoL_comp_equiv hY gY hC hY'
  have hPY' := projectionOntoL_comp_equiv hY.symm gY hY' hC
  have he_inv : ∀ y' : Y', (e.symm ⟨gY y', hY' y'⟩ : X) = gX (e.symm y' : X) := fun y' ↦ by
    have happly : e ⟨gX (e.symm y' : X), hX' _⟩ = ⟨gY y', hY' y'⟩ := Subtype.ext <| by
      rw [← he ⟨gX (e.symm y' : X), hX' _⟩, ← heq (e.symm y' : X), hPY', he,
        e.apply_symm_apply]
    exact congrArg Subtype.val ((e.symm_apply_eq).mpr happly.symm)
  simp only [schurComplement_apply, Submodule.coe_sub, map_sub]
  rw [← heq k, hPC (D k),
    show Y'.projectionOntoL C hY.symm (gY (D k)) =
      ⟨gY (Y'.projectionOntoL C hY.symm (D k) : Y), hY' _⟩ from Subtype.ext (hPY' (D k)),
    he_inv, ← heq, hPC]

end SchurAlgebra

/-! ### 2. Differentiable Operator-Family Linearization and Kuranishi Reduced Derivatives -/

section FamilyLinearization

variable {𝕜 Λ X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Intrinsic Linearization of an Operator Family**: for $D : \Lambda \to (X \to_L[\mathbb{K}] Y)$
at $\mu_0 \in \Lambda$, the linear map sending $\delta\mu \in \Lambda$ and $v \in \ker D(\mu_0)$ to
$[dD(\mu_0)(\delta\mu)(v)] \in Y / \mathrm{ran}\, D(\mu_0)$. -/
noncomputable def familyLinearization (D : Λ → X →L[𝕜] Y) (μ₀ : Λ) :
    Λ →ₗ[𝕜] (LinearMap.ker (D μ₀ : X →ₗ[𝕜] Y) →ₗ[𝕜]
      Y ⧸ LinearMap.range (D μ₀ : X →ₗ[𝕜] Y)) where
  toFun δμ :=
    (LinearMap.range (D μ₀ : X →ₗ[𝕜] Y)).mkQ.comp
      (((fderiv 𝕜 D μ₀ δμ : X →L[𝕜] Y) : X →ₗ[𝕜] Y).comp
        (LinearMap.ker (D μ₀ : X →ₗ[𝕜] Y)).subtype)
  map_add' δ₁ δ₂ := by
    ext v; simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
      LinearMap.add_apply, map_add, add_apply, coe_coe]
  map_smul' c δ := by
    ext v; simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
      LinearMap.smul_apply, RingHom.id_apply, map_smul, smul_apply, coe_coe]

/-- Definitional unfolding of `ContinuousLinearMap.familyLinearization`. -/
theorem familyLinearization_def (D : Λ → X →L[𝕜] Y) (μ₀ : Λ) (δμ : Λ) :
    familyLinearization D μ₀ δμ =
      (LinearMap.range (D μ₀ : X →ₗ[𝕜] Y)).mkQ.comp
        (((fderiv 𝕜 D μ₀ δμ : X →L[𝕜] Y) : X →ₗ[𝕜] Y).comp
          (LinearMap.ker (D μ₀ : X →ₗ[𝕜] Y)).subtype) := rfl

/-- Pointwise evaluation of `ContinuousLinearMap.familyLinearization`. -/
@[simp, grind =]
theorem familyLinearization_apply (D : Λ → X →L[𝕜] Y) (μ₀ : Λ) (δμ : Λ)
    (v : LinearMap.ker (D μ₀ : X →ₗ[𝕜] Y)) :
    familyLinearization D μ₀ δμ v = Submodule.Quotient.mk (fderiv 𝕜 D μ₀ δμ v.1) := rfl

/-- **Section-extension invariance of `familyLinearization`**: if $\tilde\sigma : \Lambda \to X$ is
differentiable at $\mu_0$ with $\tilde\sigma(\mu_0) = v \in \ker D(\mu_0)$, then the derivative of
$\mu \mapsto D(\mu)(\tilde\sigma(\mu))$ at $\mu_0$ projects to `familyLinearization D μ₀ δμ v`
in $Y / \mathrm{ran}\, D(\mu_0)$, independently of the chosen extension $\tilde\sigma$. -/
theorem mkQ_fderiv_eval_eq_familyLinearization {D : Λ → X →L[𝕜] Y} {μ₀ : Λ}
    (hD : DifferentiableAt 𝕜 D μ₀) {σ : Λ → X} (hσ : DifferentiableAt 𝕜 σ μ₀)
    (hv : σ μ₀ ∈ LinearMap.ker (D μ₀ : X →ₗ[𝕜] Y)) (δμ : Λ) :
    Submodule.Quotient.mk (fderiv 𝕜 (fun μ ↦ D μ (σ μ)) μ₀ δμ) =
      familyLinearization D μ₀ δμ ⟨σ μ₀, hv⟩ := by
  have hprod : HasFDerivAt (fun μ ↦ D μ (σ μ))
      ((D μ₀).comp (fderiv 𝕜 σ μ₀) + (fderiv 𝕜 D μ₀).flip (σ μ₀)) μ₀ :=
    hD.hasFDerivAt.clm_apply hσ.hasFDerivAt
  rw [hprod.fderiv, add_apply, flip_apply, comp_apply, familyLinearization_apply,
    Submodule.Quotient.mk_add]
  have hmem : D μ₀ (fderiv 𝕜 σ μ₀ δμ) ∈
      LinearMap.range (D μ₀ : X →ₗ[𝕜] Y) := ⟨_, rfl⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, zero_add]

/-- **Equivariance of `familyLinearization`**: if continuous linear automorphisms
$g_X \in \mathrm{GL}(X)$ and $g_Y \in \mathrm{GL}(Y)$ intertwine every $D(\mu)$
(so $g_Y \circ D(\mu) = D(\mu) \circ g_X$), then `familyLinearization D μ₀ δμ` intertwines the
induced actions on $\ker D(\mu_0)$ and $Y / \mathrm{ran}\, D(\mu_0)$. -/
theorem familyLinearization_equivariant {D : Λ → X →L[𝕜] Y} {μ₀ : Λ}
    (hD : DifferentiableAt 𝕜 D μ₀) (gX : X ≃L[𝕜] X) (gY : Y ≃L[𝕜] Y)
    (heq : ∀ μ, (gY : Y →L[𝕜] Y).comp (D μ) = (D μ).comp (gX : X →L[𝕜] X))
    (δμ : Λ) (v : LinearMap.ker (D μ₀ : X →ₗ[𝕜] Y)) :
    have hv' : gX v.1 ∈ LinearMap.ker (D μ₀ : X →ₗ[𝕜] Y) := by
      rw [LinearMap.mem_ker, coe_coe]
      have h := DFunLike.congr_fun (heq μ₀) v.1
      simp only [comp_apply, ContinuousLinearEquiv.coe_coe] at h
      rw [← h, show D μ₀ v.1 = 0 from LinearMap.mem_ker.mp v.2, map_zero]
    Submodule.Quotient.mk (gY (fderiv 𝕜 D μ₀ δμ v.1)) =
      familyLinearization D μ₀ δμ ⟨gX v.1, hv'⟩ := by
  intro hv'
  have hL : HasFDerivAt (fun μ ↦ (gY : Y →L[𝕜] Y).comp (D μ))
      (((compL 𝕜 X Y Y) (gY : Y →L[𝕜] Y)).comp (fderiv 𝕜 D μ₀)) μ₀ :=
    ((compL 𝕜 X Y Y) (gY : Y →L[𝕜] Y)).hasFDerivAt.comp μ₀ hD.hasFDerivAt
  have hR : HasFDerivAt (fun μ ↦ (D μ).comp (gX : X →L[𝕜] X))
      ((((compL 𝕜 X X Y).flip (gX : X →L[𝕜] X))).comp (fderiv 𝕜 D μ₀)) μ₀ :=
    (((compL 𝕜 X X Y).flip (gX : X →L[𝕜] X))).hasFDerivAt.comp μ₀ hD.hasFDerivAt
  have hfun : (fun μ ↦ (gY : Y →L[𝕜] Y).comp (D μ)) =
      fun μ ↦ (D μ).comp (gX : X →L[𝕜] X) := funext heq
  rw [hfun] at hL
  have huniq := DFunLike.congr_fun (DFunLike.congr_fun (hL.unique hR) δμ) v.1
  simp only [comp_apply, compL_apply, flip_apply, ContinuousLinearEquiv.coe_coe] at huniq
  rw [familyLinearization_apply, ← huniq]

/-- **First-order Derivative of a Schur-Complement Family at the Base Point**:
given a Lyapunov–Schmidt splitting `S` of $D(\mu_0)$ and a family
$D : \Lambda \to (X \to_L[\mathbb{K}] Y)$ differentiable at $\mu_0$ with inverse family
$e(\mu) : S.\mathrm{domCompl} \simeq_L[\mathbb{K}] (D\mu_0).\mathrm{range}$ whose inverse is
continuous at $\mu_0$, the Schur-complement family has Fréchet derivative
$\delta\mu \mapsto P_C \circ dD(\mu_0)(\delta\mu)|_{\ker D(\mu_0)}$ at $\mu_0$. -/
theorem hasFDerivAt_schurComplement_at_base
    {D : Λ → X →L[𝕜] Y} {μ₀ : Λ} (S : Bifurcation.LyapunovSchmidtSplitting (D μ₀))
    (hD : DifferentiableAt 𝕜 D μ₀)
    {e : Λ → S.domCompl ≃L[𝕜] (D μ₀).range}
    (he_cont : ContinuousAt
      (fun μ ↦ ((e μ).symm : (D μ₀).range →L[𝕜] S.domCompl)) μ₀) :
    HasFDerivAt (fun μ ↦ schurComplement S.isTopCompl_codom (D μ₀).ker (D μ) (e μ))
      (((compL 𝕜 (D μ₀).ker Y S.codomCompl S.projCoker).comp
        ((compL 𝕜 (D μ₀).ker X Y).flip (D μ₀).ker.subtypeL)).comp
          (fderiv 𝕜 D μ₀)) μ₀ := by
  let L₁ : (X →L[𝕜] Y) →L[𝕜] ((D μ₀).ker →L[𝕜] S.codomCompl) :=
    (compL 𝕜 (D μ₀).ker Y S.codomCompl S.projCoker).comp
      ((compL 𝕜 (D μ₀).ker X Y).flip (D μ₀).ker.subtypeL)
  have h1 : HasFDerivAt (fun μ ↦ S.projCoker ∘L D μ ∘L (D μ₀).ker.subtypeL)
      (L₁.comp (fderiv 𝕜 D μ₀)) μ₀ :=
    L₁.hasFDerivAt.comp μ₀ hD.hasFDerivAt
  let A : Λ → S.domCompl →L[𝕜] S.codomCompl :=
    fun μ ↦ S.projCoker ∘L D μ ∘L S.domCompl.subtypeL
  let B : Λ → (D μ₀).ker →L[𝕜] (D μ₀).range :=
    fun μ ↦ S.projRange ∘L D μ ∘L (D μ₀).ker.subtypeL
  let M : Λ → (D μ₀).range →L[𝕜] S.domCompl :=
    fun μ ↦ ((e μ).symm : (D μ₀).range →L[𝕜] S.domCompl)
  have hA0 : A μ₀ = 0 := by ext w; simp [A]
  have hB0 : B μ₀ = 0 := by
    ext u; simp [B, show D μ₀ u.1 = 0 from LinearMap.mem_ker.mp u.2]
  have hA_diff : DifferentiableAt 𝕜 A μ₀ :=
    (((compL 𝕜 S.domCompl Y S.codomCompl S.projCoker).comp
      ((compL 𝕜 S.domCompl X Y).flip S.domCompl.subtypeL)).hasFDerivAt.comp μ₀
        hD.hasFDerivAt).differentiableAt
  have hB_diff : DifferentiableAt 𝕜 B μ₀ :=
    (((compL 𝕜 (D μ₀).ker Y (D μ₀).range S.projRange).comp
      ((compL 𝕜 (D μ₀).ker X Y).flip (D μ₀).ker.subtypeL)).hasFDerivAt.comp μ₀
        hD.hasFDerivAt).differentiableAt
  have h2 : HasFDerivAt (fun μ ↦ (A μ).comp ((M μ).comp (B μ)))
      (0 : Λ →L[𝕜] ((D μ₀).ker →L[𝕜] S.codomCompl)) μ₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have ht_add : Tendsto (fun h : Λ ↦ μ₀ + h) (𝓝 0) (𝓝 μ₀) := by
      have hc : Tendsto (fun h : Λ ↦ μ₀ + h) (𝓝 0) (𝓝 (μ₀ + 0)) :=
        tendsto_const_nhds.add tendsto_id
      simpa only [add_zero] using hc
    have hA_O : (fun h : Λ ↦ A (μ₀ + h)) =O[𝓝 0] (fun h : Λ ↦ h) := by
      have hsub := hA_diff.hasFDerivAt.isBigO_sub.comp_tendsto ht_add
      simpa only [Function.comp_def, hA0, sub_zero, add_sub_cancel_left] using hsub
    have hM_O : (fun h : Λ ↦ M (μ₀ + h)) =O[𝓝 0] (fun _ : Λ ↦ (1 : ℝ)) :=
      (he_cont.tendsto.comp ht_add).norm.isBoundedUnder_le.isBigO_one ℝ
    have hB_o1 : (fun h : Λ ↦ B (μ₀ + h)) =o[𝓝 0] (fun _ : Λ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have hBc : Tendsto (fun h : Λ ↦ B (μ₀ + h)) (𝓝 0) (𝓝 (B μ₀)) :=
        hB_diff.continuousAt.tendsto.comp ht_add
      simpa only [hB0] using hBc
    have hAM_O : (fun h : Λ ↦ ‖(A (μ₀ + h)).comp (M (μ₀ + h))‖) =O[𝓝 0]
        (fun h : Λ ↦ ‖h‖) := by
      refine Asymptotics.IsBigO.trans ?_ (by simpa using hA_O.norm_norm.mul hM_O.norm_left)
      exact Asymptotics.isBigO_of_le _ fun h ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact opNorm_comp_le (A (μ₀ + h)) (M (μ₀ + h))
    have htriple_o :
        (fun h : Λ ↦ (A (μ₀ + h)).comp ((M (μ₀ + h)).comp (B (μ₀ + h)))) =o[𝓝 0]
          (fun h : Λ ↦ h) := by
      rw [← Asymptotics.isLittleO_norm_right]
      refine Asymptotics.IsBigO.trans_isLittleO ?_
        (by simpa using hAM_O.mul_isLittleO hB_o1.norm_left)
      exact Asymptotics.isBigO_of_le _ fun h ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← comp_assoc]
        exact opNorm_comp_le ((A (μ₀ + h)).comp (M (μ₀ + h))) (B (μ₀ + h))
    simpa [hA0, hB0] using htriple_o
  refine ((h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun μ ↦ ?_)).congr_fderiv
    (sub_zero _)
  ext k
  simp [schurComplement_def, S.projCoker_def, S.projRange_def, A, B, M]

/-- Pointwise evaluation of the Fréchet derivative of the Schur-complement family at $\mu_0$:
it matches `familyLinearization` via `S.projCoker`. -/
theorem fderiv_schurComplement_at_base_apply
    {D : Λ → X →L[𝕜] Y} {μ₀ : Λ} (S : Bifurcation.LyapunovSchmidtSplitting (D μ₀))
    (hD : DifferentiableAt 𝕜 D μ₀)
    {e : Λ → S.domCompl ≃L[𝕜] (D μ₀).range}
    (he_cont : ContinuousAt
      (fun μ ↦ ((e μ).symm : (D μ₀).range →L[𝕜] S.domCompl)) μ₀)
    (δμ : Λ) (v : (D μ₀).ker) :
    fderiv 𝕜 (fun μ ↦ schurComplement S.isTopCompl_codom (D μ₀).ker (D μ) (e μ))
        μ₀ δμ v = S.projCoker (fderiv 𝕜 D μ₀ δμ v.1) := by
  rw [(hasFDerivAt_schurComplement_at_base S hD he_cont).fderiv]; rfl

/-- Compatibility between the base-point Schur-complement derivative and `familyLinearization`:
under the canonical projection $Y / \mathrm{ran}\, D(\mu_0) \simeq S.\mathrm{codomCompl}$, the two
linearized maps coincide identically. -/
theorem quotientEquiv_familyLinearization_eq_fderiv_schurComplement
    {D : Λ → X →L[𝕜] Y} {μ₀ : Λ} (S : Bifurcation.LyapunovSchmidtSplitting (D μ₀))
    (hD : DifferentiableAt 𝕜 D μ₀)
    {e : Λ → S.domCompl ≃L[𝕜] (D μ₀).range}
    (he_cont : ContinuousAt
      (fun μ ↦ ((e μ).symm : (D μ₀).range →L[𝕜] S.domCompl)) μ₀)
    (δμ : Λ) (v : (D μ₀).ker) :
    (D μ₀).range.quotientEquivOfIsTopCompl S.codomCompl S.isTopCompl_codom.symm
        (familyLinearization D μ₀ δμ v) =
      fderiv 𝕜 (fun μ ↦ schurComplement S.isTopCompl_codom (D μ₀).ker (D μ) (e μ))
        μ₀ δμ v := by
  rw [fderiv_schurComplement_at_base_apply S hD he_cont, familyLinearization_apply, S.projCoker_def]
  exact Submodule.quotientEquivOfIsCompl_apply_mk S.isTopCompl_codom.isCompl.symm _

/-- **Kuranishi / Lyapunov–Schmidt Nonlinear Reduced-Map Derivative as Schur Complement**:
given topological splittings $X = K \oplus X'$ and $Y = C \oplus Y'$, a map
$F : \Lambda \times X \to Y$ differentiable at $z = (\mu, x_0 + k + \psi(\mu, k))$ where
$\psi : \Lambda \times K \to X'$ is differentiable at $(\mu, k)$ and satisfies the range equation
$P_{Y'} F(\mu', x_0 + k' + \psi(\mu', k')) = 0$ near $(\mu, k)$, assume the complementary spatial
block of $DF(z)$ equals $e : X' \simeq_L[\mathbb{K}] Y'$. Then the reduced map
$\Phi(\mu', k') = P_C F(\mu', x_0 + k' + \psi(\mu', k'))$ has Fréchet derivative at $(\mu, k)$
equal to the Schur-projected differential `schurLeftProj hY D_x e ∘ DF(z) ∘ (id_Λ, ι_K)`. -/
theorem hasFDerivAt_reducedMap_schurComplement
    {K X' : Submodule 𝕜 X} {C Y' : Submodule 𝕜 Y} (hY : C.IsTopCompl Y')
    {F : Λ × X → Y} {ψ : Λ × K → X'} {x₀ : X} {μ : Λ} {k : K}
    (hF : DifferentiableAt 𝕜 F (μ, x₀ + (k : X) + (ψ (μ, k) : X)))
    (hψ : DifferentiableAt 𝕜 ψ (μ, k))
    (hrange : ∀ᶠ p : Λ × K in 𝓝 (μ, k),
      Y'.projectionOntoL C hY.symm (F (p.1, x₀ + (p.2 : X) + (ψ p : X))) = 0)
    (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X',
      Y'.projectionOntoL C hY.symm
        (fderiv 𝕜 F (μ, x₀ + (k : X) + (ψ (μ, k) : X)) (0, (x' : X))) = e x') :
    HasFDerivAt
      (fun p : Λ × K ↦ C.projectionOntoL Y' hY (F (p.1, x₀ + (p.2 : X) + (ψ p : X))))
      ((schurLeftProj hY ((fderiv 𝕜 F (μ, x₀ + (k : X) + (ψ (μ, k) : X))).comp
          (inr 𝕜 Λ X)) e).comp
        ((fderiv 𝕜 F (μ, x₀ + (k : X) + (ψ (μ, k) : X))).comp
          ((ContinuousLinearMap.id 𝕜 Λ).prodMap K.subtypeL))) (μ, k) := by
  let z : Λ × X := (μ, x₀ + (k : X) + (ψ (μ, k) : X))
  let DF : Λ × X →L[𝕜] Y := fderiv 𝕜 F z
  let g : Λ × K → Λ × X := fun p ↦ (p.1, x₀ + (p.2 : X) + (ψ p : X))
  let Dg : Λ × K →L[𝕜] Λ × X :=
    (fst 𝕜 Λ K).prod
      (K.subtypeL.comp (snd 𝕜 Λ K) + X'.subtypeL.comp (fderiv 𝕜 ψ (μ, k)))
  have hg : HasFDerivAt g Dg (μ, k) :=
    hasFDerivAt_fst.prodMk
      (((K.subtypeL.hasFDerivAt.comp (μ, k) hasFDerivAt_snd).const_add x₀).add
        (X'.subtypeL.hasFDerivAt.comp (μ, k) hψ.hasFDerivAt))
  have hFg : HasFDerivAt (fun p ↦ F (g p)) (DF.comp Dg) (μ, k) := hF.hasFDerivAt.comp (μ, k) hg
  have hderiv_zero : (Y'.projectionOntoL C hY.symm).comp (DF.comp Dg) = 0 :=
    ((Y'.projectionOntoL C hY.symm).hasFDerivAt.comp (μ, k) hFg).unique
      ((hasFDerivAt_const (0 : Y') (μ, k)).congr_of_eventuallyEq hrange)
  have hDψ : ∀ dp : Λ × K,
      fderiv 𝕜 ψ (μ, k) dp =
        -e.symm (Y'.projectionOntoL C hY.symm (DF (dp.1, (dp.2 : X)))) := fun dp ↦ by
    have h0 := DFunLike.congr_fun hderiv_zero dp
    simp only [comp_apply, zero_apply, Dg, prod_apply, coe_fst', add_apply,
      Submodule.subtypeL_apply, coe_snd'] at h0
    have hsplit : (dp.1, (dp.2 : X) + (fderiv 𝕜 ψ (μ, k) dp : X)) =
        (dp.1, (dp.2 : X)) + (0, (fderiv 𝕜 ψ (μ, k) dp : X)) := by ext <;> simp
    rw [hsplit, map_add, map_add, he (fderiv 𝕜 ψ (μ, k) dp)] at h0
    rw [← e.symm_apply_apply (fderiv 𝕜 ψ (μ, k) dp), eq_neg_of_add_eq_zero_right h0, map_neg]
  have hΦ : HasFDerivAt (fun p ↦ C.projectionOntoL Y' hY (F (g p)))
      ((C.projectionOntoL Y' hY).comp (DF.comp Dg)) (μ, k) :=
    (C.projectionOntoL Y' hY).hasFDerivAt.comp (μ, k) hFg
  refine hΦ.congr_fderiv (ContinuousLinearMap.ext fun ⟨dμ, dk⟩ ↦ ?_)
  simp only [comp_apply, schurLeftProj_apply, coe_prodMap', Prod.map_apply, id_apply,
    Submodule.subtypeL_apply, Dg, prod_apply, coe_fst', add_apply, coe_snd', inr_apply]
  have hsplit : (dμ, (dk : X) + (fderiv 𝕜 ψ (μ, k) (dμ, dk) : X)) =
      (dμ, (dk : X)) + (0, (fderiv 𝕜 ψ (μ, k) (dμ, dk) : X)) := by ext <;> simp
  rw [hsplit, map_add, map_add, hDψ (dμ, dk), Submodule.coe_neg,
    show ((0 : Λ), -(e.symm (Y'.projectionOntoL C hY.symm (DF (dμ, (dk : X)))) : X)) =
      -(0, (e.symm (Y'.projectionOntoL C hY.symm (DF (dμ, (dk : X)))) : X)) by ext <;> simp,
    map_neg, map_neg, sub_eq_add_neg]

/-- **Spatial Derivative of the Kuranishi/Lyapunov–Schmidt Reduced Map equals Schur Complement**:
under the hypotheses of `hasFDerivAt_reducedMap_schurComplement`, the spatial $K$-derivative of
$\Phi(\mu, \cdot)$ at $k$ equals `schurComplement hY K (D_x F(z)) e` identically. -/
theorem fderiv_reducedMap_spatial_eq_schurComplement
    {K X' : Submodule 𝕜 X} {C Y' : Submodule 𝕜 Y} (hY : C.IsTopCompl Y')
    {F : Λ × X → Y} {ψ : Λ × K → X'} {x₀ : X} {μ : Λ} {k : K}
    (hF : DifferentiableAt 𝕜 F (μ, x₀ + (k : X) + (ψ (μ, k) : X)))
    (hψ : DifferentiableAt 𝕜 ψ (μ, k))
    (hrange : ∀ᶠ p : Λ × K in 𝓝 (μ, k),
      Y'.projectionOntoL C hY.symm (F (p.1, x₀ + (p.2 : X) + (ψ p : X))) = 0)
    (e : X' ≃L[𝕜] Y')
    (he : ∀ x' : X',
      Y'.projectionOntoL C hY.symm
        (fderiv 𝕜 F (μ, x₀ + (k : X) + (ψ (μ, k) : X)) (0, (x' : X))) = e x') :
    (fderiv 𝕜 (fun p : Λ × K ↦
        C.projectionOntoL Y' hY (F (p.1, x₀ + (p.2 : X) + (ψ p : X)))) (μ, k)).comp
        (inr 𝕜 Λ K) =
      schurComplement hY K
        ((fderiv 𝕜 F (μ, x₀ + (k : X) + (ψ (μ, k) : X))).comp (inr 𝕜 Λ X)) e := by
  rw [(hasFDerivAt_reducedMap_schurComplement hY hF hψ hrange e he).fderiv]
  ext dk
  simp [schurComplement_apply, schurLeftProj_apply]

omit [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] in
/-- **Equivariance of a Kuranishi / Lyapunov–Schmidt Reduced Map**: if linear automorphisms
$g_X \in \mathrm{GL}(X)$ and $g_Y \in \mathrm{GL}(Y)$ preserve the splitting $K, X', C, Y'$ and
fix $x_0$, and $F$ and $\psi$ are equivariant with respect to $(g_X, g_Y)$ (with trivial action on
$\Lambda$), then the reduced map $\Phi(\mu, k) = P_C F(\mu, x_0 + k + \psi(\mu, k))$ is
equivariant. -/
theorem reducedMap_equivariant
    {K X' : Submodule 𝕜 X} {C Y' : Submodule 𝕜 Y} (hY : C.IsTopCompl Y')
    {F : Λ × X → Y} {ψ : Λ × K → X'} {x₀ : X}
    (gX : X ≃L[𝕜] X) (gY : Y ≃L[𝕜] Y)
    (hK : ∀ k : K, gX k ∈ K) (hC : ∀ c : C, gY c ∈ C) (hY' : ∀ y' : Y', gY y' ∈ Y')
    (hx₀ : gX x₀ = x₀)
    (hFeq : ∀ (μ : Λ) (x : X), F (μ, gX x) = gY (F (μ, x)))
    (hψeq : ∀ (μ : Λ) (k : K), (ψ (μ, ⟨gX k, hK k⟩) : X) = gX (ψ (μ, k) : X))
    (μ : Λ) (k : K) :
    (C.projectionOntoL Y' hY (F (μ, x₀ + (gX k : X) + (ψ (μ, ⟨gX k, hK k⟩) : X))) : Y) =
      gY (C.projectionOntoL Y' hY (F (μ, x₀ + (k : X) + (ψ (μ, k) : X))) : Y) := by
  have harg : x₀ + (gX k : X) + (ψ (μ, ⟨gX k, hK k⟩) : X) =
      gX (x₀ + (k : X) + (ψ (μ, k) : X)) := by
    rw [hψeq, map_add, map_add, hx₀]
  rw [harg, hFeq]
  exact projectionOntoL_comp_equiv hY gY hC hY' _

end FamilyLinearization

end ContinuousLinearMap

/-! ### 3. Oriented Sphere Tangent-Bundle Cokernel Isomorphism -/

namespace Orientation

section SphereCokernel

open scoped Bundle

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [AddCommGroup W] [Module ℝ W] {m : ℕ} [Fact (Module.finrank ℝ V = m + 1)]

private lemma orientation_map_trans {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] [AddCommGroup M₃] [Module ℝ M₃]
    (e₁ : M₁ ≃ₗ[ℝ] M₂) (e₂ : M₂ ≃ₗ[ℝ] M₃)
    (x : Orientation ℝ M₁ (Fin m)) :
    Orientation.map (Fin m) (e₁.trans e₂) x =
      Orientation.map (Fin m) e₂ (Orientation.map (Fin m) e₁ x) := by
  induction x using Module.Ray.ind with | h g hg => rfl

/-- Canonical linear equivalence $(V / \mathbb{R} v) \simeq_{\mathbb{R}} (\mathbb{R} v)^\perp$
sending $[w]$ to the orthogonal projection of $w$ onto $(\mathbb{R} v)^\perp$. -/
noncomputable def quotientSpanEquivOrthogonal (v : V) :
    (V ⧸ (ℝ ∙ v)) ≃ₗ[ℝ] (ℝ ∙ v)ᗮ :=
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  (ℝ ∙ v).quotientEquivOrthogonal.toLinearEquiv

/-- Definitional unfolding of `Orientation.quotientSpanEquivOrthogonal` in $V$. -/
@[simp]
theorem coe_quotientSpanEquivOrthogonal_mk (v w : V) :
    have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
    (quotientSpanEquivOrthogonal (m := m) v (Submodule.Quotient.mk w) : V) =
      w - (ℝ ∙ v).starProjection w := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  simp only [quotientSpanEquivOrthogonal, Submodule.toLinearEquiv_quotientEquivOrthogonal,
    Submodule.quotientEquivOfIsCompl_apply_mk, Submodule.coe_projectionOnto_apply]
  exact (ℝ ∙ v).projection_eq_self_sub_projection (ℝ ∙ v).isCompl_orthogonal w

/-- Inverse evaluation of `Orientation.quotientSpanEquivOrthogonal`: $u \mapsto [u]$. -/
@[simp, grind =]
theorem quotientSpanEquivOrthogonal_symm_apply (v : V) (u : (ℝ ∙ v)ᗮ) :
    (quotientSpanEquivOrthogonal (m := m) v).symm u = Submodule.Quotient.mk (u : V) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  simp [quotientSpanEquivOrthogonal]

/-- Canonical orientation on $V / (\mathbb{R} v)$ induced by $o$ and $v \ne 0$: transferred from
`o.orthogonalSpanSingleton hv` via `quotientSpanEquivOrthogonal`. -/
noncomputable def quotientSpanOrientation (o : Orientation ℝ V (Fin (m + 1))) {v : V}
    (hv : v ≠ 0) : Orientation ℝ (V ⧸ (ℝ ∙ v)) (Fin m) :=
  Orientation.map (Fin m) (quotientSpanEquivOrthogonal (m := m) v).symm
    (o.orthogonalSpanSingleton hv)

/-- `quotientSpanEquivOrthogonal` carries `quotientSpanOrientation` to
`o.orthogonalSpanSingleton`. -/
@[simp]
theorem map_quotientSpanEquivOrthogonal (o : Orientation ℝ V (Fin (m + 1))) {v : V}
    (hv : v ≠ 0) :
    Orientation.map (Fin m) (quotientSpanEquivOrthogonal (m := m) v)
      (quotientSpanOrientation o hv) = o.orthogonalSpanSingleton (m := m) hv :=
  (Orientation.map (Fin m) (quotientSpanEquivOrthogonal (m := m) v)).apply_symm_apply _

/-- Reversing $o$ reverses `quotientSpanOrientation o hv`. -/
@[simp]
theorem quotientSpanOrientation_neg (o : Orientation ℝ V (Fin (m + 1))) {v : V} (hv : v ≠ 0) :
    quotientSpanOrientation (m := m) (-o) hv = -quotientSpanOrientation (m := m) o hv := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  have hneg : (-o).orthogonalSpanSingleton (m := m) hv =
      -o.orthogonalSpanSingleton (m := m) hv := by
    let b := Module.finBasisOfFinrankEq ℝ (ℝ ∙ v)ᗮ
      (Submodule.finrank_orthogonal_span_singleton (n := m) hv)
    have hcard : Fintype.card (Fin m) = Module.finrank ℝ (ℝ ∙ v)ᗮ := by
      rw [Fintype.card_fin, Submodule.finrank_orthogonal_span_singleton (n := m) hv]
    have hpos : b.orientation = (-o).orthogonalSpanSingleton (m := m) hv ↔
        b.orientation = -o.orthogonalSpanSingleton (m := m) hv := by
      rw [Orientation.orientation_eq_orthogonalSpanSingleton_iff,
        Orientation.volumeForm_neg_orientation, neg_apply, neg_pos,
        ← Orientation.ne_iff_eq_neg _ _ hcard, Ne,
        Orientation.orientation_eq_orthogonalSpanSingleton_iff, not_lt]
      exact ((o.volumeForm_apply_ne_zero_iff).2
        (LinearIndependent.finCons_orthogonal_span_singleton hv
          (b.linearIndependent.map' _ (Submodule.ker_subtype _)) fun i ↦ (b i).2)).le_iff_lt.symm
    rcases b.orientation.eq_or_eq_neg ((-o).orthogonalSpanSingleton (m := m) hv) hcard with h | h
    · exact h.symm.trans (hpos.mp h)
    · have hne : b.orientation ≠ (-o).orthogonalSpanSingleton (m := m) hv := fun h' ↦
        Module.Ray.ne_neg_self _ (h'.symm.trans h)
      have h1 := (Orientation.ne_iff_eq_neg _ _ hcard).mp (mt hpos.mpr hne)
      rw [neg_neg] at h1; rw [← h1, h, neg_neg]
  simp [quotientSpanOrientation, hneg]

/-- **Volume-form criterion for `quotientSpanOrientation`**: a basis $q_0, \dots, q_{m-1}$ of
$V / (\mathbb{R} v)$ is positively oriented for `quotientSpanOrientation o hv` iff for any lifts
$w_i \in V$ with $[w_i] = q_i$, $(v, w_0, \dots, w_{m-1})$ has positive `o.volumeForm`. -/
theorem orientation_eq_quotientSpanOrientation_iff (o : Orientation ℝ V (Fin (m + 1)))
    {v : V} (hv : v ≠ 0) (q : Module.Basis (Fin m) ℝ (V ⧸ (ℝ ∙ v)))
    (w : Fin m → V) (hw : ∀ i, Submodule.Quotient.mk (w i) = q i) :
    q.orientation = quotientSpanOrientation (m := m) o hv ↔
      0 < o.volumeForm (Fin.cons v w) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  let e := quotientSpanEquivOrthogonal (m := m) v
  have heq : q.orientation = quotientSpanOrientation (m := m) o hv ↔
      (q.map e).orientation = o.orthogonalSpanSingleton hv := by
    rw [Module.Basis.orientation_map, ← map_quotientSpanEquivOrthogonal o hv]
    exact (Orientation.map (Fin m) e).injective.eq_iff.symm
  rw [heq, Orientation.orientation_eq_orthogonalSpanSingleton_iff]
  have hvol : o.volumeForm (Fin.cons v fun i ↦ ((q.map e i : (ℝ ∙ v)ᗮ) : V)) =
      o.volumeForm (Fin.cons v w) := by
    have hdiff : ∀ i : Fin m, ∃ c : ℝ,
        w i = ((q.map e i : (ℝ ∙ v)ᗮ) : V) + c • v := by
      intro i
      have hmk : (Submodule.Quotient.mk (w i) : V ⧸ (ℝ ∙ v)) =
          Submodule.Quotient.mk ((q.map e i : (ℝ ∙ v)ᗮ) : V) := by
        rw [hw i, Module.Basis.map_apply, ← quotientSpanEquivOrthogonal_symm_apply (m := m) v,
          LinearEquiv.symm_apply_apply]
      rw [Submodule.Quotient.eq, Submodule.mem_span_singleton] at hmk
      obtain ⟨c, hc⟩ := hmk; exact ⟨c, eq_add_of_sub_eq' hc.symm⟩
    choose c hc using hdiff
    have hstep : ∀ (k : ℕ) (hk : k ≤ m),
        o.volumeForm (Fin.cons v fun i : Fin m ↦
          if i.1 < k then w i else ((q.map e i : (ℝ ∙ v)ᗮ) : V)) =
        o.volumeForm (Fin.cons v fun i : Fin m ↦ ((q.map e i : (ℝ ∙ v)ᗮ) : V)) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let j : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
        let g : Fin (m + 1) → V := Fin.cons v fun i : Fin m ↦
          if i.1 < k then w i else ((q.map e i : (ℝ ∙ v)ᗮ) : V)
        have hupd : (Fin.cons v fun i : Fin m ↦
            if i.1 < k + 1 then w i else ((q.map e i : (ℝ ∙ v)ᗮ) : V)) =
            Function.update g j.succ (g j.succ + c j • g 0) := by
          ext r; induction r using Fin.cases with
          | zero => rfl
          | succ i =>
            by_cases hij : i = j
            · subst hij
              have hnot : ¬ (j.1 < k) := Nat.lt_irrefl k
              have hlt1 : j.1 < k + 1 := Nat.lt_succ_self k
              simp only [Fin.cons_succ, Function.update_self, g, ite_eq_left hlt1,
                ite_eq_right hnot, Fin.cons_zero]
              exact hc j
            · have hlt : (i.1 < k + 1) ↔ (i.1 < k) := by
                have hne : i.1 ≠ k := fun h ↦ hij (Fin.ext h)
                omega
              have hne_succ : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
              simp only [Fin.cons_succ, Function.update_of_ne hne_succ, g, hlt]
        rw [hupd, o.volumeForm.map_update_add, o.volumeForm.map_update_smul,
          o.volumeForm.map_update_self g (Fin.succ_ne_zero j), smul_zero, add_zero,
          Function.update_eq_self]
        exact ih (Nat.le_of_succ_le hk)
    simpa [Fin.is_lt] using (hstep m le_rfl).symm
  rw [hvol]

/-- **Fiberwise Sphere Cokernel-to-Orthogonal-Complement Isomorphism**: for
$T : V \simeq_{\mathbb{R}} W$ and $v \in V$,
$(W / \mathbb{R} \cdot T v) \simeq_{\mathbb{R}} (\mathbb{R} v)^\perp$ via
$[w] \mapsto P_{(\mathbb{R} v)^\perp}(T^{-1} w)$. -/
noncomputable def sphereCokerEquivOrthogonal (T : V ≃ₗ[ℝ] W) (v : V) :
    (W ⧸ (ℝ ∙ T v)) ≃ₗ[ℝ] (ℝ ∙ v)ᗮ :=
  let hmap : (ℝ ∙ v).map T.toLinearMap = ℝ ∙ T v := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  ((Submodule.Quotient.equiv (ℝ ∙ v) (ℝ ∙ T v) T hmap).symm).trans
    (quotientSpanEquivOrthogonal (m := m) v)

/-- Forward evaluation of `sphereCokerEquivOrthogonal` in ambient coordinates of $V$. -/
@[simp]
theorem coe_sphereCokerEquivOrthogonal_mk (T : V ≃ₗ[ℝ] W) (v : V) (w : W) :
    have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
    (sphereCokerEquivOrthogonal (m := m) T v (Submodule.Quotient.mk w) : V) =
      T.symm w - (ℝ ∙ v).starProjection (T.symm w) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  simp [sphereCokerEquivOrthogonal]

/-- Inverse evaluation of `sphereCokerEquivOrthogonal`: $u \mapsto [T u]$. -/
@[simp, grind =]
theorem sphereCokerEquivOrthogonal_symm_apply (T : V ≃ₗ[ℝ] W) (v : V) (u : (ℝ ∙ v)ᗮ) :
    (sphereCokerEquivOrthogonal (m := m) T v).symm u = Submodule.Quotient.mk (T u) := by
  simp [sphereCokerEquivOrthogonal]

/-- **Unit-Sphere Cokernel-to-Tangent-Space Isomorphism**: for $u \in S^m \subset V$ and
$T : V \simeq_{\mathbb{R}} W$, $(W / \mathbb{R} \cdot T u) \simeq_{\mathbb{R}} T_u S^m$. -/
noncomputable def unitSphereCokerEquivTangentSpace (T : V ≃ₗ[ℝ] W) (u : sphere (0 : V) 1) :
    (W ⧸ (ℝ ∙ T (u : V))) ≃ₗ[ℝ] TangentSpace (𝓡 m) u :=
  (sphereCokerEquivOrthogonal (m := m) T (u : V)).trans
    (TauCeti.sphereTangentEquiv u).symm.toLinearEquiv

/-- Forward characterization of `unitSphereCokerEquivTangentSpace` in $V$. -/
@[simp]
theorem mfderiv_unitSphereCokerEquivTangentSpace_mk (T : V ≃ₗ[ℝ] W)
    (u : sphere (0 : V) 1) (w : W) :
    have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
    mfderiv (𝓡 m) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) u
        (unitSphereCokerEquivTangentSpace (m := m) T u (Submodule.Quotient.mk w)) =
      T.symm w - (ℝ ∙ (u : V)).starProjection (T.symm w) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  rw [unitSphereCokerEquivTangentSpace, LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← TauCeti.coe_sphereTangentEquiv_apply,
    LinearIsometryEquiv.apply_symm_apply, coe_sphereCokerEquivOrthogonal_mk]

/-- Inverse evaluation of `unitSphereCokerEquivTangentSpace`: $v \mapsto [T (d\iota_u(v))]$. -/
@[simp, grind =]
theorem unitSphereCokerEquivTangentSpace_symm_apply (T : V ≃ₗ[ℝ] W)
    (u : sphere (0 : V) 1) (v : TangentSpace (𝓡 m) u) :
    (unitSphereCokerEquivTangentSpace (m := m) T u).symm v =
      Submodule.Quotient.mk
        (T (mfderiv (𝓡 m) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) u v)) := by
  simp only [unitSphereCokerEquivTangentSpace, LinearEquiv.symm_trans_apply,
    LinearIsometryEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
    LinearIsometryEquiv.coe_toLinearEquiv, sphereCokerEquivOrthogonal_symm_apply,
    TauCeti.coe_sphereTangentEquiv_apply]

/-- `TauCeti.sphereTangentEquiv` identifies `o.sphereOrientation.orientationAt u` with
`o.orthogonalSpanSingleton`. -/
theorem map_sphereTangentEquiv_orientationAt (o : Orientation ℝ V (Fin (m + 1)))
    (u : sphere (0 : V) 1) :
    have hu : (u : V) ≠ 0 := ne_zero_of_mem_unit_sphere u
    Orientation.map (Fin m) (TauCeti.sphereTangentEquiv u).toLinearEquiv
      (o.sphereOrientation.orientationAt u) = o.orthogonalSpanSingleton (m := m) hu := by
  intro hu
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  let b := Module.finBasisOfFinrankEq ℝ (TangentSpace (𝓡 m) u)
    (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hcard : Fintype.card (Fin m) = Module.finrank ℝ (ℝ ∙ (u : V))ᗮ := by
    rw [Fintype.card_fin, Submodule.finrank_orthogonal_span_singleton (n := m) hu]
  have hiff : (b.map (TauCeti.sphereTangentEquiv u).toLinearEquiv).orientation =
      o.orthogonalSpanSingleton (m := m) hu ↔
      b.orientation = o.sphereOrientation.orientationAt u := by
    rw [Orientation.orientation_eq_orthogonalSpanSingleton_iff,
      Orientation.orientation_eq_orientationAt_sphereOrientation_iff]
    refine iff_of_eq (congrArg (0 < o.volumeForm ·) ?_)
    ext r; induction r using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Fin.cons_succ, Module.Basis.map_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        TauCeti.coe_sphereTangentEquiv_apply]
      exact (mvfderiv_apply_eq_mfderiv_apply _ u (b i)).symm
  have hcardT : Fintype.card (Fin m) = Module.finrank ℝ (TangentSpace (𝓡 m) u) :=
    (Fintype.card_fin m).trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  rcases b.orientation.eq_or_eq_neg (o.sphereOrientation.orientationAt u) hcardT with hb | hb
  · rw [← hb, ← Module.Basis.orientation_map]; exact hiff.mpr hb
  · have hne : b.orientation ≠ o.sphereOrientation.orientationAt u := fun h' ↦
      Module.Ray.ne_neg_self _ (h'.symm.trans hb)
    have hneg_rhs : (b.map (TauCeti.sphereTangentEquiv u).toLinearEquiv).orientation =
        -o.orthogonalSpanSingleton (m := m) hu :=
      (Orientation.ne_iff_eq_neg _ _ hcard).mp (mt hiff.mp hne)
    rw [Module.Basis.orientation_map, hb, Orientation.map_neg] at hneg_rhs
    exact neg_inj.mp hneg_rhs

/-- Canonical quotient orientation on $W / (\mathbb{R} \cdot T v)$ transferred from $V$
along $T$. -/
noncomputable def cokerSpanOrientation (o : Orientation ℝ V (Fin (m + 1))) (T : V ≃ₗ[ℝ] W)
    {v : V} (hv : v ≠ 0) : Orientation ℝ (W ⧸ (ℝ ∙ T v)) (Fin m) :=
  let hmap : (ℝ ∙ v).map T.toLinearMap = ℝ ∙ T v := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  Orientation.map (Fin m) (Submodule.Quotient.equiv (ℝ ∙ v) (ℝ ∙ T v) T hmap)
    (quotientSpanOrientation o hv)

/-- **Orientation Preservation of `unitSphereCokerEquivTangentSpace`**: for any oriented
$(m + 1)$-dimensional inner product space $(V, o)$, $T : V \simeq_{\mathbb{R}} W$, and
$u \in S^m \subset V$, `unitSphereCokerEquivTangentSpace T u` carries `cokerSpanOrientation o T hu`
to `o.sphereOrientation.orientationAt u`. -/
theorem map_unitSphereCokerEquivTangentSpace (o : Orientation ℝ V (Fin (m + 1)))
    (T : V ≃ₗ[ℝ] W) (u : sphere (0 : V) 1) :
    have hu : (u : V) ≠ 0 := ne_zero_of_mem_unit_sphere u
    Orientation.map (Fin m) (unitSphereCokerEquivTangentSpace (m := m) T u)
      (cokerSpanOrientation o T hu) = o.sphereOrientation.orientationAt u := by
  intro hu
  have h1 : Orientation.map (Fin m) (sphereCokerEquivOrthogonal (m := m) T (u : V))
      (cokerSpanOrientation o T hu) = o.orthogonalSpanSingleton (m := m) hu := by
    let hmap : (ℝ ∙ (u : V)).map T.toLinearMap = ℝ ∙ T (u : V) := by
      rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
    let qEq : (V ⧸ (ℝ ∙ (u : V))) ≃ₗ[ℝ] (W ⧸ (ℝ ∙ T (u : V))) :=
      Submodule.Quotient.equiv (ℝ ∙ (u : V)) (ℝ ∙ T (u : V)) T hmap
    have hcomp : sphereCokerEquivOrthogonal (m := m) T (u : V) =
        qEq.symm.trans (quotientSpanEquivOrthogonal (m := m) (u : V)) := rfl
    rw [hcomp, orientation_map_trans]
    have hstep : Orientation.map (Fin m) qEq.symm
        (Orientation.map (Fin m) qEq (quotientSpanOrientation o hu)) =
        quotientSpanOrientation o hu :=
      (Orientation.map (Fin m) qEq).symm_apply_apply _
    exact (congrArg (Orientation.map (Fin m) (quotientSpanEquivOrthogonal (m := m) (u : V)))
      hstep).trans (Orientation.map_quotientSpanEquivOrthogonal o hu)
  have h3 : Orientation.map (Fin m) (TauCeti.sphereTangentEquiv u).symm.toLinearEquiv
      (o.orthogonalSpanSingleton (m := m) hu) = o.sphereOrientation.orientationAt u := by
    rw [← map_sphereTangentEquiv_orientationAt o u]
    exact (Orientation.map (Fin m) (TauCeti.sphereTangentEquiv u).toLinearEquiv).symm_apply_apply _
  rw [unitSphereCokerEquivTangentSpace, orientation_map_trans, h1, h3]

/-- **Orientation-Reversing Counterpart**: `unitSphereCokerEquivTangentSpace T u` sends
`cokerSpanOrientation (-o) T hu` to `-o.sphereOrientation.orientationAt u`. -/
theorem map_unitSphereCokerEquivTangentSpace_neg (o : Orientation ℝ V (Fin (m + 1)))
    (T : V ≃ₗ[ℝ] W) (u : sphere (0 : V) 1) :
    have hu : (u : V) ≠ 0 := ne_zero_of_mem_unit_sphere u
    Orientation.map (Fin m) (unitSphereCokerEquivTangentSpace (m := m) T u)
      (cokerSpanOrientation (-o) T hu) = -o.sphereOrientation.orientationAt u := by
  intro hu
  rw [map_unitSphereCokerEquivTangentSpace (-o) T u, Orientation.sphereOrientation_neg,
    TauCeti.Manifold.Orientation.orientationAt_neg]

/-- **Small-Perturbation Straight-Line Homotopy Nonvanishing on Spheres**:
given $T : V \simeq_L[\mathbb{R}] W'$ and $L : V \to W'$ satisfying
$\|T^{-1}\| \cdot \|L(v) - T(v)\| < \|v\|$ at the ambient point $v$, the straight-line homotopy
$H(s, v) = (1 - s) T(v) + s L(v)$ is nonzero for every $s \in [0, 1]$ (in particular $v \ne 0$). -/
theorem spherePerturbationHomotopy_ne_zero {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (T : V ≃L[ℝ] W') (L : V → W') {v : V}
    (hpert : ‖(T.symm : W' →L[ℝ] V)‖ * ‖L v - T v‖ < ‖v‖)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) • T v + s • L v ≠ 0 := by
  intro hzero
  have hrew : T v + s • (L v - T v) = 0 := by
    calc T v + s • (L v - T v)
        = (1 - s) • T v + s • L v := by rw [smul_sub, sub_smul, one_smul]; abel
      _ = 0 := hzero
  have hv_norm : ‖v‖ ≤ ‖(T.symm : W' →L[ℝ] V)‖ * ‖T v‖ := by
    have hle := (T.symm : W' →L[ℝ] V).le_opNorm (T v)
    rwa [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply] at hle
  have h1 : ‖T v‖ ≤ ‖L v - T v‖ := by
    calc ‖T v‖ = ‖-(s • (L v - T v))‖ := congrArg norm (eq_neg_of_add_eq_zero_left hrew)
      _ = s * ‖L v - T v‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hs0]
      _ ≤ ‖L v - T v‖ := mul_le_of_le_one_left (norm_nonneg _) hs1
  exact not_lt_of_ge (hv_norm.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))) hpert

end SphereCokernel

end Orientation

namespace ContinuousLinearMap

section SchurSphereBridge

open scoped Bundle

variable {X Y V : Type*}
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ} [Fact (Module.finrank ℝ V = m + 1)]
  {K X' : Submodule ℝ X} {C Y' : Submodule ℝ Y}

/-- **Banach-to-Sphere-Tangent Cokernel Isomorphism via Schur Reduction**:
if $D : X \to_L[\mathbb{R}] Y$ admits a Schur reduction onto $K \to_L C$ whose Schur complement has
range $\mathbb{R} \cdot T(u)$ for $T : V \simeq_{\mathbb{R}} C$ and $u \in S^m \subset V$, then
`schurCokerEquiv` composed with `unitSphereCokerEquivTangentSpace` canonically identifies
$Y / \mathrm{ran}\, D$ with `TangentSpace (𝓡 m) u`. -/
noncomputable def schurCokerEquivTangentSpaceOfRangeEqSpan
    (hX : K.IsTopCompl X') (hY : C.IsTopCompl Y')
    (D : X →L[ℝ] Y) (e : X' ≃L[ℝ] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x')
    (T : V ≃ₗ[ℝ] C) (u : sphere (0 : V) 1)
    (hrange : LinearMap.range ((schurComplement hY K D e : K →L[ℝ] C) : K →ₗ[ℝ] C) =
      ℝ ∙ T (u : V)) :
    (Y ⧸ LinearMap.range (D : X →ₗ[ℝ] Y)) ≃ₗ[ℝ] TangentSpace (𝓡 m) u :=
  ((schurCokerEquiv hX hY D e he).trans (Submodule.quotEquivOfEq _ _ hrange)).trans
    (Orientation.unitSphereCokerEquivTangentSpace (m := m) T u)

/-- Forward characterization of `schurCokerEquivTangentSpaceOfRangeEqSpan` in $V$. -/
@[simp]
theorem mfderiv_schurCokerEquivTangentSpaceOfRangeEqSpan_mk
    (hX : K.IsTopCompl X') (hY : C.IsTopCompl Y')
    (D : X →L[ℝ] Y) (e : X' ≃L[ℝ] Y')
    (he : ∀ x' : X', Y'.projectionOntoL C hY.symm (D x') = e x')
    (T : V ≃ₗ[ℝ] C) (u : sphere (0 : V) 1)
    (hrange : LinearMap.range ((schurComplement hY K D e : K →L[ℝ] C) : K →ₗ[ℝ] C) =
      ℝ ∙ T (u : V)) (y : Y) :
    have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
    mfderiv (𝓡 m) 𝓘(ℝ, V) ((↑) : sphere (0 : V) 1 → V) u
        (schurCokerEquivTangentSpaceOfRangeEqSpan (m := m) hX hY D e he T u hrange
          (Submodule.Quotient.mk y)) =
      T.symm (schurLeftProj hY D e y) -
        (ℝ ∙ (u : V)).starProjection (T.symm (schurLeftProj hY D e y)) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ m
  rw [schurCokerEquivTangentSpaceOfRangeEqSpan, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, schurCokerEquiv_mk, Submodule.quotEquivOfEq_mk,
    Orientation.mfderiv_unitSphereCokerEquivTangentSpace_mk]

end SchurSphereBridge

/-! ### 4. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

/-- Standard coordinate line $\mathbb{R} e_0 \subseteq \mathbb{R}^2$. -/
noncomputable def witnessAxis0 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}

/-- Standard coordinate line $\mathbb{R} e_1 \subseteq \mathbb{R}^2$. -/
noncomputable def witnessAxis1 : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}

lemma witnessAxis_isTopCompl : witnessAxis0.IsTopCompl witnessAxis1 := by
  have hcompl : IsCompl witnessAxis0 witnessAxis1 := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro x hx0 hx1
      rw [witnessAxis0, Submodule.mem_span_singleton] at hx0
      rw [witnessAxis1, Submodule.mem_span_singleton] at hx1
      obtain ⟨a, rfl⟩ := hx0; obtain ⟨b, hb⟩ := hx1
      suffices ha : a = 0 by rw [ha, zero_smul]
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : x = (x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      rw [hx]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  exact hcompl.isTopCompl_of_isClosed (Submodule.isClosed_of_finiteDimensional _)
    (Submodule.isClosed_of_finiteDimensional _)

/-- Explicit coupled $2 \times 2$ block operator $D(x_0, x_1) = (a x_0 + x_1, x_0 + x_1)$ on
`EuclideanSpace ℝ (Fin 2)`, with Schur complement $(a - 1)\,\mathrm{id}$ on $\mathbb{R} e_0$. -/
noncomputable def witnessBlockOp (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦
        (a * x 0 + x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (x 0 + x 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma witnessProj0_eq (r s : ℝ) :
    (witnessAxis0.projectionOntoL witnessAxis1 witnessAxis_isTopCompl
      (r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) =
      r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  rw [map_add, Submodule.projectionOntoL_apply_left witnessAxis_isTopCompl
      ⟨_, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩,
    Submodule.projectionOntoL_apply_right witnessAxis_isTopCompl
      ⟨_, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩]; simp

private lemma witnessProj1_eq (r s : ℝ) :
    (witnessAxis1.projectionOntoL witnessAxis0 witnessAxis_isTopCompl.symm
      (r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) : EuclideanSpace ℝ (Fin 2)) =
      s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rw [map_add, Submodule.projectionOntoL_apply_right witnessAxis_isTopCompl.symm
      ⟨_, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩,
    Submodule.projectionOntoL_apply_left witnessAxis_isTopCompl.symm
      ⟨_, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩]; simp

private lemma witnessBlockOp_block_eq (a : ℝ) (x' : witnessAxis1) :
    witnessAxis1.projectionOntoL witnessAxis0 witnessAxis_isTopCompl.symm
      (witnessBlockOp a x') = x' := by
  obtain ⟨v, hv⟩ := x'
  rw [witnessAxis1, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv; apply Subtype.ext
  have hD : witnessBlockOp a (c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [witnessBlockOp]
  rw [hD]; exact witnessProj1_eq c c

private lemma witnessBlockOp_schurComplement_eq (a : ℝ) (k : witnessAxis0) :
    schurComplement witnessAxis_isTopCompl witnessAxis0 (witnessBlockOp a)
      (ContinuousLinearEquiv.refl ℝ witnessAxis1) k = (a - 1) • k := by
  obtain ⟨v, hv⟩ := k
  rw [witnessAxis0, Submodule.mem_span_singleton] at hv
  obtain ⟨c, rfl⟩ := hv; apply Subtype.ext
  have hD0 : witnessBlockOp a (c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
      (a * c) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [witnessBlockOp]; ring
  have hD1 : witnessBlockOp a (c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [witnessBlockOp]
  simp only [schurComplement_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, Submodule.coe_sub, SetLike.val_smul, hD0, witnessProj0_eq]
  have h2 : witnessAxis1.projectionOntoL witnessAxis0 witnessAxis_isTopCompl.symm
      ((a * c) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      ⟨c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
        Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩ :=
    Subtype.ext (witnessProj1_eq (a * c) c)
  rw [h2, hD1, witnessProj0_eq]
  ext i; fin_cases i <;> simp; ring

/-- **Positive `[Nontrivial]` witness (invertible Schur complement)**: for $a = 3$, the coupled
block operator $D(x_0, x_1) = (3 x_0 + x_1, x_0 + x_1)$ on `EuclideanSpace ℝ (Fin 2)` has
Schur complement $S(D)(c e_0) = 2 c e_0$, which is bijective and Fredholm of index $0$. -/
theorem witness_schurComplement_invertible :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      D.IsFredholm ∧ D.IsInvertible ∧ D.index = 0 ∧
        (schurComplement witnessAxis_isTopCompl witnessAxis0 D
          (ContinuousLinearEquiv.refl ℝ witnessAxis1)).IsInvertible := by
  have hS_bij : Function.Bijective
      (schurComplement witnessAxis_isTopCompl witnessAxis0 (witnessBlockOp 3)
        (ContinuousLinearEquiv.refl ℝ witnessAxis1)) := by
    refine ⟨fun k₁ k₂ h ↦ ?_, fun k ↦ ⟨((3 - 1 : ℝ)⁻¹) • k, ?_⟩⟩
    · rw [witnessBlockOp_schurComplement_eq, witnessBlockOp_schurComplement_eq] at h
      exact smul_right_injective _ (by norm_num : (3 - 1 : ℝ) ≠ 0) h
    · rw [witnessBlockOp_schurComplement_eq, smul_smul]; norm_num
  have hS_inv : (schurComplement witnessAxis_isTopCompl witnessAxis0 (witnessBlockOp 3)
      (ContinuousLinearEquiv.refl ℝ witnessAxis1)).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hS_bij.1)
      (LinearMap.range_eq_top.mpr hS_bij.2), rfl⟩
  refine ⟨witnessBlockOp 3, ?_, ?_, ?_, hS_inv⟩
  · exact (isFredholm_iff_isFredholm_schurComplement witnessAxis_isTopCompl
      witnessAxis_isTopCompl (witnessBlockOp 3)
      (ContinuousLinearEquiv.refl ℝ witnessAxis1) (witnessBlockOp_block_eq 3)).mpr
      (isFredholm_of_finiteDimensional _)
  · exact (isInvertible_iff_isInvertible_schurComplement witnessAxis_isTopCompl
      witnessAxis_isTopCompl (witnessBlockOp 3)
      (ContinuousLinearEquiv.refl ℝ witnessAxis1) (witnessBlockOp_block_eq 3)).mpr hS_inv
  · rw [index_eq_index_schurComplement witnessAxis_isTopCompl witnessAxis_isTopCompl
      (witnessBlockOp 3) (ContinuousLinearEquiv.refl ℝ witnessAxis1) (witnessBlockOp_block_eq 3)]
    exact index_eq_zero_of_bijective _ hS_bij

/-- **Negative `[Nontrivial]` witness (singular Schur complement)**: for $a = 1$, the coupled
operator $D(x_0, x_1) = (x_0 + x_1, x_0 + x_1)$ on `EuclideanSpace ℝ (Fin 2)` has invertible
$e_1 \to e_1$ block yet zero Schur complement, so $D$ is neither injective nor invertible. -/
theorem witness_schurComplement_singular :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      schurComplement witnessAxis_isTopCompl witnessAxis0 D
          (ContinuousLinearEquiv.refl ℝ witnessAxis1) = 0 ∧
        ¬ Function.Injective D ∧ ¬ D.IsInvertible := by
  have hzero : schurComplement witnessAxis_isTopCompl witnessAxis0 (witnessBlockOp 1)
      (ContinuousLinearEquiv.refl ℝ witnessAxis1) = 0 := by
    ext k; rw [witnessBlockOp_schurComplement_eq, sub_self, zero_smul]; rfl
  refine ⟨witnessBlockOp 1, hzero, ?_, ?_⟩
  · rw [injective_iff_injective_schurComplement witnessAxis_isTopCompl witnessAxis_isTopCompl
      (witnessBlockOp 1) (ContinuousLinearEquiv.refl ℝ witnessAxis1)
      (witnessBlockOp_block_eq 1), hzero]
    intro hinj
    have h0 : (0 : witnessAxis0 →L[ℝ] witnessAxis0)
        ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), Submodule.subset_span rfl⟩ =
      (0 : witnessAxis0 →L[ℝ] witnessAxis0) 0 := rfl
    have heq := congrArg (fun x : witnessAxis0 ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) (hinj h0)
    simp at heq
  · intro ⟨e, he⟩
    have hinj : Function.Injective (witnessBlockOp 1) := by rw [← he]; exact e.injective
    have hker : witnessBlockOp 1
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        witnessBlockOp 1 0 := by ext i; fin_cases i <;> simp [witnessBlockOp]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hinj hker)
    simp at h0

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
/-- **Oriented Sphere Cokernel Witness on $S^2 \subset \mathbb{R}^3$**: at $e_0 \in S^2$,
the canonical cokernel-to-tangent isomorphism for $T = \mathrm{id}$ preserves the standard
orientation of $S^2$, while reversing the ambient orientation reverses it. -/
theorem witness_sphereCoker_S2 :
    let o : Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
    let u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩
    have hu : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := ne_zero_of_mem_unit_sphere u
    Orientation.map (Fin 2)
        (Orientation.unitSphereCokerEquivTangentSpace (m := 2)
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) u)
        (Orientation.cokerSpanOrientation o
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) hu) =
      o.sphereOrientation.orientationAt u ∧
    Orientation.map (Fin 2)
        (Orientation.unitSphereCokerEquivTangentSpace (m := 2)
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) u)
        (Orientation.cokerSpanOrientation (-o)
          (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) hu) =
      -o.sphereOrientation.orientationAt u := by
  intro hu
  exact ⟨Orientation.map_unitSphereCokerEquivTangentSpace _ _ _,
    Orientation.map_unitSphereCokerEquivTangentSpace_neg _ _ _⟩

end Witnesses

end ContinuousLinearMap
