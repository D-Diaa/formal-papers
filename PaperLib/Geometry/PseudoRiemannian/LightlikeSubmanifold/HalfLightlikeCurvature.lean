/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.Geometry.PseudoRiemannian.LightlikeSubmanifold.HalfLightlikeGauss

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Gauss–Codazzi and Weingarten Curvature Equations on Half-Lightlike Submanifolds

This module establishes the pointwise and vector-field Gauss–Codazzi and Weingarten curvature
equations on smooth codimension-`2` **half-lightlike submanifolds** $\iota : M \to (N,
\overline{g})$ for an arbitrary $C^\infty$ ambient linear connection $\overline{\nabla}$ on $TN$
(allowing nonzero torsion and non-metricity) under standard Lean axioms.

## Main results

- `Manifold.HalfLightlikeSubmanifold.curvatureTensor_mfderiv_eq`: full decomposition of
  $\overline{R}_{\iota(x)}(d\iota_x u, d\iota_x v)(d\iota_x w)$ along
  $d\iota(TM) \oplus \mathbb{R} N \oplus \mathbb{R} W$.
- `Manifold.HalfLightlikeSubmanifold.ambientTanProj_curvatureTensor_eq`,
  `Manifold.HalfLightlikeSubmanifold.curvatureTensor_inducedConn_eq`: tangential Gauss equation.
- `Manifold.HalfLightlikeSubmanifold.apply_curvatureTensor_mfderiv_radSec_eq` and
  `screenTransSign_mul_apply_curvatureTensor_mfderiv_screenTransSec_eq` (in
  `Manifold.HalfLightlikeSubmanifold`): null and screen-transversal Codazzi equations with torsion.
- `Manifold.HalfLightlikeSubmanifold.covDeriv_shapeN_comm_eq`,
  `Manifold.HalfLightlikeSubmanifold.ambientTanProj_curvatureTensor_nullTransSec_eq`: Weingarten
  curvature equations for `shapeN` ($A_N$).
- `Manifold.HalfLightlikeSubmanifold.covDeriv_shapeW_comm_eq`,
  `Manifold.HalfLightlikeSubmanifold.ambientTanProj_curvatureTensor_screenTransSec_eq`: Weingarten
  curvature equations for `shapeW` ($A_W$).

## References

- K. L. Duggal and A. Bejancu, *Lightlike Submanifolds of Semi-Riemannian Manifolds and
  Applications*, Mathematics and Its Applications, Vol. 364, Springer, 1996.
  DOI: `10.1007/978-94-017-2089-2`.
- K. L. Duggal and B. Şahin, *Differential Geometry of Lightlike Submanifolds*, Frontiers in
  Mathematics, Birkhäuser, 2010. DOI: `10.1007/978-3-0346-0251-8`.
- K. L. Duggal and D. H. Jin, *Totally umbilical lightlike submanifolds*, Kodai Math. J. 26
  (2003), 49–68. DOI: `10.2996/kmj/1050496648`.
- K. L. Duggal and B. Şahin, *Screen conformal half-lightlike submanifolds*, Int. J. Math. Math.
  Sci. (2004), 3737–3753. DOI: `10.1155/s0161171204403342`.
- K. L. Duggal and B. Şahin, *Lightlike Submanifolds of Indefinite Sasakian Manifolds*, Int. J.
  Math. Math. Sci. (2007), Art. ID 57585. DOI: `10.1155/2007/57585`.

## Tags

half-lightlike submanifold, Gauss equation, Codazzi equation, Weingarten equation, curvature tensor
-/

public section

open Bundle CovariantDerivative FiberBundle Function Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Manifold

namespace HalfLightlikeSubmanifold

section CurvatureEquations
variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
  {F HN : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ F HN} {N : Type*} [TopologicalSpace N]
  [ChartedSpace HN N] [T2Space N] [IsManifold J ∞ N]
  {gAmb : ContMDiffNondegenerateMetric (I := J) (M := N)}
  (H : HalfLightlikeSubmanifold I M J N gAmb)
  (covAmb : CovariantDerivative J F (fun y : N ↦ TangentSpace J y))
  [ContMDiffCovariantDerivative covAmb ∞]

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [T2Space N] in
private lemma contMDiff_bilin_pair
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk'
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) x (B x)))
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ B x (Y x) (Z x)) := fun x ↦ by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  simpa [Trivial.fiberBundle_trivializationAt'] using (contMDiffAt_totalSpace_iff.mp
    ((hB.clm_bundle_apply hY).clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) hZ x)).2

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [T2Space N] in
private lemma mdiffAt_bilin_pair
    {B : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk'
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) x (B x)))
    {x : M} {σ τ : Π y : M, TangentSpace I y}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ B y (σ y) (τ y)) x := by
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have h2 := ((hB.mdifferentiable (by simp) x).clm_bundle_apply hσ).clm_bundle_apply
    (F₂ := ℝ) (E₂ := Trivial M ℝ) hτ
  simpa [Trivial.fiberBundle_trivializationAt'] using
    (mdifferentiableAt_section (IB := I) (F := ℝ) (E := Trivial M ℝ)
      (fun y ↦ B y (σ y) (τ y))).mp h2

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F] [T2Space N] in
private lemma contMDiff_oneForm_pair
    {θ : Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hθ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (θ x)))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ θ x (Y x)) := fun x ↦ by
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  simpa [Trivial.fiberBundle_trivializationAt'] using
    (contMDiffAt_totalSpace_iff.mp (hθ.clm_bundle_apply (F₂ := ℝ) (E₂ := Trivial M ℝ) hY x)).2

omit [FiniteDimensional ℝ E] [T2Space M] [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] in
private lemma pullbackConn_comb3_apply {x : M}
    {s₁ sN sW : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y}
    {fN fW : M → ℝ} (hfN : MDiffAt fN x) (hfW : MDiffAt fW x)
    (hs₁ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s₁ y)) x)
    (hsN : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (sN y)) x)
    (hsW : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (sW y)) x)
    (u : TangentSpace I x) :
    id (α := TangentSpace J (H.imm x))
        (H.pullbackConn covAmb ((s₁ + fN • sN) + fW • sW) x u) =
      id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb s₁ x u) +
        (fN x • id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb sN x u) +
          mvfderiv I fN x u • id (α := TangentSpace J (H.imm x)) (sN x)) +
        (fW x • id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb sW x u) +
          mvfderiv I fW x u • id (α := TangentSpace J (H.imm x)) (sW x)) := by
  have hcov := (H.pullbackConn covAmb).isCovariantDerivativeOnUniv
  have hs2 := hfN.smul_section hsN
  have hs3 := hfW.smul_section hsW
  have h1 : id (α := TangentSpace J (H.imm x))
      (H.pullbackConn covAmb ((s₁ + fN • sN) + fW • sW) x u) =
      id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb (s₁ + fN • sN) x u) +
        id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb (fW • sW) x u) :=
    congrArg (fun L ↦ (L u : TangentSpace J (H.imm x)))
      (hcov.add (mdifferentiableAt_add_section hs₁ hs2) hs3)
  have h2 : id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb (s₁ + fN • sN) x u) =
      id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb s₁ x u) +
        id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb (fN • sN) x u) :=
    congrArg (fun L ↦ (L u : TangentSpace J (H.imm x))) (hcov.add hs₁ hs2)
  have h3 : id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb (fN • sN) x u) =
      fN x • id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb sN x u) +
        mvfderiv I fN x u • id (α := TangentSpace J (H.imm x)) (sN x) :=
    congrArg (fun L ↦ (L u : TangentSpace J (H.imm x))) (hcov.leibniz hsN hfN)
  have h4 : id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb (fW • sW) x u) =
      fW x • id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb sW x u) +
        mvfderiv I fW x u • id (α := TangentSpace J (H.imm x)) (sW x) :=
    congrArg (fun L ↦ (L u : TangentSpace J (H.imm x))) (hcov.leibniz hsW hfW)
  rw [h1, h2, h3, h4]

private lemma pullbackConn_second_gauss_apply {X Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    H.pullbackConn covAmb
        (fun y ↦ H.pullbackConn covAmb (fun z ↦ mfderiv I J H.imm z (Z z)) y (Y y)) x (X x) =
      mfderiv I J H.imm x
          (H.inducedConn covAmb (fun y ↦ H.inducedConn covAmb Z y (Y y)) x (X x) -
            H.secondFFB covAmb x (Y x) (Z x) • H.shapeN covAmb x (X x) -
            H.secondFFD covAmb x (Y x) (Z x) • H.shapeW covAmb x (X x)) +
        (H.secondFFB covAmb x (X x) (H.inducedConn covAmb Z x (Y x)) +
          mvfderiv I (fun y ↦ H.secondFFB covAmb y (Y y) (Z y)) x (X x) +
          H.formTau covAmb x (X x) * H.secondFFB covAmb x (Y x) (Z x) +
          H.formPhi covAmb x (X x) * H.secondFFD covAmb x (Y x) (Z x)) • H.nullTransSec x +
        (H.secondFFD covAmb x (X x) (H.inducedConn covAmb Z x (Y x)) +
          mvfderiv I (fun y ↦ H.secondFFD covAmb y (Y y) (Z y)) x (X x) +
          H.formRho covAmb x (X x) * H.secondFFB covAmb x (Y x) (Z x) +
          H.formScreenTransSelf covAmb x (X x) * H.secondFFD covAmb x (Y x) (Z x)) •
          H.screenTransSec x := by
  -- Step 1: expand the inner pullback derivative using the Gauss formula.
  let s₁ : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (H.inducedConn covAmb Z y (Y y))
  let nPull : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y := H.nullTransSec
  let wPull : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y := H.screenTransSec
  have hYZ := (H.inducedConn covAmb).contMDiff_apply hY hZ
  have hfun : (fun y : M ↦ (H.pullbackConn covAmb (fun z ↦ mfderiv I J H.imm z (Z z)) y (Y y) :
      ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) =
      (s₁ + (fun y ↦ H.secondFFB covAmb y (Y y) (Z y)) • nPull) +
        (fun y ↦ H.secondFFD covAmb y (Y y) (Z y)) • wPull :=
    funext fun y ↦ H.gauss_eq covAmb (hZ.mdifferentiable (by simp) y) (Y y)
  -- Step 2: differentiate the three-term decomposition along `X x`.
  have hpb := H.pullbackConn_comb3_apply covAmb (s₁ := s₁)
    ((contMDiff_bilin_pair (H.contMDiff_secondFFB covAmb) hY hZ).mdifferentiable (by simp) x)
    ((contMDiff_bilin_pair (H.contMDiff_secondFFD covAmb) hY hZ).mdifferentiable (by simp) x)
    ((H.contMDiff_mfderiv_section hYZ).mdifferentiable (by simp) x)
    (H.contMDiff_nullTransSec.mdifferentiable (by simp) x)
    (H.contMDiff_screenTransSec.mdifferentiable (by simp) x) (X x)
  rw [← hfun] at hpb
  dsimp only [id_eq, s₁, nPull, wPull] at hpb
  -- Step 3: apply Gauss and Weingarten equations to the outer derivatives.
  refine hpb.trans ?_
  rw [H.gauss_eq covAmb (hYZ.mdifferentiable (by simp) x) (X x),
    H.weingarten_nullTransSec_eq covAmb x (X x),
    H.weingarten_screenTransSec_eq_general covAmb x (X x)]
  dsimp only [id_eq]
  simp only [map_sub, map_smul, smul_add, smul_neg, add_smul, smul_smul,
    mul_comm (H.formTau _ _ _), mul_comm (H.formPhi _ _ _),
    mul_comm (H.formRho _ _ _), mul_comm (H.formScreenTransSelf _ _ _)]; abel

/-- **Full Gauss–Codazzi ambient curvature decomposition** on a smooth half-lightlike submanifold:
decomposes $\overline{R}_{\iota(x)}(d\iota_x u, d\iota_x v)(d\iota_x w)$ into its tangential part
in $d\iota_x(T_x M)$ and its scalar Codazzi components along $N_x$ and $W_x$. -/
theorem curvatureTensor_mfderiv_eq (x : M) (u v w : TangentSpace I x) :
    covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
        (mfderiv I J H.imm x w) =
      mfderiv I J H.imm x
          ((H.inducedConn covAmb).curvatureTensor x u v w +
            H.secondFFB covAmb x u w • H.shapeN covAmb x v -
            H.secondFFB covAmb x v w • H.shapeN covAmb x u +
            H.secondFFD covAmb x u w • H.shapeW covAmb x v -
            H.secondFFD covAmb x v w • H.shapeW covAmb x u) +
        ((H.inducedConn covAmb).derivBilinearTensor (H.secondFFB covAmb) x v w u -
          (H.inducedConn covAmb).derivBilinearTensor (H.secondFFB covAmb) x u w v +
          H.secondFFB covAmb x ((H.inducedConn covAmb).torsion x u v) w +
          H.formTau covAmb x u * H.secondFFB covAmb x v w -
          (H.formTau covAmb x v) * (H.secondFFB covAmb x u w) +
          H.formPhi covAmb x u * H.secondFFD covAmb x v w -
          (H.formPhi covAmb x v) * (H.secondFFD covAmb x u w)) • H.nullTransSec x +
        ((H.inducedConn covAmb).derivBilinearTensor (H.secondFFD covAmb) x v w u -
          (H.inducedConn covAmb).derivBilinearTensor (H.secondFFD covAmb) x u w v +
          H.secondFFD covAmb x ((H.inducedConn covAmb).torsion x u v) w +
          H.formRho covAmb x u * H.secondFFB covAmb x v w -
          (H.formRho covAmb x v) * (H.secondFFB covAmb x u w) +
          H.formScreenTransSelf covAmb x u * H.secondFFD covAmb x v w -
          (H.formScreenTransSelf covAmb x v) * (H.secondFFD covAmb x u w)) •
          H.screenTransSec x := by
  -- Step 1: extend `u, v, w` to global smooth vector fields `X, Y, Z`.
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hBdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ H.secondFFB covAmb y (σ y) (τ y)) x :=
    fun _ _ ↦ mdiffAt_bilin_pair (H.contMDiff_secondFFB covAmb)
  have hDdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ H.secondFFD covAmb y (σ y) (τ y)) x :=
    fun _ _ ↦ mdiffAt_bilin_pair (H.contMDiff_secondFFD covAmb)
  have hXd := hX.mdifferentiable (by simp) x
  have hYd := hY.mdifferentiable (by simp) x
  have hZd := hZ.mdifferentiable (by simp) x
  -- Step 2: rewrite ambient curvature via pullback connection curvature naturality.
  let sZ : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ mfderiv I J H.imm y (Z y)
  have hsZ := H.contMDiff_mfderiv_section hZ
  have hcurv : ((H.pullbackConn covAmb).curvatureTensor x (X x) (Y x) (sZ x) :
        TangentSpace J (H.imm x)) =
      id (α := TangentSpace J (H.imm x))
        (H.pullbackConn covAmb (fun y ↦ H.pullbackConn covAmb sZ y (Y y)) x (X x)) -
      id (α := TangentSpace J (H.imm x))
        (H.pullbackConn covAmb (fun y ↦ H.pullbackConn covAmb sZ y (X y)) x (Y x)) -
      id (α := TangentSpace J (H.imm x))
        (H.pullbackConn covAmb sZ x (mlieBracket I X Y x)) :=
    ((H.pullbackConn covAmb).curvatureTensor_apply x hX hY hsZ).trans
      ((H.pullbackConn covAmb).curvatureOperator_apply X Y sZ x)
  rw [← H.curvatureTensor_pullbackConn_apply covAmb x (X x) (Y x) (sZ x), hcurv]
  change id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb
      (fun y ↦ H.pullbackConn covAmb (fun z ↦ mfderiv I J H.imm z (Z z)) y (Y y)) x (X x)) -
    id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb
      (fun y ↦ H.pullbackConn covAmb (fun z ↦ mfderiv I J H.imm z (Z z)) y (X y)) x (Y x)) -
    id (α := TangentSpace J (H.imm x))
      (H.pullbackConn covAmb (fun z ↦ mfderiv I J H.imm z (Z z)) x (mlieBracket I X Y x)) = _
  -- Step 3: expand iterated Gauss formulas and induced bilinear covariant derivatives.
  rw [H.pullbackConn_second_gauss_apply covAmb (X := X) hY hZ x,
    H.pullbackConn_second_gauss_apply covAmb (X := Y) hX hZ x,
    H.gauss_eq covAmb hZd (mlieBracket I X Y x),
    (H.inducedConn covAmb).curvatureTensor_apply x hX hY hZ,
    (H.inducedConn covAmb).curvatureOperator_apply,
    (H.inducedConn covAmb).derivBilinearTensor_apply hBdiff hYd hZd (X x),
    (H.inducedConn covAmb).derivBilinearTensor_apply hBdiff hXd hZd (Y x),
    (H.inducedConn covAmb).derivBilinearTensor_apply hDdiff hYd hZd (X x),
    (H.inducedConn covAmb).derivBilinearTensor_apply hDdiff hXd hZd (Y x),
    (H.inducedConn covAmb).torsion_apply hXd hYd]
  dsimp only [id_eq]
  simp only [map_add, map_sub, map_smul, sub_apply, add_smul, sub_smul]; abel

/-- **Tangential Gauss curvature equation** projecting $\overline{R}(d\iota u, d\iota v)(d\iota w)$
onto $T_x M$ via `H.ambientTanProj x`. -/
theorem ambientTanProj_curvatureTensor_eq (x : M) (u v w : TangentSpace I x) :
    H.ambientTanProj x
        (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
          (mfderiv I J H.imm x w)) =
      (H.inducedConn covAmb).curvatureTensor x u v w +
        H.secondFFB covAmb x u w • H.shapeN covAmb x v -
        H.secondFFB covAmb x v w • H.shapeN covAmb x u +
        H.secondFFD covAmb x u w • H.shapeW covAmb x v -
        H.secondFFD covAmb x v w • H.shapeW covAmb x u :=
  ((H.eq_ambientTanProj_and_coeffs_iff x _ _ _ _).mp
    (H.curvatureTensor_mfderiv_eq covAmb x u v w)).1

/-- **Induced curvature equation** expressing `(H.inducedConn covAmb).curvatureTensor x u v w` in
terms of the tangential projection of $\overline{R}$ and the second fundamental forms and shape
operators. -/
theorem curvatureTensor_inducedConn_eq (x : M) (u v w : TangentSpace I x) :
    (H.inducedConn covAmb).curvatureTensor x u v w =
      H.ambientTanProj x
          (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
            (mfderiv I J H.imm x w)) -
        H.secondFFB covAmb x u w • H.shapeN covAmb x v +
        H.secondFFB covAmb x v w • H.shapeN covAmb x u -
        H.secondFFD covAmb x u w • H.shapeW covAmb x v +
        H.secondFFD covAmb x v w • H.shapeW covAmb x u := by
  rw [H.ambientTanProj_curvatureTensor_eq covAmb x u v w]; abel

/-- **Null Codazzi equation** giving $\overline{g}(\overline{R}(d\iota u, d\iota v)(d\iota w),
d\iota E)$ in terms of $\nabla B$, induced torsion, $\tau$, and $\phi$. -/
theorem apply_curvatureTensor_mfderiv_radSec_eq (x : M) (u v w : TangentSpace I x) :
    gAmb (H.imm x)
        (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
          (mfderiv I J H.imm x w))
        (mfderiv I J H.imm x (H.radSec x)) =
      (H.inducedConn covAmb).derivBilinearTensor (H.secondFFB covAmb) x v w u -
        (H.inducedConn covAmb).derivBilinearTensor (H.secondFFB covAmb) x u w v +
        H.secondFFB covAmb x ((H.inducedConn covAmb).torsion x u v) w +
        H.formTau covAmb x u * H.secondFFB covAmb x v w -
        (H.formTau covAmb x v) * (H.secondFFB covAmb x u w) +
        H.formPhi covAmb x u * H.secondFFD covAmb x v w -
        (H.formPhi covAmb x v) * (H.secondFFD covAmb x u w) :=
  ((H.eq_ambientTanProj_and_coeffs_iff x _ _ _ _).mp
    (H.curvatureTensor_mfderiv_eq covAmb x u v w)).2.1

/-- **Screen-transversal Codazzi equation** giving $\varepsilon \overline{g}(\overline{R}(d\iota u,
d\iota v)(d\iota w), W)$ in terms of $\nabla D$, induced torsion, $\rho$, and $\omega^W$. -/
theorem screenTransSign_mul_apply_curvatureTensor_mfderiv_screenTransSec_eq (x : M)
    (u v w : TangentSpace I x) :
    H.screenTransSign * gAmb (H.imm x)
        (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
          (mfderiv I J H.imm x w))
        (H.screenTransSec x) =
      (H.inducedConn covAmb).derivBilinearTensor (H.secondFFD covAmb) x v w u -
        (H.inducedConn covAmb).derivBilinearTensor (H.secondFFD covAmb) x u w v +
        H.secondFFD covAmb x ((H.inducedConn covAmb).torsion x u v) w +
        H.formRho covAmb x u * H.secondFFB covAmb x v w -
        (H.formRho covAmb x v) * (H.secondFFB covAmb x u w) +
        H.formScreenTransSelf covAmb x u * H.secondFFD covAmb x v w -
        (H.formScreenTransSelf covAmb x v) * (H.secondFFD covAmb x u w) :=
  ((H.eq_ambientTanProj_and_coeffs_iff x _ _ _ _).mp
    (H.curvatureTensor_mfderiv_eq covAmb x u v w)).2.2

omit [T2Space N] [ContMDiffCovariantDerivative covAmb ∞] in
private lemma ambientTanProj_pullbackConn_weingarten_apply
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {θN θW : Π y : M, TangentSpace I y →L[ℝ] ℝ} {s : Π y : M, TangentSpace J (H.imm y)}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)))
    (hθN : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (θN y)))
    (hθW : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (θW y)))
    (hweing : ∀ y (u : TangentSpace I y), H.pullbackConn covAmb s y u =
      -mfderiv I J H.imm y (A y u) + θN y u • H.nullTransSec y + θW y u • H.screenTransSec y)
    {X Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    H.ambientTanProj x (id (α := TangentSpace J (H.imm x))
        (H.pullbackConn covAmb (fun y ↦ H.pullbackConn covAmb s y (Y y)) x (X x))) =
      -H.inducedConn covAmb (fun y ↦ A y (Y y)) x (X x) -
        θN x (Y x) • H.shapeN covAmb x (X x) -
        θW x (Y x) • H.shapeW covAmb x (X x) := by
  -- Step 1: decompose the inner Weingarten expression and apply `pullbackConn_comb3_apply`.
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let s₁ : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y :=
    fun y ↦ -mfderiv I J H.imm y (A y (Y y))
  let nPull : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y := H.nullTransSec
  let wPull : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y := H.screenTransSec
  have hAY : CMDiff ∞ (T% (fun z ↦ A z (Y z))) := hA.clm_bundle_apply hY
  have hfun : (fun y : M ↦ (H.pullbackConn covAmb s y (Y y) :
      ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y)) =
      (s₁ + (fun y ↦ θN y (Y y)) • nPull) + (fun y ↦ θW y (Y y)) • wPull :=
    funext fun y ↦ hweing y (Y y)
  have hpb := H.pullbackConn_comb3_apply covAmb (s₁ := s₁)
    ((contMDiff_oneForm_pair hθN hY).mdifferentiable (by simp) x)
    ((contMDiff_oneForm_pair hθW hY).mdifferentiable (by simp) x)
    ((H.contMDiff_mfderiv_section hAY).neg_section.mdifferentiable (by simp) x)
    (H.contMDiff_nullTransSec.mdifferentiable (by simp) x)
    (H.contMDiff_screenTransSec.mdifferentiable (by simp) x) (X x)
  rw [← hfun] at hpb
  -- Step 2: compute the tangential projection of each differentiated summand.
  have hneg : H.ambientTanProj x (H.pullbackConn covAmb s₁ x (X x)) =
      -H.inducedConn covAmb (fun z ↦ A z (Y z)) x (X x) := by
    have hs1_eq : s₁ = fun y : M ↦ mfderiv I J H.imm y ((-fun z ↦ A z (Y z)) y) :=
      funext fun y ↦ (map_neg _ _).symm
    rw [hs1_eq, ← H.inducedConn_apply covAmb (-fun z ↦ A z (Y z)) x (X x)]
    have h0 := (H.inducedConn covAmb).isCovariantDerivativeOnUniv.add
      (hAY.mdifferentiable (by simp) x) (hAY.neg_section.mdifferentiable (by simp) x) (mem_univ x)
    rw [add_neg_cancel, (H.inducedConn covAmb).zero, Pi.zero_apply] at h0
    exact eq_neg_of_add_eq_zero_right (congrArg (fun L ↦ L (X x)) h0).symm
  rw [hpb, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  change H.ambientTanProj x (H.pullbackConn covAmb s₁ x (X x)) +
      (θN x (Y x) • H.ambientTanProj x (H.pullbackConn covAmb H.nullTransSec x (X x)) +
        mvfderiv I (fun y ↦ θN y (Y y)) x (X x) • H.ambientTanProj x (H.nullTransSec x)) +
      (θW x (Y x) • H.ambientTanProj x (H.pullbackConn covAmb H.screenTransSec x (X x)) +
        mvfderiv I (fun y ↦ θW y (Y y)) x (X x) • H.ambientTanProj x (H.screenTransSec x)) = _
  rw [hneg,
    show H.ambientTanProj x (H.pullbackConn covAmb H.nullTransSec x (X x)) =
      -H.shapeN covAmb x (X x) by rw [H.shapeN_apply, neg_neg],
    show H.ambientTanProj x (H.pullbackConn covAmb H.screenTransSec x (X x)) =
      -H.shapeW covAmb x (X x) by rw [H.shapeW_apply, neg_neg],
    H.ambientTanProj_nullTransSec x, H.ambientTanProj_screenTransSec x]
  simp only [smul_zero, add_zero, smul_neg]; abel

private lemma covDeriv_shape_comm_aux
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {θN θW : Π y : M, TangentSpace I y →L[ℝ] ℝ} {s : Π y : M, TangentSpace J (H.imm y)}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)))
    (hθN : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (θN y)))
    (hθW : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (θW y)))
    (hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F
      (E := (H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y (s y)))
    (hAeq : ∀ y (u : TangentSpace I y), A y u = -H.ambientTanProj y (H.pullbackConn covAmb s y u))
    (hweing : ∀ y (u : TangentSpace I y), H.pullbackConn covAmb s y u =
      -mfderiv I J H.imm y (A y u) + θN y u • H.nullTransSec y + θW y u • H.screenTransSec y)
    (x : M) (u v : TangentSpace I x) :
    ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) A x u v -
        ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) A x v u =
      -H.ambientTanProj x
          (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
            (s x)) -
        A x ((H.inducedConn covAmb).torsion x u v) +
        θN x u • H.shapeN covAmb x v - θN x v • H.shapeN covAmb x u +
        θW x u • H.shapeW covAmb x v - θW x v • H.shapeW covAmb x u := by
  -- Step 1: extend `u, v` to global smooth vector fields `X, Y`.
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hXd := hX.mdifferentiable (by simp) x
  have hYd := hY.mdifferentiable (by simp) x
  have hAd := hA.mdifferentiable (by simp) x
  -- Step 2: project the pullback curvature identity tangentially.
  let spb : Π y : M, ((H.imm : M → N) *ᵖ (TangentSpace J : N → Type _)) y := s
  have hcurv : covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (X x))
        (mfderiv I J H.imm x (Y x)) (s x) =
      id (α := TangentSpace J (H.imm x))
        (H.pullbackConn covAmb (fun y ↦ H.pullbackConn covAmb spb y (Y y)) x (X x)) -
      id (α := TangentSpace J (H.imm x))
        (H.pullbackConn covAmb (fun y ↦ H.pullbackConn covAmb spb y (X y)) x (Y x)) -
      id (α := TangentSpace J (H.imm x)) (H.pullbackConn covAmb spb x (mlieBracket I X Y x)) :=
    (H.curvatureTensor_pullbackConn_apply covAmb x (X x) (Y x) (spb x)).symm.trans
      (((H.pullbackConn covAmb).curvatureTensor_apply x hX hY hs).trans
        ((H.pullbackConn covAmb).curvatureOperator_apply X Y spb x))
  have hproj := congrArg (H.ambientTanProj x) hcurv
  rw [map_sub, map_sub] at hproj
  dsimp only [spb] at hproj
  -- Step 3: expand the tangential Weingarten terms, `hom_apply`, and `torsion_apply`.
  have hml : H.ambientTanProj x (id (α := TangentSpace J (H.imm x))
      (H.pullbackConn covAmb s x (mlieBracket I X Y x))) = -A x (mlieBracket I X Y x) :=
    neg_eq_iff_eq_neg.mp (hAeq x (mlieBracket I X Y x)).symm
  rw [hproj, H.ambientTanProj_pullbackConn_weingarten_apply covAmb hA hθN hθW hweing (X := X) hY x,
    H.ambientTanProj_pullbackConn_weingarten_apply covAmb hA hθN hθW hweing (X := Y) hX x, hml,
    (H.inducedConn covAmb).hom_apply (H.inducedConn covAmb) hAd hYd (X x),
    (H.inducedConn covAmb).hom_apply (H.inducedConn covAmb) hAd hXd (Y x),
    (H.inducedConn covAmb).torsion_apply hXd hYd, map_sub, map_sub]; abel

omit [T2Space M] in
private lemma ambientTanProj_curvatureTensor_weingarten_fields
    {A : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y}
    {θN θW : Π y : M, TangentSpace I y →L[ℝ] ℝ} {s : Π y : M, TangentSpace J (H.imm y)}
    (hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A y)))
    (hcomm : ∀ (x : M) (u v : TangentSpace I x),
      ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) A x u v -
          ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) A x v u =
        -H.ambientTanProj x
            (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
              (s x)) -
          A x ((H.inducedConn covAmb).torsion x u v) +
          θN x u • H.shapeN covAmb x v - θN x v • H.shapeN covAmb x u +
          θW x u • H.shapeW covAmb x v - θW x v • H.shapeW covAmb x u)
    {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    H.ambientTanProj x
        (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (X x))
          (mfderiv I J H.imm x (Y x)) (s x)) =
      -H.inducedConn covAmb (fun y ↦ A y (Y y)) x (X x) +
        H.inducedConn covAmb (fun y ↦ A y (X y)) x (Y x) +
        A x (mlieBracket I X Y x) +
        θN x (X x) • H.shapeN covAmb x (Y x) - θN x (Y x) • H.shapeN covAmb x (X x) +
        θW x (X x) • H.shapeW covAmb x (Y x) - θW x (Y x) • H.shapeW covAmb x (X x) := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have hc := hcomm x (X x) (Y x)
  rw [(H.inducedConn covAmb).hom_apply (H.inducedConn covAmb) (hA.mdifferentiable (by simp) x) hY
      (X x),
    (H.inducedConn covAmb).hom_apply (H.inducedConn covAmb) (hA.mdifferentiable (by simp) x) hX
      (Y x),
    (H.inducedConn covAmb).torsion_apply hX hY, map_sub, map_sub] at hc
  exact eq_of_sub_eq_zero ((show _ - _ = _ - _ by abel).trans (sub_eq_zero.mpr hc))

/-- **Pointwise covariant-derivative commutator equation for `shapeN`** ($A_N$): expresses
$(\nabla_u A_N) v - (\nabla_v A_N) u$ in terms of the tangential projection of
$\overline{R}(d\iota u, d\iota v) N$, the induced torsion $T^\nabla(u, v)$, $\tau$, and $\rho$. -/
theorem covDeriv_shapeN_comm_eq (x : M) (u v : TangentSpace I x) :
    ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) (H.shapeN covAmb) x u v -
        ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) (H.shapeN covAmb) x v u =
      -H.ambientTanProj x
          (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
            (H.nullTransSec x)) -
        H.shapeN covAmb x ((H.inducedConn covAmb).torsion x u v) +
        H.formTau covAmb x u • H.shapeN covAmb x v -
        H.formTau covAmb x v • H.shapeN covAmb x u +
        H.formRho covAmb x u • H.shapeW covAmb x v -
        H.formRho covAmb x v • H.shapeW covAmb x u :=
  H.covDeriv_shape_comm_aux covAmb (H.contMDiff_shapeN covAmb) (H.contMDiff_formTau covAmb)
    (H.contMDiff_formRho covAmb) H.contMDiff_nullTransSec (H.shapeN_apply covAmb)
    (H.weingarten_nullTransSec_eq covAmb) x u v

/-- **Tangential Weingarten curvature equation for `nullTransSec`** ($N$) on differentiable vector
fields $X, Y$. -/
theorem ambientTanProj_curvatureTensor_nullTransSec_eq {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    H.ambientTanProj x
        (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (X x))
          (mfderiv I J H.imm x (Y x)) (H.nullTransSec x)) =
      -H.inducedConn covAmb (fun y ↦ H.shapeN covAmb y (Y y)) x (X x) +
        H.inducedConn covAmb (fun y ↦ H.shapeN covAmb y (X y)) x (Y x) +
        H.shapeN covAmb x (mlieBracket I X Y x) +
        H.formTau covAmb x (X x) • H.shapeN covAmb x (Y x) -
        H.formTau covAmb x (Y x) • H.shapeN covAmb x (X x) +
        H.formRho covAmb x (X x) • H.shapeW covAmb x (Y x) -
        H.formRho covAmb x (Y x) • H.shapeW covAmb x (X x) :=
  H.ambientTanProj_curvatureTensor_weingarten_fields covAmb (H.contMDiff_shapeN covAmb)
    (H.covDeriv_shapeN_comm_eq covAmb) hX hY

/-- **Pointwise covariant-derivative commutator equation for `shapeW`** ($A_W$): expresses
$(\nabla_u A_W) v - (\nabla_v A_W) u$ in terms of the tangential projection of
$\overline{R}(d\iota u, d\iota v) W$, the induced torsion $T^\nabla(u, v)$, $\phi$, and
$\omega^W$. -/
theorem covDeriv_shapeW_comm_eq (x : M) (u v : TangentSpace I x) :
    ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) (H.shapeW covAmb) x u v -
        ((H.inducedConn covAmb).hom (H.inducedConn covAmb)) (H.shapeW covAmb) x v u =
      -H.ambientTanProj x
          (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x u) (mfderiv I J H.imm x v)
            (H.screenTransSec x)) -
        H.shapeW covAmb x ((H.inducedConn covAmb).torsion x u v) +
        H.formPhi covAmb x u • H.shapeN covAmb x v -
        H.formPhi covAmb x v • H.shapeN covAmb x u +
        H.formScreenTransSelf covAmb x u • H.shapeW covAmb x v -
        H.formScreenTransSelf covAmb x v • H.shapeW covAmb x u :=
  H.covDeriv_shape_comm_aux covAmb (H.contMDiff_shapeW covAmb) (H.contMDiff_formPhi covAmb)
    (H.contMDiff_formScreenTransSelf covAmb) H.contMDiff_screenTransSec (H.shapeW_apply covAmb)
    (H.weingarten_screenTransSec_eq_general covAmb) x u v

/-- **Tangential Weingarten curvature equation for `screenTransSec`** ($W$) on differentiable
vector fields $X, Y$. -/
theorem ambientTanProj_curvatureTensor_screenTransSec_eq {X Y : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    H.ambientTanProj x
        (covAmb.curvatureTensor (H.imm x) (mfderiv I J H.imm x (X x))
          (mfderiv I J H.imm x (Y x)) (H.screenTransSec x)) =
      -H.inducedConn covAmb (fun y ↦ H.shapeW covAmb y (Y y)) x (X x) +
        H.inducedConn covAmb (fun y ↦ H.shapeW covAmb y (X y)) x (Y x) +
        H.shapeW covAmb x (mlieBracket I X Y x) +
        H.formPhi covAmb x (X x) • H.shapeN covAmb x (Y x) -
        H.formPhi covAmb x (Y x) • H.shapeN covAmb x (X x) +
        H.formScreenTransSelf covAmb x (X x) • H.shapeW covAmb x (Y x) -
        H.formScreenTransSelf covAmb x (Y x) • H.shapeW covAmb x (X x) :=
  H.ambientTanProj_curvatureTensor_weingarten_fields covAmb (H.contMDiff_shapeW covAmb)
    (H.covDeriv_shapeW_comm_eq covAmb) hX hY

end CurvatureEquations

end HalfLightlikeSubmanifold

end Manifold
