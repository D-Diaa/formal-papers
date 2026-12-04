module

public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Anticanonical
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.Basic
public import PaperLib.AlgebraicGeometry.TangentPositivity.AmpleBundle.PolarizedModel
public import PaperLib.AlgebraicGeometry.Variety.ProjectiveRigidity

import all PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
import PaperLib.AlgebraicGeometry.IntersectionNumber.Bezout.PlaneCurve
import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Genus
import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Smooth
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.GenusZero
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.RationalPoint.Image

/-!
# Curve Case of Kobayashi–Ochiai Fano-Index Rigidity

This module proves the dimension-$1$ case of Kobayashi–Ochiai Fano-index characterization
(`AlgebraicGeometry.kobayashi_ochiai_fano_index_one`) under standard Lean axioms, together with
the smooth plane
conic $V_+(X_0 X_2 - X_1^2) \hookrightarrow \mathbb{P}^2_K$ and its degree-$2$ hyperplane bundle.

## Main declarations

- `AlgebraicGeometry.conicPoly`: the smooth plane conic equation
  $X_0 X_2 - X_1^2 \in K[X_0, X_1, X_2]$.
- `AlgebraicGeometry.eulerDegree_pullback_conic`:
  $\deg_K(\iota^* \mathcal{O}_{\mathbb{P}^2_K}(1)) = 2$
  on the smooth plane conic $V_+(X_0 X_2 - X_1^2) \hookrightarrow \mathbb{P}^2_K$.
- `AlgebraicGeometry.kobayashi_ochiai_fano_index_one`: complete proof under standard Lean axioms
  of both branches of
  Kobayashi–Ochiai Fano-index rigidity in dimension $n = 1$.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry HomogeneousLocalization
open Module (finrank)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section SmoothPlaneConic

variable (K : Type u) [Field K]

/-- The smooth plane conic polynomial $X_0 X_2 - X_1^2 \in K[X_0, X_1, X_2]$. -/
noncomputable def conicPoly : MvPolynomial (Fin 3) K :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

theorem conicPoly_isHomogeneous : (conicPoly K).IsHomogeneous 2 := by
  unfold conicPoly
  have h1 : (MvPolynomial.X 0 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X K (0 : Fin 3)).mul (MvPolynomial.isHomogeneous_X K (2 : Fin 3))
  have h2 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) K).IsHomogeneous 2 := by
    simpa [sq] using
      (MvPolynomial.isHomogeneous_X K (1 : Fin 3)).mul (MvPolynomial.isHomogeneous_X K (1 : Fin 3))
  exact h1.sub h2

theorem conicPoly_mem_homogeneousSubmodule :
    conicPoly K ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K 2 :=
  (MvPolynomial.mem_homogeneousSubmodule 2 (conicPoly K)).mpr (conicPoly_isHomogeneous K)

theorem conicPoly_ne_zero : conicPoly K ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![1, 0, 1]) h
  simp [conicPoly] at hev

/-- $X_0 X_2 - X_1^2$ is irreducible in $K[X_0, X_1, X_2]$ over any field $K$. -/
theorem irreducible_conicPoly : Irreducible (conicPoly K) := by
  let e := MvPolynomial.finSuccEquiv K 2
  have hX0 : e (MvPolynomial.X (0 : Fin 3)) = Polynomial.X :=
    MvPolynomial.finSuccEquiv_X_zero
  have hX1 : e (MvPolynomial.X (1 : Fin 3)) = Polynomial.C (MvPolynomial.X (0 : Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 2))
  have hX2 : e (MvPolynomial.X (2 : Fin 3)) = Polynomial.C (MvPolynomial.X (1 : Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
  have he : e (conicPoly K) =
      Polynomial.C (MvPolynomial.X (1 : Fin 2)) * Polynomial.X -
        Polynomial.C (MvPolynomial.X (0 : Fin 2) ^ 2) := by
    rw [conicPoly, map_sub, map_mul, map_pow, hX0, hX1, hX2, ← map_pow, mul_comm]
  rw [← MulEquiv.irreducible_iff e.toMulEquiv]
  change Irreducible (e (conicPoly K))
  rw [he]
  set p : Polynomial (MvPolynomial (Fin 2) K) :=
    Polynomial.C (MvPolynomial.X (1 : Fin 2)) * Polynomial.X -
      Polynomial.C (MvPolynomial.X (0 : Fin 2) ^ 2)
  have hX1_ne : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ≠ 0 :=
    MvPolynomial.X_ne_zero 1
  have hdeg : p.natDegree = 1 := by
    have hdeg1 : (Polynomial.C (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) *
        Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hX1_ne
    have hdeg0 : (Polynomial.C (-(MvPolynomial.X (0 : Fin 2) ^ 2 :
        MvPolynomial (Fin 2) K))).natDegree = 0 :=
      Polynomial.natDegree_C _
    have hp : p = Polynomial.C (MvPolynomial.X (1 : Fin 2)) * Polynomial.X +
        Polynomial.C (-(MvPolynomial.X (0 : Fin 2) ^ 2)) := by
      simp [p, sub_eq_add_neg]
    rw [hp, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hdeg1]
  have hnotunit : ¬ IsUnit p := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hab
    have : p.natDegree = 0 := by rw [hab]; simp
    omega
  have hb0 : b ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hab
    have : p.natDegree = 0 := by rw [hab]; simp
    omega
  have hdegab : a.natDegree + b.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  have hnotdvd : ¬ (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ∣
      -(MvPolynomial.X (0 : Fin 2) ^ 2) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hq
    simp at hev
  have hunit_of_const : ∀ (c : MvPolynomial (Fin 2) K) (d : Polynomial (MvPolynomial (Fin 2) K)),
      p = Polynomial.C c * d → IsUnit c := fun c d hcd ↦ by
    have hcoeff1 : MvPolynomial.X (1 : Fin 2) = c * d.coeff 1 := by
      have := congrArg (fun f : Polynomial (MvPolynomial (Fin 2) K) ↦ f.coeff 1) hcd
      simpa [p, ← map_pow, Polynomial.coeff_C_mul] using this
    have hcoeff0 : -(MvPolynomial.X (0 : Fin 2) ^ 2) = c * d.coeff 0 := by
      have := congrArg (fun f : Polynomial (MvPolynomial (Fin 2) K) ↦ f.coeff 0) hcd
      simpa [p, ← map_pow, Polynomial.coeff_C_mul] using this
    have hc_dvd1 : c ∣ MvPolynomial.X (1 : Fin 2) := ⟨d.coeff 1, hcoeff1⟩
    have hc_dvd0 : c ∣ -(MvPolynomial.X (0 : Fin 2) ^ 2) := ⟨d.coeff 0, hcoeff0⟩
    rcases (MvPolynomial.prime_X (R := K) (i := (1 : Fin 2))).irreducible.dvd_iff.mp hc_dvd1 with
      hu | hassoc
    · exact hu
    · exact False.elim (hnotdvd (hassoc.dvd.trans hc_dvd0))
  have hcases : a.natDegree = 0 ∨ b.natDegree = 0 := by omega
  rcases hcases with ha | hb
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at hab ⊢
    exact (hunit_of_const (a.coeff 0) b hab).map Polynomial.C
  · right
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb] at hab ⊢
    rw [mul_comm] at hab
    exact (hunit_of_const (b.coeff 0) a hab).map Polynomial.C

/-- Over a field of characteristic zero, the plane conic $X_0 X_2 - X_1^2 = 0$ is nonsingular. -/
theorem conicPoly_nonsingular [CharZero K] (b : Fin 3 → K) (hb : b ≠ 0)
    (_hzero : MvPolynomial.aeval b (conicPoly K) = 0) :
    ∃ j : Fin 3, MvPolynomial.aeval b (MvPolynomial.pderiv j (conicPoly K)) ≠ 0 := by
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hp0 : MvPolynomial.pderiv (0 : Fin 3) (conicPoly K) = MvPolynomial.X 2 := by
    simp [conicPoly, MvPolynomial.pderiv_X]
  have hp1 : MvPolynomial.pderiv (1 : Fin 3) (conicPoly K) = -(2 * MvPolynomial.X 1) := by
    simp [conicPoly, sq, MvPolynomial.pderiv_X, two_mul]
  have hp2 : MvPolynomial.pderiv (2 : Fin 3) (conicPoly K) = MvPolynomial.X 0 := by
    simp [conicPoly, MvPolynomial.pderiv_X]
  rw [hp0, MvPolynomial.aeval_X] at h0
  rw [hp1, map_neg, map_mul, map_ofNat, MvPolynomial.aeval_X] at h1
  rw [hp2, MvPolynomial.aeval_X] at h2
  have hb1 : b 1 = 0 := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have h1' : (2 : K) * b 1 = 0 := neg_eq_zero.mp h1
    exact (mul_eq_zero.mp h1').resolve_left h2ne
  apply hb
  funext j
  fin_cases j
  · exact h2
  · exact hb1
  · exact h0

private noncomputable def symToMvPlane :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 3 → K) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 3) K :=
  ⟨(SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3))).toRingHom, fun {d p} hp ↦
    (MvPolynomial.mem_homogeneousSubmodule d _).mpr <|
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K _
        (Pi.basisFun K (Fin 3)) d p).mpr hp⟩

private theorem symToMvPlane_surjective : Function.Surjective (symToMvPlane K) :=
  (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 3))).surjective

private theorem quadricIdeal_conic_eq :
    quadricHomIdeal K 1 (conicPoly K) (conicPoly_mem_homogeneousSubmodule K) =
      projectivePlaneCurve.ideal (conicPoly_isHomogeneous K) :=
  HomogeneousIdeal.ext (projectivePlaneCurve.toIdeal_ideal (conicPoly_isHomogeneous K)).symm

private theorem eulerDegree_pullback_conic_aux
    {I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) K)}
    (hI : I = projectivePlaneCurve.ideal (conicPoly_isHomogeneous K))
    (hle : (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) K)).toIdeal ≤
      I.toIdeal) :
    let π : (⊥ : HomogeneousIdeal
        (MvPolynomial.homogeneousSubmodule (Fin 3) K)).quotientGrading →+*ᵍ
        I.quotientGrading :=
      ⟨Ideal.Quotient.factor hle, fun {d x} hx ↦ by
        obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mpr ⟨p, hp, rfl⟩⟩
    LineBundleClass.eulerDegree K
      (LineBundleClass.pullback
        (Proj.map π (HomogeneousIdeal.irrelevant_le_map_of_surjective π
          (Ideal.Quotient.factor_surjective hle)) :
          Proj I.quotientGrading ⟶ projectiveSpace K 2)
        (LineBundleClass.mk (projectiveSpaceTwistingOne K 2))) = 2 := by
  subst hI
  intro π
  let hq_hom := conicPoly_isHomogeneous K
  let b3 := Pi.basisFun K (Fin 3)
  let eP := projSymmetricAlgebraIsoProjectiveSpace b3
  let F := symToMvPlane K
  have hF := HomogeneousIdeal.irrelevant_le_map_of_surjective F (symToMvPlane_surjective K)
  let φ : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) K) ⟶
      Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 3 → K)) :=
    Proj.map F hF
  let ιπ : Proj (projectivePlaneCurve.ideal hq_hom).quotientGrading ⟶ projectiveSpace K 2 :=
    Proj.map π (HomogeneousIdeal.irrelevant_le_map_of_surjective π
      (Ideal.Quotient.factor_surjective hle))
  have hcomp : ιπ ≫ eP.inv = projectivePlaneCurve.ι hq_hom ≫ φ := by
    have hinv : eP.inv = Proj.map (symmetricToQuotientBotGradedHom b3)
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (quotientBotGradedHom_leftInverse b3).surjective) :=
      Proj.mapIso_inv (quotientBotToSymmetricGradedHom b3) (symmetricToQuotientBotGradedHom b3)
        (quotientBotGradedHom_rightInverse b3) (quotientBotGradedHom_leftInverse b3)
    change Proj.map π _ ≫ eP.inv =
      Proj.map (projectiveHypersurface.quotientGradedHom (projectivePlaneCurve.ideal hq_hom)) _ ≫
        Proj.map F hF
    rw [hinv, ← Proj.map_comp, ← Proj.map_comp]
    congr 1
  have hpull_tw : LineBundleClass.pullback φ (LineBundleClass.mk (symTwistingOne K (Fin 3 → K))) =
      LineBundleClass.mk
        ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) K) 1, inferInstance⟩ := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
    have hIso : IsIso (Proj.pullbackTwistingSheafMap F hF 1) :=
      TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap F hF 1
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj φ _) ≪≫
      @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap F hF 1) hIso⟩
  have hclass : LineBundleClass.pullback ιπ
        (LineBundleClass.mk (projectiveSpaceTwistingOne K 2)) =
      LineBundleClass.pullback (projectivePlaneCurve.ι hq_hom)
        (LineBundleClass.mk
          ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 3) K) 1, inferInstance⟩) := by
    rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, hcomp, ← LineBundleClass.pullback_comp, hpull_tw]
  change LineBundleClass.eulerDegree K
    (LineBundleClass.pullback ιπ (LineBundleClass.mk (projectiveSpaceTwistingOne K 2))) = 2
  rw [hclass, ← LineBundleClass.intersectionNumber_def]
  simpa using projectivePlaneCurve.intersectionNumber_twistingSheaf K hq_hom
    (conicPoly_ne_zero K) (m := 1) (by omega)

/-- On the smooth plane conic $Q = V_+(X_0 X_2 - X_1^2) \hookrightarrow \mathbb{P}^2_K$, the
hyperplane bundle $\iota^* \mathcal{O}_{\mathbb{P}^2_K}(1)$ has Euler-characteristic degree $2$. -/
theorem eulerDegree_pullback_conic :
    LineBundleClass.eulerDegree K
      (LineBundleClass.pullback (quadricHypersurfaceι K 1 (conicPoly K)
        (conicPoly_mem_homogeneousSubmodule K))
        (LineBundleClass.mk (projectiveSpaceTwistingOne K 2))) = 2 :=
  eulerDegree_pullback_conic_aux K (quadricIdeal_conic_eq K)
    (quadricFactor_le K 1 (conicPoly K) (conicPoly_mem_homogeneousSubmodule K))

end SmoothPlaneConic

section CurveKobayashiOchiai

/-- Dimension-$1$ Kobayashi–Ochiai Fano-index characterization over an algebraically closed field
of characteristic zero, proved under standard Lean axioms. -/
theorem kobayashi_ochiai_fano_index_one
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [hX : X.IsSmoothProjectiveVarietyOver K]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (hL : L.IsAmple) :
    (X.NumericalAnticanonicalGeMul K 2 (LineBundleClass.mk L) →
      X.IsPolarizedProjectiveSpaceOver K 1 L) ∧
    (X.NumericalAnticanonicalEqMul K 1 (LineBundleClass.mk L) →
      X.IsPolarizedHyperquadricOver K 1 L) := by
  have _ : X.IsVarietyOver K := hX.toIsSmoothVarietyOver.toIsVarietyOver
  have _ : IsIntegral X := hX.toIsSmoothVarietyOver.toIsVarietyOver.toIsIntegral
  have _ : IsProper (X ↘ Spec (.of K)) := inferInstance
  have hsm : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have hcurve : X.IsCurveOver K := Scheme.IsCurveOver.of_smooth K X
  have hdvr : ∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X)) :=
    isDiscreteValuationRing_stalk_of_smooth (X := X) K
  have hcoht : Fact (∀ x : X, Order.coheight x ≤ 1) := ⟨Scheme.IsCurveOver.coheight_le_one (k := K)⟩
  have hLpos : 0 < LineBundleClass.eulerDegree K (LineBundleClass.mk L) :=
    eulerDegree_pos_of_isAmple_curve K X (InvertibleSheaf.isAmple_iff.mp hL)
  obtain ⟨s, hs, -⟩ :=
    IsLocallyClosed.exists_rationalPoint_mem isOpen_univ.isLocallyClosed (X ↘ Spec (.of K))
      Set.univ_nonempty
  let x₀ : CodimensionOnePoint X := ⟨_, Scheme.IsCurveOver.coheight_section_eq_one K hs⟩
  have hk : let _ := Scheme.functionFieldBaseAlgebra K X; IsIntegrallyClosedIn K X.functionField :=
    X.isIntegrallyClosedIn_functionField_of_section hs (x := x₀) rfl
  have hdegAnti : LineBundleClass.eulerDegree K (anticanonicalClass K X) =
      2 - 2 * (X.genus K : ℤ) :=
    eulerDegree_anticanonicalClass_curve K X hk
  have hgenus_and_iso : ∀ {m : ℤ}, 1 ≤ m →
      X.NumericalAnticanonicalGeMul K m (LineBundleClass.mk L) →
      X.genus K = 0 ∧
        (∃ e : X ≅ projectiveLine K, e.hom.IsOver (Spec (.of K))) := fun {m} hm hge ↦ by
    have hself := hge X (𝟙 X)
    rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
      LineBundleClass.pullback_id, LineBundleClass.pullback_id, hdegAnti] at hself
    have hmL : 1 ≤ m * LineBundleClass.eulerDegree K (LineBundleClass.mk L) := by
      nlinarith
    have hg0 : X.genus K = 0 := by omega
    have hH1 : finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) = 0 := by
      simpa [Scheme.genus_def] using hg0
    exact ⟨hg0, X.exists_iso_projectiveLine_of_genus_eq_zero_of_section hH1 hs⟩
  have hφ : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K X) :=
    X.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn K hk
  have hinj_of_g0 : X.genus K = 0 →
      Function.Injective (LineBundleClass.eulerDegree K : LineBundleClass X → ℤ) := fun hg0 ↦
    LineBundleClass.eulerDegree_injective_of_genus_eq_zero
      (Scheme.IsCurveOver.coheight_le_one (k := K)) hφ.2 hg0
  constructor
  · intro hge
    obtain ⟨hg0, e, he⟩ := hgenus_and_iso (m := 2) (by omega) hge
    have hself := hge X (𝟙 X)
    rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
      LineBundleClass.pullback_id, LineBundleClass.pullback_id, hdegAnti, hg0] at hself
    have hdegL : LineBundleClass.eulerDegree K (LineBundleClass.mk L) = 1 := by omega
    let eP := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
    let f : X ≅ projectiveSpace K 1 := e ≪≫ eP
    have hf : f.hom.IsOver (Spec (.of K)) := ⟨by
      simp only [f, Iso.trans_hom, Category.assoc]
      rw [(inferInstance : eP.hom.IsOver (Spec (.of K))).comp_over, he.comp_over]⟩
    refine ⟨f, hf, hinj_of_g0 hg0 ?_⟩
    have hpull_eq : LineBundleClass.pullback f.hom
        (LineBundleClass.mk (projectiveSpaceTwistingOne K 1)) =
        LineBundleClass.pullback e.hom (LineBundleClass.mk (symTwistingOne K (Fin 2 → K))) := by
      rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk,
        LineBundleClass.pullback_comp]
      change LineBundleClass.pullback ((e.hom ≫ eP.hom) ≫ eP.inv) _ = _
      rw [Category.assoc, eP.hom_inv_id, Category.comp_id]
    rw [hpull_eq, LineBundleClass.eulerDegree_pullback_of_isIso e.hom he.comp_over,
      LineBundleClass.eulerDegree_mk, hdegL]
    exact projectiveLine.eulerDegree_twistingSheaf K 1
  · intro heq
    obtain ⟨hg0, eX, heX⟩ := hgenus_and_iso (m := 1) (by omega) heq.ge
    have hself := heq X (𝟙 X)
    rw [LineBundleClass.intersectionNumber_def, LineBundleClass.intersectionNumber_def,
      LineBundleClass.pullback_id, LineBundleClass.pullback_id, hdegAnti, hg0] at hself
    have hdegL : LineBundleClass.eulerDegree K (LineBundleClass.mk L) = 2 := by omega
    let hq := conicPoly_mem_homogeneousSubmodule K
    let hq_hom := conicPoly_isHomogeneous K
    let Q := quadricHypersurface K 1 (conicPoly K) hq
    have _ : Fact (Irreducible (conicPoly K)) := ⟨irreducible_conicPoly K⟩
    have hQeq : Q = projectivePlaneCurve hq_hom :=
      congrArg (fun I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) K) ↦
        Proj I.quotientGrading) (quadricIdeal_conic_eq K)
    let eQeq : Q ≅ projectivePlaneCurve hq_hom := eqToIso hQeq
    have heQeq : eQeq.hom.IsOver (Spec (.of K)) := ⟨by
      have h : ∀ {I J : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) K)}
          (hIJ : I = J), (eqToIso (congrArg
            (fun I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin 3) K) ↦
              Proj I.quotientGrading) hIJ)).hom ≫
            (Proj J.quotientGrading ↘ Spec (.of K)) =
            Proj I.quotientGrading ↘ Spec (.of K) := by
        rintro I _ rfl; simp
      exact h (quadricIdeal_conic_eq K)⟩
    have hsmQ1_pc : SmoothOfRelativeDimension 1 (projectivePlaneCurve hq_hom ↘ Spec (.of K)) :=
      projectivePlaneCurve.smoothOfRelativeDimension (K := K) hq_hom (conicPoly_nonsingular K)
    have _ : Smooth (projectivePlaneCurve hq_hom ↘ Spec (.of K)) :=
      SmoothOfRelativeDimension.smooth 1 _
    have hsmQ : Smooth (Q ↘ Spec (.of K)) := by
      rw [← heQeq.comp_over]
      infer_instance
    have _ : CompactSpace Q := QuasiCompact.compactSpace_of_compactSpace (Q ↘ Spec (.of K))
    have _ : QuasiSeparatedSpace Q := quasiSeparatedSpace_of_quasiSeparated (Q ↘ Spec (.of K))
    have hcurveQ : (projectivePlaneCurve hq_hom).IsCurveOver K :=
      projectivePlaneCurve.isCurveOver (K := K) hq_hom (conicPoly_nonsingular K)
    have hdvrQ : ∀ y : CodimensionOnePoint (projectivePlaneCurve hq_hom),
        IsDiscreteValuationRing ((projectivePlaneCurve hq_hom).presheaf.stalk (y : _)) :=
      isDiscreteValuationRing_stalk_of_smooth (X := projectivePlaneCurve hq_hom) K
    have hgenusQ : (projectivePlaneCurve hq_hom).genus K = 0 := by
      simpa using projectivePlaneCurve.genus_eq (K := K) hq_hom (conicPoly_nonsingular K)
    have hH1Q : finrank K
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (projectivePlaneCurve hq_hom)).obj 1) =
        0 := by
      simpa [Scheme.genus_def] using hgenusQ
    obtain ⟨sQ, hsQ, -⟩ :=
      IsLocallyClosed.exists_rationalPoint_mem isOpen_univ.isLocallyClosed
        (projectivePlaneCurve hq_hom ↘ Spec (.of K)) Set.univ_nonempty
    obtain ⟨eQ, heQ⟩ :=
      (projectivePlaneCurve hq_hom).exists_iso_projectiveLine_of_genus_eq_zero_of_section hH1Q hsQ
    let f : X ≅ Q := eX ≪≫ eQ.symm ≪≫ eQeq.symm
    have heQ_inv : eQ.inv.IsOver (Spec (.of K)) := ⟨by
      rw [← heQ.comp_over, ← Category.assoc, eQ.inv_hom_id, Category.id_comp]⟩
    have heQeq_inv : eQeq.inv.IsOver (Spec (.of K)) := ⟨by
      rw [← heQeq.comp_over, ← Category.assoc, eQeq.inv_hom_id, Category.id_comp]⟩
    have hf : f.hom.IsOver (Spec (.of K)) := ⟨by
      simp only [f, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [heQeq_inv.comp_over, heQ_inv.comp_over, heX.comp_over]⟩
    refine ⟨conicPoly K, hq, conicPoly_ne_zero K, hsmQ, f, hf, hinj_of_g0 hg0 ?_⟩
    rw [← LineBundleClass.pullback_comp,
      LineBundleClass.eulerDegree_pullback_of_isIso f.hom hf.comp_over,
      eulerDegree_pullback_conic K, hdegL]

end CurveKobayashiOchiai

end AlgebraicGeometry
