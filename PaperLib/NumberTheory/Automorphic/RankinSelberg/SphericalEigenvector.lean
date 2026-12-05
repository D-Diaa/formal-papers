/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import PaperLib.Topology.TopologicalGroup.MooreGroup

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugate Automorphic Realizations and Simultaneous Spherical Hecke Eigenvectors
-/

public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm

namespace PaperLib

open Complex Filter IsDedekindDomain Matrix _root_.NumberField Polynomial
open MeasureTheory hiding RightCosetQuotient
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace MatrixGroups
open scoped _root_.NumberField nonZeroDivisors RestrictedProduct Topology

namespace AutomorphicForm.RankinSelberg

/-! ### 1. Projective Automorphic Subgroups and Unitary Cuspidal Representations -/

section CuspidalDefs

variable (F : Type*) [Field F] [NumberField F]
/-- Projective automorphic quotient subgroup $Z_{\mathrm{GL}_n}(\mathbb{A}_F) \cdot
\mathrm{GL}_n(F) \le \mathrm{GL}_n(\mathbb{A}_F)$. -/
@[expose]
def projectiveAutomorphicSubgroup (n : ℕ) : Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).range ⊔ rationalGLSubgroup (𝓞 F) F n

theorem projectiveAutomorphicSubgroup_def (n : ℕ) :
    projectiveAutomorphicSubgroup F n =
      (Matrix.GeneralLinearGroup.scalar (Fin n)).range ⊔ rationalGLSubgroup (𝓞 F) F n := by
  rfl

/-- At rank $n = 1$, every element of $\mathrm{GL}_1(\mathbb{A}_F)$ is scalar, so
`projectiveAutomorphicSubgroup F 1 = ⊤`. -/
@[simp, grind =]
theorem projectiveAutomorphicSubgroup_one_eq_top :
    projectiveAutomorphicSubgroup F 1 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  refine Subgroup.mem_sup_left ?_
  refine ⟨Matrix.GeneralLinearGroup.det g, ?_⟩
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i
  fin_cases j
  change (Matrix.diagonal fun _ : Fin 1 ↦ (Matrix.GeneralLinearGroup.det g : AdeleRing (𝓞 F) F))
    0 0 = g.val 0 0
  rw [Matrix.diagonal_apply_eq]
  exact Matrix.det_fin_one g.val

variable {F}
/-- Canonical group isomorphism $\mathrm{GL}_m(R) \simeq_* \mathrm{GL}_{m'}(R)$ along an equality of
ranks $m = m'$. -/
@[expose]
def glCastEquiv {R : Type*} [CommRing R] {m m' : ℕ} (h : m = m') :
    GL (Fin m) R ≃* GL (Fin m') R :=
  h ▸ MulEquiv.refl (GL (Fin m) R)

@[simp, grind =]
theorem glCastEquiv_rfl {R : Type*} [CommRing R] (m : ℕ) :
    glCastEquiv (rfl : m = m) = MulEquiv.refl (GL (Fin m) R) := by
  rfl

/-- Canonical unitary cuspidal automorphic representation predicate for a Hilbert-space
representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ ($n \ge 1$) with unitary central Hecke
character $\omega$: $\pi$ is unitary, strongly continuous, topologically irreducible, acts centrally
via $\omega$, embeds densely and $L^2$-proportionally into $(\mathrm{GL}_n(F), \omega)$-equivariant
functions with respect to a finite open-positive right-invariant Borel measure on
$Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$ with vanishing proper
parabolic constant terms, and acts by the unramified Satake spherical Hecke eigenvalues on
$H^{K_v}$ outside a finite set of finite places. -/
@[expose]
def IsUnitaryCuspidalAutomorphicRep {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ω : HeckeCharacter F)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) : Prop :=
  1 ≤ n ∧
  ω.shift = 0 ∧
  (∀ g, π g ∈ unitary (H →L[ℂ] H)) ∧
  (∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x)) ∧
  TopologicalGroup.IsTopologicallyIrreducible π ∧
  (∀ (z : IdeleGroup (𝓞 F) F) (x : H),
    π (Matrix.GeneralLinearGroup.scalar (Fin n) z) x =
      (ω (QuotientGroup.mk z) : ℂ) • x) ∧
  (∃ (μQ : @Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
        (borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))))
      (W : Submodule ℂ H)
      (ι : W →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ))
      (C : ℝ),
    let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
    0 < C ∧
    Measure.IsOpenPosMeasure μQ ∧
    IsFiniteMeasure μQ ∧
    IsRightInvariantCosetMeasure (projectiveAutomorphicSubgroup F n) μQ ∧
    Dense (W : Set H) ∧
    (∀ (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W), π g w.1 ∈ W) ∧
    Function.Injective ι ∧
    (∀ (w : W) (h g : GL (Fin n) (AdeleRing (𝓞 F) F)) (hw' : π h w.1 ∈ W),
      ι ⟨π h w.1, hw'⟩ g = ι w (g * h)) ∧
    (∀ w : W, Continuous (ι w) ∧
      (∀ γ : GL (Fin n) F, ∀ g, ι w (rationalGLHom (𝓞 F) F n γ * g) = ι w g) ∧
      (∀ z : IdeleGroup (𝓞 F) F, ∀ g,
        ι w (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) =
          (ω (QuotientGroup.mk z) : ℂ) * ι w g) ∧
      IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) ∧
      Integrable (leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖ι w g‖ ^ 2 : ℝ))) μQ ∧
      (∫ z, leftCosetEval (projectiveAutomorphicSubgroup F n)
        (fun g ↦ (‖ι w g‖ ^ 2 : ℝ)) z ∂μQ) = C * ‖w.1‖ ^ 2) ∧
    (∀ (P : ParabolicBlockPartition n), IsProperBlockPartition P →
      ∃ μU : @Measure (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
          (borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))),
        let _ : MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :=
          borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
        Measure.IsOpenPosMeasure μU ∧
        IsFiniteMeasure μU ∧
        IsRightInvariantCosetMeasure (rationalUnipotentSubgroup (𝓞 F) F P) μU ∧
        ∀ (w : W) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
          parabolicConstantTerm (𝓞 F) F P μU (ι w) g = 0)) ∧
  ∃ S₀ : Finset (HeightOneSpectrum (𝓞 F)),
    ∀ v ∉ S₀,
      ∃ α : Fin n → ℂˣ,
        HasUnramifiedSatakeParameter π v α ∧
        ∀ (x : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v,
            π (glOfAdicCompletion F n v k) x = x)
          (ϖ : (v.adicCompletion F)ˣ),
          TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin n,
            ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
              (@Finset.univ (localHyperspecialSubgroup F n v ⧸
                  sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
                (@Fintype.ofFinite _ hfin)).sum
                (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
                (((Ideal.absNorm v.asIdeal : ℂ) ^
                  ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x

end CuspidalDefs

/-! ### 2. Conjugate Hilbert Space and Conjugate Unitary Cuspidal Representations -/

section ConjHilbert
/-- Conjugate complex Hilbert space $\overline{H}$ sharing the additive and metric structure of
$H$, with conjugate $\mathbb{C}$-scalar multiplication $c \bullet x := \overline{c} \bullet_H x$
and reversed inner product $\langle x, y \rangle_{\overline{H}} := \langle y, x \rangle_H$. -/
structure ConjHilbert (H : Type*) where
  /-- Constructor from the underlying Hilbert space $H$. -/
  ofHilbert ::
  /-- Projection to the underlying Hilbert space $H$. -/
  toHilbert : H

@[ext]
theorem ConjHilbert.ext {H : Type*} {x y : ConjHilbert H}
    (h : x.toHilbert = y.toHilbert) : x = y := by
  cases x
  cases y
  congr

section NormedInstances

variable {H : Type*} [NormedAddCommGroup H]

instance instZeroConjHilbert : Zero (ConjHilbert H) := ⟨⟨0⟩⟩

instance instAddConjHilbert : Add (ConjHilbert H) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩

instance instNegConjHilbert : Neg (ConjHilbert H) := ⟨fun x ↦ ⟨-x.1⟩⟩

instance instSubConjHilbert : Sub (ConjHilbert H) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩

instance instSMulNatConjHilbert : SMul ℕ (ConjHilbert H) := ⟨fun n x ↦ ⟨n • x.1⟩⟩

instance instSMulIntConjHilbert : SMul ℤ (ConjHilbert H) := ⟨fun n x ↦ ⟨n • x.1⟩⟩

@[simp]
private lemma toHilbert_zero : (0 : ConjHilbert H).toHilbert = 0 := rfl

@[simp]
private lemma toHilbert_add (x y : ConjHilbert H) :
    (x + y).toHilbert = x.toHilbert + y.toHilbert := rfl

@[simp]
private lemma toHilbert_neg (x : ConjHilbert H) :
    (-x).toHilbert = -x.toHilbert := rfl

@[simp]
private lemma toHilbert_sub (x y : ConjHilbert H) :
    (x - y).toHilbert = x.toHilbert - y.toHilbert := rfl

instance instAddCommGroupConjHilbert : AddCommGroup (ConjHilbert H) where
  add_assoc _ _ _ := ConjHilbert.ext (add_assoc _ _ _)
  zero_add _ := ConjHilbert.ext (zero_add _)
  add_zero _ := ConjHilbert.ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero _ := ConjHilbert.ext (zero_nsmul _)
  nsmul_succ n x := ConjHilbert.ext (succ_nsmul x.1 n)
  zsmul n x := n • x
  zsmul_zero' _ := ConjHilbert.ext (zero_zsmul _)
  zsmul_succ' n x := ConjHilbert.ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := ConjHilbert.ext (SubNegMonoid.zsmul_neg' n x.1)
  sub_eq_add_neg _ _ := ConjHilbert.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ConjHilbert.ext (neg_add_cancel _)
  add_comm _ _ := ConjHilbert.ext (add_comm _ _)

instance instNormedAddCommGroupConjHilbert : NormedAddCommGroup (ConjHilbert H) :=
  { instAddCommGroupConjHilbert with
    norm x := ‖x.toHilbert‖
    dist x y := dist x.toHilbert y.toHilbert
    dist_self x := dist_self x.toHilbert
    dist_comm x y := dist_comm x.toHilbert y.toHilbert
    dist_triangle x y z := dist_triangle x.toHilbert y.toHilbert z.toHilbert
    dist_eq x y := NormedAddGroup.dist_eq x.toHilbert y.toHilbert
    eq_of_dist_eq_zero h := ConjHilbert.ext (eq_of_dist_eq_zero h) }

@[grind =]
theorem ConjHilbert.norm_def (x : ConjHilbert H) : ‖x‖ = ‖x.toHilbert‖ := by rfl

private lemma isometry_toHilbert : Isometry (ConjHilbert.toHilbert : ConjHilbert H → H) :=
  isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

private lemma isometry_ofHilbert : Isometry (ConjHilbert.ofHilbert : H → ConjHilbert H) :=
  isometry_iff_dist_eq.mpr fun _ _ ↦ rfl

instance instCompleteSpaceConjHilbert [CompleteSpace H] : CompleteSpace (ConjHilbert H) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hu' : CauchySeq (fun n ↦ (u n).toHilbert) :=
      (isometry_toHilbert (H := H)).uniformContinuous.comp_cauchySeq hu
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
    exact ⟨⟨y⟩, ((isometry_ofHilbert (H := H)).continuous.tendsto y).comp hy⟩

end NormedInstances

section InnerInstances

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

instance instSMulRealConjHilbert : SMul ℝ (ConjHilbert H) := ⟨fun r x ↦ ⟨r • x.1⟩⟩

instance instSMulComplexConjHilbert : SMul ℂ (ConjHilbert H) := ⟨fun c x ↦ ⟨star c • x.1⟩⟩

@[simp]
private lemma toHilbert_smul_complex (c : ℂ) (x : ConjHilbert H) :
    (c • x).toHilbert = star c • x.toHilbert := rfl

instance instModuleComplexConjHilbert : Module ℂ (ConjHilbert H) where
  one_smul x := ConjHilbert.ext (by simp)
  mul_smul c d x := ConjHilbert.ext (by simp [mul_smul])
  smul_zero c := ConjHilbert.ext (by simp)
  smul_add c x y := ConjHilbert.ext (by simp [smul_add])
  add_smul c d x := ConjHilbert.ext (by simp [add_smul])
  zero_smul x := ConjHilbert.ext (by simp)

instance instNormedSpaceComplexConjHilbert : NormedSpace ℂ (ConjHilbert H) :=
  { instModuleComplexConjHilbert with
    norm_smul_le c x := by
      change ‖star c • x.toHilbert‖ ≤ ‖c‖ * ‖x.toHilbert‖
      rw [norm_smul, norm_star] }

instance instInnerConjHilbert : Inner ℂ (ConjHilbert H) where
  inner x y := ⟪y.toHilbert, x.toHilbert⟫_ℂ

@[grind =]
theorem ConjHilbert.inner_def (x y : ConjHilbert H) :
    ⟪x, y⟫_ℂ = ⟪y.toHilbert, x.toHilbert⟫_ℂ := by rfl

instance instInnerProductSpaceConjHilbert : InnerProductSpace ℂ (ConjHilbert H) :=
  { instNormedSpaceComplexConjHilbert, instInnerConjHilbert with
    norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.toHilbert
    conj_inner_symm x y := @inner_conj_symm ℂ H _ _ _ y.toHilbert x.toHilbert
    add_left x y z := inner_add_right z.toHilbert x.toHilbert y.toHilbert
    smul_left x y r := by
      change ⟪y.toHilbert, star r • x.toHilbert⟫_ℂ =
        (starRingEnd ℂ) r * ⟪y.toHilbert, x.toHilbert⟫_ℂ
      rw [inner_smul_right, RCLike.star_def] }

end InnerInstances
private def conjCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : ConjHilbert H →L[ℂ] ConjHilbert H where
  toFun x := ⟨A x.toHilbert⟩
  map_add' x y := ConjHilbert.ext (A.map_add x.toHilbert y.toHilbert)
  map_smul' c x := ConjHilbert.ext (A.map_smul (star c) x.toHilbert)
  cont := isometry_ofHilbert.continuous.comp (A.continuous.comp isometry_toHilbert.continuous)

/-- Conjugate continuous representation $\overline{\pi}$ on `ConjHilbert H`. -/
def conjContRep {G H : Type*} [Monoid G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ G H) : ContRepresentation ℂ G (ConjHilbert H) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ conjCLM (π g)
      map_one' := ContinuousLinearMap.ext fun x ↦ ConjHilbert.ext (by
        change (π 1) x.toHilbert = x.toHilbert
        rw [map_one]
        rfl)
      map_mul' := fun g h ↦ ContinuousLinearMap.ext fun x ↦ ConjHilbert.ext (by
        change (π (g * h)) x.toHilbert = (π g) ((π h) x.toHilbert)
        rw [map_mul]
        rfl) }

@[simp, grind =]
theorem conjContRep_apply_toHilbert {G H : Type*} [Monoid G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : ContRepresentation ℂ G H) (g : G) (x : ConjHilbert H) :
    (conjContRep π g x).toHilbert = π g x.toHilbert := by rfl

private lemma conjContRep_sphericalCosetSum_eq {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (v : HeightOneSpectrum (𝓞 F)) (α : Fin n → ℂˣ)
    {x₀ : H}
    (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x₀ = x₀)
    (hinv' : ∀ k ∈ localHyperspecialSubgroup F n v,
      conjContRep π (glOfAdicCompletion F n v k) ⟨x₀⟩ = ⟨x₀⟩)
    (ϖ : (v.adicCompletion F)ˣ) (k : Fin n)
    (hfin : Finite (localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k.1 + 1)))
    (hsum : (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1)) =
      (((Ideal.absNorm v.asIdeal : ℂ) ^
        ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
          (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀) :
    (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm (conjContRep π) (glOfAdicCompletion F n v) ⟨x₀⟩ hinv' ϖ (k.1 + 1)) =
      (((Ideal.absNorm v.asIdeal : ℂ) ^
        ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        MvPolynomial.aeval (fun j : Fin n ↦
          (Units.mk0 (star (α j : ℂ)) (star_ne_zero.mpr (α j).ne_zero) : ℂ))
          (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • (⟨x₀⟩ : ConjHilbert H) := by
  apply ConjHilbert.ext
  let ftype := @Fintype.ofFinite _ hfin
  have hterm : ∀ q : localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
      (sphericalCosetTerm (conjContRep π) (glOfAdicCompletion F n v) ⟨x₀⟩ hinv' ϖ
        (k.1 + 1) q).toHilbert =
      sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1) q :=
    fun q ↦ Quotient.inductionOn q fun u ↦ by
      rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, conjContRep_apply_toHilbert]
  let toH : ConjHilbert H →+ H :=
    { toFun := ConjHilbert.toHilbert, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum_to : ((@Finset.univ _ ftype).sum
      (sphericalCosetTerm (conjContRep π) (glOfAdicCompletion F n v) ⟨x₀⟩ hinv' ϖ
        (k.1 + 1))).toHilbert =
      (@Finset.univ _ ftype).sum
        (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv ϖ (k.1 + 1)) :=
    (map_sum toH _ (@Finset.univ _ ftype)).trans (Finset.sum_congr rfl fun q _ ↦ hterm q)
  rw [hsum_to, hsum, toHilbert_smul_complex]
  congr 1
  set e : ℝ := ((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2
  have hreal_star : star (((Ideal.absNorm v.asIdeal : ℂ) ^ (e : ℂ))) =
      ((Ideal.absNorm v.asIdeal : ℂ) ^ (e : ℂ)) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _),
      RCLike.star_def, Complex.conj_ofReal]
  have hesymm_star : star (MvPolynomial.aeval (fun j : Fin n ↦
      (Units.mk0 (star (α j : ℂ)) (star_ne_zero.mpr (α j).ne_zero) : ℂ))
        (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) =
      MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
        (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1)) := by
    simp only [Units.val_mk0, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X,
      star_sum, star_prod, star_star]
  rw [star_mul', hreal_star, hesymm_star, mul_comm]

/-- Unramified Satake parameter transfer to `conjContRep π`: conjugating $\pi$ conjugates its
Satake parameters $\alpha_j \mapsto \overline{\alpha_j}$. -/
theorem hasUnramifiedSatakeParameter_conjContRep {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    {v : HeightOneSpectrum (𝓞 F)} {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α) :
    HasUnramifiedSatakeParameter (conjContRep π) v
      (fun j ↦ Units.mk0 (star (α j : ℂ)) (star_ne_zero.mpr (α j).ne_zero)) := by
  rw [hasUnramifiedSatakeParameter_iff] at hα ⊢
  obtain ⟨x₀, hinv, hx₀, heig⟩ := hα
  have hinv' : ∀ k ∈ localHyperspecialSubgroup F n v,
      conjContRep π (glOfAdicCompletion F n v k) ⟨x₀⟩ = ⟨x₀⟩ :=
    fun k hk ↦ ConjHilbert.ext (hinv k hk)
  refine ⟨⟨x₀⟩, hinv', fun h ↦ hx₀ (congrArg ConjHilbert.toHilbert h), fun ϖ hϖ k ↦ ?_⟩
  obtain ⟨hfin, hsum⟩ := heig ϖ hϖ k
  exact ⟨hfin, conjContRep_sphericalCosetSum_eq π v α hinv hinv' ϖ k hfin hsum⟩

/-- Conjugate unitary cuspidality: if $\pi$ is a unitary cuspidal automorphic representation of
central character $\omega$, then `conjContRep π` is a unitary cuspidal automorphic representation
of central character $\omega⁻¹$. -/
theorem isUnitaryCuspidalAutomorphicRep_conjContRep {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F}
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π) :
    IsUnitaryCuspidalAutomorphicRep ω⁻¹ (conjContRep π) := by
  rcases hπ with ⟨hn, hω, hunit, hsc, hirr, hcent,
    ⟨μQ, W, ι, C, hC, hopen, hfin, hrinv, hdense, hWinv, hinj, heq_r, hWprops, hcusp⟩,
    ⟨S₀, hS₀⟩⟩
  have hω_inv : (ω⁻¹).shift = 0 := by
    rw [HeckeCharacter.shift_eq_zero_iff] at hω ⊢
    intro c
    have hc : ω⁻¹ c = (ω c)⁻¹ := rfl
    rw [hc, Units.val_inv_eq_inv_val, norm_inv, hω c, inv_one]
  refine ⟨hn, hω_inv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ContRepresentation.isUnitary_iff_mem_unitary, ContRepresentation.isUnitary_iff_norm_map]
    have hu := (ContRepresentation.isUnitary_iff_norm_map π).mp
      ((ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit)
    intro g x
    exact hu g x.toHilbert
  · intro x
    exact isometry_ofHilbert.continuous.comp (hsc x.toHilbert)
  · obtain ⟨a, b, hab⟩ := hirr.1
    have hnt : Nontrivial (ConjHilbert H) :=
      ⟨⟨a⟩, ⟨b⟩, fun h ↦ hab (congrArg ConjHilbert.toHilbert h)⟩
    refine ⟨hnt, fun U hU_cl hU_inv ↦ ?_⟩
    let U' : Submodule ℂ H :=
      { carrier := ConjHilbert.toHilbert '' (U : Set (ConjHilbert H))
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          exact ⟨x + y, U.add_mem hx hy, rfl⟩
        zero_mem' := ⟨0, U.zero_mem, rfl⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          refine ⟨star c • x, U.smul_mem (star c) hx, ?_⟩
          simp }
    have hU'_cl : IsClosed (U' : Set H) := by
      have hpre : (U' : Set H) = (ConjHilbert.ofHilbert) ⁻¹' (U : Set (ConjHilbert H)) := by
        ext y
        exact ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y⟩, hy, rfl⟩⟩
      rw [hpre]
      exact hU_cl.preimage isometry_ofHilbert.continuous
    have hU'_inv : ∀ g x, x ∈ U' → π g x ∈ U' := by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨conjContRep π g x, hU_inv g x hx, rfl⟩
    rcases hirr.2 U' hU'_cl hU'_inv with hbot | htop
    · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
      have hx0 : x.toHilbert ∈ (⊥ : Submodule ℂ H) := hbot ▸ ⟨x, hx, rfl⟩
      exact ConjHilbert.ext hx0
    · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
      have hx1 : x.toHilbert ∈ U' := htop.symm ▸ trivial
      rcases hx1 with ⟨y, hy, hyx⟩
      exact ConjHilbert.ext hyx.symm ▸ hy
  · intro z x
    apply ConjHilbert.ext
    change π (Matrix.GeneralLinearGroup.scalar (Fin n) z) x.toHilbert =
      star ((ω⁻¹ (QuotientGroup.mk z) : ℂ)) • x.toHilbert
    rw [hcent z x.toHilbert]
    congr 1
    have hnorm1 : ‖(ω (QuotientGroup.mk z) : ℂ)‖ = 1 := by
      rw [HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero]
    have hinv_z : ω⁻¹ (QuotientGroup.mk z) = (ω (QuotientGroup.mk z))⁻¹ := rfl
    rw [hinv_z, Units.val_inv_eq_inv_val, Complex.inv_eq_conj hnorm1, RCLike.star_def,
      Complex.conj_conj]
  · let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F n)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F n))
    let W' : Submodule ℂ (ConjHilbert H) :=
      { carrier := {x | x.toHilbert ∈ W}
        add_mem' := fun hx hy ↦ W.add_mem hx hy
        zero_mem' := W.zero_mem
        smul_mem' := fun c _ hx ↦ W.smul_mem (star c) hx }
    let ι' : W' →ₗ[ℂ] (GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) :=
      { toFun := fun w g ↦ star (ι ⟨w.1.toHilbert, w.2⟩ g)
        map_add' := fun w₁ w₂ ↦ funext fun g ↦ by
          change star (ι (⟨w₁.1.toHilbert, w₁.2⟩ + ⟨w₂.1.toHilbert, w₂.2⟩) g) = _
          rw [LinearMap.map_add, Pi.add_apply, star_add]
          rfl
        map_smul' := fun c w ↦ funext fun g ↦ by
          change star (ι (star c • ⟨w.1.toHilbert, w.2⟩) g) = c * star (ι ⟨w.1.toHilbert, w.2⟩ g)
          rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, star_mul', star_star] }
    have hdense' : Dense (W' : Set (ConjHilbert H)) := by
      intro x
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hyW, hy⟩ := Metric.mem_closure_iff.mp (hdense x.toHilbert) ε hε
      exact ⟨⟨y⟩, hyW, hy⟩
    refine ⟨μQ, W', ι', C, hC, hopen, hfin, hrinv, hdense',
      fun g w ↦ hWinv g ⟨w.1.toHilbert, w.2⟩, ?_, ?_, ?_, ?_⟩
    · intro w₁ w₂ h
      have h' : ι ⟨w₁.1.toHilbert, w₁.2⟩ = ι ⟨w₂.1.toHilbert, w₂.2⟩ := by
        ext g
        exact star_injective (congrFun h g)
      have hw := hinj h'
      exact Subtype.ext (ConjHilbert.ext (congrArg Subtype.val hw))
    · intro w h g hw'
      change star (ι ⟨π h w.1.toHilbert, hw'⟩ g) = star (ι ⟨w.1.toHilbert, w.2⟩ (g * h))
      rw [heq_r ⟨w.1.toHilbert, w.2⟩ h g hw']
    · intro w
      obtain ⟨hcont_w, hγ_w, hz_w, hinv_w, hint_w, hint_eq_w⟩ :=
        hWprops ⟨w.1.toHilbert, w.2⟩
      have hnorm_eq : (fun g ↦ (‖ι' w g‖ ^ 2 : ℝ)) =
          (fun g ↦ (‖ι ⟨w.1.toHilbert, w.2⟩ g‖ ^ 2 : ℝ)) := by
        funext g
        change (‖star (ι ⟨w.1.toHilbert, w.2⟩ g)‖ ^ 2 : ℝ) = _
        rw [norm_star]
      refine ⟨continuous_star.comp hcont_w,
        fun γ g ↦ congrArg star (hγ_w γ g),
        fun z g ↦ ?_,
        hnorm_eq ▸ hinv_w,
        hnorm_eq ▸ hint_w,
        hnorm_eq ▸ hint_eq_w⟩
      change star (ι ⟨w.1.toHilbert, w.2⟩ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g)) =
        (ω⁻¹ (QuotientGroup.mk z) : ℂ) * star (ι ⟨w.1.toHilbert, w.2⟩ g)
      rw [hz_w z g, star_mul']
      congr 1
      have hnorm1 : ‖(ω (QuotientGroup.mk z) : ℂ)‖ = 1 := by
        rw [HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero]
      have hinv_z : ω⁻¹ (QuotientGroup.mk z) = (ω (QuotientGroup.mk z))⁻¹ := rfl
      rw [hinv_z, Units.val_inv_eq_inv_val, Complex.inv_eq_conj hnorm1, RCLike.star_def]
    · intro P hP
      obtain ⟨μU, hU_open, hU_fin, hU_rinv, hU_zero⟩ := hcusp P hP
      let _ : MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P)) :=
        borel (RightCosetQuotient (rationalUnipotentSubgroup (𝓞 F) F P))
      refine ⟨μU, hU_open, hU_fin, hU_rinv, fun w g ↦ ?_⟩
      have hfun : parabolicConstantTermIntegrand (𝓞 F) F P (ι' w) g =
          fun u ↦ star (parabolicConstantTermIntegrand (𝓞 F) F P
            (ι ⟨w.1.toHilbert, w.2⟩) g u) := by
        funext z
        refine Quotient.inductionOn z fun u ↦ ?_
        obtain ⟨_, hγ_w, _, _, _, _⟩ := hWprops ⟨w.1.toHilbert, w.2⟩
        have hinv1 : IsLeftSubgroupInvariant (rationalUnipotentSubgroup (𝓞 F) F P)
            (fun v ↦ ι' w (v.1 * g)) := by
          rintro _ ⟨u₀, rfl⟩ v
          change star (ι ⟨w.1.toHilbert, w.2⟩ ((rationalGLHom (𝓞 F) F n u₀.1 * v.1) * g)) = _
          rw [mul_assoc, hγ_w]
          rfl
        have hinv2 : IsLeftSubgroupInvariant (rationalUnipotentSubgroup (𝓞 F) F P)
            (fun v ↦ ι ⟨w.1.toHilbert, w.2⟩ (v.1 * g)) := by
          rintro _ ⟨u₀, rfl⟩ v
          change ι ⟨w.1.toHilbert, w.2⟩ ((rationalGLHom (𝓞 F) F n u₀.1 * v.1) * g) = _
          rw [mul_assoc, hγ_w]
        change leftCosetEval _ _ _ = star (leftCosetEval _ _ _)
        rw [leftCosetEval_mk hinv1, leftCosetEval_mk hinv2]
        rfl
      rw [parabolicConstantTerm_def, hfun]
      change ∫ u, (starRingEnd ℂ) (parabolicConstantTermIntegrand (𝓞 F) F P
        (ι ⟨w.1.toHilbert, w.2⟩) g u) ∂μU = 0
      rw [integral_conj, ← parabolicConstantTerm_def, hU_zero ⟨w.1.toHilbert, w.2⟩ g, map_zero]
  · refine ⟨S₀, fun v hv ↦ ?_⟩
    obtain ⟨αv, hαv, hsph_v⟩ := hS₀ v hv
    refine ⟨_, hasUnramifiedSatakeParameter_conjContRep hαv, fun x hinv' ϖ hϖ k ↦ ?_⟩
    have hinv : ∀ k₀ ∈ localHyperspecialSubgroup F n v,
        π (glOfAdicCompletion F n v k₀) x.toHilbert = x.toHilbert :=
      fun k₀ hk₀ ↦ congrArg ConjHilbert.toHilbert (hinv' k₀ hk₀)
    obtain ⟨hfin, hsum⟩ := hsph_v x.toHilbert hinv ϖ hϖ k
    exact ⟨hfin, conjContRep_sphericalCosetSum_eq π v αv hinv hinv' ϖ k hfin hsum⟩

end ConjHilbert

/-! ### 3. Spherical Hecke Eigenspaces and Simultaneous Global Eigenvectors -/

section SimultaneousSpherical

variable {F : Type*} [Field F] [NumberField F]
/-- Closed subspace $H^{K_v} \le H$ of vectors fixed by the local hyperspecial subgroup $K_v =
\mathrm{GL}_n(\mathcal{O}_{F_v})$. -/
private def hyperspecialFixedSubmodule (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) : Submodule ℂ H :=
  ⨅ k : localHyperspecialSubgroup F n v,
    LinearMap.ker ((π (glOfAdicCompletion F n v k.1)).toLinearMap - LinearMap.id)

private lemma mem_hyperspecialFixedSubmodule_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H} {x : H} :
    x ∈ hyperspecialFixedSubmodule n v π ↔
      ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x := by
  rw [hyperspecialFixedSubmodule, Submodule.mem_iInf]
  refine ⟨fun h k hk ↦ sub_eq_zero.mp (h ⟨k, hk⟩), fun h ⟨k, hk⟩ ↦ sub_eq_zero.mpr (h k hk)⟩

private lemma isClosed_hyperspecialFixedSubmodule (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    IsClosed (hyperspecialFixedSubmodule n v π : Set H) := by
  have hset : (hyperspecialFixedSubmodule n v π : Set H) =
      ⋂ k : localHyperspecialSubgroup F n v,
        {x : H | π (glOfAdicCompletion F n v k.1) x - x = 0} := by
    ext x
    simp [hyperspecialFixedSubmodule]
  rw [hset]
  exact isClosed_iInter fun k ↦
    isClosed_eq ((π (glOfAdicCompletion F n v k.1)).continuous.sub continuous_id) continuous_const

/-- Closed spherical Hecke eigenspace $E_v(\pi, \alpha_v) \le H$ of $K_v$-invariant vectors on
which every fundamental spherical Hecke operator acts by the Satake eigenvalue of $\alpha_v$. -/
def sphericalEigenspace (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (αv : Fin n → ℂˣ) : Submodule ℂ H where
  carrier :=
    { x : H |
      ∃ hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x,
        ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin n,
            ∀ hfin : Finite (localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
              (@Finset.univ (localHyperspecialSubgroup F n v ⧸
                  sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
                (@Fintype.ofFinite _ hfin)).sum
                (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
                (((Ideal.absNorm v.asIdeal : ℂ) ^
                  ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (αv j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x }
  zero_mem' := by
    refine ⟨fun k _ ↦ map_zero _, fun ϖ _ k hfin ↦ ?_⟩
    rw [smul_zero]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    refine Quotient.inductionOn q fun u ↦ ?_
    rw [sphericalCosetTerm_mk, map_zero]
  add_mem' := by
    rintro x y ⟨hx_inv, hx_eig⟩ ⟨hy_inv, hy_eig⟩
    have hxy_inv : ∀ k ∈ localHyperspecialSubgroup F n v,
        π (glOfAdicCompletion F n v k) (x + y) = x + y :=
      fun k hk ↦ by rw [map_add, hx_inv k hk, hy_inv k hk]
    refine ⟨hxy_inv, fun ϖ hϖ k hfin ↦ ?_⟩
    have hterm : ∀ q : localHyperspecialSubgroup F n v ⧸
        sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
        sphericalCosetTerm π (glOfAdicCompletion F n v) (x + y) hxy_inv ϖ (k.1 + 1) q =
          sphericalCosetTerm π (glOfAdicCompletion F n v) x hx_inv ϖ (k.1 + 1) q +
          sphericalCosetTerm π (glOfAdicCompletion F n v) y hy_inv ϖ (k.1 + 1) q := by
      intro q
      refine Quotient.inductionOn q fun u ↦ ?_
      rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, sphericalCosetTerm_mk, map_add]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_add_distrib,
      hx_eig ϖ hϖ k hfin, hy_eig ϖ hϖ k hfin, smul_add]
  smul_mem' := by
    rintro c x ⟨hx_inv, hx_eig⟩
    have hcx_inv : ∀ k ∈ localHyperspecialSubgroup F n v,
        π (glOfAdicCompletion F n v k) (c • x) = c • x :=
      fun k hk ↦ by rw [ContinuousLinearMap.map_smul, hx_inv k hk]
    refine ⟨hcx_inv, fun ϖ hϖ k hfin ↦ ?_⟩
    have hterm : ∀ q : localHyperspecialSubgroup F n v ⧸
        sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
        sphericalCosetTerm π (glOfAdicCompletion F n v) (c • x) hcx_inv ϖ (k.1 + 1) q =
          c • sphericalCosetTerm π (glOfAdicCompletion F n v) x hx_inv ϖ (k.1 + 1) q := by
      intro q
      refine Quotient.inductionOn q fun u ↦ ?_
      rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, ContinuousLinearMap.map_smul]
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← Finset.smul_sum, hx_eig ϖ hϖ k hfin,
      smul_comm]

theorem mem_sphericalEigenspace_iff {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    {αv : Fin n → ℂˣ} {x : H} :
    x ∈ sphericalEigenspace n v π αv ↔
      ∃ hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x,
        ∀ (ϖ : (v.adicCompletion F)ˣ), TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin n,
            ∀ hfin : Finite (localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
              (@Finset.univ (localHyperspecialSubgroup F n v ⧸
                  sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
                (@Fintype.ofFinite _ hfin)).sum
                (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
                (((Ideal.absNorm v.asIdeal : ℂ) ^
                  ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (αv j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x := by
  rfl

private lemma isClosed_sphericalEigenspace (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (αv : Fin n → ℂˣ) :
    IsClosed (sphericalEigenspace n v π αv : Set H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x hmem hlim
  have hinv_seq : ∀ m, seq m ∈ hyperspecialFixedSubmodule n v π :=
    fun m ↦ mem_hyperspecialFixedSubmodule_iff.mpr (hmem m).choose
  have hx_fixed : x ∈ hyperspecialFixedSubmodule n v π :=
    (isClosed_hyperspecialFixedSubmodule n v π).mem_of_tendsto hlim
      (Eventually.of_forall hinv_seq)
  have hx_inv := mem_hyperspecialFixedSubmodule_iff.mp hx_fixed
  refine ⟨hx_inv, fun ϖ hϖ k hfin ↦ ?_⟩
  let ftype := @Fintype.ofFinite _ hfin
  choose u_rep hu_rep using fun q : localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k.1 + 1) ↦ Quotient.exists_rep q
  let T_op : H →L[ℂ] H :=
    (@Finset.univ _ ftype).sum fun q ↦
      π (glOfAdicCompletion F n v ((u_rep q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1)))
  have hT_eq : ∀ (z : H) (hz : ∀ k₀ ∈ localHyperspecialSubgroup F n v,
      π (glOfAdicCompletion F n v k₀) z = z),
      (@Finset.univ _ ftype).sum
        (sphericalCosetTerm π (glOfAdicCompletion F n v) z hz ϖ (k.1 + 1)) = T_op z := by
    intro z hz
    rw [sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_lhs => rw [← hu_rep q, sphericalCosetTerm_mk]
  set eig : ℂ := ((Ideal.absNorm v.asIdeal : ℂ) ^
    ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
    MvPolynomial.aeval (fun j : Fin n ↦ (αv j : ℂ)) (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))
  have hseq_eq : ∀ m, T_op (seq m) = eig • (seq m) := by
    intro m
    rw [← hT_eq (seq m) (hmem m).choose]
    exact (hmem m).choose_spec ϖ hϖ k hfin
  have ht1 : Tendsto (fun m ↦ T_op (seq m)) atTop (𝓝 (T_op x)) :=
    (T_op.continuous.tendsto x).comp hlim
  have ht2 : Tendsto (fun m ↦ eig • seq m) atTop (𝓝 (eig • x)) :=
    hlim.const_smul eig
  rw [hT_eq x hx_inv]
  exact tendsto_nhds_unique ht1 (ht2.congr fun m ↦ (hseq_eq m).symm)

private lemma ne_bot_sphericalEigenspace_of_hasUnramifiedSatakeParameter
    {n : ℕ} {v : HeightOneSpectrum (𝓞 F)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    {αv : Fin n → ℂˣ} (hα : HasUnramifiedSatakeParameter π v αv) :
    sphericalEigenspace n v π αv ≠ ⊥ := by
  rw [hasUnramifiedSatakeParameter_iff] at hα
  obtain ⟨x₀, hinv, hx₀, heig⟩ := hα
  intro hbot
  apply hx₀
  have hmem : x₀ ∈ sphericalEigenspace n v π αv := by
    refine ⟨hinv, fun ϖ hϖ k hfin ↦ ?_⟩
    obtain ⟨hfin₀, hsum⟩ := heig ϖ hϖ k
    have heq : @Fintype.ofFinite _ hfin = @Fintype.ofFinite _ hfin₀ := Subsingleton.elim _ _
    rwa [heq]
  rwa [hbot, Submodule.mem_bot] at hmem

/-- Extraction of the $v$-component of an adelic matrix $g \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
@[expose]
def adicComponentGL (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    GL (Fin n) (AdeleRing (𝓞 F) F) →* GL (Fin n) (v.adicCompletion F) :=
  Matrix.GeneralLinearGroup.map
    ((RestrictedProduct.evalRingHom _ v).comp (RingHom.snd _ _))

/-- Subgroup $G^{(v)} \le \mathrm{GL}_n(\mathbb{A}_F)$ of matrices whose $v$-component is $I_n$. -/
private def awayFromPlaceSubgroup (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) :=
  (adicComponentGL n v).ker

private lemma awayFromPlace_comm_glOfAdic (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (g₂ : GL (Fin n) (AdeleRing (𝓞 F) F)) (hg₂ : g₂ ∈ awayFromPlaceSubgroup n v)
    (g₁ : GL (Fin n) (v.adicCompletion F)) :
    glOfAdicCompletion F n v g₁ * g₂ = g₂ * glOfAdicCompletion F n v g₁ := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun u ↦ ?_)
  · let proj_inf : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    change proj_inf ((glOfAdicCompletion F n v g₁ * g₂).val i j) =
      proj_inf ((g₂ * glOfAdicCompletion F n v g₁).val i j)
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        proj_inf ((A * B) i j) = (A.map proj_inf * B.map proj_inf) i j := by
      simp [Matrix.mul_apply]
    have hv1 : (glOfAdicCompletion F n v g₁).val.map proj_inf = 1 :=
      (glOfAdicCompletion_def F n v g₁).1
    rw [Units.val_mul, Units.val_mul, hmap, hmap, hv1, Matrix.one_mul, Matrix.mul_one]
  · let proj_u : AdeleRing (𝓞 F) F →+* u.adicCompletion F :=
      (RestrictedProduct.evalRingHom _ u).comp (RingHom.snd _ _)
    change proj_u ((glOfAdicCompletion F n v g₁ * g₂).val i j) =
      proj_u ((g₂ * glOfAdicCompletion F n v g₁).val i j)
    have hmap (A B : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
        proj_u ((A * B) i j) = (A.map proj_u * B.map proj_u) i j := by
      simp [Matrix.mul_apply]
    rw [Units.val_mul, Units.val_mul, hmap, hmap]
    by_cases huv : u = v
    · subst huv
      have hg₂1 : g₂.val.map proj_u = 1 := congrArg Units.val hg₂
      rw [hg₂1, Matrix.mul_one, Matrix.one_mul]
    · have hv1 : (glOfAdicCompletion F n v g₁).val.map proj_u = 1 :=
        glOfAdicCompletion_val_snd_of_ne F n huv g₁
      rw [hv1, Matrix.one_mul, Matrix.mul_one]

private lemma factor_place_and_away (n : ℕ) (v : HeightOneSpectrum (𝓞 F))
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ (g₁ : GL (Fin n) (v.adicCompletion F)) (g₂ : GL (Fin n) (AdeleRing (𝓞 F) F)),
      g₂ ∈ awayFromPlaceSubgroup n v ∧ g = glOfAdicCompletion F n v g₁ * g₂ := by
  let g₁ := adicComponentGL n v g
  let g₂ := (glOfAdicCompletion F n v g₁)⁻¹ * g
  have hcomp : adicComponentGL n v (glOfAdicCompletion F n v g₁) = g₁ := by
    apply Units.ext
    exact (glOfAdicCompletion_def F n v g₁).2
  have hg₂ : g₂ ∈ awayFromPlaceSubgroup n v := by
    change adicComponentGL n v ((glOfAdicCompletion F n v g₁)⁻¹ * g) = 1
    rw [map_mul, map_inv, hcomp]
    exact inv_mul_cancel g₁
  exact ⟨g₁, g₂, hg₂, by simp [g₂]⟩

private lemma commuting_subspace_intersection_ne_bot
    {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ G H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {G₁ G₂ : Subgroup G} (hfac : ∀ g : G, ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂)
    {E' E₁ : Submodule ℂ H}
    (hE'_cl : IsClosed (E' : Set H))
    (hE'_ne : E' ≠ ⊥) (hE₁_ne : E₁ ≠ ⊥)
    (hE'_G₁ : ∀ g₁ ∈ G₁, ∀ x ∈ E', π g₁ x ∈ E')
    (hE₁_G₂ : ∀ g₂ ∈ G₂, ∀ x ∈ E₁, π g₂ x ∈ E₁)
    (hE₁_proj : ∀ x ∈ E₁, ∀ y ∈ E', ∀ z ∈ E'ᗮ, x = y + z → y ∈ E₁) :
    (E' ⊓ E₁ : Submodule ℂ H) ≠ ⊥ := by
  have _ : E'.HasOrthogonalProjection :=
    @Submodule.HasOrthogonalProjection.ofCompleteSpace _ _ _ _ _ E'
      (completeSpace_coe_iff_isComplete.mpr hE'_cl.isComplete)
  have hE'perp_G₁ : ∀ g₁ ∈ G₁, ∀ z ∈ E'ᗮ, π g₁ z ∈ E'ᗮ := by
    intro g₁ hg₁ z hz w hw
    have hu := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
    have hinv : π g₁ (π g₁⁻¹ w) = w := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        mul_inv_cancel, map_one]
      rfl
    have hw' : π g₁⁻¹ w ∈ E' := hE'_G₁ g₁⁻¹ (G₁.inv_mem hg₁) w hw
    calc ⟪w, π g₁ z⟫_ℂ
        = ⟪π g₁ (π g₁⁻¹ w), π g₁ z⟫_ℂ := by rw [hinv]
      _ = ⟪π g₁⁻¹ w, z⟫_ℂ := hu.inner_map_map g₁ _ z
      _ = 0 := hz (π g₁⁻¹ w) hw'
  have hnot_le : ¬ E₁ ≤ E'ᗮ := by
    intro hle
    obtain ⟨x₁, hx₁E, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE₁_ne
    let O : Submodule ℂ H := Submodule.span ℂ (Set.range fun g : G ↦ π g x₁)
    let O_cl : Submodule ℂ H := O.topologicalClosure
    have hO_le : O_cl ≤ E'ᗮ := by
      refine O.topologicalClosure_minimal ?_ E'.isClosed_orthogonal
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := hfac g
      dsimp only
      rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hE'perp_G₁ g₁ hg₁ (π g₂ x₁) (hle (hE₁_G₂ g₂ hg₂ x₁ hx₁E))
    have hO_inv : ∀ g x, x ∈ O_cl → π g x ∈ O_cl := by
      intro g x hx
      have hmap_le : (π g) '' (O : Set H) ⊆ (O : Set H) := by
        rintro _ ⟨y, hy, rfl⟩
        have hy' : (π g).toLinearMap y ∈ O.map (π g).toLinearMap := ⟨y, hy, rfl⟩
        have hsub : O.map (π g).toLinearMap ≤ O := by
          rw [Submodule.map_span_le]
          rintro _ ⟨h, rfl⟩
          refine Submodule.subset_span ⟨g * h, ?_⟩
          dsimp only
          rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
          rfl
        exact hsub hy'
      have himg : π g x ∈ closure ((π g) '' (O : Set H)) :=
        (π g).continuous.continuousOn.image_closure ⟨x, hx, rfl⟩
      exact closure_mono hmap_le himg
    rcases hirr.2 O_cl O.isClosed_topologicalClosure hO_inv with hbot | htop
    · apply hx₁0
      have hx_in_O : x₁ ∈ O_cl := O.le_topologicalClosure
        (Submodule.subset_span ⟨1, by simp⟩)
      rwa [hbot, Submodule.mem_bot] at hx_in_O
    · rw [htop] at hO_le
      have hperp_top : E'ᗮ = ⊤ := top_le_iff.mp hO_le
      have hE'_bot : E' = ⊥ := by
        rw [← E'.orthogonal_orthogonal, hperp_top, Submodule.top_orthogonal_eq_bot]
      exact hE'_ne hE'_bot
  have hex : ∃ x₁ ∈ E₁, x₁ ∉ E'ᗮ := by
    by_contra hall
    push Not at hall
    exact hnot_le hall
  obtain ⟨x₁, hx₁, hx₁_not⟩ := hex
  obtain ⟨y, hy, z, hz, rfl⟩ := E'.exists_add_mem_mem_orthogonal x₁
  have hy0 : y ≠ 0 := fun hy0 ↦ hx₁_not (by simpa [hy0] using hz)
  have hy1 : y ∈ E₁ := hE₁_proj (y + z) hx₁ y hy z hz rfl
  intro hbot
  have hy_bot : y ∈ (⊥ : Submodule ℂ H) := hbot ▸ ⟨hy, hy1⟩
  exact hy0 ((Submodule.mem_bot ℂ).mp hy_bot)

/-- Subgroup $K^T \le \mathrm{GL}_n(\mathbb{A}_F)$ of elements equal to $I_n$ at archimedean places
and at all $v \in T$, and lying in $\mathrm{GL}_n(\mathcal{O}_{F_v})$ at all $v \notin T$. -/
private def hyperspecialAwaySubgroup (n : ℕ) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) where
  carrier :=
    { k | k.val.map Prod.fst = 1 ∧ (k⁻¹).val.map Prod.fst = 1 ∧
      (∀ v ∈ T, adicComponentGL n v k = 1) ∧
      (∀ v ∉ T, adicComponentGL n v k ∈ localHyperspecialSubgroup F n v) }
  one_mem' := by
    let p1 : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    have h1 : (1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)).map p1 = 1 :=
      Matrix.map_one p1 (map_zero p1) (map_one p1)
    refine ⟨h1, ?_, fun v _ ↦ map_one _, fun v _ ↦ ?_⟩
    · rw [inv_one]
      exact h1
    · rw [map_one]
      exact Subgroup.one_mem _
  mul_mem' := by
    let p1 : AdeleRing (𝓞 F) F →+* InfiniteAdeleRing F := RingHom.fst _ _
    rintro a b ⟨ha1, ha1i, haT, haN⟩ ⟨hb1, hb1i, hbT, hbN⟩
    refine ⟨by
        have h : (a.val * b.val).map p1 = a.val.map p1 * b.val.map p1 := Matrix.map_mul
        change (a.val * b.val).map p1 = 1
        rw [h]
        change a.val.map Prod.fst * b.val.map Prod.fst = 1
        rw [ha1, hb1, mul_one],
      by
        have h : ((b⁻¹).val * (a⁻¹).val).map p1 = (b⁻¹).val.map p1 * (a⁻¹).val.map p1 :=
          Matrix.map_mul
        change ((b⁻¹).val * (a⁻¹).val).map p1 = 1
        rw [h]
        change (b⁻¹).val.map Prod.fst * (a⁻¹).val.map Prod.fst = 1
        rw [hb1i, ha1i, mul_one],
      fun v hv ↦ by rw [map_mul, haT v hv, hbT v hv, mul_one],
      fun v hv ↦ ?_⟩
    rw [map_mul]
    exact Subgroup.mul_mem _ (haN v hv) (hbN v hv)
  inv_mem' := by
    rintro a ⟨ha1, ha1i, haT, haN⟩
    refine ⟨ha1i, ha1, fun v hv ↦ by rw [map_inv, haT v hv, inv_one], fun v hv ↦ ?_⟩
    rw [map_inv]
    exact Subgroup.inv_mem _ (haN v hv)

private lemma glOfAdicCompletion_mem_hyperspecialAway {n : ℕ}
    {T : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ T)
    {k : GL (Fin n) (v.adicCompletion F)} (hk : k ∈ localHyperspecialSubgroup F n v) :
    glOfAdicCompletion F n v k ∈ hyperspecialAwaySubgroup n T := by
  refine ⟨(glOfAdicCompletion_def F n v k).1, ?_, fun w hw ↦ ?_, fun w _ ↦ ?_⟩
  · rw [← map_inv]
    exact (glOfAdicCompletion_def F n v k⁻¹).1
  · have hvw : w ≠ v := fun h ↦ hv (h ▸ hw)
    apply Units.ext
    exact glOfAdicCompletion_val_snd_of_ne F n hvw k
  · by_cases hwv : w = v
    · subst hwv
      have heq : adicComponentGL n w (glOfAdicCompletion F n w k) = k :=
        Units.ext (glOfAdicCompletion_def F n w k).2
      rwa [heq]
    · have h1 : adicComponentGL n w (glOfAdicCompletion F n v k) = 1 :=
        Units.ext (glOfAdicCompletion_val_snd_of_ne F n hwv k)
      rw [h1]
      exact Subgroup.one_mem _

private lemma exists_hyperspecialAway_subset_nhds_one (n : ℕ)
    {U : Set (GL (Fin n) (AdeleRing (𝓞 F) F))} (hU : U ∈ 𝓝 1) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)),
      (hyperspecialAwaySubgroup n T : Set (GL (Fin n) (AdeleRing (𝓞 F) F))) ⊆ U := by
  classical
  let emb : GL (Fin n) (AdeleRing (𝓞 F) F) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) ×
        Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun g ↦ (g.val, (g⁻¹).val)
  have hemb : Topology.IsInducing emb := by
    let hhomeo := (Homeomorph.refl (Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).prodCongr
      (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F))).symm
    have hcomp : emb = hhomeo ∘ Units.embedProduct _ := by
      funext g
      rfl
    rw [hcomp]
    exact hhomeo.isInducing.comp Units.isInducing_embedProduct
  rw [hemb.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_prod_eq, mem_prod_iff] at hV
  obtain ⟨V₁, hV₁, V₂, hV₂, hVprod⟩ := hV
  let flatToMat : (∀ v : HeightOneSpectrum (𝓞 F),
      Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) →
      Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F) :=
    fun M i j ↦ ((1 : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F)) i j,
      RestrictedProduct.structureMap _ _ _ fun v ↦ M v i j)
  have hcont_flat : Continuous flatToMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ Continuous.prodMk continuous_const ?_
    refine RestrictedProduct.isEmbedding_structureMap.continuous.comp ?_
    exact continuous_pi fun v ↦
      (continuous_apply j).comp ((continuous_apply i).comp (continuous_apply v))
  let F_one : ∀ v : HeightOneSpectrum (𝓞 F),
      Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) := fun _ ↦ 1
  have hF_one : flatToMat F_one = 1 := by
    refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v ↦ ?_)
    · by_cases hij : i = j
      · subst hij
        simp [flatToMat]
      · simp [flatToMat, Matrix.one_apply_ne hij]
    · change ((1 : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F)) i j : v.adicCompletion F) =
        ((1 : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) i j).2 v
      by_cases hij : i = j
      · subst hij
        simp
      · simp [Matrix.one_apply_ne hij]
  have hflat_nhds : flatToMat ⁻¹' (V₁ ∩ V₂) ∈ 𝓝 F_one :=
    hcont_flat.continuousAt (hF_one ▸ Filter.inter_mem hV₁ hV₂)
  rw [nhds_pi, Filter.mem_pi'] at hflat_nhds
  obtain ⟨T, U_T, hU_T, hT_sub⟩ := hflat_nhds
  refine ⟨T, fun k hk ↦ ?_⟩
  rcases hk with ⟨hk_fst, hki_fst, hk_T, hk_notT⟩
  have hmem_int : ∀ (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)),
      g₀.val.map Prod.fst = 1 →
      (∀ v ∈ T, adicComponentGL n v g₀ = 1) →
      (∀ v ∉ T, adicComponentGL n v g₀ ∈ localHyperspecialSubgroup F n v) →
      g₀.val ∈ V₁ ∩ V₂ := by
    intro g₀ hg_fst hg_T hg_notT
    have hg_notT' : ∀ v ∉ T, ∃ M : GL (Fin n) (v.adicCompletionIntegers F),
        Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype M =
          adicComponentGL n v g₀ := by
      intro v hv
      have hm := hg_notT v hv
      rw [localHyperspecialSubgroup_def] at hm
      exact hm
    choose M_notT hM_notT using hg_notT'
    let M_g : ∀ v : HeightOneSpectrum (𝓞 F),
        Matrix (Fin n) (Fin n) (v.adicCompletionIntegers F) :=
      fun v ↦ if hv : v ∈ T then 1 else (M_notT v hv).val
    have hMg_mem : M_g ∈ Set.pi T U_T := by
      intro v hv
      have hvT : v ∈ T := Finset.mem_coe.mp hv
      have hMg_v : M_g v = F_one v := dite_eq_left_iff.mpr fun h ↦ absurd hvT h
      rw [hMg_v]
      exact mem_of_mem_nhds (hU_T v)
    have hMg_eq : flatToMat M_g = g₀.val := by
      refine Matrix.ext fun i j ↦ Prod.ext ?_ (FiniteAdeleRing.ext F fun v ↦ ?_)
      · have h1 := congrFun (congrFun hg_fst i) j
        rw [Matrix.map_apply] at h1
        exact h1.symm
      · change (M_g v i j : v.adicCompletion F) = (adicComponentGL n v g₀).val i j
        by_cases hv : v ∈ T
        · simp only [M_g, hv, ↓reduceDIte]
          rw [hg_T v hv, Units.val_one]
          by_cases hij : i = j
          · subst hij
            rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
            rfl
          · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
            rfl
        · simp only [M_g, hv, ↓reduceDIte]
          rw [← hM_notT v hv]
          rfl
    rw [← hMg_eq]
    exact hT_sub hMg_mem
  have hk_in : k.val ∈ V₁ ∩ V₂ := hmem_int k hk_fst hk_T hk_notT
  have hki_notT : ∀ v ∉ T, adicComponentGL n v k⁻¹ ∈ localHyperspecialSubgroup F n v := by
    intro v hv
    rw [map_inv]
    exact Subgroup.inv_mem _ (hk_notT v hv)
  have hki_in : (k⁻¹).val ∈ V₁ ∩ V₂ := hmem_int k⁻¹ hki_fst
    (fun v hv ↦ by rw [map_inv, hk_T v hv, inv_one]) hki_notT
  exact hVU (hVprod ⟨hk_in.1, hki_in.2⟩)

/-- **Global Simultaneous Spherical Eigenvector**: for every unitary, strongly continuous,
topologically irreducible representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ on a Hilbert space
$H$ whose $K_v$-invariants carry scalar spherical Hecke eigenvalues outside $S_0$, and every finite
set $S$ outside which $\pi$ has unramified Satake parameters $\alpha_v$, there exists a nonzero
vector $y_0 \in H \setminus \{0\}$ lying simultaneously in `sphericalEigenspace n v π (α v)` for
all $v \notin S$. -/
theorem exists_simultaneous_spherical_eigenvector {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (hunit : ∀ g, π g ∈ unitary (H →L[ℂ] H))
    (hsc : ∀ x : H, Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ π g x))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {S₀ : Finset (HeightOneSpectrum (𝓞 F))}
    (hsph : ∀ v ∉ S₀,
      ∃ α₀ : Fin n → ℂˣ,
        HasUnramifiedSatakeParameter π v α₀ ∧
        ∀ (x : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v,
            π (glOfAdicCompletion F n v k) x = x)
          (ϖ : (v.adicCompletion F)ˣ),
          TauCeti.IsUniformizer (v.adicCompletion F) ϖ →
          ∀ k : Fin n,
            ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
                sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
              (@Finset.univ (localHyperspecialSubgroup F n v ⧸
                  sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
                (@Fintype.ofFinite _ hfin)).sum
                (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
                (((Ideal.absNorm v.asIdeal : ℂ) ^
                  ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  MvPolynomial.aeval (fun j : Fin n ↦ (α₀ j : ℂ))
                    (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin n → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter π v (α v)) :
    ∃ y₀ : H, y₀ ≠ 0 ∧ ∀ v ∉ S, y₀ ∈ sphericalEigenspace n v π (α v) := by
  classical
  have _ : Nontrivial H := hirr.1
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hnhds : {g : GL (Fin n) (AdeleRing (𝓞 F) F) | ‖π g v₀ - v₀‖ < ‖v₀‖ / 2} ∈ 𝓝 1 := by
    have hcont : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ ‖π g v₀ - v₀‖) :=
      continuous_norm.comp ((hsc v₀).sub continuous_const)
    have h0 : ‖π 1 v₀ - v₀‖ < ‖v₀‖ / 2 := by
      rw [map_one]
      change ‖v₀ - v₀‖ < ‖v₀‖ / 2
      rw [sub_self, norm_zero]
      linarith
    exact hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
  obtain ⟨T, hT_sub⟩ := exists_hyperspecialAway_subset_nhds_one n hnhds
  let orb : Set H := Set.range fun k : hyperspecialAwaySubgroup n T ↦ π k.1 v₀
  let C_set : Set H := closure (convexHull ℝ orb)
  have hC_ne : C_set.Nonempty := by
    refine ⟨v₀, subset_closure (subset_convexHull ℝ orb ⟨1, ?_⟩)⟩
    dsimp only
    rw [Subgroup.coe_one, map_one]
    rfl
  have hC_comp : IsComplete C_set := isClosed_closure.isComplete
  have hC_conv : Convex ℝ C_set := (convex_convexHull ℝ orb).closure
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hC_ne hC_comp hC_conv 0
  have hz₀_norm : ‖z₀‖ = ⨅ w : C_set, ‖(w : H)‖ := by
    simpa only [zero_sub, norm_neg] using hz₀_min
  have hu := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hunit
  have horb_re : ∀ w ∈ orb, ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪w, v₀⟫_ℂ := by
    rintro _ ⟨k, rfl⟩
    have hdist : ‖π k.1 v₀ - v₀‖ ≤ ‖v₀‖ / 2 := le_of_lt (hT_sub k.2)
    have hsq : ‖π k.1 v₀ - v₀‖ ^ 2 ≤ (‖v₀‖ / 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdist 2
    have hnorm_k : ‖π k.1 v₀‖ = ‖v₀‖ := hu.norm_map k.1 v₀
    have hexp : ‖π k.1 v₀ - v₀‖ ^ 2 =
        ‖π k.1 v₀‖ ^ 2 - 2 * RCLike.re ⟪π k.1 v₀, v₀⟫_ℂ + ‖v₀‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact @real_inner_sub_sub_self H _ _ (π k.1 v₀) v₀
    have hdiv : (‖v₀‖ / 2) ^ 2 = ‖v₀‖ ^ 2 / 4 := by ring
    rw [hexp, hnorm_k, hdiv] at hsq
    change ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪π k.1 v₀, v₀⟫_ℂ
    linarith [sq_nonneg ‖v₀‖]
  have hC_re : C_set ⊆ {w : H | ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪w, v₀⟫_ℂ} := by
    have hhalf_cl : IsClosed {w : H | ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪w, v₀⟫_ℂ} :=
      isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_id.inner continuous_const))
    have hhalf_conv : Convex ℝ {w : H | ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪w, v₀⟫_ℂ} := by
      intro x hx y hy a b ha hb hab
      change ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪a • x + b • y, v₀⟫_ℂ
      have hlin : RCLike.re ⟪a • x + b • y, v₀⟫_ℂ =
          a * RCLike.re ⟪x, v₀⟫_ℂ + b * RCLike.re ⟪y, v₀⟫_ℂ := by
        change RCLike.re ⟪(a : ℂ) • x + (b : ℂ) • y, v₀⟫_ℂ = _
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp
      have hx' : ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪x, v₀⟫_ℂ := hx
      have hy' : ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪y, v₀⟫_ℂ := hy
      rw [hlin]
      nlinarith
    exact closure_minimal (convexHull_min horb_re hhalf_conv) hhalf_cl
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    have hre : ‖v₀‖ ^ 2 / 2 ≤ RCLike.re ⟪z₀, v₀⟫_ℂ := hC_re hz₀_mem
    rw [h0, inner_zero_left, map_zero] at hre
    linarith [pow_pos hv₀_pos 2]
  have hz₀_uniq : ∀ w ∈ C_set, ‖w‖ = ‖z₀‖ → w = z₀ := by
    intro w hw hwnorm
    have hmid_mem : (1 / 2 : ℝ) • (w + z₀) ∈ C_set := by
      rw [smul_add]
      exact hC_conv hw hz₀_mem (by norm_num) (by norm_num) (by norm_num)
    have hmid_le : ‖z₀‖ ≤ ‖(1 / 2 : ℝ) • (w + z₀)‖ := by
      rw [hz₀_norm]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (⟨(1 / 2 : ℝ) • (w + z₀), hmid_mem⟩ : C_set)
    have hpara : ‖w + z₀‖ * ‖w + z₀‖ + ‖w - z₀‖ * ‖w - z₀‖ =
        2 * (‖w‖ * ‖w‖ + ‖z₀‖ * ‖z₀‖) :=
      parallelogram_law_with_norm_mul ℝ w z₀
    have hmid_norm : ‖w + z₀‖ = 2 * ‖(1 / 2 : ℝ) • (w + z₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring
    have hdiff0 : ‖w - z₀‖ * ‖w - z₀‖ ≤ 0 := by
      nlinarith [norm_nonneg z₀, norm_nonneg (w - z₀)]
    have hnorm0 : ‖w - z₀‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (w - z₀)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have hz₀_KT : ∀ k : hyperspecialAwaySubgroup n T, π k.1 z₀ = z₀ := by
    intro k
    have hk_orb : (π k.1) '' orb ⊆ orb := by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨k * h, ?_⟩
      dsimp only
      rw [Subgroup.coe_mul, map_mul, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
    have hk_conv : (π k.1) '' convexHull ℝ orb ⊆ convexHull ℝ orb := by
      have hlin : (π k.1).restrictScalars ℝ '' convexHull ℝ orb =
          convexHull ℝ ((π k.1).restrictScalars ℝ '' orb) :=
        ((π k.1).restrictScalars ℝ).toLinearMap.image_convexHull orb
      change (π k.1).restrictScalars ℝ '' convexHull ℝ orb ⊆ convexHull ℝ orb
      rw [hlin]
      exact convexHull_mono hk_orb
    have hk_C : π k.1 z₀ ∈ C_set :=
      closure_mono hk_conv ((π k.1).continuous.continuousOn.image_closure ⟨z₀, hz₀_mem, rfl⟩)
    exact hz₀_uniq (π k.1 z₀) hk_C (hu.norm_map k.1 z₀)
  let S₁ : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ S₀ ∪ T
  have hz₀_S₁ : ∀ v ∉ S₁, z₀ ∈ sphericalEigenspace n v π (α v) := by
    intro v hvS₁
    have hvS : v ∉ S := fun h ↦ hvS₁ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvS₀ : v ∉ S₀ := fun h ↦ hvS₁ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hvT : v ∉ T := fun h ↦ hvS₁ (Finset.mem_union_right _ h)
    have hz₀_Kv : ∀ k ∈ localHyperspecialSubgroup F n v,
        π (glOfAdicCompletion F n v k) z₀ = z₀ :=
      fun k hk ↦ hz₀_KT ⟨glOfAdicCompletion F n v k,
        glOfAdicCompletion_mem_hyperspecialAway hvT hk⟩
    obtain ⟨x_v, hx_inv, hx_ne, hx_eig⟩ :=
      (hasUnramifiedSatakeParameter_iff π v (α v)).mp (hα v hvS)
    obtain ⟨α₀, -, hα₀_all⟩ := hsph v hvS₀
    refine ⟨hz₀_Kv, fun ϖ hϖ k hfin ↦ ?_⟩
    obtain ⟨hfin₁, hsum₁⟩ := hx_eig ϖ hϖ k
    obtain ⟨hfin₂, hsum₂⟩ := hα₀_all x_v hx_inv ϖ hϖ k
    obtain ⟨hfin₃, hsum₃⟩ := hα₀_all z₀ hz₀_Kv ϖ hϖ k
    have hf1 : @Fintype.ofFinite _ hfin₁ = @Fintype.ofFinite _ hfin := Subsingleton.elim _ _
    have hf2 : @Fintype.ofFinite _ hfin₂ = @Fintype.ofFinite _ hfin := Subsingleton.elim _ _
    have hf3 : @Fintype.ofFinite _ hfin₃ = @Fintype.ofFinite _ hfin := Subsingleton.elim _ _
    rw [hf1] at hsum₁
    rw [hf2] at hsum₂
    rw [hf3] at hsum₃
    have heig_eq := smul_left_injective ℂ hx_ne (hsum₂.symm.trans hsum₁)
    rwa [heig_eq] at hsum₃
  let E_away : Finset (HeightOneSpectrum (𝓞 F)) → Submodule ℂ H :=
    fun R ↦ ⨅ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ R), sphericalEigenspace n v π (α v)
  have hclosed_away : ∀ R, IsClosed (E_away R : Set H) := by
    intro R
    have hset : (E_away R : Set H) =
        ⋂ (v : HeightOneSpectrum (𝓞 F)) (_ : v ∉ R),
          (sphericalEigenspace n v π (α v) : Set H) := by
      ext x
      simp [E_away]
    rw [hset]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
      isClosed_sphericalEigenspace n v π (α v)
  have hbase : E_away S₁ ≠ ⊥ := by
    intro hbot
    apply hz₀_ne
    have hmem : z₀ ∈ E_away S₁ := by
      rw [Submodule.mem_iInf]
      intro v
      rw [Submodule.mem_iInf]
      intro hv
      exact hz₀_S₁ v hv
    rwa [hbot, Submodule.mem_bot] at hmem
  have hstep : ∀ (D : Finset (HeightOneSpectrum (𝓞 F))),
      Disjoint D S → E_away (S ∪ D) ≠ ⊥ → E_away S ≠ ⊥ := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro _ hne
      simpa using hne
    | insert v₁ D₀ hv₁D ih =>
      intro hdisj hne_ins
      have hv₁S : v₁ ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v₁ D₀)
      have hdisj₀ : Disjoint D₀ S :=
        Finset.disjoint_of_subset_left (Finset.subset_insert v₁ D₀) hdisj
      apply ih hdisj₀
      set R₀ := S ∪ D₀
      have hv₁R₀ : v₁ ∉ R₀ := by
        simp [R₀, hv₁S, hv₁D]
      have hsup_eq : E_away (S ∪ insert v₁ D₀) ⊓ sphericalEigenspace n v₁ π (α v₁) =
          E_away R₀ := by
        ext x
        simp only [Submodule.mem_inf, E_away, Submodule.mem_iInf, Finset.union_insert,
          Finset.mem_insert, not_or]
        refine ⟨fun ⟨h1, h2⟩ v hv ↦ ?_, fun h ↦ ⟨fun v hv ↦ h v hv.2, h v₁ hv₁R₀⟩⟩
        by_cases hvv₁ : v = v₁
        · exact hvv₁ ▸ h2
        · exact h1 v ⟨hvv₁, hv⟩
      rw [← hsup_eq]
      let G₁ := (glOfAdicCompletion F n v₁).range
      let G₂ := awayFromPlaceSubgroup n v₁
      have hfac : ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F),
          ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, g = g₁ * g₂ := by
        intro g
        obtain ⟨g₁, g₂, hg₂, hg⟩ := factor_place_and_away n v₁ g
        exact ⟨glOfAdicCompletion F n v₁ g₁, ⟨g₁, rfl⟩, g₂, hg₂, hg⟩
      have hcomm_mem : ∀ {w : HeightOneSpectrum (𝓞 F)} {αw : Fin n → ℂˣ}
          {g : GL (Fin n) (AdeleRing (𝓞 F) F)},
          (∀ k : GL (Fin n) (w.adicCompletion F),
            glOfAdicCompletion F n w k * g = g * glOfAdicCompletion F n w k) →
          ∀ {x : H}, x ∈ sphericalEigenspace n w π αw → π g x ∈ sphericalEigenspace n w π αw := by
        intro w αw g hcomm x ⟨hx_inv, hx_eig⟩
        have hgx_inv : ∀ k ∈ localHyperspecialSubgroup F n w,
            π (glOfAdicCompletion F n w k) (π g x) = π g x := fun k hk ↦ by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
            hcomm k, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
            hx_inv k hk]
        refine ⟨hgx_inv, fun ϖ hϖ k hfin ↦ ?_⟩
        have hterm : ∀ q : localHyperspecialSubgroup F n w ⧸
            sphericalDoubleCosetStab F n w ϖ (k.1 + 1),
            sphericalCosetTerm π (glOfAdicCompletion F n w) (π g x) hgx_inv ϖ (k.1 + 1) q =
              π g (sphericalCosetTerm π (glOfAdicCompletion F n w) x hx_inv ϖ (k.1 + 1) q) :=
          fun q ↦ Quotient.inductionOn q fun u ↦ by
            simp only [sphericalCosetTerm_mk, ← ContinuousLinearMap.comp_apply,
              ← ContinuousLinearMap.mul_def, ← map_mul]
            rw [hcomm]
        rw [Finset.sum_congr rfl fun q _ ↦ hterm q, ← map_sum (π g), hx_eig ϖ hϖ k hfin,
          ContinuousLinearMap.map_smul]
      have hE'_G₁ : ∀ g₁ ∈ G₁, ∀ x ∈ E_away (S ∪ insert v₁ D₀),
          π g₁ x ∈ E_away (S ∪ insert v₁ D₀) := by
        rintro _ ⟨h₁, rfl⟩ x hx
        simp only [E_away, Submodule.mem_iInf] at hx ⊢
        intro w hw
        have hwv₁ : w ≠ v₁ := fun heq ↦ hw (by simp [heq])
        exact hcomm_mem
          (fun k ↦ AdelicRankinSelberg.QuotientHaar.glOfAdicCompletion_comm_of_ne hwv₁ k h₁)
          (hx w hw)
      have hE₁_G₂ : ∀ g₂ ∈ G₂, ∀ x ∈ sphericalEigenspace n v₁ π (α v₁),
          π g₂ x ∈ sphericalEigenspace n v₁ π (α v₁) :=
        fun g₂ hg₂ _ hx ↦ hcomm_mem (awayFromPlace_comm_glOfAdic n v₁ g₂ hg₂) hx
      have hE'perp_op : ∀ (h₁ : GL (Fin n) (v₁.adicCompletion F))
          (z : H), z ∈ (E_away (S ∪ insert v₁ D₀))ᗮ →
          π (glOfAdicCompletion F n v₁ h₁) z ∈ (E_away (S ∪ insert v₁ D₀))ᗮ := by
        intro h₁ z hz w hw
        have hinv_op : π (glOfAdicCompletion F n v₁ h₁)
            (π (glOfAdicCompletion F n v₁ h₁⁻¹) w) = w := by
          rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
            ← map_mul, mul_inv_cancel, map_one, map_one]
          rfl
        rw [← hinv_op, hu.inner_map_map]
        exact hz _ (hE'_G₁ _ ⟨h₁⁻¹, rfl⟩ w hw)
      have horth_eq : ∀ (T_op : H →L[ℂ] H) {y z : H} {c : ℂ},
          T_op y - c • y ∈ E_away (S ∪ insert v₁ D₀) →
          T_op z - c • z ∈ (E_away (S ∪ insert v₁ D₀))ᗮ →
          T_op (y + z) = c • (y + z) → T_op y = c • y := by
        intro T_op y z c hyE hzP hyz
        have hsum0 : (T_op y - c • y) + (T_op z - c • z) = 0 := by
          calc (T_op y - c • y) + (T_op z - c • z) = T_op (y + z) - c • (y + z) := by
                rw [map_add, smul_add]
                abel
            _ = 0 := sub_eq_zero.mpr hyz
        have hboth : T_op y - c • y ∈
            E_away (S ∪ insert v₁ D₀) ⊓ (E_away (S ∪ insert v₁ D₀))ᗮ :=
          ⟨hyE, eq_neg_of_add_eq_zero_left hsum0 ▸ Submodule.neg_mem _ hzP⟩
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hboth
        exact sub_eq_zero.mp hboth
      refine commuting_subspace_intersection_ne_bot π hunit hirr hfac
        (hclosed_away (S ∪ insert v₁ D₀)) hne_ins
        (ne_bot_sphericalEigenspace_of_hasUnramifiedSatakeParameter (hα v₁ hv₁S))
        hE'_G₁ hE₁_G₂ fun x ⟨hx_inv, hx_eig⟩ y hy z hz hxyz ↦ ?_
      have hy_inv : ∀ k ∈ localHyperspecialSubgroup F n v₁,
          π (glOfAdicCompletion F n v₁ k) y = y := fun k hk ↦ by
        simpa using horth_eq (π (glOfAdicCompletion F n v₁ k)) (c := 1)
          (by simpa using Submodule.sub_mem _ (hE'_G₁ _ ⟨k, rfl⟩ y hy) hy)
          (by simpa using Submodule.sub_mem _ (hE'perp_op k z hz) hz)
          (by simpa [← hxyz] using hx_inv k hk)
      refine ⟨hy_inv, fun ϖ hϖ k hfin ↦ ?_⟩
      let ftype := @Fintype.ofFinite _ hfin
      choose u_rep hu_rep using fun q : localHyperspecialSubgroup F n v₁ ⧸
          sphericalDoubleCosetStab F n v₁ ϖ (k.1 + 1) ↦ Quotient.exists_rep q
      let A_op : H →L[ℂ] H :=
        (@Finset.univ _ ftype).sum fun q ↦
          π (glOfAdicCompletion F n v₁
            ((u_rep q).1 * fundamentalCoweightDiag (n := n) ϖ (k.1 + 1)))
      have hA_eq : ∀ (w : H) (hw : ∀ k₀ ∈ localHyperspecialSubgroup F n v₁,
          π (glOfAdicCompletion F n v₁ k₀) w = w),
          (@Finset.univ _ ftype).sum
            (sphericalCosetTerm π (glOfAdicCompletion F n v₁) w hw ϖ (k.1 + 1)) = A_op w := by
        intro w hw
        rw [sum_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        conv_lhs => rw [← hu_rep q, sphericalCosetTerm_mk]
      set eig : ℂ := ((Ideal.absNorm v₁.asIdeal : ℂ) ^
        ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        MvPolynomial.aeval (fun j : Fin n ↦ (α v₁ j : ℂ))
          (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))
      rw [hA_eq y hy_inv]
      refine horth_eq A_op ?_ ?_ (by rw [← hxyz, ← hA_eq x hx_inv, hx_eig ϖ hϖ k hfin])
      · refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ eig hy)
        rw [sum_apply]
        exact Submodule.sum_mem _ fun q _ ↦ hE'_G₁ _ ⟨_, rfl⟩ y hy
      · refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ eig hz)
        rw [sum_apply]
        exact Submodule.sum_mem _ fun q _ ↦ hE'perp_op _ z hz
  have hS_union : S ∪ (S₁ \ S) = S₁ := Finset.union_sdiff_of_subset
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hE_S_ne : E_away S ≠ ⊥ :=
    hstep (S₁ \ S) Finset.sdiff_disjoint (hS_union.symm ▸ hbase)
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE_S_ne
  refine ⟨y₀, hy₀_ne, fun v hv ↦ ?_⟩
  rw [Submodule.mem_iInf] at hy₀_mem
  have hyv := hy₀_mem v
  rw [Submodule.mem_iInf] at hyv
  exact hyv hv

/-- Pointwise norm-squared `‖f g‖^2` of a `(GL_n(F), ω)`-equivariant function with unitary Hecke
character `ω` (`ω.shift = 0`) is left-invariant under `projectiveAutomorphicSubgroup F n`. -/
theorem isLeftSubgroupInvariant_normSq_of_equivariant {n : ℕ}
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hγ : ∀ γ : GL (Fin n) F, ∀ g, f (rationalGLHom (𝓞 F) F n γ * g) = f g)
    (hz : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f g) :
    IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n) (fun g ↦ (‖f g‖ ^ 2 : ℝ)) := by
  rw [projectiveAutomorphicSubgroup_def]
  refine IsLeftSubgroupInvariant.sup ?_ ?_
  · rintro _ ⟨z, rfl⟩ g
    dsimp only
    rw [hz z g, norm_mul, HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero, one_mul]
  · rintro _ ⟨γ, rfl⟩ g
    dsimp only
    rw [hγ γ g]

end SimultaneousSpherical

end AutomorphicForm.RankinSelberg

end PaperLib
