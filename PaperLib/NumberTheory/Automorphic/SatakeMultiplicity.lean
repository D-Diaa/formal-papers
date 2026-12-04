/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import PaperLib.Topology.TopologicalGroup.MooreGroup

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Cuspidal Automorphic Representations and Rank-One Hecke Theory

Building on `PaperLib.NumberTheory.Automorphic.AdelicSatake`, this module formalizes adelic
unitary cuspidal automorphic representations of $\mathrm{GL}_n(\mathbb{A}_F)$, uniqueness of
unramified Satake polynomials under universal spherical scalar action, and unconditional rank-one
Hecke base cases and pole-exclusion sharpness under standard Lean axioms:

1. **Adelic unitary cuspidal automorphic representations and Satake uniqueness**:
   `PaperLib.AutomorphicForm.projectiveAutomorphicSubgroup`,
   `PaperLib.AutomorphicForm.glCastEquiv`,
   `PaperLib.AutomorphicForm.IsUnitaryCuspidalAutomorphicRep`, and
   `PaperLib.AutomorphicForm.unramifiedSatakeInvPoly_eq_of_forall_hasUnramifiedSatakeParameter`.
2. **Unconditional rank-one Hecke base cases and pole-exclusion sharpness**:
   `PaperLib.AutomorphicForm.heckeGL1Rep`,
   `PaperLib.AutomorphicForm.hasUnramifiedSatakeParameter_heckeGL1Rep`,
   `PaperLib.AutomorphicForm.isUnitaryCuspidalAutomorphicRep_heckeGL1Rep`,
   `PaperLib.AutomorphicForm.gl1_standardLFunction_ne_zero_of_one_le_re`, and
   `PaperLib.AutomorphicForm.not_exists_analyticOnNhd_partialStandardL_one`.

## Main declarations

- `PaperLib.AutomorphicForm.projectiveAutomorphicSubgroup`,
  `PaperLib.AutomorphicForm.glCastEquiv`,
  `PaperLib.AutomorphicForm.IsUnitaryCuspidalAutomorphicRep`,
  `PaperLib.AutomorphicForm.isUnitaryCuspidalAutomorphicRep_iff`,
  `PaperLib.AutomorphicForm.unramifiedSatakeInvPoly_eq_of_forall_hasUnramifiedSatakeParameter`.
- `PaperLib.AutomorphicForm.heckeGL1Rep`, `PaperLib.AutomorphicForm.heckeGL1Rep_apply`,
  `PaperLib.AutomorphicForm.hasUnramifiedSatakeParameter_heckeGL1Rep`,
  `PaperLib.AutomorphicForm.isUnitaryCuspidalAutomorphicRep_heckeGL1Rep`,
  `PaperLib.AutomorphicForm.gl1_standardLFunction_ne_zero_of_one_le_re`,
  `PaperLib.AutomorphicForm.not_exists_analyticOnNhd_partialStandardL_one`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Matrix NumberField Polynomial
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.LFunctions
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace MatrixGroups
open scoped NumberField nonZeroDivisors Topology

open AutomorphicForm

namespace PaperLib.AutomorphicForm

/-! ### 1. Unitary Cuspidal Automorphic Representations & Strong Multiplicity One -/

section CuspidalAndMultiplicityOne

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

private lemma isLeftSubgroupInvariant_normSq_of_equivariant {n : ℕ}
    {ω : HeckeCharacter F} (hω : ω.shift = 0)
    {f : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ}
    (hγ : ∀ γ : GL (Fin n) F, ∀ g, f (rationalGLHom (𝓞 F) F n γ * g) = f g)
    (hz : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
      f (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω (QuotientGroup.mk z) : ℂ) * f g) :
    IsLeftSubgroupInvariant (projectiveAutomorphicSubgroup F n)
      (fun g ↦ (‖f g‖ ^ 2 : ℝ)) := by
  refine IsLeftSubgroupInvariant.sup ?_ ?_
  · rintro _ ⟨z, rfl⟩ g
    dsimp only
    rw [hz z g, norm_mul]
    have hnorm : ‖(ω (QuotientGroup.mk z) : ℂ)‖ = 1 := by
      rw [HeckeCharacter.norm_apply_eq_rpow_shift, hω, Real.rpow_zero]
    rw [hnorm, one_mul]
  · rintro _ ⟨γ, rfl⟩ g
    dsimp only
    rw [hγ γ g]

/-- Canonical unitary cuspidal automorphic representation predicate for a Hilbert-space
representation $\pi$ of $\mathrm{GL}_n(\mathbb{A}_F)$ ($n \ge 1$) with unitary central Hecke
character $\omega$: $\pi$ is unitary, strongly continuous, topologically irreducible, acts centrally
via $\omega$, embeds densely and $L^2$-proportionally into $(\mathrm{GL}_n(F), \omega)$-equivariant
functions with respect to a finite open-positive right-invariant Borel measure on
$Z(\mathbb{A}_F)\mathrm{GL}_n(F) \backslash \mathrm{GL}_n(\mathbb{A}_F)$ with vanishing proper
parabolic constant terms, and outside a finite set of finite places admits an unramified Satake
parameter whose normalized fundamental spherical Hecke eigenvalues act as scalars on every
$K_v$-invariant vector in $H$. -/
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

/-- Explicit unfolding characterization of `IsUnitaryCuspidalAutomorphicRep`. -/
theorem isUnitaryCuspidalAutomorphicRep_iff {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ω : HeckeCharacter F)
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H) :
    IsUnitaryCuspidalAutomorphicRep ω π ↔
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
                        (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x :=
  Iff.rfl

/-- **Uniqueness of the Unramified Satake Polynomial under Universal Spherical Scalar Action (under
standard Lean axioms)**: if every $K_v$-invariant vector $x \in H$ is an eigenvector of the
fundamental coweight spherical Hecke operators at $v$ with the Tamagawa–Satake eigenvalues of
$\alpha$, and `HasUnramifiedSatakeParameter π v α'` holds, then $\alpha$ and $\alpha'$ have equal
inverse Satake polynomials `unramifiedSatakeInvPoly`. -/
theorem unramifiedSatakeInvPoly_eq_of_forall_hasUnramifiedSatakeParameter {n : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H)
    (v : HeightOneSpectrum (𝓞 F))
    {α α' : Fin n → ℂˣ}
    (hscalar : ∀ (x : H) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v,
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
                (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x)
    (hα' : HasUnramifiedSatakeParameter π v α') :
    unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) =
      unramifiedSatakeInvPoly (fun j ↦ (α' j : ℂ)) := by
  obtain ⟨x₀, hinv₀, hx₀, heig'⟩ := (hasUnramifiedSatakeParameter_iff π v α').mp hα'
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion F)
  ext m
  rw [coeff_unramifiedSatakeInvPoly, coeff_unramifiedSatakeInvPoly]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hmn : m ≤ n
    · let k : Fin n := ⟨m - 1, by omega⟩
      have hk : k.1 + 1 = m := by
        dsimp only [k]
        omega
      obtain ⟨hfin, h₀⟩ := hscalar x₀ hinv₀ ϖ hϖ k
      obtain ⟨hfin', h₁⟩ := heig' ϖ hϖ k
      have hfintype : @Fintype.ofFinite _ hfin = @Fintype.ofFinite _ hfin' :=
        Subsingleton.elim _ _
      rw [← hfintype, h₀] at h₁
      have hsub : ((((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) -
          (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α' j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1)))) • x₀ = 0 := by
        rw [sub_smul, h₁, sub_self]
      have hscalar_eq : (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) =
          (((Ideal.absNorm v.asIdeal : ℂ) ^
            ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
            MvPolynomial.aeval (fun j : Fin n ↦ (α' j : ℂ))
              (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) :=
        sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx₀)
      have hq0 : (Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl v.natCast_absNorm_ne_zero)
      rw [← hk, mul_left_cancel₀ hq0 hscalar_eq]
    · have hemp : Finset.powersetCard m (Finset.univ : Finset (Fin n)) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by
          rw [Finset.card_univ, Fintype.card_fin]
          omega)
      simp [MvPolynomial.esymm, hemp]

end CuspidalAndMultiplicityOne

/-! ### 2. Rank-One Hecke Base Cases and Pole-Exclusion Sharpness -/

section RankOneHeckeBaseCase

variable {F : Type*} [Field F] [NumberField F]

/-- Canonical $1$-dimensional adelic representation $\pi_\chi$ of $\mathrm{GL}_1(\mathbb{A}_F)$ on
$\mathbb{C}$ attached to a Hecke character $\chi : \mathbb{A}_F^\times / F^\times \to
\mathbb{C}^\times$. -/
def heckeGL1Rep (χ : HeckeCharacter F) :
    ContRepresentation ℂ (GL (Fin 1) (AdeleRing (𝓞 F) F)) ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        ContinuousLinearMap.lsmul ℂ ℂ
          (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ)
      map_one' := ContinuousLinearMap.ext fun z ↦ by
        simp
      map_mul' := fun g h ↦ ContinuousLinearMap.ext fun z ↦ by
        change (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det (g * h))) : ℂ) * z =
          (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) *
            ((χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det h)) : ℂ) * z)
        rw [map_mul, QuotientGroup.mk_mul, map_mul, Units.val_mul, mul_assoc] }

@[simp, grind =]
theorem heckeGL1Rep_apply (χ : HeckeCharacter F)
    (g : GL (Fin 1) (AdeleRing (𝓞 F) F)) (z : ℂ) :
    heckeGL1Rep χ g z =
      (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) * z := by
  rfl

private lemma continuous_det_gl1 :
    Continuous (Matrix.GeneralLinearGroup.det :
      GL (Fin 1) (AdeleRing (𝓞 F) F) → IdeleGroup (𝓞 F) F) := by
  have hid := Units.continuous_iff.mp
    (continuous_id : Continuous (id : GL (Fin 1) (AdeleRing (𝓞 F) F) → _))
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · have h1 : (Units.val ∘ (Matrix.GeneralLinearGroup.det :
        GL (Fin 1) (AdeleRing (𝓞 F) F) → IdeleGroup (𝓞 F) F)) =
        fun g ↦ g.val 0 0 := by
      funext g
      exact Matrix.det_fin_one g.val
    rw [h1]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hid.1)
  · have h2 : (fun x : GL (Fin 1) (AdeleRing (𝓞 F) F) ↦
        (((Matrix.GeneralLinearGroup.det x)⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)) =
        fun g ↦ (g⁻¹ : GL (Fin 1) (AdeleRing (𝓞 F) F)).val 0 0 := by
      funext g
      change Matrix.det (g⁻¹ : GL (Fin 1) (AdeleRing (𝓞 F) F)).val = _
      exact Matrix.det_fin_one _
    rw [h2]
    exact (continuous_apply 0).comp ((continuous_apply 0).comp hid.2)

private lemma finiteComponent_local_unit_eq_one {χ : HeckeCharacter F}
    {v : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ v.asIdeal ∣ χ.finiteConductor)
    (k_int : GL (Fin 1) (v.adicCompletionIntegers F)) :
    (χ (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v
      (Matrix.GeneralLinearGroup.det
        (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k_int)))) : ℂ) = 1 := by
  have hcond0 : χ.conductorExponent v = 0 :=
    not_not.mp ((χ.dvd_finiteConductor_iff v).not.mp hndvd)
  let u_int : (v.adicCompletion F)ˣ :=
    Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom
      (Matrix.GeneralLinearGroup.det k_int)
  have hdet_eq : Matrix.GeneralLinearGroup.det
      (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k_int) = u_int := by
    apply Units.ext
    change Matrix.det ((Matrix.GeneralLinearGroup.map
      (v.adicCompletionIntegers F).subtype k_int).val) =
      ((Matrix.GeneralLinearGroup.det k_int).val : v.adicCompletion F)
    rw [Matrix.det_fin_one]
    exact congrArg Subtype.val (Matrix.det_fin_one k_int.val).symm
  rw [hdet_eq]
  have hu_mem : u_int ∈ TauCeti.unitFiltration (v.adicCompletion F) 0 := by
    rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
    have hv_le : Valued.v (u_int : v.adicCompletion F) ≤ 1 :=
      (Matrix.GeneralLinearGroup.det k_int).val.2
    have hvinv_le : Valued.v ((u_int⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ 1 :=
      ((Matrix.GeneralLinearGroup.det k_int)⁻¹).val.2
    have hprod : Valued.v (u_int : v.adicCompletion F) *
        Valued.v ((u_int⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hv_eq : Valued.v (u_int : v.adicCompletion F) = 1 := by
      refine le_antisymm hv_le ?_
      by_contra hlt
      push Not at hlt
      have hpos : 0 < Valued.v ((u_int⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) := by
        refine zero_lt_iff.mpr fun hz ↦ ?_
        rw [hz, mul_zero] at hprod
        exact zero_ne_one hprod
      have hlt_prod : Valued.v (u_int : v.adicCompletion F) *
          Valued.v ((u_int⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) < 1 :=
        (mul_lt_mul_of_pos_right hlt hpos).trans_le (by simpa using hvinv_le)
      rw [hprod] at hlt_prod
      exact lt_irrefl 1 hlt_prod
    refine ⟨hv_eq, ?_⟩
    simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hv_eq.le (map_one _).le)
  have hfc : χ.finiteComponent v u_int = 1 :=
    (HeckeCharacter.conductorExponent_eq_zero_iff χ v).mp hcond0 u_int hu_mem
  have hfc_eq : χ (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v u_int)) =
      χ.finiteComponent v u_int := by
    simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
  rw [hfc_eq, hfc, Units.val_one]

/-- **Unramified Satake Parameter of `heckeGL1Rep` (under standard Lean axioms)**: outside the
finite conductor support of a unitary Hecke character $\chi$, `heckeGL1Rep χ` is unramified with
$1$-tuple Satake parameter $\chi_v(\varpi_v) = \chi(\mathfrak{p}_v)$. -/
theorem hasUnramifiedSatakeParameter_heckeGL1Rep {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ (finiteConductorModulus χ).support) :
    ∃ αv : Fin 1 → ℂˣ,
      (αv 0 : ℂ) = (unitaryHeckeWeight χ hχ).1 v.asIdeal ∧
      HasUnramifiedSatakeParameter (heckeGL1Rep χ) v αv := by
  have hndvd : ¬ v.asIdeal ∣ χ.finiteConductor := by
    rwa [mem_support_finiteConductorModulus_iff] at hv
  have hcop : (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := by
    rw [Modulus.isCoprimeTo_iff]
    refine ⟨v.ne_bot, fun w hw hdvd ↦ hv ?_⟩
    have heq : v = w := HeightOneSpectrum.ext
      (v.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd))
    exact heq ▸ hw
  let Iv : idealsPrimeTo (finiteConductorModulus χ) :=
    ⟨FractionalIdeal.mk0 F ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩,
      coe_mk0_mem_idealsPrimeTo hcop⟩
  let u₀ : ℂˣ := χ.idealCharacter Iv
  have hinv1 : ∀ k ∈ localHyperspecialSubgroup F 1 v,
      heckeGL1Rep χ (glOfAdicCompletion F 1 v k) 1 = 1 := by
    intro k hk
    rw [localHyperspecialSubgroup_def] at hk
    rcases hk with ⟨k_int, rfl⟩
    rw [heckeGL1Rep_apply, mul_one, det_glOfAdicCompletion_one]
    exact finiteComponent_local_unit_eq_one hndvd k_int
  refine ⟨fun _ ↦ u₀, ?_, ?_⟩
  · rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop]
  · rw [hasUnramifiedSatakeParameter_iff]
    refine ⟨1, hinv1, one_ne_zero, ?_⟩
    intro ϖ hϖ k
    fin_cases k
    have hsub : Subsingleton (localHyperspecialSubgroup F 1 v ⧸
        sphericalDoubleCosetStab F 1 v ϖ 1) := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      obtain ⟨u₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨u₂, rfl⟩ := Quotient.exists_rep q₂
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      rw [mem_sphericalDoubleCosetStab_iff]
      have hcomm : (fundamentalCoweightDiag (n := 1) ϖ 1)⁻¹ * (u₁⁻¹ * u₂).1 *
          fundamentalCoweightDiag (n := 1) ϖ 1 = (u₁⁻¹ * u₂).1 := by
        apply Units.ext
        refine Matrix.ext fun i j ↦ ?_
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        have hmul_inv : ((fundamentalCoweightDiag (n := 1) ϖ 1)⁻¹).val 0 0 *
            (fundamentalCoweightDiag (n := 1) ϖ 1).val 0 0 = 1 := by
          have h1 := congrFun (congrFun (Units.inv_mul (fundamentalCoweightDiag (n := 1) ϖ 1)) 0) 0
          rwa [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            Matrix.one_apply_eq] at h1
        linear_combination (u₁⁻¹ * u₂).1.val 0 0 * hmul_inv
      rw [hcomm]
      exact (u₁⁻¹ * u₂).2
    let q₀ : localHyperspecialSubgroup F 1 v ⧸ sphericalDoubleCosetStab F 1 v ϖ 1 :=
      Quotient.mk (QuotientGroup.leftRel (sphericalDoubleCosetStab F 1 v ϖ 1)) 1
    refine ⟨Finite.of_subsingleton, ?_⟩
    have huniv : @Finset.univ (localHyperspecialSubgroup F 1 v ⧸
        sphericalDoubleCosetStab F 1 v ϖ 1)
        (@Fintype.ofFinite _ Finite.of_subsingleton) = {q₀} := by
      ext q
      simp [Subsingleton.elim q q₀]
    change (@Finset.univ (localHyperspecialSubgroup F 1 v ⧸
        sphericalDoubleCosetStab F 1 v ϖ 1)
        (@Fintype.ofFinite _ Finite.of_subsingleton)).sum
        (sphericalCosetTerm (heckeGL1Rep χ) (glOfAdicCompletion F 1 v) 1 hinv1 ϖ 1) =
      (((Ideal.absNorm v.asIdeal : ℂ) ^
        ((((0 + 1 : ℕ) : ℝ) * ((1 - (0 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
        MvPolynomial.aeval (fun _ : Fin 1 ↦ (u₀ : ℂ))
          (MvPolynomial.esymm (Fin 1) ℂ 1)) • (1 : ℂ)
    rw [huniv, Finset.sum_singleton]
    dsimp only [q₀]
    rw [sphericalCosetTerm_mk, Subgroup.coe_one, one_mul, heckeGL1Rep_apply, mul_one,
      det_glOfAdicCompletion_one]
    have hdet_diag : Matrix.GeneralLinearGroup.det (fundamentalCoweightDiag (n := 1) ϖ 1) = ϖ := by
      apply Units.ext
      simp
    rw [hdet_diag]
    have hϖ_val : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1) :=
      v.isUniformizer_iff_valued_eq_exp_neg_one.mp hϖ
    have hprime_eq := heckeMultiplicativeWeight_apply_prime χ hndvd ϖ hϖ_val
    rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop] at hprime_eq
    have hexp0 : ((((0 + 1 : ℕ) : ℝ) * ((1 - (0 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ) = 0 := by
      norm_num
    have hesymm1 : MvPolynomial.aeval (fun _ : Fin 1 ↦ (u₀ : ℂ))
        (MvPolynomial.esymm (Fin 1) ℂ 1) = (u₀ : ℂ) := by
      have hc := coeff_unramifiedSatakeInvPoly (fun _ : Fin 1 ↦ (u₀ : ℂ)) 1
      rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_one] at hc
      have hcoeff1 : (1 - C (u₀ : ℂ) * X).coeff 1 = -(u₀ : ℂ) := by
        simp [Polynomial.coeff_one]
      rw [hcoeff1, pow_one] at hc
      linear_combination hc
    rw [hexp0, Complex.cpow_zero, one_mul, smul_eq_mul, mul_one, hesymm1]
    have hfc_eq : χ (QuotientGroup.mk (IdeleGroup.ofAdicCompletion (𝓞 F) F v ϖ)) =
        χ.finiteComponent v ϖ := by
      simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]
    rw [hfc_eq]
    exact hprime_eq.symm

private lemma submodule_complex_eq_bot_or_eq_top (W : Submodule ℂ ℂ) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : ∃ z ∈ W, z ≠ 0
  · rcases h with ⟨z, hz, hz0⟩
    refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    have hsmul : (x * z⁻¹) • z ∈ W := W.smul_mem (x * z⁻¹) hz
    rwa [smul_eq_mul, inv_mul_cancel_right₀ hz0] at hsmul
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
    by_contra hx0
    exact h ⟨x, hx, hx0⟩

private lemma sphericalCosetTerm_sum_of_hasUnramified_complex {n : ℕ}
    (π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) ℂ)
    (v : HeightOneSpectrum (𝓞 F)) {α : Fin n → ℂˣ}
    (hα : HasUnramifiedSatakeParameter π v α)
    (x : ℂ) (hinv : ∀ k ∈ localHyperspecialSubgroup F n v, π (glOfAdicCompletion F n v k) x = x)
    (ϖ : (v.adicCompletion F)ˣ) (hϖ : TauCeti.IsUniformizer (v.adicCompletion F) ϖ)
    (k : Fin n) :
    ∃ hfin : Finite (localHyperspecialSubgroup F n v ⧸
        sphericalDoubleCosetStab F n v ϖ (k.1 + 1)),
      (@Finset.univ (localHyperspecialSubgroup F n v ⧸
          sphericalDoubleCosetStab F n v ϖ (k.1 + 1))
        (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1)) =
        (((Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
          MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
            (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x := by
  obtain ⟨x₀, hinv₀, hx₀, heig₀⟩ := (hasUnramifiedSatakeParameter_iff π v α).mp hα
  obtain ⟨hfin, hsum₀⟩ := heig₀ ϖ hϖ k
  have hx_eq : x = (x * x₀⁻¹) • x₀ := by
    rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx₀, mul_one]
  have hterm : ∀ q : localHyperspecialSubgroup F n v ⧸
      sphericalDoubleCosetStab F n v ϖ (k.1 + 1),
      sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1) q =
        (x * x₀⁻¹) • sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv₀ ϖ (k.1 + 1) q := by
    intro q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    rw [sphericalCosetTerm_mk, sphericalCosetTerm_mk, ← ContinuousLinearMap.map_smul, ← hx_eq]
  refine ⟨hfin, ?_⟩
  calc
    (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
        (sphericalCosetTerm π (glOfAdicCompletion F n v) x hinv ϖ (k.1 + 1))
      = (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (fun q ↦ (x * x₀⁻¹) • sphericalCosetTerm π (glOfAdicCompletion F n v)
            x₀ hinv₀ ϖ (k.1 + 1) q) := Finset.sum_congr rfl fun q _ ↦ hterm q
    _ = (x * x₀⁻¹) • (@Finset.univ _ (@Fintype.ofFinite _ hfin)).sum
          (sphericalCosetTerm π (glOfAdicCompletion F n v) x₀ hinv₀ ϖ (k.1 + 1)) := by
          rw [Finset.smul_sum]
    _ = (x * x₀⁻¹) • ((((Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
          MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
            (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x₀) := by
          rw [hsum₀]
    _ = (((Ideal.absNorm v.asIdeal : ℂ) ^
          ((((k.1 + 1 : ℕ) : ℝ) * ((n - (k.1 + 1) : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
          MvPolynomial.aeval (fun j : Fin n ↦ (α j : ℂ))
            (MvPolynomial.esymm (Fin n) ℂ (k.1 + 1))) • x := by
          rw [smul_smul, mul_comm (x * x₀⁻¹), ← smul_smul, ← hx_eq]

/-- **Rank-One Unitary Hecke Cuspidality (under standard Lean axioms)**: for every number field $F$
and every unitary Hecke character $\chi : \mathrm{HeckeCharacter}\,F$ ($\chi.\mathrm{shift} = 0$),
`heckeGL1Rep χ` satisfies `IsUnitaryCuspidalAutomorphicRep χ (heckeGL1Rep χ)`. -/
theorem isUnitaryCuspidalAutomorphicRep_heckeGL1Rep {χ : HeckeCharacter F} (hχ : χ.shift = 0) :
    IsUnitaryCuspidalAutomorphicRep χ (heckeGL1Rep χ) := by
  refine ⟨le_rfl, hχ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ContRepresentation.isUnitary_iff_mem_unitary, ContRepresentation.isUnitary_iff_norm_map]
    intro g z
    rw [heckeGL1Rep_apply, norm_mul]
    have hnorm : ‖(χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ)‖ = 1 := by
      rw [HeckeCharacter.norm_apply_eq_rpow_shift, hχ, Real.rpow_zero]
    rw [hnorm, one_mul]
  · intro x
    change Continuous (fun g : GL (Fin 1) (AdeleRing (𝓞 F) F) ↦
      (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) * x)
    exact ((Units.continuous_val.comp (χ.continuous.comp
      (QuotientGroup.continuous_mk.comp continuous_det_gl1))).mul continuous_const)
  · exact ⟨inferInstance, fun W _ _ ↦ submodule_complex_eq_bot_or_eq_top W⟩
  · intro z x
    rw [heckeGL1Rep_apply]
    have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) z) = z := by
      apply Units.ext
      change Matrix.det (Matrix.diagonal fun _ : Fin 1 ↦ (z : AdeleRing (𝓞 F) F)) = _
      rw [Matrix.det_fin_one, Matrix.diagonal_apply_eq]
    rw [hdet]
    rfl
  · let _ : MeasurableSpace (RightCosetQuotient (projectiveAutomorphicSubgroup F 1)) :=
      borel (RightCosetQuotient (projectiveAutomorphicSubgroup F 1))
    have _ : Subsingleton (RightCosetQuotient (projectiveAutomorphicSubgroup F 1)) := by
      refine ⟨fun q₁ q₂ ↦ ?_⟩
      obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
      refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
      rw [projectiveAutomorphicSubgroup_one_eq_top]
      exact Subgroup.mem_top _
    let q₀ : RightCosetQuotient (projectiveAutomorphicSubgroup F 1) :=
      Quotient.mk (QuotientGroup.rightRel (projectiveAutomorphicSubgroup F 1)) 1
    let μQ : Measure (RightCosetQuotient (projectiveAutomorphicSubgroup F 1)) :=
      Measure.dirac q₀
    have hopenPos : Measure.IsOpenPosMeasure μQ := by
      refine ⟨fun U _ ⟨x, hx⟩ ↦ ?_⟩
      have hU_univ : U = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx
      rw [hU_univ]
      dsimp only [μQ]
      simp
    have hrinv : IsRightInvariantCosetMeasure (projectiveAutomorphicSubgroup F 1) μQ := by
      intro g₀
      have hcont : Continuous (rightMulCoset (projectiveAutomorphicSubgroup F 1) g₀) :=
        continuous_of_const fun _ _ ↦ Subsingleton.elim _ _
      dsimp only [μQ]
      rw [Measure.map_dirac' hcont.measurable]
      congr 1
      exact Subsingleton.elim _ _
    let ι : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] (GL (Fin 1) (AdeleRing (𝓞 F) F) → ℂ) :=
      { toFun := fun w g ↦
          (w : ℂ) * (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ)
        map_add' := fun w₁ w₂ ↦ by
          ext g
          exact add_mul (w₁ : ℂ) (w₂ : ℂ) _
        map_smul' := fun c w ↦ by
          ext g
          simp [mul_assoc] }
    refine ⟨μQ, ⊤, ι, 1, zero_lt_one, hopenPos, inferInstance, hrinv,
      dense_univ, fun _ _ ↦ trivial, ?_, ?_, ?_, ?_⟩
    · intro w₁ w₂ h
      have h1 := congrFun h 1
      simpa [ι] using h1
    · intro w h g _
      change (heckeGL1Rep χ h w.1) *
          (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ) =
        w.1 * (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det (g * h))) : ℂ)
      rw [heckeGL1Rep_apply, map_mul, QuotientGroup.mk_mul, map_mul, Units.val_mul]
      ring
    · intro w
      have hγ : ∀ γ : GL (Fin 1) F, ∀ g, ι w (rationalGLHom (𝓞 F) F 1 γ * g) = ι w g := by
        intro γ g
        change (w : ℂ) * (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det
            (rationalGLHom (𝓞 F) F 1 γ * g))) : ℂ) =
          (w : ℂ) * (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ)
        have hdet_γ : Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 F) F 1 γ) =
            IdeleGroup.unitEmbedding (𝓞 F) F (Matrix.GeneralLinearGroup.det γ) := by
          apply Units.ext
          change Matrix.det ((rationalGLHom (𝓞 F) F 1 γ).val) =
            algebraMap F (AdeleRing (𝓞 F) F) (Matrix.det γ.val)
          rw [Matrix.det_fin_one, Matrix.det_fin_one, rationalGLHom_val_apply]
        have hprin : (QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 F) F
            (Matrix.GeneralLinearGroup.det γ)) : IdeleClassGroup (𝓞 F) F) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨Matrix.GeneralLinearGroup.det γ, rfl⟩
        rw [map_mul, hdet_γ, QuotientGroup.mk_mul, map_mul, hprin, map_one, one_mul]
      have hz : ∀ z : IdeleGroup (𝓞 F) F, ∀ g,
          ι w (Matrix.GeneralLinearGroup.scalar (Fin 1) z * g) =
            (χ (QuotientGroup.mk z) : ℂ) * ι w g := by
        intro z g
        change (w : ℂ) * (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det
            (Matrix.GeneralLinearGroup.scalar (Fin 1) z * g))) : ℂ) =
          (χ (QuotientGroup.mk z) : ℂ) *
            ((w : ℂ) * (χ (QuotientGroup.mk (Matrix.GeneralLinearGroup.det g)) : ℂ))
        have hdet_z : Matrix.GeneralLinearGroup.det
            (Matrix.GeneralLinearGroup.scalar (Fin 1) z) = z := by
          apply Units.ext
          change Matrix.det (Matrix.diagonal fun _ : Fin 1 ↦ (z : AdeleRing (𝓞 F) F)) = _
          rw [Matrix.det_fin_one, Matrix.diagonal_apply_eq]
        rw [map_mul, hdet_z, QuotientGroup.mk_mul, map_mul, Units.val_mul]
        ring
      have hinv := isLeftSubgroupInvariant_normSq_of_equivariant hχ hγ hz
      refine ⟨?_, hγ, hz, hinv, ?_, ?_⟩
      · exact continuous_const.mul (Units.continuous_val.comp (χ.continuous.comp
          (QuotientGroup.continuous_mk.comp continuous_det_gl1)))
      · dsimp only [μQ]
        exact integrable_dirac (by simp)
      · dsimp only [μQ]
        rw [integral_dirac]
        dsimp only [q₀]
        rw [leftCosetEval_mk hinv 1]
        simp [ι]
    · intro P hP
      exfalso
      have hcard := Fintype.card_le_of_surjective P.blockOf hP.2.2
      simp only [Fintype.card_fin] at hcard
      exact not_le_of_gt (lt_of_le_of_lt hcard (by omega : 1 < 2)) hP.1
  · refine ⟨(finiteConductorModulus χ).support, fun v hv ↦ ?_⟩
    obtain ⟨αv, _, hαv⟩ := hasUnramifiedSatakeParameter_heckeGL1Rep hχ hv
    exact ⟨αv, hαv, sphericalCosetTerm_sum_of_hasUnramified_complex (heckeGL1Rep χ) v hαv⟩

private lemma sup_eq_top_of_isRelPrime_nonzero {I J : (Ideal (𝓞 F))⁰}
    (hIJ : IsRelPrime (I : Ideal (𝓞 F)) (J : Ideal (𝓞 F))) :
    (I : Ideal (𝓞 F)) ⊔ (J : Ideal (𝓞 F)) = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne
  have hdvdI : 𝔪 ∣ (I : Ideal (𝓞 F)) := Ideal.dvd_iff_le.mpr (le_sup_left.trans hle)
  have hdvdJ : 𝔪 ∣ (J : Ideal (𝓞 F)) := Ideal.dvd_iff_le.mpr (le_sup_right.trans hle)
  exact h𝔪_max.ne_top (Ideal.isUnit_iff.mp (hIJ hdvdI hdvdJ))

private lemma eq_of_isMultiplicative_primePow {f g : IdealArithmeticFunction F}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ (v : HeightOneSpectrum (𝓞 F)) (k : ℕ),
      f ⟨v.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩ =
        g ⟨v.asIdeal ^ k, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k v.ne_bot)⟩) :
    f = g := by
  ext A
  obtain ⟨T, e, hA⟩ := Ideal.exists_eq_prod_pow (I := (A : Ideal (𝓞 F)))
    (nonZeroDivisors.coe_ne_zero A)
  rw [hf.map_prod_pow T e A hA, hg.map_prod_pow T e A hA]
  exact Finset.prod_congr rfl fun P _ ↦ h P (e P)

private lemma partialStandardLIdealCoeff_hecke_eq {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (α : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂˣ)
    (hα : ∀ v ∉ S, (α v 0 : ℂ) = (unitaryHeckeWeight χ hχ).1 v.asIdeal) :
    partialStandardLIdealCoeff S α =
      ((unitaryHeckeWeight χ hχ).1.restrictAway (S : Set (HeightOneSpectrum (𝓞 F)))
        S.finite_toSet).toIdealArithmeticFunction := by
  let w_res := (unitaryHeckeWeight χ hχ).1.restrictAway
    (S : Set (HeightOneSpectrum (𝓞 F))) S.finite_toSet
  have hmult_lhs : (partialStandardLIdealCoeff S α).IsMultiplicative := by
    refine ⟨?_, fun {I J} hIJ ↦ ?_⟩
    · rw [partialStandardLIdealCoeff_apply, Submonoid.coe_one, Ideal.one_eq_top,
        unramifiedRankinCoeff_top]
    · rw [partialStandardLIdealCoeff_apply, partialStandardLIdealCoeff_apply,
        partialStandardLIdealCoeff_apply, Submonoid.coe_mul]
      exact unramifiedRankinCoeff_mul_of_isCoprime _ _ (sup_eq_top_of_isRelPrime_nonzero hIJ)
  refine eq_of_isMultiplicative_primePow hmult_lhs
    w_res.isMultiplicative_toIdealArithmeticFunction fun v k ↦ ?_
  rw [partialStandardLIdealCoeff_apply, unramifiedRankinCoeff_prime_pow,
    MultiplicativeIdealWeight.toIdealArithmeticFunction_apply, map_pow]
  have hhsymm_pow (c : ℂ) :
      MvPolynomial.aeval (fun _ : Fin 1 × Fin 1 ↦ c)
        (MvPolynomial.hsymm (Fin 1 × Fin 1) ℂ k) = c ^ k := by
    have hmk := congrArg (PowerSeries.coeff k)
      (TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ) (fun _ : Fin 1 × Fin 1 ↦ c))
    simpa [Finset.univ_unique] using hmk
  by_cases hvS : v ∈ S
  · have hrhs0 : w_res v.asIdeal = 0 := by
      simp [w_res, MultiplicativeIdealWeight.restrictAway_apply, hvS]
    have hite : (@ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j : Fin 1 ↦ (α v j : ℂ))) =
        0 := by
      simp [hvS]
    rw [hite, hrhs0]
    simp only [Pi.zero_apply, zero_mul]
    exact hhsymm_pow 0
  · have hrhs : w_res v.asIdeal = (unitaryHeckeWeight χ hχ).1 v.asIdeal := by
      have hprime : Ideal.IsPrimeTo v.asIdeal (S : Set (HeightOneSpectrum (𝓞 F))) :=
        Ideal.isPrimeTo_asIdeal_iff.mpr hvS
      simp [w_res, MultiplicativeIdealWeight.restrictAway_apply, hprime]
    have hite : (@ite _ (v ∈ S) (Classical.propDecidable _) 0 (fun j : Fin 1 ↦ (α v j : ℂ))) =
        fun j : Fin 1 ↦ (α v j : ℂ) := by
      simp [hvS]
    have hfun : (fun ij : Fin 1 × Fin 1 ↦ (α v ij.1 : ℂ) * (1 : ℂ)) =
        fun _ : Fin 1 × Fin 1 ↦ (α v 0 : ℂ) := by
      funext ij
      rw [Subsingleton.elim ij.1 0, mul_one]
    rw [hite, hrhs, ← hα v hvS, hfun]
    exact hhsymm_pow (α v 0 : ℂ)

/-- **Unconditional Rank-One Standard $L$-Function Boundary Nonvanishing (under standard Lean
axioms)**: for every number field $F$, every unitary Hecke character $\chi$ of $F$ that is not an
imaginary norm power, and every finite set $S$ containing the conductor primes of $\chi$, the
partial standard $L$-series of `heckeGL1Rep χ` away from $S$ extends analytically to
$\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$ and is nonzero on $\{s \in \mathbb{C} \mid 1 \le
\mathrm{Re}(s)\}$. -/
theorem gl1_standardLFunction_ne_zero_of_one_le_re {χ : HeckeCharacter F} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow F (Complex.I * t))
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : (finiteConductorModulus χ).support ⊆ S)
    (α : HeightOneSpectrum (𝓞 F) → Fin 1 → ℂˣ)
    (hα : ∀ v ∉ S, HasUnramifiedSatakeParameter (heckeGL1Rep χ) v (α v)) :
    ∃ L_fn : ℂ → ℂ,
      AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re} ∧
      Set.EqOn L_fn (LSeries (normCoeff F (partialStandardLIdealCoeff S α)))
        {s : ℂ | 1 < s.re} ∧
      ∀ s : ℂ, 1 ≤ s.re → L_fn s ≠ 0 := by
  classical
  have hα_val : ∀ v ∉ S, (α v 0 : ℂ) = (unitaryHeckeWeight χ hχ).1 v.asIdeal := by
    intro v hvS
    obtain ⟨β, hβ0, hβ⟩ :=
      hasUnramifiedSatakeParameter_heckeGL1Rep hχ (fun h ↦ hvS (hS h))
    have hpoly := (unramifiedSatakeInvPoly_eq_of_forall_hasUnramifiedSatakeParameter
      (heckeGL1Rep χ) v
      (sphericalCosetTerm_sum_of_hasUnramified_complex (heckeGL1Rep χ) v hβ)
      (hα v hvS)).symm
    have hc := congrArg (fun P ↦ P.coeff 1) hpoly
    rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def,
      Fin.prod_univ_one, Fin.prod_univ_one] at hc
    have h1 : (1 - C (α v 0 : ℂ) * X).coeff 1 = -(α v 0 : ℂ) := by
      simp [Polynomial.coeff_one]
    have h2 : (1 - C (β 0 : ℂ) * X).coeff 1 = -(β 0 : ℂ) := by
      simp [Polynomial.coeff_one]
    rw [h1, h2, neg_inj] at hc
    exact hc.trans hβ0
  obtain ⟨f₀, hf₀_an, hf₀_eq⟩ :=
    exists_analyticOnNhd_eqOn_LSeries_unitaryHeckeCharacter hχ hnt
  have hprod_an : ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      AnalyticOnNhd ℂ
        (fun s ↦ ∏ Q ∈ T,
          ((1 : ℂ) - (unitaryHeckeWeight χ hχ).1 Q.asIdeal / (Ideal.absNorm Q.asIdeal : ℂ) ^ s))
        {s : ℂ | 0 < s.re} := by
    intro T z _
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact analyticAt_const
    | insert P R hPR ih =>
      have hcpow : AnalyticAt ℂ (fun s : ℂ ↦ (Ideal.absNorm P.asIdeal : ℂ) ^ s) z :=
        Differentiable.analyticAt
          (fun w ↦ differentiableAt_id.const_cpow (Or.inl P.natCast_absNorm_ne_zero)) z
      have hfac : AnalyticAt ℂ
          (fun s ↦ (1 : ℂ) - (unitaryHeckeWeight χ hχ).1 P.asIdeal /
            (Ideal.absNorm P.asIdeal : ℂ) ^ s) z :=
        analyticAt_const.sub
          (analyticAt_const.div hcpow
            (Complex.cpow_ne_zero_iff.mpr (Or.inl P.natCast_absNorm_ne_zero)))
      simpa only [Finset.prod_insert hPR] using hfac.fun_mul ih
  let corr : ℂ → ℂ := fun s ↦
    ∏ Q ∈ S, ((1 : ℂ) - (unitaryHeckeWeight χ hχ).1 Q.asIdeal / (Ideal.absNorm Q.asIdeal : ℂ) ^ s)
  refine ⟨fun s ↦ f₀ s * corr s, fun z hz ↦ (hf₀_an z hz).fun_mul (hprod_an S z hz), ?_, ?_⟩
  · intro s hs
    have hs_gt : 1 < s.re := hs
    rw [partialStandardLIdealCoeff_hecke_eq hχ S α hα_val]
    have hsum := summable_idealTerm_of_unitary_of_one_lt_re (unitaryHeckeWeight χ hχ) hs_gt
    rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum
    rw [(unitaryHeckeWeight χ hχ).1.LSeries_restrictAway S hsum]
    dsimp only [corr]
    rw [← UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, hf₀_eq hs]
  · intro s hs
    refine mul_ne_zero
      (unitaryHeckeLFunction_ne_zero_of_one_le_re hχ hnt hf₀_an hf₀_eq hs) ?_
    dsimp only [corr]
    refine Finset.prod_ne_zero_iff.mpr fun P _ h0 ↦ ?_
    have hnorm_le : ‖(unitaryHeckeWeight χ hχ).1 P.asIdeal‖ ≤ 1 := by
      by_cases hbad : P ∈ (unitaryHeckeWeight χ hχ).1.badPrimes
      · rw [MultiplicativeIdealWeight.mem_badPrimes.mp hbad, norm_zero]
        exact zero_le_one
      · rw [(unitaryHeckeWeight χ hχ).2 P hbad]
    have hgt1 : 1 < ‖(Ideal.absNorm P.asIdeal : ℂ) ^ s‖ :=
      P.one_lt_norm_absNorm_cpow (zero_lt_one.trans_le hs)
    have hquot_lt : ‖(unitaryHeckeWeight χ hχ).1 P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ s‖ < 1 := by
      rw [norm_div]
      exact (div_le_div_of_nonneg_right hnorm_le (norm_nonneg _)).trans_lt
        (div_lt_one (zero_lt_one.trans hgt1) |>.mpr hgt1)
    have heq1 : (unitaryHeckeWeight χ hχ).1 P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ s = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [heq1, norm_one] at hquot_lt
    exact lt_irrefl 1 hquot_lt

end RankOneHeckeBaseCase

/-- **Sharpness of the Rank-One Pole-Exclusion Hypothesis (under standard Lean axioms)**: when
$n = 1$ and $\omega = 1 = \mathrm{HeckeCharacter.normPow}\,F\,0$, the partial standard $L$-series
away from any finite set $S$ has a genuine simple pole at $s = 1$, so no function analytic on
$\{s \in \mathbb{C} \mid 0 < \mathrm{Re}(s)\}$ can agree with it on
$\{s \in \mathbb{C} \mid 1 < \mathrm{Re}(s)\}$. -/
theorem not_exists_analyticOnNhd_partialStandardL_one (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ¬ ∃ L_fn : ℂ → ℂ,
      AnalyticOnNhd ℂ L_fn {s : ℂ | 0 < s.re} ∧
      Set.EqOn L_fn
        (LSeries (normCoeff F
          (partialStandardLIdealCoeff (n := 1) S (fun _ _ ↦ (1 : ℂˣ)))))
        {s : ℂ | 1 < s.re} := by
  rintro ⟨L_fn, hL_an, hL_eq⟩
  have hcoeff_eq : partialStandardLIdealCoeff (n := 1) S (fun _ _ ↦ (1 : ℂˣ)) =
      (MultiplicativeIdealWeight.ofBadPrimes (S : Set (HeightOneSpectrum (𝓞 F)))
        S.finite_toSet).toIdealArithmeticFunction := by
    have h := partialStandardLIdealCoeff_hecke_eq (F := F) HeckeCharacter.shift_one S
      (fun _ _ ↦ 1) (fun v _ ↦ by
        rw [unitaryHeckeWeight_one]
        simp [v.ne_bot])
    rw [unitaryHeckeWeight_one] at h
    simpa [MultiplicativeIdealWeight.one_restrictAway] using h
  have htend_res := TauCeti.tendsto_sub_one_mul_LSeries_ofBadPrimes (K := F) S
  rw [← hcoeff_eq] at htend_res
  have hcont_at : ContinuousAt L_fn ((1 : ℝ) : ℂ) :=
    (hL_an ((1 : ℝ) : ℂ) (by simp)).continuousAt
  have htend_zero : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) * L_fn (t : ℂ)) (𝓝[>] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1)) (𝓝[>] 1) (𝓝 (((1 : ℝ) : ℂ) - 1)) :=
      ((Complex.continuous_ofReal.sub continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ L_fn (t : ℂ)) (𝓝[>] 1) (𝓝 (L_fn ((1 : ℝ) : ℂ))) :=
      (hcont_at.comp (Complex.continuous_ofReal.continuousAt (x := 1))).tendsto.mono_left
        nhdsWithin_le_nhds
    simpa using h1.mul h2
  have htend_zero_L : Tendsto (fun t : ℝ ↦ ((t : ℂ) - 1) *
      LSeries (normCoeff F
        (partialStandardLIdealCoeff (n := 1) S (fun _ _ ↦ (1 : ℂˣ)))) (t : ℂ))
      (𝓝[>] 1) (𝓝 0) := by
    refine htend_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    rw [hL_eq (by simpa using ht)]
  have hlim_eq := tendsto_nhds_unique htend_res htend_zero_L
  exact TauCeti.dedekindZeta_residue_mul_prod_one_sub_absNorm_cpow_neg_one_ne_zero (K := F) S
    hlim_eq

end PaperLib.AutomorphicForm
