module

public import PaperLib.AlgebraicGeometry.Real.GradedQuadratic
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.LinearAlgebra.Projectivization.BaseChange

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective Conjugation, Conjugate-Pair Evaluations, and Sylvester Signature Bounds

For a variable index set $\sigma$ and an ideal $I \subseteq \mathbb{R}[X_i : i \in \sigma]$, this
module develops Galois conjugation $p \mapsto \overline{p}$ and the real inclusion
$\iota_{\mathbb{R}} : \mathbb{P}_{\mathbb{R}}(\mathbb{R}^\sigma) \hookrightarrow
\mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma)$, complex and real projective zero loci, homogeneous and
conjugate-pair point evaluations on $R_d = S_d / I_d$, conjugation-invariant point-evaluation
decompositions and lengths $\mathrm{clen}_I(\ell)$ and $\mathrm{mclen}(I)$, Hilbert's Strong
Nullstellensatz spanning over radical homogeneous ideals, and Sylvester inertia signature bounds
bounding `sigPos` and `sigNeg` of $\varphi_\ell$.

## Main declarations

* `Projectivization.conj`, `Projectivization.embedReal`, `Projectivization.projZeroLocus`,
  `Projectivization.realProjZeroLocus`: coordinatewise Galois conjugation on
  $\mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma)$, canonical real inclusion
  $\mathbb{P}_{\mathbb{R}}(\mathbb{R}^\sigma) \hookrightarrow
  \mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma)$, and complex/real projective zero loci.
* `Projectivization.embedReal_injective`, `Projectivization.conj_eq_self_iff_mem_range_embedReal`,
  `Projectivization.mem_projZeroLocus_conj_iff`: injectivity of $\iota_{\mathbb{R}}$, fixed-locus
  identification $\overline{p} = p \iff p \in \mathrm{im}(\iota_{\mathbb{R}})$, and conjugation
  invariance of $V_{\mathbb{P}}(I)$.
* `MvPolynomial.homogeneousPointEval`, `MvPolynomial.gradedQuotientPointEval`,
  `MvPolynomial.realGradedQuotientPointEval`, `MvPolynomial.conjugatePairEval`: homogeneous point
  evaluations $\mathrm{ev}_{I, d, v} : R_d \to_R A$, real evaluations, and conjugate-pair
  functionals $\mathrm{cpair}_{I, d}(z, v) : R_d \to_{\mathbb{R}} \mathbb{R}$.
* `MvPolynomial.IsConjPointDecomp`, `MvPolynomial.AdmitsConjPointDecomp`,
  `MvPolynomial.conjLength`, `MvPolynomial.minDenseConjLength`: conjugation-invariant
  point-evaluation decompositions of $\ell \in R_2^*$ of type $(r, c) \in \mathbb{N}^2$,
  conjugation-invariant length $\mathrm{clen}_I(\ell)$, and minimal dense threshold
  $\mathrm{mclen}(I)$.
* `MvPolynomial.span_realAndConjugatePairEvals_eq_top`,
  `MvPolynomial.exists_isConjPointDecomp_le_finrank`, `MvPolynomial.conjLength_le_finrank`,
  `MvPolynomial.minDenseConjLength_le_finrank`, `MvPolynomial.dense_conjLength_le_minDense`:
  radical homogeneous spanning and universal $\dim_{\mathbb{R}} R_2$ bounds.
* `MvPolynomial.sigPos_quotientInducedQuad_le`, `MvPolynomial.sigNeg_quotientInducedQuad_le`,
  `MvPolynomial.sigPos_quotientInducedQuad_le_conjLength`,
  `MvPolynomial.sigNeg_quotientInducedQuad_le_conjLength`: Sylvester inertia signature bounds
  $\sigma_+(\varphi_\ell) \le r_+ + c$, $\sigma_-(\varphi_\ell) \le r_- + c$, and
  $\sigma_\pm(\varphi_\ell) \le \mathrm{clen}_I(\ell)$.
* `Projectivization.exists_conj_eq_self`, `Projectivization.exists_conj_ne_self`,
  `MvPolynomial.exists_admitsConjPointDecomp`, `MvPolynomial.exists_not_admitsConjPointDecomp`:
  nontrivial positive and negative witnesses on $\mathbb{P}^1(\mathbb{C})$ and
  $\mathbb{R}[X_0, X_1]$.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Matrix Matrix.Norms.Elementwise

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Projectivization

section ConjugationAndZeroLocus
variable {σ : Type*}

/-- Coordinatewise complex conjugation $v \mapsto \overline{v}$ on $\mathbb{C}^\sigma$ as a
conjugate-semilinear map. -/
noncomputable def complexCoordConj : (σ → ℂ) →ₛₗ[starRingEnd ℂ] (σ → ℂ) where
  toFun v i := starRingEnd ℂ (v i)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional unfolding of `Projectivization.complexCoordConj`. -/
theorem complexCoordConj_def (v : σ → ℂ) : complexCoordConj v = fun i ↦ starRingEnd ℂ (v i) := rfl

/-- Evaluating `Projectivization.complexCoordConj v` at coordinate `i`. -/
@[simp, grind =] theorem complexCoordConj_apply (v : σ → ℂ) (i : σ) :
    complexCoordConj v i = starRingEnd ℂ (v i) := rfl

/-- Coordinatewise complex conjugation on $\mathbb{C}^\sigma$ is involutive. -/
@[simp, grind =] theorem complexCoordConj_involutive (v : σ → ℂ) :
    complexCoordConj (complexCoordConj v) = v := funext fun i ↦ Complex.conj_conj (v i)

/-- Coordinatewise complex conjugation on $\mathbb{C}^\sigma$ is injective. -/
theorem complexCoordConj_injective : Function.Injective (complexCoordConj (σ := σ)) :=
  Function.LeftInverse.injective complexCoordConj_involutive

/-- A complex vector vanishes after coordinatewise conjugation if and only if it is zero. -/
@[simp] theorem complexCoordConj_eq_zero_iff (v : σ → ℂ) : complexCoordConj v = 0 ↔ v = 0 :=
  ⟨fun h ↦ complexCoordConj_injective (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

/-- Galois conjugation $p \mapsto \overline{p}$ on complex projective space
$\mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma)$. -/
noncomputable def conj : ℙ ℂ (σ → ℂ) → ℙ ℂ (σ → ℂ) :=
  Projectivization.map complexCoordConj complexCoordConj_injective

/-- Definitional unfolding of `Projectivization.conj`. -/
theorem conj_def :
    conj (σ := σ) = Projectivization.map complexCoordConj complexCoordConj_injective := rfl

/-- Action of projective conjugation `Projectivization.conj` on homogeneous coordinates `[v]`. -/
@[simp, grind =] theorem conj_mk (v : σ → ℂ) (hv : v ≠ 0) :
    conj (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (complexCoordConj v) ((complexCoordConj_eq_zero_iff v).not.mpr hv) :=
  Projectivization.map_mk complexCoordConj complexCoordConj_injective v hv

/-- Projective conjugation $p \mapsto \overline{p}$ is an involution. -/
@[simp, grind =] theorem conj_conj (p : ℙ ℂ (σ → ℂ)) : conj (conj p) = p := by
  induction p using Projectivization.ind with | h v hv => simp [conj_mk]

/-- Canonical $\mathbb{R}$-to-$\mathbb{C}$ inclusion
$\iota_{\mathbb{R}} : \mathbb{P}_{\mathbb{R}}(\mathbb{R}^\sigma) \to
\mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma)$ via `RingHom.mapProjective Complex.ofRealHom`. -/
noncomputable def embedReal : ℙ ℝ (σ → ℝ) → ℙ ℂ (σ → ℂ) :=
  Complex.ofRealHom.mapProjective

/-- Definitional unfolding of `Projectivization.embedReal`. -/
theorem embedReal_def : embedReal (σ := σ) = Complex.ofRealHom.mapProjective := rfl

/-- Action of `Projectivization.embedReal` on homogeneous coordinates `[x]`. -/
@[simp, grind =] theorem embedReal_mk (x : σ → ℝ) (hx : x ≠ 0) :
    embedReal (Projectivization.mk ℝ x hx) =
      Projectivization.mk ℂ (Complex.ofRealHom ∘ x)
        (fun h ↦ hx (funext fun i ↦ Complex.ofReal_injective (by simpa using congrFun h i))) :=
  Complex.ofRealHom.mapProjective_mk x hx

/-- The canonical real inclusion $\iota_{\mathbb{R}} : \mathbb{P}_{\mathbb{R}}(\mathbb{R}^\sigma)
\to \mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma)$ is injective. -/
theorem embedReal_injective : Function.Injective (embedReal (σ := σ)) :=
  Complex.ofRealHom.mapProjective_injective

/-- Every point in the image of `Projectivization.embedReal` is fixed by projective conjugation. -/
@[simp, grind =] theorem conj_embedReal (p : ℙ ℝ (σ → ℝ)) :
    conj (embedReal p) = embedReal p := by
  induction p using Projectivization.ind with
  | h x hx =>
    rw [embedReal_mk, conj_mk]
    congr 1; ext i; exact Complex.conj_ofReal (x i)

/-- **Fixed locus of projective conjugation.** A point $p \in
\mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma)$ satisfies $\overline{p} = p$ if and only if
$p \in \mathrm{im}(\iota_{\mathbb{R}})$. -/
theorem conj_eq_self_iff_mem_range_embedReal (p : ℙ ℂ (σ → ℂ)) :
    conj p = p ↔ p ∈ Set.range (embedReal (σ := σ)) := by
  refine ⟨fun hp ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ conj_embedReal q⟩
  induction p using Projectivization.ind with | h v hv =>
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let w : σ → ℂ := (v i₀)⁻¹ • v
  have hw_ne : w ≠ 0 := smul_ne_zero (inv_ne_zero hi₀) hv
  have hmk_w : Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw_ne := by
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (v i₀) hi₀, by simp [w, Units.smul_def, smul_smul, mul_inv_cancel₀ hi₀]⟩
  have hw_i₀ : w i₀ = 1 := by simp [w, inv_mul_cancel₀ hi₀]
  rw [hmk_w, conj_mk, Projectivization.mk_eq_mk_iff] at hp
  obtain ⟨c, hc⟩ := hp
  have hc1 : (c : ℂ) = 1 := by simpa [Units.smul_def, hw_i₀] using congr_fun hc i₀
  let x : σ → ℝ := fun i ↦ (w i).re
  have hwx : Complex.ofRealHom ∘ x = w := by
    ext i
    have hi := congr_fun hc i
    simp only [Units.smul_def, hc1, one_smul, complexCoordConj_apply] at hi
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hi.symm).symm
  have hx_ne : x ≠ 0 := fun h0 ↦ hw_ne (hwx.symm.trans (by ext; simp [h0]))
  refine ⟨Projectivization.mk ℝ x hx_ne, ?_⟩
  rw [embedReal_mk, hmk_w, Projectivization.mk_eq_mk_iff' ℂ _ _ _ hw_ne]
  exact ⟨1, by simp [hwx]⟩

/-- Coordinate form of conjugation fixation: `[v]` is fixed by `Projectivization.conj` if and only
if `v` is a nonzero complex scalar multiple of a real nonzero vector. -/
theorem conj_mk_eq_self_iff_exists_real {v : σ → ℂ} (hv : v ≠ 0) :
    conj (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ v hv ↔
      ∃ (x : σ → ℝ) (_ : x ≠ 0) (c : ℂˣ), v = c • (Complex.ofRealHom ∘ x) := by
  rw [conj_eq_self_iff_mem_range_embedReal]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨x, hx, c, hvc⟩ ↦ ?_⟩
  · induction p using Projectivization.ind with | h x hx =>
    rw [embedReal_mk, Projectivization.mk_eq_mk_iff] at hp
    obtain ⟨c, hc⟩ := hp
    exact ⟨x, hx, c⁻¹, by rw [← hc, inv_smul_smul]⟩
  · subst hvc
    refine ⟨Projectivization.mk ℝ x hx, ?_⟩
    rw [embedReal_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨c⁻¹, inv_smul_smul c _⟩

/-- The complex projective zero locus $V_{\mathbb{P}}(I) = \{[v] \in
\mathbb{P}_{\mathbb{C}}(\mathbb{C}^\sigma) \mid \forall f \in I,\, \forall \widehat{v} \in [v],\,
f(\widehat{v}) = 0\}$ of $I \subseteq \mathbb{R}[X_i : i \in \sigma]$. -/
def projZeroLocus (I : Ideal (MvPolynomial σ ℝ)) : Set (ℙ ℂ (σ → ℂ)) :=
  {p | ∀ v : σ → ℂ, ∀ hv : v ≠ 0, Projectivization.mk ℂ v hv = p → v ∈ MvPolynomial.zeroLocus ℂ I}

/-- Definitional unfolding of `Projectivization.projZeroLocus`. -/
theorem projZeroLocus_def (I : Ideal (MvPolynomial σ ℝ)) :
    projZeroLocus I = {p | ∀ v : σ → ℂ, ∀ hv : v ≠ 0,
      Projectivization.mk ℂ v hv = p → v ∈ MvPolynomial.zeroLocus ℂ I} := rfl

/-- Membership characterization for the complex projective zero locus
`Projectivization.projZeroLocus`. -/
@[grind =] theorem mem_projZeroLocus_iff (I : Ideal (MvPolynomial σ ℝ)) (p : ℙ ℂ (σ → ℂ)) :
    p ∈ projZeroLocus I ↔
      ∀ v : σ → ℂ, ∀ hv : v ≠ 0,
        Projectivization.mk ℂ v hv = p → v ∈ MvPolynomial.zeroLocus ℂ I := Iff.rfl

/-- The real projective zero locus $V_{\mathbb{P}, \mathbb{R}}(I) =
\iota_{\mathbb{R}}^{-1}(V_{\mathbb{P}}(I)) \subseteq \mathbb{P}_{\mathbb{R}}(\mathbb{R}^\sigma)$. -/
noncomputable def realProjZeroLocus (I : Ideal (MvPolynomial σ ℝ)) : Set (ℙ ℝ (σ → ℝ)) :=
  embedReal ⁻¹' projZeroLocus I

/-- Definitional unfolding of `Projectivization.realProjZeroLocus`. -/
theorem realProjZeroLocus_def (I : Ideal (MvPolynomial σ ℝ)) :
    realProjZeroLocus I = embedReal ⁻¹' projZeroLocus I := rfl

/-- Membership characterization for the real projective zero locus
`Projectivization.realProjZeroLocus`. -/
@[simp, grind =] theorem mem_realProjZeroLocus_iff (I : Ideal (MvPolynomial σ ℝ))
    (p : ℙ ℝ (σ → ℝ)) : p ∈ realProjZeroLocus I ↔ embedReal p ∈ projZeroLocus I := Iff.rfl

private lemma aeval_complexCoordConj (f : MvPolynomial σ ℝ) (v : σ → ℂ) :
    MvPolynomial.aeval (complexCoordConj v) f = starRingEnd ℂ (MvPolynomial.aeval v f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      complexCoordConj_apply]

/-- Galois conjugation preserves the complex projective zero locus $V_{\mathbb{P}}(I)$ of every
ideal $I \subseteq \mathbb{R}[X_i : i \in \sigma]$. -/
theorem conj_mem_projZeroLocus {I : Ideal (MvPolynomial σ ℝ)} {p : ℙ ℂ (σ → ℂ)}
    (hp : p ∈ projZeroLocus I) : conj p ∈ projZeroLocus I := by
  rw [mem_projZeroLocus_iff]
  intro v hv hmk
  have hv_bar : complexCoordConj v ≠ 0 := (complexCoordConj_eq_zero_iff v).not.mpr hv
  have hmk' : Projectivization.mk ℂ (complexCoordConj v) hv_bar = p := by
    rw [← conj_mk v hv, hmk, conj_conj]
  have hmem := hp (complexCoordConj v) hv_bar hmk'
  rw [MvPolynomial.mem_zeroLocus_iff] at hmem ⊢
  intro f hf
  have hbar := hmem f hf
  rw [aeval_complexCoordConj, starRingEnd_apply, star_eq_zero] at hbar
  exact hbar

/-- Equivalence form of conjugation invariance: $p \in V_{\mathbb{P}}(I) \iff \overline{p} \in
V_{\mathbb{P}}(I)$. -/
@[grind =] theorem mem_projZeroLocus_conj_iff (I : Ideal (MvPolynomial σ ℝ))
    (p : ℙ ℂ (σ → ℂ)) : conj p ∈ projZeroLocus I ↔ p ∈ projZeroLocus I :=
  ⟨fun h ↦ conj_conj p ▸ conj_mem_projZeroLocus h, conj_mem_projZeroLocus⟩

/-- Positive non-vacuity witness on $\mathbb{P}^1(\mathbb{C})$: $[1 : 0]$ is fixed by projective
conjugation. -/
theorem exists_conj_eq_self : ∃ p : ℙ ℂ (Fin 2 → ℂ), conj p = p :=
  ⟨embedReal (Projectivization.mk ℝ (![1, 0] : Fin 2 → ℝ) fun h ↦ one_ne_zero (congr_fun h 0)),
    conj_embedReal _⟩

/-- Negative non-tautology witness on $\mathbb{P}^1(\mathbb{C})$: $[i : 1]$ is not fixed by
projective conjugation. -/
theorem exists_conj_ne_self : ∃ p : ℙ ℂ (Fin 2 → ℂ), conj p ≠ p := by
  have hv : (![Complex.I, 1] : Fin 2 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 1)
  refine ⟨Projectivization.mk ℂ ![Complex.I, 1] hv, ?_⟩
  rw [conj_mk, ne_eq, Projectivization.mk_eq_mk_iff]
  rintro ⟨c, hc⟩
  have h1 : (c : ℂ) = 1 := by simpa [Units.smul_def] using congr_fun hc 1
  have h0 : Complex.I = -Complex.I := by simpa [Units.smul_def, h1] using congr_fun hc 0
  exact mul_ne_zero (two_ne_zero' ℂ) Complex.I_ne_zero (by linear_combination h0)

end ConjugationAndZeroLocus
end Projectivization

namespace MvPolynomial

section PointEvaluation

/-- Homogeneous point-evaluation $R$-linear map $\mathrm{ev}_{d, v} : S_d \to_R A$ sending
$f \in S_d$ to $f(v) \in A$. -/
noncomputable def homogeneousPointEval {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : ℕ) (v : σ → A) : homogeneousSubmodule σ R d →ₗ[R] A :=
  (aeval v).toLinearMap.comp (homogeneousSubmodule σ R d).subtype

/-- Definitional unfolding of `MvPolynomial.homogeneousPointEval`. -/
theorem homogeneousPointEval_def {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (d : ℕ) (v : σ → A) :
    homogeneousPointEval d v = (aeval v).toLinearMap.comp (homogeneousSubmodule σ R d).subtype :=
  rfl

/-- Applying `MvPolynomial.homogeneousPointEval d v` to a homogeneous polynomial evaluates it at
`v`. -/
@[simp, grind =] theorem homogeneousPointEval_apply {σ R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (d : ℕ) (v : σ → A) (f : homogeneousSubmodule σ R d) :
    homogeneousPointEval d v f = aeval v f.1 := rfl

/-- Graded-quotient point-evaluation $R$-linear map $\mathrm{ev}_{I, d, v} : R_d \to_R A$ sending
$[f] \in R_d = S_d / I_d$ to $f(v) \in A$ whenever $v \in A^\sigma$ annihilates $I_d$ (covering
$v \in \mathbb{C}^\sigma$ with $A = \mathbb{C}$ and $p \in \mathbb{R}^\sigma$ with $A =
\mathbb{R}$). -/
noncomputable def gradedQuotientPointEval {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal (MvPolynomial σ R)) (d : ℕ) (v : σ → A)
    (hv : ∀ f ∈ idealHomogeneousSubmodule I d, aeval v f.1 = 0) :
    GradedQuotient I d →ₗ[R] A :=
  (idealHomogeneousSubmodule I d).liftQ (homogeneousPointEval d v) hv

/-- Definitional unfolding of `MvPolynomial.gradedQuotientPointEval`. -/
theorem gradedQuotientPointEval_def {σ R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal (MvPolynomial σ R)) (d : ℕ) (v : σ → A)
    (hv : ∀ f ∈ idealHomogeneousSubmodule I d, aeval v f.1 = 0) :
    gradedQuotientPointEval I d v hv =
      (idealHomogeneousSubmodule I d).liftQ (homogeneousPointEval d v) hv := rfl

/-- Evaluating `MvPolynomial.gradedQuotientPointEval` on a coset `mkGradedQuotient I d f`. -/
@[simp, grind =] theorem gradedQuotientPointEval_mk {σ R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (I : Ideal (MvPolynomial σ R)) (d : ℕ) (v : σ → A)
    (hv : ∀ f ∈ idealHomogeneousSubmodule I d, aeval v f.1 = 0)
    (f : homogeneousSubmodule σ R d) :
    gradedQuotientPointEval I d v hv (mkGradedQuotient I d f) = aeval v f.1 := rfl

/-- Real graded-quotient point evaluation $\mathrm{ev}_{I, d, p} : R_d \to_{\mathbb{R}} \mathbb{R}$
for $p \in \mathbb{R}^\sigma$ annihilating $I_d$. -/
noncomputable def realGradedQuotientPointEval {σ : Type*}
    (I : Ideal (MvPolynomial σ ℝ)) (d : ℕ) (p : σ → ℝ)
    (hp : ∀ f ∈ idealHomogeneousSubmodule I d, eval p f.1 = 0) :
    Module.Dual ℝ (GradedQuotient I d) :=
  gradedQuotientPointEval I d p fun f hf ↦ by rw [aeval_eq_eval]; exact hp f hf

/-- Definitional unfolding of `MvPolynomial.realGradedQuotientPointEval`. -/
theorem realGradedQuotientPointEval_def {σ : Type*}
    (I : Ideal (MvPolynomial σ ℝ)) (d : ℕ) (p : σ → ℝ)
    (hp : ∀ f ∈ idealHomogeneousSubmodule I d, eval p f.1 = 0) :
    realGradedQuotientPointEval I d p hp =
      gradedQuotientPointEval I d p (fun f hf ↦ by rw [aeval_eq_eval]; exact hp f hf) := rfl

/-- Evaluating `MvPolynomial.realGradedQuotientPointEval` on a coset `mkGradedQuotient I d f`. -/
@[simp, grind =] theorem realGradedQuotientPointEval_mk {σ : Type*}
    (I : Ideal (MvPolynomial σ ℝ)) (d : ℕ) (p : σ → ℝ)
    (hp : ∀ f ∈ idealHomogeneousSubmodule I d, eval p f.1 = 0)
    (f : homogeneousSubmodule σ ℝ d) :
    realGradedQuotientPointEval I d p hp (mkGradedQuotient I d f) = eval p f.1 := by
  rw [realGradedQuotientPointEval_def, gradedQuotientPointEval_mk, aeval_eq_eval]

/-- Every point `v ∈ zeroLocus K I` annihilates `idealHomogeneousSubmodule I d` under `aeval v`. -/
theorem aeval_eq_zero_of_mem_zeroLocus {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial σ k)} {v : σ → K} (hv : v ∈ zeroLocus K I) (d : ℕ) :
    ∀ f ∈ idealHomogeneousSubmodule I d, aeval v f.1 = 0 := fun f hf ↦ hv f.1 hf

/-- Every point `p ∈ zeroLocus K I` annihilates `idealHomogeneousSubmodule I d` under `eval p`. -/
theorem eval_eq_zero_of_mem_zeroLocus {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {p : σ → K} (hp : p ∈ zeroLocus K I) (d : ℕ) :
    ∀ f ∈ idealHomogeneousSubmodule I d, eval p f.1 = 0 := fun f hf ↦ by
  rw [← aeval_eq_eval]; exact hp f.1 hf

/-- Conjugate-pair functional $\mathrm{cpair}_{I, d}(z, v) : R_d \to_{\mathbb{R}} \mathbb{R}$
sending $[f] \in R_d$ to $2 \, \mathrm{Re}(z f(v))$ for $z \in \mathbb{C}$ and $v \in
\mathbb{C}^\sigma$ annihilating $I_d$. -/
noncomputable def conjugatePairEval {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) (d : ℕ)
    (z : ℂ) (v : σ → ℂ) (hv : ∀ f ∈ idealHomogeneousSubmodule I d, aeval v f.1 = 0) :
    Module.Dual ℝ (GradedQuotient I d) :=
  (idealHomogeneousSubmodule I d).liftQ
    { toFun := fun f : homogeneousSubmodule σ ℝ d ↦ 2 * (z * aeval v f.1).re
      map_add' := fun f g ↦ by simp [mul_add]
      map_smul' := fun r f ↦ by
        have hsm : aeval v (r • f).1 = (r : ℂ) * aeval v f.1 := by
          rw [Submodule.coe_smul, map_smul, Complex.real_smul]
        have hmul : z * ((r : ℂ) * aeval v f.1) = (r : ℂ) * (z * aeval v f.1) := by ring
        rw [hsm, hmul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul]; ring }
    fun f hf ↦ by simp [hv f hf]

/-- Evaluating `MvPolynomial.conjugatePairEval` on a coset `mkGradedQuotient I d f`. -/
@[simp, grind =] theorem conjugatePairEval_mk {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) (d : ℕ)
    (z : ℂ) (v : σ → ℂ) (hv : ∀ f ∈ idealHomogeneousSubmodule I d, aeval v f.1 = 0)
    (f : homogeneousSubmodule σ ℝ d) :
    conjugatePairEval I d z v hv (mkGradedQuotient I d f) = 2 * (z * aeval v f.1).re := rfl

/-- Scaling a conjugate-pair functional by `t : ℝ` multiplies its complex weight `z` by `t`. -/
@[simp, grind =] theorem smul_conjugatePairEval {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) (d : ℕ)
    (t : ℝ) (z : ℂ) (v : σ → ℂ) (hv : ∀ f ∈ idealHomogeneousSubmodule I d, aeval v f.1 = 0) :
    t • conjugatePairEval I d z v hv = conjugatePairEval I d ((t : ℂ) * z) v hv := by
  refine LinearMap.ext fun q ↦ ?_
  obtain ⟨f, rfl⟩ := mkGradedQuotient_surjective I d q
  rw [LinearMap.smul_apply, conjugatePairEval_mk, conjugatePairEval_mk, mul_assoc,
    Complex.re_ofReal_mul, smul_eq_mul]; ring

end PointEvaluation

/-! ### Conjugation-invariant point-evaluation decompositions and lengths -/

section ConjugationLength

/-- Normed additive group structure on $R_2^* = \mathrm{Hom}_{\mathbb{R}}(R_2, \mathbb{R})$ over
finite $\sigma$, induced along the injective linear representation `quotientAssociatedMatrix I`
from the elementwise supremum norm on $\mathrm{Mat}_{\sigma \times \sigma}(\mathbb{R})$. -/
noncomputable instance instNormedAddCommGroupDualGradedQuotientTwo {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ ℝ)) :
    NormedAddCommGroup (Module.Dual ℝ (GradedQuotient I 2)) :=
  NormedAddCommGroup.induced _ (Matrix σ σ ℝ) (quotientAssociatedMatrix I)
    (quotientAssociatedMatrix_injective I)

/-- Normed $\mathbb{R}$-vector space structure on $R_2^*$ over finite $\sigma$, giving the
canonical Hausdorff Euclidean topology on the finite-dimensional vector space $R_2^*$. -/
noncomputable instance instNormedSpaceDualGradedQuotientTwo {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ ℝ)) :
    NormedSpace ℝ (Module.Dual ℝ (GradedQuotient I 2)) :=
  NormedSpace.induced ℝ _ (Matrix σ σ ℝ) (quotientAssociatedMatrix I)

/-- Predicate asserting that data $(a, p, z, q)$ of type $(r, c) \in \mathbb{N}^2$ forms a
*conjugation-invariant point-evaluation decomposition* of $\ell \in R_2^*$: each $p_j \in
\mathcal{V}_{\mathbb{R}}(I) \setminus \{0\}$, each $q_k \in \mathcal{V}_{\mathbb{C}}(I) \setminus
\{0\}$ has nonreal projective class $\overline{[q_k]} \ne [q_k]$, and
$\ell = \sum_{j=1}^r a_j \, \mathrm{ev}_{I, 2, p_j} +
\sum_{k=1}^c \mathrm{cpair}_{I, 2}(z_k, q_k)$. -/
def IsConjPointDecomp {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) {r c : ℕ}
    (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ) (q : Fin c → (σ → ℂ)) : Prop :=
  (∀ j : Fin r, p j ∈ zeroLocus ℝ I) ∧
  (∀ j : Fin r, p j ≠ 0) ∧
  (∀ k : Fin c, q k ∈ zeroLocus ℂ I) ∧
  ∃ hq_ne : ∀ k : Fin c, q k ≠ 0,
    (∀ k : Fin c,
      Projectivization.conj (Projectivization.mk ℂ (q k) (hq_ne k)) ≠
        Projectivization.mk ℂ (q k) (hq_ne k)) ∧
    ∀ f : homogeneousSubmodule σ ℝ 2,
      ℓ (mkGradedQuotient I 2 f) =
        (∑ j : Fin r, a j * eval (p j) f.1) +
          ∑ k : Fin c, 2 * (z k * aeval (q k) f.1).re

/-- Characterization of `MvPolynomial.IsConjPointDecomp` by its defining conditions. -/
@[grind =] theorem isConjPointDecomp_iff {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) {r c : ℕ}
    (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ) (q : Fin c → (σ → ℂ)) :
    IsConjPointDecomp I ℓ a p z q ↔
      (∀ j : Fin r, p j ∈ zeroLocus ℝ I) ∧ (∀ j : Fin r, p j ≠ 0) ∧
      (∀ k : Fin c, q k ∈ zeroLocus ℂ I) ∧
      ∃ hq_ne : ∀ k : Fin c, q k ≠ 0,
        (∀ k : Fin c,
          Projectivization.conj (Projectivization.mk ℂ (q k) (hq_ne k)) ≠
            Projectivization.mk ℂ (q k) (hq_ne k)) ∧
        ∀ f : homogeneousSubmodule σ ℝ 2,
          ℓ (mkGradedQuotient I 2 f) =
            (∑ j : Fin r, a j * eval (p j) f.1) +
              ∑ k : Fin c, 2 * (z k * aeval (q k) f.1).re := Iff.rfl

/-- Functional-sum form of `IsConjPointDecomp`: $\ell = \sum_j a_j \, \mathrm{ev}_{I, 2, p_j} +
\sum_k \mathrm{cpair}_{I, 2}(z_k, q_k)$ in $R_2^*$. -/
theorem IsConjPointDecomp.eq_sum_pointEvals {σ : Type*} {I : Ideal (MvPolynomial σ ℝ)}
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} {r c : ℕ}
    {a : Fin r → ℝ} {p : Fin r → (σ → ℝ)} {z : Fin c → ℂ} {q : Fin c → (σ → ℂ)}
    (hd : IsConjPointDecomp I ℓ a p z q) :
    ℓ = (∑ j : Fin r,
          a j • realGradedQuotientPointEval I 2 (p j)
            (eval_eq_zero_of_mem_zeroLocus (hd.1 j) 2)) +
        ∑ k : Fin c,
          conjugatePairEval I 2 (z k) (q k)
            (aeval_eq_zero_of_mem_zeroLocus (hd.2.2.1 k) 2) := by
  obtain ⟨_, _, _, _, _, hev⟩ := hd
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨f, rfl⟩ := mkGradedQuotient_surjective I 2 x
  rw [hev f, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [LinearMap.smul_apply, realGradedQuotientPointEval_mk, smul_eq_mul]
  · rw [conjugatePairEval_mk]

/-- Negating all real and complex weights of a conjugation-invariant decomposition of $\ell$ yields
a conjugation-invariant decomposition of $-\ell$. -/
theorem IsConjPointDecomp.neg {σ : Type*} {I : Ideal (MvPolynomial σ ℝ)}
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} {r c : ℕ}
    {a : Fin r → ℝ} {p : Fin r → (σ → ℝ)} {z : Fin c → ℂ} {q : Fin c → (σ → ℂ)}
    (hd : IsConjPointDecomp I ℓ a p z q) :
    IsConjPointDecomp I (-ℓ) (-a) p (-z) q := by
  obtain ⟨hp_mem, hp_ne, hq_mem, hq_ne, hq_nreal, hev⟩ := hd
  refine ⟨hp_mem, hp_ne, hq_mem, hq_ne, hq_nreal, fun f ↦ ?_⟩
  rw [LinearMap.neg_apply, hev f]
  simp only [Pi.neg_apply, neg_mul, Complex.neg_re, mul_neg, Finset.sum_neg_distrib]; ring

/-- Predicate asserting that $\ell \in R_2^*$ admits at least one conjugation-invariant
point-evaluation decomposition. -/
def AdmitsConjPointDecomp {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) : Prop :=
  ∃ (r c : ℕ) (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ) (q : Fin c → (σ → ℂ)),
    IsConjPointDecomp I ℓ a p z q

/-- Characterization of `MvPolynomial.AdmitsConjPointDecomp` as existence of a decomposition. -/
@[grind =] theorem admitsConjPointDecomp_iff {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    AdmitsConjPointDecomp I ℓ ↔
      ∃ (r c : ℕ) (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ) (q : Fin c → (σ → ℂ)),
        IsConjPointDecomp I ℓ a p z q := Iff.rfl

/-- The *conjugation-invariant length* $\mathrm{clen}_I(\ell) \in \mathbb{N}$ of $\ell \in R_2^*$,
defined as the infimum of $r + c$ over all conjugation-invariant point-evaluation decompositions of
$\ell$ ($0$ if none exists). -/
noncomputable def conjLength {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) : ℕ :=
  sInf {k : ℕ | ∃ (r c : ℕ) (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ)
    (q : Fin c → (σ → ℂ)), r + c = k ∧ IsConjPointDecomp I ℓ a p z q}

/-- Definitional unfolding of `MvPolynomial.conjLength`. -/
theorem conjLength_def {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    conjLength I ℓ =
      sInf {k : ℕ | ∃ (r c : ℕ) (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ)
        (q : Fin c → (σ → ℂ)), r + c = k ∧ IsConjPointDecomp I ℓ a p z q} := rfl

/-- Any conjugation-invariant decomposition of type `(r, c)` bounds `conjLength I ℓ` by `r + c`. -/
theorem conjLength_le_of_isConjPointDecomp {σ : Type*} {I : Ideal (MvPolynomial σ ℝ)}
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} {r c : ℕ}
    {a : Fin r → ℝ} {p : Fin r → (σ → ℝ)} {z : Fin c → ℂ} {q : Fin c → (σ → ℂ)}
    (hd : IsConjPointDecomp I ℓ a p z q) : conjLength I ℓ ≤ r + c :=
  Nat.sInf_le ⟨r, c, a, p, z, q, rfl, hd⟩

/-- Whenever $\ell$ admits a conjugation-invariant decomposition, $\mathrm{clen}_I(\ell)$ is
attained by a decomposition with $r + c = \mathrm{clen}_I(\ell)$. -/
theorem exists_eq_conjLength_of_admits {σ : Type*} {I : Ideal (MvPolynomial σ ℝ)}
    {ℓ : Module.Dual ℝ (GradedQuotient I 2)} (h : AdmitsConjPointDecomp I ℓ) :
    ∃ (r c : ℕ) (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ) (q : Fin c → (σ → ℂ)),
      r + c = conjLength I ℓ ∧ IsConjPointDecomp I ℓ a p z q := by
  obtain ⟨r₀, c₀, a₀, p₀, z₀, q₀, hd₀⟩ := h
  have hne : {k : ℕ | ∃ (r c : ℕ) (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ)
      (q : Fin c → (σ → ℂ)), r + c = k ∧ IsConjPointDecomp I ℓ a p z q}.Nonempty :=
    ⟨r₀ + c₀, r₀, c₀, a₀, p₀, z₀, q₀, rfl, hd₀⟩
  exact Nat.sInf_mem hne

/-- The zero functional has conjugation-invariant length `0`. -/
@[simp, grind =] theorem conjLength_zero {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) :
    conjLength I 0 = 0 :=
  Nat.eq_zero_of_le_zero <| conjLength_le_of_isConjPointDecomp
    (r := 0) (c := 0) (a := Fin.elim0) (p := Fin.elim0) (z := Fin.elim0) (q := Fin.elim0)
    ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
      fun _ ↦ by simp⟩

/-- Conjugation-invariant length is invariant under negation of the functional. -/
@[simp, grind =] theorem conjLength_neg {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) : conjLength I (-ℓ) = conjLength I ℓ := by
  rw [conjLength_def, conjLength_def]; congr 1; ext k
  refine ⟨fun ⟨r, c, a, p, z, q, hrc, hd⟩ ↦ ⟨r, c, -a, p, -z, q, hrc, ?_⟩,
    fun ⟨r, c, a, p, z, q, hrc, hd⟩ ↦ ⟨r, c, -a, p, -z, q, hrc, hd.neg⟩⟩
  simpa using hd.neg

/-- Minimal dense conjugation-invariant length threshold $\mathrm{mclen}(I) \in \mathbb{N}$ of an
ideal $I \subseteq \mathbb{R}[X_i : i \in \sigma]$ over finite $\sigma$, defined as the infimum of
$k \in \mathbb{N}$ for which $\{\ell \in R_2^* \mid \mathrm{clen}_I(\ell) \le k\}$ is dense in
$R_2^*$. -/
noncomputable def minDenseConjLength {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial σ ℝ)) : ℕ :=
  sInf {k : ℕ | Dense {ℓ : Module.Dual ℝ (GradedQuotient I 2) | conjLength I ℓ ≤ k}}

/-- Definitional unfolding of `MvPolynomial.minDenseConjLength`. -/
theorem minDenseConjLength_def {σ : Type*} [Fintype σ] (I : Ideal (MvPolynomial σ ℝ)) :
    minDenseConjLength I =
      sInf {k : ℕ | Dense {ℓ : Module.Dual ℝ (GradedQuotient I 2) | conjLength I ℓ ≤ k}} := rfl

/-- If the locus of functionals of conjugation length at most `k` is dense, then
`minDenseConjLength I ≤ k`. -/
theorem minDenseConjLength_le_of_dense {σ : Type*} [Fintype σ] {I : Ideal (MvPolynomial σ ℝ)}
    {k : ℕ} (hdense : Dense {ℓ : Module.Dual ℝ (GradedQuotient I 2) | conjLength I ℓ ≤ k}) :
    minDenseConjLength I ≤ k :=
  Nat.sInf_le hdense

end ConjugationLength

/-! ### Radical homogeneous Nullstellensatz spanning and universal length bounds -/

section RadicalSpanning

private lemma smul_mem_zeroLocus_of_isHomogeneous {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] {I : Ideal (MvPolynomial σ k)}
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (c : K) {v : σ → K}
    (hv : v ∈ zeroLocus K I) : c • v ∈ zeroLocus K I := by
  classical
  rw [mem_zeroLocus_iff] at hv ⊢
  intro f hf
  rw [← sum_homogeneousComponent f, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hd_mem : homogeneousComponent d f ∈ I := homogeneousComponent_mem_of_mem hI hf d
  rw [(homogeneousComponent_isHomogeneous d f).aeval_smul_of_algebra, hv _ hd_mem, smul_zero]

private lemma ofReal_comp_mem_zeroLocus_iff {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (x : σ → ℝ) : (Complex.ofRealHom ∘ x) ∈ zeroLocus ℂ I ↔ x ∈ zeroLocus ℝ I := by
  change (algebraMap ℝ ℂ ∘ x) ∈ zeroLocus ℂ I ↔ x ∈ zeroLocus ℝ I
  simp only [mem_zeroLocus_iff,
    aeval_algebraMap_eq_zero_iff_of_injective (B := ℂ) Complex.ofReal_injective]

/-- Generating set $G_I \subseteq R_2^*$ of real point evaluations at nonzero points of
$\mathcal{V}_{\mathbb{R}}(I)$ and conjugate-pair evaluations at nonreal points of
$\mathcal{V}_{\mathbb{C}}(I)$. -/
def realAndConjugatePairEvalGenSet {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) :
    Set (Module.Dual ℝ (GradedQuotient I 2)) :=
  {μ | (∃ (p : σ → ℝ) (hp : p ∈ zeroLocus ℝ I), p ≠ 0 ∧
        μ = realGradedQuotientPointEval I 2 p (eval_eq_zero_of_mem_zeroLocus hp 2)) ∨
      ∃ (z : ℂ) (q : σ → ℂ) (hq : q ∈ zeroLocus ℂ I) (hq0 : q ≠ 0),
        Projectivization.conj (Projectivization.mk ℂ q hq0) ≠ Projectivization.mk ℂ q hq0 ∧
        μ = conjugatePairEval I 2 z q (aeval_eq_zero_of_mem_zeroLocus hq 2)}

/-- Definitional unfolding of `MvPolynomial.realAndConjugatePairEvalGenSet`. -/
theorem realAndConjugatePairEvalGenSet_def {σ : Type*} (I : Ideal (MvPolynomial σ ℝ)) :
    realAndConjugatePairEvalGenSet I =
      {μ | (∃ (p : σ → ℝ) (hp : p ∈ zeroLocus ℝ I), p ≠ 0 ∧
            μ = realGradedQuotientPointEval I 2 p (eval_eq_zero_of_mem_zeroLocus hp 2)) ∨
          ∃ (z : ℂ) (q : σ → ℂ) (hq : q ∈ zeroLocus ℂ I) (hq0 : q ≠ 0),
            Projectivization.conj (Projectivization.mk ℂ q hq0) ≠ Projectivization.mk ℂ q hq0 ∧
            μ = conjugatePairEval I 2 z q (aeval_eq_zero_of_mem_zeroLocus hq 2)} := rfl

/-- **Radical homogeneous spanning theorem.** For finite $\sigma$ and any homogeneous radical ideal
$I \subseteq \mathbb{R}[X_i : i \in \sigma]$, the $\mathbb{R}$-linear span of
`realAndConjugatePairEvalGenSet I` equals all of $R_2^*$. -/
theorem span_realAndConjugatePairEvals_eq_top {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)}
    (hI_hom : I.IsHomogeneous (homogeneousSubmodule σ ℝ)) (hI_rad : I.IsRadical) :
    Submodule.span ℝ (realAndConjugatePairEvalGenSet I) = ⊤ := by
  classical
  let W := Submodule.span ℝ (realAndConjugatePairEvalGenSet I)
  by_contra hW_ne
  have hco_ne : W.dualCoannihilator ≠ ⊥ := fun hco ↦ hW_ne <| by
    have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hco, finrank_bot, add_zero, ← Subspace.dual_finrank_eq (V := GradedQuotient I 2)] at hdim
    exact Submodule.eq_top_of_finrank_eq hdim
  obtain ⟨q₀, hq₀_co, hq₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hco_ne
  obtain ⟨f, rfl⟩ := mkGradedQuotient_surjective I 2 q₀
  have hvan_G : ∀ μ ∈ realAndConjugatePairEvalGenSet I, μ (mkGradedQuotient I 2 f) = 0 :=
    fun μ hμ ↦ (Submodule.mem_dualCoannihilator _).mp hq₀_co μ (Submodule.subset_span hμ)
  have hf_van : f.1 ∈ vanishingIdeal ℝ (zeroLocus ℂ I) := by
    rw [mem_vanishingIdeal_iff]; intro v hv
    by_cases hv0 : v = 0
    · subst hv0
      simpa using f.2.aeval_smul_of_algebra (0 : σ → ℂ) (0 : ℂ)
    · by_cases hreal :
        Projectivization.conj (Projectivization.mk ℂ v hv0) = Projectivization.mk ℂ v hv0
      · obtain ⟨x, hx0, c, rfl⟩ :=
          (Projectivization.conj_mk_eq_self_iff_exists_real hv0).mp hreal
        have hrx_mem : (Complex.ofRealHom ∘ x) ∈ zeroLocus ℂ I := by
          simpa [Units.smul_def, inv_smul_smul₀ c.ne_zero] using
            smul_mem_zeroLocus_of_isHomogeneous hI_hom (c : ℂ)⁻¹ hv
        have hx_mem : x ∈ zeroLocus ℝ I := (ofReal_comp_mem_zeroLocus_iff I x).mp hrx_mem
        have hev_x : eval x f.1 = 0 := by
          simpa [realGradedQuotientPointEval_mk] using hvan_G _ (Or.inl ⟨x, hx_mem, hx0, rfl⟩)
        rw [Units.smul_def, f.2.aeval_smul_of_algebra]
        change (c : ℂ) ^ 2 • aeval (algebraMap ℝ ℂ ∘ x) f.1 = 0
        rw [aeval_algebraMap_apply ℂ x f.1, aeval_eq_eval, hev_x, map_zero, smul_zero]
      · have hre : (aeval v f.1).re = 0 := by
          have h1 := hvan_G _ (Or.inr ⟨(2 : ℂ)⁻¹, v, hv, hv0, hreal, rfl⟩)
          rw [conjugatePairEval_mk] at h1
          have hmul : (2 : ℝ) * (((2 : ℂ)⁻¹ * aeval v f.1).re) = (aeval v f.1).re := by
            have : (2 : ℂ)⁻¹ * aeval v f.1 = ((2⁻¹ : ℝ) : ℂ) * aeval v f.1 := by norm_num
            rw [this, Complex.re_ofReal_mul]; ring
          linarith
        have him : (aeval v f.1).im = 0 := by
          have h2 := hvan_G _ (Or.inr ⟨-(Complex.I / 2), v, hv, hv0, hreal, rfl⟩)
          rw [conjugatePairEval_mk] at h2
          have hre_calc : (-(Complex.I / 2) * aeval v f.1).re = (aeval v f.1).im / 2 := by
            simp [div_eq_mul_inv, Complex.mul_re]; ring
          linarith
        exact Complex.ext hre him
  rw [vanishingIdeal_zeroLocus_eq_radical, hI_rad.radical] at hf_van
  exact hq₀_ne ((mkGradedQuotient_eq_zero_iff I 2 f).mpr hf_van)

/-- **Universal bounded-length conjugation-invariant decomposition.** For finite $\sigma$ and a
homogeneous radical ideal $I \subseteq \mathbb{R}[X_i : i \in \sigma]$, every functional
$\ell \in R_2^*$ admits a conjugation-invariant point-evaluation decomposition with
$r + c \le \dim_{\mathbb{R}} R_2$. -/
theorem exists_isConjPointDecomp_le_finrank {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)}
    (hI_hom : I.IsHomogeneous (homogeneousSubmodule σ ℝ)) (hI_rad : I.IsRadical)
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    ∃ (r c : ℕ) (a : Fin r → ℝ) (p : Fin r → (σ → ℝ)) (z : Fin c → ℂ) (q : Fin c → (σ → ℂ)),
      r + c ≤ Module.finrank ℝ (GradedQuotient I 2) ∧ IsConjPointDecomp I ℓ a p z q := by
  classical
  let E := Module.Dual ℝ (GradedQuotient I 2)
  obtain ⟨B, hB_sub, hB_span, hB_li⟩ :=
    exists_linearIndependent ℝ (realAndConjugatePairEvalGenSet I)
  rw [span_realAndConjugatePairEvals_eq_top hI_hom hI_rad] at hB_span
  let _ : Fintype B := Set.Finite.fintype hB_li.finite
  have hrange_B : (Set.range (Subtype.val : B → E)) = B := Subtype.range_coe
  let bBasis : Module.Basis B ℝ E := Module.Basis.mk hB_li (hrange_B.symm ▸ hB_span.ge)
  have hcard_B : Fintype.card B = Module.finrank ℝ (GradedQuotient I 2) := by
    rw [← Module.finrank_eq_card_basis bBasis, Subspace.dual_finrank_eq]
  let isRealElem : B → Prop := fun x ↦
    ∃ (p : σ → ℝ) (hp : p ∈ zeroLocus ℝ I), p ≠ 0 ∧
      x.1 = realGradedQuotientPointEval I 2 p (eval_eq_zero_of_mem_zeroLocus hp 2)
  let sReal : Finset B := Finset.univ.filter isRealElem
  let sCplx : Finset B := Finset.univ.filter fun x ↦ ¬ isRealElem x
  have hdisj : Disjoint sReal sCplx := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : sReal ∪ sCplx = Finset.univ :=
    Finset.filter_union_filter_not_eq isRealElem Finset.univ
  let eReal : Fin sReal.card ≃ {x : B // x ∈ sReal} := sReal.equivFin.symm
  let eCplx : Fin sCplx.card ≃ {x : B // x ∈ sCplx} := sCplx.equivFin.symm
  have hreal_ex : ∀ j : Fin sReal.card, isRealElem (eReal j).1 :=
    fun j ↦ (Finset.mem_filter.mp (eReal j).2).2
  have hcplx_ex : ∀ k : Fin sCplx.card,
      ∃ (z : ℂ) (q : σ → ℂ) (hq : q ∈ zeroLocus ℂ I) (hq0 : q ≠ 0),
        Projectivization.conj (Projectivization.mk ℂ q hq0) ≠ Projectivization.mk ℂ q hq0 ∧
        (eCplx k).1.1 = conjugatePairEval I 2 z q (aeval_eq_zero_of_mem_zeroLocus hq 2) :=
    fun k ↦ (hB_sub (eCplx k).1.2).resolve_left (Finset.mem_filter.mp (eCplx k).2).2
  choose pR hpR_mem hpR_ne hpR_eq using hreal_ex
  choose zC qC hqC_mem hqC_ne hqC_nreal hqC_eq using hcplx_ex
  let coeff : B → ℝ := bBasis.repr ℓ
  refine ⟨sReal.card, sCplx.card, fun j ↦ coeff (eReal j).1, pR,
    fun k ↦ (coeff (eCplx k).1 : ℂ) * zC k, qC, ?_, hpR_mem, hpR_ne, hqC_mem, hqC_ne, hqC_nreal,
    fun f ↦ ?_⟩
  · rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard_B]
  · have hsum_B : ℓ = ∑ x : B, coeff x • x.1 := by
      simpa [bBasis, coeff] using (bBasis.sum_repr ℓ).symm
    conv_lhs => rw [hsum_B]
    rw [LinearMap.sum_apply, ← hunion, Finset.sum_union hdisj]
    congr 1
    · rw [← Finset.sum_attach sReal, ← Finset.univ_eq_attach, ← eReal.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.smul_apply, hpR_eq j, realGradedQuotientPointEval_mk, smul_eq_mul]
    · rw [← Finset.sum_attach sCplx, ← Finset.univ_eq_attach, ← eCplx.sum_comp]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LinearMap.smul_apply, hqC_eq k, ← LinearMap.smul_apply, smul_conjugatePairEval,
        conjugatePairEval_mk]

/-- For finite $\sigma$ and a homogeneous radical ideal $I \subseteq \mathbb{R}[X_i : i \in
\sigma]$, every $\ell \in R_2^*$ admits a conjugation-invariant decomposition. -/
theorem admitsConjPointDecomp_of_isRadical {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)}
    (hI_hom : I.IsHomogeneous (homogeneousSubmodule σ ℝ)) (hI_rad : I.IsRadical)
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) : AdmitsConjPointDecomp I ℓ := by
  obtain ⟨r, c, a, p, z, q, _, hd⟩ := exists_isConjPointDecomp_le_finrank hI_hom hI_rad ℓ
  exact ⟨r, c, a, p, z, q, hd⟩

/-- For finite $\sigma$ and a homogeneous radical ideal $I \subseteq \mathbb{R}[X_i : i \in
\sigma]$, every $\ell \in R_2^*$ satisfies $\mathrm{clen}_I(\ell) \le \dim_{\mathbb{R}} R_2$. -/
theorem conjLength_le_finrank {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ ℝ)}
    (hI_hom : I.IsHomogeneous (homogeneousSubmodule σ ℝ)) (hI_rad : I.IsRadical)
    (ℓ : Module.Dual ℝ (GradedQuotient I 2)) :
    conjLength I ℓ ≤ Module.finrank ℝ (GradedQuotient I 2) := by
  obtain ⟨r, c, a, p, z, q, hle, hd⟩ := exists_isConjPointDecomp_le_finrank hI_hom hI_rad ℓ
  exact (conjLength_le_of_isConjPointDecomp hd).trans hle

/-- For finite $\sigma$ and a homogeneous radical ideal $I \subseteq \mathbb{R}[X_i : i \in
\sigma]$, $\mathrm{mclen}(I) \le \dim_{\mathbb{R}} R_2$. -/
theorem minDenseConjLength_le_finrank {σ : Type*} [Fintype σ] {I : Ideal (MvPolynomial σ ℝ)}
    (hI_hom : I.IsHomogeneous (homogeneousSubmodule σ ℝ)) (hI_rad : I.IsRadical) :
    minDenseConjLength I ≤ Module.finrank ℝ (GradedQuotient I 2) := by
  refine minDenseConjLength_le_of_dense ?_
  have huniv : {ℓ : Module.Dual ℝ (GradedQuotient I 2) |
      conjLength I ℓ ≤ Module.finrank ℝ (GradedQuotient I 2)} = Set.univ :=
    Set.eq_univ_of_forall (conjLength_le_finrank hI_hom hI_rad)
  rw [huniv]; exact dense_univ

/-- For finite $\sigma$ and a homogeneous radical ideal $I \subseteq \mathbb{R}[X_i : i \in
\sigma]$, $\{\ell \in R_2^* \mid \mathrm{clen}_I(\ell) \le \mathrm{mclen}(I)\}$ is dense in
$R_2^*$. -/
theorem dense_conjLength_le_minDense {σ : Type*} [Fintype σ] {I : Ideal (MvPolynomial σ ℝ)}
    (hI_hom : I.IsHomogeneous (homogeneousSubmodule σ ℝ)) (hI_rad : I.IsRadical) :
    Dense {ℓ : Module.Dual ℝ (GradedQuotient I 2) | conjLength I ℓ ≤ minDenseConjLength I} := by
  have huniv : {ℓ : Module.Dual ℝ (GradedQuotient I 2) |
      conjLength I ℓ ≤ Module.finrank ℝ (GradedQuotient I 2)} = Set.univ :=
    Set.eq_univ_of_forall (conjLength_le_finrank hI_hom hI_rad)
  have hne : {k : ℕ | Dense {ℓ : Module.Dual ℝ (GradedQuotient I 2) |
      conjLength I ℓ ≤ k}}.Nonempty :=
    ⟨Module.finrank ℝ (GradedQuotient I 2), by rw [Set.mem_ofPred_eq, huniv]; exact dense_univ⟩
  exact Nat.sInf_mem hne

end RadicalSpanning

/-! ### Sylvester inertia signature bounds -/

section SignatureBounds

/-- **Sylvester positive inertia signature bound.** For finite $\sigma$, any ideal
$I \subseteq \mathbb{R}[X_i : i \in \sigma]$, and any conjugation-invariant decomposition of
$\ell \in R_2^*$ of type $(r, c)$ with $r_+ = \#\{j \mid a_j > 0\}$, the positive Sylvester index
of inertia of $\varphi_\ell$ on $S_1$ satisfies
`sigPos (quotientInducedQuad ℓ) ≤ r_+ + c`. -/
theorem sigPos_quotientInducedQuad_le {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} {ℓ : Module.Dual ℝ (GradedQuotient I 2)} {r c : ℕ}
    {a : Fin r → ℝ} {p : Fin r → (σ → ℝ)} {z : Fin c → ℂ} {q : Fin c → (σ → ℂ)}
    (hd : IsConjPointDecomp I ℓ a p z q) :
    _root_.sigPos (quotientInducedQuad ℓ) ≤
      (Finset.univ.filter fun j : Fin r ↦ 0 < a j).card + c := by
  classical
  obtain ⟨_, _, _, _, _, hev⟩ := hd
  have hzeta : ∀ k : Fin c, ∃ ζ : ℂ, ζ ^ 2 = z k :=
    fun k ↦ IsAlgClosed.exists_pow_nat_eq (z k) (by decide)
  choose ζ hζ using hzeta
  let S_pos := Finset.univ.filter fun j : Fin r ↦ 0 < a j
  let L_real : Fin r → (homogeneousSubmodule σ ℝ 1 →ₗ[ℝ] ℝ) := homogeneousPointEval 1 ∘ p
  let α_lin : Fin c → (homogeneousSubmodule σ ℝ 1 →ₗ[ℝ] ℝ) := fun k ↦
    { toFun f := (ζ k * aeval (q k) f.1).re
      map_add' f g := by simp [map_add, mul_add]
      map_smul' t f := by
        have hsm : aeval (q k) (t • f).1 = (t : ℂ) * aeval (q k) f.1 := by
          rw [Submodule.coe_smul, map_smul, Complex.real_smul]
        have hmul : ζ k * ((t : ℂ) * aeval (q k) f.1) = (t : ℂ) * (ζ k * aeval (q k) f.1) := by
          ring
        rw [hsm, hmul, Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul] }
  let Φ : homogeneousSubmodule σ ℝ 1 →ₗ[ℝ] (S_pos ⊕ Fin c → ℝ) :=
    LinearMap.pi fun idx ↦ Sum.elim (fun j : S_pos ↦ L_real j.1) α_lin idx
  have hnonpos : ∀ f ∈ LinearMap.ker Φ, quotientInducedQuad ℓ f ≤ 0 := by
    intro f hf
    rw [LinearMap.mem_ker] at hf
    rw [quotientInducedQuad_apply, hev]
    refine add_nonpos (Finset.sum_nonpos fun j _ ↦ ?_) (Finset.sum_nonpos fun k _ ↦ ?_)
    · rw [coe_homogeneousMul_apply, map_mul]
      by_cases hj : 0 < a j
      · have hj0 : eval (p j) f.1 = 0 := by
          simpa [Φ, L_real] using
            congr_fun hf (Sum.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
        rw [hj0, mul_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hj) (mul_self_nonneg _)
    · rw [coe_homogeneousMul_apply, map_mul, ← hζ k]
      have hsq : ζ k ^ 2 * (aeval (q k) f.1 * aeval (q k) f.1) =
          (ζ k * aeval (q k) f.1) * (ζ k * aeval (q k) f.1) := by ring
      have hα0 : (ζ k * aeval (q k) f.1).re = 0 := congr_fun hf (Sum.inr k)
      rw [hsq, Complex.mul_re, hα0, zero_mul, zero_sub]
      nlinarith [mul_self_nonneg (ζ k * aeval (q k) f.1).im]
  have hsylv := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnonpos
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange_le : Module.finrank ℝ (LinearMap.range Φ) ≤ S_pos.card + c := by
    calc Module.finrank ℝ (LinearMap.range Φ)
      _ ≤ Module.finrank ℝ (S_pos ⊕ Fin c → ℝ) := Submodule.finrank_le _
      _ = Fintype.card (S_pos ⊕ Fin c) := Module.finrank_pi _
      _ = S_pos.card + c := by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
  have hScard : S_pos.card = (Finset.univ.filter fun j : Fin r ↦ 0 < a j).card := by
    rfl
  rw [← hScard]
  omega

/-- **Sylvester negative inertia signature bound.** For finite $\sigma$, any ideal
$I \subseteq \mathbb{R}[X_i : i \in \sigma]$, and any conjugation-invariant decomposition of
$\ell \in R_2^*$ of type $(r, c)$ with $r_- = \#\{j \mid a_j < 0\}$, the negative Sylvester index
of inertia of $\varphi_\ell$ on $S_1$ satisfies
`sigNeg (quotientInducedQuad ℓ) ≤ r_- + c`. -/
theorem sigNeg_quotientInducedQuad_le {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} {ℓ : Module.Dual ℝ (GradedQuotient I 2)} {r c : ℕ}
    {a : Fin r → ℝ} {p : Fin r → (σ → ℝ)} {z : Fin c → ℂ} {q : Fin c → (σ → ℂ)}
    (hd : IsConjPointDecomp I ℓ a p z q) :
    _root_.sigNeg (quotientInducedQuad ℓ) ≤
      (Finset.univ.filter fun j : Fin r ↦ a j < 0).card + c := by
  rw [← _root_.sigPos_neg, ← quotientInducedQuad_neg]
  have hpos := sigPos_quotientInducedQuad_le hd.neg
  have hcard : (Finset.univ.filter fun j : Fin r ↦ 0 < (-a) j) =
      (Finset.univ.filter fun j : Fin r ↦ a j < 0) := by ext j; simp
  rwa [hcard] at hpos

/-- Whenever $\ell \in R_2^*$ admits a conjugation-invariant decomposition,
`sigPos (quotientInducedQuad ℓ) ≤ conjLength I ℓ`. -/
theorem sigPos_quotientInducedQuad_le_conjLength {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} {ℓ : Module.Dual ℝ (GradedQuotient I 2)}
    (h : AdmitsConjPointDecomp I ℓ) :
    _root_.sigPos (quotientInducedQuad ℓ) ≤ conjLength I ℓ := by
  obtain ⟨r, c, a, p, z, q, hlen, hd⟩ := exists_eq_conjLength_of_admits h
  calc _root_.sigPos (quotientInducedQuad ℓ)
    _ ≤ (Finset.univ.filter fun j : Fin r ↦ 0 < a j).card + c := sigPos_quotientInducedQuad_le hd
    _ ≤ r + c := Nat.add_le_add_right
        ((Finset.card_filter_le Finset.univ _).trans_eq (by simp)) c
    _ = conjLength I ℓ := hlen

/-- Whenever $\ell \in R_2^*$ admits a conjugation-invariant decomposition,
`sigNeg (quotientInducedQuad ℓ) ≤ conjLength I ℓ`. -/
theorem sigNeg_quotientInducedQuad_le_conjLength {σ : Type*} [Finite σ]
    {I : Ideal (MvPolynomial σ ℝ)} {ℓ : Module.Dual ℝ (GradedQuotient I 2)}
    (h : AdmitsConjPointDecomp I ℓ) :
    _root_.sigNeg (quotientInducedQuad ℓ) ≤ conjLength I ℓ := by
  obtain ⟨r, c, a, p, z, q, hlen, hd⟩ := exists_eq_conjLength_of_admits h
  calc _root_.sigNeg (quotientInducedQuad ℓ)
    _ ≤ (Finset.univ.filter fun j : Fin r ↦ a j < 0).card + c := sigNeg_quotientInducedQuad_le hd
    _ ≤ r + c := Nat.add_le_add_right
        ((Finset.card_filter_le Finset.univ _).trans_eq (by simp)) c
    _ = conjLength I ℓ := hlen

end SignatureBounds

/-! ### Non-vacuity and non-tautology witnesses on $\mathbb{R}[X_0, X_1]$ -/

section Witnesses

/-- Positive non-vacuity witness on $\mathbb{R}[X_0, X_1]$: the nonzero point evaluation
$f \mapsto f(1, 0)$ on $\bot$ admits a conjugation-invariant decomposition of type $(1, 0)$. -/
theorem exists_admitsConjPointDecomp :
    ∃ ℓ : Module.Dual ℝ (GradedQuotient (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) 2),
      ℓ ≠ 0 ∧ AdmitsConjPointDecomp (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) ℓ := by
  let p₀ : Fin 2 → ℝ := ![1, 0]
  have hp₀_mem : p₀ ∈ zeroLocus ℝ (⊥ : Ideal (MvPolynomial (Fin 2) ℝ)) := by simp
  have hp₀_ne : p₀ ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  let ℓ₀ := realGradedQuotientPointEval ⊥ 2 p₀ (eval_eq_zero_of_mem_zeroLocus hp₀_mem 2)
  have hℓ₀_ne : ℓ₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) <| by
    have hval := LinearMap.congr_fun h0
      (mkGradedQuotient ⊥ 2 (homogeneousVarPair (R := ℝ) (0 : Fin 2) 0))
    simpa [ℓ₀, p₀] using hval.symm
  refine ⟨ℓ₀, hℓ₀_ne, 1, 0, fun _ ↦ 1, fun _ ↦ p₀, Fin.elim0, Fin.elim0,
    fun _ ↦ hp₀_mem, fun _ ↦ hp₀_ne, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
    fun f ↦ by simp [ℓ₀]⟩

/-- Negative non-tautology witness on $\mathbb{R}[X_0, X_1]$: for the non-radical homogeneous ideal
$I = \langle X_0^4, X_1^4 \rangle$ whose complex projective zero locus is empty, there exists a
nonzero functional $\ell \in R_2^*$ admitting no conjugation-invariant decomposition. -/
theorem exists_not_admitsConjPointDecomp :
    ∃ (I : Ideal (MvPolynomial (Fin 2) ℝ)),
      I.IsHomogeneous (homogeneousSubmodule (Fin 2) ℝ) ∧
      ∃ ℓ : Module.Dual ℝ (GradedQuotient I 2), ℓ ≠ 0 ∧ ¬ AdmitsConjPointDecomp I ℓ := by
  let I : Ideal (MvPolynomial (Fin 2) ℝ) :=
    Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) ^ 4, (X 1 : MvPolynomial (Fin 2) ℝ) ^ 4}
  have hI_hom : I.IsHomogeneous (homogeneousSubmodule (Fin 2) ℝ) := by
    refine Ideal.homogeneous_span (𝒜 := homogeneousSubmodule (Fin 2) ℝ) _ ?_
    rintro g (rfl | rfl) <;>
      exact ⟨4, (mem_homogeneousSubmodule 4 _).mpr
        (by simpa only [one_mul] using (isHomogeneous_X ℝ _).pow 4)⟩
  have hI2_bot : idealHomogeneousSubmodule I 2 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf; rw [mem_idealHomogeneousSubmodule_iff] at hf
    have hsup : I = Ideal.span {(X 0 : MvPolynomial (Fin 2) ℝ) ^ 4} ⊔
        Ideal.span {(X 1 : MvPolynomial (Fin 2) ℝ) ^ 4} := by
      rw [← Ideal.span_union, Set.singleton_union]
    rw [hsup, Submodule.mem_sup] at hf
    rcases hf with ⟨u, hu, v, hv, huv⟩
    rw [Ideal.mem_span_singleton] at hu hv
    rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩
    have hf2 : homogeneousComponent 2 f.1 = f.1 := homogeneousComponent_eq_self f.2
    have hdeg_zero : ∀ (g : MvPolynomial (Fin 2) ℝ) (i : Fin 2),
        homogeneousComponent 2 (X i ^ 4 * g) = 0 := by
      intro g i; classical
      rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have hhm : IsHomogeneous (X i ^ 4 * homogeneousComponent d g) (4 + d) :=
        (by simpa only [one_mul] using (isHomogeneous_X ℝ i).pow 4 :
          IsHomogeneous ((X i : MvPolynomial (Fin 2) ℝ) ^ 4) 4).mul
          (homogeneousComponent_isHomogeneous d g)
      rw [homogeneousComponent_of_mem hhm, ite_eq_right_iff]; omega
    apply Subtype.ext
    rw [← hf2, ← huv, map_add, hdeg_zero a 0, hdeg_zero b 1, add_zero]; rfl
  let ℓ : Module.Dual ℝ (GradedQuotient I 2) :=
    (idealHomogeneousSubmodule I 2).liftQ (homogeneousPointEval 2 (![(1 : ℝ), 0]))
      fun f hf ↦ by rw [hI2_bot, Submodule.mem_bot] at hf; simp [hf]
  have hℓ_mk : ℓ (mkGradedQuotient I 2 (homogeneousVarPair (R := ℝ) (0 : Fin 2) 0)) = 1 := by
    simp [ℓ, mkGradedQuotient_def]
  have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ one_ne_zero (hℓ_mk.symm.trans (LinearMap.congr_fun h0 _))
  refine ⟨I, hI_hom, ℓ, hℓ_ne, ?_⟩
  rintro ⟨r, c, a, p, z, q, hp_mem, hp_ne, hq_mem, hq_ne, _, hev⟩
  have hr0 : r = 0 := by
    by_contra hr
    let j : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    have hmem := mem_zeroLocus_iff.mp (hp_mem j)
    have h0 := hmem (X 0 ^ 4) (Ideal.subset_span (by simp))
    have h1 := hmem (X 1 ^ 4) (Ideal.subset_span (by simp))
    simp only [aeval_eq_eval, map_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff] at h0 h1
    exact hp_ne j (funext fun i ↦ by fin_cases i <;> assumption)
  have hc0 : c = 0 := by
    by_contra hc
    let k : Fin c := ⟨0, Nat.pos_of_ne_zero hc⟩
    have hmem := mem_zeroLocus_iff.mp (hq_mem k)
    have h0 := hmem (X 0 ^ 4) (Ideal.subset_span (by simp))
    have h1 := hmem (X 1 ^ 4) (Ideal.subset_span (by simp))
    simp only [map_pow, aeval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff] at h0 h1
    exact hq_ne k (funext fun i ↦ by fin_cases i <;> assumption)
  subst hr0 hc0
  have h1 := hev (homogeneousVarPair (R := ℝ) (0 : Fin 2) 0)
  rw [hℓ_mk] at h1; simp at h1

end Witnesses
end MvPolynomial
