module

public import PaperLib.Dynamics.MoralesRamisIntegrability.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Complex Phase Space, Poisson Brackets, and Meromorphic Liouville Integrability

Complex symplectic phase-space infrastructure, multivariable complex-meromorphic functions on
normed $\mathbb{C}$-spaces, guarded complex-meromorphic first integrals, and complex-meromorphic
Liouville integrability for $n$-degree-of-freedom natural Hamiltonian systems ($n \ge 1$), with
domain-authentic positive and negative separation witnesses on $\mathbb{C}^2 \times \mathbb{C}^2$.

## Main declarations

- `Dynamics.complexPhaseDomain`, `Dynamics.complexPoissonBracket`,
  `Dynamics.complexPoissonBracket_self`, `Dynamics.complexPoissonBracket_anticomm`: complex phase
  domains $\mathbb{C}^n \times \Omega$ and the canonical complex Poisson bracket $\{F, G\}$.
- `Dynamics.IsComplexMeromorphicOn`, `Dynamics.isComplexMeromorphicOn_of_analyticOnNhd`,
  `Dynamics.not_isComplexMeromorphicOn_empty`, `Dynamics.IsComplexMeromorphicFirstIntegral`,
  `Dynamics.IsComplexMeromorphicFirstIntegral.symm`: multivariable complex-meromorphic observables
  and guarded complex-meromorphic first integrals.
- `Dynamics.IsMeromorphicLiouvilleFamily`, `Dynamics.IsMeromorphicLiouvilleFamily.firstIntegral`,
  `Dynamics.IsMeromorphicallyIntegrable`,
  `Dynamics.isMeromorphicallyIntegrable_of_analyticOnNhd_fin_two`,
  `Dynamics.isMeromorphicallyIntegrable_of_momentumJacobian_ne_zero`: complex-meromorphic Liouville
  families and meromorphic Liouville integrability.

## Source correspondence

- `\label{sec:meromorphic_liouville_integrability}`: module overview of complex phase space,
  canonical complex Poisson brackets, multivariable meromorphic functions, and Liouville
  integrability.
- `\label{def:complex_poisson_meromorphic}`: `Dynamics.complexPhaseDomain`,
  `Dynamics.complexPhaseDomain_def`, `Dynamics.mem_complexPhaseDomain_iff`,
  `Dynamics.isOpen_complexPhaseDomain`, `Dynamics.complexPoissonBracket`,
  `Dynamics.complexPoissonBracket_def`, `Dynamics.complexPoissonBracket_apply`,
  `Dynamics.IsComplexMeromorphicOn`, `Dynamics.isComplexMeromorphicOn_def`,
  `Dynamics.isComplexMeromorphicOn_iff`, `Dynamics.IsComplexMeromorphicOn.subset`,
  `Dynamics.IsComplexMeromorphicOn.isOpen_regularLocus`,
  `Dynamics.IsComplexMeromorphicOn.subset_closure`,
  `Dynamics.IsComplexMeromorphicOn.analyticOnNhd`,
  `Dynamics.IsComplexMeromorphicFirstIntegral`,
  `Dynamics.isComplexMeromorphicFirstIntegral_def`,
  `Dynamics.isComplexMeromorphicFirstIntegral_iff`,
  `Dynamics.IsComplexMeromorphicFirstIntegral.analyticOnNhd_hamiltonian`,
  `Dynamics.IsComplexMeromorphicFirstIntegral.meromorphicOn`,
  `Dynamics.IsComplexMeromorphicFirstIntegral.poissonBracket_eq_zero`.
- `\label{prop:poisson_bracket_meromorphic_basic}`: `Dynamics.complexPoissonBracket_self`,
  `Dynamics.complexPoissonBracket_anticomm`, `Dynamics.isComplexMeromorphicOn_of_analyticOnNhd`,
  `Dynamics.IsComplexMeromorphicFirstIntegral.symm`.
- `\label{def:meromorphic_liouville_integrability}`: `Dynamics.IsMeromorphicLiouvilleFamily`,
  `Dynamics.isMeromorphicLiouvilleFamily_def`, `Dynamics.isMeromorphicLiouvilleFamily_iff`,
  `Dynamics.IsMeromorphicLiouvilleFamily.apply_zero_eq`,
  `Dynamics.IsMeromorphicLiouvilleFamily.meromorphicOn`,
  `Dynamics.IsMeromorphicLiouvilleFamily.poissonBracket_eq_zero`,
  `Dynamics.IsMeromorphicLiouvilleFamily.subset_regularLocus`,
  `Dynamics.IsMeromorphicLiouvilleFamily.isOpen_indepLocus`,
  `Dynamics.IsMeromorphicLiouvilleFamily.subset_closure_indepLocus`,
  `Dynamics.IsMeromorphicLiouvilleFamily.linearIndependent_fderiv`,
  `Dynamics.IsMeromorphicallyIntegrable`, `Dynamics.isMeromorphicallyIntegrable_def`,
  `Dynamics.isMeromorphicallyIntegrable_iff`,
  `Dynamics.IsMeromorphicallyIntegrable.of_liouvilleFamily`.
- `\label{prop:liouville_family_first_integral_and_two_dof}`:
  `Dynamics.IsMeromorphicLiouvilleFamily.firstIntegral`,
  `Dynamics.isMeromorphicallyIntegrable_of_analyticOnNhd_fin_two`,
  `Dynamics.exists_liouvilleFamily_of_momentumJacobian_ne_zero`,
  `Dynamics.isMeromorphicallyIntegrable_of_momentumJacobian_ne_zero`.
- `\label{lem:meromorphic_integrability_witnesses}`:
  `Dynamics.exists_nontrivial_isComplexMeromorphicOn_proper`,
  `Dynamics.not_isComplexMeromorphicOn_empty`,
  `Dynamics.exists_nontrivial_not_isComplexMeromorphicOn`,
  `Dynamics.exists_nontrivial_isComplexMeromorphicFirstIntegral`,
  `Dynamics.exists_nontrivial_not_isComplexMeromorphicFirstIntegral`,
  `Dynamics.exists_nontrivial_isMeromorphicLiouvilleFamily`,
  `Dynamics.exists_nontrivial_not_isMeromorphicLiouvilleFamily`,
  `Dynamics.exists_nontrivial_isMeromorphicallyIntegrable`,
  `Dynamics.exists_nontrivial_not_isMeromorphicallyIntegrable`.
-/

@[expose] public section

namespace Dynamics

section ComplexPhaseAndPoisson

/-- The complex phase domain $\mathbb{C}^n \times \Omega \subseteq \mathbb{C}^n \times
\mathbb{C}^n$ associated with a configuration domain $\Omega \subseteq \mathbb{C}^n$. -/
def complexPhaseDomain {n : ℕ} (Ω : Set (Fin n → ℂ)) : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  Set.univ ×ˢ Ω

/-- Definitional equality for `complexPhaseDomain`. -/
lemma complexPhaseDomain_def {n : ℕ} (Ω : Set (Fin n → ℂ)) : complexPhaseDomain Ω = Set.univ ×ˢ Ω :=
  rfl

/-- Membership characterization for `complexPhaseDomain`. -/
@[simp, grind =]
lemma mem_complexPhaseDomain_iff {n : ℕ} {Ω : Set (Fin n → ℂ)} {z : (Fin n → ℂ) × (Fin n → ℂ)} :
    z ∈ complexPhaseDomain Ω ↔ z.2 ∈ Ω := by
  simp [complexPhaseDomain]

/-- Whenever $\Omega \subseteq \mathbb{C}^n$ is open, the complex phase domain
$\mathbb{C}^n \times \Omega$ is open in $\mathbb{C}^n \times \mathbb{C}^n$. -/
lemma isOpen_complexPhaseDomain {n : ℕ} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) :
    IsOpen (complexPhaseDomain Ω) :=
  isOpen_univ.prod hΩ

/-- The canonical complex Poisson bracket
$\{F, G\}(p, q) = \sum_{j=0}^{n-1} \bigl(\frac{\partial F}{\partial q_j}
\frac{\partial G}{\partial p_j} - \frac{\partial F}{\partial p_j}
\frac{\partial G}{\partial q_j}\bigr)$ of two phase-space functions
$F, G : (\mathrm{Fin}\, n \to \mathbb{C}) \times (\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$
at $z = (p, q)$. -/
noncomputable def complexPoissonBracket {n : ℕ}
    (F G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (z : (Fin n → ℂ) × (Fin n → ℂ)) : ℂ :=
  ∑ j : Fin n,
    (fderiv ℂ F z (0, Pi.single j 1) * fderiv ℂ G z (Pi.single j 1, 0) -
      fderiv ℂ F z (Pi.single j 1, 0) * fderiv ℂ G z (0, Pi.single j 1))

/-- Definitional equality for `complexPoissonBracket`. -/
lemma complexPoissonBracket_def {n : ℕ} (F G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) :
    complexPoissonBracket F G = fun z ↦
      ∑ j : Fin n,
        (fderiv ℂ F z (0, Pi.single j 1) * fderiv ℂ G z (Pi.single j 1, 0) -
          fderiv ℂ F z (Pi.single j 1, 0) * fderiv ℂ G z (0, Pi.single j 1)) :=
  rfl

/-- Pointwise evaluation formula for `complexPoissonBracket`. -/
@[simp, grind =]
lemma complexPoissonBracket_apply {n : ℕ}
    (F G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (z : (Fin n → ℂ) × (Fin n → ℂ)) :
    complexPoissonBracket F G z =
      ∑ j : Fin n,
        (fderiv ℂ F z (0, Pi.single j 1) * fderiv ℂ G z (Pi.single j 1, 0) -
          fderiv ℂ F z (Pi.single j 1, 0) * fderiv ℂ G z (0, Pi.single j 1)) :=
  rfl

/-- Alternating property of the canonical complex Poisson bracket: $\{F, F\}(z) = 0$. -/
lemma complexPoissonBracket_self {n : ℕ} (F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (z : (Fin n → ℂ) × (Fin n → ℂ)) : complexPoissonBracket F F z = 0 := by
  simp [mul_comm]

/-- Skew-symmetry of the canonical complex Poisson bracket: $\{F, G\}(z) = -\{G, F\}(z)$. -/
theorem complexPoissonBracket_anticomm {n : ℕ} (F G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (z : (Fin n → ℂ) × (Fin n → ℂ)) :
    complexPoissonBracket F G z = -complexPoissonBracket G F z := by
  simp only [complexPoissonBracket_apply, ← Finset.sum_neg_distrib, neg_sub, mul_comm]

end ComplexPhaseAndPoisson

section ComplexMeromorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function $F : E \to \mathbb{C}$ on a normed $\mathbb{C}$-vector space $E$ is
complex-meromorphic on $D \subseteq E$ with regular (holomorphic) locus $R \subseteq D$ if $R$ is
open, $D \subseteq \overline{R}$, $F$ is complex-analytic on neighborhoods in $R$, and around every
$z_0 \in D$ there exist an open neighborhood $W \subseteq D$ of $z_0$ and complex-analytic
functions $P, Q : E \to \mathbb{C}$ on $W$ such that $Q(z) \ne 0$ and $Q(z) F(z) = P(z)$ for all
$z \in W \cap R$. -/
def IsComplexMeromorphicOn (F : E → ℂ) (D R : Set E) : Prop :=
  R ⊆ D ∧ IsOpen R ∧ D ⊆ closure R ∧ AnalyticOnNhd ℂ F R ∧
    ∀ z₀ ∈ D, ∃ (W : Set E) (P Q : E → ℂ),
      IsOpen W ∧ z₀ ∈ W ∧ W ⊆ D ∧ AnalyticOnNhd ℂ P W ∧ AnalyticOnNhd ℂ Q W ∧
      ∀ z ∈ W ∩ R, Q z ≠ 0 ∧ Q z * F z = P z

/-- Definitional equality for `IsComplexMeromorphicOn`. -/
lemma isComplexMeromorphicOn_def (F : E → ℂ) (D R : Set E) :
    IsComplexMeromorphicOn F D R =
      (R ⊆ D ∧ IsOpen R ∧ D ⊆ closure R ∧ AnalyticOnNhd ℂ F R ∧
        ∀ z₀ ∈ D, ∃ (W : Set E) (P Q : E → ℂ),
          IsOpen W ∧ z₀ ∈ W ∧ W ⊆ D ∧ AnalyticOnNhd ℂ P W ∧ AnalyticOnNhd ℂ Q W ∧
          ∀ z ∈ W ∩ R, Q z ≠ 0 ∧ Q z * F z = P z) :=
  rfl

/-- Unfolding equivalence characterizing `IsComplexMeromorphicOn`. -/
@[simp, grind =]
lemma isComplexMeromorphicOn_iff {F : E → ℂ} {D R : Set E} :
    IsComplexMeromorphicOn F D R ↔
      R ⊆ D ∧ IsOpen R ∧ D ⊆ closure R ∧ AnalyticOnNhd ℂ F R ∧
        ∀ z₀ ∈ D, ∃ (W : Set E) (P Q : E → ℂ),
          IsOpen W ∧ z₀ ∈ W ∧ W ⊆ D ∧ AnalyticOnNhd ℂ P W ∧ AnalyticOnNhd ℂ Q W ∧
          ∀ z ∈ W ∩ R, Q z ≠ 0 ∧ Q z * F z = P z :=
  Iff.rfl

/-- The regular locus $R$ of `IsComplexMeromorphicOn F D R` is contained in $D$. -/
lemma IsComplexMeromorphicOn.subset {F : E → ℂ} {D R : Set E} (h : IsComplexMeromorphicOn F D R) :
    R ⊆ D := h.1

/-- The regular locus $R$ of `IsComplexMeromorphicOn F D R` is open in $E$. -/
lemma IsComplexMeromorphicOn.isOpen_regularLocus {F : E → ℂ} {D R : Set E}
    (h : IsComplexMeromorphicOn F D R) : IsOpen R := h.2.1

/-- The domain $D$ of `IsComplexMeromorphicOn F D R` lies in the closure of $R$. -/
lemma IsComplexMeromorphicOn.subset_closure {F : E → ℂ} {D R : Set E}
    (h : IsComplexMeromorphicOn F D R) : D ⊆ closure R := h.2.2.1

/-- Every function satisfying `IsComplexMeromorphicOn F D R` is complex-analytic on $R$. -/
lemma IsComplexMeromorphicOn.analyticOnNhd {F : E → ℂ} {D R : Set E}
    (h : IsComplexMeromorphicOn F D R) : AnalyticOnNhd ℂ F R := h.2.2.2.1

/-- Every complex-analytic function $F : E \to \mathbb{C}$ on an open domain $D \subseteq E$ in a
normed $\mathbb{C}$-vector space is complex-meromorphic on $D$ with full regular locus $R = D$. -/
theorem isComplexMeromorphicOn_of_analyticOnNhd {F : E → ℂ} {D : Set E}
    (hD : IsOpen D) (hF : AnalyticOnNhd ℂ F D) :
    IsComplexMeromorphicOn F D D :=
  ⟨Set.Subset.rfl, hD, subset_closure, hF,
    fun z₀ (hz₀ : z₀ ∈ D) ↦ ⟨D, F, Function.const E (1 : ℂ), hD, hz₀, Set.Subset.rfl, hF,
      fun w ↦ imp_intro (analyticAt_const (x := w)),
      fun z ↦ imp_intro ⟨one_ne_zero, one_mul (F z)⟩⟩⟩

end ComplexMeromorphic

section FirstIntegral

/-- A phase-space observable $F : (\mathrm{Fin}\, n \to \mathbb{C}) \times
(\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ is a complex-meromorphic first integral of a
Hamiltonian $H$ on $D$ with regular locus $R \subseteq D$ if $H$ is complex-analytic on
neighborhoods in $R$, $F$ is complex-meromorphic on $(D, R)$, and $\{F, H\} = 0$ on $R$. -/
def IsComplexMeromorphicFirstIntegral {n : ℕ}
    (H F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (D R : Set ((Fin n → ℂ) × (Fin n → ℂ))) : Prop :=
  AnalyticOnNhd ℂ H R ∧ IsComplexMeromorphicOn F D R ∧
    ∀ z ∈ R, complexPoissonBracket F H z = 0

/-- Definitional equality for `IsComplexMeromorphicFirstIntegral`. -/
lemma isComplexMeromorphicFirstIntegral_def {n : ℕ}
    (H F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (D R : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    IsComplexMeromorphicFirstIntegral H F D R =
      (AnalyticOnNhd ℂ H R ∧ IsComplexMeromorphicOn F D R ∧
        ∀ z ∈ R, complexPoissonBracket F H z = 0) :=
  rfl

section Projections

variable {n : ℕ} {H F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
  {D R : Set ((Fin n → ℂ) × (Fin n → ℂ))}

/-- Unfolding equivalence characterizing `IsComplexMeromorphicFirstIntegral`. -/
@[simp, grind =]
lemma isComplexMeromorphicFirstIntegral_iff :
    IsComplexMeromorphicFirstIntegral H F D R ↔
      AnalyticOnNhd ℂ H R ∧ IsComplexMeromorphicOn F D R ∧
        ∀ z ∈ R, complexPoissonBracket F H z = 0 :=
  Iff.rfl

/-- In `IsComplexMeromorphicFirstIntegral H F D R`, $H$ is complex-analytic on $R$. -/
lemma IsComplexMeromorphicFirstIntegral.analyticOnNhd_hamiltonian
    (h : IsComplexMeromorphicFirstIntegral H F D R) : AnalyticOnNhd ℂ H R := h.1

/-- Every complex-meromorphic first integral $F$ on $(D, R)$ is complex-meromorphic on $(D, R)$. -/
lemma IsComplexMeromorphicFirstIntegral.meromorphicOn
    (h : IsComplexMeromorphicFirstIntegral H F D R) : IsComplexMeromorphicOn F D R := h.2.1

/-- A complex-meromorphic first integral $F$ of $H$ Poisson-commutes with $H$ on $R$. -/
lemma IsComplexMeromorphicFirstIntegral.poissonBracket_eq_zero
    (h : IsComplexMeromorphicFirstIntegral H F D R) : ∀ z ∈ R, complexPoissonBracket F H z = 0 :=
  h.2.2

/-- Symmetry of complex-meromorphic first integrals on a shared regular locus: if $H$ is
complex-meromorphic on $(D, R)$ and $F$ is a complex-meromorphic first integral of $H$ on $(D, R)$,
then $H$ is a complex-meromorphic first integral of $F$ on $(D, R)$. -/
theorem IsComplexMeromorphicFirstIntegral.symm
    (hH : IsComplexMeromorphicOn H D R)
    (hF : IsComplexMeromorphicFirstIntegral H F D R) :
    IsComplexMeromorphicFirstIntegral F H D R := by
  refine ⟨hF.meromorphicOn.analyticOnNhd, hH, fun z hz ↦ ?_⟩
  rw [complexPoissonBracket_anticomm, hF.poissonBracket_eq_zero z hz, neg_zero]

end Projections

end FirstIntegral

section LiouvilleIntegrability

open scoped Topology

/-- An $n$-tuple $F_0, \dots, F_{n-1} : (\mathrm{Fin}\, n \to \mathbb{C}) \times
(\mathrm{Fin}\, n \to \mathbb{C}) \to \mathbb{C}$ ($n \ge 1$) is a complex-meromorphic Liouville
family for $(H, D)$ with regular locus $R \subseteq D$ and independence locus $W \subseteq R$ if
$F_0 = H$ on $R$, each $F_i$ is complex-meromorphic on $(D, R)$, $\{F_i, F_j\} = 0$ on $R$,
$W \subseteq R$ is open with $D \subseteq \overline{W}$, and $DF_0(z), \dots, DF_{n-1}(z)$ are
$\mathbb{C}$-linearly independent at every $z \in W$. -/
def IsMeromorphicLiouvilleFamily {n : ℕ} [NeZero n] (H : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (D : Set ((Fin n → ℂ) × (Fin n → ℂ))) (F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (R W : Set ((Fin n → ℂ) × (Fin n → ℂ))) : Prop :=
  (∀ z ∈ R, F 0 z = H z) ∧
    (∀ i : Fin n, IsComplexMeromorphicOn (F i) D R) ∧
    (∀ i j : Fin n, ∀ z ∈ R, complexPoissonBracket (F i) (F j) z = 0) ∧
    W ⊆ R ∧ IsOpen W ∧ D ⊆ closure W ∧
    ∀ z ∈ W, LinearIndependent ℂ (fun i : Fin n ↦ fderiv ℂ (F i) z)

/-- Definitional equality for `IsMeromorphicLiouvilleFamily`. -/
lemma isMeromorphicLiouvilleFamily_def {n : ℕ} [NeZero n] (H : (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (D : Set ((Fin n → ℂ) × (Fin n → ℂ))) (F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (R W : Set ((Fin n → ℂ) × (Fin n → ℂ))) :
    IsMeromorphicLiouvilleFamily H D F R W =
      ((∀ z ∈ R, F 0 z = H z) ∧
        (∀ i : Fin n, IsComplexMeromorphicOn (F i) D R) ∧
        (∀ i j : Fin n, ∀ z ∈ R, complexPoissonBracket (F i) (F j) z = 0) ∧
        W ⊆ R ∧ IsOpen W ∧ D ⊆ closure W ∧
        ∀ z ∈ W, LinearIndependent ℂ (fun i : Fin n ↦ fderiv ℂ (F i) z)) :=
  rfl

section FamilyProjections

variable {n : ℕ} [NeZero n] {H : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
  {D R W : Set ((Fin n → ℂ) × (Fin n → ℂ))} {F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ}

/-- Unfolding equivalence characterizing `IsMeromorphicLiouvilleFamily`. -/
@[simp, grind =]
lemma isMeromorphicLiouvilleFamily_iff :
    IsMeromorphicLiouvilleFamily H D F R W ↔
      (∀ z ∈ R, F 0 z = H z) ∧
        (∀ i : Fin n, IsComplexMeromorphicOn (F i) D R) ∧
        (∀ i j : Fin n, ∀ z ∈ R, complexPoissonBracket (F i) (F j) z = 0) ∧
        W ⊆ R ∧ IsOpen W ∧ D ⊆ closure W ∧
        ∀ z ∈ W, LinearIndependent ℂ (fun i : Fin n ↦ fderiv ℂ (F i) z) :=
  Iff.rfl

/-- The initial member $F_0$ of a complex-meromorphic Liouville family agrees with $H$ on $R$. -/
lemma IsMeromorphicLiouvilleFamily.apply_zero_eq (hF : IsMeromorphicLiouvilleFamily H D F R W) :
    ∀ z ∈ R, F 0 z = H z := hF.1

/-- Every member $F_i$ of a Liouville family is complex-meromorphic on $(D, R)$. -/
lemma IsMeromorphicLiouvilleFamily.meromorphicOn
    (hF : IsMeromorphicLiouvilleFamily H D F R W) (i : Fin n) : IsComplexMeromorphicOn (F i) D R :=
  hF.2.1 i

/-- Members of a complex-meromorphic Liouville family pairwise Poisson-commute on $R$. -/
lemma IsMeromorphicLiouvilleFamily.poissonBracket_eq_zero
    (hF : IsMeromorphicLiouvilleFamily H D F R W) (i j : Fin n) :
    ∀ z ∈ R, complexPoissonBracket (F i) (F j) z = 0 := hF.2.2.1 i j

/-- The independence locus $W$ of a Liouville family is contained in the regular locus $R$. -/
lemma IsMeromorphicLiouvilleFamily.subset_regularLocus
    (hF : IsMeromorphicLiouvilleFamily H D F R W) : W ⊆ R := hF.2.2.2.1

/-- The independence locus $W$ of a complex-meromorphic Liouville family is open. -/
lemma IsMeromorphicLiouvilleFamily.isOpen_indepLocus (hF : IsMeromorphicLiouvilleFamily H D F R W) :
    IsOpen W := hF.2.2.2.2.1

/-- The phase domain $D$ lies in the closure of the independence locus $W$. -/
lemma IsMeromorphicLiouvilleFamily.subset_closure_indepLocus
    (hF : IsMeromorphicLiouvilleFamily H D F R W) : D ⊆ closure W := hF.2.2.2.2.2.1

/-- At every $z \in W$, the differentials $DF_0(z), \dots, DF_{n-1}(z)$ are $\mathbb{C}$-linearly
independent. -/
lemma IsMeromorphicLiouvilleFamily.linearIndependent_fderiv
    (hF : IsMeromorphicLiouvilleFamily H D F R W) :
    ∀ z ∈ W, LinearIndependent ℂ (fun i : Fin n ↦ fderiv ℂ (F i) z) := hF.2.2.2.2.2.2

/-- Every component $F_i$ ($0 \le i < n$) of a complex-meromorphic Liouville family for $(H, D)$
with regular locus $R$ and independence locus $W$ is a complex-meromorphic first integral of $H$
on $D$ with regular locus $R$. -/
theorem IsMeromorphicLiouvilleFamily.firstIntegral
    (hF : IsMeromorphicLiouvilleFamily H D F R W) (i : Fin n) :
    IsComplexMeromorphicFirstIntegral H (F i) D R := by
  have hEq : ∀ z ∈ R, F 0 =ᶠ[𝓝 z] H := fun z hz ↦ by
    filter_upwards [(hF.meromorphicOn 0).isOpen_regularLocus.mem_nhds hz] with w hw
    exact hF.apply_zero_eq w hw
  refine ⟨fun z hz ↦ ((hF.meromorphicOn 0).analyticOnNhd z hz).congr (hEq z hz),
    hF.meromorphicOn i, fun z hz ↦ ?_⟩
  have hfd : fderiv ℂ H z = fderiv ℂ (F 0) z :=
    Filter.EventuallyEq.fderiv_eq (hEq z hz).symm
  rw [complexPoissonBracket_apply, hfd, ← complexPoissonBracket_apply]
  exact hF.poissonBracket_eq_zero i 0 z hz

end FamilyProjections

/-- Complex-meromorphic Liouville integrability of a natural Hamiltonian
$H(p, q) = \frac{1}{2}\sum_{i=0}^{n-1} p_i^2 + U(q)$ ($n \ge 1$) on $\mathbb{C}^n \times \Omega$:
existence of a complex-meromorphic Liouville family $(F, R, W)$ for $H$ on
$\mathbb{C}^n \times \Omega$. -/
def IsMeromorphicallyIntegrable {n : ℕ} [NeZero n]
    (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) : Prop :=
  ∃ (F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
    (R W : Set ((Fin n → ℂ) × (Fin n → ℂ))),
    IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω) F R W

/-- Definitional equality for `IsMeromorphicallyIntegrable`. -/
lemma isMeromorphicallyIntegrable_def {n : ℕ} [NeZero n]
    (U : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ)) :
    IsMeromorphicallyIntegrable U Ω =
      ∃ (F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
        (R W : Set ((Fin n → ℂ) × (Fin n → ℂ))),
        IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω) F R W :=
  rfl

/-- Unfolding equivalence characterizing `IsMeromorphicallyIntegrable`. -/
@[simp, grind =]
lemma isMeromorphicallyIntegrable_iff {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} :
    IsMeromorphicallyIntegrable U Ω ↔
      ∃ (F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ)
        (R W : Set ((Fin n → ℂ) × (Fin n → ℂ))),
        IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω) F R W :=
  Iff.rfl

/-- Introducing `IsMeromorphicallyIntegrable U Ω` from a complex-meromorphic Liouville family for
`(naturalHamiltonian U, complexPhaseDomain Ω)`. -/
theorem IsMeromorphicallyIntegrable.of_liouvilleFamily {n : ℕ} [NeZero n]
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)} {F : Fin n → (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    {R W : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hF : IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω) F R W) :
    IsMeromorphicallyIntegrable U Ω :=
  ⟨F, R, W, hF⟩

private lemma isMeromorphicLiouvilleFamily_of_analyticOnNhd_fin_two
    {U : (Fin 2 → ℂ) → ℂ} {Ω : Set (Fin 2 → ℂ)} {F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))} (hΩ : IsOpen Ω)
    (hH : AnalyticOnNhd ℂ (naturalHamiltonian U) (complexPhaseDomain Ω))
    (hF : AnalyticOnNhd ℂ F (complexPhaseDomain Ω))
    (hcomm : ∀ z ∈ complexPhaseDomain Ω, complexPoissonBracket F (naturalHamiltonian U) z = 0)
    (hW_sub : W ⊆ complexPhaseDomain Ω) (hW_open : IsOpen W)
    (hW_dense : complexPhaseDomain Ω ⊆ closure W)
    (hli : ∀ z ∈ W, LinearIndependent ℂ
      (fun i : Fin 2 ↦ fderiv ℂ (if i = 0 then naturalHamiltonian U else F) z)) :
    IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω)
      (fun i : Fin 2 ↦ if i = 0 then naturalHamiltonian U else F)
      (complexPhaseDomain Ω) W := by
  have hD : IsOpen (complexPhaseDomain Ω) := isOpen_complexPhaseDomain hΩ
  refine ⟨fun z (hz : z ∈ complexPhaseDomain Ω) ↦ by simp, ?_, ?_, hW_sub, hW_open, hW_dense, hli⟩
  · intro i
    fin_cases i
    · exact isComplexMeromorphicOn_of_analyticOnNhd hD hH
    · exact isComplexMeromorphicOn_of_analyticOnNhd hD hF
  · intro i j z hz
    fin_cases i <;> fin_cases j
    · exact complexPoissonBracket_self _ z
    · change complexPoissonBracket (naturalHamiltonian U) F z = 0
      rw [complexPoissonBracket_anticomm, hcomm z hz, neg_zero]
    · change complexPoissonBracket F (naturalHamiltonian U) z = 0
      exact hcomm z hz
    · exact complexPoissonBracket_self _ z

/-- In $n = 2$ degrees of freedom, if $\Omega \subseteq \mathbb{C}^2$ is open, the natural
Hamiltonian $H_U$ and a second observable $F : (\mathrm{Fin}\, 2 \to \mathbb{C}) \times
(\mathrm{Fin}\, 2 \to \mathbb{C}) \to \mathbb{C}$ are complex-analytic and Poisson-commute on
$\mathbb{C}^2 \times \Omega$, and the differentials of $(H_U, F)$ are $\mathbb{C}$-linearly
independent on an open subset $W \subseteq \mathbb{C}^2 \times \Omega$ with
$\mathbb{C}^2 \times \Omega \subseteq \overline{W}$, then $U$ is complex-meromorphically Liouville
integrable on $\Omega$. -/
theorem isMeromorphicallyIntegrable_of_analyticOnNhd_fin_two
    {U : (Fin 2 → ℂ) → ℂ} {Ω : Set (Fin 2 → ℂ)} {F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))} (hΩ : IsOpen Ω)
    (hH : AnalyticOnNhd ℂ (naturalHamiltonian U) (complexPhaseDomain Ω))
    (hF : AnalyticOnNhd ℂ F (complexPhaseDomain Ω))
    (hcomm : ∀ z ∈ complexPhaseDomain Ω, complexPoissonBracket F (naturalHamiltonian U) z = 0)
    (hW_sub : W ⊆ complexPhaseDomain Ω) (hW_open : IsOpen W)
    (hW_dense : complexPhaseDomain Ω ⊆ closure W)
    (hli : ∀ z ∈ W, LinearIndependent ℂ
      (fun i : Fin 2 ↦ fderiv ℂ (if i = 0 then naturalHamiltonian U else F) z)) :
    IsMeromorphicallyIntegrable U Ω :=
  IsMeromorphicallyIntegrable.of_liouvilleFamily
    (isMeromorphicLiouvilleFamily_of_analyticOnNhd_fin_two
      hΩ hH hF hcomm hW_sub hW_open hW_dense hli)

private lemma analyticAt_fderiv_apply_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    (v z : E) : AnalyticAt ℂ (fun w ↦ fderiv ℂ g w v) z := by
  simpa [Function.comp_def] using
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ g z)).comp
      ((hg.fderiv_of_isOpen isOpen_univ) z trivial)

/-- Constructing an explicit complex-meromorphic Liouville family in $n = 2$ degrees of freedom
on every open domain $\Omega \subseteq \mathbb{C}^2$ when $H_U$ and $F$ are globally
complex-analytic, globally Poisson-commute, and have nonvanishing momentum Jacobian at $z_0$. -/
theorem exists_liouvilleFamily_of_momentumJacobian_ne_zero
    {U : (Fin 2 → ℂ) → ℂ} {F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {Ω : Set (Fin 2 → ℂ)} (hΩ : IsOpen Ω)
    (hH : AnalyticOnNhd ℂ (naturalHamiltonian U) Set.univ)
    (hF : AnalyticOnNhd ℂ F Set.univ)
    (hcomm : ∀ z, complexPoissonBracket F (naturalHamiltonian U) z = 0)
    {z₀ : (Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (hjac : fderiv ℂ (naturalHamiltonian U) z₀ (Pi.single 0 1, 0) *
        fderiv ℂ F z₀ (Pi.single 1 1, 0) -
      fderiv ℂ (naturalHamiltonian U) z₀ (Pi.single 1 1, 0) *
        fderiv ℂ F z₀ (Pi.single 0 1, 0) ≠ 0) :
    ∃ W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)),
      IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω)
        (fun i : Fin 2 ↦ if i = 0 then naturalHamiltonian U else F)
        (complexPhaseDomain Ω) W := by
  let H := naturalHamiltonian U
  let D := complexPhaseDomain Ω
  have hD : IsOpen D := isOpen_complexPhaseDomain hΩ
  let jac : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ := fun z ↦
    fderiv ℂ H z (Pi.single 0 1, 0) * fderiv ℂ F z (Pi.single 1 1, 0) -
      fderiv ℂ H z (Pi.single 1 1, 0) * fderiv ℂ F z (Pi.single 0 1, 0)
  have hjac_an : AnalyticOnNhd ℂ jac Set.univ := fun z ↦ imp_intro <|
    ((analyticAt_fderiv_apply_univ hH (Pi.single 0 1, 0) z).mul
      (analyticAt_fderiv_apply_univ hF (Pi.single 1 1, 0) z)).sub
    ((analyticAt_fderiv_apply_univ hH (Pi.single 1 1, 0) z).mul
      (analyticAt_fderiv_apply_univ hF (Pi.single 0 1, 0) z))
  have hjac_open : IsOpen {z | jac z ≠ 0} :=
    isOpen_ne.preimage (continuous_iff_continuousAt.mpr fun z ↦ (hjac_an z trivial).continuousAt)
  have hjac_dense : Dense {z | jac z ≠ 0} := by
    rw [dense_iff_inter_open]
    intro V hV ⟨w, hw⟩
    by_contra hemp
    have hev : jac =ᶠ[𝓝 w] 0 := by
      filter_upwards [hV.mem_nhds hw] with z hz
      by_contra hnz
      exact hemp ⟨z, hz, hnz⟩
    exact hjac (hjac_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ trivial hev trivial)
  refine ⟨D ∩ {z | jac z ≠ 0},
    isMeromorphicLiouvilleFamily_of_analyticOnNhd_fin_two (W := D ∩ {z | jac z ≠ 0}) hΩ
      (hH.mono (Set.subset_univ D)) (hF.mono (Set.subset_univ D))
      (fun z ↦ imp_intro (hcomm z)) Set.inter_subset_left (hD.inter hjac_open) ?_ ?_⟩
  · intro z hzD
    rw [mem_closure_iff]
    intro V hV hzV
    obtain ⟨w, hwVD, hwJ⟩ := hjac_dense.inter_open_nonempty (V ∩ D) (hV.inter hD) ⟨z, hzV, hzD⟩
    exact ⟨w, hwVD.1, hwVD.2, hwJ⟩
  · intro z hz
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 : g 0 * fderiv ℂ H z (Pi.single 0 1, 0) +
        g 1 * fderiv ℂ F z (Pi.single 0 1, 0) = 0 := by
      have hv := DFunLike.congr_fun hg (Pi.single 0 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hv
      simpa [H] using hv
    have e1 : g 0 * fderiv ℂ H z (Pi.single 1 1, 0) +
        g 1 * fderiv ℂ F z (Pi.single 1 1, 0) = 0 := by
      have hv := DFunLike.congr_fun hg (Pi.single 1 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hv
      simpa [H] using hv
    have hg0_mul : g 0 * jac z = 0 := by
      calc g 0 * jac z
        _ = fderiv ℂ F z (Pi.single 1 1, 0) *
              (g 0 * fderiv ℂ H z (Pi.single 0 1, 0) + g 1 * fderiv ℂ F z (Pi.single 0 1, 0)) -
            fderiv ℂ F z (Pi.single 0 1, 0) *
              (g 0 * fderiv ℂ H z (Pi.single 1 1, 0) + g 1 * fderiv ℂ F z (Pi.single 1 1, 0)) := by
          dsimp [jac]; ring
        _ = 0 := by rw [e0, e1]; ring
    have hg1_mul : g 1 * jac z = 0 := by
      calc g 1 * jac z
        _ = fderiv ℂ H z (Pi.single 0 1, 0) *
              (g 0 * fderiv ℂ H z (Pi.single 1 1, 0) + g 1 * fderiv ℂ F z (Pi.single 1 1, 0)) -
            fderiv ℂ H z (Pi.single 1 1, 0) *
              (g 0 * fderiv ℂ H z (Pi.single 0 1, 0) + g 1 * fderiv ℂ F z (Pi.single 0 1, 0)) := by
          dsimp [jac]; ring
        _ = 0 := by rw [e0, e1]; ring
    intro i
    fin_cases i
    · exact (mul_eq_zero.mp hg0_mul).resolve_right hz.2
    · exact (mul_eq_zero.mp hg1_mul).resolve_right hz.2

/-- **Global Momentum-Jacobian Two-DOF Integrability Criterion**: in $n = 2$ degrees of freedom,
if $H_U$ and $F$ are complex-analytic on $\mathbb{C}^2 \times \mathbb{C}^2$, $\{F, H_U\}(z) = 0$
for all $z \in \mathbb{C}^2 \times \mathbb{C}^2$, and there exists a point $z_0 \in \mathbb{C}^2
\times \mathbb{C}^2$ at which the momentum Jacobian
$DH_U(z_0)(e_0, 0)\, DF(z_0)(e_1, 0) - DH_U(z_0)(e_1, 0)\, DF(z_0)(e_0, 0) \ne 0$, then $U$ is
complex-meromorphically Liouville integrable on every open domain $\Omega \subseteq
\mathbb{C}^2$. -/
theorem isMeromorphicallyIntegrable_of_momentumJacobian_ne_zero
    {U : (Fin 2 → ℂ) → ℂ} {F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {Ω : Set (Fin 2 → ℂ)} (hΩ : IsOpen Ω)
    (hH : AnalyticOnNhd ℂ (naturalHamiltonian U) Set.univ)
    (hF : AnalyticOnNhd ℂ F Set.univ)
    (hcomm : ∀ z, complexPoissonBracket F (naturalHamiltonian U) z = 0)
    {z₀ : (Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (hjac : fderiv ℂ (naturalHamiltonian U) z₀ (Pi.single 0 1, 0) *
        fderiv ℂ F z₀ (Pi.single 1 1, 0) -
      fderiv ℂ (naturalHamiltonian U) z₀ (Pi.single 1 1, 0) *
        fderiv ℂ F z₀ (Pi.single 0 1, 0) ≠ 0) :
    IsMeromorphicallyIntegrable U Ω := by
  obtain ⟨W, hW⟩ :=
    exists_liouvilleFamily_of_momentumJacobian_ne_zero hΩ hH hF hcomm hjac
  exact IsMeromorphicallyIntegrable.of_liouvilleFamily hW

end LiouvilleIntegrability

section SeparationWitnesses

open scoped Topology

private noncomputable def twoDimOscPotential (q : Fin 2 → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (q 0 ^ 2 + q 1 ^ 2)

private noncomputable def twoDimModeEnergy (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  (2 : ℂ)⁻¹ * (z.1 i ^ 2 + z.2 i ^ 2)

private noncomputable def twoDimMomentumProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

private noncomputable def twoDimPositionProj (i : Fin 2) : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))

private lemma analyticAt_twoDimModeEnergy (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    AnalyticAt ℂ (twoDimModeEnergy i) z :=
  analyticAt_const.mul ((((twoDimMomentumProj i).analyticAt z).pow 2).add
    (((twoDimPositionProj i).analyticAt z).pow 2))

private lemma hasFDerivAt_twoDimModeEnergy (i : Fin 2) (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    HasFDerivAt (twoDimModeEnergy i)
      (z.1 i • twoDimMomentumProj i + z.2 i • twoDimPositionProj i) z := by
  have hp : HasFDerivAt (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ w.1 i)
      (twoDimMomentumProj i) z := (twoDimMomentumProj i).hasFDerivAt
  have hq : HasFDerivAt (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ w.2 i)
      (twoDimPositionProj i) z := (twoDimPositionProj i).hasFDerivAt
  have hraw : HasFDerivAt (twoDimModeEnergy i)
      ((2 : ℂ)⁻¹ • (((2 : ℕ) • z.1 i ^ (2 - 1)) • twoDimMomentumProj i +
        ((2 : ℕ) • z.2 i ^ (2 - 1)) • twoDimPositionProj i)) z :=
    HasFDerivAt.const_mul (HasFDerivAt.add (HasFDerivAt.pow hp 2) (HasFDerivAt.pow hq 2)) (2 : ℂ)⁻¹
  have hlin : (2 : ℂ)⁻¹ • (((2 : ℕ) • z.1 i ^ (2 - 1)) • twoDimMomentumProj i +
        ((2 : ℕ) • z.2 i ^ (2 - 1)) • twoDimPositionProj i) =
      z.1 i • twoDimMomentumProj i + z.2 i • twoDimPositionProj i := by
    apply ContinuousLinearMap.ext; intro w
    simp [twoDimMomentumProj, twoDimPositionProj, smul_eq_mul]; ring
  rwa [hlin] at hraw

private lemma naturalHamiltonian_twoDimOscPotential_eq :
    naturalHamiltonian twoDimOscPotential =
      fun z ↦ twoDimModeEnergy 0 z + twoDimModeEnergy 1 z := by
  ext z
  simp only [naturalHamiltonian_apply, complexKineticEnergy_apply, twoDimOscPotential,
    twoDimModeEnergy, Fin.sum_univ_two]
  ring

private lemma dense_clm_ne_zero (L : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℂ] ℂ)
    {v : (Fin 2 → ℂ) × (Fin 2 → ℂ)} (hv : L v ≠ 0) :
    Dense {z : (Fin 2 → ℂ) × (Fin 2 → ℂ) | L z ≠ 0} := by
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hv (by rw [hv0, map_zero])
  rw [dense_iff_inter_open]
  intro U hU ⟨w, hw⟩
  by_cases hwL : L w ≠ 0
  · exact ⟨w, hw, hwL⟩
  · push Not at hwL
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hU w hw
    let t : ℝ := r / (2 * ‖v‖)
    have ht0 : 0 < t := div_pos hr0 (mul_pos zero_lt_two hv_norm)
    let ζ : ℂ := t
    refine ⟨w + ζ • v, hball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hζ_norm : ‖ζ‖ = t := by simp [ζ, Real.norm_of_nonneg ht0.le]
      rw [hζ_norm]
      calc t * ‖v‖ = r / 2 := by dsimp [t]; field_simp [hv_norm.ne']
        _ < r := half_lt_self hr0
    · change L (w + ζ • v) ≠ 0
      rw [map_add, hwL, zero_add, map_smul, smul_eq_mul]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne') hv

private lemma not_differentiableAt_re_positionZero (z : (Fin 2 → ℂ) × (Fin 2 → ℂ)) :
    ¬ DifferentiableAt ℂ (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ((w.2 0).re : ℂ)) z := by
  intro hd
  let L : (Fin 2 → ℂ) × (Fin 2 → ℂ) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.reCLM.comp ((twoDimPositionProj 0).restrictScalars ℝ))
  have hL_eq : (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ((w.2 0).re : ℂ)) = L := rfl
  rw [hL_eq] at hd
  have huniq : (fderiv ℂ (⇑L) z).restrictScalars ℝ = L :=
    (hd.hasFDerivAt.restrictScalars ℝ).unique L.hasFDerivAt
  let v0 : (Fin 2 → ℂ) × (Fin 2 → ℂ) := (0, Pi.single 0 1)
  have hv1 : fderiv ℂ (⇑L) z v0 = 1 := by
    have h1 := DFunLike.congr_fun huniq v0
    simpa [L, v0, twoDimPositionProj] using h1
  have hvI : Complex.I * fderiv ℂ (⇑L) z v0 = 0 := by
    have hI := DFunLike.congr_fun huniq (Complex.I • v0)
    rw [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul] at hI
    simpa [L, v0, twoDimPositionProj] using hI
  rw [hv1, mul_one] at hvI
  exact Complex.I_ne_zero hvI

/-- Non-vacuity witness for `IsComplexMeromorphicOn` with a genuine polar divisor: the coordinate
reciprocal $F(p, q) = q_0^{-1}$ is complex-meromorphic on $\mathbb{C}^2 \times \mathbb{C}^2$ with
proper open dense regular locus $R = \{(p, q) \mid q_0 \ne 0\} \subsetneq \mathbb{C}^2 \times
\mathbb{C}^2$. -/
theorem exists_nontrivial_isComplexMeromorphicOn_proper :
    ∃ (F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (R : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))),
      R ≠ Set.univ ∧ IsComplexMeromorphicOn F Set.univ R := by
  let R : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)) := {z | twoDimPositionProj 0 z ≠ 0}
  have hR_open : IsOpen R := isOpen_ne.preimage (twoDimPositionProj 0).continuous
  have hR_dense : Dense R :=
    dense_clm_ne_zero (twoDimPositionProj 0) (v := (0, Pi.single 0 1))
      (by simp [twoDimPositionProj])
  refine ⟨fun z ↦ (twoDimPositionProj 0 z)⁻¹, R, ?_, Set.subset_univ R, hR_open, ?_,
    fun z hz ↦ ((twoDimPositionProj 0).analyticAt z).inv hz,
    fun z₀ ↦ imp_intro ⟨Set.univ, Function.const ((Fin 2 → ℂ) × (Fin 2 → ℂ)) (1 : ℂ),
      twoDimPositionProj 0, isOpen_univ, Set.mem_univ z₀, Set.Subset.rfl,
      fun w ↦ imp_intro (analyticAt_const (x := w)),
      fun z ↦ imp_intro ((twoDimPositionProj 0).analyticAt z),
      fun z hz ↦ ⟨hz.2, mul_inv_cancel₀ hz.2⟩⟩⟩
  · intro huniv
    have h0 : (0 : (Fin 2 → ℂ) × (Fin 2 → ℂ)) ∈ R := by rw [huniv]; exact Set.mem_univ 0
    exact h0 (by simp [twoDimPositionProj])
  · rw [hR_dense.closure_eq]

/-- No function $F : E \to \mathbb{C}$ is complex-meromorphic on a nonempty domain $D \subseteq E$
with empty regular locus $R = \emptyset$. -/
theorem not_isComplexMeromorphicOn_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} (hD : D.Nonempty) (F : E → ℂ) :
    ¬ IsComplexMeromorphicOn F D ∅ := by
  intro h
  obtain ⟨z, hz⟩ := hD
  have hz_cl := h.subset_closure hz
  rw [closure_empty] at hz_cl
  exact Set.notMem_empty z hz_cl

/-- Non-tautology witness for `IsComplexMeromorphicOn` on $\mathbb{C}^2 \times \mathbb{C}^2$: even
with the full open dense locus $R = \mathbb{C}^2 \times \mathbb{C}^2$, the non-holomorphic
coordinate real part $F(p, q) = \mathrm{Re}(q_0)$ is not complex-meromorphic. -/
theorem exists_nontrivial_not_isComplexMeromorphicOn :
    ∃ (F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (R : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))),
      IsOpen R ∧ Dense R ∧ ¬ IsComplexMeromorphicOn F Set.univ R :=
  ⟨fun z ↦ ((z.2 0).re : ℂ), Set.univ, isOpen_univ, dense_univ,
    fun h ↦ not_differentiableAt_re_positionZero 0
      (h.analyticOnNhd 0 (Set.mem_univ 0)).differentiableAt⟩

/-- Non-vacuity witness for `IsComplexMeromorphicFirstIntegral` on $\mathbb{C}^2 \times
\mathbb{C}^2$: the second mode energy $F_1 = \frac{1}{2}(p_1^2 + q_1^2)$ is a complex-meromorphic
first integral of $F_1 + 1$ distinct from $F_1 + 1$. -/
theorem exists_nontrivial_isComplexMeromorphicFirstIntegral :
    ∃ (H F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ),
      F ≠ H ∧ IsComplexMeromorphicFirstIntegral H F Set.univ Set.univ := by
  let H : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ := fun z ↦ twoDimModeEnergy 1 z + 1
  refine ⟨H, twoDimModeEnergy 1, ?_,
    fun z ↦ imp_intro ((analyticAt_twoDimModeEnergy 1 z).add (analyticAt_const (x := z))),
    isComplexMeromorphicOn_of_analyticOnNhd isOpen_univ
      (fun z ↦ imp_intro (analyticAt_twoDimModeEnergy 1 z)),
    fun z ↦ imp_intro ?_⟩
  · intro heq
    have h0 := congr_fun heq 0
    simp [H, twoDimModeEnergy] at h0
  · have hH : HasFDerivAt H
        (z.1 1 • twoDimMomentumProj 1 + z.2 1 • twoDimPositionProj 1) z := by
      simpa [H] using (hasFDerivAt_twoDimModeEnergy 1 z).add_const (1 : ℂ)
    rw [complexPoissonBracket_apply, Fin.sum_univ_two,
      (hasFDerivAt_twoDimModeEnergy 1 z).fderiv, hH.fderiv]
    simp [twoDimMomentumProj, twoDimPositionProj]
    ring

/-- Non-tautology witness for `IsComplexMeromorphicFirstIntegral` on $\mathbb{C}^2 \times
\mathbb{C}^2$: both $H(p, q) = p_0$ and $F(p, q) = q_0$ are globally complex-analytic, yet $F$ is
not a first integral of $H$ since $\{q_0, p_0\} = 1 \ne 0$. -/
theorem exists_nontrivial_not_isComplexMeromorphicFirstIntegral :
    ∃ (H F : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ),
      AnalyticOnNhd ℂ H Set.univ ∧ IsComplexMeromorphicOn F Set.univ Set.univ ∧
        ¬ IsComplexMeromorphicFirstIntegral H F Set.univ Set.univ := by
  refine ⟨twoDimMomentumProj 0, twoDimPositionProj 0,
    fun z ↦ imp_intro ((twoDimMomentumProj 0).analyticAt z),
    isComplexMeromorphicOn_of_analyticOnNhd isOpen_univ
      (fun z ↦ imp_intro ((twoDimPositionProj 0).analyticAt z)),
    fun h ↦ ?_⟩
  have hz0 := h.poissonBracket_eq_zero 0 (Set.mem_univ 0)
  rw [complexPoissonBracket_apply, Fin.sum_univ_two,
    ((twoDimPositionProj 0).hasFDerivAt (x := 0)).fderiv,
    ((twoDimMomentumProj 0).hasFDerivAt (x := 0)).fderiv] at hz0
  simp [twoDimPositionProj, twoDimMomentumProj] at hz0

/-- Non-vacuity witness for `IsMeromorphicLiouvilleFamily` in $n = 2$ degrees of freedom: for the
complex isotropic harmonic oscillator $U(q_0, q_1) = \frac{1}{2}(q_0^2 + q_1^2)$, the observables
$F_0 = H_U$ and $F_1 = \frac{1}{2}(p_1^2 + q_1^2)$ form a complex-meromorphic Liouville family on
$\mathbb{C}^2 \times \mathbb{C}^2$. -/
theorem exists_nontrivial_isMeromorphicLiouvilleFamily :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ))
      (F : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ)
      (R W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))),
      IsOpenScalingCone Ω ∧
        IsMeromorphicLiouvilleFamily (naturalHamiltonian U) (complexPhaseDomain Ω) F R W := by
  let W : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
    {z | twoDimMomentumProj 0 z ≠ 0 ∧ twoDimMomentumProj 1 z ≠ 0}
  have hH_fderiv : ∀ z, HasFDerivAt (naturalHamiltonian twoDimOscPotential)
      ((z.1 0 • twoDimMomentumProj 0 + z.2 0 • twoDimPositionProj 0) +
        (z.1 1 • twoDimMomentumProj 1 + z.2 1 • twoDimPositionProj 1)) z := fun z ↦ by
    rw [naturalHamiltonian_twoDimOscPotential_eq]
    exact (hasFDerivAt_twoDimModeEnergy 0 z).add (hasFDerivAt_twoDimModeEnergy 1 z)
  refine ⟨twoDimOscPotential, Set.univ,
    fun i ↦ if i = 0 then naturalHamiltonian twoDimOscPotential else twoDimModeEnergy 1,
    complexPhaseDomain Set.univ, W, isOpenScalingCone_univ,
    isMeromorphicLiouvilleFamily_of_analyticOnNhd_fin_two isOpen_univ ?_
      (fun z ↦ imp_intro (analyticAt_twoDimModeEnergy 1 z)) ?_
      (fun z (hz : z ∈ W) ↦ by simp)
      ((isOpen_ne.preimage (twoDimMomentumProj 0).continuous).inter
        (isOpen_ne.preimage (twoDimMomentumProj 1).continuous)) ?_ ?_⟩
  · rw [naturalHamiltonian_twoDimOscPotential_eq]
    exact fun z ↦ imp_intro ((analyticAt_twoDimModeEnergy 0 z).add
      (analyticAt_twoDimModeEnergy 1 z))
  · refine fun z ↦ imp_intro ?_
    rw [complexPoissonBracket_apply, Fin.sum_univ_two,
      (hasFDerivAt_twoDimModeEnergy 1 z).fderiv, (hH_fderiv z).fderiv]
    simp [twoDimMomentumProj, twoDimPositionProj]
    ring
  · have hd : Dense W :=
      (dense_clm_ne_zero (twoDimMomentumProj 0) (v := (Pi.single 0 1, 0))
        (by simp [twoDimMomentumProj])).inter_of_isOpen_left
        (dense_clm_ne_zero (twoDimMomentumProj 1) (v := (Pi.single 1 1, 0))
          (by simp [twoDimMomentumProj]))
        (isOpen_ne.preimage (twoDimMomentumProj 0).continuous)
    rw [hd.closure_eq]
    exact Set.subset_univ (complexPhaseDomain Set.univ)
  · rintro z ⟨hz0, hz1⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 = 0 := by
      have hval := DFunLike.congr_fun hg (Pi.single 0 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hval
      dsimp at hval
      rw [(hH_fderiv z).fderiv, (hasFDerivAt_twoDimModeEnergy 1 z).fderiv] at hval
      have hmul : g 0 * z.1 0 = 0 := by simpa [twoDimMomentumProj, twoDimPositionProj] using hval
      exact (mul_eq_zero.mp hmul).resolve_right hz0
    have hg1 : g 1 = 0 := by
      have hval := DFunLike.congr_fun hg (Pi.single 1 1, 0)
      rw [FunLike.coe_sum, Finset.sum_apply, Fin.sum_univ_two] at hval
      dsimp at hval
      rw [(hH_fderiv z).fderiv, (hasFDerivAt_twoDimModeEnergy 1 z).fderiv] at hval
      have hmul : (g 0 + g 1) * z.1 1 = 0 := by
        simpa [twoDimMomentumProj, twoDimPositionProj, add_mul] using hval
      rw [hg0, zero_add] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right hz1
    intro i
    fin_cases i
    · exact hg0
    · exact hg1

/-- Non-tautology witness for `IsMeromorphicLiouvilleFamily` on $\mathbb{C}^2 \times
\mathbb{C}^2$: repeating $F_1 = F_0 = H$ for the two-dimensional harmonic oscillator yields
complex-analytic, pairwise Poisson-commuting observables that fail generic $\mathbb{C}$-linear
independence for every choice of regular and independence loci $R, W$. -/
theorem exists_nontrivial_not_isMeromorphicLiouvilleFamily :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (F : Fin 2 → (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ),
      (∀ i, IsComplexMeromorphicOn (F i) (complexPhaseDomain Set.univ) Set.univ) ∧
      (∀ i j z, complexPoissonBracket (F i) (F j) z = 0) ∧
      ∀ R W, ¬ IsMeromorphicLiouvilleFamily (naturalHamiltonian U)
          (complexPhaseDomain Set.univ) F R W := by
  let H := naturalHamiltonian twoDimOscPotential
  have hH_an : AnalyticOnNhd ℂ H Set.univ := by
    dsimp only [H]
    rw [naturalHamiltonian_twoDimOscPotential_eq]
    exact fun z ↦ imp_intro ((analyticAt_twoDimModeEnergy 0 z).add
      (analyticAt_twoDimModeEnergy 1 z))
  have hD_eq : complexPhaseDomain (Set.univ : Set (Fin 2 → ℂ)) = Set.univ := by ext z; simp
  have hH_mero : IsComplexMeromorphicOn H (complexPhaseDomain Set.univ) Set.univ := by
    rw [hD_eq]
    exact isComplexMeromorphicOn_of_analyticOnNhd isOpen_univ hH_an
  refine ⟨twoDimOscPotential, Function.const (Fin 2) H, Function.const (Fin 2) hH_mero,
    Function.const (Fin 2) (Function.const (Fin 2) (complexPoissonBracket_self H)),
    fun R W hF ↦ ?_⟩
  have h0 : (0 : (Fin 2 → ℂ) × (Fin 2 → ℂ)) ∈ closure W :=
    hF.subset_closure_indepLocus (by simp)
  obtain ⟨z, hzW⟩ := closure_nonempty_iff.mp ⟨0, h0⟩
  have hli := hF.linearIndependent_fderiv z hzW
  have hne : (0 : Fin 2) ≠ 1 := by decide
  exact hne (hli.injective rfl)

/-- Non-vacuity witness for `IsMeromorphicallyIntegrable` in $n = 2$ degrees of freedom: the
complex isotropic harmonic oscillator $H = \frac{1}{2}(p_0^2 + p_1^2) + \frac{1}{2}(q_0^2 + q_1^2)$
is complex-meromorphically Liouville integrable on $\mathbb{C}^2 \times \mathbb{C}^2$. -/
theorem exists_nontrivial_isMeromorphicallyIntegrable :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)),
      IsOpenScalingCone Ω ∧ IsMeromorphicallyIntegrable U Ω := by
  obtain ⟨U, Ω, F, R, W, hcone, hFam⟩ := exists_nontrivial_isMeromorphicLiouvilleFamily
  exact ⟨U, Ω, hcone, IsMeromorphicallyIntegrable.of_liouvilleFamily hFam⟩

/-- Non-tautology witness for `IsMeromorphicallyIntegrable` on $\mathbb{C}^2$: the non-holomorphic
real-part potential $U(q_0, q_1) = \mathrm{Re}(q_0)$ admits no complex-meromorphic Liouville
family on $\mathbb{C}^2 \times \mathbb{C}^2$. -/
theorem exists_nontrivial_not_isMeromorphicallyIntegrable :
    ∃ (U : (Fin 2 → ℂ) → ℂ) (Ω : Set (Fin 2 → ℂ)),
      IsOpenScalingCone Ω ∧ ¬ IsMeromorphicallyIntegrable U Ω := by
  let U : (Fin 2 → ℂ) → ℂ := fun q ↦ ((q 0).re : ℂ)
  refine ⟨U, Set.univ, isOpenScalingCone_univ, ?_⟩
  rintro ⟨F, R, W, hF⟩
  have hmem : (0 : (Fin 2 → ℂ) × (Fin 2 → ℂ)) ∈ closure W :=
    hF.subset_closure_indepLocus (by simp)
  obtain ⟨z, hzW⟩ := closure_nonempty_iff.mp ⟨0, hmem⟩
  have hzR : z ∈ R := hF.subset_regularLocus hzW
  have hdH : DifferentiableAt ℂ (naturalHamiltonian U) z :=
    ((hF.firstIntegral 0).analyticOnNhd_hamiltonian z hzR).differentiableAt
  have hdT : DifferentiableAt ℂ
      (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ complexKineticEnergy w.1) z := by
    have hT_eq : (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ complexKineticEnergy w.1) =
        fun w ↦ (2 : ℂ)⁻¹ * (twoDimMomentumProj 0 w ^ 2 + twoDimMomentumProj 1 w ^ 2) := by
      ext w
      simp [complexKineticEnergy_apply, twoDimMomentumProj, Fin.sum_univ_two]
    rw [hT_eq]
    exact (analyticAt_const.mul ((((twoDimMomentumProj 0).analyticAt z).pow 2).add
      (((twoDimMomentumProj 1).analyticAt z).pow 2))).differentiableAt
  have hdDiff : DifferentiableAt ℂ
      (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ((w.2 0).re : ℂ)) z := by
    have hsub : (fun w : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ ((w.2 0).re : ℂ)) =
        fun w ↦ naturalHamiltonian U w - complexKineticEnergy w.1 := by
      ext w
      simp [U, naturalHamiltonian_apply]
    rw [hsub]
    exact hdH.sub hdT
  exact not_differentiableAt_re_positionZero z hdDiff

end SeparationWitnesses

end Dynamics
