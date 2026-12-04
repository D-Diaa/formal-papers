/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.ZMod.Basic
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArthurPacketMultiplicity
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicEllipticTransfer
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.StabilizedTwistedTrace
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedDiscreteSpectrum
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.TwistedOrbitalTransfer

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.RepresentationTheory.ClassicalGroups.PlancherelFormalDegree.HilbertSchurLemma

/-!
# Twisted Base-Change Trace Formula, Twisted Orthogonality, and Spectral Extraction

Finite-level twisted trace identity, twisted character orthogonality, Shintani–Kottwitz norm
transfer, geometric stabilization matching, and global spherical Hecke spectral extraction for
CM base change on definite unitary groups under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. Twisted conjugacy, `twistedChar`, `twistedTraceEval`, `twistedCharTrace`,
   `twistedChar_θConj_invariant`, `star_twistedChar_eq`, and parity projectors
   $I_\theta = P_+ - P_-$.
2. Matrix-coefficient Schur orthogonality, `twistedChar_orthogonality`, twisted pseudocoefficients,
   and exact swapped-pair cancellation `twistedTrace_swapPair_eq_zero`.
3. `shintaniNorm` ($N_\theta(g) = g \theta(g)$), twisted orbit-stabilizer, orbital trace expansion,
   and `twistedGeometricTrace_eq_unitaryGeometricTrace_of_matchingOrbitalIntegrals`.
4. Global spherical Hecke and Arthur $L$-packet spectral extraction of a nonzero $\theta$-self-dual
   discrete constituent matching the base-change Satake family at every unramified place.
5. Concrete $\mathbb{Z}/2$-twisted realizations on $\mathbb{Z}/3\mathbb{Z}$ and $S_3$, plus
   sharpness counterexamples for `IsTwistedIntertwiner` and vanishing $\kappa$-orbital integrals.

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies **120**, Princeton Univ. Press (1989), Ch. 2–3
  (`ISBN 978-0-691-08517-3`, `MR1007299`, `Zbl 0682.10022`).
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. **275** (1986),
  365–399 (`MR0858284`, `Zbl 0585.22015`); *Base change for unit elements of Hecke algebras*,
  Compositio Math. **60** (1986), 237–250 (`MR0868140`, `Zbl 0607.22007`).
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque **257**, SMF
  (1999), Ch. 3–4 (`MR1687096`, `Zbl 0958.11039`).
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *Stabilisation de la formule des
  traces tordue*, Vol. 1, Astérisque **336**, SMF (2011), §§3–5 (`ISBN 978-2-85629-304-1`,
  `MR2856386`, `Zbl 1235.22013`).
-/

public noncomputable section

open Complex ConjugateSelfDualBaseChange Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace MatrixGroups

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Twisted Conjugacy, Twisted Trace Functional, and Sign-Parity Decomposition -/

section TwistedConjugacyAction

variable {G : Type*} [Group G]

/-- Right $\theta$-twisted conjugation $\theta(h)^{-1} g h$ on $G$ for $\theta : G \simeq_* G$. -/
@[expose]
def thetaConj (θ : G ≃* G) (h g : G) : G :=
  (θ h)⁻¹ * g * h

/-- Identity law `thetaConj θ 1 g = g`. -/
@[simp]
theorem thetaConj_one_left (θ : G ≃* G) (g : G) : thetaConj θ 1 g = g := by
  simp [thetaConj]

/-- Right-action law `thetaConj θ (h₁ * h₂) g = thetaConj θ h₂ (thetaConj θ h₁ g)`. -/
theorem thetaConj_mul_left (θ : G ≃* G) (h₁ h₂ g : G) :
    thetaConj θ (h₁ * h₂) g = thetaConj θ h₂ (thetaConj θ h₁ g) := by
  simp only [thetaConj, map_mul, _root_.mul_inv_rev, mul_assoc]

/-- Left cancellation `thetaConj θ h⁻¹ (thetaConj θ h g) = g`. -/
@[simp]
theorem thetaConj_inv_cancel (θ : G ≃* G) (h g : G) :
    thetaConj θ h⁻¹ (thetaConj θ h g) = g := by
  rw [← thetaConj_mul_left, mul_inv_cancel, thetaConj_one_left]

/-- $\theta$-twisted centralizer $Z_G^\theta(g) = \{h \in G \mid \theta(h)^{-1} g h = g\}$. -/
def twistedCentralizer (θ : G ≃* G) (g : G) : Subgroup G where
  carrier := {h | thetaConj θ h g = g}
  one_mem' := thetaConj_one_left θ g
  mul_mem' {h₁ h₂} hh₁ hh₂ := by
    change thetaConj θ (h₁ * h₂) g = g; rw [thetaConj_mul_left, hh₁, hh₂]
  inv_mem' {h} hh := by
    change thetaConj θ h⁻¹ g = g; conv_lhs => rw [← hh]
    exact thetaConj_inv_cancel θ h g

/-- At $g = 1$, `twistedCentralizer θ 1` is the fixed-point subgroup $G^\theta$. -/
theorem mem_twistedCentralizer_one_iff (θ : G ≃* G) (h : G) :
    h ∈ twistedCentralizer θ 1 ↔ θ h = h := by
  change thetaConj θ h 1 = 1 ↔ θ h = h; rw [thetaConj, mul_one, inv_mul_eq_one]

/-- For `twistedAut σ J` on $\mathrm{GL}_n(R)$, `twistedCentralizer (twistedAut σ J) 1` equals
`hermitianUnitarySubgroup σ J`. -/
theorem twistedCentralizer_one_eq_hermitianUnitarySubgroup {n : ℕ} {R : Type*} [CommRing R]
    (σ : R ≃+* R) (J : GL (Fin n) R) :
    twistedCentralizer (twistedAut σ J) 1 = hermitianUnitarySubgroup σ J := by
  ext h
  rw [mem_twistedCentralizer_one_iff, ← mem_twistedFixedSubgroup_iff,
    twistedFixedSubgroup_eq_hermitianUnitarySubgroup]

/-- $\theta$-twisted conjugacy equivalence relation `∃ h, θ(h)⁻¹ g₁ h = g₂` on $G$. -/
def IsTwistedConj (θ : G ≃* G) (g₁ g₂ : G) : Prop :=
  ∃ h : G, thetaConj θ h g₁ = g₂

/-- Setoid on $G$ defined by $\theta$-twisted conjugacy. -/
def twistedConjSetoid (θ : G ≃* G) : Setoid G where
  r := IsTwistedConj θ
  iseqv := ⟨fun g ↦ ⟨1, thetaConj_one_left θ g⟩,
    fun ⟨k, hk⟩ ↦ ⟨k⁻¹, by rw [← hk, thetaConj_inv_cancel]⟩,
    fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ * k₂, by rw [thetaConj_mul_left, hk₁, hk₂]⟩⟩

/-- Space of $\theta$-twisted conjugacy classes $G / {\sim_\theta}$. -/
def TwistedConjClasses (θ : G ≃* G) : Type _ :=
  Quotient (twistedConjSetoid θ)

/-- Quotient projection $G \to G / {\sim_\theta}$. -/
def twistedConjClassMk (θ : G ≃* G) (g : G) : TwistedConjClasses θ :=
  Quotient.mk (twistedConjSetoid θ) g

/-- Two elements share a class in `TwistedConjClasses θ` iff they are $\theta$-twisted
conjugate. -/
theorem twistedConjClassMk_eq_iff (θ : G ≃* G) {g₁ g₂ : G} :
    twistedConjClassMk θ g₁ = twistedConjClassMk θ g₂ ↔ IsTwistedConj θ g₁ g₂ :=
  Quotient.eq (r := twistedConjSetoid θ)

/-- Descent of a $\theta$-twisted-conjugation-invariant function to `TwistedConjClasses θ`. -/
def twistedConjClassLift {α : Type*} (θ : G ≃* G) (Φ : G → α)
    (hΦ : ∀ h g : G, Φ (thetaConj θ h g) = Φ g) : TwistedConjClasses θ → α :=
  Quotient.lift Φ fun _ _ ⟨h, hh⟩ ↦ by rw [← hh, hΦ]

/-- Evaluation of `twistedConjClassLift` on `twistedConjClassMk θ g`. -/
@[simp]
theorem twistedConjClassLift_mk {α : Type*} (θ : G ≃* G) (Φ : G → α)
    (hΦ : ∀ h g : G, Φ (thetaConj θ h g) = Φ g) (g : G) :
    twistedConjClassLift θ Φ hΦ (twistedConjClassMk θ g) = Φ g := by
  unfold twistedConjClassLift twistedConjClassMk; exact Quotient.lift_mk Φ _ g

end TwistedConjugacyAction

section TwistedTraceFunctional

private lemma trace_eq_sum_orthonormalBasis {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    LinearMap.trace ℂ H T.toLinearMap = ∑ i : ι, ⟪b i, T (b i)⟫_ℂ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis T.toLinearMap, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]; rfl

private lemma star_trace_eq_trace_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    star (LinearMap.trace ℂ H T.toLinearMap) =
      LinearMap.trace ℂ H (ContinuousLinearMap.adjoint T).toLinearMap := by
  let b := stdOrthonormalBasis ℂ H
  rw [trace_eq_sum_orthonormalBasis b T,
    trace_eq_sum_orthonormalBasis b (ContinuousLinearMap.adjoint T), star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.star_def, inner_conj_symm, ContinuousLinearMap.adjoint_inner_right]

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Twisted character $\chi_{\pi, I_\theta}(g) = \mathrm{tr}_H(\pi(g) \circ I_\theta)$. -/
def twistedChar (π : ContRepresentation ℂ G H) (I_θ : H →L[ℂ] H) (g : G) : ℂ :=
  LinearMap.trace ℂ H ((π g).comp I_θ).toLinearMap

/-- Finite-level twisted trace functional
$\mathrm{tr}_H\bigl((\sum_{g \in G} f(g) \pi(g)) \circ I_\theta\bigr)$. -/
def twistedTraceEval [Fintype G] (π : ContRepresentation ℂ G H) (I_θ : H →L[ℂ] H)
    (f : G → ℂ) : ℂ :=
  LinearMap.trace ℂ H (((∑ g : G, f g • π g).comp I_θ).toLinearMap)

/-- Character-sum form $\sum_{g \in G} f(g) \chi_{\pi, I_\theta}(g)$ of the twisted trace. -/
def twistedCharTrace [Fintype G] (π : ContRepresentation ℂ G H) (I_θ : H →L[ℂ] H)
    (f : G → ℂ) : ℂ :=
  ∑ g : G, f g * twistedChar π I_θ g

/-- **Exact Twisted Character Trace Formula**: `twistedTraceEval π I_θ f` equals
`twistedCharTrace π I_θ f = ∑ g, f g * Tr(π(g) ∘ I_θ)`. -/
theorem twistedTraceEval_eq_twistedCharTrace [Fintype G] (π : ContRepresentation ℂ G H)
    (I_θ : H →L[ℂ] H) (f : G → ℂ) :
    twistedTraceEval π I_θ f = twistedCharTrace π I_θ f := by
  unfold twistedTraceEval twistedCharTrace twistedChar
  rw [show ((∑ g : G, f g • π g).comp I_θ).toLinearMap =
        ∑ g : G, f g • ((π g).comp I_θ).toLinearMap by
      ext v
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, LinearMap.sum_apply,
        LinearMap.smul_apply],
    map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [map_smul, smul_eq_mul]

/-- Negating the intertwiner $I_\theta \mapsto -I_\theta$ negates `twistedChar`. -/
theorem twistedChar_neg_intertwiner (π : ContRepresentation ℂ G H) (I_θ : H →L[ℂ] H) (g : G) :
    twistedChar π (-I_θ) g = -twistedChar π I_θ g := by
  unfold twistedChar
  rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]

/-- Invariance of `twistedChar` under continuous linear isomorphisms intertwining `(π₁, I₁)` and
`(π₂, I₂)`. -/
theorem twistedChar_eq_of_equiv {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    {I₁ : H₁ →L[ℂ] H₁} {I₂ : H₂ →L[ℂ] H₂} (e : H₁ ≃L[ℂ] H₂)
    (hπ : ∀ g : G, e.toContinuousLinearMap.comp (π₁ g) = (π₂ g).comp e.toContinuousLinearMap)
    (hI : e.toContinuousLinearMap.comp I₁ = I₂.comp e.toContinuousLinearMap) (g : G) :
    twistedChar π₁ I₁ g = twistedChar π₂ I₂ g := by
  unfold twistedChar
  rw [← LinearMap.trace_conj' ((π₁ g).comp I₁).toLinearMap e.toLinearEquiv]; congr 1; ext v
  have h1 := DFunLike.congr_fun (hπ g) (I₁ (e.symm v))
  have h2 := DFunLike.congr_fun hI (e.symm v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1 h2
  change e (π₁ g (I₁ (e.symm v))) = π₂ g (I₂ v); rw [h1, h2, e.apply_symm_apply]

/-- **Twisted Conjugation Invariance** (Labesse 1999, Ch. 3; Arthur–Clozel 1989, Ch. 2):
for involutive $\theta : G \simeq_* G$ and `IsTwistedIntertwiner π θ I_θ`,
`twistedChar π I_θ (θ(h)⁻¹ * g * h) = twistedChar π I_θ g`. -/
theorem twistedChar_θConj_invariant [FiniteDimensional ℂ H]
    {π : ContRepresentation ℂ G H} {θ : G ≃* G} (hθ : Function.Involutive θ)
    {I_θ : H →L[ℂ] H} (hI : IsTwistedIntertwiner π θ I_θ) (h g : G) :
    twistedChar π I_θ ((θ h)⁻¹ * g * h) = twistedChar π I_θ g := by
  unfold twistedChar
  rw [show (π ((θ h)⁻¹ * g * h)).comp I_θ = (π (θ h)⁻¹).comp (((π g).comp (π h)).comp I_θ) by
      simp only [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc],
    ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm']
  congr 1; rw [← ContinuousLinearMap.toLinearMap_comp]; congr 1
  simp only [ContinuousLinearMap.comp_assoc, show I_θ.comp (π (θ h)⁻¹) = (π h⁻¹).comp I_θ by
      have h1 := hI (θ h)⁻¹; rwa [map_inv θ, hθ h] at h1,
    ← ContinuousLinearMap.comp_assoc (π h),
    show (π h).comp (π h⁻¹) = ContinuousLinearMap.id ℂ H by
      rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_inv_cancel, map_one]; rfl,
    ContinuousLinearMap.id_comp]

/-- **Conjugate-Inverse Symmetry of Twisted Characters**:
$\overline{\chi_{\pi, I_\theta}(g)} = \chi_{\pi, I_\theta}(\theta(g)^{-1})$. -/
theorem star_twistedChar_eq {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [FiniteDimensional ℂ H'] {π : ContRepresentation ℂ G H'}
    (hπ : ∀ g : G, π g ∈ unitary (H' →L[ℂ] H')) {θ : G ≃* G} {I_θ : H' →L[ℂ] H'}
    (hI : IsInvolutiveUnitaryTwistedIntertwiner π θ I_θ) (g : G) :
    star (twistedChar π I_θ g) = twistedChar π I_θ (θ g)⁻¹ := by
  have hπu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hπ
  have hIsa : ContinuousLinearMap.adjoint I_θ = I_θ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact hI.isSelfAdjoint.star_eq
  unfold twistedChar
  rw [star_trace_eq_trace_adjoint, ContinuousLinearMap.adjoint_comp, hIsa, hπu.adjoint_eq_inv,
    hI.2.2 g⁻¹, map_inv θ]

/-- Positive-parity projector $P_+ = \frac{1}{2}(\mathrm{id} + I_\theta)$. -/
def twistedParityProjPos (I_θ : H →L[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H + I_θ)

/-- Negative-parity projector $P_- = \frac{1}{2}(\mathrm{id} - I_\theta)$. -/
def twistedParityProjNeg (I_θ : H →L[ℂ] H) : H →L[ℂ] H :=
  (2⁻¹ : ℂ) • (ContinuousLinearMap.id ℂ H - I_θ)

private lemma twistedParityProj_add_sub (I_θ : H →L[ℂ] H) :
    twistedParityProjPos I_θ + twistedParityProjNeg I_θ = ContinuousLinearMap.id ℂ H ∧
    twistedParityProjPos I_θ - twistedParityProjNeg I_θ = I_θ :=
  ⟨ContinuousLinearMap.ext fun v ↦ by
      change (2⁻¹ : ℂ) • (v + I_θ v) + (2⁻¹ : ℂ) • (v - I_θ v) = v
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul]; norm_num,
    ContinuousLinearMap.ext fun v ↦ by
      change (2⁻¹ : ℂ) • (v + I_θ v) - (2⁻¹ : ℂ) • (v - I_θ v) = I_θ v
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℂ (I_θ v), smul_smul]; norm_num⟩

/-- **Sign-Parity Projector Identities**: when $I_\theta^2 = \mathrm{id}$, $P_+ + P_- =
\mathrm{id}$, $P_+ - P_- = I_\theta$, $P_+^2 = P_+$, $P_-^2 = P_-$, and $P_+ P_- = P_- P_+ = 0$.
-/
theorem twistedParityProj_identities {I_θ : H →L[ℂ] H}
    (hsq : I_θ.comp I_θ = ContinuousLinearMap.id ℂ H) :
    twistedParityProjPos I_θ + twistedParityProjNeg I_θ = ContinuousLinearMap.id ℂ H ∧
    twistedParityProjPos I_θ - twistedParityProjNeg I_θ = I_θ ∧
    (twistedParityProjPos I_θ).comp (twistedParityProjPos I_θ) = twistedParityProjPos I_θ ∧
    (twistedParityProjNeg I_θ).comp (twistedParityProjNeg I_θ) = twistedParityProjNeg I_θ ∧
    (twistedParityProjPos I_θ).comp (twistedParityProjNeg I_θ) = 0 ∧
    (twistedParityProjNeg I_θ).comp (twistedParityProjPos I_θ) = 0 := by
  have hIv : ∀ v : H, I_θ (I_θ v) = v := fun v ↦ DFunLike.congr_fun hsq v
  have hhalf : (2⁻¹ : ℂ) * (2⁻¹ : ℂ) * (2 : ℂ) = 2⁻¹ := by norm_num
  refine ⟨(twistedParityProj_add_sub I_θ).1, (twistedParityProj_add_sub I_θ).2,
    ContinuousLinearMap.ext fun v ↦ by
      change (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (v + I_θ v) + I_θ ((2⁻¹ : ℂ) • (v + I_θ v))) = _
      rw [map_smul, map_add, hIv, ← smul_add, smul_smul,
        show (v + I_θ v) + (I_θ v + v) = (2 : ℂ) • (v + I_θ v) by rw [two_smul]; abel,
        smul_smul, hhalf]; rfl,
    ContinuousLinearMap.ext fun v ↦ by
      change (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (v - I_θ v) - I_θ ((2⁻¹ : ℂ) • (v - I_θ v))) = _
      rw [map_smul, map_sub, hIv, ← smul_sub, smul_smul,
        show (v - I_θ v) - (I_θ v - v) = (2 : ℂ) • (v - I_θ v) by
          rw [smul_sub, two_smul, two_smul]; abel, smul_smul, hhalf]; rfl,
    ContinuousLinearMap.ext fun v ↦ by
      change (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (v - I_θ v) + I_θ ((2⁻¹ : ℂ) • (v - I_θ v))) = 0
      rw [map_smul, map_sub, hIv, ← smul_add, smul_smul,
        show (v - I_θ v) + (I_θ v - v) = 0 by abel, smul_zero],
    ContinuousLinearMap.ext fun v ↦ by
      change (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (v + I_θ v) - I_θ ((2⁻¹ : ℂ) • (v + I_θ v))) = 0
      rw [map_smul, map_add, hIv, ← smul_sub, smul_smul,
        show (v + I_θ v) - (I_θ v + v) = 0 by abel, smul_zero]⟩

/-- **Sign-Parity Decomposition of `twistedChar` and `twistedTraceEval`** with identity-trace
equations $\mathrm{tr}(P_+) - \mathrm{tr}(P_-) = \chi_{\pi, I_\theta}(1)$ and
$\mathrm{tr}(P_+) + \mathrm{tr}(P_-) = \dim_{\mathbb{C}} H$. -/
theorem twistedTraceEval_eq_parity_sub [Fintype G] [FiniteDimensional ℂ H]
    (π : ContRepresentation ℂ G H) (I_θ : H →L[ℂ] H) (f : G → ℂ) :
    (∀ g : G, twistedChar π I_θ g =
      LinearMap.trace ℂ H ((π g).comp (twistedParityProjPos I_θ)).toLinearMap -
        LinearMap.trace ℂ H ((π g).comp (twistedParityProjNeg I_θ)).toLinearMap) ∧
    twistedTraceEval π I_θ f =
      LinearMap.trace ℂ H (((∑ g : G, f g • π g).comp (twistedParityProjPos I_θ)).toLinearMap) -
        LinearMap.trace ℂ H
          (((∑ g : G, f g • π g).comp (twistedParityProjNeg I_θ)).toLinearMap) ∧
    LinearMap.trace ℂ H (twistedParityProjPos I_θ).toLinearMap -
        LinearMap.trace ℂ H (twistedParityProjNeg I_θ).toLinearMap = twistedChar π I_θ 1 ∧
    LinearMap.trace ℂ H (twistedParityProjPos I_θ).toLinearMap +
        LinearMap.trace ℂ H (twistedParityProjNeg I_θ).toLinearMap =
      (Module.finrank ℂ H : ℂ) := by
  have hsub : ∀ T : H →L[ℂ] H, LinearMap.trace ℂ H (T.comp I_θ).toLinearMap =
      LinearMap.trace ℂ H (T.comp (twistedParityProjPos I_θ)).toLinearMap -
        LinearMap.trace ℂ H (T.comp (twistedParityProjNeg I_θ)).toLinearMap := fun T ↦ by
    conv_lhs => rw [← (twistedParityProj_add_sub I_θ).2, ContinuousLinearMap.comp_sub]
    exact map_sub (LinearMap.trace ℂ H) _ _
  refine ⟨fun g ↦ hsub (π g), hsub _, ?_, ?_⟩
  · unfold twistedChar
    rw [hsub (π 1), map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      ContinuousLinearMap.id_comp]
  · rw [← map_add]
    change LinearMap.trace ℂ H (twistedParityProjPos I_θ + twistedParityProjNeg I_θ).toLinearMap = _
    rw [(twistedParityProj_add_sub I_θ).1]; exact LinearMap.trace_id ℂ H

end TwistedTraceFunctional

/-! ### 2. Twisted Schur Orthogonality Relations and Swapped-Pair Cancellation -/

section TwistedOrthogonalityAndSwapPairs

private lemma hsIrred_of_topIrred {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H}
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π) :
    PlancherelFormalDegree.HilbertSchurLemma.IsTopologicallyIrreducible π :=
  ⟨hirr.nontrivial, fun W hW ↦ hirr.eq_bot_or_eq_top W hW.1 hW.2⟩

private lemma nonempty_unitaryEquiv_of_nonempty_equiv {G H₁ H₂ : Type*} [Group G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : π₁.IsUnitary) (h₂ : π₂.IsUnitary)
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    (he : Nonempty (ContRepresentation.Equiv π₁ π₂)) :
    Nonempty (PlancherelFormalDegree.HilbertSchurLemma.UnitaryEquiv π₁ π₂) := by
  obtain ⟨φ⟩ := he
  exact (PlancherelFormalDegree.HilbertSchurLemma.unitary_schur_dichotomy h₁ h₂
      (hsIrred_of_topIrred hirr₁) (hsIrred_of_topIrred hirr₂)
      φ.toContinuousLinearEquiv.toContinuousLinearMap φ.isIntertwining).elim
    (fun h0 ↦ by
      have _ : Nontrivial H₁ := hirr₁.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : H₁)
      exact False.elim (hv (φ.toContinuousLinearEquiv.injective
        ((congrArg (fun L : H₁ →L[ℂ] H₂ ↦ L v) h0).trans (map_zero _).symm))))
    (fun ⟨_, _, hne⟩ ↦ hne)

private def rankOneCLM {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] (v₁ : H₁) (v₂ : H₂) : H₁ →L[ℂ] H₂ :=
  (innerSL ℂ v₁).smulRight v₂

private lemma trace_rankOneCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (v₁ v₂ : H) :
    LinearMap.trace ℂ H (rankOneCLM v₁ v₂).toLinearMap = ⟪v₁, v₂⟫_ℂ := by
  let b := stdOrthonormalBasis ℂ H
  rw [trace_eq_sum_orthonormalBasis b (rankOneCLM v₁ v₂)]
  have hterm : ∀ i, ⟪b i, rankOneCLM v₁ v₂ (b i)⟫_ℂ = ⟪b i, v₂⟫_ℂ * ⟪v₁, b i⟫_ℂ := fun i ↦ by
    change ⟪b i, ⟪v₁, b i⟫_ℂ • v₂⟫_ℂ = _; rw [inner_smul_right, mul_comm]
  simp_rw [hterm]
  rw [show (∑ i, ⟪b i, v₂⟫_ℂ * ⟪v₁, b i⟫_ℂ) = ⟪v₁, ∑ i, ⟪b i, v₂⟫_ℂ • b i⟫_ℂ by
    rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [inner_smul_right], b.sum_repr' v₂]

private def avgIntertwiner {G H₁ H₂ : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂)
    (A : H₁ →L[ℂ] H₂) : H₁ →L[ℂ] H₂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (π₂ g).comp (A.comp (π₁ g⁻¹))

private lemma avgIntertwiner_intertwines {G H₁ H₂ : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [NormedAddCommGroup H₂] [NormedSpace ℂ H₂]
    (π₁ : ContRepresentation ℂ G H₁) (π₂ : ContRepresentation ℂ G H₂)
    (A : H₁ →L[ℂ] H₂) (h : G) :
    (avgIntertwiner π₁ π₂ A).comp (π₁ h) = (π₂ h).comp (avgIntertwiner π₁ π₂ A) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [avgIntertwiner, ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sum,
    Finset.sum_apply, Pi.smul_apply, map_smul, map_sum]
  refine congrArg _ <| Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
  change π₂ g (A (π₁ g⁻¹ (π₁ h v))) = π₂ h (π₂ (h⁻¹ * g) (A (π₁ (h⁻¹ * g)⁻¹ v)))
  rw [show π₁ g⁻¹ (π₁ h v) = π₁ (g⁻¹ * h) v by change (π₁ g⁻¹ * π₁ h) v = _; rw [← map_mul],
    show π₂ h (π₂ (h⁻¹ * g) (A (π₁ (h⁻¹ * g)⁻¹ v))) =
      π₂ (h * (h⁻¹ * g)) (A (π₁ (h⁻¹ * g)⁻¹ v)) by
        change (π₂ h * π₂ (h⁻¹ * g)) _ = _; rw [← map_mul],
    mul_inv_cancel_left, _root_.mul_inv_rev, inv_inv]

private lemma trace_avgIntertwiner {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (π : ContRepresentation ℂ G H) (A : H →L[ℂ] H) :
    LinearMap.trace ℂ H (avgIntertwiner π π A).toLinearMap =
      LinearMap.trace ℂ H A.toLinearMap := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (avgIntertwiner π π A).toLinearMap =
        ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ((π g).comp (A.comp (π g⁻¹))).toLinearMap by
      ext v; simp [avgIntertwiner],
    map_smul, map_sum]
  have hterm : ∀ g : G, LinearMap.trace ℂ H ((π g).comp (A.comp (π g⁻¹))).toLinearMap =
      LinearMap.trace ℂ H A.toLinearMap := fun g ↦ by
    have hcancel : (π g⁻¹).comp (π g) = ContinuousLinearMap.id ℂ H := by
      rw [← ContinuousLinearMap.mul_def, ← map_mul, inv_mul_cancel, map_one]; rfl
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
      ← ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.comp_assoc, hcancel,
      ContinuousLinearMap.comp_id]
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ hcard _

private lemma inner_avgIntertwiner_rankOneCLM {G H₁ H₂ : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {π₁ : ContRepresentation ℂ G H₁} (h₁ : π₁.IsUnitary)
    (π₂ : ContRepresentation ℂ G H₂) (u₁ v₁ : H₁) (u₂ v₂ : H₂) :
    ⟪u₂, avgIntertwiner π₁ π₂ (rankOneCLM v₁ v₂) u₁⟫_ℂ =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, star ⟪u₁, π₁ g v₁⟫_ℂ * ⟪u₂, π₂ g v₂⟫_ℂ := by
  simp only [avgIntertwiner, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    inner_smul_right, inner_sum]
  exact congrArg ((Fintype.card G : ℂ)⁻¹ * ·) <| Finset.sum_congr rfl fun g _ ↦ by
    change ⟪u₂, π₂ g (⟪v₁, π₁ g⁻¹ u₁⟫_ℂ • v₂)⟫_ℂ = star ⟪u₁, π₁ g v₁⟫_ℂ * ⟪u₂, π₂ g v₂⟫_ℂ
    rw [map_smul, inner_smul_right, ← h₁.inner_map_left g v₁ u₁, RCLike.star_def, inner_conj_symm]

/-- Normalized $L^2(G)$ Hermitian inner product
$\langle \varphi, \psi \rangle_G = |G|^{-1} \sum_{g \in G} \overline{\varphi(g)} \psi(g)$. -/
def twistedCharInner {G : Type*} [Fintype G] (φ ψ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, star (φ g) * ψ g

private lemma twistedCharInner_neg_right {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (π : ContRepresentation ℂ G H) (I : H →L[ℂ] H) :
    twistedCharInner (twistedChar π I) (twistedChar π (-I)) =
      -twistedCharInner (twistedChar π I) (twistedChar π I) := by
  unfold twistedCharInner
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ <| Finset.sum_congr rfl fun g _ ↦ by rw [twistedChar_neg_intertwiner, mul_neg]

private lemma twistedCharInner_eq_sum_matrixCoeff {G H₁ H₂ : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
    (π₁ : ContRepresentation ℂ G H₁) (I₁ : H₁ →L[ℂ] H₁)
    (π₂ : ContRepresentation ℂ G H₂) (I₂ : H₂ →L[ℂ] H₂) :
    let b₁ := stdOrthonormalBasis ℂ H₁
    let b₂ := stdOrthonormalBasis ℂ H₂
    twistedCharInner (twistedChar π₁ I₁) (twistedChar π₂ I₂) =
      ∑ i, ∑ j, (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, star ⟪b₁ i, π₁ g (I₁ (b₁ i))⟫_ℂ * ⟪b₂ j, π₂ g (I₂ (b₂ j))⟫_ℂ := by
  intro b₁ b₂; unfold twistedCharInner twistedChar
  rw [show (∑ g : G, star (LinearMap.trace ℂ H₁ ((π₁ g).comp I₁).toLinearMap) *
        LinearMap.trace ℂ H₂ ((π₂ g).comp I₂).toLinearMap) =
        ∑ i, ∑ j, ∑ g : G, star ⟪b₁ i, π₁ g (I₁ (b₁ i))⟫_ℂ * ⟪b₂ j, π₂ g (I₂ (b₂ j))⟫_ℂ by
      simp_rw [fun g ↦ trace_eq_sum_orthonormalBasis b₁ ((π₁ g).comp I₁),
        fun g ↦ trace_eq_sum_orthonormalBasis b₂ ((π₂ g).comp I₂),
        star_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _

section FiniteGroupOrthogonality

variable {G H H₁ H₂ : Type*} [Group G] [Fintype G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]

/-- **Matrix-Coefficient Schur Orthogonality (Inequivalent Unitary Irreducibles)**: matrix
coefficients of inequivalent finite-dimensional unitary irreducible representations are
$L^2(G)$-orthogonal. -/
theorem unitary_matrixCoeff_orthogonality_inequiv
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : ∀ g : G, π₁ g ∈ unitary (H₁ →L[ℂ] H₁))
    (h₂ : ∀ g : G, π₂ g ∈ unitary (H₂ →L[ℂ] H₂))
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    (hempty : IsEmpty (ContRepresentation.Equiv π₁ π₂))
    (u₁ v₁ : H₁) (u₂ v₂ : H₂) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, star ⟪u₁, π₁ g v₁⟫_ℂ * ⟪u₂, π₂ g v₂⟫_ℂ = 0 := by
  have h₁u : π₁.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π₁).mpr h₁
  have h₂u : π₂.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π₂).mpr h₂
  rw [← inner_avgIntertwiner_rankOneCLM h₁u π₂ u₁ v₁ u₂ v₂]
  have hzero : avgIntertwiner π₁ π₂ (rankOneCLM v₁ v₂) = 0 :=
    PlancherelFormalDegree.HilbertSchurLemma.intertwiner_eq_zero_of_isEmpty_unitaryEquiv
      h₁u h₂u (hsIrred_of_topIrred hirr₁) (hsIrred_of_topIrred hirr₂)
      ⟨fun e ↦ hempty.false (ContRepresentation.Equiv.mk e.equiv.toContinuousLinearEquiv
        fun g ↦ ContinuousLinearMap.ext (e.map_apply g))⟩ _
      (avgIntertwiner_intertwines π₁ π₂ (rankOneCLM v₁ v₂))
  simp [hzero]

/-- **Matrix-Coefficient Schur Orthogonality (Self Case)**:
$|G|^{-1} \sum_g \overline{\langle u_1, \pi(g) v_1 \rangle} \langle u_2, \pi(g) v_2 \rangle =
(\dim H)^{-1} \langle v_1, v_2 \rangle \langle u_2, u_1 \rangle$. -/
theorem unitary_matrixCoeff_orthogonality_self {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π) (u₁ v₁ u₂ v₂ : H) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, star ⟪u₁, π g v₁⟫_ℂ * ⟪u₂, π g v₂⟫_ℂ =
      (Module.finrank ℂ H : ℂ)⁻¹ * ⟪v₁, v₂⟫_ℂ * ⟪u₂, u₁⟫_ℂ := by
  have hπu : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hπ
  have _ : Nontrivial H := hirr.nontrivial
  have hdim_ne : (Module.finrank ℂ H : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := H)).ne'
  obtain ⟨c, hc, _⟩ :=
    PlancherelFormalDegree.HilbertSchurLemma.unitary_schur_scalar_of_topologicallyIrreducible
      hπu (hsIrred_of_topIrred hirr) (avgIntertwiner π π (rankOneCLM v₁ v₂))
      (avgIntertwiner_intertwines π π (rankOneCLM v₁ v₂))
  have htr : c * (Module.finrank ℂ H : ℂ) = ⟪v₁, v₂⟫_ℂ := by
    have h1 := trace_avgIntertwiner π (rankOneCLM v₁ v₂)
    rw [hc, trace_rankOneCLM] at h1
    change LinearMap.trace ℂ H (c • LinearMap.id) = ⟪v₁, v₂⟫_ℂ at h1
    rwa [map_smul, LinearMap.trace_id, smul_eq_mul] at h1
  rw [← inner_avgIntertwiner_rankOneCLM hπu π u₁ v₁ u₂ v₂, hc,
    show c = (Module.finrank ℂ H : ℂ)⁻¹ * ⟪v₁, v₂⟫_ℂ by
      rw [← htr, mul_comm c, inv_mul_cancel_left₀ hdim_ne]]
  exact inner_smul_right _ _ _

/-- **Self-Representation Twisted Character Inner Product Trace Formula**:
$\langle \chi_{\pi, I_1}, \chi_{\pi, I_2} \rangle_G = (\dim H)^{-1} \mathrm{tr}(I_1^* \circ I_2)$.
-/
theorem twistedChar_orthogonality_self_trace {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π) (I₁ I₂ : H →L[ℂ] H) :
    twistedCharInner (twistedChar π I₁) (twistedChar π I₂) =
      (Module.finrank ℂ H : ℂ)⁻¹ *
        LinearMap.trace ℂ H ((ContinuousLinearMap.adjoint I₁).comp I₂).toLinearMap := by
  let b := stdOrthonormalBasis ℂ H
  rw [twistedCharInner_eq_sum_matrixCoeff π I₁ π I₂,
    Finset.sum_congr rfl fun i _ ↦ show (∑ j, (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, star ⟪b i, π g (I₁ (b i))⟫_ℂ * ⟪b j, π g (I₂ (b j))⟫_ℂ) =
      (Module.finrank ℂ H : ℂ)⁻¹ * ⟪b i, (ContinuousLinearMap.adjoint I₁).comp I₂ (b i)⟫_ℂ by
      simp_rw [unitary_matrixCoeff_orthogonality_self hπ hirr (b i) (I₁ (b i))]
      rw [Finset.sum_eq_single i]
      · simp only [orthonormal_iff_ite.mp b.orthonormal i i, ↓reduceIte, mul_one,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      · intro j _ hji
        simp only [orthonormal_iff_ite.mp b.orthonormal j i, hji, ↓reduceIte, mul_zero]
      · intro hi; exact False.elim (hi (Finset.mem_univ i)),
    ← Finset.mul_sum, ← trace_eq_sum_orthonormalBasis b ((ContinuousLinearMap.adjoint I₁).comp I₂)]

private lemma twistedChar_inner_self_unitary {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {I : H →L[ℂ] H} (hIu : I ∈ unitary (H →L[ℂ] H)) :
    twistedCharInner (twistedChar π I) (twistedChar π I) = 1 := by
  have _ : Nontrivial H := hirr.nontrivial
  have hdim_ne : (Module.finrank ℂ H : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := H)).ne'
  rw [twistedChar_orthogonality_self_trace hπ hirr I I,
    show (ContinuousLinearMap.adjoint I).comp I = ContinuousLinearMap.id ℂ H by
      rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
        Unitary.star_mul_self_of_mem hIu]; rfl]
  change (Module.finrank ℂ H : ℂ)⁻¹ * LinearMap.trace ℂ H LinearMap.id = 1
  rw [LinearMap.trace_id, inv_mul_cancel₀ hdim_ne]

/-- **Twisted Character Orthogonality Relations** (Arthur–Clozel 1989, Ch. 2; Labesse 1999, Ch. 3):
for finite-dimensional unitary irreducible $\theta$-stable representations $(\pi_1, I_1)$ and
$(\pi_2, I_2)$ with involutive unitary $\theta$-intertwiners:
1. if $\pi_1 \not\simeq \pi_2$, then $\langle \chi_{\pi_1, I_1}, \chi_{\pi_2, I_2} \rangle_G = 0$;
2. if $\pi_1 \simeq \pi_2$, then $\langle \chi_{\pi_1, I_1}, \chi_{\pi_2, I_2} \rangle_G \in
   \{+1, -1\}$. -/
theorem twistedChar_orthogonality {θ : G ≃* G}
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : ∀ g : G, π₁ g ∈ unitary (H₁ →L[ℂ] H₁))
    (h₂ : ∀ g : G, π₂ g ∈ unitary (H₂ →L[ℂ] H₂))
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    {I₁ : H₁ →L[ℂ] H₁} {I₂ : H₂ →L[ℂ] H₂}
    (hI₁ : IsInvolutiveUnitaryTwistedIntertwiner π₁ θ I₁)
    (hI₂ : IsInvolutiveUnitaryTwistedIntertwiner π₂ θ I₂) :
    (IsEmpty (ContRepresentation.Equiv π₁ π₂) →
      twistedCharInner (twistedChar π₁ I₁) (twistedChar π₂ I₂) = 0) ∧
    (Nonempty (ContRepresentation.Equiv π₁ π₂) →
      twistedCharInner (twistedChar π₁ I₁) (twistedChar π₂ I₂) = 1 ∨
        twistedCharInner (twistedChar π₁ I₁) (twistedChar π₂ I₂) = -1) := by
  refine ⟨fun hempty ↦ ?_, fun hne ↦ ?_⟩
  · rw [twistedCharInner_eq_sum_matrixCoeff π₁ I₁ π₂ I₂]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      unitary_matrixCoeff_orthogonality_inequiv h₁ h₂ hirr₁ hirr₂ hempty _ _ _ _
  · obtain ⟨e⟩ := nonempty_unitaryEquiv_of_nonempty_equiv
      ((ContRepresentation.isUnitary_iff_mem_unitary π₁).mpr h₁)
      ((ContRepresentation.isUnitary_iff_mem_unitary π₂).mpr h₂) hirr₁ hirr₂ hne
    let I₂' : H₁ →L[ℂ] H₁ := e.equiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (I₂.comp e.equiv.toContinuousLinearEquiv.toContinuousLinearMap)
    have hI₂'_sq : I₂'.comp I₂' = ContinuousLinearMap.id ℂ H₁ := ContinuousLinearMap.ext fun v ↦ by
      have hsq := DFunLike.congr_fun hI₂.2.1 (e.equiv v)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hsq
      change e.equiv.symm (I₂ (e.equiv (e.equiv.symm (I₂ (e.equiv v))))) = v
      rw [e.equiv.apply_symm_apply, hsq, e.equiv.symm_apply_apply]
    have hI₂'_sa : IsSelfAdjoint I₂' := by
      rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
        ContinuousLinearMap.eq_adjoint_iff]; intro v w
      change ⟪e.equiv.symm (I₂ (e.equiv v)), w⟫_ℂ = ⟪v, e.equiv.symm (I₂ (e.equiv w))⟫_ℂ
      rw [← e.equiv.inner_map_map, e.equiv.apply_symm_apply,
        ← e.equiv.inner_map_map v, e.equiv.apply_symm_apply]
      have hI₂_adj : ContinuousLinearMap.adjoint I₂ = I₂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact hI₂.isSelfAdjoint.star_eq
      simpa only [hI₂_adj] using
        (ContinuousLinearMap.adjoint_inner_right I₂ (e.equiv v) (e.equiv w)).symm
    have hI₂'_inv : IsInvolutiveUnitaryTwistedIntertwiner π₁ θ I₂' :=
      ⟨(mem_unitary_iff_isSelfAdjoint_of_comp_self_eq_id hI₂'_sq).mpr hI₂'_sa, hI₂'_sq,
        fun g ↦ ContinuousLinearMap.ext fun v ↦ e.equiv.injective <| by
          change e.equiv (e.equiv.symm (I₂ (e.equiv (π₁ g v)))) =
            e.equiv (π₁ (θ g) (e.equiv.symm (I₂ (e.equiv v))))
          rw [e.equiv.apply_symm_apply, e.map_apply g v, e.map_apply (θ g),
            e.equiv.apply_symm_apply]; exact DFunLike.congr_fun (hI₂.2.2 g) (e.equiv v)⟩
    have hself := twistedChar_inner_self_unitary h₁ hirr₁ hI₁.1
    rw [show twistedChar π₂ I₂ = twistedChar π₁ I₂' from funext fun g ↦
      (twistedChar_eq_of_equiv e.equiv.toContinuousLinearEquiv
        (fun x ↦ ContinuousLinearMap.ext (e.map_apply x))
        (ContinuousLinearMap.ext fun v ↦ by
          change e.equiv (e.equiv.symm (I₂ (e.equiv v))) = I₂ (e.equiv v)
          rw [e.equiv.apply_symm_apply]) g).symm]
    rcases eq_or_eq_neg_of_involutiveUnitaryTwistedIntertwiner h₁ hirr₁ hI₁ hI₂'_inv with h | h
    · exact Or.inl (h ▸ hself)
    · exact Or.inr (by rw [h, twistedCharInner_neg_right, hself])

/-- **Unit $L^2$-Norm and Non-Vanishing of Irreducible $\theta$-Stable Twisted Characters**:
$\langle \chi_{\pi, I_\theta}, \chi_{\pi, I_\theta} \rangle_G = 1$, hence $\exists g,\;
\chi_{\pi, I_\theta}(g) \neq 0$. -/
theorem twistedChar_normSq_eq_one {θ : G ≃* G} {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {I_θ : H →L[ℂ] H} (hI : IsInvolutiveUnitaryTwistedIntertwiner π θ I_θ) :
    twistedCharInner (twistedChar π I_θ) (twistedChar π I_θ) = 1 ∧
      ∃ g : G, twistedChar π I_θ g ≠ 0 := by
  have hnorm := twistedChar_inner_self_unitary hπ hirr hI.1
  exact ⟨hnorm, by
    by_contra hall; push Not at hall
    exact one_ne_zero (hnorm.symm.trans (by unfold twistedCharInner; simp [hall]))⟩

/-- Finite-group twisted pseudocoefficient
$f_{\pi, I_\theta}(g) = |G|^{-1} \overline{\chi_{\pi, I_\theta}(g)}$. -/
def twistedPseudocoeff (π : ContRepresentation ℂ G H) (I_θ : H →L[ℂ] H) : G → ℂ :=
  fun g ↦ (Fintype.card G : ℂ)⁻¹ * star (twistedChar π I_θ g)

/-- **Twisted Pseudocoefficient Spectral Isolation**: `twistedPseudocoeff π₁ I₁` evaluates to $1$
on $(\pi_1, I_1)$ and to $0$ on every inequivalent unitary irreducible $(\pi_2, I_2)$. -/
theorem twistedTraceEval_pseudocoeff {θ : G ≃* G}
    {π₁ : ContRepresentation ℂ G H₁} {π₂ : ContRepresentation ℂ G H₂}
    (h₁ : ∀ g : G, π₁ g ∈ unitary (H₁ →L[ℂ] H₁)) (h₂ : ∀ g : G, π₂ g ∈ unitary (H₂ →L[ℂ] H₂))
    (hirr₁ : TopologicalGroup.IsTopologicallyIrreducible π₁)
    (hirr₂ : TopologicalGroup.IsTopologicallyIrreducible π₂)
    {I₁ : H₁ →L[ℂ] H₁} {I₂ : H₂ →L[ℂ] H₂}
    (hI₁ : IsInvolutiveUnitaryTwistedIntertwiner π₁ θ I₁)
    (hI₂ : IsInvolutiveUnitaryTwistedIntertwiner π₂ θ I₂) :
    twistedTraceEval π₁ I₁ (twistedPseudocoeff π₁ I₁) = 1 ∧
    (IsEmpty (ContRepresentation.Equiv π₁ π₂) →
      twistedTraceEval π₂ I₂ (twistedPseudocoeff π₁ I₁) = 0) := by
  have hmul : ∀ φ : G → ℂ, ∑ g : G, twistedPseudocoeff π₁ I₁ g * φ g =
      twistedCharInner (twistedChar π₁ I₁) φ := fun φ ↦ by
    rw [twistedCharInner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by unfold twistedPseudocoeff; ring
  simp only [twistedTraceEval_eq_twistedCharTrace, twistedCharTrace, hmul]
  exact ⟨(twistedChar_normSq_eq_one h₁ hirr₁ hI₁).1,
    (twistedChar_orthogonality h₁ h₂ hirr₁ hirr₂ hI₁ hI₂).1⟩

end FiniteGroupOrthogonality

/-! #### Swapped-Pair Representation $(\pi \oplus \pi^\theta, I_{\mathrm{swap}})$ Cancellation -/

/-- $\theta$-swapped representation pair $\pi \oplus \pi^\theta$ on $H \times H$ via
$(v, w) \mapsto (\pi(g) v, \pi(\theta(g)) w)$. -/
def swapPairContRep {G H : Type*} [Group G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    (θ : G ≃* G) (π : ContRepresentation ℂ G H) : ContRepresentation ℂ G (H × H) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (π g).prodMap (π (θ g))
      map_one' := ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
      map_mul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
        Prod.ext (by simp [map_mul]) (by simp [map_mul]) }

/-- Canonical coordinate-swap involution $I_{\mathrm{swap}}(v, w) = (w, v)$ on $H \times H$. -/
def swapPairIntertwiner {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (H × H) →L[ℂ] (H × H) :=
  (ContinuousLinearEquiv.prodComm ℂ H H).toContinuousLinearMap

/-- Involutivity and $\theta$-intertwining of `swapPairIntertwiner` on `swapPairContRep θ π`. -/
theorem isTwistedIntertwiner_swapPairIntertwiner {G H : Type*} [Group G]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {θ : G ≃* G} (hθ : Function.Involutive θ) (π : ContRepresentation ℂ G H) :
    (swapPairIntertwiner (H := H)).comp swapPairIntertwiner = ContinuousLinearMap.id ℂ (H × H) ∧
    IsTwistedIntertwiner (swapPairContRep θ π) θ swapPairIntertwiner :=
  ⟨ContinuousLinearMap.ext fun _ ↦ Prod.ext rfl rfl,
    fun g ↦ ContinuousLinearMap.ext fun p ↦
      Prod.ext rfl (by change π g p.1 = π (θ (θ g)) p.1; rw [hθ g])⟩

/-- Pointwise vanishing of the twisted character of every swapped pair $(\pi \oplus \pi^\theta,
I_{\mathrm{swap}})$. -/
@[simp]
theorem twistedChar_swapPair_eq_zero {G H : Type*} [Group G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (θ : G ≃* G) (π : ContRepresentation ℂ G H) (g : G) :
    twistedChar (swapPairContRep θ π) swapPairIntertwiner g = 0 := by
  unfold twistedChar swapPairContRep swapPairIntertwiner
  exact trace_prodMap_comp_swap_clm (π g) (π (θ g))

/-- **Swapped-Pair Twisted Trace Cancellation** (Labesse 1999, Ch. 3; Labesse 2011, §4):
every swapped pair $(\pi \oplus \pi^\theta, I_{\mathrm{swap}})$ contributes identically $0$ to
`twistedTraceEval` for every test function $f : G \to \mathbb{C}$. -/
@[simp]
theorem twistedTrace_swapPair_eq_zero {G H : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    (θ : G ≃* G) (π : ContRepresentation ℂ G H) (f : G → ℂ) :
    twistedTraceEval (swapPairContRep θ π) swapPairIntertwiner f = 0 := by
  rw [twistedTraceEval_eq_twistedCharTrace, twistedCharTrace]
  exact Finset.sum_eq_zero fun g _ ↦ by rw [twistedChar_swapPair_eq_zero, mul_zero]

end TwistedOrthogonalityAndSwapPairs

/-! ### 3. Shintani–Kottwitz Norm Transfer, Twisted Orbital Regrouping, and Stabilization -/

section AbstractShintaniNorm

variable {G : Type*} [Group G]

/-- Abstract Shintani–Kottwitz base-change norm map $N_\theta(g) = g \cdot \theta(g)$. -/
@[expose]
def shintaniNorm (θ : G ≃* G) (g : G) : G :=
  g * θ g

/-- **Shintani–Kottwitz Norm Equivariance under `thetaConj`**: when $\theta$ is involutive,
$N_\theta(\theta(h)^{-1} g h) = \theta(h)^{-1} N_\theta(g) \theta(h)$. -/
theorem shintaniNorm_thetaConj {θ : G ≃* G} (hθ : Function.Involutive θ) (h g : G) :
    shintaniNorm θ (thetaConj θ h g) = (θ h)⁻¹ * shintaniNorm θ g * θ h := by
  simp only [shintaniNorm, thetaConj, map_mul, map_inv, hθ h, mul_assoc]
  rw [← mul_assoc h h⁻¹, mul_inv_cancel, one_mul]

/-- Compatibility of `shintaniNorm` and `thetaConj` with `TwistedOrbitalTransfer.kottwitzNorm`,
`twistedConj`, and `charpoly_normMatrix_twistedConj`. -/
theorem charpoly_normMatrix_thetaConj {n : ℕ} {R : Type*} [CommRing R]
    {σ : R ≃+* R} (hσ : Function.Involutive σ) {J : GL (Fin n) R}
    (hJ : (J.val.map σ)ᵀ = J.val) (h g : GL (Fin n) R) :
    shintaniNorm (twistedAut σ J) g = kottwitzNorm σ J g ∧
    thetaConj (twistedAut σ J) h g = twistedConj σ J (twistedAut σ J h)⁻¹ g ∧
    (normMatrix σ J (thetaConj (twistedAut σ J) h g)).charpoly = (normMatrix σ J g).charpoly := by
  have htc : thetaConj (twistedAut σ J) h g = twistedConj σ J (twistedAut σ J h)⁻¹ g := by
    rw [thetaConj, twistedConj_eq, map_inv, twistedAut_involutive hσ hJ h, inv_inv]
  exact ⟨(kottwitzNorm_eq σ J g).symm, htc, htc ▸ charpoly_normMatrix_twistedConj hσ hJ _ g⟩

/-- Well-defined Shintani–Kottwitz norm map `TwistedConjClasses θ → ConjClasses G`. -/
def shintaniNormClass {θ : G ≃* G} (hθ : Function.Involutive θ) :
    TwistedConjClasses θ → ConjClasses G :=
  twistedConjClassLift θ (fun g ↦ ConjClasses.mk (shintaniNorm θ g)) fun h g ↦ by
    rw [shintaniNorm_thetaConj hθ h g, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨θ h, by group⟩

/-- Evaluation of `shintaniNormClass` on `twistedConjClassMk θ g`. -/
@[simp]
theorem shintaniNormClass_mk {θ : G ≃* G} (hθ : Function.Involutive θ) (g : G) :
    shintaniNormClass hθ (twistedConjClassMk θ g) = ConjClasses.mk (shintaniNorm θ g) := by
  unfold shintaniNormClass; exact twistedConjClassLift_mk θ _ _ g

end AbstractShintaniNorm

section FiniteTwistedOrbitalFormula

variable {G : Type*} [Group G] [Fintype G]

/-- Normalized finite-group $\theta$-twisted orbital integral
$O_g^\theta(f) = |G|^{-1} \sum_{h \in G} f(\theta(h)^{-1} g h)$. -/
def twistedOrbitalIntegral (θ : G ≃* G) (f : G → ℂ) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ h : G, f (thetaConj θ h g)

/-- $\theta$-twisted conjugation invariance of `twistedOrbitalIntegral`. -/
theorem twistedOrbitalIntegral_thetaConj (θ : G ≃* G) (f : G → ℂ) (k g : G) :
    twistedOrbitalIntegral θ f (thetaConj θ k g) = twistedOrbitalIntegral θ f g := by
  unfold twistedOrbitalIntegral; congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun h ↦ by
    change f (thetaConj θ h (thetaConj θ k g)) = f (thetaConj θ (k * h) g)
    rw [thetaConj_mul_left]

private def twistedOrbitProdCentralizerEquiv (θ : G ≃* G) (g₀ : G) :
    {x : G // IsTwistedConj θ g₀ x} × twistedCentralizer θ g₀ ≃ G := by
  classical
  choose rep hrep using fun x : {x : G // IsTwistedConj θ g₀ x} ↦ x.2
  exact
    { toFun := fun p ↦ p.2.1 * rep p.1
      invFun := fun h ↦
        let x : {y : G // IsTwistedConj θ g₀ y} := ⟨thetaConj θ h g₀, ⟨h, rfl⟩⟩
        (x, ⟨h * (rep x)⁻¹, by
          change thetaConj θ (h * (rep x)⁻¹) g₀ = g₀
          have hrx : thetaConj θ (rep x) g₀ = thetaConj θ h g₀ := hrep x
          rw [thetaConj_mul_left, ← hrx, thetaConj_inv_cancel]⟩)
      left_inv := fun ⟨x, z⟩ ↦ by
        have hzx : thetaConj θ (z.1 * rep x) g₀ = x.1 := by
          have hz : thetaConj θ z.1 g₀ = g₀ := z.2
          rw [thetaConj_mul_left, hz, hrep x]
        have hx_eq : (⟨thetaConj θ (z.1 * rep x) g₀, ⟨z.1 * rep x, rfl⟩⟩ :
            {y : G // IsTwistedConj θ g₀ y}) = x := Subtype.ext hzx
        refine Prod.ext hx_eq (Subtype.ext ?_)
        change z.1 * rep x * (rep ⟨thetaConj θ (z.1 * rep x) g₀, _⟩)⁻¹ = z.1
        rw [hx_eq, mul_inv_cancel_right]
      right_inv := fun h ↦ by dsimp only; rw [inv_mul_cancel_right] }

/-- **Twisted Conjugacy Orbit-Stabilizer Cardinality Identity**:
$|[g_0]_\theta| \cdot |Z_G^\theta(g_0)| = |G|$. -/
theorem twistedOrbital_orbit_stabilizer_card (θ : G ≃* G) (g₀ : G)
    [Fintype {x : G // IsTwistedConj θ g₀ x}] [Fintype (twistedCentralizer θ g₀)] :
    Fintype.card {x : G // IsTwistedConj θ g₀ x} *
      Fintype.card (twistedCentralizer θ g₀) = Fintype.card G := by
  rw [← Fintype.card_prod]; exact Fintype.card_congr (twistedOrbitProdCentralizerEquiv θ g₀)

private lemma sum_twistedOrbit_eq_card_mul_orbital (θ : G ≃* G) (f : G → ℂ) (g₀ : G)
    [Fintype {x : G // IsTwistedConj θ g₀ x}] [Finite (twistedCentralizer θ g₀)] :
    ∑ x : {x : G // IsTwistedConj θ g₀ x}, f x.1 =
      (Fintype.card {x : G // IsTwistedConj θ g₀ x} : ℂ) * twistedOrbitalIntegral θ f g₀ := by
  classical
  have := Fintype.ofFinite (twistedCentralizer θ g₀)
  let e := twistedOrbitProdCentralizerEquiv θ g₀
  have hsum_G : (∑ h : G, f (thetaConj θ h g₀)) =
      (Fintype.card (twistedCentralizer θ g₀) : ℂ) *
        ∑ x : {x : G // IsTwistedConj θ g₀ x}, f x.1 := by
    have hpull : ∀ p : {x : G // IsTwistedConj θ g₀ x} × twistedCentralizer θ g₀,
        f (thetaConj θ (e p) g₀) = f p.1.1 := fun p ↦ by
      have h1 : thetaConj θ (e p) g₀ = p.1.1 :=
        congrArg Subtype.val (congrArg Prod.fst (e.left_inv p))
      rw [h1]
    rw [← Equiv.sum_comp e (fun h ↦ f (thetaConj θ h g₀))]
    simp_rw [hpull, Fintype.sum_prod_type_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horb : (Fintype.card {x : G // IsTwistedConj θ g₀ x} : ℂ) *
      (Fintype.card (twistedCentralizer θ g₀) : ℂ) = (Fintype.card G : ℂ) := by
    exact_mod_cast twistedOrbital_orbit_stabilizer_card θ g₀
  unfold twistedOrbitalIntegral; rw [hsum_G, ← mul_assoc, mul_comm _ (Fintype.card G : ℂ)⁻¹,
    mul_assoc, ← mul_assoc _ (Fintype.card (twistedCentralizer θ g₀) : ℂ), horb,
    inv_mul_cancel_left₀ hcard]

/-- **Twisted Class-Function Orbital Regrouping**:
$\sum_{g \in G} f(g) \Phi(g) = \sum_{c \in G / {\sim_\theta}} |c| \cdot O_c^\theta(f) \cdot
\Phi(c)$. -/
theorem twistedOrbital_sum_eq_sum_classes (θ : G ≃* G)
    [Fintype (TwistedConjClasses θ)]
    [∀ c : TwistedConjClasses θ, Fintype {x : G // twistedConjClassMk θ x = c}]
    (f : G → ℂ) {Φ : G → ℂ} (hΦ : ∀ h g : G, Φ (thetaConj θ h g) = Φ g) :
    ∑ g : G, f g * Φ g =
      ∑ c : TwistedConjClasses θ,
        (Fintype.card {x : G // twistedConjClassMk θ x = c} : ℂ) *
          twistedConjClassLift θ (twistedOrbitalIntegral θ f)
            (twistedOrbitalIntegral_thetaConj θ f) c *
          twistedConjClassLift θ Φ hΦ c := by
  classical
  let σ : (Σ c : TwistedConjClasses θ, {x : G // twistedConjClassMk θ x = c}) ≃ G :=
    Equiv.sigmaFiberEquiv (twistedConjClassMk θ)
  rw [← Fintype.sum_equiv σ (fun p ↦ f (σ p) * Φ (σ p)) (fun g ↦ f g * Φ g) (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  let g₀ : G := Quotient.out c
  have hmk : twistedConjClassMk θ g₀ = c := Quotient.out_eq' c
  rw [show (∑ x : {y : G // twistedConjClassMk θ y = c}, f (σ ⟨c, x⟩) * Φ (σ ⟨c, x⟩)) =
      (∑ x : {y : G // twistedConjClassMk θ y = c}, f x.1) * twistedConjClassLift θ Φ hΦ c by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦
      congrArg (f x.1 * ·) ((twistedConjClassLift_mk θ Φ hΦ x.1).symm.trans
        (congrArg (twistedConjClassLift θ Φ hΦ) x.2))]
  refine congrArg (· * twistedConjClassLift θ Φ hΦ c) ?_
  let eFiber : {y : G // twistedConjClassMk θ y = c} ≃ {y : G // IsTwistedConj θ g₀ y} :=
    Equiv.subtypeEquivRight fun y ↦ by rw [← hmk, eq_comm, twistedConjClassMk_eq_iff]
  rw [Fintype.sum_equiv eFiber (fun x ↦ f x.1) (fun y ↦ f y.1) fun _ ↦ rfl,
    Fintype.card_congr eFiber, ← hmk, twistedConjClassLift_mk,
    ← sum_twistedOrbit_eq_card_mul_orbital θ f g₀]

/-- **Finite-Level Twisted Orbital-to-Spectral Trace Identity** (Labesse 1999, Ch. 3; Arthur–Clozel
1989, Ch. 2): `twistedTraceEval π I_θ f` expands over `TwistedConjClasses θ` weighted by
`twistedOrbitalIntegral θ f` and `twistedChar π I_θ`. -/
theorem twistedTraceEval_eq_orbital_sum {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] {θ : G ≃* G} (hθ : Function.Involutive θ)
    [Fintype (TwistedConjClasses θ)]
    [∀ c : TwistedConjClasses θ, Fintype {x : G // twistedConjClassMk θ x = c}]
    {π : ContRepresentation ℂ G H} {I_θ : H →L[ℂ] H}
    (hI : IsTwistedIntertwiner π θ I_θ) (f : G → ℂ) :
    twistedTraceEval π I_θ f =
      ∑ c : TwistedConjClasses θ,
        (Fintype.card {x : G // twistedConjClassMk θ x = c} : ℂ) *
          twistedConjClassLift θ (twistedOrbitalIntegral θ f)
            (twistedOrbitalIntegral_thetaConj θ f) c *
          twistedConjClassLift θ (twistedChar π I_θ)
            (twistedChar_θConj_invariant hθ hI) c := by
  rw [twistedTraceEval_eq_twistedCharTrace, twistedCharTrace]
  exact twistedOrbital_sum_eq_sum_classes θ f (twistedChar_θConj_invariant hθ hI)

end FiniteTwistedOrbitalFormula

section StabilizedGeometricComparison

/-- Regular elliptic geometric side of the twisted trace formula over `sReg`. -/
def twistedGeometricTrace {NormClass : Type*} (sReg : Finset NormClass)
    (w TO : NormClass → ℂ) : ℂ :=
  ∑ γ ∈ sReg, w γ * TO γ

/-- Regular elliptic stabilized geometric side of the unitary trace formula over `sReg`. -/
def unitaryStableGeometricTrace {NormClass : Type*} (sReg : Finset NormClass)
    (w : NormClass → ℂ) {A : NormClass → Type*}
    [∀ γ, Fintype (A γ)] (O : ∀ γ, A γ → ℂ) : ℂ :=
  ∑ γ ∈ sReg, w γ * stableOrbitalIntegral (O γ)

/-- Regular elliptic $|A_\gamma|$-weighted rational base geometric trace of the unitary group. -/
def unitaryBaseGeometricTrace {NormClass : Type*} (sReg : Finset NormClass)
    (w : NormClass → ℂ) {A : NormClass → Type*}
    [∀ γ, CommGroup (A γ)] [∀ γ, Fintype (A γ)] (O : ∀ γ, A γ → ℂ) : ℂ :=
  ∑ γ ∈ sReg, w γ * ((Fintype.card (A γ) : ℂ) * O γ 1)

/-- **Matching Orbital Integrals Imply Geometric Trace Equality and Endoscopic Discrepancy**
(Kottwitz 1986; Labesse 1999, Ch. 4; Labesse 2011, §3): if `TO γ = stableOrbitalIntegral (O γ)`
for all `γ ∈ sReg`, then `twistedGeometricTrace sReg w TO = unitaryStableGeometricTrace sReg w O`,
and `unitaryBaseGeometricTrace sReg w O` differs from it by the exact sum of nontrivial endoscopic
$\kappa$-orbital integrals over $\kappa \neq 1$. -/
theorem twistedGeometricTrace_eq_unitaryGeometricTrace_of_matchingOrbitalIntegrals
    {NormClass : Type*} (sReg : Finset NormClass) (w TO : NormClass → ℂ)
    {A : NormClass → Type*} [∀ γ, CommGroup (A γ)] [∀ γ, Fintype (A γ)]
    [∀ γ, DecidableEq (A γ →* ℂˣ)] (O : ∀ γ, A γ → ℂ)
    (hmatch : ∀ γ ∈ sReg, TO γ = stableOrbitalIntegral (O γ)) :
    twistedGeometricTrace sReg w TO = unitaryStableGeometricTrace sReg w O ∧
    unitaryBaseGeometricTrace sReg w O =
      twistedGeometricTrace sReg w TO +
        ∑ γ ∈ sReg, w γ *
          ∑ κ ∈ (kottwitzDualFinset (A γ)).erase 1, kappaOrbitalIntegral (O γ) κ := by
  have hst : twistedGeometricTrace sReg w TO = unitaryStableGeometricTrace sReg w O :=
    Finset.sum_congr rfl fun γ hγ ↦ by rw [hmatch γ hγ]
  refine ⟨hst, ?_⟩
  unfold unitaryBaseGeometricTrace
  rw [hst, unitaryStableGeometricTrace, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hcard_ne : (Fintype.card (A γ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (Fintype.card (A γ) : ℂ) * O γ 1 = stableOrbitalIntegral (O γ) +
      ∑ κ ∈ (kottwitzDualFinset (A γ)).erase 1, kappaOrbitalIntegral (O γ) κ by
    rw [baseOrbitalIntegral_eq_stable_add_endoscopic (O γ), mul_add,
      mul_inv_cancel_left₀ hcard_ne, mul_inv_cancel_left₀ hcard_ne], mul_add]

end StabilizedGeometricComparison

/-! ### 4. Geometric-to-Spectral Base-Change Extraction via Artin–Dedekind and Arthur Packets -/

section BaseChangeSpectralExtraction

variable {Place NormClass UIdx TIdx SIdx : Type*} {splitting : Place → PlaceSplitting}
  {n : ℕ} {η : ℂˣ} {A : NormClass → Type*} [∀ γ, CommGroup (A γ)] [∀ γ, Fintype (A γ)]

/-- **Geometric-to-Spectral Base-Change Constituent Extraction** (Labesse 1999, Ch. 4; Labesse
2011, §§4–5; Arthur–Clozel 1989, Ch. 3): matching $\theta$-twisted and stable unitary orbital
integrals across every regular norm class, swapped-pair cancellation, and Artin–Dedekind spherical
Hecke isolation extract a nonzero $\theta$-self-dual discrete constituent
$j_0 \in t_{\mathrm{disc}}$ matching the base-change Satake family at every unramified place. -/
theorem exists_conjugateSelfDual_discrete_of_matchingOrbitalIntegrals
    (hη : η ^ 2 = 1) (sReg : Finset NormClass) (w : NormClass → ℂ)
    (uDisc : Finset UIdx) (tDisc : Finset TIdx) (pSwap : Finset SIdx)
    (uSatake : UIdx → UnitarySatakeFamily splitting n ℂ)
    (tSatake : TIdx → GLSatakeFamily splitting n ℂ)
    (c : UIdx → ℝ) (d : TIdx → ℂ)
    (hc_nonneg : ∀ i ∈ uDisc, 0 ≤ c i) {i₀ : UIdx} (hi₀ : i₀ ∈ uDisc) (hc_pos : 0 < c i₀)
    {Gsw : SIdx → Type*} [∀ k, Group (Gsw k)] [∀ k, Fintype (Gsw k)]
    {Hsw : SIdx → Type*} [∀ k, NormedAddCommGroup (Hsw k)] [∀ k, NormedSpace ℂ (Hsw k)]
    [∀ k, FiniteDimensional ℂ (Hsw k)]
    (θsw : ∀ k, Gsw k ≃* Gsw k) (πsw : ∀ k, ContRepresentation ℂ (Gsw k) (Hsw k))
    (O : GlobalSphericalHecke splitting n ℂ → ∀ γ, A γ → ℂ)
    (TO : GlobalSphericalHecke splitting n ℂ → NormClass → ℂ)
    (fsw : GlobalSphericalHecke splitting n ℂ → ∀ k, Gsw k → ℂ)
    (hU_tf : ∀ f : GlobalSphericalHecke splitting n ℂ,
      unitaryStableGeometricTrace sReg w (O f) =
        ∑ i ∈ uDisc, (c i : ℂ) *
          evalUnitaryHecke ℂ (uSatake i) (globalHeckeTransfer splitting n η f))
    (hGL_tf : ∀ f : GlobalSphericalHecke splitting n ℂ,
      twistedGeometricTrace sReg w (TO f) =
        (∑ j ∈ tDisc, d j * evalGLHecke ℂ (tSatake j) f) +
          ∑ k ∈ pSwap,
            twistedTraceEval (swapPairContRep (θsw k) (πsw k)) swapPairIntertwiner (fsw f k))
    (hmatch : ∀ f : GlobalSphericalHecke splitting n ℂ,
      ∀ γ ∈ sReg, TO f γ = stableOrbitalIntegral (O f γ)) :
    ∃ j₀ ∈ tDisc, d j₀ ≠ 0 ∧
      tSatake j₀ = globalUnramifiedBaseChange splitting n η (uSatake i₀) ∧
      IsGlobalConjugateSelfDual (tSatake j₀) ∧
      evalGLHecke ℂ (tSatake j₀) =
        (evalUnitaryHecke ℂ (uSatake i₀)).comp (globalHeckeTransfer splitting n η) ∧
      ∀ v : Place, tSatake j₀ v = localBaseChange n η (splitting v) (uSatake i₀ v) := by
  classical
  let s₀ := globalUnramifiedBaseChange splitting n η (uSatake i₀)
  have hiso := globalHecke_spectral_isolation_domain uDisc tDisc uSatake tSatake
    (fun i ↦ (c i : ℂ)) d (fun f ↦ by
      have hgeom := (twistedGeometricTrace_eq_unitaryGeometricTrace_of_matchingOrbitalIntegrals
        sReg w (TO f) (O f) (hmatch f)).1
      rw [← hU_tf f, ← hgeom, hGL_tf f,
        Finset.sum_eq_zero fun k _ ↦ twistedTrace_swapPair_eq_zero (θsw k) (πsw k) (fsw f k),
        add_zero]) s₀
  have hsum_pos : 0 < ∑ i ∈ uDisc.filter
      (fun i ↦ globalUnramifiedBaseChange splitting n η (uSatake i) = s₀), c i :=
    lt_of_lt_of_le hc_pos (Finset.single_le_sum
      (fun i hi ↦ hc_nonneg i (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mpr ⟨hi₀, rfl⟩))
  have hsum_ne : (∑ j ∈ tDisc.filter (fun j ↦ tSatake j = s₀), d j) ≠ 0 := by
    rw [← hiso, ← Complex.ofReal_sum]; exact Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  obtain ⟨j₀, hj₀_filt, hdj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  obtain ⟨hj₀_mem, hj₀_eq⟩ := Finset.mem_filter.mp hj₀_filt
  refine ⟨j₀, hj₀_mem, hdj₀_ne, hj₀_eq,
    hj₀_eq ▸ isGlobalConjugateSelfDual_globalUnramifiedBaseChange hη (uSatake i₀), ?_,
    fun v ↦ (congrFun hj₀_eq v).trans
      (globalUnramifiedBaseChange_apply splitting n η (uSatake i₀) v)⟩
  rw [hj₀_eq]; refine AlgHom.ext fun f ↦ ?_
  simpa only [evalUnitaryBaseChangeHecke_apply, AlgHom.comp_apply] using
    (AlgHom.congr_fun (evalUnitaryBaseChangeHecke_eq_evalGLHecke η (uSatake i₀)) f).symm

/-- **Arthur $L$-Packet Stable Fiber-Sum Identity and Base-Change Extraction**: when a unitary
discrete spectrum decomposes into an Arthur $L$-packet over $S_\psi = (\mathbb{Z}/2\mathbb{Z})^r$
sharing $u_0$ with multiplicities `packetMultiplicityProj T_end ε` plus complementary constituents
`uOther`, matching orbital integrals equate the twisted discrete fiber sum over
$\mathrm{BC}^\eta(u_0)$ with $T_{\mathrm{end}}(1)$; whenever $T_{\mathrm{end}}(1) \neq 0$, this
extracts a nonzero $L$-packet constituent $\varepsilon_0$ and a nonzero $\theta$-self-dual discrete
constituent $j_0$ matching $\mathrm{BC}^\eta(u_0)$ at every unramified place. -/
theorem exists_conjugateSelfDual_discrete_of_arthurPacket_matching
    {UOther : Type*} {r : ℕ} (hη : η ^ 2 = 1) (sReg : Finset NormClass) (w : NormClass → ℂ)
    (uOther : Finset UOther) (tDisc : Finset TIdx) (u₀ : UnitarySatakeFamily splitting n ℂ)
    (uSatake : UOther → UnitarySatakeFamily splitting n ℂ)
    (tSatake : TIdx → GLSatakeFamily splitting n ℂ)
    (T_end : (Fin r → Bool) → ℂ) (cOther : UOther → ℂ) (d : TIdx → ℂ)
    (hdisj : ∀ i ∈ uOther,
      globalUnramifiedBaseChange splitting n η (uSatake i) ≠
        globalUnramifiedBaseChange splitting n η u₀)
    (O : GlobalSphericalHecke splitting n ℂ → ∀ γ, A γ → ℂ)
    (TO : GlobalSphericalHecke splitting n ℂ → NormClass → ℂ)
    (hU_tf : ∀ f : GlobalSphericalHecke splitting n ℂ,
      unitaryStableGeometricTrace sReg w (O f) =
        (∑ ε : Fin r → Bool, packetMultiplicityProj T_end ε *
          evalUnitaryHecke ℂ u₀ (globalHeckeTransfer splitting n η f)) +
        ∑ i ∈ uOther, cOther i *
          evalUnitaryHecke ℂ (uSatake i) (globalHeckeTransfer splitting n η f))
    (hGL_tf : ∀ f : GlobalSphericalHecke splitting n ℂ,
      twistedGeometricTrace sReg w (TO f) = ∑ j ∈ tDisc, d j * evalGLHecke ℂ (tSatake j) f)
    (hmatch : ∀ f : GlobalSphericalHecke splitting n ℂ,
      ∀ γ ∈ sReg, TO f γ = stableOrbitalIntegral (O f γ))
    [DecidableEq (GLSatakeFamily splitting n ℂ)] :
    (∑ j ∈ tDisc.filter
        (fun j ↦ tSatake j = globalUnramifiedBaseChange splitting n η u₀), d j =
      T_end (fun _ ↦ false)) ∧
    (T_end (fun _ ↦ false) ≠ 0 →
      (∃ ε₀ : Fin r → Bool, packetMultiplicityProj T_end ε₀ ≠ 0) ∧
      ∃ j₀ ∈ tDisc, d j₀ ≠ 0 ∧
        tSatake j₀ = globalUnramifiedBaseChange splitting n η u₀ ∧
        IsGlobalConjugateSelfDual (tSatake j₀) ∧
        ∀ v : Place, tSatake j₀ v = localBaseChange n η (splitting v) (u₀ v)) := by
  classical
  let s₀ := globalUnramifiedBaseChange splitting n η u₀
  let uAll : Finset ((Fin r → Bool) ⊕ UOther) :=
    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ uOther.map ⟨Sum.inr, Sum.inr_injective⟩
  let uSatAll := Sum.elim (fun _ : Fin r → Bool ↦ u₀) uSatake
  let cAll := Sum.elim (packetMultiplicityProj T_end) cOther
  have hdisj_union : Disjoint
      (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset ((Fin r → Bool) ⊕ UOther))
      (uOther.map ⟨Sum.inr, Sum.inr_injective⟩) := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    rcases Finset.mem_map.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨_, _, h⟩; cases h
  have hiso := globalHecke_spectral_isolation_domain uAll tDisc uSatAll tSatake cAll d (fun f ↦ by
    have hgeom := (twistedGeometricTrace_eq_unitaryGeometricTrace_of_matchingOrbitalIntegrals
      sReg w (TO f) (O f) (hmatch f)).1
    rw [Finset.sum_union hdisj_union, Finset.sum_map, Finset.sum_map]
    simpa only [uSatAll, cAll, Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr] using
      (hU_tf f).symm.trans (hgeom.symm.trans (hGL_tf f))) s₀
  have hfilt : uAll.filter (fun x ↦ globalUnramifiedBaseChange splitting n η (uSatAll x) = s₀) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    simp only [uAll, Finset.mem_filter, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun ⟨hx, heq⟩ ↦ hx.elim (fun ⟨ε, h⟩ ↦ ⟨ε, h⟩)
      (fun ⟨i, hi, h⟩ ↦ by subst h; exact False.elim (hdisj i hi heq)),
      fun ⟨ε, hε⟩ ↦ ⟨Or.inl ⟨ε, hε⟩, by subst hε; rfl⟩⟩
  rw [hfilt, Finset.sum_map] at hiso
  have hfib : ∑ j ∈ tDisc.filter (fun j ↦ tSatake j = s₀), d j = T_end (fun _ ↦ false) := by
    simpa only [cAll, Function.Embedding.coeFn_mk, Sum.elim_inl,
      packetMultiplicityProj_sum_eq_stable T_end] using hiso.symm
  refine ⟨hfib, fun hstab_ne ↦ ?_⟩
  obtain ⟨ε₀, _, hε₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rwa [packetMultiplicityProj_sum_eq_stable] :
      (∑ ε : Fin r → Bool, packetMultiplicityProj T_end ε) ≠ 0)
  obtain ⟨j₀, hj₀_filt, hdj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hfib.symm ▸ hstab_ne)
  obtain ⟨hj₀_mem, hj₀_eq⟩ := Finset.mem_filter.mp hj₀_filt
  exact ⟨⟨ε₀, hε₀⟩, j₀, hj₀_mem, hdj₀, hj₀_eq,
    hj₀_eq ▸ isGlobalConjugateSelfDual_globalUnramifiedBaseChange hη u₀,
    fun v ↦ (congrFun hj₀_eq v).trans (globalUnramifiedBaseChange_apply splitting n η u₀ v)⟩

end BaseChangeSpectralExtraction

/-! ### 5. Concrete $\mathbb{Z}/2$-Twisted Realizations ($C_3$, $S_3$) and Sharpness -/

section ConcreteRealizationsAndSharpness

/-- Inversion involution $x \mapsto x^{-1}$ on $\mathbb{Z} / 3\mathbb{Z}$. -/
def zmodThreeInvAut : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by rw [_root_.mul_inv_rev, mul_comm]

/-- Primitive complex cube root of unity $\zeta_3 = (-1 + i \sqrt{3}) / 2$. -/
def zetaThree : ℂ :=
  ((-1 : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2

private lemma zetaThree_props :
    zetaThree * star zetaThree = 1 ∧ zetaThree ^ 3 = 1 ∧
      zetaThree ^ 2 ≠ 1 ∧ zetaThree ≠ zetaThree ^ 2 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hstar : star zetaThree = ((-1 : ℂ) - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
    unfold zetaThree
    rw [Complex.star_def, map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.conj_ofNat]; ring
  have h2 : zetaThree ^ 2 = ((-1 : ℂ) - Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 := by
    unfold zetaThree; ring_nf; rw [Complex.I_sq, hsq]; ring
  have h3 : zetaThree ^ 3 = 1 := by
    rw [pow_succ, h2, zetaThree]; ring_nf; rw [Complex.I_sq, hsq]; norm_num
  have hsq_ne1 : zetaThree ^ 2 ≠ 1 := fun h ↦ by
    have h1 : zetaThree = 1 := by have h3' := h3; rwa [pow_succ, h, one_mul] at h3'
    have hre := congrArg Complex.re h1
    simp only [zetaThree, Complex.div_ofNat_re, Complex.add_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre
    norm_num at hre
  refine ⟨by rw [hstar, zetaThree]; ring_nf; rw [Complex.I_sq, hsq]; norm_num, h3, hsq_ne1,
    fun h ↦ hsq_ne1 ?_⟩
  have hmul : zetaThree * zetaThree ^ 2 = zetaThree ^ 3 := by ring
  rw [← h, h3] at hmul; simpa [sq] using hmul

private lemma isTopologicallyIrreducible_complex_oneDim {G : Type*} [Group G]
    (π : ContRepresentation ℂ G ℂ) : TopologicalGroup.IsTopologicallyIrreducible π where
  nontrivial := inferInstance
  eq_bot_or_eq_top W _ _ := by
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rw [Submodule.eq_top_iff']; intro x
      rw [show x = (x * v⁻¹) • v by simp [smul_eq_mul, inv_mul_cancel_right₀ hv0]]
      exact W.smul_mem _ hvW

private lemma smulId_mem_unitary_complex {z : ℂ} (hz : z * star z = 1) :
    z • ContinuousLinearMap.id ℂ ℂ ∈ unitary (ℂ →L[ℂ] ℂ) :=
  Unitary.smul_mem_of_mem
    ((Unitary.mem_iff.mpr ⟨by rw [mul_comm]; exact hz, hz⟩) : z ∈ unitary ℂ)
    (unitary (ℂ →L[ℂ] ℂ)).one_mem

/-- Trivial $1$-dimensional unitary representation of $\mathbb{Z}/3\mathbb{Z}$ on $\mathbb{C}$. -/
def zmodThreeTrivRep : ContRepresentation ℂ (Multiplicative (ZMod 3)) ℂ :=
  ContRepresentation.ofMonoidHom 1

/-- Nontrivial cube-root character $\omega(k) = \zeta_3^k$ of $\mathbb{Z}/3\mathbb{Z}$ on
$\mathbb{C}$. -/
def zmodThreeOmegaRep : ContRepresentation ℂ (Multiplicative (ZMod 3)) ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun x ↦ (zetaThree ^ (Multiplicative.toAdd x).val) • ContinuousLinearMap.id ℂ ℂ
      map_one' := ContinuousLinearMap.ext fun _ ↦ by simp
      map_mul' := fun x y ↦ ContinuousLinearMap.ext fun v ↦ by
        change zetaThree ^ (Multiplicative.toAdd (x * y)).val * v =
          zetaThree ^ (Multiplicative.toAdd x).val * (zetaThree ^ (Multiplicative.toAdd y).val * v)
        have hpow : ∀ n : ℕ, zetaThree ^ (n % 3) = zetaThree ^ n := fun n ↦ by
          conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, zetaThree_props.2.1,
            one_pow, one_mul]
        rw [toAdd_mul, ZMod.val_add, hpow, pow_add]; ring }

/-- **Concrete $\mathbb{Z}/2$-Twisted Character Realization on $\mathbb{Z}/3\mathbb{Z}$**:
with $\theta(x) = x^{-1}$, the $\theta$-fixed trivial character gives inner products $+1$ and
$-1$, whereas $\omega^\theta \neq \omega$ and the swapped pair
$(\omega \oplus \omega^\theta, I_{\mathrm{swap}})$ cancels identically to $0$. -/
theorem zmodThree_twistedChar_fixed_vs_swapPair :
    IsInvolutiveUnitaryTwistedIntertwiner zmodThreeTrivRep zmodThreeInvAut
      (ContinuousLinearMap.id ℂ ℂ) ∧
    IsInvolutiveUnitaryTwistedIntertwiner zmodThreeTrivRep zmodThreeInvAut
      (-ContinuousLinearMap.id ℂ ℂ) ∧
    twistedCharInner (twistedChar zmodThreeTrivRep (ContinuousLinearMap.id ℂ ℂ))
      (twistedChar zmodThreeTrivRep (ContinuousLinearMap.id ℂ ℂ)) = 1 ∧
    twistedCharInner (twistedChar zmodThreeTrivRep (ContinuousLinearMap.id ℂ ℂ))
      (twistedChar zmodThreeTrivRep (-ContinuousLinearMap.id ℂ ℂ)) = -1 ∧
    twistContRep zmodThreeInvAut zmodThreeOmegaRep ≠ zmodThreeOmegaRep ∧
    IsTwistedIntertwiner (swapPairContRep zmodThreeInvAut zmodThreeOmegaRep)
      zmodThreeInvAut swapPairIntertwiner ∧
    (∀ f : Multiplicative (ZMod 3) → ℂ,
      twistedTraceEval (swapPairContRep zmodThreeInvAut zmodThreeOmegaRep)
        swapPairIntertwiner f = 0) := by
  have hinv_z3 : Function.Involutive zmodThreeInvAut := fun x ↦ inv_inv x
  have hIpos : IsInvolutiveUnitaryTwistedIntertwiner zmodThreeTrivRep zmodThreeInvAut
      (ContinuousLinearMap.id ℂ ℂ) := ⟨(unitary _).one_mem, rfl, fun _ ↦ rfl⟩
  have hself := (twistedChar_normSq_eq_one (fun _ ↦ (unitary _).one_mem)
    (isTopologicallyIrreducible_complex_oneDim zmodThreeTrivRep) hIpos).1
  refine ⟨hIpos, hIpos.neg, hself, by rw [twistedCharInner_neg_right, hself], fun h ↦ ?_,
    (isTwistedIntertwiner_swapPairIntertwiner hinv_z3 zmodThreeOmegaRep).2,
    twistedTrace_swapPair_eq_zero zmodThreeInvAut zmodThreeOmegaRep⟩
  have happ := congrArg (fun ρ : ContRepresentation ℂ (Multiplicative (ZMod 3)) ℂ ↦
    ρ (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℂ)) h
  change (zetaThree ^ ((-1 : ZMod 3).val)) * 1 = (zetaThree ^ ((1 : ZMod 3).val)) * 1 at happ
  rw [show (1 : ZMod 3).val = 1 from rfl, show (-1 : ZMod 3).val = 2 from rfl,
    mul_one, mul_one, pow_one] at happ
  exact zetaThree_props.2.2.2 happ.symm

/-- Conjugation involution $g \mapsto (0\;1)\, g\, (0\;1)^{-1}$ on $S_3$. -/
def s3SwapConjAut : Equiv.Perm (Fin 3) ≃* Equiv.Perm (Fin 3) :=
  MulAut.conj (Equiv.swap (0 : Fin 3) 1)

/-- Trivial $1$-dimensional unitary representation of $S_3$ on $\mathbb{C}$. -/
def s3TrivRep : ContRepresentation ℂ (Equiv.Perm (Fin 3)) ℂ :=
  ContRepresentation.ofMonoidHom 1

/-- Sign $1$-dimensional unitary representation $g \mapsto \mathrm{sgn}(g) \cdot \mathrm{id}$ of
$S_3$ on $\mathbb{C}$. -/
def s3SignRep : ContRepresentation ℂ (Equiv.Perm (Fin 3)) ℂ :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (((Equiv.Perm.sign g : ℤ) : ℂ)) • ContinuousLinearMap.id ℂ ℂ
      map_one' := ContinuousLinearMap.ext fun _ ↦ by simp
      map_mul' := fun g₁ g₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        change (((Equiv.Perm.sign (g₁ * g₂) : ℤ) : ℂ)) * v =
          (((Equiv.Perm.sign g₁ : ℤ) : ℂ)) * ((((Equiv.Perm.sign g₂ : ℤ) : ℂ)) * v)
        rw [map_mul, Units.val_mul, Int.cast_mul]; ring }

/-- **Concrete Non-Abelian $\mathbb{Z}/2$-Twisted Orthogonality Realization on $S_3$**:
under $\theta = \mathrm{conj}((0\;1))$, `s3TrivRep` and `s3SignRep` are inequivalent
$\theta$-fixed irreducibles with inner products $+1$, $-1$, and $0$, while
`swapPairContRep s3SwapConjAut s3SignRep` has identically zero twisted trace. -/
theorem s3_twistedChar_orthogonality_realization :
    Function.Involutive s3SwapConjAut ∧
    IsEmpty (ContRepresentation.Equiv s3TrivRep s3SignRep) ∧
    twistedCharInner (twistedChar s3TrivRep (ContinuousLinearMap.id ℂ ℂ))
      (twistedChar s3TrivRep (ContinuousLinearMap.id ℂ ℂ)) = 1 ∧
    twistedCharInner (twistedChar s3TrivRep (ContinuousLinearMap.id ℂ ℂ))
      (twistedChar s3TrivRep (-ContinuousLinearMap.id ℂ ℂ)) = -1 ∧
    twistedCharInner (twistedChar s3SignRep (ContinuousLinearMap.id ℂ ℂ))
      (twistedChar s3SignRep (ContinuousLinearMap.id ℂ ℂ)) = 1 ∧
    twistedCharInner (twistedChar s3TrivRep (ContinuousLinearMap.id ℂ ℂ))
      (twistedChar s3SignRep (ContinuousLinearMap.id ℂ ℂ)) = 0 ∧
    (∀ f : Equiv.Perm (Fin 3) → ℂ,
      twistedTraceEval (swapPairContRep s3SwapConjAut s3SignRep) swapPairIntertwiner f = 0) := by
  have hinv_s3 : Function.Involutive s3SwapConjAut := fun g ↦ by
    change (Equiv.swap (0 : Fin 3) 1) * ((Equiv.swap 0 1) * g * (Equiv.swap 0 1)⁻¹) *
      (Equiv.swap 0 1)⁻¹ = g
    have hsq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
    rw [inv_eq_of_mul_eq_one_right hsq, ← mul_assoc, ← mul_assoc, hsq, one_mul, mul_assoc, hsq,
      mul_one]
  have htriv_u : ∀ g : Equiv.Perm (Fin 3), s3TrivRep g ∈ unitary (ℂ →L[ℂ] ℂ) :=
    fun _ ↦ (unitary _).one_mem
  have hsign_u : ∀ g : Equiv.Perm (Fin 3), s3SignRep g ∈ unitary (ℂ →L[ℂ] ℂ) := fun g ↦
    smulId_mem_unitary_complex <| by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> rw [h] <;> simp
  have hineq : IsEmpty (ContRepresentation.Equiv s3TrivRep s3SignRep) := ⟨fun φ ↦ by
    have hs := DFunLike.congr_fun (φ.isIntertwining (Equiv.swap (0 : Fin 3) 1)) (1 : ℂ)
    have hphi_ne : φ.toContinuousLinearEquiv (1 : ℂ) ≠ 0 := fun h0 ↦
      one_ne_zero (φ.toContinuousLinearEquiv.injective (h0.trans (map_zero _).symm))
    change φ.toContinuousLinearEquiv 1 =
      (((Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) : ℤ) : ℂ)) *
        φ.toContinuousLinearEquiv 1 at hs
    rw [Equiv.Perm.sign_swap Fin.zero_ne_one] at hs
    have hs' : φ.toContinuousLinearEquiv 1 = -φ.toContinuousLinearEquiv 1 := by simpa using hs
    exact hphi_ne ((mul_eq_zero.mp (by linear_combination hs' :
      (2 : ℂ) * φ.toContinuousLinearEquiv 1 = 0)).resolve_left two_ne_zero)⟩
  have hItriv : IsInvolutiveUnitaryTwistedIntertwiner s3TrivRep s3SwapConjAut
      (ContinuousLinearMap.id ℂ ℂ) := ⟨(unitary _).one_mem, rfl, fun _ ↦ rfl⟩
  have hIsign : IsInvolutiveUnitaryTwistedIntertwiner s3SignRep s3SwapConjAut
      (ContinuousLinearMap.id ℂ ℂ) :=
    ⟨(unitary _).one_mem, rfl, fun g ↦ ContinuousLinearMap.ext fun v ↦ by
      have hsgn : Equiv.Perm.sign (s3SwapConjAut g) = Equiv.Perm.sign g := by
        change Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * g * (Equiv.swap 0 1)⁻¹) = _
        rw [map_mul, map_mul, map_inv, mul_comm _ (Equiv.Perm.sign g), mul_assoc,
          mul_inv_cancel, mul_one]
      change (((Equiv.Perm.sign g : ℤ) : ℂ)) * v =
        (((Equiv.Perm.sign (s3SwapConjAut g) : ℤ) : ℂ)) * v; rw [hsgn]⟩
  have h11 := (twistedChar_normSq_eq_one htriv_u
    (isTopologicallyIrreducible_complex_oneDim s3TrivRep) hItriv).1
  exact ⟨hinv_s3, hineq, h11, by rw [twistedCharInner_neg_right, h11],
    (twistedChar_normSq_eq_one hsign_u
      (isTopologicallyIrreducible_complex_oneDim s3SignRep) hIsign).1,
    (twistedChar_orthogonality htriv_u hsign_u
      (isTopologicallyIrreducible_complex_oneDim s3TrivRep)
      (isTopologicallyIrreducible_complex_oneDim s3SignRep) hItriv hIsign).1 hineq,
    twistedTrace_swapPair_eq_zero s3SwapConjAut s3SignRep⟩

/-- **Sharpness of the Intertwining Condition $I_\theta \pi(g) = \pi(\theta(g)) I_\theta$ in
`twistedChar_θConj_invariant`**: dropping `IsTwistedIntertwiner` breaks twisted conjugation
invariance on $\mathbb{Z}/3\mathbb{Z}$ even for unitary irreducible $\pi$ and unitary involutive
$I$. -/
theorem exists_nonIntertwiner_breaks_twistedChar_θConj_invariant :
    Function.Involutive zmodThreeInvAut ∧
    (∀ g : Multiplicative (ZMod 3), zmodThreeOmegaRep g ∈ unitary (ℂ →L[ℂ] ℂ)) ∧
    TopologicalGroup.IsTopologicallyIrreducible zmodThreeOmegaRep ∧
    ContinuousLinearMap.id ℂ ℂ ∈ unitary (ℂ →L[ℂ] ℂ) ∧
    (ContinuousLinearMap.id ℂ ℂ).comp (ContinuousLinearMap.id ℂ ℂ) = ContinuousLinearMap.id ℂ ℂ ∧
    ¬ IsTwistedIntertwiner zmodThreeOmegaRep zmodThreeInvAut (ContinuousLinearMap.id ℂ ℂ) ∧
    ∃ g h : Multiplicative (ZMod 3),
      twistedChar zmodThreeOmegaRep (ContinuousLinearMap.id ℂ ℂ)
          ((zmodThreeInvAut h)⁻¹ * g * h) ≠
        twistedChar zmodThreeOmegaRep (ContinuousLinearMap.id ℂ ℂ) g := by
  have hinv_z3 : Function.Involutive zmodThreeInvAut := fun x ↦ inv_inv x
  have htr : ∀ g : Multiplicative (ZMod 3),
      twistedChar zmodThreeOmegaRep (ContinuousLinearMap.id ℂ ℂ) g =
        zetaThree ^ (Multiplicative.toAdd g).val := fun g ↦ by
    unfold twistedChar; rw [ContinuousLinearMap.comp_id]
    change LinearMap.trace ℂ ℂ (zetaThree ^ (Multiplicative.toAdd g).val • LinearMap.id) = _
    rw [map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul, mul_one]
  let h₀ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  have hbreak : twistedChar zmodThreeOmegaRep (ContinuousLinearMap.id ℂ ℂ)
        ((zmodThreeInvAut h₀)⁻¹ * 1 * h₀) ≠
      twistedChar zmodThreeOmegaRep (ContinuousLinearMap.id ℂ ℂ) 1 := by
    rw [htr, htr, show (zmodThreeInvAut h₀)⁻¹ * 1 * h₀ = Multiplicative.ofAdd (2 : ZMod 3) by
        change (h₀⁻¹)⁻¹ * 1 * h₀ = _; rw [inv_inv, mul_one]
        change Multiplicative.ofAdd ((1 : ZMod 3) + 1) = Multiplicative.ofAdd 2; norm_num,
      show (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))).val = 2 from rfl,
      show (Multiplicative.toAdd (1 : Multiplicative (ZMod 3))).val = 0 from rfl, pow_zero]
    exact zetaThree_props.2.2.1
  exact ⟨hinv_z3, fun g ↦ smulId_mem_unitary_complex <| by
      rw [star_pow, ← mul_pow, zetaThree_props.1, one_pow],
    isTopologicallyIrreducible_complex_oneDim zmodThreeOmegaRep, (unitary _).one_mem, rfl,
    fun hI ↦ hbreak (twistedChar_θConj_invariant hinv_z3 hI h₀ 1), 1, h₀, hbreak⟩

/-- **Sharpness of Vanishing Endoscopic $\kappa$-Orbital Integrals**: exact stable matching
`TO = stableOrbitalIntegral O` still leaves `twistedGeometricTrace ≠ unitaryBaseGeometricTrace`
whenever `kappaOrbitalIntegral O zmodTwoSignChar ≠ 0`. -/
theorem exists_nonMatching_orbitalIntegrals_breaks_geometricTrace :
    ∃ (TO : Unit → ℂ) (O : Unit → Multiplicative (ZMod 2) → ℂ),
      (∀ γ ∈ (Finset.univ : Finset Unit), TO γ = stableOrbitalIntegral (O γ)) ∧
      twistedGeometricTrace (Finset.univ : Finset Unit) (fun _ ↦ 1) TO =
        unitaryStableGeometricTrace (Finset.univ : Finset Unit) (fun _ ↦ 1) O ∧
      kappaOrbitalIntegral (O ()) zmodTwoSignChar ≠ 0 ∧
      twistedGeometricTrace (Finset.univ : Finset Unit) (fun _ ↦ 1) TO ≠
        unitaryBaseGeometricTrace (Finset.univ : Finset Unit) (fun _ ↦ 1) O := by
  let O₁ : Multiplicative (ZMod 2) → ℂ := fun x ↦ if Multiplicative.toAdd x = 0 then 1 else -1
  have hpack := zmodTwo_packet_inversion O₁
  have ha : (1 : ℂ) = 2⁻¹ * (stableOrbitalIntegral O₁ + kappaOrbitalIntegral O₁ zmodTwoSignChar) :=
    hpack.2.1
  have hb : (-1 : ℂ) = 2⁻¹ * (stableOrbitalIntegral O₁ - kappaOrbitalIntegral O₁ zmodTwoSignChar) :=
    hpack.2.2
  have hSO : stableOrbitalIntegral O₁ = 0 := by linear_combination -ha - hb
  have hKO : kappaOrbitalIntegral O₁ zmodTwoSignChar = 2 := by linear_combination -ha + hb
  refine ⟨fun _ ↦ 0, fun _ ↦ O₁, fun _ _ ↦ hSO.symm,
    by simp [twistedGeometricTrace, unitaryStableGeometricTrace, hSO],
    by rw [hKO]; norm_num, by
      simp only [twistedGeometricTrace, unitaryBaseGeometricTrace, Finset.univ_unique,
        Finset.sum_singleton, one_mul, show Fintype.card (Multiplicative (ZMod 2)) = 2 by
          rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card],
        Nat.cast_ofNat, show O₁ 1 = 1 from rfl]; norm_num⟩

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
