/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.KottwitzSignProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.BigOperators
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local and Global Smooth Orbital-Integral Transfer for Unitary Base Change and Endoscopy

Canonical algebraic theory of local and global smooth orbital-integral transfer between reductive
groups and their elliptic endoscopic or base-change partners, developed in the framework of
Kottwitz--Shelstad (1999), Waldspurger (1997, 2006), Labesse (2011), Clozel (1990), and
Rogawski (1990).

## Main definitions

- `smoothKappaOrbitalIntegral`, `stableOrbitalSum`: $\kappa$-orbital and stable orbital integral
  linear functionals over finite stable conjugacy classes.
- `transferredOrbitalIntegral`, `orbitalKernel`, `stableOrbitalKernel`: finitely supported
  transfer-factor pairings and the kernels of orbital and stable orbital evaluation.
- `IsSmoothOrbitalTransfer`, `transferMatchingSubmodule`, `stableOrbitalEval`: smooth matching
  between test functions, the submodule of matching pairs, and the stable orbital evaluation map.
- `IsStableOrbitalRelation`, `transferredOrbitalMapQ`, `stableOrbitalMapQ`: stable-orbital linear
  relations and the induced quotient maps modulo orbital kernels.
- `IsStableDistribution`, `IsOrbitalInvariantDistribution`, `spectralCharacterTransfer`,
  `spectralCharacterTransferLinear`: adjoint spectral character transfer dual to orbital transfer.
- `kottwitzRescaleTransferFactor`, `unitRescaleTransferFactor`: Kottwitz-sign and cocycle-shift
  rescalings of transfer factors for inner forms and basepoint changes.
- `IsThetaInvariantOrbital`, `IsTwistedBaseChangeTransfer`, `thetaSymm`: twisted base-change
  orbital matching and $\theta$-symmetrization on test functions.
- `globalStableOrbitalProd`, `globalOrbitalProd`, `globalTransferFactorProd`,
  `globalTransferredOrbitalSum`: restricted tensor-product global orbital integrals and transfer
  factors over finite sets of places.
- `u2TransferFactorQS`, `u2TransferFactorDef`, `u3RogawskiTransferFactorQS`,
  `u3RogawskiTransferFactorDef`: explicit low-rank transfer tables for $\mathrm{U}(2)$ and
  Rogawski's $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(3)$.

## Main results

- `exists_smoothOrbitalTransfer_iff_vanishes_on_relations`: unconditional existence criterion for
  smooth orbital transfer in terms of vanishing on stable-orbital relations.
- `exists_smoothOrbitalTransfer_of_linearIndependent`,
  `exists_linear_smoothOrbitalTransfer_of_linearIndependent`: unconditional existence of smooth
  transfers and linear transfer sections when stable orbital evaluations are linearly independent.
- `exists_smoothOrbitalTransfer_of_dualFamily`, `exists_unique_transferQuotientMap`,
  `orbitalTransferQuotientEquiv`: infinite-index finite-support existence and quotient isomorphism.
- `spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer`,
  `spectralCharacterTransfer_indep_of_section`, `spectralCharacterTransfer_centralChar`,
  `spectralCharacterTransfer_conjSelfDual`: independence of transfer section and preservation of
  orbital invariance, central characters, and conjugate-self-duality.
- `isSmoothOrbitalTransfer_kottwitzRescale_iff`, `isSmoothOrbitalTransfer_definiteUnitary_iff`,
  `isSmoothOrbitalTransfer_definiteUnitary_two_mul`,
  `isSmoothOrbitalTransfer_endoscopicDefiniteSignRatio_iff`,
  `isSmoothOrbitalTransfer_basepointShift_iff`: inner-form Kottwitz-sign rescaling and
  basepoint-shift equivariance.
- `thetaAntiInvariant_transfer_mem_stableOrbitalKernel`,
  `isSmoothOrbitalTransfer_parabolicDescent`, `spectralCharacterTransfer_parabolicInduction`:
  vanishing of twisted base-change transfer on $\theta$-anti-invariant test functions and
  commutativity with parabolic constant-term descent and parabolic induction.
- `globalTransferredOrbitalSum_eq_prod`, `global_smoothOrbitalTransfer_of_local`,
  `global_smoothOrbitalTransfer_artinKottwitz`,
  `global_unitary_smoothOrbitalTransfer_of_kottwitzProduct_one`: local-to-global restricted
  tensor-product matching and Artin--Kottwitz global sign cancellation.
- `u2_smoothOrbitalTransfer_inversion`, `u3_rogawski_transfer_table_and_inversion`,
  `u3_rogawski_definite_signRatio_flip`, and five sharpness counterexamples
  (`sharpness_*_necessary`).

## References

- R. E. Kottwitz and D. Shelstad, *Foundations of Twisted Endoscopy*, Astérisque 255 (1999).
- J.-L. Waldspurger, *Le lemme fondamental implique le transfert*, Compositio Math. 105 (1997).
- J.-L. Waldspurger, *Endoscopie et changement de caractéristique*, J. Inst. Math. Jussieu 5 (2006).
- J.-P. Labesse, *Changement de base CM et séries discrètes*, Ch. `[L.IV.A]` in *On the
  Stabilization of the Trace Formula*, Vol. 1, International Press (2011), pp. 429--470.
- L. Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990).
- J. D. Rogawski, *Automorphic Representations of Unitary Groups in Three Variables*, Princeton
  University Press, Annals of Mathematics Studies 123 (1990).
-/

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

public noncomputable section

/-! ### Section 1: Orbital-Integral Pairing and Transfer-Kernel Quotient -/

section OrbitalPairing

variable {R : Type*} [CommRing R]
variable {ΓG ΓH TG TH : Type*}
variable [AddCommGroup TG] [Module R TG] [AddCommGroup TH] [Module R TH]

/-- The $\kappa$-orbital integral functional $O^\kappa(s, f) = \sum_{\gamma \in s} \kappa(\gamma)
O_\gamma(f)$ over a finite stable conjugacy class `s : Finset ΓG`. -/
def smoothKappaOrbitalIntegral (κ : ΓG → R) (s : Finset ΓG) (O : ΓG → (TG →ₗ[R] R)) : TG →ₗ[R] R :=
  ∑ γ ∈ s, κ γ • O γ

/-- Evaluation of `smoothKappaOrbitalIntegral` on a test function `f`. -/
theorem kappaOrbitalIntegral_apply (κ : ΓG → R) (s : Finset ΓG)
    (O : ΓG → (TG →ₗ[R] R)) (f : TG) :
    smoothKappaOrbitalIntegral κ s O f = ∑ γ ∈ s, κ γ * O γ f := by
  simp [smoothKappaOrbitalIntegral, LinearMap.sum_apply]

/-- Additivity of `smoothKappaOrbitalIntegral` across disjoint unions of conjugacy-class subsets. -/
theorem kappaOrbitalIntegral_union_disjoint [DecidableEq ΓG] (κ : ΓG → R)
    {s₁ s₂ : Finset ΓG} (hdisj : Disjoint s₁ s₂) (O : ΓG → (TG →ₗ[R] R)) :
    smoothKappaOrbitalIntegral κ (s₁ ∪ s₂) O =
      smoothKappaOrbitalIntegral κ s₁ O + smoothKappaOrbitalIntegral κ s₂ O := by
  ext f; simp [kappaOrbitalIntegral_apply, Finset.sum_union hdisj]

/-- Rescaling $\kappa$ by $c$ rescales `smoothKappaOrbitalIntegral` by $c$ (basepoint
equivariance). -/
theorem kappaOrbitalIntegral_smul_char (c : R) (κ : ΓG → R) (s : Finset ΓG)
    (O : ΓG → (TG →ₗ[R] R)) :
    smoothKappaOrbitalIntegral (fun γ => c * κ γ) s O = c • smoothKappaOrbitalIntegral κ s O := by
  ext f
  simp only [kappaOrbitalIntegral_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by ring

/-- The stable orbital integral $SO(s, f) = \sum_{\gamma \in s} O_\gamma(f)$ ($\kappa \equiv 1$). -/
def stableOrbitalSum (s : Finset ΓG) (O : ΓG → (TG →ₗ[R] R)) : TG →ₗ[R] R :=
  smoothKappaOrbitalIntegral (fun _ => (1 : R)) s O

/-- Evaluation of `stableOrbitalSum` on a test function `f`. -/
theorem stableOrbitalSum_apply (s : Finset ΓG) (O : ΓG → (TG →ₗ[R] R)) (f : TG) :
    stableOrbitalSum s O f = ∑ γ ∈ s, O γ f := by
  simp [stableOrbitalSum, kappaOrbitalIntegral_apply]

/-- Transferred orbital integral $f \mapsto \sum_\gamma \Delta(\gamma_H, \gamma) O_\gamma(f)$. -/
def transferredOrbitalIntegral (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (γH : ΓH) :
    TG →ₗ[R] R :=
  (Δ γH).sum fun γ c => c • O γ

/-- Evaluation of `transferredOrbitalIntegral` as a `Finsupp.sum` over $\Gamma_G$. -/
theorem transferredOrbitalIntegral_apply (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R))
    (γH : ΓH) (f : TG) :
    transferredOrbitalIntegral Δ O γH f = (Δ γH).sum fun γ c => c * O γ f := by
  simp only [transferredOrbitalIntegral, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

/-- A transferred orbital integral coincides with the $\kappa$-orbital integral on its support. -/
theorem transferredOrbitalIntegral_eq_kappaOrbitalIntegral (Δ : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (γH : ΓH) :
    transferredOrbitalIntegral Δ O γH =
      smoothKappaOrbitalIntegral (fun γ => Δ γH γ) (Δ γH).support O := by
  ext f; simp [transferredOrbitalIntegral_apply, kappaOrbitalIntegral_apply, Finsupp.sum]

/-- The orbital-integral kernel $\ker(O) = \bigcap_{\gamma \in \Gamma_G} \ker(O_\gamma)$. -/
def orbitalKernel (O : ΓG → (TG →ₗ[R] R)) : Submodule R TG :=
  ⨅ γ : ΓG, LinearMap.ker (O γ)

/-- Membership in `orbitalKernel O` means all orbital integrals vanish. -/
theorem mem_orbitalKernel_iff (O : ΓG → (TG →ₗ[R] R)) (f : TG) :
    f ∈ orbitalKernel O ↔ ∀ γ : ΓG, O γ f = 0 := by
  simp [orbitalKernel, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The stable orbital-integral kernel $\ker(SO) = \bigcap_{\gamma_H} \ker(SO_{\gamma_H})$. -/
def stableOrbitalKernel (SO : ΓH → (TH →ₗ[R] R)) : Submodule R TH :=
  orbitalKernel SO

/-- Membership in `stableOrbitalKernel SO` means all stable orbital integrals vanish. -/
theorem mem_stableOrbitalKernel_iff (SO : ΓH → (TH →ₗ[R] R)) (fH : TH) :
    fH ∈ stableOrbitalKernel SO ↔ ∀ γH : ΓH, SO γH fH = 0 :=
  mem_orbitalKernel_iff SO fH

/-- Every function in `orbitalKernel O` annihilates `transferredOrbitalIntegral Δ O γH`. -/
theorem orbitalKernel_le_ker_transferredOrbitalIntegral (Δ : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (γH : ΓH) :
    orbitalKernel O ≤ LinearMap.ker (transferredOrbitalIntegral Δ O γH) := by
  intro f hf
  rw [LinearMap.mem_ker, transferredOrbitalIntegral_apply, Finsupp.sum]
  rw [mem_orbitalKernel_iff] at hf
  exact Finset.sum_eq_zero fun γ _ => by simp [hf γ]

/-- Smooth orbital-integral transfer matching:
$\forall \gamma_H,\ SO_{\gamma_H}(f^H) = \sum_\gamma \Delta(\gamma_H, \gamma) O_\gamma(f)$. -/
def IsSmoothOrbitalTransfer (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R))
    (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) : Prop :=
  ∀ γH : ΓH, SO γH fH = transferredOrbitalIntegral Δ O γH f

/-- Zero test functions always form a smooth orbital transfer pair. -/
@[simp]
theorem isSmoothOrbitalTransfer_zero (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R))
    (SO : ΓH → (TH →ₗ[R] R)) : IsSmoothOrbitalTransfer Δ O SO 0 0 := fun _ => by simp

/-- Smooth orbital transfer is closed under addition of matching pairs. -/
theorem isSmoothOrbitalTransfer_add {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)}
    {SO : ΓH → (TH →ₗ[R] R)} {f₁ f₂ : TG} {fH₁ fH₂ : TH}
    (h₁ : IsSmoothOrbitalTransfer Δ O SO f₁ fH₁) (h₂ : IsSmoothOrbitalTransfer Δ O SO f₂ fH₂) :
    IsSmoothOrbitalTransfer Δ O SO (f₁ + f₂) (fH₁ + fH₂) := fun γH => by
  simp [map_add, h₁ γH, h₂ γH]

/-- Smooth orbital transfer is closed under scalar multiplication. -/
theorem isSmoothOrbitalTransfer_smul {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)}
    {SO : ΓH → (TH →ₗ[R] R)} (c : R) {f : TG} {fH : TH}
    (h : IsSmoothOrbitalTransfer Δ O SO f fH) :
    IsSmoothOrbitalTransfer Δ O SO (c • f) (c • fH) := fun γH => by
  simp [map_smul, h γH]

/-- Smooth orbital transfer is closed under finite sums. -/
theorem isSmoothOrbitalTransfer_sum {ι : Type*} (s : Finset ι) {Δ : ΓH → ΓG →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)} (f : ι → TG) (fH : ι → TH)
    (h : ∀ i ∈ s, IsSmoothOrbitalTransfer Δ O SO (f i) (fH i)) :
    IsSmoothOrbitalTransfer Δ O SO (∑ i ∈ s, f i) (∑ i ∈ s, fH i) := fun γH => by
  simp only [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi γH

/-- The $R$-submodule of smooth orbital transfer pairs $(f, f^H) \in T_G \times T_H$. -/
def transferMatchingSubmodule (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R))
    (SO : ΓH → (TH →ₗ[R] R)) : Submodule R (TG × TH) where
  carrier := {p | IsSmoothOrbitalTransfer Δ O SO p.1 p.2}
  add_mem' h₁ h₂ := isSmoothOrbitalTransfer_add h₁ h₂
  zero_mem' := isSmoothOrbitalTransfer_zero Δ O SO
  smul_mem' c _ h := isSmoothOrbitalTransfer_smul c h

/-- Membership characterization of `transferMatchingSubmodule`. -/
theorem mem_transferMatchingSubmodule_iff (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R))
    (SO : ΓH → (TH →ₗ[R] R)) (p : TG × TH) :
    p ∈ transferMatchingSubmodule Δ O SO ↔ IsSmoothOrbitalTransfer Δ O SO p.1 p.2 := Iff.rfl

/-- Smooth orbital transfer is invariant modulo `orbitalKernel O` and `stableOrbitalKernel SO`. -/
theorem isSmoothOrbitalTransfer_add_kernels {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)}
    {SO : ΓH → (TH →ₗ[R] R)} {f h : TG} {fH hH : TH}
    (hT : IsSmoothOrbitalTransfer Δ O SO f fH)
    (hh : h ∈ orbitalKernel O) (hhH : hH ∈ stableOrbitalKernel SO) :
    IsSmoothOrbitalTransfer Δ O SO (f + h) (fH + hH) := fun γH => by
  have h1 : SO γH hH = 0 := (mem_stableOrbitalKernel_iff SO hH).mp hhH γH
  have h2 : transferredOrbitalIntegral Δ O γH h = 0 :=
    orbitalKernel_le_ker_transferredOrbitalIntegral Δ O γH hh
  simp [map_add, hT γH, h1, h2]

/-- Two smooth orbital transfers of the same `f` differ by an element of
`stableOrbitalKernel SO`. -/
theorem sub_mem_stableOrbitalKernel_of_isSmoothOrbitalTransfer {Δ : ΓH → ΓG →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)} {f : TG} {fH₁ fH₂ : TH}
    (h₁ : IsSmoothOrbitalTransfer Δ O SO f fH₁) (h₂ : IsSmoothOrbitalTransfer Δ O SO f fH₂) :
    fH₁ - fH₂ ∈ stableOrbitalKernel SO := by
  rw [mem_stableOrbitalKernel_iff]; intro γH; simp [map_sub, h₁ γH, h₂ γH]

/-- Any smooth orbital transfer of a function in `orbitalKernel O` lies in
`stableOrbitalKernel SO`. -/
theorem mem_stableOrbitalKernel_of_mem_orbitalKernel {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)}
    {SO : ΓH → (TH →ₗ[R] R)} {f : TG} {fH : TH}
    (hT : IsSmoothOrbitalTransfer Δ O SO f fH) (hf : f ∈ orbitalKernel O) :
    fH ∈ stableOrbitalKernel SO := by
  rw [mem_stableOrbitalKernel_iff]; intro γH
  rw [hT γH]; exact orbitalKernel_le_ker_transferredOrbitalIntegral Δ O γH hf

/-- Linear stable orbital evaluation map $T_H \to (\Gamma_H \to R)$. -/
def stableOrbitalEval (SO : ΓH → (TH →ₗ[R] R)) : TH →ₗ[R] (ΓH → R) := LinearMap.pi SO

/-- Linear transferred orbital evaluation map $T_G \to (\Gamma_H \to R)$. -/
def transferredOrbitalEval (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) : TG →ₗ[R] (ΓH → R) :=
  LinearMap.pi (transferredOrbitalIntegral Δ O)

/-- Smooth orbital transfer is equivalent to equality of evaluation vectors. -/
theorem isSmoothOrbitalTransfer_iff_eval_eq (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R))
    (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer Δ O SO f fH ↔
      stableOrbitalEval SO fH = transferredOrbitalEval Δ O f :=
  ⟨fun h => funext h, fun h γH => congrFun h γH⟩

/-- The kernel of `stableOrbitalEval SO` is `stableOrbitalKernel SO`. -/
@[simp]
theorem ker_stableOrbitalEval (SO : ΓH → (TH →ₗ[R] R)) :
    LinearMap.ker (stableOrbitalEval SO) = stableOrbitalKernel SO := by
  ext fH; simp only [LinearMap.mem_ker, mem_stableOrbitalKernel_iff, stableOrbitalEval]
  exact ⟨fun h γH => congrFun h γH, fun h => funext h⟩

/-- Induced injective stable orbital map $T_H / \ker(SO) \hookrightarrow (\Gamma_H \to R)$. -/
def stableOrbitalMapQ (SO : ΓH → (TH →ₗ[R] R)) :
    (TH ⧸ stableOrbitalKernel SO) →ₗ[R] (ΓH → R) :=
  (stableOrbitalKernel SO).liftQ (stableOrbitalEval SO) (by rw [← ker_stableOrbitalEval SO])

/-- `stableOrbitalMapQ SO` is injective. -/
theorem stableOrbitalMapQ_injective (SO : ΓH → (TH →ₗ[R] R)) :
    Function.Injective (stableOrbitalMapQ SO) := by
  rw [← LinearMap.ker_eq_bot, stableOrbitalMapQ, Submodule.ker_liftQ, ker_stableOrbitalEval SO,
    Submodule.eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr hx

/-- Induced transferred orbital map $T_G / \ker(O) \to (\Gamma_H \to R)$. -/
def transferredOrbitalMapQ (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) :
    (TG ⧸ orbitalKernel O) →ₗ[R] (ΓH → R) :=
  (orbitalKernel O).liftQ (transferredOrbitalEval Δ O) (by
    intro f hf; rw [LinearMap.mem_ker]; ext γH
    exact orbitalKernel_le_ker_transferredOrbitalIntegral Δ O γH hf)

/-- A finitely supported vector `c : ΓH →₀ R` is a stable-orbital linear relation for `SO` if
$\sum_{\gamma_H} c(\gamma_H) SO_{\gamma_H} = 0$ on $T_H$. -/
def IsStableOrbitalRelation (SO : ΓH → (TH →ₗ[R] R)) (c : ΓH →₀ R) : Prop :=
  c.sum (fun γH a => a • SO γH) = 0

/-- Evaluation form of `IsStableOrbitalRelation`. -/
theorem isStableOrbitalRelation_iff (SO : ΓH → (TH →ₗ[R] R)) (c : ΓH →₀ R) :
    IsStableOrbitalRelation SO c ↔ ∀ fH : TH, c.sum (fun γH a => a * SO γH fH) = 0 := by
  constructor
  · intro hc fH; have h := LinearMap.congr_fun hc fH
    simpa [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h
  · intro h; ext fH
    simpa [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using h fH

/-- Necessity: transferred orbital integrals of a transferable `f` vanish on all stable-orbital
relations `c`. -/
theorem transferredOrbital_vanishes_on_stableRelations {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)}
    {SO : ΓH → (TH →ₗ[R] R)} {f : TG} {fH : TH} (hT : IsSmoothOrbitalTransfer Δ O SO f fH)
    {c : ΓH →₀ R} (hc : IsStableOrbitalRelation SO c) :
    c.sum (fun γH a => a * transferredOrbitalIntegral Δ O γH f) = 0 := by
  rw [← (isStableOrbitalRelation_iff SO c).mp hc fH]
  exact Finsupp.sum_congr fun γH _ => by rw [hT γH]

/-- Unconditional finite-support transfer for arbitrary (possibly infinite) $\Gamma_H$ when `SO`
admits a dual family $\varphi_{\gamma_H}$ with $SO_{\gamma_H'}(\varphi_{\gamma_H}) =
\delta_{\gamma_H, \gamma_H'}$. -/
theorem exists_smoothOrbitalTransfer_of_dualFamily [DecidableEq ΓH]
    (Δ : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (φ : ΓH → TH)
    (hdual : ∀ γH γH' : ΓH, SO γH' (φ γH) = if γH' = γH then 1 else 0)
    (f : TG) (s : Finset ΓH)
    (hsupp : ∀ γH : ΓH, γH ∉ s → transferredOrbitalIntegral Δ O γH f = 0) :
    IsSmoothOrbitalTransfer Δ O SO f (∑ γH ∈ s, transferredOrbitalIntegral Δ O γH f • φ γH) := by
  intro γH'
  rw [map_sum]; simp only [map_smul, smul_eq_mul, hdual]
  by_cases hmem : γH' ∈ s
  · rw [Finset.sum_eq_single γH']
    · simp
    · intro γH _ hne; simp [hne.symm]
    · intro hnot; exact absurd hmem hnot
  · rw [hsupp γH' hmem]
    refine Finset.sum_eq_zero fun γH hγH => ?_
    have hne : γH' ≠ γH := fun heq => hmem (heq ▸ hγH)
    simp [hne]

end OrbitalPairing

section FieldExistence

variable {K : Type*} [Field K]
variable {ΓG ΓH TG TH : Type*}
variable [AddCommGroup TG] [Module K TG] [AddCommGroup TH] [Module K TH]

/-- Unconditional existence criterion for smooth orbital transfer over a field (Waldspurger /
Labesse 2011, Ch. `[L.IV.A]`): for finite $\Gamma_H$ and arbitrary $T_H$, `f : TG` admits a smooth
orbital transfer iff its transferred orbital integrals vanish on every stable-orbital relation. -/
theorem exists_smoothOrbitalTransfer_iff_vanishes_on_relations [Finite ΓH]
    (Δ : ΓH → ΓG →₀ K) (O : ΓG → (TG →ₗ[K] K)) (SO : ΓH → (TH →ₗ[K] K)) (f : TG) :
    (∃ fH : TH, IsSmoothOrbitalTransfer Δ O SO f fH) ↔
      ∀ c : ΓH →₀ K, IsStableOrbitalRelation SO c →
        c.sum (fun γH a => a * transferredOrbitalIntegral Δ O γH f) = 0 := by
  classical
  have := Fintype.ofFinite ΓH
  constructor
  · rintro ⟨fH, hT⟩ c hc; exact transferredOrbital_vanishes_on_stableRelations hT hc
  · intro hvan
    set W : Submodule K (ΓH → K) := LinearMap.range (stableOrbitalEval SO)
    set v : ΓH → K := transferredOrbitalEval Δ O f
    by_contra hno
    have hvnot : v ∉ W := fun ⟨fH, hfH⟩ =>
      hno ⟨fH, (isSmoothOrbitalTransfer_iff_eval_eq Δ O SO f fH).mpr hfH⟩
    have hqne : (Submodule.Quotient.mk v : (ΓH → K) ⧸ W) ≠ 0 :=
      fun hq => hvnot ((Submodule.Quotient.mk_eq_zero W).mp hq)
    let ι : K →ₗ[K] ((ΓH → K) ⧸ W) :=
      LinearMap.toSpanSingleton K ((ΓH → K) ⧸ W) (Submodule.Quotient.mk v)
    have hιker : LinearMap.ker ι = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro a ha; exact (smul_eq_zero.mp ha).resolve_right hqne
    obtain ⟨ψ, hψ⟩ := ι.exists_leftInverse_of_injective hιker
    let φ : Module.Dual K (ΓH → K) := ψ.comp W.mkQ
    have hφ_zero : ∀ w ∈ W, φ w = 0 := fun w hw => by
      simp [φ, (Submodule.Quotient.mk_eq_zero W).mpr hw]
    have hφ_v : φ v = 1 := by simpa [φ, ι] using LinearMap.congr_fun hψ (1 : K)
    let c : ΓH →₀ K := Finsupp.equivFunOnFinite.symm (fun γH => φ (Pi.single γH (1 : K)))
    have hφ_eq : ∀ w : ΓH → K, φ w = c.sum (fun γH a => a * w γH) := fun w => by
      have hw : w = ∑ γH : ΓH, w γH • Pi.single γH (1 : K) := by
        ext γH'; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      refine Finset.sum_congr rfl fun γH _ => ?_
      rw [map_smul, smul_eq_mul]
      change w γH * φ (Pi.single γH 1) = φ (Pi.single γH 1) * w γH; ring
    have hc_rel : IsStableOrbitalRelation SO c := by
      rw [isStableOrbitalRelation_iff]; intro fH
      exact (hφ_eq _).symm.trans (hφ_zero (stableOrbitalEval SO fH) ⟨fH, rfl⟩)
    have hv1 : c.sum (fun γH a => a * transferredOrbitalIntegral Δ O γH f) = 1 := by
      simpa [v, transferredOrbitalEval] using (hφ_eq v).symm.trans hφ_v
    rw [hvan c hc_rel] at hv1; exact zero_ne_one hv1

/-- If `SO : ΓH → (TH →ₗ[K] K)` is linearly independent, every stable-orbital relation is zero. -/
theorem eq_zero_of_isStableOrbitalRelation_of_linearIndependent {SO : ΓH → (TH →ₗ[K] K)}
    (hli : LinearIndependent K SO) {c : ΓH →₀ K} (hc : IsStableOrbitalRelation SO c) : c = 0 :=
  linearIndependent_iff.mp hli c
    (by simpa [IsStableOrbitalRelation, Finsupp.linearCombination_apply] using hc)

/-- Surjectivity of `stableOrbitalEval SO` when `SO` is linearly independent on finite
$\Gamma_H$. -/
theorem stableOrbitalEval_surjective_of_linearIndependent [Finite ΓH]
    {SO : ΓH → (TH →ₗ[K] K)} (hli : LinearIndependent K SO) :
    Function.Surjective (stableOrbitalEval SO) := by
  classical
  have := Fintype.ofFinite ΓH
  intro v
  let Δid : ΓH → ΓH →₀ K := fun γH => Finsupp.single γH (1 : K)
  let Oid : ΓH → ((ΓH → K) →ₗ[K] K) := fun γH => LinearMap.proj γH
  have hvan : ∀ c : ΓH →₀ K, IsStableOrbitalRelation SO c →
      c.sum (fun γH a => a * transferredOrbitalIntegral Δid Oid γH v) = 0 := fun c hc => by
    rw [eq_zero_of_isStableOrbitalRelation_of_linearIndependent hli hc]; simp
  obtain ⟨fH, hfH⟩ :=
    (exists_smoothOrbitalTransfer_iff_vanishes_on_relations Δid Oid SO v).mpr hvan
  exact ⟨fH, funext fun γH => by
    simpa [stableOrbitalEval, transferredOrbitalIntegral_apply, Δid, Oid] using hfH γH⟩

/-- Unconditional existence of smooth orbital transfer for every `f : TG` when `SO` is linearly
independent on finite $\Gamma_H$. -/
theorem exists_smoothOrbitalTransfer_of_linearIndependent [Finite ΓH]
    (Δ : ΓH → ΓG →₀ K) (O : ΓG → (TG →ₗ[K] K)) {SO : ΓH → (TH →ₗ[K] K)}
    (hli : LinearIndependent K SO) (f : TG) :
    ∃ fH : TH, IsSmoothOrbitalTransfer Δ O SO f fH := by
  obtain ⟨fH, hfH⟩ :=
    stableOrbitalEval_surjective_of_linearIndependent hli (transferredOrbitalEval Δ O f)
  exact ⟨fH, (isSmoothOrbitalTransfer_iff_eval_eq Δ O SO f fH).mpr hfH⟩

/-- Unconditional existence of a $K$-linear smooth orbital transfer operator $\tau : T_G \to T_H$
when `SO` is linearly independent on finite $\Gamma_H$. -/
theorem exists_linear_smoothOrbitalTransfer_of_linearIndependent [Finite ΓH]
    (Δ : ΓH → ΓG →₀ K) (O : ΓG → (TG →ₗ[K] K)) {SO : ΓH → (TH →ₗ[K] K)}
    (hli : LinearIndependent K SO) :
    ∃ τ : TG →ₗ[K] TH, ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f) := by
  have hsurj : LinearMap.range (stableOrbitalEval SO) = ⊤ :=
    LinearMap.range_eq_top.mpr (stableOrbitalEval_surjective_of_linearIndependent hli)
  obtain ⟨σ, hσ⟩ := (stableOrbitalEval SO).exists_rightInverse_of_surjective hsurj
  refine ⟨σ.comp (transferredOrbitalEval Δ O), fun f => ?_⟩
  rw [isSmoothOrbitalTransfer_iff_eval_eq]
  change (stableOrbitalEval SO).comp σ (transferredOrbitalEval Δ O f) =
    transferredOrbitalEval Δ O f
  rw [hσ]; rfl

/-- Existence and uniqueness of the canonical induced orbital-transfer linear map on quotients
$T_G / \ker(O) \to T_H / \ker(SO)$ given a linear transfer section $\tau$. -/
theorem exists_unique_transferQuotientMap (Δ : ΓH → ΓG →₀ K) (O : ΓG → (TG →ₗ[K] K))
    (SO : ΓH → (TH →ₗ[K] K)) (τ : TG →ₗ[K] TH)
    (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f)) :
    ∃! q : (TG ⧸ orbitalKernel O) →ₗ[K] (TH ⧸ stableOrbitalKernel SO),
      (stableOrbitalMapQ SO).comp q = transferredOrbitalMapQ Δ O := by
  let q₀ : (TG ⧸ orbitalKernel O) →ₗ[K] (TH ⧸ stableOrbitalKernel SO) :=
    (orbitalKernel O).liftQ ((stableOrbitalKernel SO).mkQ.comp τ) (fun f hf => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact mem_stableOrbitalKernel_of_mem_orbitalKernel (hτ f) hf)
  refine ⟨q₀, ?_, fun q hq => ?_⟩
  · apply Submodule.linearMap_qext (orbitalKernel O)
    ext f γH; exact hτ f γH
  · ext f; apply stableOrbitalMapQ_injective SO
    have h1 := LinearMap.congr_fun hq (Submodule.Quotient.mk f)
    have h2 : (stableOrbitalMapQ SO).comp q₀ (Submodule.Quotient.mk f) =
        transferredOrbitalMapQ Δ O (Submodule.Quotient.mk f) := funext fun γH => hτ f γH
    exact h1.trans h2.symm

/-- Quotient isomorphism $T_G / \ker(O) \simeq_K T_H / \ker(SO)$ when `SO` is linearly
independent on finite $\Gamma_H$ and `transferredOrbitalMapQ Δ O` is bijective. -/
def orbitalTransferQuotientEquiv [Fintype ΓH] (Δ : ΓH → ΓG →₀ K) (O : ΓG → (TG →ₗ[K] K))
    (SO : ΓH → (TH →ₗ[K] K)) (hli : LinearIndependent K SO)
    (hinj : Function.Injective (transferredOrbitalMapQ Δ O))
    (hsurj : Function.Surjective (transferredOrbitalMapQ Δ O)) :
    (TG ⧸ orbitalKernel O) ≃ₗ[K] (TH ⧸ stableOrbitalKernel SO) :=
  (LinearEquiv.ofBijective (transferredOrbitalMapQ Δ O) ⟨hinj, hsurj⟩).trans
    (LinearEquiv.ofBijective (stableOrbitalMapQ SO)
      ⟨stableOrbitalMapQ_injective SO, fun v => by
        obtain ⟨fH, hfH⟩ := stableOrbitalEval_surjective_of_linearIndependent hli v
        exact ⟨Submodule.Quotient.mk fH, hfH⟩⟩).symm

/-- `orbitalTransferQuotientEquiv` intertwines the quotient orbital evaluations. -/
@[simp]
theorem stableOrbitalMapQ_orbitalTransferQuotientEquiv [Fintype ΓH] (Δ : ΓH → ΓG →₀ K)
    (O : ΓG → (TG →ₗ[K] K)) (SO : ΓH → (TH →ₗ[K] K)) (hli : LinearIndependent K SO)
    (hinj : Function.Injective (transferredOrbitalMapQ Δ O))
    (hsurj : Function.Surjective (transferredOrbitalMapQ Δ O)) (x : TG ⧸ orbitalKernel O) :
    stableOrbitalMapQ SO (orbitalTransferQuotientEquiv Δ O SO hli hinj hsurj x) =
      transferredOrbitalMapQ Δ O x := by
  dsimp only [orbitalTransferQuotientEquiv, LinearEquiv.trans_apply]
  exact (LinearEquiv.ofBijective (stableOrbitalMapQ SO)
    ⟨stableOrbitalMapQ_injective SO, fun v => by
      obtain ⟨fH, hfH⟩ := stableOrbitalEval_surjective_of_linearIndependent hli v
      exact ⟨Submodule.Quotient.mk fH, hfH⟩⟩).apply_symm_apply (transferredOrbitalMapQ Δ O x)

end FieldExistence

/-! ### Section 2: Adjoint Spectral-Character Transfer and Inner-Form Kottwitz-Sign Matching -/

section SpectralDuality

variable {R : Type*} [CommRing R]
variable {ΓG ΓH TG TH : Type*}
variable [AddCommGroup TG] [Module R TG] [AddCommGroup TH] [Module R TH]

/-- A linear distribution $\Theta_H : T_H \to_R R$ is stably invariant if it vanishes on
`stableOrbitalKernel SO`. -/
def IsStableDistribution (SO : ΓH → (TH →ₗ[R] R)) (ΘH : TH →ₗ[R] R) : Prop :=
  stableOrbitalKernel SO ≤ LinearMap.ker ΘH

/-- A linear distribution $\Theta_G : T_G \to_R R$ is orbitally invariant if it vanishes on
`orbitalKernel O`. -/
def IsOrbitalInvariantDistribution (O : ΓG → (TG →ₗ[R] R)) (ΘG : TG →ₗ[R] R) : Prop :=
  orbitalKernel O ≤ LinearMap.ker ΘG

/-- Adjoint spectral character transfer $\mathrm{Trans}_\tau(\Theta_H) = \Theta_H \circ \tau$. -/
def spectralCharacterTransfer (τ : TG →ₗ[R] TH) (ΘH : TH →ₗ[R] R) : TG →ₗ[R] R := ΘH.comp τ

/-- Adjoint spectral character transfer as an $R$-linear map on dual spaces. -/
def spectralCharacterTransferLinear (τ : TG →ₗ[R] TH) : (TH →ₗ[R] R) →ₗ[R] (TG →ₗ[R] R) where
  toFun := spectralCharacterTransfer τ
  map_add' _ _ := by ext f; simp [spectralCharacterTransfer]
  map_smul' _ _ := by ext f; simp [spectralCharacterTransfer]

/-- Exact algebraic duality $\langle \mathrm{Trans}_\tau(\Theta_H), f \rangle =
\langle \Theta_H, \tau(f) \rangle$. -/
theorem spectralCharacterTransfer_apply (τ : TG →ₗ[R] TH) (ΘH : TH →ₗ[R] R) (f : TG) :
    spectralCharacterTransfer τ ΘH f = ΘH (τ f) := by rfl

/-- For a stable distribution $\Theta_H$, $\langle \mathrm{Trans}_\tau(\Theta_H), f \rangle =
\langle \Theta_H, f^H \rangle$ for any smooth orbital transfer $f^H$ of $f$. -/
theorem spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer {Δ : ΓH → ΓG →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)} {τ : TG →ₗ[R] TH}
    (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f)) {ΘH : TH →ₗ[R] R}
    (hΘ : IsStableDistribution SO ΘH) {f : TG} {fH : TH}
    (hT : IsSmoothOrbitalTransfer Δ O SO f fH) :
    spectralCharacterTransfer τ ΘH f = ΘH fH := by
  have hker : ΘH (τ f - fH) = 0 :=
    hΘ (sub_mem_stableOrbitalKernel_of_isSmoothOrbitalTransfer (hτ f) hT)
  rw [map_sub, sub_eq_zero] at hker; exact hker

/-- For a stable distribution $\Theta_H$, $\mathrm{Trans}_\tau(\Theta_H)$ is independent of the
linear transfer section $\tau$. -/
theorem spectralCharacterTransfer_indep_of_section {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)}
    {SO : ΓH → (TH →ₗ[R] R)} {τ₁ τ₂ : TG →ₗ[R] TH}
    (hτ₁ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ₁ f))
    (hτ₂ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ₂ f))
    {ΘH : TH →ₗ[R] R} (hΘ : IsStableDistribution SO ΘH) :
    spectralCharacterTransfer τ₁ ΘH = spectralCharacterTransfer τ₂ ΘH := by
  ext f; exact spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer hτ₁ hΘ (hτ₂ f)

/-- Adjoint transfer sends stable distributions on $H$ to orbitally invariant distributions on
$G$. -/
theorem isOrbitalInvariantDistribution_spectralCharacterTransfer {Δ : ΓH → ΓG →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)} {τ : TG →ₗ[R] TH}
    (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f))
    {ΘH : TH →ₗ[R] R} (hΘ : IsStableDistribution SO ΘH) :
    IsOrbitalInvariantDistribution O (spectralCharacterTransfer τ ΘH) := by
  intro f hf; rw [LinearMap.mem_ker, spectralCharacterTransfer_apply]
  exact hΘ (mem_stableOrbitalKernel_of_mem_orbitalKernel (hτ f) hf)

/-- Adjoint spectral character transfer preserves finite linear combinations of characters. -/
theorem spectralCharacterTransfer_linearCombination {ι : Type*} (s : Finset ι) (τ : TG →ₗ[R] TH)
    (c : ι → R) (Θ : ι → (TH →ₗ[R] R)) :
    spectralCharacterTransfer τ (∑ i ∈ s, c i • Θ i) =
      ∑ i ∈ s, c i • spectralCharacterTransfer τ (Θ i) := by
  change spectralCharacterTransferLinear τ (∑ i ∈ s, c i • Θ i) = _
  simp [map_sum, map_smul, spectralCharacterTransferLinear]

/-- Adjoint spectral character transfer preserves central characters when orbital transfer
intertwines the central group actions $\rho_G$ and $\rho_H$. -/
theorem spectralCharacterTransfer_centralChar {Z : Type*} {Δ : ΓH → ΓG →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)} {τ : TG →ₗ[R] TH}
    (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f))
    (ρG : Z → (TG →ₗ[R] TG)) (ρH : Z → (TH →ₗ[R] TH))
    (hequiv : ∀ z f, IsSmoothOrbitalTransfer Δ O SO (ρG z f) (ρH z (τ f)))
    {ΘH : TH →ₗ[R] R} (hΘ : IsStableDistribution SO ΘH) (ω : Z → R)
    (hω : ∀ z fH, ΘH (ρH z fH) = ω z * ΘH fH) (z : Z) (f : TG) :
    spectralCharacterTransfer τ ΘH (ρG z f) = ω z * spectralCharacterTransfer τ ΘH f := by
  rw [spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer hτ hΘ (hequiv z f),
    hω z (τ f), spectralCharacterTransfer_apply]

/-- Adjoint spectral character transfer preserves self-duality under compatible involutions. -/
theorem spectralCharacterTransfer_selfDual {Δ : ΓH → ΓG →₀ R} {O : ΓG → (TG →ₗ[R] R)}
    {SO : ΓH → (TH →ₗ[R] R)} {τ : TG →ₗ[R] TH}
    (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f))
    (ιG : TG →ₗ[R] TG) (ιH : TH →ₗ[R] TH)
    (hcompat : ∀ f, IsSmoothOrbitalTransfer Δ O SO (ιG f) (ιH (τ f)))
    {ΘH : TH →ₗ[R] R} (hΘ : IsStableDistribution SO ΘH)
    (hsd : ∀ fH, ΘH (ιH fH) = ΘH fH) (f : TG) :
    spectralCharacterTransfer τ ΘH (ιG f) = spectralCharacterTransfer τ ΘH f := by
  rw [spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer hτ hΘ (hcompat f),
    hsd (τ f), spectralCharacterTransfer_apply]

end SpectralDuality

section ComplexConjugateSelfDual

variable {ΓG ΓH TG TH : Type*}
variable [AddCommGroup TG] [Module ℂ TG] [AddCommGroup TH] [Module ℂ TH]

/-- Adjoint spectral character transfer over $\mathbb{C}$ preserves conjugate-self-duality
$\Theta(\iota(f)) = \overline{\Theta(f)}$ whenever orbital transfer is compatible with a pair
$(\iota_G, \iota_H)$ of conjugate-linear ($\mathbb{C}$-antilinear) involutions. -/
theorem spectralCharacterTransfer_conjSelfDual
    {Δ : ΓH → ΓG →₀ ℂ} {O : ΓG → (TG →ₗ[ℂ] ℂ)} {SO : ΓH → (TH →ₗ[ℂ] ℂ)}
    {τ : TG →ₗ[ℂ] TH} (hτ : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO f (τ f))
    (ιG : TG →ₛₗ[starRingEnd ℂ] TG) (ιH : TH →ₛₗ[starRingEnd ℂ] TH)
    (hcompat : ∀ f : TG, IsSmoothOrbitalTransfer Δ O SO (ιG f) (ιH (τ f)))
    {ΘH : TH →ₗ[ℂ] ℂ} (hΘ : IsStableDistribution SO ΘH)
    (hcsd : ∀ fH : TH, ΘH (ιH fH) = star (ΘH fH)) (f : TG) :
    spectralCharacterTransfer τ ΘH (ιG f) = star (spectralCharacterTransfer τ ΘH f) := by
  rw [spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer hτ hΘ (hcompat f),
    hcsd (τ f), spectralCharacterTransfer_apply]

end ComplexConjugateSelfDual

section InnerFormKottwitzSign

variable {R : Type*} [CommRing R]
variable {ΓG ΓH TG TH : Type*}
variable [AddCommGroup TG] [Module R TG] [AddCommGroup TH] [Module R TH]

private theorem kottwitzRescale_eq_intCast_mul (e : ℤˣ) (c : R) :
    kottwitzRescale e c = ((e : ℤ) : R) * c := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [kottwitzRescale_one]
  · simp [kottwitzRescale_neg_one]

private theorem kottwitzRescale_zero' (e : ℤˣ) : kottwitzRescale e (0 : R) = 0 := by
  rw [kottwitzRescale_eq_intCast_mul, mul_zero]

/-- Rescaling a transfer factor by a Kottwitz sign $e \in \{\pm 1\}$ via `kottwitzRescale`. -/
def kottwitzRescaleTransferFactor (e : ℤˣ) (Δ : ΓH → ΓG →₀ R) : ΓH → ΓG →₀ R :=
  fun γH => (Δ γH).mapRange (kottwitzRescale e) (kottwitzRescale_zero' e)

/-- Rescaling by the trivial Kottwitz sign `1` leaves the transfer factor unchanged. -/
@[simp]
theorem kottwitzRescaleTransferFactor_one (Δ : ΓH → ΓG →₀ R) :
    kottwitzRescaleTransferFactor (1 : ℤˣ) Δ = Δ := by
  funext γH; ext γ; exact kottwitzRescale_one (Δ γH γ)

/-- Multiplicativity of Kottwitz-sign rescaling on transfer factors. -/
@[simp]
theorem kottwitzRescaleTransferFactor_mul (e₁ e₂ : ℤˣ) (Δ : ΓH → ΓG →₀ R) :
    kottwitzRescaleTransferFactor e₁ (kottwitzRescaleTransferFactor e₂ Δ) =
      kottwitzRescaleTransferFactor (e₁ * e₂) Δ := by
  funext γH; ext γ; exact kottwitzRescale_mul e₁ e₂ (Δ γH γ)

/-- Rescaling a transfer factor by `e : ℤˣ` rescales `transferredOrbitalIntegral` by
`kottwitzRescale e`. -/
theorem transferredOrbitalIntegral_kottwitzRescale (e : ℤˣ) (Δ : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (γH : ΓH) (f : TG) :
    transferredOrbitalIntegral (kottwitzRescaleTransferFactor e Δ) O γH f =
      kottwitzRescale e (transferredOrbitalIntegral Δ O γH f) := by
  rw [transferredOrbitalIntegral_apply, transferredOrbitalIntegral_apply,
    kottwitzRescaleTransferFactor, Finsupp.sum_mapRange_index (by intro _; simp),
    kottwitzRescale_eq_intCast_mul, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun γ _ => by rw [kottwitzRescale_eq_intCast_mul, mul_assoc]

/-- Inner-form Kottwitz-sign matching: rescaling $\Delta_{\mathrm{qs}}$ by $e \in \{\pm 1\}$
matches $f$ to $e \cdot f^H$ iff $\Delta_{\mathrm{qs}}$ matches $f$ to $f^H$. -/
theorem isSmoothOrbitalTransfer_kottwitzRescale_iff (e : ℤˣ) (Δqs : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer (kottwitzRescaleTransferFactor e Δqs) O SO f
        (((e : ℤ) : R) • fH) ↔
      IsSmoothOrbitalTransfer Δqs O SO f fH := by
  constructor
  · intro h γH
    have hγ := h γH
    rw [map_smul, smul_eq_mul, transferredOrbitalIntegral_kottwitzRescale,
      kottwitzRescale_eq_intCast_mul] at hγ
    have he := congrArg (kottwitzRescale e) hγ
    rw [kottwitzRescale_eq_intCast_mul, kottwitzRescale_eq_intCast_mul] at he
    rcases Int.units_eq_one_or e with rfl | rfl <;> simpa using he
  · intro h γH
    rw [map_smul, smul_eq_mul, transferredOrbitalIntegral_kottwitzRescale,
      kottwitzRescale_eq_intCast_mul, h γH]

/-- Definite unitary inner-form matching between $\mathrm{U}^*(n)$ and definite $\mathrm{U}(n)$
via `kottwitzSignDefinite n` $= (-1)^{\lfloor n^2/4 \rfloor}$. -/
theorem isSmoothOrbitalTransfer_definiteUnitary_iff (n : ℕ) (Δqs : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer (kottwitzRescaleTransferFactor (kottwitzSignDefinite n) Δqs)
        O SO f (((kottwitzSignDefinite n : ℤ) : R) • fH) ↔
      IsSmoothOrbitalTransfer Δqs O SO f fH :=
  isSmoothOrbitalTransfer_kottwitzRescale_iff (kottwitzSignDefinite n) Δqs O SO f fH

/-- For even rank $n = 2m$, definite $\mathrm{U}(2m)$ matching rescales $f^H$ by $(-1)^m$. -/
theorem isSmoothOrbitalTransfer_definiteUnitary_two_mul (m : ℕ) (Δqs : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer (kottwitzRescaleTransferFactor (kottwitzSignDefinite (2 * m)) Δqs)
        O SO f (((-1 : R) ^ m) • fH) ↔
      IsSmoothOrbitalTransfer Δqs O SO f fH := by
  have hcast : ((kottwitzSignDefinite (2 * m) : ℤ) : R) = (-1 : R) ^ m := by
    rw [kottwitzSignDefinite_two_mul]; simp
  rw [← hcast]
  exact isSmoothOrbitalTransfer_definiteUnitary_iff (2 * m) Δqs O SO f fH

/-- For ranks $n \equiv 2 \pmod{4}$ (such as $\mathrm{U}(2)$), definite matching negates $f^H$. -/
theorem isSmoothOrbitalTransfer_definiteUnitary_neg_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2)
    (Δqs : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer (kottwitzRescaleTransferFactor (kottwitzSignDefinite n) Δqs)
        O SO f (-fH) ↔
      IsSmoothOrbitalTransfer Δqs O SO f fH := by
  have hneg : (((kottwitzSignDefinite n : ℤ) : R) • fH) = -fH := by
    rw [(kottwitzSignDefinite_eq_neg_one_iff n).mpr hn]; simp
  rw [← hneg]
  exact isSmoothOrbitalTransfer_definiteUnitary_iff n Δqs O SO f fH

/-- For odd rank $n$ (such as $\mathrm{U}(1)$ and $\mathrm{U}(3)$), definite and quasi-split
smooth orbital transfers coincide verbatim. -/
theorem isSmoothOrbitalTransfer_definiteUnitary_of_odd {n : ℕ} (hn : Odd n)
    (Δqs : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer (kottwitzRescaleTransferFactor (kottwitzSignDefinite n) Δqs)
        O SO f fH ↔
      IsSmoothOrbitalTransfer Δqs O SO f fH := by
  rw [kottwitzSignDefinite_of_odd hn, kottwitzRescaleTransferFactor_one]

/-- Elliptic endoscopic definite sign ratio matching for
$\mathrm{U}(n_1) \times \mathrm{U}(n_2) \hookrightarrow \mathrm{U}(n_1 + n_2)$. -/
theorem isSmoothOrbitalTransfer_endoscopicDefiniteSignRatio_iff (n₁ n₂ : ℕ)
    (Δqs : ΓH → ΓG →₀ R) (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer
        (kottwitzRescaleTransferFactor (endoscopicDefiniteSignRatio n₁ n₂) Δqs)
        O SO f (((endoscopicDefiniteSignRatio n₁ n₂ : ℤ) : R) • fH) ↔
      IsSmoothOrbitalTransfer Δqs O SO f fH :=
  isSmoothOrbitalTransfer_kottwitzRescale_iff (endoscopicDefiniteSignRatio n₁ n₂) Δqs O SO f fH

/-- Rescaling a transfer factor by a unit $u \in R^\times$ (cocycle / basepoint shift). -/
def unitRescaleTransferFactor (u : Rˣ) (Δ : ΓH → ΓG →₀ R) : ΓH → ΓG →₀ R :=
  fun γH => (u : R) • Δ γH

/-- Cocycle / basepoint-shift equivariance: shifting $\Delta$ by $u^{-1} = \kappa(c_0)^{-1}$
rescales matching test functions by $u^{-1}$. -/
theorem isSmoothOrbitalTransfer_basepointShift_iff (u : Rˣ) (Δ : ΓH → ΓG →₀ R)
    (O : ΓG → (TG →ₗ[R] R)) (SO : ΓH → (TH →ₗ[R] R)) (f : TG) (fH : TH) :
    IsSmoothOrbitalTransfer (unitRescaleTransferFactor u⁻¹ Δ) O SO f ((u⁻¹ : Rˣ) • fH) ↔
      IsSmoothOrbitalTransfer Δ O SO f fH := by
  have htr : ∀ γH : ΓH,
      transferredOrbitalIntegral (unitRescaleTransferFactor u⁻¹ Δ) O γH f =
        ((u⁻¹ : Rˣ) : R) * transferredOrbitalIntegral Δ O γH f := fun γH => by
    rw [transferredOrbitalIntegral_apply, transferredOrbitalIntegral_apply,
      unitRescaleTransferFactor,
      Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by intro _ _; simp),
      Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => by simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  constructor
  · intro h γH
    have hγ := h γH
    rw [htr γH, Units.smul_def, map_smul, smul_eq_mul] at hγ
    simpa [← mul_assoc] using congrArg (fun x => (u : R) * x) hγ
  · intro h γH
    rw [htr γH, Units.smul_def, map_smul, smul_eq_mul, h γH]

/-- Functoriality of cocycle/basepoint shifts under composition $u_1 \cdot u_2$. -/
@[simp]
theorem unitRescaleTransferFactor_mul (u₁ u₂ : Rˣ) (Δ : ΓH → ΓG →₀ R) :
    unitRescaleTransferFactor u₁ (unitRescaleTransferFactor u₂ Δ) =
      unitRescaleTransferFactor (u₁ * u₂) Δ := by
  funext γH; ext γ; simp [unitRescaleTransferFactor, mul_assoc]

end InnerFormKottwitzSign

/-! ### Section 3: Twisted Base-Change Orbital Transfer and Parabolic Constant-Term Descent -/

section TwistedBaseChange

variable {R : Type*} [CommRing R]
variable {Γt ΓG TGt TG : Type*}
variable [AddCommGroup TGt] [Module R TGt] [AddCommGroup TG] [Module R TG]

/-- A family of twisted orbital integrals `TO` is $\theta$-invariant with respect to a linear
endomorphism $\theta : T_{\tilde{G}} \to_R T_{\tilde{G}}$ when $TO_\delta(\theta \tilde{f}) =
TO_\delta(\tilde{f})$ for every $\delta$ and $\tilde{f}$. -/
def IsThetaInvariantOrbital (θ : TGt →ₗ[R] TGt) (TO : Γt → (TGt →ₗ[R] R)) : Prop :=
  ∀ δ : Γt, ∀ fTilde : TGt, TO δ (θ fTilde) = TO δ fTilde

/-- Twisted base-change orbital matching between $\tilde{G} = \mathrm{Res}_{E/F}\mathrm{GL}_n
\rtimes \langle\theta\rangle$ and $G = \mathrm{U}(n)$: for every $\gamma \in \Gamma_G$,
$SO_\gamma(f^G) = \sum_\delta \Delta_{\mathrm{BC}}(\gamma, \delta) TO_\delta(\tilde{f})$. -/
def IsTwistedBaseChangeTransfer (ΔBC : ΓG → Γt →₀ R)
    (TO : Γt → (TGt →ₗ[R] R)) (SO : ΓG → (TG →ₗ[R] R)) (fTilde : TGt) (fG : TG) : Prop :=
  IsSmoothOrbitalTransfer ΔBC TO SO fTilde fG

/-- Under $\theta$-invariance of twisted orbital integrals, $\tilde{f}$ and $\theta\tilde{f}$ have
identical twisted base-change transfers. -/
theorem isTwistedBaseChangeTransfer_theta_iff {θ : TGt →ₗ[R] TGt}
    {ΔBC : ΓG → Γt →₀ R} {TO : Γt → (TGt →ₗ[R] R)} {SO : ΓG → (TG →ₗ[R] R)}
    (hθ : IsThetaInvariantOrbital θ TO) (fTilde : TGt) (fG : TG) :
    IsTwistedBaseChangeTransfer ΔBC TO SO (θ fTilde) fG ↔
      IsTwistedBaseChangeTransfer ΔBC TO SO fTilde fG := by
  have heq : ∀ γ : ΓG, transferredOrbitalIntegral ΔBC TO γ (θ fTilde) =
      transferredOrbitalIntegral ΔBC TO γ fTilde := fun γ => by
    rw [transferredOrbitalIntegral_apply, transferredOrbitalIntegral_apply]
    exact Finsupp.sum_congr fun δ _ => by rw [hθ δ fTilde]
  exact forall_congr' fun γ => by rw [heq γ]

/-- Over a ring where `2` is invertible, any $\theta$-anti-invariant test function
($\theta\tilde{f} = -\tilde{f}$) lies in the twisted orbital-integral kernel `orbitalKernel TO`. -/
theorem thetaAntiInvariant_mem_orbitalKernel [Invertible (2 : R)]
    {θ : TGt →ₗ[R] TGt} {TO : Γt → (TGt →ₗ[R] R)}
    (hθ : IsThetaInvariantOrbital θ TO) {fTilde : TGt} (hanti : θ fTilde = -fTilde) :
    fTilde ∈ orbitalKernel TO := by
  rw [mem_orbitalKernel_iff]
  intro δ
  have h1 : TO δ fTilde = -TO δ fTilde := by
    calc
      TO δ fTilde = TO δ (θ fTilde) := (hθ δ fTilde).symm
      _ = TO δ (-fTilde) := by rw [hanti]
      _ = -TO δ fTilde := map_neg (TO δ) fTilde
  have h2 : (2 : R) * TO δ fTilde = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h1
  calc
    TO δ fTilde = ⅟(2 : R) * ((2 : R) * TO δ fTilde) := by rw [invOf_mul_cancel_left]
    _ = 0 := by rw [h2, mul_zero]

/-- Vanishing of twisted base-change transfer on $\theta$-anti-invariant test functions: if `TO`
is $\theta$-invariant and $\theta\tilde{f} = -\tilde{f}$, then any smooth base-change transfer
$f^G$ of $\tilde{f}$ lies in `stableOrbitalKernel SO`. -/
theorem thetaAntiInvariant_transfer_mem_stableOrbitalKernel [Invertible (2 : R)]
    {θ : TGt →ₗ[R] TGt} {ΔBC : ΓG → Γt →₀ R} {TO : Γt → (TGt →ₗ[R] R)}
    {SO : ΓG → (TG →ₗ[R] R)} (hθ : IsThetaInvariantOrbital θ TO)
    {fTilde : TGt} {fG : TG} (hanti : θ fTilde = -fTilde)
    (hT : IsTwistedBaseChangeTransfer ΔBC TO SO fTilde fG) :
    fG ∈ stableOrbitalKernel SO :=
  mem_stableOrbitalKernel_of_mem_orbitalKernel hT (thetaAntiInvariant_mem_orbitalKernel hθ hanti)

/-- The $\theta$-symmetrization operator $\tilde{f} \mapsto \tfrac{1}{2}(\tilde{f} +
\theta\tilde{f})$ on twisted test functions. -/
def thetaSymm [Invertible (2 : R)] (θ : TGt →ₗ[R] TGt) : TGt →ₗ[R] TGt :=
  ⅟(2 : R) • (LinearMap.id + θ)

/-- When $\theta$ is an involution ($\theta^2 = \mathrm{id}$), `thetaSymm θ fTilde` is
$\theta$-invariant. -/
theorem theta_thetaSymm [Invertible (2 : R)] {θ : TGt →ₗ[R] TGt}
    (hinv : ∀ f : TGt, θ (θ f) = f) (fTilde : TGt) :
    θ (thetaSymm θ fTilde) = thetaSymm θ fTilde := by
  simp only [thetaSymm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    map_smul, map_add, hinv, add_comm]

/-- Under $\theta$-invariance of `TO`, replacing $\tilde{f}$ by its $\theta$-symmetrization
`thetaSymm θ fTilde` preserves twisted base-change orbital transfer. -/
theorem isTwistedBaseChangeTransfer_thetaSymm_iff [Invertible (2 : R)]
    {θ : TGt →ₗ[R] TGt} {ΔBC : ΓG → Γt →₀ R} {TO : Γt → (TGt →ₗ[R] R)}
    {SO : ΓG → (TG →ₗ[R] R)} (hθ : IsThetaInvariantOrbital θ TO)
    (fTilde : TGt) (fG : TG) :
    IsTwistedBaseChangeTransfer ΔBC TO SO (thetaSymm θ fTilde) fG ↔
      IsTwistedBaseChangeTransfer ΔBC TO SO fTilde fG := by
  have hTO : ∀ δ : Γt, TO δ (thetaSymm θ fTilde) = TO δ fTilde := fun δ => by
    simp only [thetaSymm, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      map_smul, map_add, smul_eq_mul, hθ δ fTilde, ← two_mul, invOf_mul_cancel_left]
  have heq : ∀ γ : ΓG, transferredOrbitalIntegral ΔBC TO γ (thetaSymm θ fTilde) =
      transferredOrbitalIntegral ΔBC TO γ fTilde := fun γ => by
    rw [transferredOrbitalIntegral_apply, transferredOrbitalIntegral_apply]
    exact Finsupp.sum_congr fun δ _ => by rw [hTO δ]
  exact forall_congr' fun γ => by rw [heq γ]

/-- Swap-contragredient equivariance: if a linear endomorphism $\iota$ is compatible with a
matching linear endomorphism $\iota_G$ on $T_G$ via twisted base-change transfer, then any
matching pair $(\tilde{f}, f^G)$ maps to the matching pair $(\iota(\theta\tilde{f}),
\iota_G(f^G))$. -/
theorem isTwistedBaseChangeTransfer_swapContragredient {θ ι : TGt →ₗ[R] TGt} {ιG : TG →ₗ[R] TG}
    {ΔBC : ΓG → Γt →₀ R} {TO : Γt → (TGt →ₗ[R] R)} {SO : ΓG → (TG →ₗ[R] R)}
    (hθ : IsThetaInvariantOrbital θ TO)
    (hcompat : ∀ fTilde fG, IsTwistedBaseChangeTransfer ΔBC TO SO fTilde fG →
      IsTwistedBaseChangeTransfer ΔBC TO SO (ι fTilde) (ιG fG))
    {fTilde : TGt} {fG : TG} (hT : IsTwistedBaseChangeTransfer ΔBC TO SO fTilde fG) :
    IsTwistedBaseChangeTransfer ΔBC TO SO (ι (θ fTilde)) (ιG fG) :=
  hcompat (θ fTilde) fG ((isTwistedBaseChangeTransfer_theta_iff hθ fTilde fG).mpr hT)

/-- Norm-fiber locality: if `ΔBC γ` is supported on the norm fiber $\{\delta \mid N(\delta) =
\gamma\}$, then `transferredOrbitalIntegral ΔBC TO γ fTilde` depends only on `TO δ fTilde` for
classes $\delta$ in that norm fiber. -/
theorem transferredOrbitalIntegral_congr_normFiber (N : Γt → ΓG)
    {ΔBC : ΓG → Γt →₀ R} {TO₁ TO₂ : Γt → (TGt →ₗ[R] R)} {γ : ΓG}
    (hsupp : ∀ δ ∈ (ΔBC γ).support, N δ = γ) (fTilde : TGt)
    (hagree : ∀ δ : Γt, N δ = γ → TO₁ δ fTilde = TO₂ δ fTilde) :
    transferredOrbitalIntegral ΔBC TO₁ γ fTilde =
      transferredOrbitalIntegral ΔBC TO₂ γ fTilde := by
  rw [transferredOrbitalIntegral_apply, transferredOrbitalIntegral_apply]
  exact Finsupp.sum_congr fun δ hδ => by rw [hagree δ (hsupp δ hδ)]

end TwistedBaseChange

section ParabolicDescent

variable {R : Type*} [CommRing R]
variable {ΓG ΓH ΓM ΓMH TG TH TM TMH : Type*}
variable [AddCommGroup TG] [Module R TG] [AddCommGroup TH] [Module R TH]
variable [AddCommGroup TM] [Module R TM] [AddCommGroup TMH] [Module R TMH]

/-- Commutativity of smooth orbital transfer with parabolic constant-term descent ($f \mapsto f_P$,
$f^H \mapsto (f^H)_{P_H}$): when orbital integrals descend along Levi embeddings
$\iota_G : \Gamma_M \to \Gamma_G$, $\iota_H : \Gamma_{M_H} \to \Gamma_H$ and the transfer factor
restricts cleanly to the Levi blocks via $\Delta(\iota_H(\gamma_{M_H})) =
\mathrm{mapDomain}\,\iota_G(\Delta_M(\gamma_{M_H}))$, every smooth transfer pair descends to a
smooth Levi transfer pair. -/
theorem isSmoothOrbitalTransfer_parabolicDescent
    {Δ : ΓH → ΓG →₀ R} {ΔM : ΓMH → ΓM →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)}
    {OM : ΓM → (TM →ₗ[R] R)} {SOMH : ΓMH → (TMH →ₗ[R] R)}
    (constTermG : TG →ₗ[R] TM) (constTermH : TH →ₗ[R] TMH)
    (ιG : ΓM → ΓG) (ιH : ΓMH → ΓH)
    (hOG : ∀ γM f, OM γM (constTermG f) = O (ιG γM) f)
    (hOH : ∀ γMH fH, SOMH γMH (constTermH fH) = SO (ιH γMH) fH)
    (hΔ : ∀ γMH, Δ (ιH γMH) = (ΔM γMH).mapDomain ιG)
    {f : TG} {fH : TH} (hT : IsSmoothOrbitalTransfer Δ O SO f fH) :
    IsSmoothOrbitalTransfer ΔM OM SOMH (constTermG f) (constTermH fH) := by
  intro γMH
  rw [hOH γMH fH, hT (ιH γMH), transferredOrbitalIntegral_apply, transferredOrbitalIntegral_apply,
    hΔ γMH, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  exact Finsupp.sum_congr fun γM _ => by rw [hOG γM f]

/-- Dual compatibility of parabolic induction $\mathrm{Ind}_{P_H}^H(\Theta_{M_H}) = \Theta_{M_H}
\circ (\cdot)_{P_H}$ with adjoint spectral character transfer: for any stable Levi character
$\Theta_{M_H}$, $\mathrm{Trans}(\mathrm{Ind}_{P_H}^H(\Theta_{M_H})) =
\mathrm{Ind}_P^G(\mathrm{Trans}_M(\Theta_{M_H}))$. -/
theorem spectralCharacterTransfer_parabolicInduction
    {Δ : ΓH → ΓG →₀ R} {ΔM : ΓMH → ΓM →₀ R}
    {O : ΓG → (TG →ₗ[R] R)} {SO : ΓH → (TH →ₗ[R] R)}
    {OM : ΓM → (TM →ₗ[R] R)} {SOMH : ΓMH → (TMH →ₗ[R] R)}
    (constTermG : TG →ₗ[R] TM) (constTermH : TH →ₗ[R] TMH)
    (ιG : ΓM → ΓG) (ιH : ΓMH → ΓH)
    (hOG : ∀ γM f, OM γM (constTermG f) = O (ιG γM) f)
    (hOH : ∀ γMH fH, SOMH γMH (constTermH fH) = SO (ιH γMH) fH)
    (hΔ : ∀ γMH, Δ (ιH γMH) = (ΔM γMH).mapDomain ιG)
    {τ : TG →ₗ[R] TH} (hτ : ∀ f, IsSmoothOrbitalTransfer Δ O SO f (τ f))
    {τM : TM →ₗ[R] TMH} (hτM : ∀ fM, IsSmoothOrbitalTransfer ΔM OM SOMH fM (τM fM))
    {ΘMH : TMH →ₗ[R] R} (hΘ : IsStableDistribution SOMH ΘMH) :
    spectralCharacterTransfer τ (ΘMH.comp constTermH) =
      (spectralCharacterTransfer τM ΘMH).comp constTermG := by
  ext f
  have hdesc : IsSmoothOrbitalTransfer ΔM OM SOMH (constTermG f) (constTermH (τ f)) :=
    isSmoothOrbitalTransfer_parabolicDescent constTermG constTermH ιG ιH hOG hOH hΔ (hτ f)
  exact (spectralCharacterTransfer_eq_of_isSmoothOrbitalTransfer hτM hΘ hdesc).symm

end ParabolicDescent

/-! ### Section 4: Local-to-Global Restricted Tensor-Product Matching -/

section LocalToGlobal

variable {R : Type*} [CommRing R]
variable {Place : Type*} [DecidableEq Place]
variable {ΓG ΓH TG TH : Place → Type*}
variable [∀ v, AddCommGroup (TG v)] [∀ v, Module R (TG v)]
variable [∀ v, AddCommGroup (TH v)] [∀ v, Module R (TH v)]

/-- Global product of local stable orbital integrals over a finite set of places `S`. -/
def globalStableOrbitalProd (S : Finset Place)
    (SO : (v : Place) → ΓH v → (TH v →ₗ[R] R))
    (γH : (v : Place) → ΓH v) (fH : (v : Place) → TH v) : R :=
  ∏ v ∈ S, SO v (γH v) (fH v)

/-- Global product of local orbital integrals over a finite set of places `S`. -/
def globalOrbitalProd (S : Finset Place)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (γG : (v : Place) → ΓG v) (f : (v : Place) → TG v) : R :=
  ∏ v ∈ S, O v (γG v) (f v)

/-- Global product transfer factor $\Delta_{\mathbb{A}}(\gamma_H, \gamma_G) =
\prod_{v \in S} \Delta_v(\gamma_{H,v}, \gamma_{G,v})$ over a finite set of places `S`. -/
def globalTransferFactorProd (S : Finset Place)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (γH : (v : Place) → ΓH v) (γG : (v : Place) → ΓG v) : R :=
  ∏ v ∈ S, Δ v (γH v) (γG v)

/-- Global transferred orbital integral expanded over the finite product of local transfer-factor
supports $\prod_{v \in S} \mathrm{supp}(\Delta_v(\gamma_{H,v}))$, weighting each global tuple by
the product transfer factor $\Delta_{\mathbb{A}}$ and product orbital integral $O_{\mathbb{A}}$. -/
def globalTransferredOrbitalSum (S : Finset Place)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (γH : (v : Place) → ΓH v) (f : (v : Place) → TG v) : R :=
  ∑ γ ∈ S.pi (fun v => (Δ v (γH v)).support),
    (∏ v ∈ S.attach, Δ v.1 (γH v.1) (γ v.1 v.2)) *
      (∏ v ∈ S.attach, O v.1 (γ v.1 v.2) (f v.1))

/-- Exact factorization of `globalTransferredOrbitalSum` into the product over `v ∈ S` of local
transferred orbital integrals. -/
theorem globalTransferredOrbitalSum_eq_prod (S : Finset Place)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (γH : (v : Place) → ΓH v) (f : (v : Place) → TG v) :
    globalTransferredOrbitalSum S Δ O γH f =
      ∏ v ∈ S, transferredOrbitalIntegral (Δ v) (O v) (γH v) (f v) := by
  rw [globalTransferredOrbitalSum]
  have hprod : ∏ v ∈ S, transferredOrbitalIntegral (Δ v) (O v) (γH v) (f v) =
      ∏ v ∈ S, ∑ γ ∈ (Δ v (γH v)).support, Δ v (γH v) γ * O v γ (f v) :=
    Finset.prod_congr rfl fun v _ => by rw [transferredOrbitalIntegral_apply, Finsupp.sum]
  rw [hprod, Finset.prod_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Exact factorization of global $\kappa$-orbital integrals over $\prod_{v \in S} s_v$ into the
product of local $\kappa_v$-orbital integrals. -/
theorem global_kappaOrbitalIntegral_eq_prod (S : Finset Place)
    (κ : (v : Place) → ΓG v → R) (s : (v : Place) → Finset (ΓG v))
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R)) (f : (v : Place) → TG v) :
    ∑ γ ∈ S.pi s,
        (∏ v ∈ S.attach, κ v.1 (γ v.1 v.2)) * (∏ v ∈ S.attach, O v.1 (γ v.1 v.2) (f v.1)) =
      ∏ v ∈ S, smoothKappaOrbitalIntegral (κ v) (s v) (O v) (f v) := by
  have hprod : ∏ v ∈ S, smoothKappaOrbitalIntegral (κ v) (s v) (O v) (f v) =
      ∏ v ∈ S, ∑ γ ∈ s v, κ v γ * O v γ (f v) :=
    Finset.prod_congr rfl fun v _ => kappaOrbitalIntegral_apply (κ v) (s v) (O v) (f v)
  rw [hprod, Finset.prod_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- Local-to-global restricted tensor-product matching: if `f v` transfers smoothly to `fH v` at
every place `v ∈ S`, then the global stable orbital product equals the global transferred orbital
sum. -/
theorem global_smoothOrbitalTransfer_of_local (S : Finset Place)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (SO : (v : Place) → ΓH v → (TH v →ₗ[R] R))
    (f : (v : Place) → TG v) (fH : (v : Place) → TH v)
    (hloc : ∀ v ∈ S, IsSmoothOrbitalTransfer (Δ v) (O v) (SO v) (f v) (fH v))
    (γH : (v : Place) → ΓH v) :
    globalStableOrbitalProd S SO γH fH = globalTransferredOrbitalSum S Δ O γH f := by
  rw [globalStableOrbitalProd, globalTransferredOrbitalSum_eq_prod]
  exact Finset.prod_congr rfl fun v hv => hloc v hv (γH v)

/-- Extending a restricted tensor product from `S` to a larger finite set `S' ⊇ S` by unramified
places where both the spherical stable and transferred orbital integrals equal `1` preserves global
orbital matching. -/
theorem global_smoothOrbitalTransfer_extend_unramified {S S' : Finset Place} (hsub : S ⊆ S')
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (SO : (v : Place) → ΓH v → (TH v →ₗ[R] R))
    (γH : (v : Place) → ΓH v) (f : (v : Place) → TG v) (fH : (v : Place) → TH v)
    (hmatch : globalStableOrbitalProd S SO γH fH = globalTransferredOrbitalSum S Δ O γH f)
    (hunramSO : ∀ v ∈ S', v ∉ S → SO v (γH v) (fH v) = 1)
    (hunramTr : ∀ v ∈ S', v ∉ S → transferredOrbitalIntegral (Δ v) (O v) (γH v) (f v) = 1) :
    globalStableOrbitalProd S' SO γH fH = globalTransferredOrbitalSum S' Δ O γH f := by
  rw [globalStableOrbitalProd, ← Finset.prod_subset hsub hunramSO]
  rw [globalTransferredOrbitalSum_eq_prod, ← Finset.prod_subset hsub hunramTr]
  rw [← globalStableOrbitalProd, ← globalTransferredOrbitalSum_eq_prod]
  exact hmatch

/-- Rescaling each local transfer factor `Δ v` by a local Kottwitz sign `e v : ℤˣ` rescales the
global transferred orbital sum by `∏ v ∈ S, e v`. -/
theorem globalTransferredOrbitalSum_kottwitzRescale (S : Finset Place) (e : Place → ℤˣ)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (γH : (v : Place) → ΓH v) (f : (v : Place) → TG v) :
    globalTransferredOrbitalSum S (fun v => kottwitzRescaleTransferFactor (e v) (Δ v)) O γH f =
      kottwitzRescale (∏ v ∈ S, e v) (globalTransferredOrbitalSum S Δ O γH f) := by
  rw [globalTransferredOrbitalSum_eq_prod, globalTransferredOrbitalSum_eq_prod,
    ← prod_kottwitzRescale]
  exact Finset.prod_congr rfl fun v _ =>
    transferredOrbitalIntegral_kottwitzRescale (e v) (Δ v) (O v) (γH v) (f v)

/-- Artin--Kottwitz global sign cancellation for smooth orbital transfer: whenever the product of
local Kottwitz signs satisfies $\prod_{v \in S} e(G_v) = 1$, local quasi-split orbital matching
yields global matching for the Kottwitz-rescaled transfer factors with net sign $+1$. -/
theorem global_smoothOrbitalTransfer_artinKottwitz (S : Finset Place) (e : Place → ℤˣ)
    (he : ∏ v ∈ S, e v = 1)
    (Δ : (v : Place) → ΓH v → ΓG v →₀ R)
    (O : (v : Place) → ΓG v → (TG v →ₗ[R] R))
    (SO : (v : Place) → ΓH v → (TH v →ₗ[R] R))
    (f : (v : Place) → TG v) (fH : (v : Place) → TH v)
    (hloc : ∀ v ∈ S, IsSmoothOrbitalTransfer (Δ v) (O v) (SO v) (f v) (fH v))
    (γH : (v : Place) → ΓH v) :
    globalStableOrbitalProd S SO γH fH =
      globalTransferredOrbitalSum S
        (fun v => kottwitzRescaleTransferFactor (e v) (Δ v)) O γH f := by
  rw [globalTransferredOrbitalSum_kottwitzRescale, he, kottwitzRescale_one]
  exact global_smoothOrbitalTransfer_of_local S Δ O SO f fH hloc γH

end LocalToGlobal

section GlobalUnitaryReciprocity

variable {R : Type*} [CommRing R]
variable {V W : Type*} [Fintype V] [DecidableEq W]

/-- Global unitary reciprocity bridge to `KottwitzSignProduct`: for a global unitary group
`G : GlobalUnitaryInvariants V W` satisfying the Artin--Kottwitz product formula
`globalKottwitzSignProd G = 1`, the archimedean-times-finite product of locally Kottwitz-rescaled
transferred orbital integrals matches the unrescaled quasi-split product identically. -/
theorem global_unitary_smoothOrbitalTransfer_of_kottwitzProduct_one
    [DecidableEq V]
    {ΓGInf ΓHInf TGInf THInf : V → Type*}
    [∀ v, AddCommGroup (TGInf v)] [∀ v, Module R (TGInf v)]
    [∀ v, AddCommGroup (THInf v)] [∀ v, Module R (THInf v)]
    {ΓGFin ΓHFin TGFin THFin : W → Type*}
    [∀ w, AddCommGroup (TGFin w)] [∀ w, Module R (TGFin w)]
    [∀ w, AddCommGroup (THFin w)] [∀ w, Module R (THFin w)]
    (G : GlobalUnitaryInvariants V W) {T : Finset W}
    (hsub : G.nonQuasiSplit ⊆ T) (hprod : globalKottwitzSignProd G = 1)
    (ΔInf : (v : V) → ΓHInf v → ΓGInf v →₀ R)
    (OInf : (v : V) → ΓGInf v → (TGInf v →ₗ[R] R))
    (SOInf : (v : V) → ΓHInf v → (THInf v →ₗ[R] R))
    (fInf : (v : V) → TGInf v) (fHInf : (v : V) → THInf v)
    (hlocInf : ∀ v : V, IsSmoothOrbitalTransfer (ΔInf v) (OInf v) (SOInf v) (fInf v) (fHInf v))
    (ΔFin : (w : W) → ΓHFin w → ΓGFin w →₀ R)
    (OFin : (w : W) → ΓGFin w → (TGFin w →ₗ[R] R))
    (SOFin : (w : W) → ΓHFin w → (THFin w →ₗ[R] R))
    (fFin : (w : W) → TGFin w) (fHFin : (w : W) → THFin w)
    (hlocFin : ∀ w ∈ T, IsSmoothOrbitalTransfer (ΔFin w) (OFin w) (SOFin w) (fFin w) (fHFin w))
    (γHInf : (v : V) → ΓHInf v) (γHFin : (w : W) → ΓHFin w) :
    globalStableOrbitalProd Finset.univ SOInf γHInf fHInf *
        globalStableOrbitalProd T SOFin γHFin fHFin =
      globalTransferredOrbitalSum Finset.univ
          (fun v => kottwitzRescaleTransferFactor
            (kottwitzSignArch (G.archPos v) (G.archNeg v)) (ΔInf v)) OInf γHInf fInf *
        globalTransferredOrbitalSum T
          (fun w => kottwitzRescaleTransferFactor (finiteKottwitzSignAt G w) (ΔFin w))
          OFin γHFin fFin := by
  have h1 := global_twisted_trace_invariant_under_kottwitzRescale (R := R) G hsub hprod
    ({()} : Finset Unit) (fun _ => (1 : R))
    (fun _ v => transferredOrbitalIntegral (ΔInf v) (OInf v) (γHInf v) (fInf v))
    (fun _ w => transferredOrbitalIntegral (ΔFin w) (OFin w) (γHFin w) (fFin w))
  simp only [Finset.sum_singleton, one_mul] at h1
  rw [globalTransferredOrbitalSum_kottwitzRescale, globalTransferredOrbitalSum_kottwitzRescale]
  rw [globalTransferredOrbitalSum_eq_prod, globalTransferredOrbitalSum_eq_prod]
  rw [← prod_kottwitzRescale, ← prod_kottwitzRescale, h1]
  rw [globalStableOrbitalProd, globalStableOrbitalProd]
  congr 1
  · exact Finset.prod_congr rfl fun v _ => hlocInf v (γHInf v)
  · exact Finset.prod_congr rfl fun w hw => hlocFin w hw (γHFin w)

/-- Global endoscopic sign-ratio cancellation for an elliptic endoscopic triple $(G, H_1, H_2)$:
when `G`, `H₁`, `H₂` all satisfy the global Kottwitz sign product formula, the product of local
endoscopic sign ratios $e(G_v)/(e(H_{1,v}) e(H_{2,v}))$ equals `1` across all archimedean and
finite places, so global smooth orbital transfer requires no residual global sign factor. -/
theorem global_endoscopic_unitary_transfer_signRatio_one
    (G H₁ H₂ : GlobalUnitaryInvariants V W) {T : Finset W}
    (hG : G.nonQuasiSplit ⊆ T) (hH₁ : H₁.nonQuasiSplit ⊆ T) (hH₂ : H₂.nonQuasiSplit ⊆ T)
    (hpG : globalKottwitzSignProd G = 1) (hp₁ : globalKottwitzSignProd H₁ = 1)
    (hp₂ : globalKottwitzSignProd H₂ = 1)
    (cInf : V → R) (cFin : W → R) :
    (∏ v : V, kottwitzRescale
        (kottwitzSignArch (G.archPos v) (G.archNeg v) /
          (kottwitzSignArch (H₁.archPos v) (H₁.archNeg v) *
            kottwitzSignArch (H₂.archPos v) (H₂.archNeg v))) (cInf v)) *
      (∏ w ∈ T, kottwitzRescale
        (finiteKottwitzSignAt G w /
          (finiteKottwitzSignAt H₁ w * finiteKottwitzSignAt H₂ w)) (cFin w)) =
      (∏ v : V, cInf v) * (∏ w ∈ T, cFin w) := by
  have h := global_endoscopic_sign_ratio_prod_eq_one G H₁ H₂ hG hH₁ hH₂ hpG hp₁ hp₂
  rw [prod_kottwitzRescale, prod_kottwitzRescale, kottwitzRescale_mul_kottwitzRescale, h,
    kottwitzRescale_one]

end GlobalUnitaryReciprocity

/-! ### Section 5: Explicit Low-Rank Transfer ($n = 1, 2, 3$) and Sharpness Counterexamples -/

section LowRankTransfer

/-- For rank $n = 1$ ($\mathrm{U}(1)$), the definite Kottwitz sign equals $+1$, so definite and
quasi-split transfer factors coincide identically. -/
theorem u1_definite_transferFactor_eq {R ΓG ΓH : Type*} [CommRing R] (Δ : ΓH → ΓG →₀ R) :
    kottwitzRescaleTransferFactor (kottwitzSignDefinite 1) Δ = Δ := by
  rw [kottwitzSignDefinite_one, kottwitzRescaleTransferFactor_one]

/-- Exact two-point Fourier inversion over $\mathbb{C}$: individual orbital integrals
$(o_0, o_1)$ are uniquely recovered from the stable sum $s = o_0 + o_1$ and the $\kappa$-difference
$d = o_0 - o_1$. -/
theorem fourierInversion_twoPoint (o₀ o₁ : ℂ) :
    ((o₀ + o₁) + (o₀ - o₁)) / 2 = o₀ ∧ ((o₀ + o₁) - (o₀ - o₁)) / 2 = o₁ := by
  constructor <;> ring

/-- Explicit quasi-split elliptic endoscopic transfer factor for
$\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(1, 1)$ on the two rational classes
`Fin 2` inside a regular elliptic stable class: $\Delta_{\mathrm{qs}}(0) = +1$,
$\Delta_{\mathrm{qs}}(1) = -1$. -/
def u2TransferFactorQS : Unit → Fin 2 →₀ ℂ :=
  fun _ => Finsupp.equivFunOnFinite.symm ![(1 : ℂ), -1]

/-- Explicit definite elliptic endoscopic transfer factor for
$\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(2)$, obtained by rescaling
`u2TransferFactorQS` by `kottwitzSignDefinite 2` $= -1$. -/
def u2TransferFactorDef : Unit → Fin 2 →₀ ℂ :=
  kottwitzRescaleTransferFactor (kottwitzSignDefinite 2) u2TransferFactorQS

/-- Closed-form transfer table for $\mathrm{U}(1) \times \mathrm{U}(1) \hookrightarrow
\mathrm{U}(2)$: quasi-split $\mathrm{U}(1, 1)$ gives $O_0(f) - O_1(f)$, while definite
$\mathrm{U}(2)$ gives the sign-flipped $O_1(f) - O_0(f)$. -/
theorem u2_transferredOrbitalIntegral_qs_and_def {TG : Type*} [AddCommGroup TG] [Module ℂ TG]
    (O : Fin 2 → (TG →ₗ[ℂ] ℂ)) (f : TG) :
    transferredOrbitalIntegral u2TransferFactorQS O () f = O 0 f - O 1 f ∧
      transferredOrbitalIntegral u2TransferFactorDef O () f = O 1 f - O 0 f := by
  have hqs : transferredOrbitalIntegral u2TransferFactorQS O () f = O 0 f - O 1 f := by
    rw [transferredOrbitalIntegral_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp [Fin.sum_univ_two, u2TransferFactorQS]
    ring
  refine ⟨hqs, ?_⟩
  rw [u2TransferFactorDef, transferredOrbitalIntegral_kottwitzRescale, kottwitzSignDefinite_two,
    kottwitzRescale_neg_one, hqs]
  ring

/-- Explicit rank-$2$ Fourier inversion recovery: from the stable orbital integral
$SO_{\mathrm{U}(2)}(f) = O_0(f) + O_1(f)$ and either a quasi-split transfer `fHqs` or a definite
transfer `fHdef`, both rational orbital integrals $O_0(f)$ and $O_1(f)$ are recovered in closed
form. -/
theorem u2_smoothOrbitalTransfer_inversion {TG TH : Type*} [AddCommGroup TG] [Module ℂ TG]
    [AddCommGroup TH] [Module ℂ TH]
    (O : Fin 2 → (TG →ₗ[ℂ] ℂ)) (SO : Unit → (TH →ₗ[ℂ] ℂ))
    {f : TG} {fHqs fHdef : TH}
    (hqs : IsSmoothOrbitalTransfer u2TransferFactorQS O SO f fHqs)
    (hdef : IsSmoothOrbitalTransfer u2TransferFactorDef O SO f fHdef) :
    (stableOrbitalSum Finset.univ O f + SO () fHqs) / 2 = O 0 f ∧
      (stableOrbitalSum Finset.univ O f - SO () fHqs) / 2 = O 1 f ∧
      (stableOrbitalSum Finset.univ O f - SO () fHdef) / 2 = O 0 f ∧
      (stableOrbitalSum Finset.univ O f + SO () fHdef) / 2 = O 1 f := by
  have hstab : stableOrbitalSum Finset.univ O f = O 0 f + O 1 f := by
    rw [stableOrbitalSum_apply, Fin.sum_univ_two]
  have h1 : SO () fHqs = O 0 f - O 1 f :=
    (hqs ()).trans (u2_transferredOrbitalIntegral_qs_and_def O f).1
  have h2 : SO () fHdef = O 1 f - O 0 f :=
    (hdef ()).trans (u2_transferredOrbitalIntegral_qs_and_def O f).2
  rw [hstab, h1, h2]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Explicit Rogawski (1990) quasi-split elliptic endoscopic transfer matrix for
$\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(2, 1)$ across the three rational
conjugacy classes `Fin 3`: row $c$ assigns $+1$ to class $c$ and $-1$ to the other two classes. -/
def u3RogawskiTransferFactorQS : Fin 3 → Fin 3 →₀ ℂ :=
  fun c => Finsupp.equivFunOnFinite.symm fun j => if j = c then (1 : ℂ) else -1

/-- Explicit definite Rogawski transfer matrix for
$\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(3)$, rescaled by the endoscopic
definite sign ratio `endoscopicDefiniteSignRatio 2 1` $= -1$. -/
def u3RogawskiTransferFactorDef : Fin 3 → Fin 3 →₀ ℂ :=
  kottwitzRescaleTransferFactor (endoscopicDefiniteSignRatio 2 1) u3RogawskiTransferFactorQS

/-- Explicit Rogawski rank-$3$ transfer table, stable-sum identity, and closed-form inversion
recovering all three rational orbital integrals $O_0(f), O_1(f), O_2(f)$ from the transferred
stable orbital integrals on $\mathrm{U}(2) \times \mathrm{U}(1)$. -/
theorem u3_rogawski_transfer_table_and_inversion {TG TH : Type*} [AddCommGroup TG] [Module ℂ TG]
    [AddCommGroup TH] [Module ℂ TH]
    (O : Fin 3 → (TG →ₗ[ℂ] ℂ)) (SO : Fin 3 → (TH →ₗ[ℂ] ℂ))
    {f : TG} {fH : TH}
    (hT : IsSmoothOrbitalTransfer u3RogawskiTransferFactorQS O SO f fH) :
    SO 0 fH = O 0 f - O 1 f - O 2 f ∧
      SO 1 fH = -O 0 f + O 1 f - O 2 f ∧
      SO 2 fH = -O 0 f - O 1 f + O 2 f ∧
      SO 0 fH + SO 1 fH + SO 2 fH = -stableOrbitalSum Finset.univ O f ∧
      -(SO 1 fH + SO 2 fH) / 2 = O 0 f ∧
      -(SO 0 fH + SO 2 fH) / 2 = O 1 f ∧
      -(SO 0 fH + SO 1 fH) / 2 = O 2 f := by
  have hrow : ∀ c : Fin 3, SO c fH =
      ∑ j : Fin 3, (if j = c then (1 : ℂ) else -1) * O j f := fun c => by
    rw [hT c, transferredOrbitalIntegral_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    rfl
  have h0 : SO 0 fH = O 0 f - O 1 f - O 2 f := by
    rw [hrow 0, Fin.sum_univ_three]; norm_num; ring
  have h1 : SO 1 fH = -O 0 f + O 1 f - O 2 f := by
    rw [hrow 1, Fin.sum_univ_three]; norm_num; ring
  have h2 : SO 2 fH = -O 0 f - O 1 f + O 2 f := by
    rw [hrow 2, Fin.sum_univ_three]; norm_num; ring
  have hstab : stableOrbitalSum Finset.univ O f = O 0 f + O 1 f + O 2 f := by
    rw [stableOrbitalSum_apply, Fin.sum_univ_three]
  refine ⟨h0, h1, h2, ?_, ?_, ?_, ?_⟩
  · rw [h0, h1, h2, hstab]; ring
  · rw [h1, h2]; ring
  · rw [h0, h2]; ring
  · rw [h0, h1]; ring

/-- For definite $\mathrm{U}(2) \times \mathrm{U}(1) \hookrightarrow \mathrm{U}(3)$, although
$e(\mathrm{U}(3)) = +1$, the endoscopic definite sign ratio $e(\mathrm{U}(3))/(e(\mathrm{U}(2))
e(\mathrm{U}(1))) = -1$ negates matching test functions relative to quasi-split transfer. -/
theorem u3_rogawski_definite_signRatio_flip {TG TH : Type*} [AddCommGroup TG] [Module ℂ TG]
    [AddCommGroup TH] [Module ℂ TH]
    (O : Fin 3 → (TG →ₗ[ℂ] ℂ)) (SO : Fin 3 → (TH →ₗ[ℂ] ℂ)) (f : TG) (fH : TH) :
    kottwitzSignDefinite 3 = 1 ∧ endoscopicDefiniteSignRatio 2 1 = -1 ∧
      (IsSmoothOrbitalTransfer u3RogawskiTransferFactorDef O SO f (-fH) ↔
        IsSmoothOrbitalTransfer u3RogawskiTransferFactorQS O SO f fH) := by
  have hratio : endoscopicDefiniteSignRatio 2 1 = -1 := by
    rw [endoscopicDefiniteSignRatio_comm]
    exact endoscopicDefiniteSignRatio_low_rank_values.2.1
  refine ⟨kottwitzSignDefinite_three, hratio, ?_⟩
  have hneg : (((endoscopicDefiniteSignRatio 2 1 : ℤ) : ℂ) • fH) = -fH := by
    rw [hratio]; simp
  rw [u3RogawskiTransferFactorDef, ← hneg]
  exact isSmoothOrbitalTransfer_endoscopicDefiniteSignRatio_iff 2 1
    u3RogawskiTransferFactorQS O SO f fH

end LowRankTransfer

section SharpnessCounterexamples

/-- Sharpness 1 (Kottwitz sign necessity for definite $\mathrm{U}(2)$): dropping the Kottwitz sign
$e(\mathrm{U}(2)) = -1$ breaks smooth orbital transfer for a non-degenerate test function with
$O_0(f) = 1, O_1(f) = 0$. -/
theorem sharpness_kottwitzSign_u2_necessary :
    let O : Fin 2 → ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) := fun i => LinearMap.proj i
    let SO : Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ => LinearMap.id
    let f : Fin 2 → ℂ := ![1, 0]
    let fH : ℂ := 1
    IsSmoothOrbitalTransfer u2TransferFactorQS O SO f fH ∧
      ¬ IsSmoothOrbitalTransfer u2TransferFactorDef O SO f fH := by
  intro O SO f fH
  have htab := u2_transferredOrbitalIntegral_qs_and_def O f
  have hqs : IsSmoothOrbitalTransfer u2TransferFactorQS O SO f fH := by
    intro u
    cases u
    rw [htab.1]
    simp [O, SO, f, fH]
  have hdef : ¬ IsSmoothOrbitalTransfer u2TransferFactorDef O SO f fH := by
    intro h
    have h0 := h ()
    rw [htab.2] at h0
    simp [O, SO, f, fH] at h0
    norm_num at h0
  exact ⟨hqs, hdef⟩

/-- Sharpness 2 (stable-orbital relation necessity): if `SO 0 = SO 1` imposes a nontrivial
stable-orbital relation on $T_H$, a test function whose transferred integrals are `(1, 0)` violates
the relation and admits no smooth orbital transfer. -/
theorem sharpness_stableRelation_necessary :
    let Δ : Fin 2 → Fin 2 →₀ ℂ := fun i => Finsupp.single i 1
    let O : Fin 2 → ((Fin 2 → ℂ) →ₗ[ℂ] ℂ) := fun i => LinearMap.proj i
    let SO : Fin 2 → (ℂ →ₗ[ℂ] ℂ) := fun _ => LinearMap.id
    let f : Fin 2 → ℂ := ![1, 0]
    ¬ ∃ fH : ℂ, IsSmoothOrbitalTransfer Δ O SO f fH := by
  intro Δ O SO f ⟨fH, hT⟩
  have h0 : fH = 1 := by simpa [transferredOrbitalIntegral_apply, Δ, O, SO, f] using hT 0
  have h1 : fH = 0 := by simpa [transferredOrbitalIntegral_apply, Δ, O, SO, f] using hT 1
  exact one_ne_zero (h0.symm.trans h1)

/-- Sharpness 3 ($\theta$-invariance necessity): dropping `IsThetaInvariantOrbital θ TO` allows
a $\theta$-anti-invariant test function ($\theta\tilde{f} = -\tilde{f}$) to have a smooth transfer
outside `stableOrbitalKernel SO`. -/
theorem sharpness_thetaInvariance_necessary :
    let θ : ℂ →ₗ[ℂ] ℂ := -LinearMap.id
    let ΔBC : Unit → Unit →₀ ℂ := fun _ => Finsupp.single () 1
    let TO : Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ => LinearMap.id
    let SO : Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ => LinearMap.id
    let fTilde : ℂ := 1
    let fG : ℂ := 1
    θ fTilde = -fTilde ∧
      IsTwistedBaseChangeTransfer ΔBC TO SO fTilde fG ∧
      fG ∉ stableOrbitalKernel SO := by
  intro θ ΔBC TO SO fTilde fG
  refine ⟨by simp [θ, fTilde], ?_, ?_⟩
  · intro u
    cases u
    simp [transferredOrbitalIntegral_apply, ΔBC, TO, SO, fTilde, fG]
  · rw [mem_stableOrbitalKernel_iff]
    intro h
    have h0 := h ()
    simp [SO, fG] at h0

/-- Sharpness 4 (local-to-global Artin--Kottwitz reciprocity necessity): for definite
$\mathrm{U}(2)$ over a totally real field of odd degree (`Fin 1`) with no finite non-quasi-split
places, `globalKottwitzSignProd = -1`, so global matching fails with sign $-1 \neq 1$. -/
theorem sharpness_artinKottwitz_reciprocity_necessary :
    let G := GlobalUnitaryInvariants.definite (Fin 1) 2 (∅ : Finset Unit)
    let Δ : Fin 1 → Unit → Unit →₀ ℂ := fun _ _ => Finsupp.single () 1
    let O : (v : Fin 1) → Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ _ => LinearMap.id
    let SO : (v : Fin 1) → Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ _ => LinearMap.id
    let f : Fin 1 → ℂ := fun _ => 1
    let fH : Fin 1 → ℂ := fun _ => 1
    let e : Fin 1 → ℤˣ := fun _ => kottwitzSignDefinite 2
    globalKottwitzSignProd G = -1 ∧ ¬ SatisfiesLandherrCriterion G ∧
      globalStableOrbitalProd Finset.univ SO (fun _ => ()) fH = 1 ∧
      globalTransferredOrbitalSum Finset.univ
        (fun v => kottwitzRescaleTransferFactor (e v) (Δ v)) O (fun _ => ()) f = -1 := by
  intro G Δ O SO f fH e
  have hob := definite_empty_obstructed_of_mod_four_eq_two (V := Fin 1) (W := Unit) (n := 2)
    (by norm_num) (by simp)
  have hst : globalStableOrbitalProd Finset.univ SO (fun _ => ()) fH = 1 := by
    simp [globalStableOrbitalProd, SO, fH]
  have htr : globalTransferredOrbitalSum Finset.univ Δ O (fun _ => ()) f = 1 := by
    rw [globalTransferredOrbitalSum_eq_prod]
    simp [transferredOrbitalIntegral_apply, Δ, O, f]
  have he : ∏ v : Fin 1, e v = -1 := by
    simp [e, kottwitzSignDefinite_two]
  refine ⟨hob.1, hob.2.1, hst, ?_⟩
  rw [globalTransferredOrbitalSum_kottwitzRescale, he, htr, kottwitzRescale_neg_one]

/-- Sharpness 5 (Levi-block restriction necessity for parabolic constant-term descent): when
`Δ (ιH γMH)` fails to coincide with `(ΔM γMH).mapDomain ιG`, a valid global smooth orbital transfer
pair `(f, fH)` fails parabolic descent matching on `(constTermG f, constTermH fH)`. -/
theorem sharpness_leviRestriction_necessary :
    let Δ : Unit → Unit →₀ ℂ := fun _ => Finsupp.single () 1
    let ΔM : Unit → Unit →₀ ℂ := fun _ => Finsupp.single () (-1)
    let O : Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ => LinearMap.id
    let SO : Unit → (ℂ →ₗ[ℂ] ℂ) := fun _ => LinearMap.id
    let f : ℂ := 1
    let fH : ℂ := 1
    let cG : ℂ →ₗ[ℂ] ℂ := LinearMap.id
    IsSmoothOrbitalTransfer Δ O SO f fH ∧
      ¬ IsSmoothOrbitalTransfer ΔM O SO (cG f) (cG fH) := by
  intro Δ ΔM O SO f fH cG
  refine ⟨?_, ?_⟩
  · intro u; cases u; simp [transferredOrbitalIntegral_apply, Δ, O, SO, f, fH]
  · intro h
    have h0 := h ()
    simp only [transferredOrbitalIntegral_apply, ΔM, O, SO, f, fH, cG, LinearMap.id_apply,
      mul_one, Finsupp.sum_single_index] at h0
    norm_num at h0

end SharpnessCounterexamples

end

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
