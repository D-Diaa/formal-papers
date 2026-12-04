module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackOrthogonality
public import PaperLib.Combinatorics.SymmetricFunction.Omega

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Enumerative.Partition.Dominance

/-!
# Jack Inner Product, Cauchy Identities, and $\omega_\theta$ Duality

For $\theta > 0$, this module develops the dual Jack symmetric functions $Q_\lambda(\cdot; \theta)$,
the degree-$n$ algebraic and convergent numerical Cauchy identities, Macdonald's $\omega_\theta$
duality $\omega_\theta(Q_\lambda(\cdot; \theta)) = P_{\lambda'}(\cdot; \theta^{-1})$ and
$\omega_\theta(P_\lambda(\cdot; \theta)) = Q_{\lambda'}(\cdot; \theta^{-1})$, conjugate squared
norms, and the algebraic and finite-variable dual Cauchy identities.

## Main declarations

- `TauCeti.stableJackNorm`, `TauCeti.stableJackQ`, `TauCeti.SymmetricFunction.stableJackQ`,
  `TauCeti.stableJackQBasis`: squared norms $\langle P_\lambda, P_\lambda \rangle_\theta > 0$
  and dual Jack symmetric functions $Q_\lambda = \langle P_\lambda, P_\lambda \rangle_\theta^{-1}
  P_\lambda$.
- `TauCeti.sum_stableJackP_tmul_stableJackQ`, `TauCeti.sum_spec_stableJackP_mul_stableJackQ`:
  degree-$n$ algebraic Cauchy identity.
- `TauCeti.cauchyKernelDeg`, `TauCeti.cauchyKernelDeg_hasSum_exp`,
  `TauCeti.jackCauchy_hasSum_exp_of_nonneg`: convergent numerical Cauchy identity (`eqn:cauchy`).
- `TauCeti.stableOmegaTheta`, `TauCeti.SymmetricFunction.omegaTheta_stableJackQ`,
  `TauCeti.SymmetricFunction.omegaTheta_stableJackP`, `TauCeti.stableJackNorm_conjugate`:
  Macdonald VI.10 (10.17) duality under `PaperLib.SymmetricFunction.omegaTheta θ`.
- `TauCeti.sum_stableJackP_tmul_stableJackP_conjugate`,
  `TauCeti.prod_one_add_mul_eq_sum_jackPolyPart`: dual Cauchy identity (`eqn:cauchy_dual`).
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial
open PaperLib (stableJackInner stableJackInner_self_pos stableJackInner_stablePsumPart
  stableJackInner_comm stableJackInner_apply stableJackInner_one_eq_stableHallInner)
open scoped TensorProduct

/-! ### 1. Squared Norms and Dual Jack Symmetric Functions $Q_\lambda$ -/

section DualJack

/-- The squared Jack norm $\langle P_\lambda, P_\lambda \rangle_\theta$ of the stable Jack
symmetric function $P_\lambda(\cdot; \theta)$ for $\theta > 0$. -/
noncomputable def stableJackNorm {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) : ℝ :=
  stableJackInner θ n (stableJackP hθ lam) (stableJackP hθ lam)

/-- Definitional equation for `stableJackNorm`. -/
theorem stableJackNorm_def {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableJackNorm hθ lam = stableJackInner θ n (stableJackP hθ lam) (stableJackP hθ lam) := by
  rfl

/-- Every Jack basis element $P_\lambda(\cdot; \theta)$ has strictly positive squared norm for
$\theta > 0$. -/
theorem stableJackNorm_pos {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    0 < stableJackNorm hθ lam := by
  refine stableJackInner_self_pos hθ ?_
  intro h0
  have h1 := stableMsymmBasis_repr_stableJackP_self hθ lam
  rw [h0, map_zero, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

/-- Every Jack basis element $P_\lambda(\cdot; \theta)$ has nonzero squared norm for
$\theta > 0$. -/
theorem stableJackNorm_ne_zero {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableJackNorm hθ lam ≠ 0 :=
  (stableJackNorm_pos hθ lam).ne'

/-- At degree $0$, the squared Jack norm of the empty partition equals $1$. -/
@[simp, grind =]
theorem stableJackNorm_zero {θ : ℝ} (hθ : 0 < θ) (lam : (0 : ℕ).Partition) :
    stableJackNorm hθ lam = 1 := by
  have h0 : lam = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
  subst h0
  have h1 : stableJackP hθ (Nat.Partition.indiscrete 0) =
      stableMsymm ℝ (Nat.Partition.indiscrete 0) := by
    have hrepr := (stableMsymmBasis ℝ 0).sum_repr (stableJackP hθ (Nat.Partition.indiscrete 0))
    rw [Finset.sum_eq_single (Nat.Partition.indiscrete 0)
      (fun ν _ hν ↦ absurd (Subsingleton.elim ν _) hν)
      (fun h ↦ absurd (mem_univ _) h), stableMsymmBasis_repr_stableJackP_self, one_smul,
      stableMsymmBasis_apply] at hrepr
    exact hrepr.symm
  have hp : stableMsymm ℝ (Nat.Partition.indiscrete 0) =
      stablePsumPartBases ℝ (Nat.Partition.indiscrete 0) := by
    rw [stableMsymm_zero, stablePsumPart_zero_bases]
  rw [stableJackNorm_def, h1, hp, stableJackInner_stablePsumPart, ite_eq_left rfl]
  simp [zPart_def]

/-- The dual (or $Q$-normalized) stable Jack symmetric function
$Q_\lambda(\cdot; \theta) =
  \langle P_\lambda, P_\lambda \rangle_\theta^{-1} P_\lambda(\cdot; \theta)$
in `TauCeti.stableSymmetricSubmodule ℝ n`. -/
noncomputable def stableJackQ {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableSymmetricSubmodule ℝ n :=
  (stableJackNorm hθ lam)⁻¹ • stableJackP hθ lam

/-- Definitional equation for `stableJackQ`. -/
theorem stableJackQ_def {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableJackQ hθ lam = (stableJackNorm hθ lam)⁻¹ • stableJackP hθ lam := by
  rfl

@[simp, grind =]
theorem coe_stableSymmetricProj_stableJackQ {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (d : ℕ)
    (lam : n.Partition) :
    (stableSymmetricProj ℝ n d (stableJackQ hθ lam) : MvPolynomial (Fin d) ℝ) =
      (stableJackNorm hθ lam)⁻¹ • jackPolyPart d θ lam := by
  rw [stableJackQ_def, map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableJackP]

/-- The dual (or $Q$-normalized) Jack symmetric function in `TauCeti.SymmetricFunction ℝ`. -/
noncomputable def SymmetricFunction.stableJackQ {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    SymmetricFunction ℝ :=
  DirectSum.of _ n (TauCeti.stableJackQ hθ lam)

/-- Definitional equation for `SymmetricFunction.stableJackQ`. -/
theorem SymmetricFunction.stableJackQ_def {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    SymmetricFunction.stableJackQ hθ lam = DirectSum.of _ n (TauCeti.stableJackQ hθ lam) := by
  rfl

@[simp, grind =]
theorem SymmetricFunction.specialization_stableJackQ {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (d : ℕ)
    (lam : n.Partition) :
    SymmetricFunction.specialization ℝ d (SymmetricFunction.stableJackQ hθ lam) =
      (stableJackNorm hθ lam)⁻¹ • jackPolyPart d θ lam := by
  rw [SymmetricFunction.stableJackQ_def, SymmetricFunction.specialization_of,
    coe_stableSymmetricProj_stableJackQ]

/-- Scalar relation between `SymmetricFunction.stableJackQ` and `SymmetricFunction.stableJackP`. -/
theorem SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) :
    SymmetricFunction.stableJackQ hθ lam =
      (stableJackNorm hθ lam)⁻¹ • SymmetricFunction.stableJackP hθ lam := by
  rw [SymmetricFunction.stableJackQ_def, TauCeti.stableJackQ_def, SymmetricFunction.stableJackP_def,
    DirectSum.of_smul]

/-- **Degree-$n$ biorthogonality**: $\langle P_\lambda, Q_\mu \rangle_\theta = \delta_{\lambda,\mu}$
for $\theta > 0$. -/
@[simp, grind =]
theorem stableJackInner_stableJackP_stableJackQ {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam mu : n.Partition) :
    stableJackInner θ n (stableJackP hθ lam) (stableJackQ hθ mu) =
      if lam = mu then 1 else 0 := by
  rw [stableJackQ_def, map_smul, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [← stableJackNorm_def]
    exact inv_mul_cancel₀ (stableJackNorm_ne_zero hθ lam)
  · rw [stableJackInner_stableJackP_eq_zero hθ h, mul_zero]

/-- **Degree-$n$ biorthogonality** (symmetric order):
$\langle Q_\lambda, P_\mu \rangle_\theta = \delta_{\lambda,\mu}$. -/
@[simp, grind =]
theorem stableJackInner_stableJackQ_stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam mu : n.Partition) :
    stableJackInner θ n (stableJackQ hθ lam) (stableJackP hθ mu) =
      if lam = mu then 1 else 0 := by
  rw [stableJackInner_comm, stableJackInner_stableJackP_stableJackQ]
  simp only [eq_comm]

/-- **Graded biorthogonality** on `SymmetricFunction ℝ`:
$\langle P_\lambda, Q_\mu \rangle_\theta = \delta_{(n,\lambda),(m,\mu)}$. -/
theorem SymmetricFunction.jackInner_stableJackP_stableJackQ {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) :
    PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)
      (SymmetricFunction.stableJackQ hθ mu) =
      if (⟨n, lam⟩ : Σ k : ℕ, k.Partition) = ⟨m, mu⟩ then 1 else 0 := by
  rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackQ_def,
    PaperLib.SymmetricFunction.jackInner_of_of]
  by_cases hnm : n = m
  · subst hnm
    rw [dite_eq_left rfl, stableJackInner_stableJackP_stableJackQ]
    by_cases hlm : lam = mu
    · subst hlm; simp
    · have hsig : (⟨n, lam⟩ : Σ k : ℕ, k.Partition) ≠ ⟨n, mu⟩ := fun h ↦ hlm (by cases h; rfl)
      simp [hlm, hsig]
  · rw [dite_eq_right hnm, ite_eq_right (fun h ↦ hnm (congrArg Sigma.fst h))]

/-- The $Q$-normalized Jack basis of `TauCeti.stableSymmetricSubmodule ℝ n` for $\theta > 0$. -/
noncomputable def stableJackQBasis {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    Module.Basis n.Partition ℝ (stableSymmetricSubmodule ℝ n) :=
  (stableJackPBasis hθ n).unitsSMul fun lam ↦
    Units.mk0 (stableJackNorm hθ lam)⁻¹ (inv_ne_zero (stableJackNorm_ne_zero hθ lam))

@[simp, grind =]
theorem stableJackQBasis_apply {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableJackQBasis hθ n lam = stableJackQ hθ lam := by
  rw [stableJackQBasis, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    stableJackPBasis_apply, stableJackQ_def]

/-- Coordinate extraction in the $P$-basis via `stableJackInner θ n`:
$[P_\lambda] f = \langle f, Q_\lambda \rangle_\theta$. -/
theorem stableJackPBasis_repr_eq_stableJackInner {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (f : stableSymmetricSubmodule ℝ n) (lam : n.Partition) :
    (stableJackPBasis hθ n).repr f lam = stableJackInner θ n f (stableJackQ hθ lam) := by
  conv_rhs => rw [← (stableJackPBasis hθ n).sum_repr f]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    stableJackPBasis_apply, stableJackInner_stableJackP_stableJackQ, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte]

/-- Coordinate extraction in the $Q$-basis via `stableJackInner θ n`:
$[Q_\lambda] f = \langle f, P_\lambda \rangle_\theta$. -/
theorem stableJackQBasis_repr_eq_stableJackInner {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (f : stableSymmetricSubmodule ℝ n) (lam : n.Partition) :
    (stableJackQBasis hθ n).repr f lam = stableJackInner θ n f (stableJackP hθ lam) := by
  conv_rhs => rw [← (stableJackQBasis hθ n).sum_repr f]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    stableJackQBasis_apply, stableJackInner_stableJackQ_stableJackP, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte]

end DualJack

/-! ### 2. Algebraic and Numerical Cauchy Identities -/

section Cauchy

private lemma stableJackInner_stablePsumPart_right (θ : ℝ) {n : ℕ}
    (f : stableSymmetricSubmodule ℝ n) (μ : n.Partition) :
    stableJackInner θ n f (stablePsumPartBases ℝ μ) =
      (stablePsumBasis ℝ n).repr f μ * ((zPart μ : ℝ) * θ ^ (-(μ.parts.card : ℤ))) := by
  rw [stableJackInner_apply]
  rw [Finset.sum_eq_single μ]
  · rw [stablePsumBasis_repr_stablePsumPart, Finsupp.single_eq_same, mul_one]
  · intro ν _ hν
    rw [stablePsumBasis_repr_stablePsumPart, Finsupp.single_eq_of_ne hν, mul_zero, zero_mul]
  · intro h; exact absurd (mem_univ μ) h

/-- **Algebraic Jack Cauchy identity (degree $n$)**: in `SymmetricFunction.BiSym ℝ`,
$$\sum_{\lambda \vdash n} P_\lambda(\cdot; \theta) \otimes Q_\lambda(\cdot; \theta)
  = \sum_{\mu \vdash n} z_\mu^{-1} \theta^{\ell(\mu)} (p_\mu \otimes p_\mu).$$ -/
theorem sum_stableJackP_tmul_stableJackQ {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∑ lam : n.Partition,
        SymmetricFunction.stableJackP hθ lam ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ lam =
      ∑ μ : n.Partition, ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) •
        ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ)) := by
  have hexp : ∀ f : stableSymmetricSubmodule ℝ n,
      (DirectSum.of _ n f : SymmetricFunction ℝ) =
        ∑ μ : n.Partition,
          (stablePsumBasis ℝ n).repr f μ •
            (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) := fun f ↦ by
    conv_lhs => rw [← (stablePsumBasis ℝ n).sum_repr f, ← DirectSum.lof_eq_of (R := ℝ)]
    simp only [map_sum, map_smul, DirectSum.lof_eq_of, stablePsumBasis_apply]
  have hterm : ∀ lam : n.Partition,
      SymmetricFunction.stableJackP hθ lam ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ lam =
        ∑ μ : n.Partition, ∑ ν : n.Partition,
          ((stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ *
            (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) ν) •
            ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
              (DirectSum.of _ n (stablePsumPartBases ℝ ν) : SymmetricFunction ℝ)) := fun lam ↦ by
    rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackQ_def,
      hexp (stableJackP hθ lam), hexp (stableJackQ hθ lam), TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm,
      ← TensorProduct.smul_tmul']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ μ : n.Partition,
      ∑ lam : n.Partition, ∑ ν : n.Partition,
        ((stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ *
          (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) ν) •
          ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
            (DirectSum.of _ n (stablePsumPartBases ℝ ν) : SymmetricFunction ℝ)) =
      ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) •
        ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ)) := fun μ ↦ by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single μ]
    · rw [← Finset.sum_smul]
      congr 1
      have hcoeff : ∀ lam : n.Partition,
          (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) μ =
            ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
              (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ μ) lam := fun lam ↦ by
        rw [stableJackPBasis_repr_eq_stableJackInner, stableJackInner_comm,
          stableJackInner_stablePsumPart_right]
        have hz : (zPart μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos μ).ne'
        have hθz : θ ^ μ.parts.card * θ ^ (-(μ.parts.card : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hθ.ne')]
        calc (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) μ
            = ((zPart μ : ℝ)⁻¹ * (zPart μ : ℝ)) *
                (θ ^ μ.parts.card * θ ^ (-(μ.parts.card : ℤ))) *
                (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) μ := by
                rw [inv_mul_cancel₀ hz, hθz, one_mul, one_mul]
          _ = _ := by ring
      simp_rw [hcoeff]
      have hpull : ∑ lam : n.Partition,
            (stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ *
              (((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
                (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ μ) lam) =
          ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
            ∑ lam : n.Partition,
              (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ μ) lam *
                (stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull]
      have hrecomp : ∑ lam : n.Partition,
            (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ μ) lam *
              (stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ = 1 := by
        have h := congrArg ((Finsupp.lapply μ).comp (stablePsumBasis ℝ n).repr.toLinearMap)
          ((stableJackPBasis hθ n).sum_repr (stablePsumPartBases ℝ μ))
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_sum,
          map_smul, smul_eq_mul, stableJackPBasis_apply,
          stablePsumBasis_repr_stablePsumPart, Finsupp.single_eq_same] using h
      rw [hrecomp, mul_one]
    · intro ν _ hν
      rw [← Finset.sum_smul]
      suffices h0 : ∑ lam : n.Partition,
          (stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ *
            (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) ν = 0 by rw [h0, zero_smul]
      have hcoeff : ∀ lam : n.Partition,
          (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) ν =
            ((zPart ν : ℝ)⁻¹ * θ ^ ν.parts.card) *
              (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ν) lam := fun lam ↦ by
        rw [stableJackPBasis_repr_eq_stableJackInner, stableJackInner_comm,
          stableJackInner_stablePsumPart_right]
        have hz : (zPart ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos ν).ne'
        have hθz : θ ^ ν.parts.card * θ ^ (-(ν.parts.card : ℤ)) = 1 := by
          rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hθ.ne')]
        calc (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) ν
            = ((zPart ν : ℝ)⁻¹ * (zPart ν : ℝ)) *
                (θ ^ ν.parts.card * θ ^ (-(ν.parts.card : ℤ))) *
                (stablePsumBasis ℝ n).repr (stableJackQ hθ lam) ν := by
                rw [inv_mul_cancel₀ hz, hθz, one_mul, one_mul]
          _ = _ := by ring
      simp_rw [hcoeff]
      have hpull : ∑ lam : n.Partition,
            (stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ *
              (((zPart ν : ℝ)⁻¹ * θ ^ ν.parts.card) *
                (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ν) lam) =
          ((zPart ν : ℝ)⁻¹ * θ ^ ν.parts.card) *
            ∑ lam : n.Partition,
              (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ν) lam *
                (stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull]
      have hrecomp : ∑ lam : n.Partition,
            (stableJackPBasis hθ n).repr (stablePsumPartBases ℝ ν) lam *
              (stablePsumBasis ℝ n).repr (stableJackP hθ lam) μ = 0 := by
        have h := congrArg ((Finsupp.lapply μ).comp (stablePsumBasis ℝ n).repr.toLinearMap)
          ((stableJackPBasis hθ n).sum_repr (stablePsumPartBases ℝ ν))
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_sum,
          map_smul, smul_eq_mul, stableJackPBasis_apply,
          stablePsumBasis_repr_stablePsumPart, Finsupp.single_eq_of_ne hν.symm] using h
      rw [hrecomp, mul_zero]
    · intro h; exact absurd (mem_univ μ) h
  exact Finset.sum_congr rfl fun μ _ ↦ hinner μ

/-- **Specialized algebraic Jack Cauchy identity (degree $n$)**: for any commutative
$\mathbb{R}$-algebra $A$ and algebra homomorphisms $\rho_1, \rho_2 : \Lambda_{\mathbb{R}} \to A$,
$$\sum_{\lambda \vdash n} \rho_1(P_\lambda) \rho_2(Q_\lambda)
  = \sum_{\mu \vdash n} z_\mu^{-1} \theta^{\ell(\mu)} \rho_1(p_\mu) \rho_2(p_\mu).$$ -/
theorem sum_spec_stableJackP_mul_stableJackQ {A : Type*} [CommRing A] [Algebra ℝ A]
    {θ : ℝ} (hθ : 0 < θ) (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] A) (n : ℕ) :
    ∑ lam : n.Partition,
        ρ₁ (SymmetricFunction.stableJackP hθ lam) * ρ₂ (SymmetricFunction.stableJackQ hθ lam) =
      ∑ μ : n.Partition, ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) •
        (ρ₁ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) *
          ρ₂ (DirectSum.of _ n (stablePsumPartBases ℝ μ))) := by
  have h := congrArg (Algebra.TensorProduct.productMap ρ₁ ρ₂)
    (sum_stableJackP_tmul_stableJackQ hθ n)
  simpa only [map_sum, map_smul, Algebra.TensorProduct.productMap_apply_tmul] using h

/-- Degree-$n$ slice of the specialized Cauchy kernel:
$H_{\theta, n}(\rho_1; \rho_2) = \sum_{\mu \vdash n} z_\mu^{-1} \theta^{\ell(\mu)}
\rho_1(p_\mu) \rho_2(p_\mu)$. -/
noncomputable def cauchyKernelDeg (θ : ℝ) (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) (n : ℕ) : ℝ :=
  ∑ μ : n.Partition, ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
    (ρ₁ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) *
      ρ₂ (DirectSum.of _ n (stablePsumPartBases ℝ μ)))

/-- Definitional equation for `cauchyKernelDeg`. -/
theorem cauchyKernelDeg_def (θ : ℝ) (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) (n : ℕ) :
    cauchyKernelDeg θ ρ₁ ρ₂ n =
      ∑ μ : n.Partition, ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
        (ρ₁ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) *
          ρ₂ (DirectSum.of _ n (stablePsumPartBases ℝ μ))) := by
  rfl

/-- At degree $0$, `cauchyKernelDeg θ ρ₁ ρ₂ 0 = 1`. -/
@[simp, grind =]
theorem cauchyKernelDeg_zero (θ : ℝ) (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) :
    cauchyKernelDeg θ ρ₁ ρ₂ 0 = 1 := by
  rw [cauchyKernelDeg_def]
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete 0)
    (fun μ _ hμ ↦ absurd (Subsingleton.elim μ _) hμ) (fun h ↦ absurd (mem_univ _) h)]
  simp [zPart_def, stablePsumPart_zero_bases, SymmetricFunction.of_stableSymmetricOne]

/-- Degree-$n$ Cauchy kernel expressed in the Jack basis:
$H_{\theta, n}(\rho_1; \rho_2) = \sum_{\lambda \vdash n} \rho_1(P_\lambda) \rho_2(Q_\lambda)$. -/
theorem cauchyKernelDeg_eq_sum_jack {θ : ℝ} (hθ : 0 < θ)
    (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) (n : ℕ) :
    cauchyKernelDeg θ ρ₁ ρ₂ n =
      ∑ lam : n.Partition,
        ρ₁ (SymmetricFunction.stableJackP hθ lam) *
          ρ₂ (SymmetricFunction.stableJackQ hθ lam) := by
  rw [cauchyKernelDeg_def, sum_spec_stableJackP_mul_stableJackQ hθ ρ₁ ρ₂ n]
  simp [smul_eq_mul]

private lemma partition_term_eq_prod_b (θ : ℝ) (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ)
    {n : ℕ} (μ : n.Partition) (M : ℕ) (hM : ∀ x ∈ μ.parts, x ≤ M) :
    ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
      (ρ₁ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) *
        ρ₂ (DirectSum.of _ n (stablePsumPartBases ℝ μ))) =
      ∏ r : Fin M,
        (θ * (ρ₁ (DirectSum.of _ (r.1 + 1) (stablePsum ℝ (Nat.succ_ne_zero r.1))) *
          ρ₂ (DirectSum.of _ (r.1 + 1) (stablePsum ℝ (Nat.succ_ne_zero r.1)))) /
          ((r.1 + 1 : ℕ) : ℝ)) ^ (μ.parts.count (r.1 + 1)) /
          ((μ.parts.count (r.1 + 1)).factorial : ℝ) := by
  let a (k : ℕ) (hk : k ≠ 0) : ℝ :=
    ρ₁ (DirectSum.of _ k (stablePsum ℝ hk)) * ρ₂ (DirectSum.of _ k (stablePsum ℝ hk))
  have hsub : μ.parts.toFinset ⊆ Finset.Icc 1 M := fun x hx ↦
    Finset.mem_Icc.mpr ⟨μ.parts_pos (Multiset.mem_toFinset.mp hx),
      hM x (Multiset.mem_toFinset.mp hx)⟩
  have hcard : μ.parts.card = ∑ r : Fin M, μ.parts.count (r.1 + 1) := by
    have h1 : μ.parts.card = ∑ x ∈ Finset.Icc 1 M, μ.parts.count x := by
      rw [← Multiset.toFinset_sum_count_eq μ.parts]
      exact Finset.sum_subset hsub fun x _ hx ↦
        Multiset.count_eq_zero_of_notMem (by simpa using hx)
    rw [h1]
    refine (Finset.sum_bij (fun (r : Fin M) _ ↦ r.1 + 1)
      (fun r _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun x hx ↦ ⟨⟨x - 1, by have := Finset.mem_Icc.mp hx; omega⟩, mem_univ _,
        by dsimp only; have := Finset.mem_Icc.mp hx; omega⟩)
      (fun _ _ ↦ rfl)).symm
  have hz : (zPart μ : ℝ) =
      ∏ r : Fin M, (((r.1 + 1 : ℕ) : ℝ) ^ μ.parts.count (r.1 + 1) *
        ((μ.parts.count (r.1 + 1)).factorial : ℝ)) := by
    rw [zPart_eq_prod_of_subset μ hsub, Nat.cast_prod]
    refine (Finset.prod_bij (fun (r : Fin M) _ ↦ r.1 + 1)
      (fun r _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun x hx ↦ ⟨⟨x - 1, by have := Finset.mem_Icc.mp hx; omega⟩, mem_univ _,
        by dsimp only; have := Finset.mem_Icc.mp hx; omega⟩)
      (fun r _ ↦ by push_cast; rfl)).symm
  have hp_prod : ρ₁ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) *
        ρ₂ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) =
      ∏ r : Fin M, a (r.1 + 1) (Nat.succ_ne_zero r.1) ^ μ.parts.count (r.1 + 1) := by
    have hmul : ∀ (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) (hsM : ∀ k ∈ s, k ≤ M),
        ρ₁ (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k
            (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ)) s hs).prod *
          ρ₂ (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k
            (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ)) s hs).prod =
        ∏ r : Fin M, a (r.1 + 1) (Nat.succ_ne_zero r.1) ^ s.count (r.1 + 1) := by
      intro s
      induction s using Multiset.induction with
      | empty => intro _ _; simp
      | cons k s ih =>
        intro hs hsM
        have hk0 : 0 < k := hs k (Multiset.mem_cons_self k s)
        have hkM : k ≤ M := hsM k (Multiset.mem_cons_self k s)
        rw [Multiset.pmap_cons, Multiset.prod_cons, map_mul, map_mul, mul_mul_mul_comm,
          ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
            (fun x hx ↦ hsM x (Multiset.mem_cons_of_mem hx))]
        let r₀ : Fin M := ⟨k - 1, by omega⟩
        have hr₀ : r₀.1 + 1 = k := by simp [r₀]; omega
        rw [← Finset.mul_prod_erase univ _ (mem_univ r₀),
          ← Finset.mul_prod_erase univ (fun r : Fin M ↦
            a (r.1 + 1) (Nat.succ_ne_zero r.1) ^ (k ::ₘ s).count (r.1 + 1)) (mem_univ r₀)]
        have heq_r₀ : a k (Nat.pos_iff_ne_zero.mp hk0) *
              a (r₀.1 + 1) (Nat.succ_ne_zero r₀.1) ^ s.count (r₀.1 + 1) =
            a (r₀.1 + 1) (Nat.succ_ne_zero r₀.1) ^ (k ::ₘ s).count (r₀.1 + 1) := by
          have hc : (k ::ₘ s).count (r₀.1 + 1) = s.count (r₀.1 + 1) + 1 := by
            rw [hr₀, Multiset.count_cons_self]
          rw [hc, pow_succ']
          congr 1; simp only [a, hr₀]
        rw [← mul_assoc, heq_r₀]
        congr 1
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hne : r.1 + 1 ≠ k := fun h ↦ (mem_erase.mp hr).1 (Fin.ext (by omega))
        rw [Multiset.count_cons_of_ne hne]
    rw [SymmetricFunction.of_stablePsumPart_bases]
    exact hmul μ.parts (fun _ hk ↦ μ.parts_pos hk) hM
  rw [hz, hcard, ← Finset.prod_pow_eq_pow_sum, hp_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [a, div_eq_mul_inv, mul_inv]
  ring

private noncomputable def multisetOfFinFun {M : ℕ} (f : Fin M → ℕ) : Multiset ℕ :=
  ∑ r : Fin M, Multiset.replicate (f r) (r.1 + 1)

private lemma count_multisetOfFinFun {M : ℕ} (f : Fin M → ℕ) (r : Fin M) :
    (multisetOfFinFun f).count (r.1 + 1) = f r := by
  rw [multisetOfFinFun, Multiset.count_sum']
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs
    rw [Multiset.count_replicate, ite_eq_right (fun h ↦ hs (Fin.ext (Nat.succ.inj h)))]
  · intro h; exact absurd (mem_univ r) h

private lemma pos_of_mem_multisetOfFinFun {M : ℕ} (f : Fin M → ℕ) {x : ℕ}
    (hx : x ∈ multisetOfFinFun f) : 0 < x ∧ x ≤ M := by
  rw [multisetOfFinFun, Multiset.mem_sum] at hx
  obtain ⟨r, _, hr⟩ := hx
  rw [Multiset.mem_replicate.mp hr |>.2]
  exact ⟨Nat.succ_pos _, r.isLt⟩

private noncomputable def partOfFinFun {M : ℕ} (f : Fin M → ℕ) : Σ n : ℕ, n.Partition :=
  ⟨(multisetOfFinFun f).sum,
    { parts := multisetOfFinFun f
      parts_pos := fun hx ↦ (pos_of_mem_multisetOfFinFun f hx).1
      parts_sum := rfl }⟩

private lemma partOfFinFun_injective (M : ℕ) : Function.Injective (partOfFinFun (M := M)) := by
  intro f g h
  have hparts : multisetOfFinFun f = multisetOfFinFun g :=
    congrArg (fun p : Σ n : ℕ, n.Partition ↦ p.2.parts) h
  funext r
  rw [← count_multisetOfFinFun f r, ← count_multisetOfFinFun g r, hparts]

private lemma range_partOfFinFun (M : ℕ) (p : Σ n : ℕ, n.Partition) :
    p ∈ Set.range (partOfFinFun (M := M)) ↔ ∀ x ∈ p.2.parts, x ≤ M := by
  constructor
  · rintro ⟨f, rfl⟩ x hx; exact (pos_of_mem_multisetOfFinFun f hx).2
  · intro hM
    refine ⟨fun r : Fin M ↦ p.2.parts.count (r.1 + 1), ?_⟩
    cases p with | mk n μ =>
      have hparts : multisetOfFinFun (fun r : Fin M ↦ μ.parts.count (r.1 + 1)) = μ.parts := by
        ext x
        by_cases hx : 1 ≤ x ∧ x ≤ M
        · let r : Fin M := ⟨x - 1, by omega⟩
          have hr : r.1 + 1 = x := by simp [r]; omega
          rw [← hr, count_multisetOfFinFun]
        · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
          · intro hmem; exact hx ⟨μ.parts_pos hmem, hM x hmem⟩
          · intro hmem; exact hx (pos_of_mem_multisetOfFinFun _ hmem)
      have hsum : (multisetOfFinFun (fun r : Fin M ↦ μ.parts.count (r.1 + 1))).sum = n := by
        rw [hparts, μ.parts_sum]
      have hheq : ∀ {n₁ n₂ : ℕ} (p₁ : n₁.Partition) (p₂ : n₂.Partition),
          n₁ = n₂ → p₁.parts = p₂.parts → p₁ ≍ p₂ := by
        rintro n₁ _ p₁ p₂ rfl hp
        exact heq_of_eq (Nat.Partition.ext_iff.mpr hp)
      exact Sigma.ext hsum (hheq _ μ hsum hparts)

private lemma hasSum_prod_fin_exp {M : ℕ} (b : Fin M → ℝ) :
    HasSum (fun f : Fin M → ℕ ↦ ∏ r : Fin M, b r ^ f r / ((f r).factorial : ℝ))
      (Real.exp (∑ r : Fin M, b r)) := by
  induction M with
  | zero =>
    have huniq := hasSum_unique
      (fun f : Fin 0 → ℕ ↦ ∏ r : Fin 0, b r ^ f r / ((f r).factorial : ℝ))
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Real.exp_zero]
      using huniq
  | succ M ih =>
    have h1 := ih (fun r : Fin M ↦ b r.castSucc)
    have h2 : HasSum (fun m : ℕ ↦ b (Fin.last M) ^ m / (m.factorial : ℝ))
        (Real.exp (b (Fin.last M))) := by
      simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div] using
        NormedSpace.expSeries_div_hasSum_exp (b (Fin.last M))
    have h1_norm : Summable fun g : Fin M → ℕ ↦
        ‖∏ r : Fin M, b r.castSucc ^ g r / ((g r).factorial : ℝ)‖ := by
      refine (ih (fun r : Fin M ↦ |b r.castSucc|)).summable.congr fun g ↦ ?_
      rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [abs_div, abs_pow, Nat.abs_cast]
    have h2_norm : Summable fun m : ℕ ↦ ‖b (Fin.last M) ^ m / (m.factorial : ℝ)‖ := by
      refine (NormedSpace.expSeries_div_hasSum_exp |b (Fin.last M)|).summable.congr fun m ↦ ?_
      simp only [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hprod := h2.mul h1 (summable_mul_of_summable_norm h2_norm h1_norm)
    have hexp_eq : Real.exp (b (Fin.last M)) * Real.exp (∑ r : Fin M, b r.castSucc) =
        Real.exp (∑ r : Fin (M + 1), b r) := by
      rw [← Real.exp_add, add_comm, ← Fin.sum_univ_castSucc]
    rw [hexp_eq] at hprod
    refine ((Fin.snocEquiv fun _ : Fin (M + 1) ↦ ℕ).hasSum_iff.mp ?_)
    refine hprod.congr_fun fun p ↦ ?_
    rw [Function.comp_apply, Fin.snocEquiv_apply, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_comm]

/-- **Convergent numerical Cauchy identity (`eqn:cauchy`)**: for $\theta \in \mathbb{R}$ and
specializations $\rho_1, \rho_2 : \Lambda_{\mathbb{R}} \to \mathbb{R}$ satisfying
$\sum_{k \ge 1} \frac{|\rho_1(p_k) \rho_2(p_k)|}{k} < \infty$, the degree-$n$ Cauchy slices
`cauchyKernelDeg θ ρ₁ ρ₂ n` sum to
$\exp\bigl(\theta \sum_{k \ge 1} \frac{\rho_1(p_k)\rho_2(p_k)}{k}\bigr)$. -/
theorem cauchyKernelDeg_hasSum_exp (θ : ℝ) (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ)
    (hsum : Summable fun k : ℕ ↦
      |ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
        ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k)))| /
        ((k + 1 : ℕ) : ℝ)) :
    HasSum (cauchyKernelDeg θ ρ₁ ρ₂)
      (Real.exp (θ * ∑' k : ℕ,
        ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
          ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) /
          ((k + 1 : ℕ) : ℝ))) := by
  let b : ℕ → ℝ := fun k ↦
    θ * (ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
      ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k)))) / ((k + 1 : ℕ) : ℝ)
  have hb_abs : Summable fun k ↦ |b k| := by
    have h := hsum.mul_left |θ|
    refine h.congr fun k ↦ ?_
    simp only [b, abs_div, abs_mul, Nat.abs_cast]
    ring
  have hb : Summable b := hb_abs.of_abs
  let c : (Σ n : ℕ, n.Partition) → ℝ := fun p ↦
    ((zPart p.2 : ℝ)⁻¹ * θ ^ p.2.parts.card) *
      (ρ₁ (DirectSum.of _ p.1 (stablePsumPartBases ℝ p.2)) *
        ρ₂ (DirectSum.of _ p.1 (stablePsumPartBases ℝ p.2)))
  have hc_abs : Summable fun p ↦ |c p| := by
    refine summable_of_sum_le (fun _ ↦ abs_nonneg _) (c := Real.exp (∑' k, |b k|)) fun F ↦ ?_
    let M : ℕ := F.sup fun p ↦ p.2.parts.toFinset.sup id
    have hF_le : ∀ p ∈ F, ∀ x ∈ p.2.parts, x ≤ M := fun p hp x hx ↦
      le_trans (Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx))
        (Finset.le_sup (f := fun q : Σ n : ℕ, n.Partition ↦ q.2.parts.toFinset.sup id) hp)
    have hM_has : HasSum (fun f : Fin M → ℕ ↦
        ∏ r : Fin M, |b r.1| ^ f r / ((f r).factorial : ℝ)) (Real.exp (∑ r : Fin M, |b r.1|)) :=
      hasSum_prod_fin_exp (fun r : Fin M ↦ |b r.1|)
    let pre : Finset (Fin M → ℕ) :=
      F.attach.image fun p ↦ fun r : Fin M ↦ p.1.2.parts.count (r.1 + 1)
    have hsum_eq : ∑ p ∈ F, |c p| =
        ∑ f ∈ pre, ∏ r : Fin M, |b r.1| ^ f r / ((f r).factorial : ℝ) := by
      refine (Finset.sum_bij (fun (p : Σ n : ℕ, n.Partition) _ ↦
            fun r : Fin M ↦ p.2.parts.count (r.1 + 1))
          (fun p hp ↦ mem_image.mpr ⟨⟨p, hp⟩, mem_attach _ _, rfl⟩)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
          (fun f hf ↦ ?_)
          (fun p hp ↦ ?_))
      · obtain ⟨f₁, hf₁⟩ := (range_partOfFinFun M p₁).mpr (hF_le p₁ hp₁)
        obtain ⟨f₂, hf₂⟩ := (range_partOfFinFun M p₂).mpr (hF_le p₂ hp₂)
        have hfeq : f₁ = f₂ := by
          funext r
          have h1 : p₁.2.parts.count (r.1 + 1) = f₁ r := by
            rw [← hf₁]; exact count_multisetOfFinFun f₁ r
          have h2 : p₂.2.parts.count (r.1 + 1) = f₂ r := by
            rw [← hf₂]; exact count_multisetOfFinFun f₂ r
          rw [← h1, ← h2]; exact congrFun heq r
        rw [← hf₁, ← hf₂, hfeq]
      · obtain ⟨⟨p, hp⟩, _, rfl⟩ := mem_image.mp hf
        exact ⟨p, hp, rfl⟩
      · rw [show c p = ∏ r : Fin M, b r.1 ^ (p.2.parts.count (r.1 + 1)) /
            ((p.2.parts.count (r.1 + 1)).factorial : ℝ) from
            partition_term_eq_prod_b θ ρ₁ ρ₂ p.2 M (hF_le p hp)]
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [abs_div, abs_pow, Nat.abs_cast]
    rw [hsum_eq]
    calc ∑ f ∈ pre, ∏ r : Fin M, |b r.1| ^ f r / ((f r).factorial : ℝ)
        ≤ Real.exp (∑ r : Fin M, |b r.1|) :=
          sum_le_hasSum pre (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) hM_has
      _ ≤ Real.exp (∑' k, |b k|) := by
          refine Real.exp_le_exp.mpr ?_
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ |b k|) M]
          exact hb_abs.sum_le_tsum (Finset.range M) (fun _ _ ↦ abs_nonneg _)
  have hc : Summable c := hc_abs.of_abs
  have htsum_c : ∑' p, c p = Real.exp (∑' k, b k) := by
    let S (M : ℕ) : Set (Σ n : ℕ, n.Partition) := {p | ∀ x ∈ p.2.parts, x ≤ M}
    have hM_eq : ∀ M : ℕ,
        ∑' p : S M, c p.1 = Real.exp (∑ k ∈ Finset.range M, b k) := fun M ↦ by
      let e : (Fin M → ℕ) ≃ S M :=
        Equiv.ofBijective (fun f ↦ ⟨partOfFinFun f, (range_partOfFinFun M _).mp ⟨f, rfl⟩⟩)
          ⟨fun f g h ↦ partOfFinFun_injective M (congrArg Subtype.val h),
            fun ⟨p, hp⟩ ↦ by
              obtain ⟨f, hf⟩ := (range_partOfFinFun M p).mpr hp
              exact ⟨f, Subtype.ext hf⟩⟩
      rw [← Equiv.tsum_eq e]
      have hval : ∀ f : Fin M → ℕ, (e f).1 = partOfFinFun f := fun _ ↦ rfl
      have hterm : ∀ f : Fin M → ℕ, c (e f).1 =
          ∏ r : Fin M, b r.1 ^ f r / ((f r).factorial : ℝ) := fun f ↦ by
        rw [hval f]
        have h := partition_term_eq_prod_b θ ρ₁ ρ₂ (partOfFinFun f).2 M
          ((range_partOfFinFun M _).mp ⟨f, rfl⟩)
        change c (partOfFinFun f) = _ at h
        rw [h]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hc_r : (partOfFinFun f).2.parts.count (r.1 + 1) = f r :=
          count_multisetOfFinFun f r
        rw [hc_r]
      simp_rw [hterm]
      rw [(hasSum_prod_fin_exp (fun r : Fin M ↦ b r.1)).tsum_eq,
        Fin.sum_univ_eq_sum_range b M]
    have htend_rhs : Filter.Tendsto (fun M ↦ Real.exp (∑ k ∈ Finset.range M, b k))
        Filter.atTop (nhds (Real.exp (∑' k, b k))) :=
      (Real.continuous_exp.tendsto _).comp hb.hasSum.tendsto_sum_nat
    have htend_lhs : Filter.Tendsto
        (fun M ↦ ∑' p : S M, c p.1) Filter.atTop (nhds (∑' p, c p)) := by
      have hsub_eq : ∀ M : ℕ, (∑' p : S M, c p.1) = ∑' p, (S M).indicator c p := fun M ↦
        tsum_subtype (S M) c
      simp_rw [hsub_eq]
      refine tendsto_tsum_of_dominated_convergence hc_abs (fun p ↦ ?_)
        (Filter.Eventually.of_forall fun M p ↦ ?_)
      · refine tendsto_nhds_of_eventually_eq ?_
        filter_upwards [Filter.eventually_ge_atTop (p.2.parts.toFinset.sup id)] with M hM
        have hpS : p ∈ S M := fun x hx ↦
          le_trans (Finset.le_sup (f := id) (Multiset.mem_toFinset.mpr hx)) hM
        exact Set.indicator_of_mem hpS c
      · rw [Real.norm_eq_abs]
        by_cases hp : p ∈ S M
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp, abs_zero]
          exact abs_nonneg _
    simp_rw [hM_eq] at htend_lhs
    exact tendsto_nhds_unique htend_lhs htend_rhs
  have htsum_b : ∑' k, b k = θ * ∑' k,
      ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
        ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) /
        ((k + 1 : ℕ) : ℝ) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by simp only [b]; ring
  rw [← htsum_b, ← htsum_c]
  have hsigma := hc.hasSum.sigma (fun n ↦ hasSum_fintype fun μ : n.Partition ↦ c ⟨n, μ⟩)
  exact hsigma

/-- **Numerical Jack Cauchy identity (`eqn:cauchy`)** over all partitions: when every term
$\rho_1(P_\lambda) \rho_2(Q_\lambda) \ge 0$ (in particular when $\rho_1, \rho_2$ are Jack-positive)
and $\sum_{k \ge 1} \frac{|\rho_1(p_k)\rho_2(p_k)|}{k} < \infty$,
$$\sum_{\lambda \in \mathbb{Y}} \rho_1(P_\lambda) \rho_2(Q_\lambda)
  = \exp\Bigl(\theta \sum_{k \ge 1} \frac{\rho_1(p_k)\rho_2(p_k)}{k}\Bigr).$$ -/
theorem jackCauchy_hasSum_exp_of_nonneg {θ : ℝ} (hθ : 0 < θ)
    (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ)
    (hnn : ∀ (n : ℕ) (lam : n.Partition),
      0 ≤ ρ₁ (SymmetricFunction.stableJackP hθ lam) * ρ₂ (SymmetricFunction.stableJackQ hθ lam))
    (hsum : Summable fun k : ℕ ↦
      |ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
        ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k)))| /
        ((k + 1 : ℕ) : ℝ)) :
    HasSum (fun p : Σ n : ℕ, n.Partition ↦
        ρ₁ (SymmetricFunction.stableJackP hθ p.2) * ρ₂ (SymmetricFunction.stableJackQ hθ p.2))
      (Real.exp (θ * ∑' k : ℕ,
        ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
          ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) /
          ((k + 1 : ℕ) : ℝ))) := by
  have hdeg := cauchyKernelDeg_hasSum_exp θ ρ₁ ρ₂ hsum
  have hdeg' : HasSum (fun n : ℕ ↦ ∑ lam : n.Partition,
      ρ₁ (SymmetricFunction.stableJackP hθ lam) * ρ₂ (SymmetricFunction.stableJackQ hθ lam))
      (Real.exp (θ * ∑' k : ℕ,
        ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
          ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) /
          ((k + 1 : ℕ) : ℝ))) :=
    hdeg.congr_fun fun n ↦ (cauchyKernelDeg_eq_sum_jack hθ ρ₁ ρ₂ n).symm
  have hsumm : Summable (fun p : Σ n : ℕ, n.Partition ↦
      ρ₁ (SymmetricFunction.stableJackP hθ p.2) * ρ₂ (SymmetricFunction.stableJackQ hθ p.2)) := by
    refine summable_of_sum_le (fun p ↦ hnn p.1 p.2)
      (c := Real.exp (θ * ∑' k : ℕ,
        ρ₁ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) *
          ρ₂ (DirectSum.of _ (k + 1) (stablePsum ℝ (Nat.succ_ne_zero k))) /
          ((k + 1 : ℕ) : ℝ))) fun F ↦ ?_
    let N : ℕ := F.sup Sigma.fst + 1
    have hsub : F ⊆ (Finset.range N).sigma fun n ↦ (univ : Finset n.Partition) := fun p hp ↦
      Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.le_sup (f := Sigma.fst) hp)), mem_univ _⟩
    calc ∑ p ∈ F, ρ₁ (SymmetricFunction.stableJackP hθ p.2) *
            ρ₂ (SymmetricFunction.stableJackQ hθ p.2)
        ≤ ∑ p ∈ (Finset.range N).sigma (fun n ↦ (univ : Finset n.Partition)),
            ρ₁ (SymmetricFunction.stableJackP hθ p.2) *
              ρ₂ (SymmetricFunction.stableJackQ hθ p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ ↦ hnn p.1 p.2)
      _ = ∑ n ∈ Finset.range N, ∑ lam : n.Partition,
            ρ₁ (SymmetricFunction.stableJackP hθ lam) *
              ρ₂ (SymmetricFunction.stableJackQ hθ lam) := Finset.sum_sigma _ _ _
      _ ≤ _ := sum_le_hasSum (Finset.range N)
            (fun n _ ↦ Finset.sum_nonneg fun lam _ ↦ hnn n lam) hdeg'
  have htsum_eq := (hsumm.hasSum.sigma (fun n ↦ hasSum_fintype fun lam : n.Partition ↦
    ρ₁ (SymmetricFunction.stableJackP hθ lam) *
      ρ₂ (SymmetricFunction.stableJackQ hθ lam))).unique hdeg'
  simpa [htsum_eq] using hsumm.hasSum

end Cauchy

/-! ### 3. $\omega_\theta$ Duality and the Dual Cauchy Identity -/

section OmegaDuality

/-- Degree-$n$ restriction of `PaperLib.SymmetricFunction.omegaTheta θ` on
`TauCeti.stableSymmetricSubmodule ℝ n`, sending
$p_\mu \mapsto (-1)^{n - \ell(\mu)} \theta^{-\ell(\mu)} p_\mu$. -/
noncomputable def stableOmegaTheta (θ : ℝ) (n : ℕ) :
    stableSymmetricSubmodule ℝ n →ₗ[ℝ] stableSymmetricSubmodule ℝ n :=
  (stablePsumBasis ℝ n).constr ℝ fun μ ↦
    ((-1 : ℝ) ^ (n - μ.parts.card) * θ⁻¹ ^ μ.parts.card) • stablePsumPartBases ℝ μ

@[simp, grind =]
theorem stableOmegaTheta_stablePsumPart (θ : ℝ) {n : ℕ} (μ : n.Partition) :
    stableOmegaTheta θ n (stablePsumPartBases ℝ μ) =
      ((-1 : ℝ) ^ (n - μ.parts.card) * θ⁻¹ ^ μ.parts.card) • stablePsumPartBases ℝ μ := by
  rw [stableOmegaTheta, ← stablePsumBasis_apply, Module.Basis.constr_basis, stablePsumBasis_apply]

/-- Compatibility of `PaperLib.SymmetricFunction.omegaTheta θ` with `stableOmegaTheta θ n`. -/
theorem SymmetricFunction.omegaTheta_of {θ : ℝ} (hθ : θ ≠ 0) (n : ℕ)
    (f : stableSymmetricSubmodule ℝ n) :
    PaperLib.SymmetricFunction.omegaTheta θ (DirectSum.of _ n f) =
      DirectSum.of _ n (stableOmegaTheta θ n f) := by
  conv_lhs => rw [← (stablePsumBasis ℝ n).sum_repr f, ← DirectSum.lof_eq_of (R := ℝ)]
  conv_rhs => rw [← (stablePsumBasis ℝ n).sum_repr f, ← DirectSum.lof_eq_of (R := ℝ)]
  simp only [map_sum, map_smul, DirectSum.lof_eq_of, stablePsumBasis_apply,
    PaperLib.SymmetricFunction.omegaTheta_apply_stablePsumPart hθ, stableOmegaTheta_stablePsumPart]

/-- Isometry of `stableOmegaTheta θ n` between `stableJackInner θ n` and
`stableJackInner θ⁻¹ n`. -/
theorem stableJackInner_stableOmegaTheta {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ}
    (f g : stableSymmetricSubmodule ℝ n) :
    stableJackInner θ⁻¹ n (stableOmegaTheta θ n f) (stableOmegaTheta θ n g) =
      stableJackInner θ n f g := by
  have h := PaperLib.SymmetricFunction.jackInner_omegaTheta hθ (DirectSum.of _ n f)
    (DirectSum.of _ n g)
  rw [SymmetricFunction.omegaTheta_of hθ, SymmetricFunction.omegaTheta_of hθ,
     PaperLib.SymmetricFunction.jackInner_of_same,
     PaperLib.SymmetricFunction.jackInner_of_same] at h
  exact h

private lemma sum_stableMsymm_tmul_stableEsymmPart (n : ℕ) :
    ∑ μ : n.Partition,
        (((-1 : ℝ) ^ (n - μ.parts.card) * (zPart μ : ℝ)⁻¹) •
          ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
            (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ))) =
      ∑ ν : n.Partition,
        (DirectSum.of _ n (stableMsymm ℝ ν) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stableEsymmPart ℝ ν) : SymmetricFunction ℝ) := by
  have hmh : ∑ ν : n.Partition,
        (DirectSum.of _ n (stableMsymm ℝ ν) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stableHsymmPart ℝ ν) : SymmetricFunction ℝ) =
      ∑ μ : n.Partition, (zPart μ : ℝ)⁻¹ •
        ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ)) := by
    have hexp : ∀ f : stableSymmetricSubmodule ℝ n,
        (DirectSum.of _ n f : SymmetricFunction ℝ) =
          ∑ μ : n.Partition, (stablePsumBasis ℝ n).repr f μ •
            (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) := fun f ↦ by
      conv_lhs => rw [← (stablePsumBasis ℝ n).sum_repr f, ← DirectSum.lof_eq_of (R := ℝ)]
      simp only [map_sum, map_smul, DirectSum.lof_eq_of, stablePsumBasis_apply]
    have hterm : ∀ ν : n.Partition,
        (DirectSum.of _ n (stableMsymm ℝ ν) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stableHsymmPart ℝ ν) : SymmetricFunction ℝ) =
        ∑ μ : n.Partition, ∑ ρ : n.Partition,
          ((stablePsumBasis ℝ n).repr (stableMsymm ℝ ν) μ *
            (stablePsumBasis ℝ n).repr (stableHsymmPart ℝ ν) ρ) •
            ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
              (DirectSum.of _ n (stablePsumPartBases ℝ ρ) : SymmetricFunction ℝ)) := fun ν ↦ by
      rw [hexp (stableMsymm ℝ ν), hexp (stableHsymmPart ℝ ν), TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm,
        ← TensorProduct.smul_tmul']
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]
    have hcoeff : ∀ (ν ρ : n.Partition),
        (stablePsumBasis ℝ n).repr (stableHsymmPart ℝ ν) ρ =
          (zPart ρ : ℝ)⁻¹ * (stableMsymmBasis ℝ n).repr (stablePsumPartBases ℝ ρ) ν := fun ν ρ ↦ by
      have hz : (zPart ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos ρ).ne'
      have h1 := stableJackInner_stablePsumPart_right (1 : ℝ) (stableHsymmPart ℝ ν) ρ
      rw [one_zpow, mul_one, stableJackInner_one_eq_stableHallInner,
        stableHallInner_stableHsymmPart_left] at h1
      calc (stablePsumBasis ℝ n).repr (stableHsymmPart ℝ ν) ρ
          = (zPart ρ : ℝ)⁻¹ *
              ((stablePsumBasis ℝ n).repr (stableHsymmPart ℝ ν) ρ * (zPart ρ : ℝ)) := by
              rw [mul_comm _ (zPart ρ : ℝ), inv_mul_cancel_left₀ hz]
        _ = (zPart ρ : ℝ)⁻¹ * (stableMsymmBasis ℝ n).repr (stablePsumPartBases ℝ ρ) ν := by rw [h1]
    have hsum_ν : ∀ ρ : n.Partition,
        ∑ ν : n.Partition,
          (stablePsumBasis ℝ n).repr (stableMsymm ℝ ν) μ *
            (stablePsumBasis ℝ n).repr (stableHsymmPart ℝ ν) ρ =
          if ρ = μ then (zPart μ : ℝ)⁻¹ else 0 := fun ρ ↦ by
      simp_rw [hcoeff]
      have hpull : ∑ ν : n.Partition,
            (stablePsumBasis ℝ n).repr (stableMsymm ℝ ν) μ *
              ((zPart ρ : ℝ)⁻¹ * (stableMsymmBasis ℝ n).repr (stablePsumPartBases ℝ ρ) ν) =
           (zPart ρ : ℝ)⁻¹ * ∑ ν : n.Partition,
            (stableMsymmBasis ℝ n).repr (stablePsumPartBases ℝ ρ) ν *
              (stablePsumBasis ℝ n).repr (stableMsymm ℝ ν) μ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull]
      have hrecomp := congrArg ((Finsupp.lapply μ).comp (stablePsumBasis ℝ n).repr.toLinearMap)
        ((stableMsymmBasis ℝ n).sum_repr (stablePsumPartBases ℝ ρ))
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_sum,
        map_smul, smul_eq_mul, stableMsymmBasis_apply,
        stablePsumBasis_repr_stablePsumPart, Finsupp.single_apply] at hrecomp
      rw [hrecomp]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    rw [Finset.sum_eq_single μ]
    · rw [← Finset.sum_smul, hsum_ν μ, ite_eq_left rfl]
    · intro ρ _ hρ; rw [← Finset.sum_smul, hsum_ν ρ, ite_eq_right hρ, zero_smul]
    · intro h; exact absurd (mem_univ μ) h
  have happ := congrArg (Algebra.TensorProduct.map (AlgHom.id ℝ (SymmetricFunction ℝ))
    (SymmetricFunction.omega ℝ).toAlgHom) hmh
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, SymmetricFunction.omega_of_stableHsymmPart,
    SymmetricFunction.omega_of_stablePsumPart, TensorProduct.tmul_smul, smul_smul] at happ
  refine Eq.trans ?_ happ.symm
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1
  exact mul_comm _ _

/-- **Macdonald's $\omega_\theta$ duality** (Macdonald Ch. VI.10 (10.17)): for $\theta > 0$ and
$\lambda \vdash n$,
$$\omega_\theta\bigl(Q_\lambda(\cdot; \theta)\bigr) = P_{\lambda'}(\cdot; \theta^{-1}).$$ -/
theorem SymmetricFunction.omegaTheta_stableJackQ {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) :
    PaperLib.SymmetricFunction.omegaTheta θ (SymmetricFunction.stableJackQ hθ lam) =
      SymmetricFunction.stableJackP (inv_pos.mpr hθ) lam.conjugate := by
  have hθ_inv : 0 < θ⁻¹ := inv_pos.mpr hθ
  suffices hsub : ∀ ν : n.Partition,
      stableOmegaTheta θ n (TauCeti.stableJackQ hθ ν) = TauCeti.stableJackP hθ_inv ν.conjugate by
    rw [SymmetricFunction.stableJackQ_def, SymmetricFunction.stableJackP_def,
      SymmetricFunction.omegaTheta_of hθ.ne', hsub lam]
  have hcauchy_om := congrArg (Algebra.TensorProduct.map (AlgHom.id ℝ (SymmetricFunction ℝ))
    (PaperLib.SymmetricFunction.omegaTheta θ).toAlgHom) (sum_stableJackP_tmul_stableJackQ hθ n)
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, PaperLib.SymmetricFunction.omegaTheta_apply_stablePsumPart hθ.ne',
    TensorProduct.tmul_smul, smul_smul] at hcauchy_om
  have hrhs_simp : ∑ μ : n.Partition,
        (((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
          ((-1 : ℝ) ^ (n - μ.parts.card) * θ⁻¹ ^ μ.parts.card)) •
          ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
            (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ)) =
      ∑ ν : n.Partition,
        (DirectSum.of _ n (stableMsymm ℝ ν) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stableEsymmPart ℝ ν) : SymmetricFunction ℝ) := by
    rw [← sum_stableMsymm_tmul_stableEsymmPart n]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    have hθp : θ ^ μ.parts.card * θ⁻¹ ^ μ.parts.card = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hθ.ne', one_pow]
    calc ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
          ((-1 : ℝ) ^ (n - μ.parts.card) * θ⁻¹ ^ μ.parts.card)
        = (θ ^ μ.parts.card * θ⁻¹ ^ μ.parts.card) *
            ((-1 : ℝ) ^ (n - μ.parts.card) * (zPart μ : ℝ)⁻¹) := by ring
      _ = _ := by rw [hθp, one_mul]
  rw [hrhs_simp] at hcauchy_om
  have he_eq : ∀ ν : n.Partition,
      stableEsymmPart ℝ ν = ∑ μ : n.Partition,
        (stableMsymmBasis ℝ n).repr (TauCeti.stableJackP hθ μ) ν •
          stableOmegaTheta θ n (TauCeti.stableJackQ hθ μ) := fun ν ↦ by
    let φ_ν : SymmetricFunction ℝ →ₗ[ℝ] ℝ :=
      ((Finsupp.lapply ν).comp (stableMsymmBasis ℝ n).repr.toLinearMap).comp
        (DirectSum.component ℝ ℕ (fun k ↦ stableSymmetricSubmodule ℝ k) n)
    let L : SymmetricFunction.BiSym ℝ →ₗ[ℝ] SymmetricFunction ℝ :=
      TensorProduct.lift (LinearMap.lsmul ℝ (SymmetricFunction ℝ) |>.comp φ_ν)
    have hL : ∀ f g : SymmetricFunction ℝ, L (f ⊗ₜ[ℝ] g) = φ_ν f • g := fun _ _ ↦ rfl
    have hcomp := congrArg (DirectSum.component ℝ ℕ (fun k ↦ stableSymmetricSubmodule ℝ k) n)
      (congrArg L hcauchy_om)
    simp only [map_sum, hL, map_smul, ← DirectSum.apply_eq_component] at hcomp
    have hφ_m : ∀ ρ : n.Partition, φ_ν (DirectSum.of _ n (stableMsymm ℝ ρ)) =
        if ρ = ν then 1 else 0 := fun ρ ↦ by
      simp only [φ_ν, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        ← DirectSum.apply_eq_component, DirectSum.of_eq_same, stableMsymmBasis_repr_stableMsymm,
        Finsupp.single_apply, eq_comm]
    have hφ_P : ∀ μ : n.Partition, φ_ν (SymmetricFunction.stableJackP hθ μ) =
        (stableMsymmBasis ℝ n).repr (TauCeti.stableJackP hθ μ) ν := fun μ ↦ by
      rw [SymmetricFunction.stableJackP_def]
      simp only [φ_ν, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        ← DirectSum.apply_eq_component, DirectSum.of_eq_same]
    simp_rw [hφ_m] at hcomp
    have hrhs_c : (∑ x : n.Partition, (if x = ν then (1 : ℝ) else 0) •
          ((DirectSum.of (fun k ↦ stableSymmetricSubmodule ℝ k) n
            (stableEsymmPart ℝ x)) n)) = stableEsymmPart ℝ ν := by
      rw [Finset.sum_eq_single ν (fun ρ _ hρ ↦ by rw [ite_eq_right hρ, zero_smul])
        (fun h ↦ absurd (mem_univ ν) h), ite_eq_left rfl, one_smul, DirectSum.of_eq_same]
    rw [hrhs_c] at hcomp
    rw [← hcomp]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hφ_P μ, SymmetricFunction.stableJackQ_def, SymmetricFunction.omegaTheta_of hθ.ne',
      DirectSum.of_eq_same]
  have he_tri : ∀ ν ρ : n.Partition,
      (¬ ν.conjugate.Dominates ρ → (stableMsymmBasis ℝ n).repr (stableEsymmPart ℝ ν) ρ = 0) ∧
      (stableMsymmBasis ℝ n).repr (stableEsymmPart ℝ ν) ν.conjugate = 1 := fun ν ρ ↦ by
    have h := congrArg ((Finsupp.lapply ρ).comp (stableMsymmBasis ℝ n).repr.toLinearMap)
      (stableEsymmPart_eq_sum_kostkaNumber_smul_stableSchur (R := ℝ) ν)
    have hc := congrArg ((Finsupp.lapply ν.conjugate).comp (stableMsymmBasis ℝ n).repr.toLinearMap)
      (stableEsymmPart_eq_sum_kostkaNumber_smul_stableSchur (R := ℝ) ν)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_sum,
      map_smul, smul_eq_mul, stableMsymmBasis_repr_stableSchur] at h hc
    rw [h, hc]
    constructor
    · intro hnd
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      by_cases h1 : kostkaNumber τ.conjugate ν = 0
      · simp [h1]
      · have hdom1 : ν.conjugate.Dominates τ := by
          have := (dominates_of_kostkaNumber_ne_zero h1).conjugate
          rwa [_root_.Nat.Partition.conjugate_conjugate] at this
        have hnd2 : ¬ τ.Dominates ρ := fun h2 ↦ hnd (hdom1.trans h2)
        rw [kostkaNumber_eq_zero_of_not_dominates hnd2]; simp
    · rw [Finset.sum_eq_single ν.conjugate]
      · rw [_root_.Nat.Partition.conjugate_conjugate, kostkaNumber_self, kostkaNumber_self]
        norm_num
      · intro τ _ hτ
        by_cases h1 : kostkaNumber τ.conjugate ν = 0
        · simp [h1]
        · have hdom1 : ν.conjugate.Dominates τ := by
            have := (dominates_of_kostkaNumber_ne_zero h1).conjugate
            rwa [_root_.Nat.Partition.conjugate_conjugate] at this
          have hnd2 : ¬ τ.Dominates ν.conjugate := fun h2 ↦ hτ (h2.antisymm hdom1)
          rw [kostkaNumber_eq_zero_of_not_dominates hnd2]; simp
      · intro h; exact absurd (mem_univ _) h
  let g (α : n.Partition) : stableSymmetricSubmodule ℝ n :=
    stableOmegaTheta θ n (TauCeti.stableJackQ hθ α.conjugate)
  have hg_tri : ∀ (k : ℕ) (α : n.Partition),
      (univ.filter fun β : n.Partition ↦ α.Dominates β ∧ β ≠ α).card = k →
      (stableMsymmBasis ℝ n).repr (g α) α = 1 ∧
      ∀ ρ : n.Partition, ¬ α.Dominates ρ → (stableMsymmBasis ℝ n).repr (g α) ρ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hk
      have hadd : stableEsymmPart ℝ α.conjugate = g α +
          ∑ μ ∈ univ.erase α.conjugate,
            (stableMsymmBasis ℝ n).repr (TauCeti.stableJackP hθ μ) α.conjugate •
              stableOmegaTheta θ n (TauCeti.stableJackQ hθ μ) := by
        dsimp only [g]
        rw [he_eq α.conjugate, ← Finset.add_sum_erase _ _ (mem_univ α.conjugate),
          stableMsymmBasis_repr_stableJackP_self, one_smul]
      have hterm_zero : ∀ (μ : n.Partition) (hμ : μ ∈ univ.erase α.conjugate) (ρ : n.Partition),
          ¬ α.Dominates ρ ∨ ρ = α →
          (stableMsymmBasis ℝ n).repr (TauCeti.stableJackP hθ μ) α.conjugate *
            (stableMsymmBasis ℝ n).repr
              (stableOmegaTheta θ n (TauCeti.stableJackQ hθ μ)) ρ = 0 := by
        intro μ hμ ρ hρ
        by_cases hdom : μ.Dominates α.conjugate
        · have hμne : μ ≠ α.conjugate := (mem_erase.mp hμ).1
          have hμc_lt : α.Dominates μ.conjugate ∧ μ.conjugate ≠ α :=
            ⟨by simpa [_root_.Nat.Partition.conjugate_conjugate] using hdom.conjugate,
              fun h ↦ hμne (by rw [← _root_.Nat.Partition.conjugate_conjugate μ, h])⟩
          have hcard_lt : (univ.filter fun β : n.Partition ↦
              μ.conjugate.Dominates β ∧ β ≠ μ.conjugate).card < k := by
            rw [← hk]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun β hβ ↦ ?_, ?_⟩)
            · obtain ⟨_, h1, h2⟩ := mem_filter.mp hβ
              refine mem_filter.mpr ⟨mem_univ _, hμc_lt.1.trans h1, fun h ↦ ?_⟩
              subst h; exact hμc_lt.2 (h1.antisymm hμc_lt.1)
            · intro heq
              have hmem : μ.conjugate ∈ univ.filter fun β : n.Partition ↦
                  α.Dominates β ∧ β ≠ α := mem_filter.mpr ⟨mem_univ _, hμc_lt⟩
              rw [← heq] at hmem
              exact (mem_filter.mp hmem).2.2 rfl
          have hnd_μc : ¬ μ.conjugate.Dominates ρ := by
            rcases hρ with hnd | rfl
            · exact fun h ↦ hnd (hμc_lt.1.trans h)
            · exact fun h ↦ hμc_lt.2 (h.antisymm hμc_lt.1)
          have hz := (ih _ hcard_lt μ.conjugate rfl).2 ρ hnd_μc
          simp only [g, _root_.Nat.Partition.conjugate_conjugate] at hz
          rw [hz, mul_zero]
        · rw [stableMsymmBasis_repr_stableJackP_eq_zero_of_not_dominates hθ hdom, zero_mul]
      constructor
      · have hs := congrArg
          ((Finsupp.lapply (R := ℝ) α).comp (stableMsymmBasis ℝ n).repr.toLinearMap) hadd
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_add,
          map_sum, map_smul, smul_eq_mul] at hs
        have h1 := (he_tri α.conjugate α).2
        rw [_root_.Nat.Partition.conjugate_conjugate] at h1
        rw [h1, Finset.sum_eq_zero (fun μ hμ ↦ hterm_zero μ hμ α (Or.inr rfl)), add_zero] at hs
        exact hs.symm
      · intro ρ hnd
        have hs := congrArg
          ((Finsupp.lapply (R := ℝ) ρ).comp (stableMsymmBasis ℝ n).repr.toLinearMap) hadd
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_add,
          map_sum, map_smul, smul_eq_mul] at hs
        have h1 := (he_tri α.conjugate ρ).1 (by rwa [_root_.Nat.Partition.conjugate_conjugate])
        rw [h1, Finset.sum_eq_zero (fun μ hμ ↦ hterm_zero μ hμ ρ (Or.inl hnd)), add_zero] at hs
        exact hs.symm
  have hg_eq_P : ∀ (k : ℕ) (α : n.Partition),
      (univ.filter fun β : n.Partition ↦ α.Dominates β ∧ β ≠ α).card = k →
      g α = TauCeti.stableJackP hθ_inv α := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hk
      have hzero_below : ∀ β : n.Partition, α.Dominates β ∧ β ≠ α →
          (stableJackPBasis hθ_inv n).repr (g α) β = 0 := by
        intro β hβlt
        have hcard_lt : (univ.filter fun γ : n.Partition ↦ β.Dominates γ ∧ γ ≠ β).card < k := by
          rw [← hk]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun γ hγ ↦ ?_, ?_⟩)
          · obtain ⟨_, h1, h2⟩ := mem_filter.mp hγ
            refine mem_filter.mpr ⟨mem_univ _, hβlt.1.trans h1, fun h ↦ ?_⟩
            subst h; exact hβlt.2 (h1.antisymm hβlt.1)
          · intro heq
            have hmem : β ∈ univ.filter fun γ : n.Partition ↦ α.Dominates γ ∧ γ ≠ α :=
              mem_filter.mpr ⟨mem_univ _, hβlt⟩
            rw [← heq] at hmem
            exact (mem_filter.mp hmem).2.2 rfl
        have hgβ : g β = TauCeti.stableJackP hθ_inv β := ih _ hcard_lt β rfl
        rw [stableJackPBasis_repr_eq_stableJackInner, TauCeti.stableJackQ_def, map_smul,
          smul_eq_mul, ← hgβ]
        simp only [g]
        rw [stableJackInner_stableOmegaTheta hθ.ne', TauCeti.stableJackQ_def,
          TauCeti.stableJackQ_def, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
          smul_eq_mul]
        have hne_c : α.conjugate ≠ β.conjugate := fun h ↦
          hβlt.2 (by rw [← _root_.Nat.Partition.conjugate_conjugate α,
            ← _root_.Nat.Partition.conjugate_conjugate β, h])
        rw [stableJackInner_stableJackP_eq_zero hθ hne_c, mul_zero, mul_zero, mul_zero]
      have hcoeff_ne : ∀ β : n.Partition, β ≠ α →
          (stableJackPBasis hθ_inv n).repr (g α) β = 0 := by
        by_contra hne
        let S : Finset n.Partition := univ.filter fun β ↦
          β ≠ α ∧ (stableJackPBasis hθ_inv n).repr (g α) β ≠ 0
        have hS_ne : S.Nonempty := by
          rcases not_forall.mp hne with ⟨β, hβ⟩
          rcases not_imp.mp hβ with ⟨h1, h2⟩
          exact ⟨β, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩
        obtain ⟨β₀, hβ₀S, hβ₀min⟩ := Finset.exists_min_image S
          (fun β : n.Partition ↦ (univ.filter fun γ : n.Partition ↦ γ.Dominates β).card) hS_ne
        have hβ₀max : ∀ β ∈ S, β.Dominates β₀ → β = β₀ := fun β hβS hdom ↦ by
          have hsub : (univ.filter fun γ : n.Partition ↦ γ.Dominates β) ⊆
              (univ.filter fun γ : n.Partition ↦ γ.Dominates β₀) := fun γ hγ ↦
            mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hγ).2.trans hdom⟩
          have heq := Finset.eq_of_subset_of_card_le hsub (hβ₀min β hβS)
          have hdom_refl : β₀.Dominates β₀ := _root_.Nat.Partition.dominates_iff.mpr fun _ ↦ le_rfl
          have hmem : β₀ ∈ univ.filter fun γ : n.Partition ↦ γ.Dominates β := by
            rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hdom_refl⟩
          exact hdom.antisymm (mem_filter.mp hmem).2
        obtain ⟨_, hβ₀_ne, hβ₀_nz⟩ := mem_filter.mp hβ₀S
        have hnd_α : ¬ α.Dominates β₀ := fun hd ↦ hβ₀_nz (hzero_below β₀ ⟨hd, hβ₀_ne⟩)
        have hm := (hg_tri _ α rfl).2 β₀ hnd_α
        have hsum_m := congrArg
          ((Finsupp.lapply (R := ℝ) β₀).comp (stableMsymmBasis ℝ n).repr.toLinearMap)
          ((stableJackPBasis hθ_inv n).sum_repr (g α)).symm
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_sum,
          map_smul, smul_eq_mul, stableJackPBasis_apply] at hsum_m
        rw [hsum_m, Finset.sum_eq_single β₀] at hm
        · rw [stableMsymmBasis_repr_stableJackP_self, mul_one] at hm; exact hβ₀_nz hm
        · intro β _ hβ
          by_cases hc : (stableJackPBasis hθ_inv n).repr (g α) β = 0
          · rw [hc, zero_mul]
          · by_cases hβα : β = α
            · subst hβα
              rw [stableMsymmBasis_repr_stableJackP_eq_zero_of_not_dominates hθ_inv hnd_α, mul_zero]
            · have hnd_β : ¬ β.Dominates β₀ :=
                fun hd ↦ hβ (hβ₀max β (mem_filter.mpr ⟨mem_univ _, hβα, hc⟩) hd)
              rw [stableMsymmBasis_repr_stableJackP_eq_zero_of_not_dominates hθ_inv hnd_β, mul_zero]
        · intro h; exact absurd (mem_univ β₀) h
      have hsingle : g α =
          (stableJackPBasis hθ_inv n).repr (g α) α • TauCeti.stableJackP hθ_inv α := by
        conv_lhs => rw [← (stableJackPBasis hθ_inv n).sum_repr (g α)]
        rw [Finset.sum_eq_single α, stableJackPBasis_apply]
        · intro β _ hβ; rw [hcoeff_ne β hβ, zero_smul]
        · intro h; exact absurd (mem_univ α) h
      have hc1 : (stableJackPBasis hθ_inv n).repr (g α) α = 1 := by
        have hm := (hg_tri _ α rfl).1
        rw [hsingle, map_smul, Finsupp.smul_apply, smul_eq_mul,
          stableMsymmBasis_repr_stableJackP_self, mul_one] at hm
        exact hm
      rw [hsingle, hc1, one_smul]
  intro ν
  have h := hg_eq_P _ ν.conjugate rfl
  simpa only [g, _root_.Nat.Partition.conjugate_conjugate] using h

/-- **Conjugate squared Jack norm**: for $\theta > 0$ and $\lambda \vdash n$,
$\langle P_{\lambda'}, P_{\lambda'} \rangle_{\theta^{-1}} =
\langle P_\lambda, P_\lambda \rangle_\theta^{-1}$. -/
theorem stableJackNorm_conjugate {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    stableJackNorm (inv_pos.mpr hθ) lam.conjugate = (stableJackNorm hθ lam)⁻¹ := by
  have h1 := PaperLib.SymmetricFunction.jackInner_omegaTheta hθ.ne'
    (SymmetricFunction.stableJackQ hθ lam) (SymmetricFunction.stableJackQ hθ lam)
  rw [SymmetricFunction.omegaTheta_stableJackQ hθ lam] at h1
  have hLHS : PaperLib.SymmetricFunction.jackInner θ⁻¹
      (SymmetricFunction.stableJackP (inv_pos.mpr hθ) lam.conjugate)
      (SymmetricFunction.stableJackP (inv_pos.mpr hθ) lam.conjugate) =
      stableJackNorm (inv_pos.mpr hθ) lam.conjugate := by
    rw [SymmetricFunction.stableJackP_def, PaperLib.SymmetricFunction.jackInner_of_same,
      stableJackNorm_def]
  have hRHS : PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
      (SymmetricFunction.stableJackQ hθ lam) = (stableJackNorm hθ lam)⁻¹ := by
    rw [SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP, map_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, SymmetricFunction.stableJackP_def,
      PaperLib.SymmetricFunction.jackInner_of_same, ← stableJackNorm_def,
      inv_mul_cancel₀ (stableJackNorm_ne_zero hθ lam), mul_one]
  rw [← hLHS, ← hRHS, h1]

/-- **Macdonald's $\omega_\theta$ duality on $P_\lambda$**: for $\theta > 0$ and $\lambda \vdash n$,
$$\omega_\theta\bigl(P_\lambda(\cdot; \theta)\bigr) = Q_{\lambda'}(\cdot; \theta^{-1}).$$ -/
theorem SymmetricFunction.omegaTheta_stableJackP {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) :
    PaperLib.SymmetricFunction.omegaTheta θ (SymmetricFunction.stableJackP hθ lam) =
      SymmetricFunction.stableJackQ (inv_pos.mpr hθ) lam.conjugate := by
  have h1 := congrArg (PaperLib.SymmetricFunction.omegaTheta θ)
    (SymmetricFunction.omegaTheta_stableJackQ (inv_pos.mpr hθ) lam.conjugate)
  have hcomp : PaperLib.SymmetricFunction.omegaTheta θ
      (PaperLib.SymmetricFunction.omegaTheta θ⁻¹ (SymmetricFunction.stableJackQ (inv_pos.mpr hθ)
        lam.conjugate)) = SymmetricFunction.stableJackQ (inv_pos.mpr hθ) lam.conjugate := by
    simpa [AlgEquiv.trans_apply, inv_inv] using
      DFunLike.congr_fun (PaperLib.SymmetricFunction.omegaTheta_comp_inv (inv_ne_zero hθ.ne'))
        (SymmetricFunction.stableJackQ (inv_pos.mpr hθ) lam.conjugate)
  rw [hcomp, _root_.Nat.Partition.conjugate_conjugate] at h1
  have hθ_eq : SymmetricFunction.stableJackP (inv_pos.mpr (inv_pos.mpr hθ)) lam =
      SymmetricFunction.stableJackP hθ lam := by
    have hi : θ⁻¹⁻¹ = θ := inv_inv θ
    congr!
  rw [hθ_eq] at h1
  exact h1.symm

/-- **Algebraic dual Jack Cauchy identity (`eqn:cauchy_dual`, degree $n$)**: in
`SymmetricFunction.BiSym ℝ`,
$$\sum_{\lambda \vdash n} P_\lambda(\cdot; \theta) \otimes P_{\lambda'}(\cdot; \theta^{-1})
  = \sum_{\mu \vdash n} (-1)^{n - \ell(\mu)} z_\mu^{-1} (p_\mu \otimes p_\mu).$$ -/
theorem sum_stableJackP_tmul_stableJackP_conjugate {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∑ lam : n.Partition,
        SymmetricFunction.stableJackP hθ lam ⊗ₜ[ℝ]
          SymmetricFunction.stableJackP (inv_pos.mpr hθ) lam.conjugate =
      ∑ μ : n.Partition, ((-1 : ℝ) ^ (n - μ.parts.card) * (zPart μ : ℝ)⁻¹) •
        ((DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) ⊗ₜ[ℝ]
          (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ)) := by
  have h := congrArg (Algebra.TensorProduct.map (AlgHom.id ℝ (SymmetricFunction ℝ))
    (PaperLib.SymmetricFunction.omegaTheta θ).toAlgHom) (sum_stableJackP_tmul_stableJackQ hθ n)
  simp only [map_sum, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgEquiv.coe_toAlgHom, SymmetricFunction.omegaTheta_stableJackQ hθ,
    PaperLib.SymmetricFunction.omegaTheta_apply_stablePsumPart hθ.ne',
    TensorProduct.tmul_smul, smul_smul] at h
  rw [h]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  congr 1
  have hθp : θ ^ μ.parts.card * θ⁻¹ ^ μ.parts.card = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hθ.ne', one_pow]
  calc ((zPart μ : ℝ)⁻¹ * θ ^ μ.parts.card) *
        ((-1 : ℝ) ^ (n - μ.parts.card) * θ⁻¹ ^ μ.parts.card)
      = (θ ^ μ.parts.card * θ⁻¹ ^ μ.parts.card) *
          ((-1 : ℝ) ^ (n - μ.parts.card) * (zPart μ : ℝ)⁻¹) := by ring
    _ = _ := by rw [hθp, one_mul]

/-- **Finite-variable dual Jack Cauchy identity (`eqn:cauchy_dual`)**: for $\theta > 0$,
$u : \mathrm{Fin}\, a \to \mathbb{R}$, and $v : \mathrm{Fin}\, b \to \mathbb{R}$,
$$\prod_{i=0}^{a-1} \prod_{j=0}^{b-1} (1 + u_i v_j)
  = \sum_{n=0}^{ab} \sum_{\lambda \vdash n}
      P_\lambda(u; \theta)\, P_{\lambda'}(v; \theta^{-1}).$$ -/
theorem prod_one_add_mul_eq_sum_jackPolyPart {θ : ℝ} (hθ : 0 < θ) {a b : ℕ}
    (u : Fin a → ℝ) (v : Fin b → ℝ) :
    ∏ i : Fin a, ∏ j : Fin b, (1 + u i * v j) =
      ∑ n ∈ Finset.range (a * b + 1), ∑ lam : n.Partition,
        MvPolynomial.aeval u (jackPolyPart a θ lam) *
          MvPolynomial.aeval v (jackPolyPart b θ⁻¹ lam.conjugate) := by
  rw [prod_one_add_mul_eq_sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate (R := ℝ) u v,
    Fintype.card_fin, Fintype.card_fin]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [sum_aeval_schurPoly_mul_aeval_schurPoly_conjugate u v n,
    ← sum_neg_one_pow_zPart_inv_smul_aeval_psumPart_mul_aeval_psumPart (R := ℝ) u v n]
  let ρ₁ : SymmetricFunction ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval u).comp (SymmetricFunction.specialization ℝ a)
  let ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] ℝ :=
    (MvPolynomial.aeval v).comp (SymmetricFunction.specialization ℝ b)
  have h := congrArg (Algebra.TensorProduct.productMap ρ₁ ρ₂)
    (sum_stableJackP_tmul_stableJackP_conjugate hθ n)
  simp only [map_sum, map_smul, Algebra.TensorProduct.productMap_apply_tmul, smul_eq_mul] at h
  have hL : ∀ lam : n.Partition,
      ρ₁ (SymmetricFunction.stableJackP hθ lam) *
        ρ₂ (SymmetricFunction.stableJackP (inv_pos.mpr hθ) lam.conjugate) =
      MvPolynomial.aeval u (jackPolyPart a θ lam) *
        MvPolynomial.aeval v (jackPolyPart b θ⁻¹ lam.conjugate) := fun lam ↦ by
    simp only [ρ₁, ρ₂, SymmetricFunction.stableJackP_def, AlgHom.comp_apply,
      SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableJackP]
  have hR : ∀ μ : n.Partition,
      ((-1 : ℝ) ^ (n - μ.parts.card) * (zPart μ : ℝ)⁻¹) *
        (ρ₁ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) *
          ρ₂ (DirectSum.of _ n (stablePsumPartBases ℝ μ))) =
      ((-1 : ℝ) ^ (n - μ.parts.card) * ((algebraMap ℚ ℝ) (zPart μ : ℚ)⁻¹)) •
        (MvPolynomial.aeval u (psumPart (Fin a) ℝ μ) *
          MvPolynomial.aeval v (psumPart (Fin b) ℝ μ)) := fun μ ↦ by
    simp only [ρ₁, ρ₂, AlgHom.comp_apply, SymmetricFunction.specialization_of,
      coe_stableSymmetricProj_stablePsumPart_bases, smul_eq_mul, map_inv₀, map_natCast]
  simp_rw [hL, hR] at h
  exact h.symm

end OmegaDuality

end TauCeti
