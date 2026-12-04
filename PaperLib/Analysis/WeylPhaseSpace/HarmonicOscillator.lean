/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.WeylPhaseSpace.CoherentTransform
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

import PaperLib.Analysis.UnboundedOperator.Deficiency
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator

/-!
# Quantum Harmonic Oscillator on Schwartz Space and `L²`

Multidimensional quantum harmonic oscillator `H = I + ∑ j, (Q_j - i P_j)(Q_j + i P_j)` on
`𝓢(ℝ^d, K)` and `L²(ℝ^d; K)`: CCR ladder algebra, formal symmetry, Hermite eigenfunctions,
ladder bounds, essential self-adjointness on `schwartzSubmodule d K`, coherent-state `L²`-isometry,
and ground-state witnesses on `ℓ²(ℕ)`.

## Main declarations

- `SchwartzMap.harmonicOscillatorSchwartzCLM`, `_def`, `_apply`,
  `annihilOpCLM_createOpCLM_comm`, `annihilOpCLM_comm`, `createOpCLM_comm`,
  `integral_inner_createOpCLM`, `integral_inner_annihilOpCLM`,
  `integral_inner_harmonicOscillatorSchwartzCLM`,
  `harmonicOscillatorSchwartzCLM_hermitePiSchwartz`, `harmonicOscillatorSchwartzCLM_smulVec`.
- `SchwartzMap.sum_norm_sq_toLp_annihilOpCLM`, `norm_sq_toLp_createOpCLM`,
  `sum_norm_sq_toLp_createOpCLM`, `sum_norm_sq_toLp_createOpCLM_le`,
  `norm_sq_toLp_harmonicOscillatorSchwartzCLM`, `sum_norm_sq_toLp_createOpCLM_createOpCLM_le`.
- `SchwartzMap.harmonicOscillatorPMap`, `_domain`, `toLp_mem_harmonicOscillatorPMap_domain`,
  `_apply`, `isFormalAdjoint_harmonicOscillatorPMap`, `hasLowerBound_harmonicOscillatorPMap`,
  `dense_harmonicOscillatorPMap_domain`, `isEssentiallySelfAdjoint_harmonicOscillatorPMap`,
  `isSelfAdjoint_harmonicOscillatorPMap_closure`, `coherentTransformLp`,
  `coherentTransformLp_toLp`, `harmonicOscillatorPMap_smulVec_gaussianGroundState`,
  `exists_groundState_witness_harmonicOscillator_l2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace LineDeriv LinearPMap
  NNReal SchwartzMap

namespace SchwartzMap

/-! ### 1. Harmonic oscillator on Schwartz space and CCR ladder algebra -/

/-- The quantum harmonic oscillator
`H = I + ∑ j, (Q_j - i P_j)(Q_j + i P_j)` on vector-valued Schwartz space `𝓢(ℝ^d, K)`. -/
def harmonicOscillatorSchwartzCLM (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [NormedSpace ℂ K] : 𝓢(EuclideanSpace ℝ (Fin d), K) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), K) :=
  ContinuousLinearMap.id ℂ _ + ∑ j : Fin d, (createOpCLM j).comp (annihilOpCLM j)

/-- Definitional expansion of `SchwartzMap.harmonicOscillatorSchwartzCLM`. -/
theorem harmonicOscillatorSchwartzCLM_def (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [NormedSpace ℂ K] : harmonicOscillatorSchwartzCLM d K =
      ContinuousLinearMap.id ℂ _ + ∑ j : Fin d, (createOpCLM j).comp (annihilOpCLM j) := by rfl

/-- Pointwise evaluation of `SchwartzMap.harmonicOscillatorSchwartzCLM`. -/
@[simp, grind =]
theorem harmonicOscillatorSchwartzCLM_apply {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) (y : EuclideanSpace ℝ (Fin d)) :
    harmonicOscillatorSchwartzCLM d K Ψ y =
      Ψ y + ∑ j : Fin d, createOpCLM j (annihilOpCLM j Ψ) y := by
  simp [harmonicOscillatorSchwartzCLM_def]

section LadderAlgebra

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private lemma annihilOpCLM_eq (j : Fin d) :
    annihilOpCLM (F := F) j = posOpCLM j + Complex.I • momOpCLM j := by
  ext f y; simp [annihilOpCLM_apply, posOpCLM_apply, momOpCLM_apply, smul_smul, Complex.I_mul_I]

private lemma createOpCLM_eq (j : Fin d) :
    createOpCLM (F := F) j = posOpCLM j - Complex.I • momOpCLM j := by
  ext f y
  simp [createOpCLM_apply, posOpCLM_apply, momOpCLM_apply, smul_smul, Complex.I_mul_I,
    sub_eq_add_neg]

private def ladderOp (s : ℂ) (j : Fin d) : 𝓢(Eucl, F) →L[ℂ] 𝓢(Eucl, F) :=
  posOpCLM j + s • momOpCLM j

private lemma ladderOp_comm (s₁ s₂ : ℂ) (j k : Fin d) (Ψ : 𝓢(Eucl, F)) :
    ladderOp (F := F) s₁ j (ladderOp s₂ k Ψ) - ladderOp (F := F) s₂ k (ladderOp s₁ j Ψ) =
      ((s₂ - s₁) * (if j = k then Complex.I else 0)) • Ψ := by
  have hqq : posOpCLM j (posOpCLM k Ψ) = posOpCLM k (posOpCLM j Ψ) := by
    ext y; simp only [posOpCLM_apply, smul_smul, mul_comm]
  have hpp : momOpCLM j (momOpCLM k Ψ) = momOpCLM k (momOpCLM j Ψ) := by
    have h := sympOpCLM_comm (EuclideanSpace.single j (1 : ℝ), 0)
      (EuclideanSpace.single k (1 : ℝ), 0) Ψ
    simp only [sympOpCLM_single_zero, PhaseSpace.sympForm_apply, inner_zero_right, sub_self,
      Complex.ofReal_zero, mul_zero, zero_smul] at h
    exact sub_eq_zero.mp h
  have hexp (a b : ℂ) (p q : Fin d) : ladderOp (F := F) a p (ladderOp b q Ψ) =
      posOpCLM p (posOpCLM q Ψ) + b • posOpCLM p (momOpCLM q Ψ) +
        a • momOpCLM p (posOpCLM q Ψ) + (a * b) • momOpCLM p (momOpCLM q Ψ) := by
    simp only [ladderOp, add_apply, smul_apply, map_add, map_smul, smul_add, smul_smul]
    rw [mul_comm b a]; abel
  have hpm (p q : Fin d) : posOpCLM p (momOpCLM q Ψ) =
      momOpCLM q (posOpCLM p Ψ) + (if p = q then Complex.I else 0) • Ψ :=
    eq_add_of_sub_eq' (posOpCLM_momOpCLM_comm p q Ψ)
  rw [hexp s₁ s₂ j k, hexp s₂ s₁ k j, hqq, hpp, mul_comm s₁ s₂, hpm j k, hpm k j]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, smul_add, smul_smul]; module
  · simp only [hjk, Ne.symm hjk, ↓reduceIte, zero_smul, add_zero]; module

/-- Canonical commutation relation `[A_j, A_k^†] = 2 δ_{jk} I` for ladder operators on
Schwartz space. -/
theorem annihilOpCLM_createOpCLM_comm (j k : Fin d) (Ψ : 𝓢(Eucl, F)) :
    annihilOpCLM j (createOpCLM k Ψ) - createOpCLM k (annihilOpCLM j Ψ) =
      (if j = k then (2 : ℂ) else 0) • Ψ := by
  have ha : annihilOpCLM (F := F) j = ladderOp Complex.I j := annihilOpCLM_eq j
  have hc : createOpCLM (F := F) k = ladderOp (-Complex.I) k := by
    rw [createOpCLM_eq, ladderOp, sub_eq_add_neg, neg_smul]
  rw [ha, hc, ladderOp_comm]; split_ifs
  · congr 1; ring_nf; simp [Complex.I_sq]
  · simp

/-- Mutual commutativity `[A_j, A_k] = 0` of annihilation operators on Schwartz space. -/
theorem annihilOpCLM_comm (j k : Fin d) (Ψ : 𝓢(Eucl, F)) :
    annihilOpCLM j (annihilOpCLM k Ψ) = annihilOpCLM k (annihilOpCLM j Ψ) := by
  have ha (i : Fin d) : annihilOpCLM (F := F) i = ladderOp Complex.I i := annihilOpCLM_eq i
  have h := ladderOp_comm (F := F) Complex.I Complex.I j k Ψ
  simp only [sub_self, zero_mul, zero_smul] at h; rw [ha j, ha k]; exact sub_eq_zero.mp h

/-- Mutual commutativity `[A_j^†, A_k^†] = 0` of creation operators on Schwartz space. -/
theorem createOpCLM_comm (j k : Fin d) (Ψ : 𝓢(Eucl, F)) :
    createOpCLM j (createOpCLM k Ψ) = createOpCLM k (createOpCLM j Ψ) := by
  have hc (i : Fin d) : createOpCLM (F := F) i = ladderOp (-Complex.I) i := by
    rw [createOpCLM_eq, ladderOp, sub_eq_add_neg, neg_smul]
  have h := ladderOp_comm (F := F) (-Complex.I) (-Complex.I) j k Ψ
  simp only [sub_self, zero_mul, zero_smul] at h; rw [hc j, hc k]; exact sub_eq_zero.mp h

end LadderAlgebra

/-! ### 2. Formal symmetry, Hermite eigenfunctions, and tensor factorization -/

section FormalSymmetry

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

private def innerBilin : K →L[ℝ] K →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ⟪u, v⟫_ℂ, map_add' := fun v₁ v₂ ↦ inner_add_right u v₁ v₂
          map_smul' := fun r v ↦ by
            change ⟪u, r • v⟫_ℂ = r • ⟪u, v⟫_ℂ
            rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; rfl }
      map_add' := fun u₁ u₂ ↦ by ext v; exact inner_add_left u₁ u₂ v
      map_smul' := fun r u ↦ by
        ext v; change ⟪r • u, v⟫_ℂ = r • ⟪u, v⟫_ℂ
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r u, inner_smul_left]
        simp [RCLike.real_smul_eq_coe_smul (K := ℂ)] }
    1 fun u v ↦ by simpa using norm_inner_le_norm u v

private lemma integrable_inner (Φ Ψ : 𝓢(Eucl, K)) :
    Integrable (fun y : Eucl ↦ ⟪Φ y, Ψ y⟫_ℂ) volume :=
  (SchwartzMap.pairing (innerBilin (K := K)) Φ Ψ).integrable

private lemma inner_toLp_eq_integral (Φ Ψ : 𝓢(Eucl, K)) :
    ⟪Φ.toLp 2 (volume : Measure Eucl), Ψ.toLp 2 (volume : Measure Eucl)⟫_ℂ =
      ∫ y : Eucl, ⟪Φ y, Ψ y⟫_ℂ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [Φ.coeFn_toLp 2 volume, Ψ.coeFn_toLp 2 volume] with y hΦ hΨ; rw [hΦ, hΨ]

private lemma toLp_add (f g : 𝓢(Eucl, K)) :
    (f + g).toLp 2 (volume : Measure Eucl) = f.toLp 2 volume + g.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure Eucl)).map_add f g

private lemma toLp_smul (c : ℂ) (f : 𝓢(Eucl, K)) :
    (c • f).toLp 2 (volume : Measure Eucl) = c • f.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure Eucl)).map_smul c f

private lemma toLp_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Eucl, K)) :
    (∑ i ∈ s, f i).toLp 2 (volume : Measure Eucl) = ∑ i ∈ s, (f i).toLp 2 volume :=
  map_sum (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure Eucl)) f s

private lemma re_inner_toLp_self (f : 𝓢(Eucl, K)) :
    (⟪f.toLp 2 (volume : Measure Eucl), f.toLp 2 (volume : Measure Eucl)⟫_ℂ).re =
      ‖f.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
  rw [← RCLike.re_to_complex, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Formal `L²` adjoint relation between `createOpCLM j` and `annihilOpCLM j`. -/
theorem integral_inner_createOpCLM (j : Fin d) (Φ Ψ : 𝓢(Eucl, K)) :
    ∫ y : Eucl, ⟪Φ y, createOpCLM j Ψ y⟫_ℂ = ∫ y : Eucl, ⟪annihilOpCLM j Φ y, Ψ y⟫_ℂ := by
  have hL : (fun y : Eucl ↦ ⟪Φ y, createOpCLM j Ψ y⟫_ℂ) =
      fun y ↦ ⟪Φ y, posOpCLM j Ψ y⟫_ℂ - Complex.I * ⟪Φ y, momOpCLM j Ψ y⟫_ℂ := by
    funext y
    simp only [createOpCLM_eq, sub_apply, smul_apply, inner_sub_right, inner_smul_right]
  have hR : (fun y : Eucl ↦ ⟪annihilOpCLM j Φ y, Ψ y⟫_ℂ) =
      fun y ↦ ⟪posOpCLM j Φ y, Ψ y⟫_ℂ + (-Complex.I) * ⟪momOpCLM j Φ y, Ψ y⟫_ℂ := by
    funext y; simp only [annihilOpCLM_eq, add_apply, smul_apply, inner_add_left, inner_smul_left,
      Complex.conj_I]
  rw [hL, hR, integral_sub (integrable_inner Φ (posOpCLM j Ψ))
      ((integrable_inner Φ (momOpCLM j Ψ)).const_mul Complex.I),
    integral_add (integrable_inner (posOpCLM j Φ) Ψ)
      ((integrable_inner (momOpCLM j Φ) Ψ).const_mul (-Complex.I)),
    integral_const_mul, integral_const_mul, integral_inner_posOpCLM, integral_inner_momOpCLM]
  ring

/-- Formal `L²` adjoint relation between `annihilOpCLM j` and `createOpCLM j`. -/
theorem integral_inner_annihilOpCLM (j : Fin d) (Φ Ψ : 𝓢(Eucl, K)) :
    ∫ y : Eucl, ⟪Φ y, annihilOpCLM j Ψ y⟫_ℂ = ∫ y : Eucl, ⟪createOpCLM j Φ y, Ψ y⟫_ℂ := by
  have h := congrArg (starRingEnd ℂ) (integral_inner_createOpCLM j Ψ Φ)
  have hs (A B : 𝓢(Eucl, K)) :
      (starRingEnd ℂ) (∫ y : Eucl, ⟪A y, B y⟫_ℂ) = ∫ y : Eucl, ⟪B y, A y⟫_ℂ := by
    rw [← integral_conj]; exact integral_congr_ae (.of_forall fun y ↦ inner_conj_symm (B y) (A y))
  rwa [hs, hs, eq_comm] at h

private lemma inner_toLp_createOpCLM (j : Fin d) (Φ Ψ : 𝓢(Eucl, K)) :
    ⟪Φ.toLp 2 (volume : Measure Eucl), (createOpCLM j Ψ).toLp 2 volume⟫_ℂ =
      ⟪(annihilOpCLM j Φ).toLp 2 volume, Ψ.toLp 2 volume⟫_ℂ := by
  rw [inner_toLp_eq_integral, inner_toLp_eq_integral, integral_inner_createOpCLM]

private lemma inner_toLp_annihilOpCLM (j : Fin d) (Φ Ψ : 𝓢(Eucl, K)) :
    ⟪Φ.toLp 2 (volume : Measure Eucl), (annihilOpCLM j Ψ).toLp 2 volume⟫_ℂ =
      ⟪(createOpCLM j Φ).toLp 2 volume, Ψ.toLp 2 volume⟫_ℂ := by
  rw [inner_toLp_eq_integral, inner_toLp_eq_integral, integral_inner_annihilOpCLM]

/-- Formal symmetry of `SchwartzMap.harmonicOscillatorSchwartzCLM` with respect to the `L²`
inner product. -/
theorem integral_inner_harmonicOscillatorSchwartzCLM (Φ Ψ : 𝓢(Eucl, K)) :
    ∫ y : Eucl, ⟪Φ y, harmonicOscillatorSchwartzCLM d K Ψ y⟫_ℂ =
      ∫ y : Eucl, ⟪harmonicOscillatorSchwartzCLM d K Φ y, Ψ y⟫_ℂ := by
  rw [← inner_toLp_eq_integral, ← inner_toLp_eq_integral]
  have hH (f : 𝓢(Eucl, K)) : harmonicOscillatorSchwartzCLM d K f =
      f + ∑ j : Fin d, createOpCLM j (annihilOpCLM j f) := by ext y; simp
  rw [hH Ψ, hH Φ, toLp_add, toLp_add, toLp_sum, toLp_sum, inner_add_right, inner_add_left,
    inner_sum, sum_inner]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [inner_toLp_createOpCLM, inner_toLp_annihilOpCLM]

end FormalSymmetry

section HermiteAndTensor

private lemma lineDerivOp_prod_hermite {d : ℕ} (j : Fin d) (α : Fin d → ℕ) (g : ℝ → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (heq : ∀ u : EuclideanSpace ℝ (Fin d), f u =
      (∏ i ∈ Finset.univ.erase j, ((TauCeti.hermiteFunction (α i) (u i) : ℝ) : ℂ)) *
        ((g (u j) : ℝ) : ℂ))
    (dg : ℝ → ℝ) (hd : ∀ x : ℝ, HasDerivAt g (dg x) x) (u : EuclideanSpace ℝ (Fin d)) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} f u =
      (∏ i ∈ Finset.univ.erase j, ((TauCeti.hermiteFunction (α i) (u i) : ℝ) : ℂ)) *
        ((dg (u j) : ℝ) : ℂ) := by
  let P : ℂ := ∏ i ∈ Finset.univ.erase j, ((TauCeti.hermiteFunction (α i) (u i) : ℝ) : ℂ)
  have haff : HasDerivAt (fun t : ℝ ↦ u + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add u
  have hL : HasDerivAt (fun t : ℝ ↦ f (u + t • EuclideanSpace.single j (1 : ℝ)))
      (∂_{EuclideanSpace.single j (1 : ℝ)} f u) 0 := by
    have hc := (f.differentiableAt (x := u + (0 : ℝ) •
      EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 haff
    simpa [Function.comp_def, lineDerivOp_apply_eq_fderiv] using hc
  have hf (t : ℝ) : f (u + t • EuclideanSpace.single j (1 : ℝ)) = P * (g (u j + t) : ℂ) := by
    rw [heq, show (u + t • EuclideanSpace.single j (1 : ℝ)) j = u j + t by
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]]
    congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
      simp [PiLp.add_apply, PiLp.smul_apply, Finset.ne_of_mem_erase hi]
  have hR0 : HasDerivAt (fun t : ℝ ↦ P * (g (u j + t) : ℂ)) (P * (dg (u j) : ℂ)) 0 := by
    have hd0 : HasDerivAt g (dg (u j)) (u j + 0) := by simpa using hd (u j)
    simpa using (hd0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add (u j))).ofReal_comp.const_mul P
  exact hL.unique (hR0.congr_of_eventuallyEq (.of_forall hf))

/-- Eigenvalue equation for the multidimensional Hermite functions `hermitePiSchwartz d α` under
`harmonicOscillatorSchwartzCLM`: eigenvalue `1 + 2 * ∑ j, α j`. -/
theorem harmonicOscillatorSchwartzCLM_hermitePiSchwartz (d : ℕ) (α : Fin d → ℕ) :
    harmonicOscillatorSchwartzCLM d ℂ (hermitePiSchwartz d α) =
      ((1 + 2 * ∑ j : Fin d, (α j : ℝ) : ℝ) : ℂ) • hermitePiSchwartz d α := by
  ext y; rw [harmonicOscillatorSchwartzCLM_apply, smul_apply]
  have hterm (j : Fin d) : createOpCLM j (annihilOpCLM j (hermitePiSchwartz d α)) y =
      (2 * (α j : ℂ)) * hermitePiSchwartz d α y := by
    have hpos : ∂_{EuclideanSpace.single j (1 : ℝ)} (posOpCLM j (hermitePiSchwartz d α)) =
        posOpCLM j (∂_{EuclideanSpace.single j (1 : ℝ)} (hermitePiSchwartz d α)) +
          hermitePiSchwartz d α := by
      have hc := posOpCLM_momOpCLM_comm j j (hermitePiSchwartz d α); simp only [↓reduceIte] at hc
      have hmom (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          ∂_{EuclideanSpace.single j (1 : ℝ)} g = Complex.I • momOpCLM j g := by
        ext x; simp [momOpCLM_apply, ← mul_assoc, Complex.I_mul_I]
      rw [hmom (posOpCLM j _), hmom _, map_smul]
      have hI := congrArg (Complex.I • ·) hc
      simp only [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul] at hI
      exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg] using congrArg (- ·) hI)
    have hca : createOpCLM j (annihilOpCLM j (hermitePiSchwartz d α)) y =
        ((y j : ℂ) ^ 2 - 1) • hermitePiSchwartz d α y - ∂_{EuclideanSpace.single j (1 : ℝ)}
          (∂_{EuclideanSpace.single j (1 : ℝ)} (hermitePiSchwartz d α)) y := by
      have ha : annihilOpCLM j (hermitePiSchwartz d α) = posOpCLM j (hermitePiSchwartz d α) +
          ∂_{EuclideanSpace.single j (1 : ℝ)} (hermitePiSchwartz d α) := by
        ext x; simp [annihilOpCLM_apply]
      rw [createOpCLM_apply, annihilOpCLM_apply, ha, LineDeriv.lineDerivOp_add, hpos]
      simp only [add_apply, posOpCLM_apply, smul_add, smul_smul, sub_smul, one_smul]
      rw [← sq]; abel
    have h0 (u : EuclideanSpace ℝ (Fin d)) : hermitePiSchwartz d α u =
        (∏ i ∈ Finset.univ.erase j, ((TauCeti.hermiteFunction (α i) (u i) : ℝ) : ℂ)) *
          ((TauCeti.hermiteFunction (α j) (u j) : ℝ) : ℂ) := by
      rw [hermitePiSchwartz_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
    have h1 := lineDerivOp_prod_hermite j α _ (hermitePiSchwartz d α) h0
      (deriv (TauCeti.hermiteFunction (α j))) fun x ↦
        (TauCeti.hasDerivAt_hermiteFunction (α j) x).differentiableAt.hasDerivAt
    have h2 := lineDerivOp_prod_hermite j α _
      (∂_{EuclideanSpace.single j (1 : ℝ)} (hermitePiSchwartz d α)) h1
      (fun x ↦ (x ^ 2 - (2 * α j + 1)) * TauCeti.hermiteFunction (α j) x)
      (TauCeti.hasDerivAt_deriv_hermiteFunction (α j)) y
    rw [hca, h2, h0 y, smul_eq_mul]; push_cast; ring
  simp_rw [hterm, ← Finset.sum_mul]; push_cast; simp only [smul_eq_mul, Finset.mul_sum]; ring

private lemma lineDerivOp_smulVec {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (w : EuclideanSpace ℝ (Fin d))
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (v : F) :
    ∂_{w} (smulVec ψ v) = smulVec (∂_{w} ψ) v := by
  ext y
  let L : ℂ →L[ℝ] F := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  have hcomp : (⇑(smulVec ψ v) : EuclideanSpace ℝ (Fin d) → F) = L ∘ ⇑ψ := funext fun _ ↦ rfl
  rw [lineDerivOp_apply_eq_fderiv, smulVec_apply, lineDerivOp_apply_eq_fderiv, hcomp,
    (L.hasFDerivAt.comp y (ψ.differentiableAt (x := y)).hasFDerivAt).fderiv]; rfl

/-- Compatibility of `harmonicOscillatorSchwartzCLM` with elementary Schwartz-vector tensors
`smulVec ψ v`. -/
theorem harmonicOscillatorSchwartzCLM_smulVec {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (v : F) :
    harmonicOscillatorSchwartzCLM d F (smulVec ψ v) =
      smulVec (harmonicOscillatorSchwartzCLM d ℂ ψ) v := by
  ext y
  have ha (j : Fin d) : annihilOpCLM j (smulVec ψ v) = smulVec (annihilOpCLM j ψ) v := by
    ext x; simp [annihilOpCLM_apply, lineDerivOp_smulVec, smulVec_apply, smul_smul, add_smul]
  have hc (j : Fin d) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      createOpCLM j (smulVec φ v) = smulVec (createOpCLM j φ) v := by
    ext x; simp [createOpCLM_apply, lineDerivOp_smulVec, smulVec_apply, smul_smul, sub_smul]
  simp only [harmonicOscillatorSchwartzCLM_apply, smulVec_apply, ha, hc, add_smul,
    Finset.sum_smul]

end HermiteAndTensor

/-! ### 3. Second and fourth-order `L²` norm bounds via CCR algebra -/

section LadderBounds

variable {d : ℕ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
local notation "Eucl" => EuclideanSpace ℝ (Fin d)

/-- Exact `L²` energy identity:
`∑ j, ‖A_j Ψ‖_{L²}² = Re ⟪Ψ, H Ψ⟫_{L²} - ‖Ψ‖_{L²}²`. -/
theorem sum_norm_sq_toLp_annihilOpCLM (Ψ : 𝓢(Eucl, K)) :
    ∑ j : Fin d, ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 =
      (⟪Ψ.toLp 2 (volume : Measure Eucl),
        (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)⟫_ℂ).re -
        ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
  have hH : harmonicOscillatorSchwartzCLM d K Ψ =
      Ψ + ∑ j : Fin d, createOpCLM j (annihilOpCLM j Ψ) := by ext y; simp
  have hc : ⟪Ψ.toLp 2 (volume : Measure Eucl),
      (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 volume⟫_ℂ =
      ⟪Ψ.toLp 2 (volume : Measure Eucl), Ψ.toLp 2 volume⟫_ℂ + ∑ j : Fin d,
        ⟪(annihilOpCLM j Ψ).toLp 2 volume, (annihilOpCLM j Ψ).toLp 2 volume⟫_ℂ := by
    rw [hH, toLp_add, toLp_sum, inner_add_right, inner_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ inner_toLp_createOpCLM j _ _
  have hre := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.re_sum, re_inner_toLp_self] at hre; linarith

/-- Coordinate-wise `L²` norm identity `‖A_j^† Ψ‖_{L²}² = ‖A_j Ψ‖_{L²}² + 2 ‖Ψ‖_{L²}²`. -/
theorem norm_sq_toLp_createOpCLM (j : Fin d) (Ψ : 𝓢(Eucl, K)) :
    ‖(createOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 =
      ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
        2 * ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
  have hcomm : annihilOpCLM j (createOpCLM j Ψ) =
      createOpCLM j (annihilOpCLM j Ψ) + (2 : ℂ) • Ψ := by
    have h := annihilOpCLM_createOpCLM_comm j j Ψ; simp only [↓reduceIte] at h
    exact eq_add_of_sub_eq' h
  have hc : ⟪(createOpCLM j Ψ).toLp 2 (volume : Measure Eucl),
      (createOpCLM j Ψ).toLp 2 volume⟫_ℂ =
      ⟪(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl), (annihilOpCLM j Ψ).toLp 2 volume⟫_ℂ +
        (2 : ℂ) * ⟪Ψ.toLp 2 volume, Ψ.toLp 2 volume⟫_ℂ := by
    rw [← inner_toLp_annihilOpCLM, hcomm, toLp_add, toLp_smul, inner_add_right, inner_smul_right,
      inner_toLp_createOpCLM]
  have hre := congrArg Complex.re hc
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.add_re, Complex.re_ofReal_mul] at hre
  simpa only [re_inner_toLp_self] using hre

/-- Summed `L²` norm identity
`∑ j, ‖A_j^† Ψ‖_{L²}² = ∑ j, ‖A_j Ψ‖_{L²}² + 2 d ‖Ψ‖_{L²}²`. -/
theorem sum_norm_sq_toLp_createOpCLM (Ψ : 𝓢(Eucl, K)) :
    ∑ j : Fin d, ‖(createOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 =
      ∑ j : Fin d, ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
        2 * (d : ℝ) * ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
  simp_rw [norm_sq_toLp_createOpCLM, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- First-order creation bound `∑ j, ‖A_j^† Ψ‖_{L²}² ≤ (2 d + 1) Re ⟪Ψ, H Ψ⟫_{L²}`. -/
theorem sum_norm_sq_toLp_createOpCLM_le (Ψ : 𝓢(Eucl, K)) :
    ∑ j : Fin d, ‖(createOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 ≤
      (2 * d + 1 : ℝ) * (⟪Ψ.toLp 2 (volume : Measure Eucl),
        (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)⟫_ℂ).re := by
  have ha := sum_norm_sq_toLp_annihilOpCLM Ψ; have hc := sum_norm_sq_toLp_createOpCLM Ψ
  have hA : 0 ≤ ∑ j : Fin d, ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [sq_nonneg ‖Ψ.toLp 2 (volume : Measure Eucl)‖, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- Exact second-order `L²` norm identity for the harmonic oscillator:
`‖H Ψ‖_{L²}² = ‖Ψ‖_{L²}² + 4 ∑ j, ‖A_j Ψ‖_{L²}² + ∑ j, ∑ k, ‖A_j (A_k Ψ)‖_{L²}²`. -/
theorem norm_sq_toLp_harmonicOscillatorSchwartzCLM (Ψ : 𝓢(Eucl, K)) :
    ‖(harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 =
      ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 +
        4 * ∑ j : Fin d, ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
        ∑ j : Fin d, ∑ k : Fin d, ‖(annihilOpCLM j (annihilOpCLM k Ψ)).toLp 2
          (volume : Measure Eucl)‖ ^ 2 := by
  let HΨ := harmonicOscillatorSchwartzCLM d K Ψ
  have hdef : HΨ = Ψ + ∑ k : Fin d, createOpCLM k (annihilOpCLM k Ψ) := by ext y; simp [HΨ]
  have hAH (j : Fin d) : annihilOpCLM j HΨ = (3 : ℂ) • annihilOpCLM j Ψ +
      ∑ k : Fin d, createOpCLM k (annihilOpCLM k (annihilOpCLM j Ψ)) := by
    have hcomm (k : Fin d) : annihilOpCLM j (createOpCLM k (annihilOpCLM k Ψ)) =
        createOpCLM k (annihilOpCLM k (annihilOpCLM j Ψ)) +
          (if j = k then (2 : ℂ) else 0) • annihilOpCLM k Ψ := by
      have hc := annihilOpCLM_createOpCLM_comm j k (annihilOpCLM k Ψ)
      rw [annihilOpCLM_comm j k Ψ] at hc; exact eq_add_of_sub_eq' hc
    rw [hdef, map_add, map_sum]
    simp only [hcomm, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have h3 : annihilOpCLM j Ψ + (2 : ℂ) • annihilOpCLM j Ψ = (3 : ℂ) • annihilOpCLM j Ψ := by
      module
    rw [add_left_comm, h3, add_comm]
  have hc : ⟪HΨ.toLp 2 (volume : Measure Eucl), HΨ.toLp 2 volume⟫_ℂ =
      ⟪Ψ.toLp 2 (volume : Measure Eucl), HΨ.toLp 2 volume⟫_ℂ +
        ((3 : ℂ) * ∑ j : Fin d,
            ⟪(annihilOpCLM j Ψ).toLp 2 volume, (annihilOpCLM j Ψ).toLp 2 volume⟫_ℂ +
          ∑ j : Fin d, ∑ k : Fin d,
            ⟪(annihilOpCLM j (annihilOpCLM k Ψ)).toLp 2 volume,
              (annihilOpCLM j (annihilOpCLM k Ψ)).toLp 2 volume⟫_ℂ) := by
    have hH1 : ⟪HΨ.toLp 2 (volume : Measure Eucl), HΨ.toLp 2 volume⟫_ℂ =
        ⟪Ψ.toLp 2 volume, HΨ.toLp 2 volume⟫_ℂ + ∑ j : Fin d,
          ⟪(createOpCLM j (annihilOpCLM j Ψ)).toLp 2 volume, HΨ.toLp 2 volume⟫_ℂ := by
      rw [← sum_inner, ← inner_add_left, ← toLp_sum, ← toLp_add, ← hdef]
    rw [hH1]; congr 1
    have hterm (j : Fin d) : ⟪(createOpCLM j (annihilOpCLM j Ψ)).toLp 2 (volume : Measure Eucl),
        HΨ.toLp 2 volume⟫_ℂ = (3 : ℂ) * ⟪(annihilOpCLM j Ψ).toLp 2 volume,
        (annihilOpCLM j Ψ).toLp 2 volume⟫_ℂ + ∑ k : Fin d,
          ⟪(annihilOpCLM k (annihilOpCLM j Ψ)).toLp 2 volume,
            (annihilOpCLM k (annihilOpCLM j Ψ)).toLp 2 volume⟫_ℂ := by
      rw [← inner_toLp_annihilOpCLM, hAH j, toLp_add, toLp_smul, toLp_sum, inner_add_right,
        inner_smul_right, inner_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ inner_toLp_createOpCLM k _ _
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.univ)]
  have hre := congrArg Complex.re hc
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num] at hre
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, re_inner_toLp_self] at hre
  have h1 := sum_norm_sq_toLp_annihilOpCLM Ψ; linarith

private lemma norm_sq_toLp_annihil_create (j k : Fin d) (Ψ : 𝓢(Eucl, K)) :
    ‖(annihilOpCLM k (createOpCLM j Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2 =
      ‖(createOpCLM j (annihilOpCLM k Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
        (if k = j then 4 * ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
          4 * ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 else 0) := by
  by_cases hkj : k = j
  · subst hkj
    have hcomm : annihilOpCLM k (createOpCLM k Ψ) =
        createOpCLM k (annihilOpCLM k Ψ) + (2 : ℂ) • Ψ := by
      have h := annihilOpCLM_createOpCLM_comm k k Ψ; simp only [↓reduceIte] at h
      exact eq_add_of_sub_eq' h
    rw [hcomm, toLp_add, toLp_smul, norm_add_sq (𝕜 := ℂ), inner_smul_right]
    have hre_cross : (2 * ⟪(createOpCLM k (annihilOpCLM k Ψ)).toLp 2 (volume : Measure Eucl),
        Ψ.toLp 2 volume⟫_ℂ).re = 2 * ‖(annihilOpCLM k Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
      rw [← inner_toLp_annihilOpCLM, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.re_ofReal_mul, re_inner_toLp_self]
    have hnorm2 : ‖(2 : ℂ) • Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 =
        4 * ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by rw [norm_smul]; norm_num; ring
    simp only [RCLike.re_to_complex, ↓reduceIte] at hre_cross ⊢; rw [hre_cross, hnorm2]; ring
  · have hcomm : annihilOpCLM k (createOpCLM j Ψ) = createOpCLM j (annihilOpCLM k Ψ) := by
      have h := annihilOpCLM_createOpCLM_comm k j Ψ
      simp only [hkj, ↓reduceIte, zero_smul] at h; exact sub_eq_zero.mp h
    simp [hkj, hcomm]

/-- Second-order creation bound
`∑ j, ∑ k, ‖A_k^† (A_j^† Ψ)‖_{L²}² ≤ (2 d + 2)² ‖H Ψ‖_{L²}²`. -/
theorem sum_norm_sq_toLp_createOpCLM_createOpCLM_le (Ψ : 𝓢(Eucl, K)) :
    ∑ j : Fin d, ∑ k : Fin d,
        ‖(createOpCLM k (createOpCLM j Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2 ≤
      ((2 * d + 2 : ℝ) ^ 2) *
        ‖(harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
  have hstep2 (j : Fin d) :
      ∑ k : Fin d, ‖(annihilOpCLM k (createOpCLM j Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2 =
        ∑ k : Fin d, ‖(createOpCLM j (annihilOpCLM k Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
          4 * ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
          4 * ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
    simp only [norm_sq_toLp_annihil_create, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  have hexact : ∑ j : Fin d, ∑ k : Fin d,
      ‖(createOpCLM k (createOpCLM j Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2 =
      (∑ j : Fin d, ∑ k : Fin d,
        ‖(annihilOpCLM j (annihilOpCLM k Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2) +
        (4 * (d : ℝ) + 4) * ∑ j : Fin d, ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2 +
        (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ)) * ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2 := by
    simp only [hstep2, norm_sq_toLp_createOpCLM, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [hexact, norm_sq_toLp_harmonicOscillatorSchwartzCLM]
  set N0 := ‖Ψ.toLp 2 (volume : Measure Eucl)‖ ^ 2
  set N1 := ∑ j : Fin d, ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure Eucl)‖ ^ 2
  set N2 := ∑ j : Fin d, ∑ k : Fin d,
    ‖(annihilOpCLM j (annihilOpCLM k Ψ)).toLp 2 (volume : Measure Eucl)‖ ^ 2
  have hN0 : 0 ≤ N0 := sq_nonneg _
  have hN1 : 0 ≤ N1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN2 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * (d : ℝ) + 4) hN0,
    mul_nonneg (by positivity : 0 ≤ 16 * (d : ℝ) ^ 2 + 28 * (d : ℝ) + 12) hN1,
    mul_nonneg (by positivity : 0 ≤ 4 * (d : ℝ) ^ 2 + 8 * (d : ℝ) + 3) hN2]

end LadderBounds

/-! ### 4. Unbounded `LinearPMap` and essential self-adjointness on `L²(ℝ^d; K)` -/

section EssentialSelfAdjointness

private lemma toLp_injective (d : ℕ) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] :
    Function.Injective (fun Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K) ↦
      Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := fun Φ Ψ h ↦ by
  have h' : Φ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := h
  exact DFunLike.coe_injective ((Φ.continuous.ae_eq_iff_eq volume Ψ.continuous).mp
    ((Φ.coeFn_toLp 2 volume).symm.trans (h' ▸ Ψ.coeFn_toLp 2 volume)))

private def schwartzEquivSubmodule (d : ℕ) (K : Type*) [NormedAddCommGroup K] [NormedSpace ℂ K] :
    𝓢(EuclideanSpace ℝ (Fin d), K) ≃ₗ[ℂ] schwartzSubmodule d K :=
  LinearEquiv.ofInjective
    (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toLinearMap
    (toLp_injective d K)

/-- The quantum harmonic oscillator as an unbounded partial linear map on `Lp K 2 volume` with
domain `schwartzSubmodule d K`. -/
def harmonicOscillatorPMap (d : ℕ) (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) where
  domain := schwartzSubmodule d K
  toFun :=
    ((SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toLinearMap.comp
      (harmonicOscillatorSchwartzCLM d K).toLinearMap).comp
      (schwartzEquivSubmodule d K).symm.toLinearMap

/-- Domain of `SchwartzMap.harmonicOscillatorPMap`. -/
@[simp, grind =]
theorem harmonicOscillatorPMap_domain (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : (harmonicOscillatorPMap d K).domain = schwartzSubmodule d K := by rfl

/-- Every embedded Schwartz function belongs to the domain of `harmonicOscillatorPMap`. -/
theorem toLp_mem_harmonicOscillatorPMap_domain {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    Ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ∈
      (harmonicOscillatorPMap d K).domain := by
  rw [harmonicOscillatorPMap_domain]; exact ⟨Ψ, rfl⟩

/-- Evaluation of `SchwartzMap.harmonicOscillatorPMap` on embedded Schwartz vectors. -/
@[simp, grind =]
theorem harmonicOscillatorPMap_apply {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    harmonicOscillatorPMap d K ⟨Ψ.toLp 2 volume, toLp_mem_harmonicOscillatorPMap_domain Ψ⟩ =
      (harmonicOscillatorSchwartzCLM d K Ψ).toLp 2 volume := by
  change (harmonicOscillatorSchwartzCLM d K ((schwartzEquivSubmodule d K).symm
    (schwartzEquivSubmodule d K Ψ))).toLp 2 volume = _
  rw [LinearEquiv.symm_apply_apply]

private lemma exists_schwartz_eq_of_mem_domain {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (x : (harmonicOscillatorPMap d K).domain) :
    ∃ Φ : 𝓢(EuclideanSpace ℝ (Fin d), K),
      x = ⟨Φ.toLp 2 volume, toLp_mem_harmonicOscillatorPMap_domain Φ⟩ := by
  obtain ⟨Φ, hΦ⟩ := (mem_schwartzSubmodule_iff _).mp
    (by rw [← harmonicOscillatorPMap_domain d K]; exact x.2)
  exact ⟨Φ, Subtype.ext hΦ.symm⟩

/-- `SchwartzMap.harmonicOscillatorPMap` is formally self-adjoint on `Lp K 2 volume`. -/
theorem isFormalAdjoint_harmonicOscillatorPMap (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] :
    (harmonicOscillatorPMap d K).IsFormalAdjoint (harmonicOscillatorPMap d K) := by
  intro x y; obtain ⟨Φ, rfl⟩ := exists_schwartz_eq_of_mem_domain x
  obtain ⟨Ψ, rfl⟩ := exists_schwartz_eq_of_mem_domain y
  rw [harmonicOscillatorPMap_apply, harmonicOscillatorPMap_apply, inner_toLp_eq_integral,
    inner_toLp_eq_integral, integral_inner_harmonicOscillatorSchwartzCLM]

/-- `SchwartzMap.harmonicOscillatorPMap` is bounded below by `1` on its domain. -/
theorem hasLowerBound_harmonicOscillatorPMap (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : (harmonicOscillatorPMap d K).HasLowerBound 1 := by
  intro x; obtain ⟨Ψ, rfl⟩ := exists_schwartz_eq_of_mem_domain x
  rw [harmonicOscillatorPMap_apply, RCLike.re_to_complex]
  have hsum := sum_norm_sq_toLp_annihilOpCLM Ψ
  have hnonneg : 0 ≤ ∑ j : Fin d,
      ‖(annihilOpCLM j Ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  dsimp only; linarith

/-- The domain of `SchwartzMap.harmonicOscillatorPMap` is norm-dense in `Lp K 2 volume`. -/
theorem dense_harmonicOscillatorPMap_domain (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : Dense ((harmonicOscillatorPMap d K).domain :
      Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  rw [harmonicOscillatorPMap_domain]; exact dense_schwartzSubmodule d K

private lemma harmonicOscillatorPMap_closure_deficiency_eq_bot (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {z : ℂ} (hz : z.im ≠ 0) :
    (harmonicOscillatorPMap d K).closure.deficiencySubspace z = ⊥ := by
  set T := harmonicOscillatorPMap d K
  have hcl_dense : Dense (T.closure.domain :
      Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
    LinearPMap.dense_closure_domain (dense_harmonicOscillatorPMap_domain d K)
  rw [Submodule.eq_bot_iff]; intro u hu
  obtain ⟨hu_dom, hu_adj⟩ := (LinearPMap.mem_deficiencySubspace_iff T.closure z u).mp hu
  have hortho_gen (α : Fin d → ℕ) (v : K) : ⟪u, (smulVec (hermitePiSchwartz d α) v).toLp 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))⟫_ℂ = 0 := by
    let hψ : 𝓢(EuclideanSpace ℝ (Fin d), K) := smulVec (hermitePiSchwartz d α) v
    let h : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hψ.toLp 2 volume
    let ev : ℝ := 1 + 2 * ∑ j : Fin d, (α j : ℝ)
    have hmem_T : h ∈ T.domain := toLp_mem_harmonicOscillatorPMap_domain hψ
    have hmem_cl : h ∈ T.closure.domain := T.le_closure.1 hmem_T
    have heig : T.closure ⟨h, hmem_cl⟩ = (ev : ℂ) • h := by
      rw [← T.le_closure.2 (x := ⟨h, hmem_T⟩) (y := ⟨h, hmem_cl⟩) rfl]
      change harmonicOscillatorPMap d K
        ⟨hψ.toLp 2 volume, toLp_mem_harmonicOscillatorPMap_domain hψ⟩ = _
      rw [harmonicOscillatorPMap_apply]; dsimp only [hψ, h]
      rw [harmonicOscillatorSchwartzCLM_smulVec, harmonicOscillatorSchwartzCLM_hermitePiSchwartz]
      have hsm : smulVec (((ev : ℝ) : ℂ) • hermitePiSchwartz d α) v =
          (ev : ℂ) • smulVec (hermitePiSchwartz d α) v := by
        ext y; rw [smulVec_apply, smul_apply, smul_apply, smulVec_apply, smul_eq_mul, smul_smul]
      rw [hsm, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), (SchwartzMap.toLpCLM ℂ K 2 volume).map_smul,
        SchwartzMap.toLpCLM_apply]
    have hadj_rel : ⟪u, T.closure ⟨h, hmem_cl⟩⟫_ℂ = ⟪(T.closure)† ⟨u, hu_dom⟩, h⟫_ℂ :=
      (LinearPMap.adjoint_isFormalAdjoint hcl_dense ⟨u, hu_dom⟩ ⟨h, hmem_cl⟩).symm
    rw [heig, hu_adj, inner_smul_right, inner_smul_left] at hadj_rel
    have hnz : (ev : ℂ) - (starRingEnd ℂ) z ≠ 0 := fun h0 ↦ hz <| by
      simpa [Complex.conj_im] using congrArg Complex.im h0
    exact (mul_eq_zero.mp (by rw [sub_mul]; exact sub_eq_zero.mpr hadj_rel)).resolve_left hnz
  let S : Submodule ℂ (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    Submodule.span ℂ (Set.range fun p : (Fin d → ℕ) × K ↦
      (smulVec (hermitePiSchwartz d p.1) p.2).toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hortho_S : ∀ w ∈ (S : Set _), ⟪u, w⟫_ℂ = 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ hp => obtain ⟨⟨α, v⟩, rfl⟩ := hp; exact hortho_gen α v
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c _ _ hx => rw [inner_smul_right, hx, mul_zero]
  have hcl := closure_minimal (s := (S : Set _)) (t := {w | ⟪u, w⟫_ℂ = 0})
    (fun w hw ↦ hortho_S w hw) (isClosed_singleton.preimage (continuous_const.inner continuous_id))
  rw [(dense_hermiteSpan_lp d K).closure_eq] at hcl
  exact inner_self_eq_zero.mp (hcl (Set.mem_univ u))

/-- **Essential self-adjointness of the quantum harmonic oscillator**:
`SchwartzMap.harmonicOscillatorPMap d K` is essentially self-adjoint on `Lp K 2 volume` for every
dimension `d` and complex Hilbert space `K`. -/
theorem isEssentiallySelfAdjoint_harmonicOscillatorPMap (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    (harmonicOscillatorPMap d K).IsEssentiallySelfAdjoint := by
  set T := harmonicOscillatorPMap d K
  have hd : Dense (T.domain : Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) :=
    dense_harmonicOscillatorPMap_domain d K
  have hsym : T.IsFormalAdjoint T := isFormalAdjoint_harmonicOscillatorPMap d K
  have hc : T.IsClosable := hsym.isClosable hd
  refine ⟨hd, hc, ?_⟩
  rw [LinearPMap.isSelfAdjoint_iff_deficiency_eq_bot (LinearPMap.dense_closure_domain hd)
    hsym.closure hc.closure_isClosed, LinearPMap.deficiencyPlus_def,
    LinearPMap.deficiencyMinus_def]
  exact ⟨harmonicOscillatorPMap_closure_deficiency_eq_bot d K (by simp),
    harmonicOscillatorPMap_closure_deficiency_eq_bot d K (by simp)⟩

/-- The closure of `SchwartzMap.harmonicOscillatorPMap d K` is self-adjoint on `Lp K 2 volume`. -/
theorem isSelfAdjoint_harmonicOscillatorPMap_closure (d : ℕ) (K : Type*)
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    IsSelfAdjoint (harmonicOscillatorPMap d K).closure :=
  (isEssentiallySelfAdjoint_harmonicOscillatorPMap d K).isSelfAdjoint_closure

end EssentialSelfAdjointness

/-! ### 5. `L²`-isometric extension of the coherent-state transform -/

section CoherentTransformLp

private def coherentTransformDenseMap (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : 𝓢(EuclideanSpace ℝ (Fin d), K) →ₗ[ℂ]
      Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (SchwartzMap.toLpCLM ℂ K 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))).toLinearMap

private def coherentTransformScaledMap (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : 𝓢(EuclideanSpace ℝ (Fin d), K) →ₗ[ℂ]
      Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * d)))) :=
  ((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • ((SchwartzMap.toLpCLM ℂ K 2
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * d))))).toLinearMap.comp
      (coherentTransform d K).toLinearMap)

private lemma denseRange_coherentTransformDenseMap (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] : DenseRange (coherentTransformDenseMap d K) := by
  have h : Set.range (coherentTransformDenseMap d K) =
      (schwartzSubmodule d K : Set (Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := rfl
  rw [DenseRange, h]; exact dense_schwartzSubmodule d K

private lemma norm_coherentTransformScaledMap (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    ‖coherentTransformScaledMap d K Ψ‖ = ‖coherentTransformDenseMap d K Ψ‖ := by
  have hc_nonneg : 0 ≤ (Real.sqrt ((2 * π) ^ d))⁻¹ := by positivity
  have hc_sq : ((Real.sqrt ((2 * π) ^ d))⁻¹) ^ 2 = ((2 * π) ^ d)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (pow_pos Real.two_pi_pos d).le]
  have hre := congrArg Complex.re (integral_inner_coherentTransform Ψ Ψ)
  have hcast : ((2 * π) ^ d : ℂ)⁻¹ = ((((2 * π) ^ d)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, ← inner_toLp_eq_integral, re_inner_toLp_self,
    re_inner_toLp_self] at hre
  have hsq : ‖coherentTransformScaledMap d K Ψ‖ ^ 2 = ‖coherentTransformDenseMap d K Ψ‖ ^ 2 := by
    change ‖((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • (coherentTransform d K Ψ).toLp 2 volume‖ ^ 2 =
      ‖Ψ.toLp 2 volume‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg, mul_pow, hc_sq, hre]
  nlinarith [norm_nonneg (coherentTransformScaledMap d K Ψ),
    norm_nonneg (coherentTransformDenseMap d K Ψ)]

/-- The coherent-state (Gabor / FBI) transform extended by continuity from Schwartz space to a
`ℂ`-linear isometry `Lp K 2 volume →ₗᵢ[ℂ] Lp K 2 volume`, normalized by `(2π)^{-d/2}`. -/
def coherentTransformLp (d : ℕ) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] :
    Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗᵢ[ℂ]
      Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin (2 * d)))) :=
  (coherentTransformScaledMap d K).extendOfIsometry
    (denseRange_coherentTransformDenseMap d K) (norm_coherentTransformScaledMap d K)

/-- Action of `SchwartzMap.coherentTransformLp` on embedded Schwartz functions. -/
@[simp, grind =]
theorem coherentTransformLp_toLp {d : ℕ} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Ψ : 𝓢(EuclideanSpace ℝ (Fin d), K)) :
    coherentTransformLp d K (Ψ.toLp 2 volume) =
      ((Real.sqrt ((2 * π) ^ d))⁻¹ : ℝ) • (coherentTransform d K Ψ).toLp 2 volume :=
  LinearMap.extendOfIsometry_eq (coherentTransformScaledMap d K)
    (denseRange_coherentTransformDenseMap d K) (norm_coherentTransformScaledMap d K) Ψ

end CoherentTransformLp

/-! ### 6. Ground-state eigenvalues and concrete non-vacuity witnesses -/

section NonVacuity

/-- Every elementary ground-state tensor `smulVec (gaussianGroundState d) v` is an eigenvector of
`harmonicOscillatorPMap d K` with eigenvalue `1`. -/
theorem harmonicOscillatorPMap_smulVec_gaussianGroundState {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (v : K) :
    harmonicOscillatorPMap d K ⟨(smulVec (gaussianGroundState d) v).toLp 2 volume,
        toLp_mem_harmonicOscillatorPMap_domain _⟩ =
      (smulVec (gaussianGroundState d) v).toLp 2 volume := by
  have hgs : gaussianGroundState d = hermitePiSchwartz d 0 := by
    ext y; simp [gaussianGroundState_apply, hermitePiSchwartz_apply]
  rw [harmonicOscillatorPMap_apply, harmonicOscillatorSchwartzCLM_smulVec, hgs,
    harmonicOscillatorSchwartzCLM_hermitePiSchwartz]
  simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero, add_zero,
    Complex.ofReal_one, one_smul]

/-- Non-vacuity witness on the infinite-dimensional Hilbert space `ℓ²(ℕ)`: the elementary ground
state `(smulVec (gaussianGroundState d) (lp.single 2 0 (1 : ℂ))).toLp 2 volume` is a unit-norm
eigenvector of `harmonicOscillatorPMap d _` with eigenvalue `1`, the operator is essentially
self-adjoint, and `coherentTransformLp d _` preserves its norm `1`. -/
theorem exists_groundState_witness_harmonicOscillator_l2 (d : ℕ) :
    ∃ u : Lp (lp (fun _ : ℕ ↦ ℂ) 2) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∃ hu : u ∈ (harmonicOscillatorPMap d (lp (fun _ : ℕ ↦ ℂ) 2)).domain,
        u ≠ 0 ∧ ‖u‖ = 1 ∧ harmonicOscillatorPMap d (lp (fun _ : ℕ ↦ ℂ) 2) ⟨u, hu⟩ = u ∧
        (harmonicOscillatorPMap d (lp (fun _ : ℕ ↦ ℂ) 2)).IsEssentiallySelfAdjoint ∧
        ‖coherentTransformLp d (lp (fun _ : ℕ ↦ ℂ) 2) u‖ = 1 := by
  let K := lp (fun _ : ℕ ↦ ℂ) 2
  let v : K := lp.single 2 0 (1 : ℂ)
  let u : Lp K 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (smulVec (gaussianGroundState d) v).toLp 2 volume
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]; rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) 0 (1 : ℂ),
      norm_one]
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_toLp_smulVec, norm_toLp_gaussianGroundState, hv_norm, one_mul]
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  refine ⟨u, toLp_mem_harmonicOscillatorPMap_domain _, hu_ne, hu_norm,
    harmonicOscillatorPMap_smulVec_gaussianGroundState v,
    isEssentiallySelfAdjoint_harmonicOscillatorPMap d K, ?_⟩
  rw [LinearIsometry.norm_map, hu_norm]

end NonVacuity

end SchwartzMap

end
