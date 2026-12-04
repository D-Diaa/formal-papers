module

public import PaperLib.Analysis.MicrolocalRadialPropagation.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Tactic.Positivity

/-!
# Infinite-Dimensional Fourier--Bessel Boundary Realizations

This module constructs infinite-dimensional Japanese-bracket Fourier--Bessel realizations of
`Microlocal.MelroseBCalculus` and `Microlocal.SemiclassicalBCalculus` over the compact interval
with boundary $X = [-1, 1]$ (`Set.Icc (-1 : ℝ) 1`, $\rho(x) = 1 - x^2$, $\partial X = \{-1, 1\}$),
together with positive and negative separation witnesses for regularity and compactness pillars:

- `Microlocal.fourierLatticeBCalculus` and `Microlocal.fourierSmoothBCalculus`:
  infinite-dimensional realizations on trigonometric polynomials `ℤ →₀ ℂ` with Hilbert boundary
  trace space `EuclideanSpace ℂ (Fin 2)` equipped with `LinearMap.adjoint`, proving the strict
  order filtration $D_\theta \in \Psi_{\mathrm{b}}^1 \setminus \Psi_{\mathrm{b}}^0$, microlocal
  $\mathrm{b}$-elliptic regularity, nontrivial Sobolev membership and non-membership witnesses, and
  explicit $(\ell = 0, \ell' = -1, \varepsilon = 1 / 8)$ failure of Rellich precompactness on the
  non-compact frequency lattice `ℤ`
  (`Microlocal.exists_orders_no_finite_rellich_net_fourierLattice`,
  `Microlocal.not_melroseRellichCompactness_fourierLattice`).
- `Microlocal.semiclassicalFourierBCalculus` and `Microlocal.invQuadDecayFamily`: semiclassical
  Fourier--Bessel realization on $(0, 1)$ exhibiting $h D_\theta \in \Psi_{\mathrm{b}, h}^1
  \setminus \Psi_{\mathrm{b}, h}^0$, $D_\theta \notin \Psi_{\mathrm{b}, h}^1$, and explicit failure
  of $O(h^K)$ semiclassical ellipticity for the $(1 + k^2)^{-1}$ multiplier family
  (`Microlocal.not_exists_global_elliptic_bound_invQuadDecayFamily`,
  `Microlocal.not_semiclassicalEllipticRegularity_fourier`).

## Main declarations

- `LinearMap.bijective_adjoint_iff`: bijectivity invariance of `LinearMap.adjoint` on
  finite-dimensional inner product spaces over an `RCLike` field.
- `Microlocal.fourierMulOp`, `Microlocal.tangentialDerivOp`, `Microlocal.IsDiagFourierOp`,
  `Microlocal.isDiagFourierOp_tangentialDerivOp`, `Microlocal.exists_nontrivial_isDiagFourierOp`,
  `Microlocal.exists_not_isDiagFourierOp`, `Microlocal.euclidDiagOp`,
  `Microlocal.euclidDiagOp_adjoint`, `Microlocal.fourierLatticeBCalculus`,
  `Microlocal.fourierSmoothBCalculus`: infinite-dimensional Japanese-bracket Fourier--Bessel
  calculi, tangential derivative operators on `ℤ →₀ ℂ`, and diagonal Hilbert boundary operators.
- `Microlocal.tangentialDerivOp_mem_psiBOp_one`, `Microlocal.tangentialDerivOp_notMem_psiBOp_zero`,
  `Microlocal.instMelroseEllipticRegularityFourierLattice`,
  `Microlocal.exists_orders_no_finite_rellich_net_fourierLattice`,
  `Microlocal.not_melroseRellichCompactness_fourierLattice`: order filtration, microlocal elliptic
  regularity, and explicit failure of Rellich precompactness on `ℤ`.
- `Microlocal.semiclassicalFourierBCalculus`, `Microlocal.semiclassicalDerivFamily`,
  `Microlocal.unscaledDerivFamily`, `Microlocal.invQuadDecayFamily`,
  `Microlocal.not_exists_global_elliptic_bound_invQuadDecayFamily`,
  `Microlocal.not_semiclassicalEllipticRegularity_fourier`: semiclassical Fourier--Bessel calculus,
  derivative scaling, and explicit $(1 + k^2)^{-1}$ high-frequency ellipticity obstruction.
-/

@[expose] public section

namespace LinearMap

/-- The Hilbert adjoint of a linear endomorphism on a finite-dimensional inner product space is
bijective if and only if the endomorphism is bijective. -/
theorem bijective_adjoint_iff {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (B : E →ₗ[𝕜] E) :
    Function.Bijective B.adjoint ↔ Function.Bijective B := by
  rw [Function.Bijective, Function.Bijective,
    ← ker_eq_bot, ← range_eq_top, ← ker_eq_bot, ← range_eq_top,
    ← orthogonal_range, ← orthogonal_ker,
    Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_eq_top_iff, and_comm]

end LinearMap

namespace Microlocal

/-! ### Internal Weighted-Sum Helpers -/

private lemma finsuppWeightedSum_add_le (w : ℤ → ℝ) (hw : ∀ k : ℤ, 0 ≤ w k) (u v : ℤ →₀ ℂ) :
    (u + v).sum (fun k c ↦ w k * ‖c‖) ≤
      u.sum (fun k c ↦ w k * ‖c‖) + v.sum (fun k c ↦ w k * ‖c‖) := by
  classical
  let S : Finset ℤ := u.support ∪ v.support
  have hu : u.sum (fun k c ↦ w k * ‖c‖) = ∑ k ∈ S, w k * ‖u k‖ :=
    Finsupp.sum_of_support_subset u Finset.subset_union_left _ fun _ _ ↦ by simp
  have hv : v.sum (fun k c ↦ w k * ‖c‖) = ∑ k ∈ S, w k * ‖v k‖ :=
    Finsupp.sum_of_support_subset v Finset.subset_union_right _ fun _ _ ↦ by simp
  have huv : (u + v).sum (fun k c ↦ w k * ‖c‖) = ∑ k ∈ S, w k * ‖(u + v) k‖ :=
    Finsupp.sum_of_support_subset (u + v) Finsupp.support_add _ fun _ _ ↦ by simp
  rw [hu, hv, huv, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_add, Finsupp.add_apply]
  exact mul_le_mul_of_nonneg_left (norm_add_le (u k) (v k)) (hw k)

private lemma finsuppWeightedSum_smul (w : ℤ → ℝ) (a : ℂ) (u : ℤ →₀ ℂ) :
    (a • u).sum (fun k c ↦ w k * ‖c‖) = ‖a‖ * u.sum (fun k c ↦ w k * ‖c‖) := by
  rw [Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun k _ ↦ ?_
  rw [norm_mul]
  ring

/-! ### Infinite-Dimensional Japanese-Bracket Fourier--Bessel Calculus -/

/-- Diagonal Fourier multiplier operator $(M_\mu u)(k) = \mu(k) u(k)$ on `ℤ →₀ ℂ`. -/
noncomputable def fourierMulOp (μ : ℤ → ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun k : ℤ ↦
    (Finsupp.lsingle k : ℂ →ₗ[ℂ] (ℤ →₀ ℂ)).comp (LinearMap.mulLeft ℂ (μ k))

/-- Pointwise evaluation of the diagonal Fourier multiplier `fourierMulOp μ`. -/
@[simp, grind =] lemma fourierMulOp_apply (μ : ℤ → ℂ) (u : ℤ →₀ ℂ) (k : ℤ) :
    fourierMulOp μ u k = μ k * u k := by
  induction u using Finsupp.induction_linear with
  | zero => simp [fourierMulOp]
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single j c =>
    simp only [fourierMulOp, Finsupp.lsum_single, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, Finsupp.lsingle_apply, Finsupp.single_apply]
    split_ifs with hjk
    · subst hjk; rfl
    · simp

/-- Definitional formula for `fourierMulOp μ` as a `Finsupp.lsum` of single-mode scalings. -/
lemma fourierMulOp_def (μ : ℤ → ℂ) :
    fourierMulOp μ = Finsupp.lsum ℂ fun k : ℤ ↦
      (Finsupp.lsingle k : ℂ →ₗ[ℂ] (ℤ →₀ ℂ)).comp (LinearMap.mulLeft ℂ (μ k)) := rfl

/-- First-order tangential differentiation operator $(D_\theta u)(k) = k \cdot u(k)$ on
`ℤ →₀ ℂ`. -/
noncomputable def tangentialDerivOp : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  fourierMulOp fun k : ℤ ↦ (k : ℂ)

/-- Pointwise evaluation of the tangential differentiation operator `tangentialDerivOp`. -/
@[simp, grind =] lemma tangentialDerivOp_apply (u : ℤ →₀ ℂ) (k : ℤ) :
    tangentialDerivOp u k = (k : ℂ) * u k := fourierMulOp_apply _ u k

/-- Definitional formula for `tangentialDerivOp` as the Fourier multiplier by `k ↦ (k : ℂ)`. -/
lemma tangentialDerivOp_def : tangentialDerivOp = fourierMulOp fun k : ℤ ↦ (k : ℂ) := rfl

/-- Predicate characterizing diagonal Fourier endomorphisms on `ℤ →₀ ℂ`. -/
def IsDiagFourierOp (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) : Prop :=
  ∀ k j : ℤ, k ≠ j → A (Finsupp.single k 1) j = 0

/-- Characterization of `IsDiagFourierOp A` by vanishing off-diagonal matrix entries on standard
basis vectors `Finsupp.single k 1`. -/
@[grind =] lemma isDiagFourierOp_iff (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) :
    IsDiagFourierOp A ↔ ∀ k j : ℤ, k ≠ j → A (Finsupp.single k 1) j = 0 := Iff.rfl

/-- Diagonal eigenvalue evaluation $(A u)(k) = A(e_k)(k) \cdot u(k)$ for `IsDiagFourierOp A`. -/
lemma IsDiagFourierOp.apply_eq {A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)} (hA : IsDiagFourierOp A)
    (u : ℤ →₀ ℂ) (k : ℤ) : A u k = A (Finsupp.single k 1) k * u k := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | single j c =>
    have hsc : Finsupp.single j c = c • Finsupp.single j (1 : ℂ) := by simp
    rw [hsc, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm]
    · simp [hA j k hjk, hjk]

private lemma isDiagFourierOp_fourierMulOp (μ : ℤ → ℂ) : IsDiagFourierOp (fourierMulOp μ) := by
  intro k j hkj; simp [fourierMulOp_apply, hkj]

/-- Positive witness: `tangentialDerivOp` is a diagonal Fourier endomorphism on `ℤ →₀ ℂ`. -/
theorem isDiagFourierOp_tangentialDerivOp : IsDiagFourierOp tangentialDerivOp :=
  isDiagFourierOp_fourierMulOp _

/-- Nontrivial positive witness for `IsDiagFourierOp` on `ℤ →₀ ℂ`. -/
theorem exists_nontrivial_isDiagFourierOp :
    ∃ (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (_ : A ≠ 0), IsDiagFourierOp A := by
  refine ⟨tangentialDerivOp, fun h0 ↦ ?_, isDiagFourierOp_tangentialDerivOp⟩
  have h1 := congr_arg (fun f : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) ↦ f (Finsupp.single 1 1) 1) h0
  simp at h1

/-- Negative witness: the unit shift operator on `ℤ →₀ ℂ` does not satisfy `IsDiagFourierOp`. -/
theorem exists_not_isDiagFourierOp :
    ∃ A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ), ¬ IsDiagFourierOp A := by
  refine ⟨Finsupp.lmapDomain ℂ ℂ (fun k : ℤ ↦ k + 1), fun hdiag ↦ ?_⟩
  have h01 := hdiag 0 1 (by decide)
  simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h01

private lemma IsDiagFourierOp.comm_eq_zero {A B : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)}
    (hA : IsDiagFourierOp A) (hB : IsDiagFourierOp B) : A.comp B - B.comp A = 0 := by
  refine LinearMap.ext fun u ↦ Finsupp.ext fun j ↦ ?_
  rw [LinearMap.sub_apply, Finsupp.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
    hA.apply_eq (B u) j, hB.apply_eq u j, hB.apply_eq (A u) j, hA.apply_eq u j]
  ring

private lemma IsDiagFourierOp.weightedSum_op_le {A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)}
    (hA : IsDiagFourierOp A) {w₁ w₂ : ℤ → ℝ} {C : ℝ}
    (hb : ∀ k : ℤ, w₁ k * ‖A (Finsupp.single k 1) k‖ ≤ C * w₂ k) (u : ℤ →₀ ℂ) :
    (A u).sum (fun k c ↦ w₁ k * ‖c‖) ≤ C * u.sum (fun k c ↦ w₂ k * ‖c‖) := by
  have hsupp : (A u).support ⊆ u.support := fun k hk ↦ by
    rw [Finsupp.mem_support_iff] at hk ⊢; rw [hA.apply_eq] at hk; exact right_ne_zero_of_mul hk
  have hAu : (A u).sum (fun k c ↦ w₁ k * ‖c‖) = ∑ k ∈ u.support, w₁ k * ‖A u k‖ :=
    Finsupp.sum_of_support_subset (A u) hsupp _ fun _ _ ↦ by simp
  rw [hAu, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [hA.apply_eq, norm_mul, ← mul_assoc]
  calc (w₁ k * ‖A (Finsupp.single k 1) k‖) * ‖u k‖
      ≤ (C * w₂ k) * ‖u k‖ := mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
    _ = C * (w₂ k * ‖u k‖) := mul_assoc _ _ _

/-- Conjugate-linear diagonal formal adjoint on $\mathrm{End}_{\mathbb{C}}(\mathbb{Z} \to_0
\mathbb{C})$. -/
noncomputable def fourierDiagAdjoint :
    ((ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) →ₛₗ[starRingEnd ℂ] ((ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) where
  toFun A := fourierMulOp fun k ↦ starRingEnd ℂ (A (Finsupp.single k 1) k)
  map_add' A B := by ext k j; simp [fourierMulOp_apply, add_mul]
  map_smul' c A := by ext k j; simp [fourierMulOp_apply, mul_assoc]

/-- Pointwise evaluation of the diagonal formal adjoint `fourierDiagAdjoint A`. -/
@[simp, grind =] lemma fourierDiagAdjoint_apply (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) (u : ℤ →₀ ℂ)
    (k : ℤ) :
    fourierDiagAdjoint A u k = starRingEnd ℂ (A (Finsupp.single k 1) k) * u k :=
  fourierMulOp_apply _ u k

/-- Definitional formula for `fourierDiagAdjoint A` as the Fourier multiplier by conjugated
diagonal entries. -/
lemma fourierDiagAdjoint_def (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) :
    fourierDiagAdjoint A = fourierMulOp fun k ↦ starRingEnd ℂ (A (Finsupp.single k 1) k) := rfl

/-- Order-$m$ Japanese-bracket diagonal Fourier multiplier submodule on `ℤ →₀ ℂ`. -/
noncomputable def fourierPsiSubmodule (m : ℝ) :
    Submodule ℂ ((ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) where
  carrier := {A | IsDiagFourierOp A ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖A (Finsupp.single k 1) k‖ ≤ C * (1 + (k : ℝ) ^ 2) ^ (m / 2)}
  zero_mem' := ⟨fun _ _ _ ↦ rfl, 0, le_rfl, fun _ ↦ by simp⟩
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hdA, CA, hCA, hbA⟩; rcases hB with ⟨hdB, CB, hCB, hbB⟩
    refine ⟨fun k j hkj ↦ by simp [hdA k j hkj, hdB k j hkj], CA + CB, add_nonneg hCA hCB,
      fun k ↦ ?_⟩
    calc ‖(A + B) (Finsupp.single k 1) k‖
        ≤ ‖A (Finsupp.single k 1) k‖ + ‖B (Finsupp.single k 1) k‖ := norm_add_le _ _
      _ ≤ CA * (1 + (k : ℝ) ^ 2) ^ (m / 2) + CB * (1 + (k : ℝ) ^ 2) ^ (m / 2) :=
        add_le_add (hbA k) (hbB k)
      _ = (CA + CB) * (1 + (k : ℝ) ^ 2) ^ (m / 2) := by ring
  smul_mem' c {A} hA := by
    rcases hA with ⟨hdA, CA, hCA, hbA⟩
    refine ⟨fun k j hkj ↦ by simp [hdA k j hkj], ‖c‖ * CA, mul_nonneg (norm_nonneg c) hCA,
      fun k ↦ ?_⟩
    calc ‖(c • A) (Finsupp.single k 1) k‖ = ‖c‖ * ‖A (Finsupp.single k 1) k‖ := by simp
      _ ≤ ‖c‖ * (CA * (1 + (k : ℝ) ^ 2) ^ (m / 2)) :=
        mul_le_mul_of_nonneg_left (hbA k) (norm_nonneg c)
      _ = (‖c‖ * CA) * (1 + (k : ℝ) ^ 2) ^ (m / 2) := by ring

/-- Membership characterization for `fourierPsiSubmodule m` via diagonality and a uniform
Japanese-bracket bound $(1 + k^2)^{m / 2}$. -/
@[grind =] lemma mem_fourierPsiSubmodule_iff (m : ℝ) (A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) :
    A ∈ fourierPsiSubmodule m ↔ IsDiagFourierOp A ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ,
        ‖A (Finsupp.single k 1) k‖ ≤ C * (1 + (k : ℝ) ^ 2) ^ (m / 2) := Iff.rfl

/-- Variable-order weighted Japanese-bracket $\mathbb{C}$-seminorm on `ℤ →₀ ℂ`. -/
noncomputable def fourierBSobolevSeminorm (s : ℤ → ℝ) (ℓ : ℝ) : Seminorm ℂ (ℤ →₀ ℂ) where
  toFun u := (2 : ℝ) ^ ℓ * u.sum fun k c ↦ (1 + (k : ℝ) ^ 2) ^ (s k / 2) * ‖c‖
  map_zero' := by simp
  add_le' u v := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (finsuppWeightedSum_add_le _ (fun _ ↦ by positivity) u v) (by positivity)
  neg' _ := by simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.coe_neg, Pi.neg_apply, norm_neg]
  smul' a u := by rw [finsuppWeightedSum_smul]; ring

/-- Evaluation formula for the weighted Japanese-bracket seminorm `fourierBSobolevSeminorm`. -/
@[simp, grind =] lemma fourierBSobolevSeminorm_apply (s : ℤ → ℝ) (ℓ : ℝ) (u : ℤ →₀ ℂ) :
    fourierBSobolevSeminorm s ℓ u =
      (2 : ℝ) ^ ℓ * u.sum fun k c ↦ (1 + (k : ℝ) ^ 2) ^ (s k / 2) * ‖c‖ := rfl

/-- Coercion formula for `fourierBSobolevSeminorm s ℓ` as a function on `ℤ →₀ ℂ`. -/
lemma fourierBSobolevSeminorm_def (s : ℤ → ℝ) (ℓ : ℝ) :
    ⇑(fourierBSobolevSeminorm s ℓ) =
      fun u ↦ (2 : ℝ) ^ ℓ * u.sum fun k c ↦ (1 + (k : ℝ) ^ 2) ^ (s k / 2) * ‖c‖ := rfl

/-- Diagonal multiplication operator on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def euclidDiagOp (c : Fin 2 → ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ c i * v.ofLp i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp [mul_left_comm]

/-- Coordinate evaluation of the diagonal operator `euclidDiagOp c` on
`EuclideanSpace ℂ (Fin 2)`. -/
@[simp, grind =] lemma euclidDiagOp_apply (c : Fin 2 → ℂ) (v : EuclideanSpace ℂ (Fin 2))
    (i : Fin 2) : (euclidDiagOp c v).ofLp i = c i * v.ofLp i := rfl

/-- Coercion formula for `euclidDiagOp c` as a function on `EuclideanSpace ℂ (Fin 2)`. -/
lemma euclidDiagOp_def (c : Fin 2 → ℂ) :
    ⇑(euclidDiagOp c) = fun v ↦ WithLp.toLp 2 fun i ↦ c i * v.ofLp i := rfl

/-- The Hilbert adjoint of `euclidDiagOp c` on `EuclideanSpace ℂ (Fin 2)` is the diagonal operator
with complex-conjugated entries `fun i ↦ starRingEnd ℂ (c i)`. -/
@[simp, grind =] lemma euclidDiagOp_adjoint (c : Fin 2 → ℂ) :
    (euclidDiagOp c).adjoint = euclidDiagOp (fun i ↦ starRingEnd ℂ (c i)) := by
  refine ((LinearMap.eq_adjoint_iff (euclidDiagOp fun i ↦ starRingEnd ℂ (c i))
    (euclidDiagOp c)).mpr fun x y ↦ ?_).symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, euclidDiagOp_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_mul', RCLike.star_def, starRingEnd_self_apply, ← RCLike.star_def]; ring

/-- Infinite-dimensional Japanese-bracket Fourier--Bessel `MelroseBCalculus` over $X = [-1, 1]$
(`Set.Icc (-1 : ℝ) 1`) with boundary defining function $\rho(x) = 1 - x^2$, phase lattice `ℤ`,
trigonometric polynomials `ℤ →₀ ℂ`, and Hilbert boundary trace space `EuclideanSpace ℂ (Fin 2)`
equipped with `LinearMap.adjoint`. -/
@[simps]
noncomputable def fourierLatticeBCalculus :
    MelroseBCalculus (Set.Icc (-1 : ℝ) 1) ℤ (ℤ →₀ ℂ) (EuclideanSpace ℂ (Fin 2)) where
  baseProj _ := ⟨-1, le_rfl, by norm_num⟩
  boundaryDefFun x := 1 - (x : ℝ) ^ 2
  psiBOp := fourierPsiSubmodule
  formalAdjoint := fourierDiagAdjoint
  scalarSymbolOps := fourierPsiSubmodule
  principalSymbol m A k := (((1 + (k : ℝ) ^ 2) ^ (-m / 2) : ℝ) : ℂ) * A (Finsupp.single k 1) k
  bPoissonBracket _ _ _ := 0
  operatorMicrosupport A := {k : ℤ | A (Finsupp.single k 1) k ≠ 0}
  normalOp A := euclidDiagOp fun i : Fin 2 ↦ A (Finsupp.single (i : ℤ) 1) (i : ℤ)
  mellinNormalOp A _ := euclidDiagOp fun i : Fin 2 ↦ A (Finsupp.single (i : ℤ) 1) (i : ℤ)
  bdryFormalAdjoint := LinearMap.adjoint.toLinearMap
  bSobolevNorm := fourierBSobolevSeminorm
  bWavefrontSet _ _ u := {k : ℤ | u k ≠ 0}
  boundaryDefFun_nonneg := fun ⟨_, ht1, ht2⟩ ↦ by dsimp only; nlinarith
  id_mem_psiBOp := ⟨fun _ _ hkj ↦ by simp [hkj], 1, zero_le_one, fun _ ↦ by simp⟩
  psiBOp_mono _ _ hmm' _ hA := by
    rcases hA with ⟨hd, C, hC, hb⟩
    refine ⟨hd, C, hC, fun k ↦ (hb k).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (k : ℝ)]) (by linarith)
  comp_mem_psiBOp m₁ m₂ A B hA hB := by
    rcases hA with ⟨hdA, CA, hCA, hbA⟩; rcases hB with ⟨hdB, CB, hCB, hbB⟩
    refine ⟨fun k j hkj ↦ by rw [LinearMap.comp_apply, hdA.apply_eq, hdB k j hkj, mul_zero],
      CA * CB, mul_nonneg hCA hCB, fun k ↦ ?_⟩
    rw [LinearMap.comp_apply, hdA.apply_eq, norm_mul]
    calc ‖A (Finsupp.single k 1) k‖ * ‖B (Finsupp.single k 1) k‖
        ≤ (CA * (1 + (k : ℝ) ^ 2) ^ (m₁ / 2)) * (CB * (1 + (k : ℝ) ^ 2) ^ (m₂ / 2)) :=
          mul_le_mul (hbA k) (hbB k) (norm_nonneg _) (by positivity)
      _ = (CA * CB) * ((1 + (k : ℝ) ^ 2) ^ (m₁ / 2) * (1 + (k : ℝ) ^ 2) ^ (m₂ / 2)) := by ring
      _ = (CA * CB) * (1 + (k : ℝ) ^ 2) ^ ((m₁ + m₂) / 2) := by
          rw [show (m₁ + m₂) / 2 = m₁ / 2 + m₂ / 2 by ring, Real.rpow_add (by positivity)]
  formalAdjoint_mem_psiBOp _ _ hA := by
    rcases hA with ⟨_, C, hC, hb⟩
    exact ⟨isDiagFourierOp_fourierMulOp _, C, hC,
      fun k ↦ by simpa [fourierDiagAdjoint_apply] using hb k⟩
  scalarSymbolOps_le_psiBOp _ := le_rfl
  principalSymbol_id _ := by simp
  principalSymbol_add _ _ _ _ _ _ := by simp [mul_add]
  principalSymbol_smul _ _ _ _ _ := by simp [mul_left_comm]
  principalSymbol_comp m₁ m₂ _ _ hA _ _ := by
    rw [LinearMap.comp_apply, hA.1.apply_eq, show -(m₁ + m₂) / 2 = -m₁ / 2 + (-m₂ / 2) by ring,
      Real.rpow_add (by positivity), Complex.ofReal_mul]
    ring
  principalSymbol_formalAdjoint _ _ _ _ := by simp [fourierDiagAdjoint_apply]
  comm_mem_psiBOp m₁ m₂ _ _ hA hB := by
    rw [hA.1.comm_eq_zero hB.1]; exact (fourierPsiSubmodule (m₁ + m₂ - 1)).zero_mem
  principalSymbol_comm _ _ _ _ hA hB _ := by rw [hA.1.comm_eq_zero hB.1]; simp
  operatorMicrosupport_comp_subset _ _ A B hA _ k hk := by
    change (A.comp B) (Finsupp.single k 1) k ≠ 0 at hk
    rw [LinearMap.comp_apply, hA.1.apply_eq] at hk
    exact ⟨left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩
  normalOp_id := LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by
    rw [euclidDiagOp_apply, LinearMap.id_apply, LinearMap.id_apply, Finsupp.single_eq_same, one_mul]
  normalOp_mul _ _ _ _ hA _ := LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by
    rw [euclidDiagOp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      euclidDiagOp_apply, euclidDiagOp_apply, hA.1.apply_eq, mul_assoc]
  mellinNormalOp_id _ := LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by
    rw [euclidDiagOp_apply, LinearMap.id_apply, LinearMap.id_apply, Finsupp.single_eq_same, one_mul]
  mellinNormalOp_mul _ _ _ _ hA _ _ := LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by
    rw [euclidDiagOp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      euclidDiagOp_apply, euclidDiagOp_apply, hA.1.apply_eq, mul_assoc]
  mellinNormalOp_formalAdjoint _ _ _ _ := by
    simp only [LinearEquiv.coe_coe, euclidDiagOp_adjoint]
    refine LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ ?_
    rw [euclidDiagOp_apply, euclidDiagOp_apply, fourierDiagAdjoint_apply, Finsupp.single_eq_same,
      mul_one]
  bijective_bdryFormalAdjoint_iff B := LinearMap.bijective_adjoint_iff B
  bSobolevNorm_mono s₁ s₂ ℓ₁ ℓ₂ hs hℓ u := by
    rw [fourierBSobolevSeminorm_apply, fourierBSobolevSeminorm_apply, Finsupp.sum, Finsupp.sum]
    have h2 : (2 : ℝ) ^ ℓ₁ ≤ (2 : ℝ) ^ ℓ₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ
    have hsum : ∑ k ∈ u.support, (1 + (k : ℝ) ^ 2) ^ (s₁ k / 2) * ‖u k‖ ≤
        ∑ k ∈ u.support, (1 + (k : ℝ) ^ 2) ^ (s₂ k / 2) * ‖u k‖ :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (k : ℝ)]) (by linarith [hs k]))
        (norm_nonneg _)
    exact mul_le_mul h2 hsum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  bSobolevNorm_op_le m A hA s _ := by
    rcases hA with ⟨hdA, C, hC, hbA⟩
    refine ⟨C, hC, fun u ↦ ?_⟩
    rw [fourierBSobolevSeminorm_apply, fourierBSobolevSeminorm_apply, mul_left_comm C]
    refine mul_le_mul_of_nonneg_left
      (hdA.weightedSum_op_le (fun k ↦ ?_) u) (by positivity)
    calc (1 + (k : ℝ) ^ 2) ^ ((s k - m) / 2) * ‖A (Finsupp.single k 1) k‖
        ≤ (1 + (k : ℝ) ^ 2) ^ ((s k - m) / 2) * (C * (1 + (k : ℝ) ^ 2) ^ (m / 2)) :=
          mul_le_mul_of_nonneg_left (hbA k) (by positivity)
      _ = C * ((1 + (k : ℝ) ^ 2) ^ ((s k - m) / 2) * (1 + (k : ℝ) ^ 2) ^ (m / 2)) := by ring
      _ = C * (1 + (k : ℝ) ^ 2) ^ (s k / 2) := by
          rw [← Real.rpow_add (by positivity), show (s k - m) / 2 + m / 2 = s k / 2 by ring]
  bWavefrontSet_zero _ _ := by ext k; exact ⟨fun hk ↦ hk rfl, False.elim⟩
  mem_bWavefrontSet_mono := by intro _ _ _ _ _ _ _ _ hk; exact hk
  bWavefrontSet_op_subset _ A hA _ _ u k hk := by
    change A u k ≠ 0 at hk; rw [hA.1.apply_eq] at hk
    exact ⟨right_ne_zero_of_mul hk, left_ne_zero_of_mul hk⟩

/-- The boundary zero locus of `fourierLatticeBCalculus` on $X = [-1, 1]$ is $\{-1, 1\}$. -/
theorem mem_boundaryLocus_fourierLatticeBCalculus_iff (x : Set.Icc (-1 : ℝ) 1) :
    x ∈ fourierLatticeBCalculus.boundaryLocus ↔ (x : ℝ) = -1 ∨ (x : ℝ) = 1 := by
  rw [MelroseBCalculus.mem_boundaryLocus_iff, fourierLatticeBCalculus_boundaryDefFun]
  exact ⟨fun h ↦ (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (x : ℝ) ^ 2 = 1 ^ 2)).symm,
    by rintro (hx | hx) <;> rw [hx] <;> norm_num⟩

/-- Upper order inclusion: `tangentialDerivOp` belongs to $\Psi_{\mathrm{b}}^1$ in
`fourierLatticeBCalculus`. -/
theorem tangentialDerivOp_mem_psiBOp_one :
    tangentialDerivOp ∈ fourierLatticeBCalculus.psiBOp 1 := by
  rw [fourierLatticeBCalculus_psiBOp, mem_fourierPsiSubmodule_iff]
  refine ⟨isDiagFourierOp_fourierMulOp _, 1, zero_le_one, fun k ↦ ?_⟩
  rw [tangentialDerivOp_apply, Finsupp.single_eq_same, mul_one, one_mul, Complex.norm_intCast,
    ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_sq_eq_abs (k : ℝ)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Lower order exclusion: `tangentialDerivOp` does not belong to $\Psi_{\mathrm{b}}^0$ in
`fourierLatticeBCalculus`. -/
theorem tangentialDerivOp_notMem_psiBOp_zero :
    tangentialDerivOp ∉ fourierLatticeBCalculus.psiBOp 0 := by
  rw [fourierLatticeBCalculus_psiBOp, mem_fourierPsiSubmodule_iff]
  rintro ⟨_, C, _, hb⟩
  let N : ℕ := Nat.ceil C + 1
  have hN := hb (N : ℤ)
  simp only [tangentialDerivOp_apply, Finsupp.single_eq_same, mul_one, zero_div, Real.rpow_zero,
    Int.cast_natCast, Complex.norm_natCast] at hN
  have hlt : C < (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil C]
  linarith

/-- Microlocal $\mathrm{b}$-elliptic regularity instance on `fourierLatticeBCalculus`. -/
instance instMelroseEllipticRegularityFourierLattice :
    MelroseMicrolocalEllipticRegularity fourierLatticeBCalculus where
  bWavefrontSet_inter_ellipticSet_subset m A hA _ _ u k hk := by
    rw [fourierLatticeBCalculus_psiBOp, mem_fourierPsiSubmodule_iff] at hA
    rcases hk with ⟨huk, hsym⟩
    rw [fourierLatticeBCalculus_bWavefrontSet, Set.mem_ofPred] at huk
    rw [MelroseBCalculus.mem_ellipticSet_iff, fourierLatticeBCalculus_principalSymbol] at hsym
    rw [fourierLatticeBCalculus_bWavefrontSet, Set.mem_ofPred, hA.1.apply_eq]
    exact mul_ne_zero (right_ne_zero_of_mul hsym) huk

/-- Smooth-wavefront variant of `fourierLatticeBCalculus` with empty wavefront set on `ℤ →₀ ℂ`. -/
@[simps]
noncomputable def fourierSmoothBCalculus :
    MelroseBCalculus (Set.Icc (-1 : ℝ) 1) ℤ (ℤ →₀ ℂ) (EuclideanSpace ℂ (Fin 2)) :=
  { fourierLatticeBCalculus with
    bWavefrontSet := fun _ _ _ ↦ ∅
    bWavefrontSet_zero := fun _ _ ↦ rfl
    mem_bWavefrontSet_mono := by intro _ _ _ _ _ _ _ _ hq; exact hq
    bWavefrontSet_op_subset := by intro _ _ _ _ _ _ _ hq; exact False.elim hq }

/-- Microlocal $\mathrm{b}$-elliptic regularity instance on `fourierSmoothBCalculus`. -/
instance instMelroseEllipticRegularityFourierSmooth :
    MelroseMicrolocalEllipticRegularity fourierSmoothBCalculus where
  bWavefrontSet_inter_ellipticSet_subset _ _ _ _ _ _ := Set.inter_subset_left

/-- Nontrivial positive witness for `MelroseBCalculus.MemBSobolev` on `ℤ →₀ ℂ`. -/
theorem exists_nontrivial_memBSobolev :
    ∃ (u : ℤ →₀ ℂ) (_ : u ≠ 0), fourierSmoothBCalculus.MemBSobolev (fun _ ↦ 1) 0 u := by
  refine ⟨Finsupp.single 0 1, Finsupp.single_ne_zero.mpr one_ne_zero, ?_⟩
  rw [MelroseBCalculus.memBSobolev_iff, fourierSmoothBCalculus_bWavefrontSet]

/-- Negative witness refuting `MelroseBCalculus.MemBSobolev` on `fourierLatticeBCalculus`. -/
theorem exists_not_memBSobolev :
    ∃ u : ℤ →₀ ℂ, ¬ fourierLatticeBCalculus.MemBSobolev (fun _ ↦ 1) 0 u := by
  refine ⟨Finsupp.single 0 1, ?_⟩
  rw [MelroseBCalculus.memBSobolev_iff, fourierLatticeBCalculus_bWavefrontSet,
    Set.eq_empty_iff_forall_notMem]
  exact fun h ↦ h 0 (by simp)

/-- Nontrivial positive witness for `MelroseBCalculus.MemConstBSobolev` on `ℤ →₀ ℂ`. -/
theorem exists_nontrivial_memConstBSobolev :
    ∃ (u : ℤ →₀ ℂ) (_ : u ≠ 0), fourierSmoothBCalculus.MemConstBSobolev 1 0 u := by
  refine ⟨Finsupp.single 0 1, Finsupp.single_ne_zero.mpr one_ne_zero, ?_⟩
  rw [MelroseBCalculus.memConstBSobolev_iff, MelroseBCalculus.constBWavefrontSet_def,
    fourierSmoothBCalculus_bWavefrontSet]

/-- Negative witness refuting `MelroseBCalculus.MemConstBSobolev` on `fourierLatticeBCalculus`. -/
theorem exists_not_memConstBSobolev :
    ∃ u : ℤ →₀ ℂ, ¬ fourierLatticeBCalculus.MemConstBSobolev 1 0 u := by
  refine ⟨Finsupp.single 0 1, ?_⟩
  rw [MelroseBCalculus.memConstBSobolev_iff, MelroseBCalculus.constBWavefrontSet_def,
    fourierLatticeBCalculus_bWavefrontSet, Set.eq_empty_iff_forall_notMem]
  exact fun h ↦ h 0 (by simp)

/-- Negative witness refuting `MelroseMicrolocalEllipticRegularity` when `bWavefrontSet` reads
only mode $0$. -/
theorem exists_not_melroseMicrolocalEllipticRegularity :
    ∃ M : MelroseBCalculus (Set.Icc (-1 : ℝ) 1) ℤ (ℤ →₀ ℂ) (EuclideanSpace ℂ (Fin 2)),
      ¬ MelroseMicrolocalEllipticRegularity M := by
  let Mbad : MelroseBCalculus (Set.Icc (-1 : ℝ) 1) ℤ (ℤ →₀ ℂ) (EuclideanSpace ℂ (Fin 2)) :=
    { fourierLatticeBCalculus with
      operatorMicrosupport := fun _ ↦ Set.univ
      operatorMicrosupport_comp_subset := by intro _ _ _ _ _ _ _ _; exact ⟨trivial, trivial⟩
      bWavefrontSet := fun _ _ u ↦ if u 0 = 0 then ∅ else Set.univ
      bWavefrontSet_zero := fun _ _ ↦ by simp
      mem_bWavefrontSet_mono := by intro _ _ _ _ _ _ _ _ hq; exact hq
      bWavefrontSet_op_subset := by
        intro m A hA _ _ u _ hk
        change A ∈ fourierPsiSubmodule m at hA
        split_ifs at hk with hAu0
        · exact False.elim hk
        · have hu0 : u 0 ≠ 0 := fun h0 ↦ hAu0 (by rw [hA.1.apply_eq, h0, mul_zero])
          simp [hu0] }
  refine ⟨Mbad, fun hEll ↦ ?_⟩
  let A : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := fourierMulOp fun k ↦ if k = 0 then 0 else 1
  have hA : A ∈ Mbad.psiBOp 0 := by
    change A ∈ fourierPsiSubmodule 0
    refine ⟨isDiagFourierOp_fourierMulOp _, 1, zero_le_one, fun k ↦ ?_⟩
    simp only [A, fourierMulOp_apply, Finsupp.single_eq_same, mul_one, zero_div, Real.rpow_zero]
    split_ifs <;> simp
  have hsub := @MelroseMicrolocalEllipticRegularity.bWavefrontSet_inter_ellipticSet_subset
    _ _ _ _ _ _ _ _ Mbad hEll 0 A hA (fun _ ↦ 0) 0 (Finsupp.single 0 1)
  have hmem1 : (1 : ℤ) ∈ Mbad.bWavefrontSet (fun _ ↦ 0) 0 (Finsupp.single 0 1) ∩
      Mbad.ellipticSet 0 A := by
    refine ⟨by change (1 : ℤ) ∈ (if (Finsupp.single 0 (1 : ℂ)) 0 = 0 then ∅ else _); simp, ?_⟩
    rw [MelroseBCalculus.mem_ellipticSet_iff]
    change (((1 + ((1 : ℤ) : ℝ) ^ 2) ^ (-(0 : ℝ) / 2) : ℝ) : ℂ) * A (Finsupp.single 1 1) 1 ≠ 0
    simp [A]
  have hout := hsub hmem1
  change (1 : ℤ) ∈ (if A (Finsupp.single 0 1) 0 = 0 then ∅ else Set.univ) at hout
  simp [A] at hout

/-- Explicit failure of weighted $\mathrm{b}$-Sobolev Rellich precompactness on the non-compact
lattice `ℤ`: there exist variable orders $s, s' : \mathbb{Z} \to \mathbb{R}$ with $s'(k) < s(k)$
for all $k \in \mathbb{Z}$ such that the $H_{\mathrm{b}}^{s, 0}$ unit ball admits no finite
$\tfrac{1}{8}$-net in $H_{\mathrm{b}}^{s', -1}$. -/
theorem exists_orders_no_finite_rellich_net_fourierLattice :
    ∃ s s' : ℤ → ℝ, (∀ k : ℤ, s' k < s k) ∧
      ¬ ∃ F : Finset (ℤ →₀ ℂ),
        ∀ u : ℤ →₀ ℂ, fourierLatticeBCalculus.bSobolevNorm s 0 u ≤ 1 →
          ∃ v ∈ F, fourierLatticeBCalculus.bSobolevNorm s' (-1) (u - v) < 1 / 8 := by
  let s : ℤ → ℝ := fun _ ↦ 0
  let s' : ℤ → ℝ := fun k ↦
    if k = 0 then -1 else (-2 * Real.log 2) / Real.log (1 + (k : ℝ) ^ 2)
  have hs : ∀ k : ℤ, s' k < s k := fun k ↦ by
    dsimp only [s, s']; split_ifs with hk
    · norm_num
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      exact div_neg_of_neg_of_pos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
        (Real.log_pos (by nlinarith [sq_abs (k : ℝ)] : 1 < 1 + (k : ℝ) ^ 2))
  refine ⟨s, s', hs, ?_⟩
  rintro ⟨F, hF⟩
  classical
  let S : Finset ℤ := F.biUnion Finsupp.support
  let N : ℕ := 1 + ∑ k ∈ S, k.natAbs
  have hN_notMem : (N : ℤ) ∉ S := fun hmem ↦ by
    have hle := Finset.single_le_sum (f := Int.natAbs) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  have hu_norm : fourierLatticeBCalculus.bSobolevNorm s 0 (Finsupp.single (N : ℤ) 1) ≤ 1 := by
    rw [fourierLatticeBCalculus_bSobolevNorm, fourierBSobolevSeminorm_apply]; simp [s]
  obtain ⟨v, hvF, hlt⟩ := hF (Finsupp.single (N : ℤ) 1) hu_norm
  have hvN : v (N : ℤ) = 0 := by
    by_contra hne
    exact hN_notMem (Finset.mem_biUnion.mpr ⟨v, hvF, Finsupp.mem_support_iff.mpr hne⟩)
  have hdiffN : (Finsupp.single (N : ℤ) (1 : ℂ) - v) (N : ℤ) = 1 := by simp [hvN]
  have hmem_supp : (N : ℤ) ∈ (Finsupp.single (N : ℤ) (1 : ℂ) - v).support :=
    Finsupp.mem_support_iff.mpr (hdiffN.symm ▸ one_ne_zero)
  have hrpow : (1 + ((N : ℤ) : ℝ) ^ 2) ^ (s' (N : ℤ) / 2) = (1 / 2 : ℝ) := by
    have hN_ne : N ≠ 0 := by omega
    have h1lt : 1 < 1 + ((N : ℤ) : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      push_cast; nlinarith
    have hlog_ne : Real.log (1 + ((N : ℤ) : ℝ) ^ 2) ≠ 0 := (Real.log_pos h1lt).ne'
    have hs'_N : s' (N : ℤ) = (-2 * Real.log 2) / Real.log (1 + ((N : ℤ) : ℝ) ^ 2) := by
      simp [s', hN_ne]
    rw [hs'_N, Real.rpow_def_of_pos (by linarith : 0 < 1 + ((N : ℤ) : ℝ) ^ 2)]
    have hexp : Real.log (1 + ((N : ℤ) : ℝ) ^ 2) *
        ((-2 * Real.log 2 / Real.log (1 + ((N : ℤ) : ℝ) ^ 2)) / 2) = -Real.log 2 := by
      field_simp [hlog_ne]
    rw [hexp, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  have hge : (1 / 4 : ℝ) ≤
      fourierLatticeBCalculus.bSobolevNorm s' (-1) (Finsupp.single (N : ℤ) 1 - v) := by
    rw [fourierLatticeBCalculus_bSobolevNorm, fourierBSobolevSeminorm_apply, Finsupp.sum]
    have hsingle := Finset.single_le_sum
      (f := fun k : ℤ ↦
        (1 + (k : ℝ) ^ 2) ^ (s' k / 2) * ‖(Finsupp.single (N : ℤ) (1 : ℂ) - v) k‖)
      (fun _ _ ↦ by positivity) hmem_supp
    rw [hrpow, hdiffN, norm_one, mul_one] at hsingle
    have hpow2 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left hsingle (show 0 ≤ (2 : ℝ) ^ (-1 : ℝ) by positivity)]
  linarith

/-- Failure of `MelroseRellichCompactness` on the non-compact frequency lattice `ℤ`. -/
theorem not_melroseRellichCompactness_fourierLattice :
    ¬ MelroseRellichCompactness fourierLatticeBCalculus := by
  intro hR
  obtain ⟨s, s', hs, hnoNet⟩ := exists_orders_no_finite_rellich_net_fourierLattice
  exact hnoNet (@MelroseRellichCompactness.bSobolevNorm_rellich
    _ _ _ _ _ _ _ _ fourierLatticeBCalculus hR s s' 0 (-1) (1 / 8) hs (by norm_num) (by norm_num))


/-! ### Semiclassical Fourier--Bessel Realization -/

/-- Semiclassical Japanese-bracket variable-order $\mathbb{C}$-seminorm on `ℤ →₀ ℂ`. -/
noncomputable def scFourierSeminorm (h : ℝ) (s : ℤ → ℝ) : Seminorm ℂ (ℤ →₀ ℂ) where
  toFun u := u.sum fun k c ↦ (1 + (h * (k : ℝ)) ^ 2) ^ (s k / 2) * ‖c‖
  map_zero' := by simp
  add_le' u v := by exact finsuppWeightedSum_add_le _ (fun _ ↦ by positivity) u v
  neg' _ := by simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.coe_neg, Pi.neg_apply, norm_neg]
  smul' a u := by exact finsuppWeightedSum_smul _ a u

/-- Evaluation formula for the semiclassical Japanese-bracket seminorm `scFourierSeminorm`. -/
@[simp, grind =] lemma scFourierSeminorm_apply (h : ℝ) (s : ℤ → ℝ) (u : ℤ →₀ ℂ) :
    scFourierSeminorm h s u = u.sum fun k c ↦ (1 + (h * (k : ℝ)) ^ 2) ^ (s k / 2) * ‖c‖ := rfl

/-- Coercion formula for `scFourierSeminorm h s` as a function on `ℤ →₀ ℂ`. -/
lemma scFourierSeminorm_def (h : ℝ) (s : ℤ → ℝ) :
    ⇑(scFourierSeminorm h s) = fun u ↦ u.sum fun k c ↦ (1 + (h * (k : ℝ)) ^ 2) ^ (s k / 2) * ‖c‖ :=
  rfl

/-- Semiclassical order-$m$ Japanese-bracket Fourier multiplier-family submodule on `ℤ →₀ ℂ`. -/
noncomputable def scFourierPsiSubmodule (m : ℝ) :
    Submodule ℂ (ℝ → ((ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))) where
  carrier := {A | (∀ h : ℝ, IsDiagFourierOp (A h)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ,
      ‖A h (Finsupp.single k 1) k‖ ≤ C * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2)}
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, 0, le_rfl, fun _ _ _ ↦ by simp⟩
  add_mem' {A B} hA hB := by
    rcases hA with ⟨hdA, CA, hCA, hbA⟩; rcases hB with ⟨hdB, CB, hCB, hbB⟩
    refine ⟨fun h k j hkj ↦ by simp [hdA h k j hkj, hdB h k j hkj], CA + CB, add_nonneg hCA hCB,
      fun h hh k ↦ ?_⟩
    calc ‖(A + B) h (Finsupp.single k 1) k‖
        ≤ ‖A h (Finsupp.single k 1) k‖ + ‖B h (Finsupp.single k 1) k‖ := norm_add_le _ _
      _ ≤ CA * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2) +
            CB * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2) := add_le_add (hbA h hh k) (hbB h hh k)
      _ = (CA + CB) * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2) := by ring
  smul_mem' c {A} hA := by
    rcases hA with ⟨hdA, CA, hCA, hbA⟩
    refine ⟨fun h k j hkj ↦ by simp [hdA h k j hkj], ‖c‖ * CA, mul_nonneg (norm_nonneg c) hCA,
      fun h hh k ↦ ?_⟩
    calc ‖(c • A) h (Finsupp.single k 1) k‖ = ‖c‖ * ‖A h (Finsupp.single k 1) k‖ := by simp
      _ ≤ ‖c‖ * (CA * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2)) :=
        mul_le_mul_of_nonneg_left (hbA h hh k) (norm_nonneg c)
      _ = (‖c‖ * CA) * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2) := by ring

/-- Membership characterization for `scFourierPsiSubmodule m` via pointwise diagonality and a
uniform semiclassical Japanese-bracket bound $(1 + (h k)^2)^{m / 2}$ on $(0, 1)$. -/
@[grind =] lemma mem_scFourierPsiSubmodule_iff (m : ℝ)
    (A : ℝ → ((ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))) :
    A ∈ scFourierPsiSubmodule m ↔ (∀ h : ℝ, IsDiagFourierOp (A h)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℤ,
        ‖A h (Finsupp.single k 1) k‖ ≤ C * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2) := Iff.rfl

/-- Semiclassical tangential derivative family $((h D_\theta)_h u)(k) = (h k) u(k)$ on `ℤ →₀ ℂ`. -/
noncomputable def semiclassicalDerivFamily (h : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  fourierMulOp fun k : ℤ ↦ ((h * (k : ℝ)) : ℂ)

/-- Pointwise evaluation of the semiclassical tangential derivative family
`semiclassicalDerivFamily`. -/
@[simp, grind =] lemma semiclassicalDerivFamily_apply (h : ℝ) (u : ℤ →₀ ℂ) (k : ℤ) :
    semiclassicalDerivFamily h u k = ((h * (k : ℝ)) : ℂ) * u k := fourierMulOp_apply _ u k

/-- Definitional formula for `semiclassicalDerivFamily` as the $h$-scaled Fourier multiplier family
$k \mapsto h k$. -/
lemma semiclassicalDerivFamily_def :
    semiclassicalDerivFamily = fun h : ℝ ↦ fourierMulOp fun k : ℤ ↦ ((h * (k : ℝ)) : ℂ) := rfl

/-- Constant unscaled tangential derivative family $h \mapsto D_\theta$ on `ℤ →₀ ℂ`. -/
noncomputable def unscaledDerivFamily (_ : ℝ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) := tangentialDerivOp

/-- Pointwise evaluation of the constant unscaled derivative family `unscaledDerivFamily`. -/
@[simp, grind =] lemma unscaledDerivFamily_apply (h : ℝ) (u : ℤ →₀ ℂ) (k : ℤ) :
    unscaledDerivFamily h u k = (k : ℂ) * u k := tangentialDerivOp_apply u k

/-- Definitional formula for `unscaledDerivFamily` as the constant family
`fun _ ↦ tangentialDerivOp`. -/
lemma unscaledDerivFamily_def : unscaledDerivFamily = fun _ : ℝ ↦ tangentialDerivOp := rfl

/-- Infinite-dimensional semiclassical Japanese-bracket Fourier--Bessel `SemiclassicalBCalculus` on
$(0, 1)$ over $X = [-1, 1]$ (`Set.Icc (-1 : ℝ) 1`), phase lattice `ℤ`, and `ℤ →₀ ℂ`. -/
@[simps]
noncomputable def semiclassicalFourierBCalculus :
    SemiclassicalBCalculus (Set.Icc (-1 : ℝ) 1) ℤ (ℤ →₀ ℂ) where
  hMax := 1
  baseProj _ := ⟨-1, le_rfl, by norm_num⟩
  boundaryDefFun x := 1 - (x : ℝ) ^ 2
  psiBhOp := scFourierPsiSubmodule
  scalarSymbolOps := scFourierPsiSubmodule
  principalSymbol m A k :=
    (((1 + ((1 / 2 : ℝ) * (k : ℝ)) ^ 2) ^ (-m / 2) : ℝ) : ℂ) * A (1 / 2) (Finsupp.single k 1) k
  bPoissonBracket _ _ _ := 0
  operatorMicrosupport A := {k : ℤ | ∃ h ∈ Set.Ioo (0 : ℝ) 1, A h (Finsupp.single k 1) k ≠ 0}
  bSobolevNorm := scFourierSeminorm
  bWavefrontSet _ u := {k : ℤ | u k ≠ 0}
  hMax_pos := zero_lt_one
  boundaryDefFun_nonneg := fun ⟨_, ht1, ht2⟩ ↦ by dsimp only; nlinarith
  id_mem_psiBhOp := ⟨fun _ _ _ hkj ↦ by simp [hkj], 1, zero_le_one, fun _ _ _ ↦ by simp⟩
  psiBhOp_mono _ _ hmm' _ hA := by
    rcases hA with ⟨hd, C, hC, hb⟩
    refine ⟨hd, C, hC, fun h hh k ↦ (hb h hh k).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (h * (k : ℝ))]) (by linarith)
  comp_mem_psiBhOp m₁ m₂ A B hA hB := by
    rcases hA with ⟨hdA, CA, hCA, hbA⟩; rcases hB with ⟨hdB, CB, hCB, hbB⟩
    refine ⟨fun h k j hkj ↦ by rw [LinearMap.comp_apply, (hdA h).apply_eq, hdB h k j hkj, mul_zero],
      CA * CB, mul_nonneg hCA hCB, fun h hh k ↦ ?_⟩
    rw [LinearMap.comp_apply, (hdA h).apply_eq, norm_mul]
    calc ‖A h (Finsupp.single k 1) k‖ * ‖B h (Finsupp.single k 1) k‖
        ≤ (CA * (1 + (h * (k : ℝ)) ^ 2) ^ (m₁ / 2)) *
            (CB * (1 + (h * (k : ℝ)) ^ 2) ^ (m₂ / 2)) :=
          mul_le_mul (hbA h hh k) (hbB h hh k) (norm_nonneg _) (by positivity)
      _ = (CA * CB) * ((1 + (h * (k : ℝ)) ^ 2) ^ (m₁ / 2) *
            (1 + (h * (k : ℝ)) ^ 2) ^ (m₂ / 2)) := by ring
      _ = (CA * CB) * (1 + (h * (k : ℝ)) ^ 2) ^ ((m₁ + m₂) / 2) := by
          rw [show (m₁ + m₂) / 2 = m₁ / 2 + m₂ / 2 by ring, Real.rpow_add (by positivity)]
  scalarSymbolOps_le_psiBhOp _ := le_rfl
  principalSymbol_id _ := by simp
  principalSymbol_comp m₁ m₂ _ _ hA _ _ := by
    rw [LinearMap.comp_apply, (hA.1 (1 / 2)).apply_eq,
      show -(m₁ + m₂) / 2 = -m₁ / 2 + (-m₂ / 2) by ring, Real.rpow_add (by positivity),
      Complex.ofReal_mul]; ring
  scalar_commutator m₁ m₂ _ _ hA hB :=
    ⟨0, (scFourierPsiSubmodule (m₁ + m₂ - 1)).zero_mem,
      fun h _ ↦ by rw [(hA.1 h).comm_eq_zero (hB.1 h)]; simp, fun _ ↦ by simp⟩
  operatorMicrosupport_comp_subset _ _ _ _ hA _ _ hk := by
    rcases hk with ⟨h, hh, hne⟩; rw [LinearMap.comp_apply, (hA.1 h).apply_eq] at hne
    exact ⟨⟨h, hh, left_ne_zero_of_mul hne⟩, ⟨h, hh, right_ne_zero_of_mul hne⟩⟩
  bSobolevNorm_mono h _ s₁ s₂ hs u := by
    rw [scFourierSeminorm_apply, scFourierSeminorm_apply, Finsupp.sum, Finsupp.sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (h * (k : ℝ))])
        (by linarith [hs k]))
      (norm_nonneg _)
  bSobolevNorm_op_le m A hA s := by
    rcases hA with ⟨hdA, C, hC, hbA⟩
    refine ⟨C, hC, fun h hh u ↦ ?_⟩
    rw [scFourierSeminorm_apply, scFourierSeminorm_apply]
    refine (hdA h).weightedSum_op_le (fun k ↦ ?_) u
    calc (1 + (h * (k : ℝ)) ^ 2) ^ ((s k - m) / 2) * ‖A h (Finsupp.single k 1) k‖
        ≤ (1 + (h * (k : ℝ)) ^ 2) ^ ((s k - m) / 2) *
            (C * (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2)) :=
          mul_le_mul_of_nonneg_left (hbA h hh k) (by positivity)
      _ = C * ((1 + (h * (k : ℝ)) ^ 2) ^ ((s k - m) / 2) *
            (1 + (h * (k : ℝ)) ^ 2) ^ (m / 2)) := by ring
      _ = C * (1 + (h * (k : ℝ)) ^ 2) ^ (s k / 2) := by
          rw [← Real.rpow_add (by positivity), show (s k - m) / 2 + m / 2 = s k / 2 by ring]
  bWavefrontSet_zero _ := by ext k; exact ⟨fun hk ↦ hk rfl, False.elim⟩
  mem_bWavefrontSet_mono := by intro _ _ _ _ _ hk; exact hk
  bWavefrontSet_op_subset _ A hA h hh _ u k hk := by
    change A h u k ≠ 0 at hk; rw [(hA.1 h).apply_eq] at hk
    exact ⟨right_ne_zero_of_mul hk, ⟨h, hh, left_ne_zero_of_mul hk⟩⟩

/-- Semiclassical order inclusion: `semiclassicalDerivFamily` belongs to $\Psi_{\mathrm{b}, h}^1$ in
`semiclassicalFourierBCalculus`. -/
theorem semiclassicalDerivFamily_mem_psiBhOp_one :
    semiclassicalDerivFamily ∈ semiclassicalFourierBCalculus.psiBhOp 1 := by
  rw [semiclassicalFourierBCalculus_psiBhOp, mem_scFourierPsiSubmodule_iff]
  refine ⟨fun _ ↦ isDiagFourierOp_fourierMulOp _, 1, zero_le_one, fun h _ k ↦ ?_⟩
  rw [semiclassicalDerivFamily_apply, Finsupp.single_eq_same, mul_one, one_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul,
    ← Real.sqrt_eq_rpow]
  exact (Real.sqrt_sq_eq_abs (h * (k : ℝ))).symm.trans_le (Real.sqrt_le_sqrt (by linarith))

/-- Semiclassical order exclusion: `semiclassicalDerivFamily` does not belong to
$\Psi_{\mathrm{b}, h}^0$ in `semiclassicalFourierBCalculus`. -/
theorem semiclassicalDerivFamily_notMem_psiBhOp_zero :
    semiclassicalDerivFamily ∉ semiclassicalFourierBCalculus.psiBhOp 0 := by
  rw [semiclassicalFourierBCalculus_psiBhOp, mem_scFourierPsiSubmodule_iff]
  rintro ⟨_, C, _, hb⟩
  let N : ℕ := Nat.ceil (2 * C) + 1
  have hN := hb (1 / 2) ⟨by norm_num, by norm_num⟩ (N : ℤ)
  simp only [semiclassicalDerivFamily_apply, Finsupp.single_eq_same, mul_one, zero_div,
    Real.rpow_zero, Int.cast_natCast] at hN
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.norm_of_nonneg (Nat.cast_nonneg N)] at hN
  have hlt : 2 * C < (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil (2 * C)]
  linarith

/-- Semiclassical scaling exclusion: `unscaledDerivFamily` ($h \mapsto D_\theta$) does not belong
to $\Psi_{\mathrm{b}, h}^1$ in `semiclassicalFourierBCalculus`. -/
theorem unscaledDerivFamily_notMem_psiBhOp_one :
    unscaledDerivFamily ∉ semiclassicalFourierBCalculus.psiBhOp 1 := by
  rw [semiclassicalFourierBCalculus_psiBhOp, mem_scFourierPsiSubmodule_iff]
  rintro ⟨_, C, hC, hb⟩
  let N : ℕ := Nat.ceil (2 * C) + 2
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith [Nat.zero_le (Nat.ceil (2 * C))]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hbound := hb (N : ℝ)⁻¹ ⟨inv_pos.mpr hN_pos, inv_lt_one_of_one_lt₀ (by linarith)⟩ (N : ℤ)
  simp only [unscaledDerivFamily_apply, Finsupp.single_eq_same, mul_one, Int.cast_natCast,
    Complex.norm_natCast, inv_mul_cancel₀ hN_pos.ne', one_pow, ← Real.sqrt_eq_rpow] at hbound
  have hsqrt : Real.sqrt (1 + 1) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hgt : 2 * C + 1 < (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil (2 * C)]
  nlinarith [mul_le_mul_of_nonneg_left hsqrt hC]

/-- Constant inverse-quadratic Fourier multiplier family
$G_h e_k = (1 + k^2)^{-1} e_k$ on `ℤ →₀ ℂ`. -/
noncomputable def invQuadDecayFamily : ℝ → ((ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ)) :=
  fun _ ↦ fourierMulOp fun k : ℤ ↦ (((1 + (k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)

/-- Pointwise evaluation of the inverse-quadratic multiplier family `invQuadDecayFamily`. -/
@[simp, grind =] lemma invQuadDecayFamily_apply (h : ℝ) (u : ℤ →₀ ℂ) (k : ℤ) :
    invQuadDecayFamily h u k = (((1 + (k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * u k :=
  fourierMulOp_apply _ u k

/-- Definitional formula for `invQuadDecayFamily` as the constant Fourier multiplier family
$k \mapsto (1 + k^2)^{-1}$. -/
lemma invQuadDecayFamily_def :
    invQuadDecayFamily =
      fun _ : ℝ ↦ fourierMulOp fun k : ℤ ↦ (((1 + (k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := rfl

/-- Order-$0$ membership $G_h \in \Psi_{\mathrm{b}, h}^0$ of `invQuadDecayFamily` in
`semiclassicalFourierBCalculus`. -/
theorem invQuadDecayFamily_mem_psiBhOp_zero :
    invQuadDecayFamily ∈ semiclassicalFourierBCalculus.psiBhOp 0 := by
  rw [semiclassicalFourierBCalculus_psiBhOp, mem_scFourierPsiSubmodule_iff]
  refine ⟨fun _ ↦ isDiagFourierOp_fourierMulOp _, 1, zero_le_one, fun _ _ k ↦ ?_⟩
  simp only [invQuadDecayFamily_apply, Finsupp.single_eq_same, mul_one, zero_div, Real.rpow_zero,
    Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + (k : ℝ) ^ 2)⁻¹)]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg (k : ℝ)])

/-- Pointwise order-$0$ ellipticity $\mathrm{ell}_{\mathrm{b}, h, 0}(G_h) = \mathbb{Z}$ of
`invQuadDecayFamily` in `semiclassicalFourierBCalculus`. -/
@[simp]
theorem ellipticSet_invQuadDecayFamily :
    semiclassicalFourierBCalculus.ellipticSet 0 invQuadDecayFamily = Set.univ := by
  ext k
  simp only [SemiclassicalBCalculus.mem_ellipticSet_iff,
    semiclassicalFourierBCalculus_principalSymbol, Set.mem_univ, iff_true,
    invQuadDecayFamily_apply, Finsupp.single_eq_same, mul_one, neg_zero, zero_div, Real.rpow_zero,
    Complex.ofReal_one, one_mul, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact (by positivity : (0 : ℝ) < 1 + (k : ℝ) ^ 2).ne'

/-- Explicit failure of the global $O(h)$ semiclassical elliptic a priori bound for the pointwise
non-zero multiplier family `invQuadDecayFamily` on `semiclassicalFourierBCalculus`. -/
theorem not_exists_global_elliptic_bound_invQuadDecayFamily :
    ¬ ∃ C : ℝ, 0 ≤ C ∧
      ∀ h ∈ Set.Ioo (0 : ℝ) semiclassicalFourierBCalculus.hMax, ∀ u : ℤ →₀ ℂ,
        semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ 0) u ≤
          C * semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ 0) (invQuadDecayFamily h u) +
          C * h ^ 1 * semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ -(0 : ℝ)) u := by
  rintro ⟨C, hC, hbound⟩
  let h : ℝ := (2 * (C + 1))⁻¹
  have hh : h ∈ Set.Ioo (0 : ℝ) semiclassicalFourierBCalculus.hMax := by
    rw [semiclassicalFourierBCalculus_hMax]
    exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  let N : ℕ := Nat.ceil (2 * C) + 1
  have htest := hbound h hh (Finsupp.single (N : ℤ) 1)
  have hCh : C * h ^ 1 ≤ 1 / 2 := by
    dsimp only [h]; rw [pow_one, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  have hlhs : semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ 0)
      (Finsupp.single (N : ℤ) 1) = 1 := by
    rw [semiclassicalFourierBCalculus_bSobolevNorm, scFourierSeminorm_apply]; simp
  have hlow : semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ -(0 : ℝ))
      (Finsupp.single (N : ℤ) 1) = 1 := by
    rw [semiclassicalFourierBCalculus_bSobolevNorm, scFourierSeminorm_apply]; simp
  have hGu : semiclassicalFourierBCalculus.bSobolevNorm h (fun _ ↦ 0)
      (invQuadDecayFamily h (Finsupp.single (N : ℤ) 1)) = (1 + ((N : ℤ) : ℝ) ^ 2)⁻¹ := by
    rw [semiclassicalFourierBCalculus_bSobolevNorm, scFourierSeminorm_apply]
    have hGeval : invQuadDecayFamily h (Finsupp.single (N : ℤ) 1) =
        Finsupp.single (N : ℤ) (((1 + ((N : ℤ) : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext k; simp only [invQuadDecayFamily_apply, Finsupp.single_apply]
      split_ifs with hk <;> [subst hk; skip] <;> simp
    rw [hGeval, Finsupp.sum_single_index (by simp)]
    simp only [zero_div, Real.rpow_zero, one_mul, Complex.norm_real]
    exact Real.norm_of_nonneg (by positivity)
  rw [hlhs, hlow, hGu, mul_one] at htest
  have hN_gt : 2 * C < 1 + ((N : ℤ) : ℝ) ^ 2 := by
    have h1 : 2 * C + 1 ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil (2 * C)]
    push_cast; nlinarith
  have hCG : C * (1 + ((N : ℤ) : ℝ) ^ 2)⁻¹ < 1 / 2 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- Failure of `SemiclassicalEllipticRegularity` on `semiclassicalFourierBCalculus` due to
non-uniform high-frequency decay of `invQuadDecayFamily` on `ℤ`. -/
theorem not_semiclassicalEllipticRegularity_fourier :
    ¬ SemiclassicalEllipticRegularity semiclassicalFourierBCalculus := fun hEll ↦
  not_exists_global_elliptic_bound_invQuadDecayFamily
    (@SemiclassicalBCalculus.global_elliptic_bound _ _ _ _ _ semiclassicalFourierBCalculus hEll _
      invQuadDecayFamily_mem_psiBhOp_zero ellipticSet_invQuadDecayFamily (fun _ ↦ 0) 1 0)

/-- Negative witness refuting `SemiclassicalEllipticRegularity`. -/
theorem exists_not_semiclassicalEllipticRegularity :
    ∃ S : SemiclassicalBCalculus (Set.Icc (-1 : ℝ) 1) ℤ (ℤ →₀ ℂ),
      ¬ SemiclassicalEllipticRegularity S :=
  ⟨semiclassicalFourierBCalculus, not_semiclassicalEllipticRegularity_fourier⟩

end Microlocal
