module

public import PaperLib.Analysis.MicrolocalRadialPropagation.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import PaperLib.Analysis.MicrolocalRadialPropagation.FourierBessel
import Mathlib.Tactic.Positivity

/-!
# Compact Two-Mode Hilbert Boundary Realizations

This module constructs compact two-mode Hilbert boundary realizations of
`Microlocal.MelroseBCalculus` and `Microlocal.SemiclassicalBCalculus` on
`EuclideanSpace ℂ (Fin 2)` over the compact interval with boundary $X = [-1, 1]$
(`Set.Icc (-1 : ℝ) 1`, $\rho(x) = 1 - x^2$), together with positive and negative separation
witnesses for quantitative elliptic regularity, Rellich precompactness, and semiclassical Sobolev
membership:

- `Microlocal.hilbertTwoModeBCalculus`: compact two-mode Hilbert realization on
  `EuclideanSpace ℂ (Fin 2)` simultaneously inhabiting `MelroseMicrolocalEllipticRegularity`,
  Heine--Borel `MelroseRellichCompactness`, and `QuantitativeMelroseEllipticRegularity`, paired
  with a coordinate-swap realization refuting `QuantitativeMelroseEllipticRegularity`.
- `Microlocal.hilbertTwoModeSemiclassicalBCalculus` and
  `Microlocal.hilbertTwoModeSmoothSemiclassicalBCalculus`: compact two-mode semiclassical Hilbert
  realizations inhabiting arbitrary-order $O(h^K)$ `SemiclassicalEllipticRegularity` and separating
  `SemiclassicalBCalculus.MemBSobolev` and `SemiclassicalBCalculus.MemConstBSobolev`.

## Main declarations

- `Microlocal.hilbertTwoModeSeminorm`, `Microlocal.IsDiagHilbertTwoMode`,
  `Microlocal.isDiagHilbertTwoMode_id`, `Microlocal.exists_nontrivial_isDiagHilbertTwoMode`,
  `Microlocal.exists_not_isDiagHilbertTwoMode`, `Microlocal.hilbertTwoModePsiSubmodule`,
  `Microlocal.hilbertTwoModeBCalculus`: compact two-mode Hilbert calculus on
  `EuclideanSpace ℂ (Fin 2)` and diagonal operator witnesses.
- `Microlocal.instMelroseEllipticRegularityHilbertTwoMode`,
  `Microlocal.instMelroseRellichCompactnessHilbertTwoMode`,
  `Microlocal.instQuantitativeMelroseEllipticHilbertTwoMode`,
  `Microlocal.exists_nontrivial_melroseBCalculus_pillars`,
  `Microlocal.exists_not_quantitativeMelroseEllipticRegularity`: pillar mixin instances and
  counterexample.
- `Microlocal.hilbertTwoModeSemiclassicalBCalculus`,
  `Microlocal.hilbertTwoModeSmoothSemiclassicalBCalculus`,
  `Microlocal.instSemiclassicalEllipticRegularityHilbertTwoMode`,
  `Microlocal.exists_nontrivial_semiclassicalEllipticRegularity`: semiclassical Hilbert boundary
  realizations and elliptic regularity witnesses.
-/

@[expose] public section

namespace Microlocal

/-! ### Compact Two-Mode Hilbert Realization -/

/-- Dyadic variable-order weighted $\mathbb{C}$-seminorm on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hilbertTwoModeSeminorm (s : Fin 2 → ℝ) (ℓ : ℝ) :
    Seminorm ℂ (EuclideanSpace ℂ (Fin 2)) where
  toFun u := (2 : ℝ) ^ ℓ * ∑ i : Fin 2, (2 : ℝ) ^ (s i) * ‖u.ofLp i‖
  map_zero' := by simp
  add_le' u v := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le (u.ofLp i) (v.ofLp i)) (by positivity)
  neg' _ := by simp
  smul' c u := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    have hsum : ∑ i : Fin 2, (2 : ℝ) ^ s i * (‖c‖ * ‖u.ofLp i‖) =
        ‖c‖ * ∑ i : Fin 2, (2 : ℝ) ^ s i * ‖u.ofLp i‖ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]; ring

/-- Pointwise evaluation of the dyadic two-mode seminorm `hilbertTwoModeSeminorm s ℓ`. -/
@[simp, grind =] lemma hilbertTwoModeSeminorm_apply (s : Fin 2 → ℝ) (ℓ : ℝ)
    (u : EuclideanSpace ℂ (Fin 2)) :
    hilbertTwoModeSeminorm s ℓ u = (2 : ℝ) ^ ℓ * ∑ i : Fin 2, (2 : ℝ) ^ (s i) * ‖u.ofLp i‖ := rfl

/-- Definitional formula for the underlying function of `hilbertTwoModeSeminorm s ℓ`. -/
lemma hilbertTwoModeSeminorm_def (s : Fin 2 → ℝ) (ℓ : ℝ) :
    ⇑(hilbertTwoModeSeminorm s ℓ) =
      fun u ↦ (2 : ℝ) ^ ℓ * ∑ i : Fin 2, (2 : ℝ) ^ (s i) * ‖u.ofLp i‖ := rfl

/-- Predicate characterizing diagonal operators on `EuclideanSpace ℂ (Fin 2)`. -/
def IsDiagHilbertTwoMode (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) : Prop :=
  ∀ i j : Fin 2, i ≠ j → (A (EuclideanSpace.single i 1)).ofLp j = 0

/-- Characterization of `IsDiagHilbertTwoMode A` by vanishing off-diagonal matrix entries on
standard basis vectors `EuclideanSpace.single i 1`. -/
@[grind =] lemma isDiagHilbertTwoMode_iff
    (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    IsDiagHilbertTwoMode A ↔
      ∀ i j : Fin 2, i ≠ j → (A (EuclideanSpace.single i 1)).ofLp j = 0 := Iff.rfl

/-- Diagonal eigenvalue evaluation on `EuclideanSpace ℂ (Fin 2)` for `IsDiagHilbertTwoMode A`. -/
lemma IsDiagHilbertTwoMode.apply_eq
    {A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hA : IsDiagHilbertTwoMode A) (u : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (A u).ofLp i = (A (EuclideanSpace.single i 1)).ofLp i * u.ofLp i := by
  have hu : u = ∑ j : Fin 2, u.ofLp j • EuclideanSpace.single j (1 : ℂ) := by
    refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hu]
  rw [map_sum]
  have hsum : (∑ j : Fin 2, A (u.ofLp j • EuclideanSpace.single j 1)).ofLp i =
      ∑ j : Fin 2, u.ofLp j * (A (EuclideanSpace.single j 1)).ofLp i := by simp [map_smul]
  rw [hsum, Finset.sum_eq_single i]
  · ring
  · intro j _ hji; rw [hA j i hji, mul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Positive witness: the identity operator on `EuclideanSpace ℂ (Fin 2)` satisfies
`IsDiagHilbertTwoMode`. -/
theorem isDiagHilbertTwoMode_id :
    IsDiagHilbertTwoMode
      (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  intro i j hij
  rw [LinearMap.id_apply, EuclideanSpace.single, PiLp.single_apply]
  simp [hij.symm]

/-- Nontrivial positive witness for `IsDiagHilbertTwoMode` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_nontrivial_isDiagHilbertTwoMode :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (_ : A ≠ 0),
      IsDiagHilbertTwoMode A := by
  refine ⟨LinearMap.id, fun h0 ↦ ?_, isDiagHilbertTwoMode_id⟩
  have h1 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (f (EuclideanSpace.single 0 1)).ofLp 0) h0
  simp [EuclideanSpace.single] at h1

/-- Negative witness: the coordinate-swap operator on `EuclideanSpace ℂ (Fin 2)` does not satisfy
`IsDiagHilbertTwoMode`. -/
theorem exists_not_isDiagHilbertTwoMode :
    ∃ A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2), ¬ IsDiagHilbertTwoMode A := by
  refine ⟨{ toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v.ofLp (1 - i)
            map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
            map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl }, fun hdiag ↦ ?_⟩
  have h01 := hdiag 0 1 (by decide)
  simp [EuclideanSpace.single] at h01

private lemma IsDiagHilbertTwoMode.comm_eq_zero
    {A B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hA : IsDiagHilbertTwoMode A) (hB : IsDiagHilbertTwoMode B) : A.comp B - B.comp A = 0 := by
  refine LinearMap.ext fun u ↦ PiLp.ext fun i ↦ ?_
  rw [LinearMap.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, WithLp.ofLp_zero, Pi.zero_apply,
    hA.apply_eq (B u) i, hB.apply_eq u i, hB.apply_eq (A u) i, hA.apply_eq u i]
  ring

/-- Submodule of diagonal linear operators on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hilbertTwoModePsiSubmodule :
    Submodule ℂ (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) where
  carrier := {A | IsDiagHilbertTwoMode A}
  zero_mem' _ _ _ := rfl
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  smul_mem' _ {A} hA i j hij := by simp [hA i j hij]

/-- Membership in `hilbertTwoModePsiSubmodule` is equivalent to `IsDiagHilbertTwoMode`. -/
@[simp, grind =] lemma mem_hilbertTwoModePsiSubmodule_iff
    (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    A ∈ hilbertTwoModePsiSubmodule ↔ IsDiagHilbertTwoMode A := Iff.rfl

private lemma isDiagHilbertTwoMode_adjoint
    {A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hA : IsDiagHilbertTwoMode A) :
    IsDiagHilbertTwoMode A.adjoint ∧
      ∀ i : Fin 2, (A.adjoint (EuclideanSpace.single i 1)).ofLp i =
        starRingEnd ℂ ((A (EuclideanSpace.single i 1)).ofLp i) := by
  have heq : A = euclidDiagOp (fun k ↦ (A (EuclideanSpace.single k 1)).ofLp k) :=
    LinearMap.ext fun u ↦ PiLp.ext fun k ↦ hA.apply_eq u k
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [heq, euclidDiagOp_adjoint, euclidDiagOp_apply, EuclideanSpace.single, PiLp.single_apply]
    simp [hij.symm]
  · conv_lhs => rw [heq, euclidDiagOp_adjoint]
    rw [euclidDiagOp_apply, EuclideanSpace.single, PiLp.single_apply]; simp

/-- Compact two-mode Hilbert `MelroseBCalculus` over $X = [-1, 1]$ (`Set.Icc (-1 : ℝ) 1`),
`Fin 2`, and `EuclideanSpace ℂ (Fin 2)` using `LinearMap.adjoint` on interior and boundary. -/
@[simps]
noncomputable def hilbertTwoModeBCalculus :
    MelroseBCalculus (Set.Icc (-1 : ℝ) 1) (Fin 2) (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) where
  baseProj _ := ⟨-1, le_rfl, by norm_num⟩
  boundaryDefFun x := 1 - (x : ℝ) ^ 2
  psiBOp _ := hilbertTwoModePsiSubmodule
  formalAdjoint := LinearMap.adjoint.toLinearMap
  scalarSymbolOps _ := hilbertTwoModePsiSubmodule
  principalSymbol m A i := (((2 : ℝ) ^ (-m) : ℝ) : ℂ) * (A (EuclideanSpace.single i 1)).ofLp i
  bPoissonBracket _ _ _ := 0
  operatorMicrosupport A := {i : Fin 2 | (A (EuclideanSpace.single i 1)).ofLp i ≠ 0}
  normalOp A := A
  mellinNormalOp A _ := A
  bdryFormalAdjoint := LinearMap.adjoint.toLinearMap
  bSobolevNorm := hilbertTwoModeSeminorm
  bWavefrontSet _ _ u := {i : Fin 2 | u.ofLp i ≠ 0}
  boundaryDefFun_nonneg := fun ⟨_, ht1, ht2⟩ ↦ by dsimp only; nlinarith
  id_mem_psiBOp := isDiagHilbertTwoMode_id
  psiBOp_mono := by intro _ _ _; exact le_rfl
  comp_mem_psiBOp _ _ _ _ hA hB i j hij := by
    rw [LinearMap.comp_apply, hA.apply_eq, hB i j hij, mul_zero]
  formalAdjoint_mem_psiBOp _ _ hA := by exact (isDiagHilbertTwoMode_adjoint hA).1
  scalarSymbolOps_le_psiBOp _ := le_rfl
  principalSymbol_id i := by
    rw [neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, LinearMap.id_apply,
      EuclideanSpace.single, PiLp.single_apply]; simp
  principalSymbol_add _ _ _ _ _ _ := by simp [mul_add]
  principalSymbol_smul _ _ _ _ _ := by simp [mul_left_comm]
  principalSymbol_comp m₁ m₂ _ _ hA _ _ := by
    rw [LinearMap.comp_apply, hA.apply_eq, show -(m₁ + m₂) = -m₁ + -m₂ by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Complex.ofReal_mul]; ring
  principalSymbol_formalAdjoint _ _ hA i := by
    simp only [LinearEquiv.coe_coe, (isDiagHilbertTwoMode_adjoint hA).2 i, map_mul,
      Complex.conj_ofReal]
  comm_mem_psiBOp _ _ _ _ hA hB := by
    rw [hA.comm_eq_zero hB]; exact hilbertTwoModePsiSubmodule.zero_mem
  principalSymbol_comm _ _ _ _ hA hB _ := by rw [hA.comm_eq_zero hB]; simp
  operatorMicrosupport_comp_subset _ _ A B hA _ i hi := by
    change (A.comp B (EuclideanSpace.single i 1)).ofLp i ≠ 0 at hi
    rw [LinearMap.comp_apply, hA.apply_eq] at hi
    exact ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩
  normalOp_id := rfl
  normalOp_mul := by intro _ _ _ _ _ _; rfl
  mellinNormalOp_id _ := rfl
  mellinNormalOp_mul := by intro _ _ _ _ _ _ _; rfl
  mellinNormalOp_formalAdjoint := by intro _ _ _ _; rfl
  bijective_bdryFormalAdjoint_iff B := by exact LinearMap.bijective_adjoint_iff B
  bSobolevNorm_mono s₁ s₂ ℓ₁ ℓ₂ hs hℓ u := by
    rw [hilbertTwoModeSeminorm_apply, hilbertTwoModeSeminorm_apply]
    have h2 : (2 : ℝ) ^ ℓ₁ ≤ (2 : ℝ) ^ ℓ₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hℓ
    have hsum : ∑ i : Fin 2, (2 : ℝ) ^ (s₁ i) * ‖u.ofLp i‖ ≤
        ∑ i : Fin 2, (2 : ℝ) ^ (s₂ i) * ‖u.ofLp i‖ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hs i)) (norm_nonneg _)
    exact mul_le_mul h2 hsum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  bSobolevNorm_op_le m A hA s ℓ := by
    refine ⟨(2 : ℝ) ^ (-m) * ∑ j : Fin 2, ‖(A (EuclideanSpace.single j 1)).ofLp j‖,
      by positivity, fun u ↦ ?_⟩
    rw [hilbertTwoModeSeminorm_apply, hilbertTwoModeSeminorm_apply,
      mul_left_comm _ ((2 : ℝ) ^ ℓ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hA.apply_eq, norm_mul, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hai := Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖(A (EuclideanSpace.single j 1)).ofLp j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    calc (2 : ℝ) ^ s i * (2 : ℝ) ^ (-m) * (‖(A (EuclideanSpace.single i 1)).ofLp i‖ * ‖u.ofLp i‖)
        = (2 : ℝ) ^ (-m) * ‖(A (EuclideanSpace.single i 1)).ofLp i‖ *
            ((2 : ℝ) ^ s i * ‖u.ofLp i‖) := by ring
      _ ≤ (2 : ℝ) ^ (-m) * (∑ j : Fin 2, ‖(A (EuclideanSpace.single j 1)).ofLp j‖) *
            ((2 : ℝ) ^ s i * ‖u.ofLp i‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hai (by positivity)) (by positivity)
  bWavefrontSet_zero _ _ := by ext i; exact ⟨fun hi ↦ hi rfl, False.elim⟩
  mem_bWavefrontSet_mono := by intro _ _ _ _ _ _ _ _ hi; exact hi
  bWavefrontSet_op_subset _ A hA _ _ u i hi := by
    change (A u).ofLp i ≠ 0 at hi; rw [hA.apply_eq] at hi
    exact ⟨right_ne_zero_of_mul hi, left_ne_zero_of_mul hi⟩

/-- Microlocal $\mathrm{b}$-elliptic regularity instance on `hilbertTwoModeBCalculus`. -/
instance instMelroseEllipticRegularityHilbertTwoMode :
    MelroseMicrolocalEllipticRegularity hilbertTwoModeBCalculus where
  bWavefrontSet_inter_ellipticSet_subset _ _ hA _ _ u i hi := by
    rw [hilbertTwoModeBCalculus_psiBOp, mem_hilbertTwoModePsiSubmodule_iff] at hA
    rcases hi with ⟨hui, hsym⟩
    rw [hilbertTwoModeBCalculus_bWavefrontSet, Set.mem_ofPred] at hui
    rw [MelroseBCalculus.mem_ellipticSet_iff, hilbertTwoModeBCalculus_principalSymbol] at hsym
    rw [hilbertTwoModeBCalculus_bWavefrontSet, Set.mem_ofPred, hA.apply_eq]
    exact mul_ne_zero (right_ne_zero_of_mul hsym) hui

private lemma hilbertTwoMode_diag_dom
    {A G : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)}
    (hA : IsDiagHilbertTwoMode A) (hG : IsDiagHilbertTwoMode G)
    (hdom : ∀ i : Fin 2, (A (EuclideanSpace.single i 1)).ofLp i ≠ 0 →
      (G (EuclideanSpace.single i 1)).ofLp i ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Fin 2 → ℝ) (ℓ : ℝ) (u : EuclideanSpace ℂ (Fin 2)),
      hilbertTwoModeSeminorm s ℓ (A u) ≤ C * hilbertTwoModeSeminorm s ℓ (G u) := by
  classical
  let c : Fin 2 → ℝ := fun i ↦
    if (G (EuclideanSpace.single i 1)).ofLp i = 0 then 0
    else ‖(A (EuclideanSpace.single i 1)).ofLp i‖ / ‖(G (EuclideanSpace.single i 1)).ofLp i‖
  have hc : ∀ i : Fin 2, 0 ≤ c i := fun i ↦ by dsimp only [c]; split_ifs <;> positivity
  refine ⟨∑ j : Fin 2, c j, Finset.sum_nonneg fun j _ ↦ hc j, fun s ℓ u ↦ ?_⟩
  rw [hilbertTwoModeSeminorm_apply, hilbertTwoModeSeminorm_apply, mul_left_comm _ ((2 : ℝ) ^ ℓ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hA.apply_eq, hG.apply_eq, norm_mul, norm_mul]
  have hci : c i ≤ ∑ j : Fin 2, c j :=
    Finset.single_le_sum (f := c) (fun j _ ↦ hc j) (Finset.mem_univ i)
  have hmode : ‖(A (EuclideanSpace.single i 1)).ofLp i‖ ≤
      (∑ j : Fin 2, c j) * ‖(G (EuclideanSpace.single i 1)).ofLp i‖ := by
    by_cases hGi : (G (EuclideanSpace.single i 1)).ofLp i = 0
    · have hAi : (A (EuclideanSpace.single i 1)).ofLp i = 0 := by
        by_contra hAne; exact hdom i hAne hGi
      rw [hAi, hGi, norm_zero, mul_zero]
    · have hc_eq : c i * ‖(G (EuclideanSpace.single i 1)).ofLp i‖ =
          ‖(A (EuclideanSpace.single i 1)).ofLp i‖ := by
        dsimp only [c]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hGi,
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hGi)]
      exact hc_eq.symm.trans_le (mul_le_mul_of_nonneg_right hci (norm_nonneg _))
  calc (2 : ℝ) ^ s i * (‖(A (EuclideanSpace.single i 1)).ofLp i‖ * ‖u.ofLp i‖)
      ≤ (2 : ℝ) ^ s i * (((∑ j : Fin 2, c j) *
          ‖(G (EuclideanSpace.single i 1)).ofLp i‖) * ‖u.ofLp i‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hmode (norm_nonneg _)) (by positivity)
    _ = (∑ j : Fin 2, c j) * ((2 : ℝ) ^ s i *
          (‖(G (EuclideanSpace.single i 1)).ofLp i‖ * ‖u.ofLp i‖)) := by ring

private lemma hilbertTwoMode_rellich_net (s s' : Fin 2 → ℝ) (ℓ ℓ' : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (EuclideanSpace ℂ (Fin 2)), ∀ u : EuclideanSpace ℂ (Fin 2),
      hilbertTwoModeSeminorm s ℓ u ≤ 1 → ∃ v ∈ F, hilbertTwoModeSeminorm s' ℓ' (u - v) < ε := by
  let R : ℝ := (2 : ℝ) ^ (-ℓ) * ∑ i : Fin 2, (2 : ℝ) ^ (-s i)
  let M : ℝ := (2 : ℝ) ^ ℓ' * ∑ i : Fin 2, (2 : ℝ) ^ (s' i) + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have htb : TotallyBounded (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) R) :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin 2)) R).totallyBounded
  rcases Metric.totallyBounded_iff.mp htb (ε / M) (div_pos hε hM) with ⟨t, htfin, hsub⟩
  classical
  refine ⟨htfin.toFinset, fun u hu ↦ ?_⟩
  rw [hilbertTwoModeSeminorm_apply] at hu
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hcoord : ∀ i : Fin 2, ‖u.ofLp i‖ ≤ (2 : ℝ) ^ (-ℓ) * (2 : ℝ) ^ (-s i) := fun i ↦ by
    have hi_le := Finset.single_le_sum (f := fun j : Fin 2 ↦ (2 : ℝ) ^ (s j) * ‖u.ofLp j‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    have hmul : (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ (s i) * ‖u.ofLp i‖) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hi_le (by positivity)).trans hu
    have h1 := mul_le_mul_of_nonneg_left hmul
      (show 0 ≤ (2 : ℝ) ^ (-ℓ) * (2 : ℝ) ^ (-s i) by positivity)
    have hlhs : (2 : ℝ) ^ (-ℓ) * (2 : ℝ) ^ (-s i) *
        ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ (s i) * ‖u.ofLp i‖)) = ‖u.ofLp i‖ := by
      calc (2 : ℝ) ^ (-ℓ) * (2 : ℝ) ^ (-s i) * ((2 : ℝ) ^ ℓ * ((2 : ℝ) ^ (s i) * ‖u.ofLp i‖))
          = ((2 : ℝ) ^ (-ℓ) * (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ (-s i) * (2 : ℝ) ^ (s i)) *
              ‖u.ofLp i‖ := by ring
        _ = 1 * 1 * ‖u.ofLp i‖ := by
          rw [← Real.rpow_add h2pos, neg_add_cancel, Real.rpow_zero,
            ← Real.rpow_add h2pos, neg_add_cancel, Real.rpow_zero]
        _ = ‖u.ofLp i‖ := by ring
    rwa [hlhs, mul_one] at h1
  have hu_ball : u ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    rw [← sq_le_sq₀ (norm_nonneg u) hR, EuclideanSpace.norm_sq_eq]
    have hsq : ∑ i : Fin 2, ‖u.ofLp i‖ ^ 2 ≤ (∑ i : Fin 2, ‖u.ofLp i‖) ^ 2 := by
      simp only [Fin.sum_univ_two]; nlinarith [norm_nonneg (u.ofLp 0), norm_nonneg (u.ofLp 1)]
    have hsum_u : ∑ i : Fin 2, ‖u.ofLp i‖ ≤ R := by
      dsimp only [R]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hcoord i
    exact hsq.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_u 2)
  rcases Set.mem_iUnion₂.mp (hsub hu_ball) with ⟨v, hvt, hdist⟩
  refine ⟨v, htfin.mem_toFinset.mpr hvt, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  have hsum_le : ∑ i : Fin 2, (2 : ℝ) ^ (s' i) * ‖(u - v).ofLp i‖ ≤
      (∑ i : Fin 2, (2 : ℝ) ^ (s' i)) * ‖u - v‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ i) (by positivity)
  have htot := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (2 : ℝ) ^ ℓ' by positivity)
  have hMle : hilbertTwoModeSeminorm s' ℓ' (u - v) ≤ M * ‖u - v‖ := by
    rw [hilbertTwoModeSeminorm_apply]; dsimp only [M]; linarith [norm_nonneg (u - v)]
  exact hMle.trans_lt ((mul_lt_mul_of_pos_left hdist hM).trans_eq (mul_div_cancel₀ ε hM.ne'))

/-- Heine--Borel Rellich precompactness instance on `hilbertTwoModeBCalculus`. -/
instance instMelroseRellichCompactnessHilbertTwoMode :
    MelroseRellichCompactness hilbertTwoModeBCalculus where
  bSobolevNorm_rellich s s' ℓ ℓ' _ _ _ hε := by
    simpa only [hilbertTwoModeBCalculus_bSobolevNorm] using hilbertTwoMode_rellich_net s s' ℓ ℓ' hε

/-- Quantitative constant-order microlocal $\mathrm{b}$-elliptic regularity instance on
`hilbertTwoModeBCalculus`. -/
instance instQuantitativeMelroseEllipticHilbertTwoMode :
    QuantitativeMelroseEllipticRegularity hilbertTwoModeBCalculus where
  bound _ A _ hA hG hsub s₀ ℓ := by
    rw [hilbertTwoModeBCalculus_psiBOp, mem_hilbertTwoModePsiSubmodule_iff] at hA hG
    obtain ⟨C, hC, hb⟩ := hilbertTwoMode_diag_dom hA hG fun i hAi hGi ↦ by
      have hell := hsub (show i ∈ hilbertTwoModeBCalculus.operatorMicrosupport A from hAi)
      rw [MelroseBCalculus.mem_ellipticSet_iff, hilbertTwoModeBCalculus_principalSymbol,
        hGi, mul_zero] at hell
      exact hell rfl
    refine ⟨C, hC, fun u _ ↦ ?_⟩
    simp only [MelroseBCalculus.constBSobolevNorm_apply, hilbertTwoModeBCalculus_bSobolevNorm]
    have hrem : 0 ≤ C * hilbertTwoModeSeminorm (MelroseBCalculus.constOrder s₀) ℓ u :=
      mul_nonneg hC (apply_nonneg _ u)
    linarith [hb (MelroseBCalculus.constOrder s₀) ℓ u]

/-- Joint `[Nontrivial]` witness simultaneously inhabiting `MelroseMicrolocalEllipticRegularity`,
`MelroseRellichCompactness`, and `QuantitativeMelroseEllipticRegularity`. -/
theorem exists_nontrivial_melroseBCalculus_pillars :
    ∃ (X Phase Dist BdryDist : Type) (_ : Nontrivial X) (_ : Nontrivial Phase)
      (_ : Nontrivial Dist) (_ : Nontrivial BdryDist)
      (_ : AddCommGroup Dist) (_ : Module ℂ Dist)
      (_ : AddCommGroup BdryDist) (_ : Module ℂ BdryDist)
      (M : MelroseBCalculus X Phase Dist BdryDist)
      (_ : MelroseMicrolocalEllipticRegularity M)
      (_ : MelroseRellichCompactness M),
      QuantitativeMelroseEllipticRegularity M := by
  have hX : Nontrivial (Set.Icc (-1 : ℝ) 1) :=
    ⟨⟨⟨-1, le_rfl, by norm_num⟩, ⟨1, by norm_num, le_rfl⟩,
      fun h ↦ by have := Subtype.ext_iff.mp h; norm_num at this⟩⟩
  exact ⟨Set.Icc (-1 : ℝ) 1, Fin 2, EuclideanSpace ℂ (Fin 2), EuclideanSpace ℂ (Fin 2),
    hX, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hilbertTwoModeBCalculus, inferInstance, inferInstance, inferInstance⟩

section QuantitativeEllipticCounterexample

private noncomputable def symTwoOp (a b : ℂ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun v := WithLp.toLp 2 fun i ↦ a * v.ofLp i + b * v.ofLp (1 - i)
  map_add' _ _ := PiLp.ext fun _ ↦ by simp only [WithLp.ofLp_add, Pi.add_apply]; ring
  map_smul' _ _ := PiLp.ext fun _ ↦ by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma symTwoOp_comp (a b c d : ℂ) :
    (symTwoOp a b).comp (symTwoOp c d) = symTwoOp (a * c + b * d) (a * d + b * c) := by
  refine LinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  have hrev : (1 - (1 - i) : Fin 2) = i := by fin_cases i <;> rfl
  simp only [LinearMap.comp_apply, symTwoOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  rw [hrev]; ring

private lemma symTwoOp_adjoint (a b : ℂ) :
    (symTwoOp a b).adjoint = symTwoOp (starRingEnd ℂ a) (starRingEnd ℂ b) := by
  refine ((LinearMap.eq_adjoint_iff _ (symTwoOp a b)).mpr fun x y ↦ ?_).symm
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, symTwoOp, LinearMap.coe_mk,
    AddHom.coe_mk, Pi.star_apply, Fin.sum_univ_two,
    show (1 - (0 : Fin 2) : Fin 2) = 1 from rfl, show (1 - (1 : Fin 2) : Fin 2) = 0 from rfl,
    star_add, star_mul', RCLike.star_def, starRingEnd_self_apply]
  ring

private noncomputable def symTwoSubmodule (allowSwap : Bool) :
    Submodule ℂ (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) where
  carrier := {A | ∃ a b : ℂ, (allowSwap = false → b = 0) ∧ A = symTwoOp a b}
  zero_mem' := ⟨0, 0, fun _ ↦ rfl, LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [symTwoOp]⟩
  add_mem' {A B} := by
    rintro ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a + c, b + d, fun h ↦ by simp [hb h, hd h], LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ ?_⟩
    simp only [LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply, symTwoOp, LinearMap.coe_mk,
      AddHom.coe_mk]; ring
  smul_mem' r {A} := by
    rintro ⟨a, b, hb, rfl⟩
    refine ⟨r * a, r * b, fun h ↦ by simp [hb h], LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ ?_⟩
    simp only [LinearMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, symTwoOp,
      LinearMap.coe_mk, AddHom.coe_mk]; ring

private noncomputable def modeZeroSeminorm : Seminorm ℂ (EuclideanSpace ℂ (Fin 2)) :=
  (normSeminorm ℂ ℂ).comp (EuclideanSpace.projₗ 0)

private noncomputable def swapThresholdSeminorm (s : Fin 2 → ℝ) :
    Seminorm ℂ (EuclideanSpace ℂ (Fin 2)) := by
  classical
  exact if 1 < s 0 ∧ 1 < s 1 then hilbertTwoModeSeminorm 0 0
    else if 1 ≤ s 0 ∧ 1 ≤ s 1 then modeZeroSeminorm else 0

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)` refuting
`QuantitativeMelroseEllipticRegularity`: a coordinate-swap operator of order $1$ with thresholded
mode-$0$ seminorm at $s_0 = 1$ violates the uniform same-order elliptic bound on $e_1$. -/
theorem exists_not_quantitativeMelroseEllipticRegularity :
    ∃ M : MelroseBCalculus (Set.Icc (-1 : ℝ) 1) (Fin 2) (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)), ¬ QuantitativeMelroseEllipticRegularity M := by
  classical
  let psi (m : ℝ) : Submodule ℂ (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    if m < 0 then ⊥ else if m < 1 then symTwoSubmodule false else symTwoSubmodule true
  have hmem_all : ∀ {m : ℝ} {A}, A ∈ psi m → ∃ a b : ℂ, A = symTwoOp a b := fun {m A} hA ↦ by
    dsimp only [psi] at hA; split_ifs at hA
    · rw [Submodule.mem_bot] at hA; subst hA
      exact ⟨0, 0, LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [symTwoOp]⟩
    · rcases hA with ⟨a, b, _, rfl⟩; exact ⟨a, b, rfl⟩
    · rcases hA with ⟨a, b, _, rfl⟩; exact ⟨a, b, rfl⟩
  have hchar : ∀ a b : ℂ,
      (symTwoOp a b (EuclideanSpace.single 0 1)).ofLp 0 +
        (symTwoOp a b (EuclideanSpace.single 0 1)).ofLp 1 = a + b := fun a b ↦ by
    simp [symTwoOp, EuclideanSpace.single]
  have hle_01 : modeZeroSeminorm ≤ hilbertTwoModeSeminorm 0 0 := fun u ↦ by
    change ‖u.ofLp 0‖ ≤ hilbertTwoModeSeminorm 0 0 u
    simp only [hilbertTwoModeSeminorm_apply, Pi.zero_apply, Real.rpow_zero, one_mul,
      Fin.sum_univ_two]
    linarith [norm_nonneg (u.ofLp 1)]
  have hmono_sw : ∀ {s₁ s₂ : Fin 2 → ℝ}, (∀ q, s₁ q ≤ s₂ q) →
      swapThresholdSeminorm s₁ ≤ swapThresholdSeminorm s₂ := fun {s₁ s₂} hs u ↦ by
    dsimp only [swapThresholdSeminorm]
    split_ifs with h1 h2 h3 h4 h5 h6
    any_goals exact le_rfl
    any_goals exact apply_nonneg _ u
    · exact absurd ⟨h1.1.trans_le (hs 0), h1.2.trans_le (hs 1)⟩ h2
    · exact absurd ⟨h1.1.trans_le (hs 0), h1.2.trans_le (hs 1)⟩ h2
    · exact hle_01 u
    · exact absurd ⟨h4.1.trans (hs 0), h4.2.trans (hs 1)⟩ h6
  let Mbad : MelroseBCalculus (Set.Icc (-1 : ℝ) 1) (Fin 2) (EuclideanSpace ℂ (Fin 2))
      (EuclideanSpace ℂ (Fin 2)) :=
    { baseProj := fun _ ↦ ⟨-1, le_rfl, by norm_num⟩
      boundaryDefFun := fun x ↦ 1 - (x : ℝ) ^ 2
      psiBOp := psi
      formalAdjoint := LinearMap.adjoint.toLinearMap
      scalarSymbolOps := psi
      principalSymbol := fun _ A _ ↦
        (A (EuclideanSpace.single 0 1)).ofLp 0 + (A (EuclideanSpace.single 0 1)).ofLp 1
      bPoissonBracket := fun _ _ _ ↦ 0
      operatorMicrosupport := fun _ ↦ Set.univ
      normalOp := fun A ↦ A
      mellinNormalOp := fun A _ ↦ A
      bdryFormalAdjoint := LinearMap.adjoint.toLinearMap
      bSobolevNorm := fun s _ ↦ swapThresholdSeminorm s
      bWavefrontSet := fun _ _ _ ↦ ∅
      boundaryDefFun_nonneg := fun ⟨_, ht1, ht2⟩ ↦ by dsimp only; nlinarith
      id_mem_psiBOp := by
        dsimp only [psi]; norm_num
        exact ⟨1, 0, fun _ ↦ rfl, LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [symTwoOp]⟩
      psiBOp_mono := fun _ _ hmm' _ hA ↦ by
        dsimp only [psi] at hA ⊢; split_ifs at hA ⊢
        any_goals linarith
        any_goals exact hA
        · rw [Submodule.mem_bot] at hA; subst hA; exact Submodule.zero_mem _
        · rw [Submodule.mem_bot] at hA; subst hA; exact Submodule.zero_mem _
        · rcases hA with ⟨a, b, _, rfl⟩; exact ⟨a, b, fun h ↦ Bool.noConfusion h, rfl⟩
      comp_mem_psiBOp := fun m₁ m₂ A B hA hB ↦ by
        by_cases hm₁ : m₁ < 0
        · have hA0 : A ∈ (⊥ : Submodule ℂ _) := by dsimp only [psi] at hA; simpa [hm₁] using hA
          rw [(Submodule.mem_bot ℂ).mp hA0]; simp
        · by_cases hm₂ : m₂ < 0
          · have hB0 : B ∈ (⊥ : Submodule ℂ _) := by dsimp only [psi] at hB; simpa [hm₂] using hB
            rw [(Submodule.mem_bot ℂ).mp hB0]; simp
          · dsimp only [psi]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith : ¬ m₁ + m₂ < 0)]
            split_ifs with hsum1
            · have hA' : A ∈ symTwoSubmodule false := by
                dsimp only [psi] at hA
                rwa [ite_eq_right_iff.mpr (absurd · hm₁),
                  ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : m₁ < 1) h] at hA
              have hB' : B ∈ symTwoSubmodule false := by
                dsimp only [psi] at hB
                rwa [ite_eq_right_iff.mpr (absurd · hm₂),
                  ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : m₂ < 1) h] at hB
              rcases hA' with ⟨a, b, hb, rfl⟩; rcases hB' with ⟨c, d, hd, rfl⟩
              rw [hb rfl, hd rfl, symTwoOp_comp]
              exact ⟨a * c + 0 * 0, a * 0 + 0 * c, fun _ ↦ by ring, rfl⟩
            · rcases hmem_all hA with ⟨a, b, rfl⟩; rcases hmem_all hB with ⟨c, d, rfl⟩
              exact ⟨a * c + b * d, a * d + b * c, fun h ↦ Bool.noConfusion h,
                symTwoOp_comp a b c d⟩
      formalAdjoint_mem_psiBOp := fun _ _ hA ↦ by
        dsimp only [psi] at hA ⊢; split_ifs at hA ⊢
        · rw [Submodule.mem_bot] at hA; subst hA; simp
        · rcases hA with ⟨a, b, hb, rfl⟩
          exact ⟨_, _, fun h ↦ by simp [hb h], symTwoOp_adjoint a b⟩
        · rcases hA with ⟨a, b, _, rfl⟩
          exact ⟨_, _, fun h ↦ Bool.noConfusion h, symTwoOp_adjoint a b⟩
      scalarSymbolOps_le_psiBOp := fun _ ↦ le_rfl
      principalSymbol_id := fun _ ↦ by simp [EuclideanSpace.single]
      principalSymbol_add := fun _ _ _ _ _ _ ↦ by simp; ring
      principalSymbol_smul := fun _ _ _ _ _ ↦ by simp; ring
      principalSymbol_comp := fun _ _ _ _ hA hB _ ↦ by
        rcases hmem_all hA with ⟨a, b, rfl⟩; rcases hmem_all hB with ⟨c, d, rfl⟩
        rw [symTwoOp_comp, hchar, hchar, hchar]; ring
      principalSymbol_formalAdjoint := fun _ _ hA _ ↦ by
        rcases hmem_all hA with ⟨a, b, rfl⟩
        simp only [LinearEquiv.coe_coe, symTwoOp_adjoint, hchar, map_add]
      comm_mem_psiBOp := fun _ _ _ _ hA hB ↦ by
        rcases hmem_all hA with ⟨a, b, rfl⟩; rcases hmem_all hB with ⟨c, d, rfl⟩
        have hcomm :
            (symTwoOp a b).comp (symTwoOp c d) - (symTwoOp c d).comp (symTwoOp a b) = 0 := by
          rw [symTwoOp_comp, symTwoOp_comp, show a * c + b * d = c * a + d * b by ring,
            show a * d + b * c = c * b + d * a by ring, sub_self]
        rw [hcomm]; exact Submodule.zero_mem _
      principalSymbol_comm := fun _ _ _ _ hA hB _ ↦ by
        rcases hmem_all hA with ⟨a, b, rfl⟩; rcases hmem_all hB with ⟨c, d, rfl⟩
        rw [symTwoOp_comp, symTwoOp_comp, show a * c + b * d = c * a + d * b by ring,
          show a * d + b * c = c * b + d * a by ring, sub_self]; simp
      operatorMicrosupport_comp_subset := fun _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩
      normalOp_id := rfl
      normalOp_mul := fun _ _ _ _ _ _ ↦ rfl
      mellinNormalOp_id := fun _ ↦ rfl
      mellinNormalOp_mul := fun _ _ _ _ _ _ _ ↦ rfl
      mellinNormalOp_formalAdjoint := fun _ _ _ _ ↦ rfl
      bijective_bdryFormalAdjoint_iff := fun B ↦ LinearMap.bijective_adjoint_iff B
      bSobolevNorm_mono := fun _ _ _ _ hs _ u ↦ hmono_sw hs u
      bSobolevNorm_op_le := fun m A hA s _ ↦ by
        by_cases hm0 : m < 0
        · have hA0 : A ∈ (⊥ : Submodule ℂ _) := by dsimp only [psi] at hA; simpa [hm0] using hA
          rw [(Submodule.mem_bot ℂ).mp hA0]; exact ⟨0, le_rfl, fun _ ↦ by simp⟩
        · by_cases hm1 : m < 1
          · have hA' : A ∈ symTwoSubmodule false := by
              dsimp only [psi] at hA
              rwa [ite_eq_right_iff.mpr (absurd · hm0),
                ite_eq_left_iff.mpr fun h ↦ absurd hm1 h] at hA
            rcases hA' with ⟨a, b, hb, rfl⟩; rw [hb rfl]
            have hid : symTwoOp a 0 = a • LinearMap.id :=
              LinearMap.ext fun _ ↦ PiLp.ext fun _ ↦ by simp [symTwoOp]
            refine ⟨‖a‖, norm_nonneg a, fun u ↦ ?_⟩
            rw [hid, LinearMap.smul_apply, LinearMap.id_apply, map_smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hmono_sw (fun q ↦ by linarith) u) (norm_nonneg a)
          · rcases hmem_all hA with ⟨a, b, rfl⟩
            refine ⟨‖a‖ + ‖b‖, by positivity, fun u ↦ ?_⟩
            have hbound00 : hilbertTwoModeSeminorm 0 0 (symTwoOp a b u) ≤
                (‖a‖ + ‖b‖) * hilbertTwoModeSeminorm 0 0 u := by
              simp only [hilbertTwoModeSeminorm_apply, Pi.zero_apply, Real.rpow_zero, one_mul,
                Fin.sum_univ_two, symTwoOp, LinearMap.coe_mk, AddHom.coe_mk,
                show (1 - (0 : Fin 2) : Fin 2) = 1 from rfl,
                show (1 - (1 : Fin 2) : Fin 2) = 0 from rfl]
              have h0 := (norm_add_le (a * u.ofLp 0) (b * u.ofLp 1)).trans
                (by rw [norm_mul, norm_mul])
              have h1 := (norm_add_le (a * u.ofLp 1) (b * u.ofLp 0)).trans
                (by rw [norm_mul, norm_mul])
              linarith
            dsimp only [swapThresholdSeminorm]
            by_cases hsm : 1 ≤ s 0 - m ∧ 1 ≤ s 1 - m
            · have hsgt : 1 < s 0 ∧ 1 < s 1 := ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hsgt h]
              split_ifs
              · exact hbound00
              · exact (hle_01 (symTwoOp a b u)).trans hbound00
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1.le, h.2.le⟩ hsm,
                ite_eq_right_iff.mpr fun h ↦ absurd h hsm]
              exact mul_nonneg (by positivity) (apply_nonneg _ u)
      bWavefrontSet_zero := fun _ _ ↦ rfl
      mem_bWavefrontSet_mono := by intro _ _ _ _ _ _ _ _ hq; exact hq
      bWavefrontSet_op_subset := fun _ _ _ _ _ _ _ hq ↦ False.elim hq }
  refine ⟨Mbad, fun hQ ↦ ?_⟩
  have hpsi1 : ∀ a b : ℂ, symTwoOp a b ∈ Mbad.psiBOp 1 := fun a b ↦ by
    change symTwoOp a b ∈ psi 1; dsimp only [psi]; norm_num
    exact ⟨a, b, fun h ↦ Bool.noConfusion h, rfl⟩
  have hsub : Mbad.operatorMicrosupport (symTwoOp 0 1) ⊆ Mbad.ellipticSet 1 (symTwoOp 1 0) := by
    intro i _; rw [MelroseBCalculus.mem_ellipticSet_iff]
    change (symTwoOp 1 0 (EuclideanSpace.single 0 1)).ofLp 0 +
      (symTwoOp 1 0 (EuclideanSpace.single 0 1)).ofLp 1 ≠ 0
    rw [hchar 1 0]; norm_num
  rcases @QuantitativeMelroseEllipticRegularity.bound _ _ _ _ _ _ _ _ Mbad hQ 1
    (symTwoOp 0 1) (symTwoOp 1 0) (hpsi1 0 1) (hpsi1 1 0) hsub 1 0 with ⟨C, _, hb⟩
  have hdisj : Disjoint (Mbad.constBWavefrontSet (1 + 1) 0 (EuclideanSpace.single 1 1))
      (Mbad.operatorMicrosupport (symTwoOp 1 0)) := by
    rw [MelroseBCalculus.constBWavefrontSet_def]; exact Set.empty_disjoint _
  have h1 := hb (EuclideanSpace.single 1 1) hdisj
  have heval : ∀ v : EuclideanSpace ℂ (Fin 2), Mbad.constBSobolevNorm 1 0 v = ‖v.ofLp 0‖ := by
    intro v; rw [MelroseBCalculus.constBSobolevNorm_apply]
    change swapThresholdSeminorm (MelroseBCalculus.constOrder 1) v = modeZeroSeminorm v
    dsimp only [swapThresholdSeminorm]
    simp [MelroseBCalculus.constOrder_apply]
  rw [heval, heval, heval] at h1
  have hfalse : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  exact hfalse (by simpa [symTwoOp, EuclideanSpace.single] using h1)

end QuantitativeEllipticCounterexample

/-! ### Semiclassical Two-Mode Hilbert Realizations -/

/-- Submodule of $h$-constant diagonal operator families on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def hilbertTwoModeSemiclassicalSubmodule :
    Submodule ℂ (ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) where
  carrier := {A | (∀ h : ℝ, IsDiagHilbertTwoMode (A h)) ∧ (∀ h : ℝ, A h = A (1 / 2))}
  zero_mem' := ⟨fun _ _ _ _ ↦ rfl, fun _ ↦ rfl⟩
  add_mem' {A B} hA hB :=
    ⟨fun h i j hij ↦ by simp [hA.1 h i j hij, hB.1 h i j hij], fun h ↦ by simp [hA.2 h, hB.2 h]⟩
  smul_mem' _ {A} hA :=
    ⟨fun h i j hij ↦ by simp [hA.1 h i j hij], fun h ↦ by simp [hA.2 h]⟩

/-- Membership in `hilbertTwoModeSemiclassicalSubmodule` characterizes $h$-constant diagonal
operator families on `EuclideanSpace ℂ (Fin 2)`. -/
@[grind =] lemma mem_hilbertTwoModeSemiclassicalSubmodule_iff
    (A : ℝ → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) :
    A ∈ hilbertTwoModeSemiclassicalSubmodule ↔
      (∀ h : ℝ, IsDiagHilbertTwoMode (A h)) ∧ (∀ h : ℝ, A h = A (1 / 2)) := Iff.rfl

/-- Compact two-mode Hilbert `SemiclassicalBCalculus` on $(0, 1)$ over $X = [-1, 1]$
(`Set.Icc (-1 : ℝ) 1`), `Fin 2`, and `EuclideanSpace ℂ (Fin 2)`. -/
@[simps]
noncomputable def hilbertTwoModeSemiclassicalBCalculus :
    SemiclassicalBCalculus (Set.Icc (-1 : ℝ) 1) (Fin 2) (EuclideanSpace ℂ (Fin 2)) where
  hMax := 1
  baseProj _ := ⟨-1, le_rfl, by norm_num⟩
  boundaryDefFun x := 1 - (x : ℝ) ^ 2
  psiBhOp _ := hilbertTwoModeSemiclassicalSubmodule
  scalarSymbolOps _ := hilbertTwoModeSemiclassicalSubmodule
  principalSymbol m A i :=
    (((2 : ℝ) ^ (-m) : ℝ) : ℂ) * (A (1 / 2) (EuclideanSpace.single i 1)).ofLp i
  bPoissonBracket _ _ _ := 0
  operatorMicrosupport A :=
    {i : Fin 2 | ∃ h ∈ Set.Ioo (0 : ℝ) 1, (A h (EuclideanSpace.single i 1)).ofLp i ≠ 0}
  bSobolevNorm _ s := hilbertTwoModeSeminorm s 0
  bWavefrontSet _ u := {i : Fin 2 | u.ofLp i ≠ 0}
  hMax_pos := zero_lt_one
  boundaryDefFun_nonneg := fun ⟨_, ht1, ht2⟩ ↦ by dsimp only; nlinarith
  id_mem_psiBhOp := ⟨fun _ ↦ isDiagHilbertTwoMode_id, fun _ ↦ rfl⟩
  psiBhOp_mono := by intro _ _ _; exact le_rfl
  comp_mem_psiBhOp _ _ _ _ hA hB :=
    ⟨fun h i j hij ↦ by rw [LinearMap.comp_apply, (hA.1 h).apply_eq, hB.1 h i j hij, mul_zero],
     fun h ↦ by dsimp only; rw [hA.2 h, hB.2 h]⟩
  scalarSymbolOps_le_psiBhOp _ := le_rfl
  principalSymbol_id i := by
    rw [neg_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, LinearMap.id_apply,
      EuclideanSpace.single, PiLp.single_apply]; simp
  principalSymbol_comp m₁ m₂ _ _ hA _ _ := by
    rw [LinearMap.comp_apply, (hA.1 (1 / 2)).apply_eq, show -(m₁ + m₂) = -m₁ + -m₂ by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Complex.ofReal_mul]; ring
  scalar_commutator _ _ _ _ hA hB :=
    ⟨0, hilbertTwoModeSemiclassicalSubmodule.zero_mem,
      fun h _ ↦ by rw [(hA.1 h).comm_eq_zero (hB.1 h)]; simp, fun _ ↦ by simp⟩
  operatorMicrosupport_comp_subset _ _ _ _ hA _ _ hi := by
    rcases hi with ⟨h, hh, hne⟩; rw [LinearMap.comp_apply, (hA.1 h).apply_eq] at hne
    exact ⟨⟨h, hh, left_ne_zero_of_mul hne⟩, ⟨h, hh, right_ne_zero_of_mul hne⟩⟩
  bSobolevNorm_mono _ _ _ _ hs u := by
    simpa only [hilbertTwoModeBCalculus_bSobolevNorm] using
      hilbertTwoModeBCalculus.bSobolevNorm_mono hs le_rfl u
  bSobolevNorm_op_le m A hA s := by
    have hA_mem : A (1 / 2) ∈ hilbertTwoModeBCalculus.psiBOp m := by
      rw [hilbertTwoModeBCalculus_psiBOp, mem_hilbertTwoModePsiSubmodule_iff]; exact hA.1 (1 / 2)
    obtain ⟨C, hC, hb⟩ := hilbertTwoModeBCalculus.bSobolevNorm_op_le hA_mem s 0
    refine ⟨C, hC, fun h _ u ↦ ?_⟩
    rw [hA.2 h]; simpa only [hilbertTwoModeBCalculus_bSobolevNorm] using hb u
  bWavefrontSet_zero _ := by ext i; exact ⟨fun hi ↦ hi rfl, False.elim⟩
  mem_bWavefrontSet_mono := by intro _ _ _ _ _ hi; exact hi
  bWavefrontSet_op_subset _ A hA h hh _ u i hi := by
    change (A h u).ofLp i ≠ 0 at hi; rw [(hA.1 h).apply_eq] at hi
    exact ⟨right_ne_zero_of_mul hi, ⟨h, hh, left_ne_zero_of_mul hi⟩⟩

/-- Arbitrary-order $O(h^K)$ semiclassical microlocal elliptic regularity instance on
`hilbertTwoModeSemiclassicalBCalculus`. -/
instance instSemiclassicalEllipticRegularityHilbertTwoMode :
    SemiclassicalEllipticRegularity hilbertTwoModeSemiclassicalBCalculus where
  elliptic_regularity A G hA hG hsub s K N := by
    rw [hilbertTwoModeSemiclassicalBCalculus_psiBhOp,
      mem_hilbertTwoModeSemiclassicalSubmodule_iff] at hA hG
    obtain ⟨C, hC, hb⟩ := hilbertTwoMode_diag_dom (hA.1 (1 / 2)) (hG.1 (1 / 2)) fun i hAi hGi ↦ by
      have hmem : i ∈ hilbertTwoModeSemiclassicalBCalculus.operatorMicrosupport A :=
        ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hAi⟩
      have hell := hsub hmem
      rw [SemiclassicalBCalculus.mem_ellipticSet_iff,
        hilbertTwoModeSemiclassicalBCalculus_principalSymbol, hGi, mul_zero] at hell
      exact hell rfl
    refine ⟨C, hC, fun h hh u ↦ ?_⟩
    have hrem : 0 ≤ C * h ^ K *
        hilbertTwoModeSemiclassicalBCalculus.bSobolevNorm h (fun _ ↦ -N) u :=
      mul_nonneg (mul_nonneg hC (pow_nonneg hh.1.le K))
        (hilbertTwoModeSemiclassicalBCalculus.bSobolevNorm_nonneg h _ u)
    have hmain : hilbertTwoModeSemiclassicalBCalculus.bSobolevNorm h s (A h u) ≤
        C * hilbertTwoModeSemiclassicalBCalculus.bSobolevNorm h s (G h u) := by
      simp only [hilbertTwoModeSemiclassicalBCalculus_bSobolevNorm, hA.2 h, hG.2 h]
      exact hb s 0 u
    linarith

/-- Positive `[Nontrivial]` witness inhabiting `SemiclassicalEllipticRegularity`. -/
theorem exists_nontrivial_semiclassicalEllipticRegularity :
    ∃ (X Phase Dist : Type) (_ : Nontrivial Phase) (_ : Nontrivial Dist)
      (_ : AddCommGroup Dist) (_ : Module ℂ Dist)
      (S : SemiclassicalBCalculus X Phase Dist),
      SemiclassicalEllipticRegularity S :=
  ⟨Set.Icc (-1 : ℝ) 1, Fin 2, EuclideanSpace ℂ (Fin 2),
    inferInstance, inferInstance, inferInstance, inferInstance,
    hilbertTwoModeSemiclassicalBCalculus, inferInstance⟩

/-- Smooth-wavefront variant of `hilbertTwoModeSemiclassicalBCalculus` with empty wavefront set. -/
@[simps]
noncomputable def hilbertTwoModeSmoothSemiclassicalBCalculus :
    SemiclassicalBCalculus (Set.Icc (-1 : ℝ) 1) (Fin 2) (EuclideanSpace ℂ (Fin 2)) :=
  { hilbertTwoModeSemiclassicalBCalculus with
    bWavefrontSet := fun _ _ ↦ ∅
    bWavefrontSet_zero := fun _ ↦ rfl
    mem_bWavefrontSet_mono := by intro _ _ _ _ _ hq; exact hq
    bWavefrontSet_op_subset := by intro _ _ _ _ _ _ _ _ hq; exact False.elim hq }

/-- Semiclassical elliptic regularity instance on `hilbertTwoModeSmoothSemiclassicalBCalculus`. -/
instance instSemiclassicalEllipticRegularityHilbertTwoModeSmooth :
    SemiclassicalEllipticRegularity hilbertTwoModeSmoothSemiclassicalBCalculus where
  elliptic_regularity A G hA hG hsub s K N :=
    @SemiclassicalEllipticRegularity.elliptic_regularity _ _ _ _ _
      hilbertTwoModeSemiclassicalBCalculus inferInstance A G hA hG hsub s K N

/-- Nontrivial positive witness for `SemiclassicalBCalculus.MemBSobolev`. -/
theorem exists_nontrivial_semiclassical_memBSobolev :
    ∃ (u : EuclideanSpace ℂ (Fin 2)) (_ : u ≠ 0),
      hilbertTwoModeSmoothSemiclassicalBCalculus.MemBSobolev (fun _ ↦ 1) u := by
  refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    simp [EuclideanSpace.single] at h1
  · rw [SemiclassicalBCalculus.memBSobolev_iff,
      hilbertTwoModeSmoothSemiclassicalBCalculus_bWavefrontSet]

/-- Negative witness refuting `SemiclassicalBCalculus.MemBSobolev` on
`hilbertTwoModeSemiclassicalBCalculus`. -/
theorem exists_not_semiclassical_memBSobolev :
    ∃ u : EuclideanSpace ℂ (Fin 2),
      ¬ hilbertTwoModeSemiclassicalBCalculus.MemBSobolev (fun _ ↦ 1) u := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  rw [SemiclassicalBCalculus.memBSobolev_iff, hilbertTwoModeSemiclassicalBCalculus_bWavefrontSet,
    Set.eq_empty_iff_forall_notMem]
  exact fun h ↦ h 0 (by simp [EuclideanSpace.single, PiLp.single_apply])

/-- Nontrivial positive witness for `SemiclassicalBCalculus.MemConstBSobolev`. -/
theorem exists_nontrivial_semiclassical_memConstBSobolev :
    ∃ (u : EuclideanSpace ℂ (Fin 2)) (_ : u ≠ 0),
      hilbertTwoModeSmoothSemiclassicalBCalculus.MemConstBSobolev 1 u := by
  refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0) h0
    simp [EuclideanSpace.single] at h1
  · rw [SemiclassicalBCalculus.memConstBSobolev_iff,
      SemiclassicalBCalculus.constBWavefrontSet_def,
      hilbertTwoModeSmoothSemiclassicalBCalculus_bWavefrontSet]

/-- Negative witness refuting `SemiclassicalBCalculus.MemConstBSobolev` on
`hilbertTwoModeSemiclassicalBCalculus`. -/
theorem exists_not_semiclassical_memConstBSobolev :
    ∃ u : EuclideanSpace ℂ (Fin 2),
      ¬ hilbertTwoModeSemiclassicalBCalculus.MemConstBSobolev 1 u := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  rw [SemiclassicalBCalculus.memConstBSobolev_iff, SemiclassicalBCalculus.constBWavefrontSet_def,
    hilbertTwoModeSemiclassicalBCalculus_bWavefrontSet, Set.eq_empty_iff_forall_notMem]
  exact fun h ↦ h 0 (by simp [EuclideanSpace.single, PiLp.single_apply])

end Microlocal
