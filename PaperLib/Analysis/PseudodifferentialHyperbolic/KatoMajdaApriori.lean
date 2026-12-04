/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaRegularity

/-!
# Tame A Priori `H^s` Energy Estimate for the Kato–Majda Continuation Criterion

This module establishes the tame linear-in-`‖U‖_{H^s}^2` a priori energy estimate needed for the
Kato–Majda blow-up/continuation criterion:

* `TauCeti.km_apriori_dtU_bounds`: assuming uniform bounds `‖kmRep U x‖ ≤ M₀` and
  `‖fderiv ℝ (kmRep U) x‖ ≤ M_grad` on a solution `(U, dU)` of the `H^{s - 1}` globalized PDE of
  `S : KmGlobalCoeff d M`, proves `‖dU α‖_{C₀} ≤ C_dt0` and `‖dU α‖_{H^{s-1}} ≤ C_dt1 * ∑ ‖U γ‖`,
  with constants depending only on `(S, s, M₀, M_grad)`.
* `TauCeti.km_apriori_moll_energy_deriv_le`: uniform-in-`ε ∈ (0, 1]` differential inequality for
  the mollified weighted energy `E_ε(t) = Re ⟨J_ε Λ^s U, A₀(U) J_ε Λ^s U⟩_{L²}` with growth rate
  `C_lin` depending only on `(S, s, M₀, M_grad)`.
* `TauCeti.exists_km_apriori_hs_bound`: passing `ε → 0⁺` and applying Gronwall yields
  `∑ ‖U t α‖² ≤ (S.C₀ / S.c₀) * (∑ ‖U 0 α‖²) * exp (K * t)` with `K > 0` independent of `T, U`.
-/

open MeasureTheory Filter Topology Real BesselPotentialSpace
open scoped Matrix ComplexConjugate InnerProductSpace FourierTransform
  BesselPotentialSpace ZeroAtInfty SchwartzMap

public section

namespace TauCeti

section AprioriHelpers

variable {d M : ℕ}

/-- Norm contraction `‖inclusion h u‖ ≤ ‖u‖`. -/
private lemma norm_inclusion_apply_le {r s : ℝ} (hrs : r ≤ s) (u : H^{s}(CoordinateSpace d, ℂ)) :
    ‖inclusion hrs u‖ ≤ ‖u‖ :=
  ((inclusion hrs).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (norm_inclusion_le hrs))

/-- Pointwise evaluation bound `‖f x‖ ≤ ‖f‖` for `C₀` functions. -/
private lemma norm_c0_apply_le (f : C₀(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) :
    ‖f x‖ ≤ ‖f‖ :=
  (f.toBCF.norm_coe_le_norm x).trans_eq f.norm_toBCF_eq_norm

/-- Elementary Cauchy–Schwarz inequality `(∑ α, a α)² ≤ M * ∑ α, a α²` on `Fin M`. -/
private lemma sq_sum_fin_le (a : Fin M → ℝ) :
    (∑ α : Fin M, a α) ^ 2 ≤ (M : ℝ) * ∑ α : Fin M, a α ^ 2 := by
  have h1 : (∑ α : Fin M, a α) ^ 2 = ∑ α : Fin M, ∑ β : Fin M, a α * a β := by
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∑ α : Fin M, ∑ β : Fin M, a α * a β ≤
      ∑ α : Fin M, ∑ β : Fin M, (a α ^ 2 + a β ^ 2) / 2 :=
    Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ by nlinarith [sq_nonneg (a α - a β)]
  have h3 : (∑ α : Fin M, ∑ β : Fin M, (a α ^ 2 + a β ^ 2) / 2) =
      (M : ℝ) * ∑ α : Fin M, a α ^ 2 := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  linarith

/-- Unit norm of a standard basis vector `EuclideanSpace.single j (1 : ℝ)`. -/
private lemma norm_euclideanSpace_single_one (j : Fin d) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

/-- Pointwise `C₀` norm bound for `besselCompS` by the `0`-th Schwartz seminorm of `G`. -/
private lemma norm_toZeroAtInftyCLM_besselCompS_le {r : ℝ}
    (hr : Module.finrank ℝ (CoordinateSpace d) < 2 * r)
    {G : 𝓢(kmStateSpace M, ℂ)} (hG0 : G 0 = 0)
    (U : Fin M → H^{r}(CoordinateSpace d, ℂ)) :
    ‖toZeroAtInftyCLM hr (besselCompS hr G U)‖ ≤ SchwartzMap.seminorm ℝ 0 0 G := by
  refine norm_zeroAtInfty_le (apply_nonneg _ _) fun x ↦ ?_
  rw [toZeroAtInftyCLM_besselCompS_apply hr hG0 U x]
  simpa using SchwartzMap.le_seminorm ℝ 0 0 G _

/-- Dimension inequality `finrank ℝ (CoordinateSpace d) < 2 * r` from `d / 2 < r`. -/
private lemma finrank_coord_lt {r : ℝ} (hr : (d : ℝ) / 2 < r) :
    Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
  rw [finrank_euclideanSpace_fin]; linarith

/-- Coordinate directional derivatives of `U` are uniformly bounded in `C₀` by the spatial Fréchet
derivative bound of `kmRep U`. -/
private lemma norm_toZeroAtInftyCLM_besselLineDeriv_le_of_fderiv {s Mg : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hMg : 0 ≤ Mg)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ))
    (hgrad : ∀ x : CoordinateSpace d, ‖fderiv ℝ (kmRep (by linarith) U) x‖ ≤ Mg)
    (j : Fin d) (β : Fin M) :
    ‖toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith :
        Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1))
      (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β))‖ ≤ Mg := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := finrank_coord_lt hs0
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := finrank_coord_lt (by linarith)
  refine norm_zeroAtInfty_le hMg fun x ↦ ?_
  have hdiff : ∀ α : Fin M,
      HasFDerivAt (fun y ↦ toZeroAtInftyCLM hs' (U α) y) (besselFDerivCand hs1' (U α) x) x :=
    fun α ↦ hasFDerivAt_toZeroAtInftyCLM hs1' (U α) x
  have hpi : HasFDerivAt (kmRep hs0 U)
      (ContinuousLinearMap.pi fun α ↦ besselFDerivCand hs1' (U α) x) x :=
    hasFDerivAt_pi.mpr hdiff
  have hval : toZeroAtInftyCLM hs1'
      (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)) x =
      (fderiv ℝ (kmRep hs0 U) x (EuclideanSpace.single j (1 : ℝ))) β := by
    rw [← fderiv_toZeroAtInftyCLM_apply hs1' (U β) x (EuclideanSpace.single j (1 : ℝ)),
      (hdiff β).fderiv, hpi.fderiv, ContinuousLinearMap.pi_apply]
  rw [hval]
  calc ‖(fderiv ℝ (kmRep hs0 U) x (EuclideanSpace.single j (1 : ℝ))) β‖
      ≤ ‖fderiv ℝ (kmRep hs0 U) x (EuclideanSpace.single j (1 : ℝ))‖ :=
        norm_le_pi_norm _ β
    _ ≤ ‖fderiv ℝ (kmRep hs0 U) x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ (kmRep hs0 U) x‖ := by
        rw [norm_euclideanSpace_single_one, mul_one]
    _ ≤ Mg := hgrad x

/-- Uniform-in-`ε ∈ (0, 1]` matrix commutator estimate between `kmMollLiftCLM s ε` applied to
`kmApplyMatBessel` and `kmMatMulLp` applied to `kmMollLiftCLM s ε`. -/
private lemma exists_norm_commutator_kmApplyMatBessel_le {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
      (Ac : Matrix (Fin M) (Fin M) ℂ)
      (B : Fin M → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (V : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) (α : Fin M),
      ‖(kmMollLiftCLM s ε hε.1
          (kmApplyMatBessel (by linarith) Ac
            (fun p q ↦ inclusion (sub_le_self s zero_le_one) (B p q)) V α)).toLp -
        kmMatMulLp Ac
          (fun p q ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (B p q))
          (fun β ↦ (kmMollLiftCLM s ε hε.1 (V β)).toLp) α‖ ≤
        C * ∑ β : Fin M,
          (kmGradBound (by rw [finrank_euclideanSpace_fin]; linarith) (B α β) * ‖V β‖ +
            ‖toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith) (V β)‖ *
              ‖B α β‖) := by
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨C, hC0, hC⟩ := exists_norm_commutator_kmMollLiftCLM_le (E := CoordinateSpace d) hs1'
  refine ⟨C, hC0, fun ε hε Ac B V α ↦ ?_⟩
  have hstep1 : kmMollLiftCLM s ε hε.1
      (kmApplyMatBessel (by linarith) Ac (fun p q ↦ inclusion hle (B p q)) V α) =
      ∑ β : Fin M, (Ac α β • kmMollLiftCLM s ε hε.1 (V β) +
        kmMollLiftCLM s ε hε.1 (besselMul hs1' (inclusion hle (B α β)) (V β))) := by
    rw [kmApplyMatBessel_apply, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
  have hstep2 : (kmMollLiftCLM s ε hε.1
      (kmApplyMatBessel (by linarith) Ac (fun p q ↦ inclusion hle (B p q)) V α)).toLp =
      ∑ β : Fin M, (Ac α β • (kmMollLiftCLM s ε hε.1 (V β)).toLp +
        (kmMollLiftCLM s ε hε.1 (besselMul hs1' (inclusion hle (B α β)) (V β))).toLp) := by
    rw [hstep1, ← toLpₗᵢ_apply, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_add, map_smul, toLpₗᵢ_apply, toLpₗᵢ_apply]
  have hrew : (kmMollLiftCLM s ε hε.1
      (kmApplyMatBessel (by linarith) Ac (fun p q ↦ inclusion hle (B p q)) V α)).toLp -
      kmMatMulLp Ac (fun p q ↦ toZeroAtInftyCLM hs' (B p q))
        (fun β ↦ (kmMollLiftCLM s ε hε.1 (V β)).toLp) α =
      ∑ β : Fin M, ((kmMollLiftCLM s ε hε.1
        (besselMul hs1' (inclusion hle (B α β)) (V β))).toLp -
        c0MulLp (toZeroAtInftyCLM hs' (B α β)) (kmMollLiftCLM s ε hε.1 (V β)).toLp) := by
    rw [hstep2, kmMatMulLp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    abel
  rw [hrew, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  exact hC ε hε (B α β) (V β)

end AprioriHelpers

section AprioriBounds

variable {d M : ℕ}

/-- **Tame `C₀` and `H^{s - 1}` bounds on `∂_t U`** controlled solely by `(S, s, M₀, M_grad)`:
1. `‖dU α‖_{C₀} ≤ C_dt0` (independent of `‖U‖_{H^s}`), and
2. `‖dU α‖_{H^{s - 1}} ≤ C_dt1 * ∑ γ, ‖U γ‖` (linear in `‖U‖_{H^s}`). -/
theorem km_apriori_dtU_bounds (S : KmGlobalCoeff d M) {s M₀ Mg : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ Mg) :
    ∃ (C_dt0 C_dt1 : ℝ), 0 ≤ C_dt0 ∧ 0 ≤ C_dt1 ∧
      ∀ (U : Fin M → H^{s}(CoordinateSpace d, ℂ))
        (dU : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
        (∀ x : CoordinateSpace d, ‖kmRep (by linarith) U x‖ ≤ M₀) →
        (∀ x : CoordinateSpace d, ‖fderiv ℝ (kmRep (by linarith) U) x‖ ≤ Mg) →
        (∀ α, kmApplyMatBessel (by linarith) S.a0Const
            (kmMatBessel₀ S (by linarith)
              (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β))) dU α =
          kmVecBesselF S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
          kmMollFluxSub1 S hs 0 U α) →
        (∀ α, ‖toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith :
            Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1)) (dU α)‖ ≤ C_dt0) ∧
        (∀ α, ‖dU α‖ ≤ C_dt1 * ∑ γ : Fin M, ‖U γ‖) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨C_mul, hCmul0, hCmul⟩ :=
    PaperLib.Analysis.Pseudodifferential.exists_norm_besselMul_le_tame
      (E := CoordinateSpace d) hs1'
  choose C_F p_F hCF0 hCF using fun β : Fin M ↦
    exists_norm_besselCompS_le (E := CoordinateSpace d) hs1' (S.gF β)
  choose C_G p_G hCG0 hCG using fun (j : Fin d) (p q : Fin M) ↦
    exists_norm_besselCompS_le (E := CoordinateSpace d) hs1' (S.G j p q)
  choose C_inv p_inv hCinv0 hCinv using fun (p q : Fin M) ↦
    exists_norm_besselCompS_le (E := CoordinateSpace d) hs1' (S.gInv p q)
  set A_M : ℝ := 1 + (M : ℝ) * M₀
  have hAM_nn : 0 ≤ A_M := by positivity
  -- Uniform `C₀` bound for the PDE right-hand side `rhs β`
  set C_rhs0 : ℝ :=
    (∑ β : Fin M, SchwartzMap.seminorm ℝ 0 0 (S.gF β)) +
    ∑ j : Fin d, ∑ β : Fin M, ∑ γ : Fin M,
      (‖S.aConst j β γ‖ + SchwartzMap.seminorm ℝ 0 0 (S.G j β γ)) * Mg
  have hCrhs0_nn : 0 ≤ C_rhs0 := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (add_nonneg (norm_nonneg _) (apply_nonneg _ _)) hMg)
  set C_dt0 : ℝ :=
    (∑ α : Fin M, ∑ β : Fin M, (‖S.a0InvConst α β‖ + SchwartzMap.seminorm ℝ 0 0 (S.gInv α β))) *
      C_rhs0
  have hCdt0_nn : 0 ≤ C_dt0 := mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (norm_nonneg _) (apply_nonneg _ _))
    hCrhs0_nn
  -- Linear-in-`‖U‖_{H^s}` bound for `‖rhs β‖_{H^{s-1}}`
  set C_rhs1 : ℝ :=
    (∑ β : Fin M, C_F β * A_M ^ p_F β) +
    ∑ j : Fin d, ∑ β : Fin M, ∑ γ : Fin M,
      (‖S.aConst j β γ‖ * (2 * Real.pi) +
        C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.G j β γ) * (2 * Real.pi) +
          Mg * (C_G j β γ * A_M ^ p_G j β γ)))
  have hCrhs1_nn : 0 ≤ C_rhs1 := add_nonneg
    (Finset.sum_nonneg fun β _ ↦ mul_nonneg (hCF0 β) (pow_nonneg hAM_nn _))
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun γ _ ↦
      add_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
        (mul_nonneg hCmul0 (add_nonneg (mul_nonneg (apply_nonneg _ _) (by positivity))
          (mul_nonneg hMg (mul_nonneg (hCG0 j β γ) (pow_nonneg hAM_nn _))))))
  set C_dt1 : ℝ :=
    ∑ α : Fin M, ∑ β : Fin M,
      (‖S.a0InvConst α β‖ * C_rhs1 +
        C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.gInv α β) * C_rhs1 +
          C_rhs0 * (C_inv α β * A_M ^ p_inv α β)))
  have hCdt1_nn : 0 ≤ C_dt1 :=
    Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦
      add_nonneg (mul_nonneg (norm_nonneg _) hCrhs1_nn)
        (mul_nonneg hCmul0 (add_nonneg (mul_nonneg (apply_nonneg _ _) hCrhs1_nn)
          (mul_nonneg hCrhs0_nn (mul_nonneg (hCinv0 α β) (pow_nonneg hAM_nn _)))))
  refine ⟨C_dt0, C_dt1, hCdt0_nn, hCdt1_nn, fun U dU hU0 hUgrad hpde ↦ ?_⟩
  let U1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  let rhs : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦
    kmVecBesselF S hs1 U1 β - kmMollFluxSub1 S hs 0 U β
  let Dj : Fin d → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun j γ ↦
    besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U γ)
  set SU : ℝ := ∑ γ : Fin M, ‖U γ‖
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hU1_c0 (α : Fin M) : ‖toZeroAtInftyCLM hs1' (U1 α)‖ ≤ M₀ := by
    rw [show toZeroAtInftyCLM hs1' (U1 α) = toZeroAtInftyCLM hs' (U α) from
      toZeroAtInftyCLM_inclusion hs1' hle (U α)]
    refine norm_zeroAtInfty_le hM₀ fun x ↦ ?_
    exact (norm_le_pi_norm (kmRep hs0 U x) α).trans (hU0 x)
  have hU1_sum_c0 : 1 + ∑ α : Fin M, ‖toZeroAtInftyCLM hs1' (U1 α)‖ ≤ A_M := by
    have hsum : ∑ α : Fin M, ‖toZeroAtInftyCLM hs1' (U1 α)‖ ≤ (M : ℝ) * M₀ := by
      calc ∑ α : Fin M, ‖toZeroAtInftyCLM hs1' (U1 α)‖
          ≤ ∑ _α : Fin M, M₀ := Finset.sum_le_sum fun α _ ↦ hU1_c0 α
        _ = (M : ℝ) * M₀ := by simp
    linarith
  have hU1_sum_norm : ∑ γ : Fin M, ‖U1 γ‖ ≤ SU :=
    Finset.sum_le_sum fun γ _ ↦ norm_inclusion_apply_le hle (U γ)
  have hDj_c0 (j : Fin d) (γ : Fin M) : ‖toZeroAtInftyCLM hs1' (Dj j γ)‖ ≤ Mg :=
    norm_toZeroAtInftyCLM_besselLineDeriv_le_of_fderiv hs hMg U hUgrad j γ
  have hDj_norm (j : Fin d) (γ : Fin M) : ‖Dj j γ‖ ≤ 2 * Real.pi * ‖U γ‖ := by
    have hop : ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * Real.pi := by
      simpa [norm_euclideanSpace_single_one] using
        norm_besselLineDerivCLM_le (E := CoordinateSpace d) (F := ℂ) s
          (EuclideanSpace.single j (1 : ℝ))
    exact ((besselLineDerivCLM s _).le_opNorm (U γ)).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg (U γ)))
  have hU_le_SU (γ : Fin M) : ‖U γ‖ ≤ SU :=
    Finset.single_le_sum (f := fun δ : Fin M ↦ ‖U δ‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ γ)
  -- Invert `A₀(U)` in `H^{s - 1}`
  have hdU_eq : dU = kmApplyMatBessel hs1 S.a0InvConst (kmMatBesselInv S hs1 U1) rhs := by
    have h1 := kmApplyMatBessel_matInv_mat₀ S hs1 U1 dU
    have h2 : kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 U1) dU = rhs := funext hpde
    rw [h2] at h1
    exact h1.symm
  -- Uniform `C₀` bound on `rhs β`
  have hrhs_c0 (β : Fin M) : ‖toZeroAtInftyCLM hs1' (rhs β)‖ ≤ C_rhs0 := by
    refine norm_zeroAtInfty_le hCrhs0_nn fun x ↦ ?_
    have hev : toZeroAtInftyCLM hs1' (rhs β) x =
        toZeroAtInftyCLM hs1' (kmVecBesselF S hs1 U1 β) x -
          ∑ j : Fin d, ∑ γ : Fin M,
            (S.aConst j β γ + toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ) x) *
              toZeroAtInftyCLM hs1' (Dj j γ) x := by
      dsimp only [rhs]
      rw [map_sub, FunLike.coe_sub, Pi.sub_apply, kmMollFluxSub1_zero, map_sum,
        FunLike.coe_sum, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact toZeroAtInftyCLM_kmApplyMatBessel_apply hs1 (S.aConst j)
        (kmMatBessel S hs1 j U1) (Dj j) β x
    rw [hev]
    have hF_pt : ‖toZeroAtInftyCLM hs1' (kmVecBesselF S hs1 U1 β) x‖ ≤
        SchwartzMap.seminorm ℝ 0 0 (S.gF β) :=
      (norm_c0_apply_le _ x).trans (norm_toZeroAtInftyCLM_besselCompS_le hs1' (S.hG_F0 β) U1)
    have hF_le : SchwartzMap.seminorm ℝ 0 0 (S.gF β) ≤
        ∑ β' : Fin M, SchwartzMap.seminorm ℝ 0 0 (S.gF β') :=
      Finset.single_le_sum (f := fun β' : Fin M ↦ SchwartzMap.seminorm ℝ 0 0 (S.gF β'))
        (fun _ _ ↦ apply_nonneg _ _) (Finset.mem_univ β)
    have hFl_pt : ‖∑ j : Fin d, ∑ γ : Fin M,
        (S.aConst j β γ + toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ) x) *
          toZeroAtInftyCLM hs1' (Dj j γ) x‖ ≤
        ∑ j : Fin d, ∑ β' : Fin M, ∑ γ : Fin M,
          (‖S.aConst j β' γ‖ + SchwartzMap.seminorm ℝ 0 0 (S.G j β' γ)) * Mg := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hinner : ‖∑ γ : Fin M,
          (S.aConst j β γ + toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ) x) *
            toZeroAtInftyCLM hs1' (Dj j γ) x‖ ≤
          ∑ γ : Fin M, (‖S.aConst j β γ‖ + SchwartzMap.seminorm ℝ 0 0 (S.G j β γ)) * Mg := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
        rw [norm_mul]
        have h1 : ‖S.aConst j β γ + toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ) x‖ ≤
            ‖S.aConst j β γ‖ + SchwartzMap.seminorm ℝ 0 0 (S.G j β γ) :=
          (norm_add_le _ _).trans (add_le_add le_rfl
            ((norm_c0_apply_le _ x).trans
              (norm_toZeroAtInftyCLM_besselCompS_le hs1' (S.hG0 j β γ) U1)))
        have h2 : ‖toZeroAtInftyCLM hs1' (Dj j γ) x‖ ≤ Mg :=
          (norm_c0_apply_le _ x).trans (hDj_c0 j γ)
        exact mul_le_mul h1 h2 (norm_nonneg _)
          (add_nonneg (norm_nonneg _) (apply_nonneg _ _))
      exact hinner.trans (Finset.single_le_sum
        (f := fun β' : Fin M ↦ ∑ γ : Fin M,
          (‖S.aConst j β' γ‖ + SchwartzMap.seminorm ℝ 0 0 (S.G j β' γ)) * Mg)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (add_nonneg (norm_nonneg _) (apply_nonneg _ _)) hMg)
        (Finset.mem_univ β))
    exact (norm_sub_le _ _).trans (add_le_add (hF_pt.trans hF_le) hFl_pt)
  -- Linear `H^{s - 1}` bound on `rhs β`
  have hrhs_norm (β : Fin M) : ‖rhs β‖ ≤ C_rhs1 * SU := by
    dsimp only [rhs]
    have hF_bd : ‖kmVecBesselF S hs1 U1 β‖ ≤ (C_F β * A_M ^ p_F β) * SU := by
      refine (hCF β U1).trans ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hU1_sum_c0 _) (hCF0 β))
        hU1_sum_norm (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (mul_nonneg (hCF0 β) (pow_nonneg hAM_nn _))
    have hF_sum : C_F β * A_M ^ p_F β ≤ ∑ β' : Fin M, C_F β' * A_M ^ p_F β' :=
      Finset.single_le_sum (f := fun β' : Fin M ↦ C_F β' * A_M ^ p_F β')
        (fun β' _ ↦ mul_nonneg (hCF0 β') (pow_nonneg hAM_nn _)) (Finset.mem_univ β)
    have hFl_bd : ‖kmMollFluxSub1 S hs 0 U β‖ ≤
        (∑ j : Fin d, ∑ β' : Fin M, ∑ γ : Fin M,
          (‖S.aConst j β' γ‖ * (2 * Real.pi) +
            C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.G j β' γ) * (2 * Real.pi) +
              Mg * (C_G j β' γ * A_M ^ p_G j β' γ)))) * SU := by
      rw [kmMollFluxSub1_zero, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [kmApplyMatBessel_apply]
      have hinner : ‖∑ γ : Fin M, (S.aConst j β γ • Dj j γ +
          besselMul hs1' (kmMatBessel S hs1 j U1 β γ) (Dj j γ))‖ ≤
          (∑ γ : Fin M, (‖S.aConst j β γ‖ * (2 * Real.pi) +
            C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.G j β γ) * (2 * Real.pi) +
              Mg * (C_G j β γ * A_M ^ p_G j β γ)))) * SU := by
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
        have hconst : ‖S.aConst j β γ • Dj j γ‖ ≤ ‖S.aConst j β γ‖ * (2 * Real.pi) * SU := by
          rw [norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((hDj_norm j γ).trans (mul_le_mul_of_nonneg_left (hU_le_SU γ) (by positivity)))
            (norm_nonneg _)
        have hG_norm : ‖kmMatBessel S hs1 j U1 β γ‖ ≤ (C_G j β γ * A_M ^ p_G j β γ) * SU :=
          (hCG j β γ U1).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hU1_sum_c0 _) (hCG0 j β γ))
            hU1_sum_norm (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (mul_nonneg (hCG0 j β γ) (pow_nonneg hAM_nn _)))
        have hmul : ‖besselMul hs1' (kmMatBessel S hs1 j U1 β γ) (Dj j γ)‖ ≤
            C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.G j β γ) * (2 * Real.pi) +
              Mg * (C_G j β γ * A_M ^ p_G j β γ)) * SU := by
          refine (hCmul _ _).trans ?_
          have ht1 : ‖toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ)‖ * ‖Dj j γ‖ ≤
              SchwartzMap.seminorm ℝ 0 0 (S.G j β γ) * (2 * Real.pi) * SU := by
            rw [mul_assoc]
            exact mul_le_mul
              (norm_toZeroAtInftyCLM_besselCompS_le hs1' (S.hG0 j β γ) U1)
              ((hDj_norm j γ).trans (mul_le_mul_of_nonneg_left (hU_le_SU γ) (by positivity)))
              (norm_nonneg _) (apply_nonneg _ _)
          have ht2 : ‖toZeroAtInftyCLM hs1' (Dj j γ)‖ * ‖kmMatBessel S hs1 j U1 β γ‖ ≤
              Mg * (C_G j β γ * A_M ^ p_G j β γ) * SU := by
            rw [mul_assoc]
            exact mul_le_mul (hDj_c0 j γ) hG_norm (norm_nonneg _) hMg
          have hadd : ‖toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ)‖ * ‖Dj j γ‖ +
              ‖toZeroAtInftyCLM hs1' (Dj j γ)‖ * ‖kmMatBessel S hs1 j U1 β γ‖ ≤
              (SchwartzMap.seminorm ℝ 0 0 (S.G j β γ) * (2 * Real.pi) +
                Mg * (C_G j β γ * A_M ^ p_G j β γ)) * SU := by linarith
          exact (mul_le_mul_of_nonneg_left hadd hCmul0).trans_eq (by ring)
        exact ((norm_add_le _ _).trans (add_le_add hconst hmul)).trans_eq (by ring)
      have hle_j : ∑ γ : Fin M, (‖S.aConst j β γ‖ * (2 * Real.pi) +
            C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.G j β γ) * (2 * Real.pi) +
              Mg * (C_G j β γ * A_M ^ p_G j β γ))) ≤
          ∑ β' : Fin M, ∑ γ : Fin M, (‖S.aConst j β' γ‖ * (2 * Real.pi) +
            C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.G j β' γ) * (2 * Real.pi) +
              Mg * (C_G j β' γ * A_M ^ p_G j β' γ))) :=
        Finset.single_le_sum
          (f := fun β' : Fin M ↦ ∑ γ : Fin M, (‖S.aConst j β' γ‖ * (2 * Real.pi) +
            C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.G j β' γ) * (2 * Real.pi) +
              Mg * (C_G j β' γ * A_M ^ p_G j β' γ))))
          (fun _ _ ↦ Finset.sum_nonneg fun γ _ ↦
            add_nonneg (mul_nonneg (norm_nonneg _) (by positivity))
              (mul_nonneg hCmul0 (add_nonneg (mul_nonneg (apply_nonneg _ _) (by positivity))
                (mul_nonneg hMg (mul_nonneg (hCG0 j _ γ) (pow_nonneg hAM_nn _))))))
          (Finset.mem_univ β)
      exact hinner.trans (mul_le_mul_of_nonneg_right hle_j hSU_nn)
    exact ((norm_sub_le _ _).trans
      (add_le_add (hF_bd.trans (mul_le_mul_of_nonneg_right hF_sum hSU_nn)) hFl_bd)).trans_eq
      (by ring)
  constructor
  · -- Part 1: `‖toZeroAtInftyCLM hs1' (dU α)‖ ≤ C_dt0`
    intro α
    rw [hdU_eq]
    refine norm_zeroAtInfty_le hCdt0_nn fun x ↦ ?_
    rw [toZeroAtInftyCLM_kmApplyMatBessel_apply]
    have hinner : ‖∑ β : Fin M, (S.a0InvConst α β +
        toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 U1 α β) x) *
          toZeroAtInftyCLM hs1' (rhs β) x‖ ≤
        (∑ β : Fin M, (‖S.a0InvConst α β‖ + SchwartzMap.seminorm ℝ 0 0 (S.gInv α β))) * C_rhs0 := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
      rw [norm_mul]
      have h1 : ‖S.a0InvConst α β + toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 U1 α β) x‖ ≤
          ‖S.a0InvConst α β‖ + SchwartzMap.seminorm ℝ 0 0 (S.gInv α β) :=
        (norm_add_le _ _).trans (add_le_add le_rfl
          ((norm_c0_apply_le _ x).trans
            (norm_toZeroAtInftyCLM_besselCompS_le hs1' (S.hG_inv0 α β) U1)))
      have h2 : ‖toZeroAtInftyCLM hs1' (rhs β) x‖ ≤ C_rhs0 :=
        (norm_c0_apply_le _ x).trans (hrhs_c0 β)
      exact mul_le_mul h1 h2 (norm_nonneg _) (add_nonneg (norm_nonneg _) (apply_nonneg _ _))
    have hle_α : ∑ β : Fin M, (‖S.a0InvConst α β‖ + SchwartzMap.seminorm ℝ 0 0 (S.gInv α β)) ≤
        ∑ α' : Fin M, ∑ β : Fin M,
          (‖S.a0InvConst α' β‖ + SchwartzMap.seminorm ℝ 0 0 (S.gInv α' β)) :=
      Finset.single_le_sum
        (f := fun α' : Fin M ↦ ∑ β : Fin M,
          (‖S.a0InvConst α' β‖ + SchwartzMap.seminorm ℝ 0 0 (S.gInv α' β)))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (apply_nonneg _ _))
        (Finset.mem_univ α)
    exact hinner.trans (mul_le_mul_of_nonneg_right hle_α hCrhs0_nn)
  · -- Part 2: `‖dU α‖ ≤ C_dt1 * SU`
    intro α
    rw [hdU_eq, kmApplyMatBessel_apply]
    have hinner : ‖∑ β : Fin M, (S.a0InvConst α β • rhs β +
        besselMul hs1' (kmMatBesselInv S hs1 U1 α β) (rhs β))‖ ≤
        (∑ β : Fin M, (‖S.a0InvConst α β‖ * C_rhs1 +
          C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.gInv α β) * C_rhs1 +
            C_rhs0 * (C_inv α β * A_M ^ p_inv α β)))) * SU := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
      have h1 : ‖S.a0InvConst α β • rhs β‖ ≤ ‖S.a0InvConst α β‖ * C_rhs1 * SU := by
        rw [norm_smul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hrhs_norm β) (norm_nonneg _)
      have hinv_norm : ‖kmMatBesselInv S hs1 U1 α β‖ ≤ (C_inv α β * A_M ^ p_inv α β) * SU :=
        (hCinv α β U1).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hU1_sum_c0 _) (hCinv0 α β))
          hU1_sum_norm (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (mul_nonneg (hCinv0 α β) (pow_nonneg hAM_nn _)))
      have h2 : ‖besselMul hs1' (kmMatBesselInv S hs1 U1 α β) (rhs β)‖ ≤
          C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.gInv α β) * C_rhs1 +
            C_rhs0 * (C_inv α β * A_M ^ p_inv α β)) * SU := by
        refine (hCmul _ _).trans ?_
        have ht1 : ‖toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 U1 α β)‖ * ‖rhs β‖ ≤
            SchwartzMap.seminorm ℝ 0 0 (S.gInv α β) * C_rhs1 * SU := by
          rw [mul_assoc]
          exact mul_le_mul
            (norm_toZeroAtInftyCLM_besselCompS_le hs1' (S.hG_inv0 α β) U1)
            (hrhs_norm β) (norm_nonneg _) (apply_nonneg _ _)
        have ht2 : ‖toZeroAtInftyCLM hs1' (rhs β)‖ * ‖kmMatBesselInv S hs1 U1 α β‖ ≤
            C_rhs0 * (C_inv α β * A_M ^ p_inv α β) * SU := by
          rw [mul_assoc]
          exact mul_le_mul (hrhs_c0 β) hinv_norm (norm_nonneg _) hCrhs0_nn
        have hadd : ‖toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 U1 α β)‖ * ‖rhs β‖ +
            ‖toZeroAtInftyCLM hs1' (rhs β)‖ * ‖kmMatBesselInv S hs1 U1 α β‖ ≤
            (SchwartzMap.seminorm ℝ 0 0 (S.gInv α β) * C_rhs1 +
              C_rhs0 * (C_inv α β * A_M ^ p_inv α β)) * SU := by linarith
        exact (mul_le_mul_of_nonneg_left hadd hCmul0).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    have hle_α : ∑ β : Fin M, (‖S.a0InvConst α β‖ * C_rhs1 +
          C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.gInv α β) * C_rhs1 +
            C_rhs0 * (C_inv α β * A_M ^ p_inv α β))) ≤ C_dt1 :=
      Finset.single_le_sum
        (f := fun α' : Fin M ↦ ∑ β : Fin M, (‖S.a0InvConst α' β‖ * C_rhs1 +
          C_mul * (SchwartzMap.seminorm ℝ 0 0 (S.gInv α' β) * C_rhs1 +
            C_rhs0 * (C_inv α' β * A_M ^ p_inv α' β))))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          add_nonneg (mul_nonneg (norm_nonneg _) hCrhs1_nn)
            (mul_nonneg hCmul0 (add_nonneg (mul_nonneg (apply_nonneg _ _) hCrhs1_nn)
              (mul_nonneg hCrhs0_nn (mul_nonneg (hCinv0 _ _) (pow_nonneg hAM_nn _))))))
        (Finset.mem_univ α)
    exact hinner.trans (mul_le_mul_of_nonneg_right hle_α hSU_nn)

/-- Uniform-in-`ε > 0` Hermitian integration-by-parts bound on the `j`-th spatial flux inner
product `-(2 * ∑ α, Re ⟪J_ε U α, A_j(U) (J_ε ∂_j U) α⟫_{L²})`. -/
private lemma km_apriori_ibp_j_le (S : KmGlobalCoeff d M) {s Mg : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hMg : 0 ≤ Mg)
    (C_gj : Fin d → Fin M → Fin M → ℝ) (hCgj0 : ∀ j p q, 0 ≤ C_gj j p q)
    (hCgj : ∀ j p q (U : Fin M → H^{s}(CoordinateSpace d, ℂ)), 0 ≤ Mg →
      (∀ x, ‖fderiv ℝ (kmRep (by linarith) U) x‖ ≤ Mg) →
      kmGradBound (by rw [finrank_euclideanSpace_fin]; linarith)
        (kmMatBessel S (by linarith) j U p q) ≤ C_gj j p q * Mg)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ))
    (hUgrad : ∀ x, ‖fderiv ℝ (kmRep (by linarith) U) x‖ ≤ Mg)
    {ε : ℝ} (hε_pos : 0 < ε) (j : Fin d) :
    -(2 * ∑ α : Fin M, (⟪(kmMollCLM s ε (U α)).toLp,
        kmMatMulLp (S.aConst j)
          (fun p q ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
            (kmMatBessel S (by linarith) j U p q))
          (fun γ ↦ (kmMollLiftCLM s ε hε_pos
            (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U γ))).toLp) α⟫_ℂ).re) ≤
      (∑ α : Fin M, ∑ β : Fin M, C_gj j α β * Mg) * (∑ γ : Fin M, ‖U γ‖) ^ 2 := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  let uε : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
    (kmMollCLM s ε (U α)).toLp
  let Bj : Fin M → Fin M → C₀(CoordinateSpace d, ℂ) := fun α β ↦
    toZeroAtInftyCLM hs' (kmMatBessel S hs0 j U α β)
  let Dε : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun γ ↦
    (kmMollLiftCLM s ε hε_pos (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U γ))).toLp
  let vε : Fin M → H^{1}(CoordinateSpace d, ℂ) := fun β ↦ kmMollLiftToH1 s ε hε_pos (U β)
  set SU : ℝ := ∑ γ : Fin M, ‖U γ‖
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have huε_le_SU (α : Fin M) : ‖uε α‖ ≤ SU := by
    have hnorm : ‖uε α‖ ≤ ‖U α‖ := by
      dsimp only [uε]
      rw [BesselPotentialSpace.norm_toLp_eq]
      exact ((kmMollCLM s ε).le_opNorm (U α)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_kmMollCLM_le s ε))
    exact hnorm.trans (Finset.single_le_sum (f := fun δ : Fin M ↦ ‖U δ‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α))
  have hHerm_c : (S.aConst j).IsHermitian := by
    have h0 := S.hHerm j 0
    have heq : (Matrix.of fun α β ↦ S.aConst j α β + S.G j α β (kmStateEquiv M 0)) =
        S.aConst j := by
      ext α β; simp [S.hG0 j α β]
    rwa [heq] at h0
  have hHerm_B (x : CoordinateSpace d) :
      (Matrix.of fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0 j U α β) x).IsHermitian := by
    have heq : (Matrix.of fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel S hs0 j U α β) x) =
        (Matrix.of fun α β ↦ S.aConst j α β + S.G j α β (kmStateEquiv M (kmRep hs0 U x))) -
          S.aConst j := by
      ext α β
      simp only [Matrix.of_apply, Matrix.sub_apply, toZeroAtInftyCLM_kmMatBessel_apply]
      ring
    rw [heq]
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, S.hHerm j (kmRep hs0 U x), hHerm_c]
  have hibp := km_hermitian_ibp (d := d) (M := M) (s := s) (by linarith)
    hHerm_c hHerm_B j vε
  have hu_eq (β : Fin M) : (inclusion zero_le_one (vε β)).toLp = uε β :=
    inclusion_kmMollLiftToH1_toLp s ε hε_pos (U β)
  have hdu_fun : Dε = fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
      (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (vε β))).toLp :=
    funext fun β ↦ (lineDeriv_kmMollLiftToH1_toLp s ε hε_pos
      (EuclideanSpace.single j (1 : ℝ)) (U β)).symm
  have hibp' : -(2 * ∑ α : Fin M, (⟪uε α, kmMatMulLp (S.aConst j) Bj Dε α⟫_ℂ).re) =
      ∑ α : Fin M, ∑ β : Fin M, (⟪uε α,
        c0MulLp (toZeroAtInftyCLM hs1'
          (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ))
            (kmMatBessel S hs0 j U α β))) (uε β)⟫_ℂ).re := by
    have hsub : (∑ α : Fin M, (⟪uε α, kmMatMulLp (S.aConst j) Bj Dε α⟫_ℂ).re) =
        ∑ α : Fin M, (⟪(inclusion zero_le_one (vε α)).toLp,
          kmMatMulLp (S.aConst j) Bj
            (fun β ↦ (inclusion (sub_nonneg.mpr le_rfl)
              (besselLineDerivCLM 1 (EuclideanSpace.single j (1 : ℝ)) (vε β))).toLp) α⟫_ℂ).re := by
      rw [hdu_fun]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hu_eq α]
    rw [hsub]
    dsimp only [Bj]
    rw [hibp, neg_neg]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hu_eq α, hu_eq β]
  change -(2 * ∑ α : Fin M, (⟪uε α, kmMatMulLp (S.aConst j) Bj Dε α⟫_ℂ).re) ≤ _
  rw [hibp', Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  have hdBj_c0 : ‖toZeroAtInftyCLM hs1'
      (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ))
        (kmMatBessel S hs0 j U α β))‖ ≤ C_gj j α β * Mg := by
    refine norm_zeroAtInfty_le (mul_nonneg (hCgj0 j α β) hMg) fun x ↦ ?_
    rw [← fderiv_toZeroAtInftyCLM_apply hs1' _ x (EuclideanSpace.single j (1 : ℝ))]
    calc ‖fderiv ℝ (toZeroAtInftyCLM hs' (kmMatBessel S hs0 j U α β)) x
            (EuclideanSpace.single j (1 : ℝ))‖
        ≤ ‖fderiv ℝ (toZeroAtInftyCLM hs' (kmMatBessel S hs0 j U α β)) x‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (toZeroAtInftyCLM hs' (kmMatBessel S hs0 j U α β)) x‖ := by
          rw [norm_euclideanSpace_single_one, mul_one]
      _ ≤ kmGradBound hs1' (kmMatBessel S hs0 j U α β) :=
          norm_fderiv_toZeroAtInftyCLM_le_kmGradBound hs1' _ x
      _ ≤ C_gj j α β * Mg := hCgj j α β U hMg hUgrad
  have hre : (⟪uε α, c0MulLp (toZeroAtInftyCLM hs1'
      (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ))
        (kmMatBessel S hs0 j U α β))) (uε β)⟫_ℂ).re ≤
      ‖uε α‖ * (‖toZeroAtInftyCLM hs1'
        (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ))
          (kmMatBessel S hs0 j U α β))‖ * ‖uε β‖) :=
    (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_c0MulLp_le _ _) (norm_nonneg _)))
  calc (⟪uε α, c0MulLp _ (uε β)⟫_ℂ).re
      ≤ ‖uε α‖ * (‖toZeroAtInftyCLM hs1' _‖ * ‖uε β‖) := hre
    _ ≤ SU * ((C_gj j α β * Mg) * SU) :=
        mul_le_mul (huε_le_SU α)
          (mul_le_mul hdBj_c0 (huε_le_SU β) (norm_nonneg _) (mul_nonneg (hCgj0 j α β) hMg))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hSU_nn
    _ = C_gj j α β * Mg * SU ^ 2 := by ring

/-- Frozen-time uniform-in-`ε ∈ (0, 1]` tame bound on the PDE pairing
`2 * ∑ α, Re ⟪J_ε U α, A₀(U) (J_ε dU) α⟫_{L²}` via matrix commutators and Hermitian IBP. -/
private lemma km_apriori_term2_le (S : KmGlobalCoeff d M) {s M₀ Mg : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ Mg) :
    ∃ C_T2 : ℝ, 0 ≤ C_T2 ∧
      ∀ (U : Fin M → H^{s}(CoordinateSpace d, ℂ))
        (dU : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
        (∀ α, kmApplyMatBessel (by linarith) S.a0Const
            (kmMatBessel₀ S (by linarith)
              (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β))) dU α =
          kmVecBesselF S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
          kmMollFluxSub1 S hs 0 U α) →
        (∀ x, ‖kmRep (by linarith) U x‖ ≤ M₀) →
        (∀ x, ‖fderiv ℝ (kmRep (by linarith) U) x‖ ≤ Mg) →
        ∀ (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1),
          2 * (∑ α : Fin M, (⟪(kmMollCLM s ε (U α)).toLp,
              kmMatMulLp S.a0Const
                (fun p q ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
                  (kmMatBessel₀ S (by linarith) U p q))
                (fun β ↦ (kmMollLiftCLM s ε hε.1 (dU β)).toLp) α⟫_ℂ).re) ≤
            C_T2 * (∑ γ : Fin M, ‖U γ‖) ^ 2 := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨C_dt0, C_dt1, hCdt0, hCdt1, hdtU_bd⟩ := km_apriori_dtU_bounds S hs hM₀ hMg
  obtain ⟨C_cm, hCcm0, hCcm⟩ := exists_norm_commutator_kmApplyMatBessel_le (d := d) (M := M) hs
  choose C_g0 hCg00 hCg0 using fun (p q : Fin M) ↦
    exists_kmGradBound_besselCompS_le (E := CoordinateSpace d) hs1' (S.hG₀0 p q)
  choose C_gj hCgj0 hCgj using fun (j : Fin d) (p q : Fin M) ↦
    exists_kmGradBound_besselCompS_le (E := CoordinateSpace d) hs1' (S.hG0 j p q)
  choose C_m0 p_m0 hCm00 hCm0 using fun (p q : Fin M) ↦
    exists_norm_besselCompS_le (E := CoordinateSpace d) hs' (S.G₀ p q)
  choose C_mj p_mj hCmj0 hCmj using fun (j : Fin d) (p q : Fin M) ↦
    exists_norm_besselCompS_le (E := CoordinateSpace d) hs' (S.G j p q)
  choose C_F p_F hCF0 hCF using fun (α : Fin M) ↦
    exists_norm_besselCompS_le (E := CoordinateSpace d) hs' (S.gF α)
  set A_M : ℝ := 1 + (M : ℝ) * M₀
  have hAM_nn : 0 ≤ A_M := by positivity
  set K_cm0 : ℝ := C_cm * ∑ α : Fin M, ∑ β : Fin M,
    (C_g0 α β * Mg * C_dt1 + C_dt0 * (C_m0 α β * A_M ^ p_m0 α β))
  have hKcm0_nn : 0 ≤ K_cm0 := mul_nonneg hCcm0 (Finset.sum_nonneg fun α _ ↦
    Finset.sum_nonneg fun β _ ↦ add_nonneg
      (mul_nonneg (mul_nonneg (hCg00 α β) hMg) hCdt1)
      (mul_nonneg hCdt0 (mul_nonneg (hCm00 α β) (pow_nonneg hAM_nn _))))
  set K_F : ℝ := ∑ α : Fin M, C_F α * A_M ^ p_F α
  have hKF_nn : 0 ≤ K_F := Finset.sum_nonneg fun α _ ↦
    mul_nonneg (hCF0 α) (pow_nonneg hAM_nn _)
  set K_cmj : ℝ := ∑ j : Fin d, C_cm * ∑ α : Fin M, ∑ β : Fin M,
    (C_gj j α β * Mg * (2 * Real.pi) + Mg * (C_mj j α β * A_M ^ p_mj j α β))
  have hKcmj_nn : 0 ≤ K_cmj := Finset.sum_nonneg fun j _ ↦ mul_nonneg hCcm0
    (Finset.sum_nonneg fun α _ ↦ Finset.sum_nonneg fun β _ ↦ add_nonneg
      (mul_nonneg (mul_nonneg (hCgj0 j α β) hMg) (by positivity))
      (mul_nonneg hMg (mul_nonneg (hCmj0 j α β) (pow_nonneg hAM_nn _))))
  set K_ibp : ℝ := ∑ j : Fin d, ∑ α : Fin M, ∑ β : Fin M, C_gj j α β * Mg
  have hKibp_nn : 0 ≤ K_ibp := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦
    Finset.sum_nonneg fun β _ ↦ mul_nonneg (hCgj0 j α β) hMg
  set C_T2 : ℝ := 2 * (K_cm0 + K_F + K_cmj) + K_ibp
  have hCT2_nn : 0 ≤ C_T2 := add_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg hKcm0_nn hKF_nn) hKcmj_nn)) hKibp_nn
  refine ⟨C_T2, hCT2_nn, fun U dU hpde hU0 hUgrad ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let B₀ : Fin M → Fin M → C₀(CoordinateSpace d, ℂ) := fun α β ↦
    toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 U α β)
  let uε : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
    (kmMollCLM s ε (U α)).toLp
  let duε : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
    (kmMollLiftCLM s ε hε_pos (dU α)).toLp
  set SU : ℝ := ∑ γ : Fin M, ‖U γ‖
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hU_le_SU (γ : Fin M) : ‖U γ‖ ≤ SU :=
    Finset.single_le_sum (f := fun δ : Fin M ↦ ‖U δ‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ γ)
  have huε_le_SU (α : Fin M) : ‖uε α‖ ≤ SU := by
    have hn : ‖uε α‖ ≤ ‖U α‖ := by
      dsimp only [uε]
      rw [BesselPotentialSpace.norm_toLp_eq]
      exact ((kmMollCLM s ε).le_opNorm (U α)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_kmMollCLM_le s ε))
    exact hn.trans (hU_le_SU α)
  have hU_c0_sum : 1 + ∑ α : Fin M, ‖toZeroAtInftyCLM hs' (U α)‖ ≤ A_M := by
    have h1 (α : Fin M) : ‖toZeroAtInftyCLM hs' (U α)‖ ≤ M₀ :=
      norm_zeroAtInfty_le hM₀ fun x ↦ (norm_le_pi_norm (kmRep hs0 U x) α).trans (hU0 x)
    have hsum : ∑ α : Fin M, ‖toZeroAtInftyCLM hs' (U α)‖ ≤ (M : ℝ) * M₀ := by
      calc ∑ α : Fin M, ‖toZeroAtInftyCLM hs' (U α)‖
          ≤ ∑ _α : Fin M, M₀ := Finset.sum_le_sum fun α _ ↦ h1 α
        _ = (M : ℝ) * M₀ := by simp
    linarith
  obtain ⟨hdt0, hdt1⟩ := hdtU_bd U dU hU0 hUgrad hpde
  let U1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  let Dj : Fin d → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun j γ ↦
    besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U γ)
  let Bj : Fin d → Fin M → Fin M → C₀(CoordinateSpace d, ℂ) := fun j α β ↦
    toZeroAtInftyCLM hs' (kmMatBessel S hs0 j U α β)
  let Dε : Fin d → Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun j γ ↦
    (kmMollLiftCLM s ε hε_pos (Dj j γ)).toLp
  let comm₀ : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
    (kmMollLiftCLM s ε hε_pos
        (kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 U1) dU α)).toLp -
      kmMatMulLp S.a0Const B₀ duε α
  let Fε : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
    (kmMollLiftCLM s ε hε_pos (kmVecBesselF S hs1 U1 α)).toLp
  let commj : Fin d → Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun j α ↦
    (kmMollLiftCLM s ε hε_pos
        (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j U1) (Dj j) α)).toLp -
      kmMatMulLp (S.aConst j) (Bj j) (Dε j) α
  have hpde_lp (α : Fin M) :
      kmMatMulLp S.a0Const B₀ duε α =
        -comm₀ α + Fε α - ∑ j : Fin d, commj j α -
          ∑ j : Fin d, kmMatMulLp (S.aConst j) (Bj j) (Dε j) α := by
    let toL := BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ s 2
    have hlhs : (kmMollLiftCLM s ε hε_pos
        (kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 U1) dU α)).toLp =
        Fε α - ∑ j : Fin d, (kmMollLiftCLM s ε hε_pos
          (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j U1) (Dj j) α)).toLp := by
      have h0 := congrArg (fun w ↦ toL (kmMollLiftCLM s ε hε_pos w)) (hpde α)
      rw [map_sub, map_sub, kmMollFluxSub1_zero, map_sum, map_sum] at h0
      simpa only [toL, BesselPotentialSpace.toLpₗᵢ_apply] using h0
    dsimp only [comm₀, commj]
    rw [hlhs, Finset.sum_sub_distrib]
    abel
  have hcomm₀_bd (α : Fin M) : ‖comm₀ α‖ ≤
      C_cm * (∑ β : Fin M, (C_g0 α β * Mg * C_dt1 +
        C_dt0 * (C_m0 α β * A_M ^ p_m0 α β))) * SU := by
    have hinc : kmMatBessel₀ S hs1 U1 =
        fun p q ↦ inclusion hle (kmMatBessel₀ S hs0 U p q) := by
      funext p q; exact (inclusion_besselCompS hs1' hle (S.hG₀0 p q) U).symm
    have h1 : ‖comm₀ α‖ ≤ C_cm * ∑ β : Fin M,
        (kmGradBound hs1' (kmMatBessel₀ S hs0 U α β) * ‖dU β‖ +
          ‖toZeroAtInftyCLM hs1' (dU β)‖ * ‖kmMatBessel₀ S hs0 U α β‖) := by
      dsimp only [comm₀]; rw [hinc]
      exact hCcm ε hε S.a0Const (kmMatBessel₀ S hs0 U) dU α
    refine h1.trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) hCcm0
    have ha : kmGradBound hs1' (kmMatBessel₀ S hs0 U α β) * ‖dU β‖ ≤
        C_g0 α β * Mg * C_dt1 * SU := by
      have hgr : kmGradBound hs1' (kmMatBessel₀ S hs0 U α β) ≤ C_g0 α β * Mg :=
        hCg0 α β U hMg hUgrad
      calc kmGradBound hs1' (kmMatBessel₀ S hs0 U α β) * ‖dU β‖
          ≤ (C_g0 α β * Mg) * (C_dt1 * SU) :=
            mul_le_mul hgr (hdt1 β) (norm_nonneg _) (mul_nonneg (hCg00 α β) hMg)
        _ = C_g0 α β * Mg * C_dt1 * SU := by ring
    have hb : ‖toZeroAtInftyCLM hs1' (dU β)‖ * ‖kmMatBessel₀ S hs0 U α β‖ ≤
        C_dt0 * (C_m0 α β * A_M ^ p_m0 α β) * SU := by
      have hm : ‖kmMatBessel₀ S hs0 U α β‖ ≤ (C_m0 α β * A_M ^ p_m0 α β) * SU :=
        (hCm0 α β U).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hU_c0_sum _) (hCm00 α β))
          hSU_nn)
      calc ‖toZeroAtInftyCLM hs1' (dU β)‖ * ‖kmMatBessel₀ S hs0 U α β‖
          ≤ C_dt0 * ((C_m0 α β * A_M ^ p_m0 α β) * SU) :=
            mul_le_mul (hdt0 β) hm (norm_nonneg _) hCdt0
        _ = C_dt0 * (C_m0 α β * A_M ^ p_m0 α β) * SU := by ring
    linarith
  have hFε_bd (α : Fin M) : ‖Fε α‖ ≤ (C_F α * A_M ^ p_F α) * SU := by
    dsimp only [Fε]
    rw [kmVecBesselF_apply, ← inclusion_besselCompS hs1' hle (S.hG_F0 α) U,
      kmMollLiftCLM_inclusion, BesselPotentialSpace.norm_toLp_eq]
    refine (((kmMollCLM s ε).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_kmMollCLM_le s ε))).trans ?_
    exact (hCF α U).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hU_c0_sum _) (hCF0 α))
      hSU_nn)
  have hcommj_bd (j : Fin d) (α : Fin M) : ‖commj j α‖ ≤
      C_cm * (∑ β : Fin M, (C_gj j α β * Mg * (2 * Real.pi) +
        Mg * (C_mj j α β * A_M ^ p_mj j α β))) * SU := by
    have hinc : kmMatBessel S hs1 j U1 =
        fun p q ↦ inclusion hle (kmMatBessel S hs0 j U p q) := by
      funext p q; exact (inclusion_besselCompS hs1' hle (S.hG0 j p q) U).symm
    have h1 : ‖commj j α‖ ≤ C_cm * ∑ β : Fin M,
        (kmGradBound hs1' (kmMatBessel S hs0 j U α β) * ‖Dj j β‖ +
          ‖toZeroAtInftyCLM hs1' (Dj j β)‖ * ‖kmMatBessel S hs0 j U α β‖) := by
      dsimp only [commj]; rw [hinc]
      exact hCcm ε hε (S.aConst j) (kmMatBessel S hs0 j U) (Dj j) α
    refine h1.trans ?_
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ?_) hCcm0
    have hDj_n : ‖Dj j β‖ ≤ 2 * Real.pi * SU := by
      have hop : ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
          (EuclideanSpace.single j (1 : ℝ))‖ ≤ 2 * Real.pi := by
        simpa [norm_euclideanSpace_single_one] using
          norm_besselLineDerivCLM_le (E := CoordinateSpace d) (F := ℂ) s
            (EuclideanSpace.single j (1 : ℝ))
      exact (((besselLineDerivCLM s _).le_opNorm (U β)).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left (hU_le_SU β) (by positivity))
    have hDj_c : ‖toZeroAtInftyCLM hs1' (Dj j β)‖ ≤ Mg :=
      norm_toZeroAtInftyCLM_besselLineDeriv_le_of_fderiv hs hMg U hUgrad j β
    have ha : kmGradBound hs1' (kmMatBessel S hs0 j U α β) * ‖Dj j β‖ ≤
        C_gj j α β * Mg * (2 * Real.pi) * SU := by
      have hgr : kmGradBound hs1' (kmMatBessel S hs0 j U α β) ≤ C_gj j α β * Mg :=
        hCgj j α β U hMg hUgrad
      calc kmGradBound hs1' (kmMatBessel S hs0 j U α β) * ‖Dj j β‖
          ≤ (C_gj j α β * Mg) * (2 * Real.pi * SU) :=
            mul_le_mul hgr hDj_n (norm_nonneg _) (mul_nonneg (hCgj0 j α β) hMg)
        _ = C_gj j α β * Mg * (2 * Real.pi) * SU := by ring
    have hb : ‖toZeroAtInftyCLM hs1' (Dj j β)‖ * ‖kmMatBessel S hs0 j U α β‖ ≤
        Mg * (C_mj j α β * A_M ^ p_mj j α β) * SU := by
      have hm : ‖kmMatBessel S hs0 j U α β‖ ≤ (C_mj j α β * A_M ^ p_mj j α β) * SU :=
        (hCmj j α β U).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hU_c0_sum _) (hCmj0 j α β))
          hSU_nn)
      calc ‖toZeroAtInftyCLM hs1' (Dj j β)‖ * ‖kmMatBessel S hs0 j U α β‖
          ≤ Mg * ((C_mj j α β * A_M ^ p_mj j α β) * SU) :=
            mul_le_mul hDj_c hm (norm_nonneg _) hMg
        _ = Mg * (C_mj j α β * A_M ^ p_mj j α β) * SU := by ring
    linarith
  have hT2_split :
      2 * (∑ α : Fin M, (⟪uε α, kmMatMulLp S.a0Const B₀ duε α⟫_ℂ).re) =
        2 * (∑ α : Fin M, (⟪uε α, -comm₀ α + Fε α - ∑ j : Fin d, commj j α⟫_ℂ).re) +
          ∑ j : Fin d, -(2 * ∑ α : Fin M,
            (⟪uε α, kmMatMulLp (S.aConst j) (Bj j) (Dε j) α⟫_ℂ).re) := by
    have hα (α : Fin M) : (⟪uε α, kmMatMulLp S.a0Const B₀ duε α⟫_ℂ).re =
        (⟪uε α, -comm₀ α + Fε α - ∑ j : Fin d, commj j α⟫_ℂ).re -
          ∑ j : Fin d, (⟪uε α, kmMatMulLp (S.aConst j) (Bj j) (Dε j) α⟫_ℂ).re := by
      rw [hpde_lp α, inner_sub_right, Complex.sub_re, inner_sum, Complex.re_sum]
    simp_rw [hα, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  have hT2_rem :
      (∑ α : Fin M, (⟪uε α, -comm₀ α + Fε α - ∑ j : Fin d, commj j α⟫_ℂ).re) ≤
        (K_cm0 + K_F + K_cmj) * SU ^ 2 := by
    have hsplit : (∑ α : Fin M, (⟪uε α, -comm₀ α + Fε α - ∑ j : Fin d, commj j α⟫_ℂ).re) =
        (∑ α : Fin M, (⟪uε α, -comm₀ α⟫_ℂ).re) +
        (∑ α : Fin M, (⟪uε α, Fε α⟫_ℂ).re) +
        (∑ j : Fin d, ∑ α : Fin M, -(⟪uε α, commj j α⟫_ℂ).re) := by
      have h1 (α : Fin M) : (⟪uε α, -comm₀ α + Fε α - ∑ j : Fin d, commj j α⟫_ℂ).re =
          (⟪uε α, -comm₀ α⟫_ℂ).re + (⟪uε α, Fε α⟫_ℂ).re +
            ∑ j : Fin d, -(⟪uε α, commj j α⟫_ℂ).re := by
        rw [inner_sub_right, inner_add_right, Complex.sub_re, Complex.add_re,
          inner_sum, Complex.re_sum, Finset.sum_neg_distrib, sub_eq_add_neg]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1; exact Finset.sum_comm
    rw [hsplit]
    have hA : (∑ α : Fin M, (⟪uε α, -comm₀ α⟫_ℂ).re) ≤ K_cm0 * SU ^ 2 := by
      dsimp only [K_cm0]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      have hre : (⟪uε α, -comm₀ α⟫_ℂ).re ≤ ‖uε α‖ * ‖comm₀ α‖ := by
        simpa [norm_neg] using (Complex.re_le_norm _).trans (norm_inner_le_norm (uε α) (-comm₀ α))
      calc (⟪uε α, -comm₀ α⟫_ℂ).re
          ≤ ‖uε α‖ * ‖comm₀ α‖ := hre
        _ ≤ SU * (C_cm * (∑ β : Fin M, (C_g0 α β * Mg * C_dt1 +
              C_dt0 * (C_m0 α β * A_M ^ p_m0 α β))) * SU) :=
            mul_le_mul (huε_le_SU α) (hcomm₀_bd α) (norm_nonneg _) hSU_nn
        _ = C_cm * (∑ β : Fin M, (C_g0 α β * Mg * C_dt1 +
              C_dt0 * (C_m0 α β * A_M ^ p_m0 α β))) * SU ^ 2 := by ring
    have hB : (∑ α : Fin M, (⟪uε α, Fε α⟫_ℂ).re) ≤ K_F * SU ^ 2 := by
      dsimp only [K_F]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      have hre : (⟪uε α, Fε α⟫_ℂ).re ≤ ‖uε α‖ * ‖Fε α‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm (uε α) (Fε α))
      calc (⟪uε α, Fε α⟫_ℂ).re
          ≤ ‖uε α‖ * ‖Fε α‖ := hre
        _ ≤ SU * ((C_F α * A_M ^ p_F α) * SU) :=
            mul_le_mul (huε_le_SU α) (hFε_bd α) (norm_nonneg _) hSU_nn
        _ = C_F α * A_M ^ p_F α * SU ^ 2 := by ring
    have hC : (∑ j : Fin d, ∑ α : Fin M, -(⟪uε α, commj j α⟫_ℂ).re) ≤ K_cmj * SU ^ 2 := by
      dsimp only [K_cmj]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      have hre : -(⟪uε α, commj j α⟫_ℂ).re ≤ ‖uε α‖ * ‖commj j α‖ := by
        have habs : |(⟪uε α, commj j α⟫_ℂ).re| ≤ ‖uε α‖ * ‖commj j α‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (uε α) (commj j α))
        exact (neg_le_abs _).trans habs
      calc -(⟪uε α, commj j α⟫_ℂ).re
          ≤ ‖uε α‖ * ‖commj j α‖ := hre
        _ ≤ SU * (C_cm * (∑ β : Fin M, (C_gj j α β * Mg * (2 * Real.pi) +
              Mg * (C_mj j α β * A_M ^ p_mj j α β))) * SU) :=
            mul_le_mul (huε_le_SU α) (hcommj_bd j α) (norm_nonneg _) hSU_nn
        _ = C_cm * (∑ β : Fin M, (C_gj j α β * Mg * (2 * Real.pi) +
              Mg * (C_mj j α β * A_M ^ p_mj j α β))) * SU ^ 2 := by ring
    linarith
  have hT2_ibp :
      (∑ j : Fin d, -(2 * ∑ α : Fin M,
        (⟪uε α, kmMatMulLp (S.aConst j) (Bj j) (Dε j) α⟫_ℂ).re)) ≤ K_ibp * SU ^ 2 := by
    dsimp only [K_ibp]
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      km_apriori_ibp_j_le S hs hMg C_gj hCgj0 (fun j p q U hM hg ↦ hCgj j p q U hM hg)
        U hUgrad hε_pos j
  change 2 * (∑ α : Fin M, (⟪uε α, kmMatMulLp S.a0Const B₀ duε α⟫_ℂ).re) ≤ _
  rw [hT2_split]
  calc 2 * (∑ α : Fin M, (⟪uε α, -comm₀ α + Fε α - ∑ j : Fin d, commj j α⟫_ℂ).re) +
        ∑ j : Fin d, -(2 * ∑ α : Fin M,
          (⟪uε α, kmMatMulLp (S.aConst j) (Bj j) (Dε j) α⟫_ℂ).re)
      ≤ 2 * ((K_cm0 + K_F + K_cmj) * SU ^ 2) + K_ibp * SU ^ 2 := by linarith
    _ = C_T2 * SU ^ 2 := by dsimp only [C_T2]; ring

/-- **Uniform-in-`ε ∈ (0, 1]` tame differential inequality for the mollified `H^s` energy**
`E_ε(τ) = Re ⟨(J_ε U(τ)).toLp, A₀(U(τ)) (J_ε U(τ)).toLp⟩_{L²}`:
the growth constant `C_lin ≥ 0` depends ONLY on `(S, s, M₀, M_grad)` (completely independent of
`ε ∈ (0, 1]`, `T`, `U`, `dtU`). -/
theorem km_apriori_moll_energy_deriv_le (S : KmGlobalCoeff d M) {s M₀ Mg : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ Mg) :
    ∃ C_lin : ℝ, 0 ≤ C_lin ∧
      ∀ (T : ℝ) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
        (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
        (∀ t ∈ Set.Icc 0 T, ∀ α,
          HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
            (dtU t α) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T, ∀ α,
          kmApplyMatBessel (by linarith) S.a0Const
              (kmMatBessel₀ S (by linarith)
                (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)))
              (dtU t) α =
            kmVecBesselF S (by linarith)
              (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)) α -
            kmMollFluxSub1 S hs 0 (U t) α) →
        (∀ t ∈ Set.Icc 0 T, ∀ x, ‖kmRep (by linarith) (U t) x‖ ≤ M₀) →
        (∀ t ∈ Set.Icc 0 T, ∀ x,
          ‖fderiv ℝ (kmRep (by linarith) (U t)) x‖ ≤ Mg) →
        ∀ (ε : ℝ), ε ∈ Set.Ioc (0 : ℝ) 1 → ∀ t ∈ Set.Icc 0 T,
          ∃ dE : ℝ,
            HasDerivWithinAt (fun τ ↦ kmWeightedEnergy S.a0Const
                (fun α β ↦ toZeroAtInftyCLM (by rw [finrank_euclideanSpace_fin]; linarith)
                  (kmMatBessel₀ S (by linarith) (U τ) α β))
                (fun α ↦ (kmMollCLM s ε (U τ α)).toLp))
              dE (Set.Icc 0 T) t ∧
            dE ≤ C_lin * ∑ α : Fin M, ‖U t α‖ ^ 2 := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := finrank_coord_lt hs0
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := finrank_coord_lt (by linarith)
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨C_dt0, _, hCdt0, _, hdtU_bd⟩ := km_apriori_dtU_bounds S hs hM₀ hMg
  obtain ⟨C_T2, hCT2_nn, hT2_bd⟩ := km_apriori_term2_le S hs hM₀ hMg
  set Ceq : ℝ := ‖(kmStateEquiv M : (Fin M → ℂ) →L[ℝ] kmStateSpace M)‖
  have hCeq_nn : 0 ≤ Ceq := norm_nonneg _
  set K_dB : ℝ := ∑ α : Fin M, ∑ β : Fin M,
    SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq * ((M : ℝ) * C_dt0)
  have hKdB_nn : 0 ≤ K_dB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (apply_nonneg _ _) hCeq_nn) (mul_nonneg (Nat.cast_nonneg M) hCdt0)
  set C_lin : ℝ := (M : ℝ) * (K_dB + C_T2)
  have hClin_nn : 0 ≤ C_lin := mul_nonneg (Nat.cast_nonneg M) (add_nonneg hKdB_nn hCT2_nn)
  refine ⟨C_lin, hClin_nn, fun T U dtU hderiv hpde hU0 hUgrad ε hε t ht ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  let B₀ : ℝ → Fin M → Fin M → C₀(CoordinateSpace d, ℂ) := fun τ α β ↦
    toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U τ) α β)
  let uε : ℝ → Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun τ α ↦
    (kmMollCLM s ε (U τ α)).toLp
  let duε : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d)) := fun α ↦
    (kmMollLiftCLM s ε hε_pos (dtU t α)).toLp
  set SU : ℝ := ∑ γ : Fin M, ‖U t γ‖
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have huε_le_SU (α : Fin M) : ‖uε t α‖ ≤ SU := by
    have hn : ‖uε t α‖ ≤ ‖U t α‖ := by
      dsimp only [uε]
      rw [BesselPotentialSpace.norm_toLp_eq]
      exact ((kmMollCLM s ε).le_opNorm (U t α)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_kmMollCLM_le s ε))
    exact hn.trans (Finset.single_le_sum (f := fun δ : Fin M ↦ ‖U t δ‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α))
  obtain ⟨hdt0, _⟩ := hdtU_bd (U t) (dtU t) (hU0 t ht) (hUgrad t ht) (hpde t ht)
  have huε_deriv (α : Fin M) :
      HasDerivWithinAt (fun τ ↦ uε τ α) (duε α) (Set.Icc 0 T) t := by
    let L : H^{s - 1}(CoordinateSpace d, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
      ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ s 2
        ).toLinearIsometry.toContinuousLinearMap.comp (kmMollLiftCLM s ε hε_pos)).restrictScalars ℝ
    have hL_app (w : H^{s - 1}(CoordinateSpace d, ℂ)) :
        L w = (kmMollLiftCLM s ε hε_pos w).toLp := by
      simp [L, BesselPotentialSpace.toLpₗᵢ_apply]
    have h1 := L.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht α)
    rw [hL_app] at h1
    refine h1.congr (fun τ _ ↦ ?_) ?_
    · simp only [uε, Function.comp_apply, hL_app, kmMollLiftCLM_inclusion]
    · simp only [uε, Function.comp_apply, hL_app, kmMollLiftCLM_inclusion]
  choose dB₀ hdB₀_deriv hdB₀_bd using fun α β ↦
    exists_hasDerivWithinAt_toZeroAtInftyCLM_besselCompS hs1' hle (S.hG₀0 α β) (hderiv t ht)
  have hHerm0 (x : CoordinateSpace d) :
      (Matrix.of fun α β ↦ S.a0Const α β + B₀ t α β x).IsHermitian := by
    have hM : (Matrix.of fun α β ↦ S.a0Const α β + B₀ t α β x) =
        S.mat₀ (kmRep hs0 (U t) x) := by
      ext α β; simp only [Matrix.of_apply, KmGlobalCoeff.mat₀_apply, B₀]
      rw [toZeroAtInftyCLM_kmMatBessel₀_apply]
    rw [hM]; exact S.hHerm₀ _
  have hE_deriv := hasDerivWithinAt_kmWeightedEnergy S.a0Const hdB₀_deriv hHerm0 huε_deriv
  refine ⟨_, hE_deriv, ?_⟩
  have hT1 : (∑ α : Fin M, ∑ β : Fin M, (⟪uε t α, c0MulLp (dB₀ α β) (uε t β)⟫_ℂ).re) ≤
      K_dB * SU ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun β _ ↦ ?_
    have hre : (⟪uε t α, c0MulLp (dB₀ α β) (uε t β)⟫_ℂ).re ≤
        ‖uε t α‖ * (‖dB₀ α β‖ * ‖uε t β‖) :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_c0MulLp_le _ _) (norm_nonneg _)))
    have hsum_dt0 : ∑ γ : Fin M, ‖toZeroAtInftyCLM hs1' (dtU t γ)‖ ≤ (M : ℝ) * C_dt0 := by
      calc ∑ γ : Fin M, ‖toZeroAtInftyCLM hs1' (dtU t γ)‖
          ≤ ∑ _γ : Fin M, C_dt0 := Finset.sum_le_sum fun γ _ ↦ hdt0 γ
        _ = (M : ℝ) * C_dt0 := by simp
    have hdB_le : ‖dB₀ α β‖ ≤
        SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq * ((M : ℝ) * C_dt0) :=
      (hdB₀_bd α β).trans (mul_le_mul_of_nonneg_left hsum_dt0
        (mul_nonneg (apply_nonneg _ _) hCeq_nn))
    have hnn : 0 ≤ SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq * ((M : ℝ) * C_dt0) :=
      mul_nonneg (mul_nonneg (apply_nonneg _ _) hCeq_nn) (mul_nonneg (Nat.cast_nonneg M) hCdt0)
    calc (⟪uε t α, c0MulLp (dB₀ α β) (uε t β)⟫_ℂ).re
        ≤ ‖uε t α‖ * (‖dB₀ α β‖ * ‖uε t β‖) := hre
      _ ≤ SU * ((SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq * ((M : ℝ) * C_dt0)) * SU) :=
          mul_le_mul (huε_le_SU α)
            (mul_le_mul hdB_le (huε_le_SU β) (norm_nonneg _) hnn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hSU_nn
      _ = SchwartzMap.seminorm ℝ 0 1 (S.G₀ α β) * Ceq * ((M : ℝ) * C_dt0) * SU ^ 2 := by ring
  have hT2 : 2 * (∑ α : Fin M, (⟪uε t α, kmMatMulLp S.a0Const (B₀ t) duε α⟫_ℂ).re) ≤
      C_T2 * SU ^ 2 :=
    hT2_bd (U t) (dtU t) (hpde t ht) (hU0 t ht) (hUgrad t ht) ε hε
  have hsq : SU ^ 2 ≤ (M : ℝ) * ∑ α : Fin M, ‖U t α‖ ^ 2 :=
    sq_sum_fin_le fun α ↦ ‖U t α‖
  calc (∑ α : Fin M, ∑ β : Fin M, (⟪uε t α, c0MulLp (dB₀ α β) (uε t β)⟫_ℂ).re) +
        2 * (∑ α : Fin M, (⟪uε t α, kmMatMulLp S.a0Const (B₀ t) duε α⟫_ℂ).re)
      ≤ K_dB * SU ^ 2 + C_T2 * SU ^ 2 := add_le_add hT1 hT2
    _ = (K_dB + C_T2) * SU ^ 2 := by ring
    _ ≤ (K_dB + C_T2) * ((M : ℝ) * ∑ α : Fin M, ‖U t α‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (add_nonneg hKdB_nn hCT2_nn)
    _ = C_lin * ∑ α : Fin M, ‖U t α‖ ^ 2 := by dsimp only [C_lin]; ring

/-- **Tame A Priori `H^s` Energy Bound (Kato–Majda Continuation Estimate)**:
if `U` solves the globalized system `S` on `[0, T]` (`0 ≤ T`) and satisfies uniform bounds
`‖kmRep U x‖ ≤ M₀` and `‖fderiv (kmRep U) x‖ ≤ M_grad` on `[0, T] × ℝ^d`, then
`∑ α, ‖U t α‖² ≤ (S.C₀ / S.c₀) * (∑ α, ‖U 0 α‖²) * exp (K * t)`,
with exponential rate `K > 0` depending ONLY on `(S, s, M₀, M_grad)` (independent of `T, U`). -/
theorem exists_km_apriori_hs_bound (S : KmGlobalCoeff d M) {s M₀ Mg : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hM₀ : 0 ≤ M₀) (hMg : 0 ≤ Mg) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (T : ℝ) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
        (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
        0 ≤ T →
        ContinuousOn U (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ∀ α,
          HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
            (dtU t α) (Set.Icc 0 T) t) →
        (∀ t ∈ Set.Icc 0 T, ∀ α,
          kmApplyMatBessel (by linarith) S.a0Const
              (kmMatBessel₀ S (by linarith)
                (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)))
              (dtU t) α =
            kmVecBesselF S (by linarith)
              (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)) α -
            kmMollFluxSub1 S hs 0 (U t) α) →
        (∀ t ∈ Set.Icc 0 T, ∀ x, ‖kmRep (by linarith) (U t) x‖ ≤ M₀) →
        (∀ t ∈ Set.Icc 0 T, ∀ x,
          ‖fderiv ℝ (kmRep (by linarith) (U t)) x‖ ≤ Mg) →
        ∀ t ∈ Set.Icc 0 T,
          (∑ α : Fin M, ‖U t α‖ ^ 2) ≤
            (S.C₀ / S.c₀) * (∑ α : Fin M, ‖U 0 α‖ ^ 2) * Real.exp (K * t) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  obtain ⟨C_lin, hClin0, hderivE⟩ := km_apriori_moll_energy_deriv_le S hs hM₀ hMg
  set K : ℝ := (C_lin + 1) / S.c₀
  have hK_pos : 0 < K := div_pos (by linarith) S.hc₀
  refine ⟨K, hK_pos, fun T U dtU hT hU_cont hderiv hpde hU0 hUgrad ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ ∑ α : Fin M, ‖U τ α‖ ^ 2
  have hg_nn (τ : ℝ) : 0 ≤ g τ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    continuousOn_finsetSum Finset.univ fun α _ ↦
      ((continuousOn_pi.mp hU_cont α).norm).pow 2
  let Z : ℝ → ℝ := fun τ ↦ ∫ r in (0 : ℝ)..τ, g r
  have hZ0 : Z 0 = 0 := intervalIntegral.integral_same
  have hZ_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      HasDerivWithinAt Z (g t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_intervalIntegral_Icc hT hg_cont ht
  have hZ_cont : ContinuousOn Z (Set.Icc 0 T) :=
    fun t ht ↦ (hZ_deriv t ht).continuousWithinAt
  have hZ_nn (t : ℝ) (ht : t ∈ Set.Icc 0 T) : 0 ≤ Z t :=
    intervalIntegral.integral_nonneg ht.1 fun r _ ↦ hg_nn r
  -- Step 1: Integral inequality for `E_ε` on `[0, T]` for every `ε ∈ (0, 1]`
  have hEε_le (ε : ℝ) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      kmWeightedEnergy S.a0Const
          (fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U t) α β))
          (fun α ↦ (kmMollCLM s ε (U t α)).toLp) ≤
        kmWeightedEnergy S.a0Const
          (fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U 0) α β))
          (fun α ↦ (kmMollCLM s ε (U 0 α)).toLp) + C_lin * Z t := by
    let Eε : ℝ → ℝ := fun τ ↦ kmWeightedEnergy S.a0Const
      (fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U τ) α β))
      (fun α ↦ (kmMollCLM s ε (U τ α)).toLp)
    have hEε_d (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) :
        ∃ dE : ℝ, HasDerivWithinAt Eε dE (Set.Icc 0 T) τ ∧ dE ≤ C_lin * g τ :=
      hderivE T U dtU hderiv hpde hU0 hUgrad ε hε τ hτ
    have hEε_cont : ContinuousOn Eε (Set.Icc 0 T) :=
      fun τ hτ ↦ (hEε_d τ hτ).choose_spec.1.continuousWithinAt
    let Fε : ℝ → ℝ := fun τ ↦ Eε τ - C_lin * Z τ
    have hFε_cont : ContinuousOn Fε (Set.Icc 0 T) := hEε_cont.sub (continuousOn_const.mul hZ_cont)
    have hFε_0 : Fε 0 ≤ Eε 0 := by simp only [Fε, hZ0, mul_zero, sub_zero, le_rfl]
    have hgron := gronwall_of_hasDerivWithinAt (f := Fε) (δ := Eε 0) (K := 0) (ε := 0)
      hFε_cont hFε_0 (fun τ hτ ↦ by
        obtain ⟨dE, hdE, hle_dE⟩ := hEε_d τ ⟨hτ.1, hτ.2.le⟩
        refine ⟨dE - C_lin * g τ, hdE.sub ((hZ_deriv τ ⟨hτ.1, hτ.2.le⟩).const_mul C_lin), ?_⟩
        linarith) t ht
    simp only [gronwallBound_K0, sub_zero, Fε] at hgron
    linarith
  -- Step 2: Send `ε → 0⁺` to recover the unmollified energy inequality
  have hE_lim (τ : ℝ) :
      Tendsto (fun ε : ℝ ↦ kmWeightedEnergy S.a0Const
          (fun α β ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U τ) α β))
          (fun α ↦ (kmMollCLM s ε (U τ α)).toLp))
        (𝓝[>] (0 : ℝ)) (𝓝 (kmHsEnergy S hs (U τ))) := by
    rw [kmHsEnergy_apply]
    simp only [kmWeightedEnergy_apply]
    refine tendsto_finsetSum Finset.univ fun α _ ↦ ?_
    have hu_t (β : Fin M) : Tendsto (fun ε : ℝ ↦ (kmMollCLM s ε (U τ β)).toLp)
        (𝓝[>] (0 : ℝ)) (𝓝 (U τ β).toLp) := by
      simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
        (((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ s 2).continuous.tendsto _).comp
          (tendsto_kmMollCLM s (U τ β))).mono_left nhdsWithin_le_nhds
    have hmat_t : Tendsto (fun ε : ℝ ↦ kmMatMulLp S.a0Const
        (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U τ) p q))
        (fun β ↦ (kmMollCLM s ε (U τ β)).toLp) α)
        (𝓝[>] (0 : ℝ))
        (𝓝 (kmMatMulLp S.a0Const
          (fun p q ↦ toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U τ) p q))
          (fun β ↦ (U τ β).toLp) α)) := by
      simp only [kmMatMulLp_apply]
      refine tendsto_finsetSum Finset.univ fun β _ ↦ ?_
      have h1 := ((continuous_const_smul (S.a0Const α β)).tendsto _).comp (hu_t β)
      have h2 := ((c0MulLp (toZeroAtInftyCLM hs' (kmMatBessel₀ S hs0 (U τ) α β))).continuous.tendsto
        _).comp (hu_t β)
      exact h1.add h2
    exact (Complex.continuous_re.tendsto _).comp ((hu_t α).inner hmat_t)
  have hHsE_le (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      kmHsEnergy S hs (U t) ≤ kmHsEnergy S hs (U 0) + C_lin * Z t := by
    refine le_of_tendsto_of_tendsto (hE_lim t) ((hE_lim 0).add_const (C_lin * Z t)) ?_
    have hmem : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with ε hε
    exact hEε_le ε hε t ht
  -- Step 3: Coercivity + Gronwall on `Z`
  set ε₀ : ℝ := (S.C₀ / S.c₀) * g 0
  have hg_le_Z (t : ℝ) (ht : t ∈ Set.Icc 0 T) : g t ≤ K * Z t + ε₀ := by
    have h1 : S.c₀ * g t ≤ kmHsEnergy S hs (U t) := le_kmHsEnergy S hs (U t)
    have h2 : kmHsEnergy S hs (U 0) ≤ S.C₀ * g 0 := kmHsEnergy_le S hs (U 0)
    have h3 : S.c₀ * g t ≤ S.C₀ * g 0 + C_lin * Z t :=
      h1.trans ((hHsE_le t ht).trans (add_le_add h2 le_rfl))
    have h4 : S.c₀ * g t ≤ (C_lin + 1) * Z t + S.C₀ * g 0 := by
      nlinarith [hZ_nn t ht]
    have hdiv : g t ≤ ((C_lin + 1) * Z t + S.C₀ * g 0) / S.c₀ :=
      (le_div_iff₀' S.hc₀).mpr h4
    calc g t ≤ ((C_lin + 1) * Z t + S.C₀ * g 0) / S.c₀ := hdiv
      _ = K * Z t + ε₀ := by dsimp only [K, ε₀]; ring
  have hZ_gron := gronwall_of_hasDerivWithinAt (f := Z) (δ := 0) (K := K) (ε := ε₀)
    hZ_cont (by rw [hZ0]) (fun t ht ↦ ⟨g t, hZ_deriv t ⟨ht.1, ht.2.le⟩,
      hg_le_Z t ⟨ht.1, ht.2.le⟩⟩)
  intro t ht
  have hZt := hZ_gron t ht
  simp only [gronwallBound_of_K_ne_0 hK_pos.ne', sub_zero, zero_mul, zero_add] at hZt
  have hmul : K * Z t ≤ ε₀ * (Real.exp (K * t) - 1) := by
    calc K * Z t ≤ K * (ε₀ / K * (Real.exp (K * t) - 1)) :=
          mul_le_mul_of_nonneg_left hZt hK_pos.le
      _ = ε₀ * (Real.exp (K * t) - 1) := by field_simp [hK_pos.ne']
  calc g t ≤ K * Z t + ε₀ := hg_le_Z t ht
    _ ≤ ε₀ * (Real.exp (K * t) - 1) + ε₀ := add_le_add hmul le_rfl
    _ = (S.C₀ / S.c₀) * (∑ α : Fin M, ‖U 0 α‖ ^ 2) * Real.exp (K * t) := by
        dsimp only [ε₀, g]; ring

end AprioriBounds

end TauCeti
