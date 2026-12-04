module

public import PaperLib.Analysis.InnerProductSpace.NumericalRadiusIsometry.Basic

import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic

/-!
# Jordan `*-`Automorphism Structure and Bai–Hou Classification of Numerical-Radius Isometries

This module completes the Bai–Hou classification of surjective numerical-radius isometries on the
algebra `H →L[ℂ] H` of bounded linear operators on a complex Hilbert space `H`:

1. **Order-theoretic Jordan `*-`automorphism theorem**: orthogonal projections in `H →L[ℂ] H` are
   characterized as extreme points of the positive order interval `[0, 1]`, orthogonal projection
   pairs `P * Q = 0` are characterized by positivity of `1 - (P + Q)`, and density of simple Borel
   functions in `TauCeti.BoundedBorelFunction` promotes every unital `ℂ`-linear positivity
   bijection to a Jordan `*-`automorphism `Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A`.
2. **Unitary / antiunitary implementation of Jordan `*-`automorphisms**: minimal projections
   identify rank-one projections `rankOne ℂ u u`, off-diagonal Peirce decomposition splits `Ψ`
   globally into either unitary conjugation `A ↦ U A U⁻¹` or antiunitary-adjoint conjugation
   `A ↦ V A† V⁻¹`.
3. **Main Bai–Hou classification theorems and witnesses**: combining normalization
   (`ContinuousLinearMap.eq_smul_one_and_map_I_smul_one_of_numericalRadius_eq`),
   `ContinuousLinearMap.map_smul_and_adjoint_and_isPositive_of_normalized`, and Mazur–Ulam
   promotion (`ContinuousLinearMap.realLinearEquivOfNumericalRadiusDistEq`) yields both the
   `ℝ`-linear and nonlinear distance-preserving Bai–Hou theorems, accompanied by concrete positive
   and negative witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `ContinuousLinearMap.exists_unitary_or_antiunitary_of_realLinearEquiv_numericalRadius_eq`:
  every surjective `ℝ`-linear bijection on `H →L[ℂ] H` preserving `numericalRadius` is, up to a
  unimodular scalar `μ : ℂ`, either `A ↦ U A U⁻¹`, `A ↦ U A† U⁻¹`, `A ↦ V A V⁻¹`, or
  `A ↦ V A† V⁻¹` for a unitary `U : H ≃ₗᵢ[ℂ] H` or antiunitary `V : H ≃ₗᵢ⋆[ℂ] H`.
- `ContinuousLinearMap.exists_unitary_or_antiunitary_of_numericalRadius_dist_eq`:
  nonlinear Bai–Hou theorem via Mazur–Ulam for any surjection `Ψ` with `Ψ 0 = 0` preserving
  `(Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius`.
- `ContinuousLinearMap.conjFinTwo`,
  `ContinuousLinearMap.exists_antiunitary_numericalRadius_isometry_finTwo`,
  `ContinuousLinearMap.exists_surjective_not_numericalRadius_isometry_finTwo`:
  concrete `[Nontrivial]` antiunitary and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace (rankOne rankOne_apply adjoint_rankOne isStarProjection_rankOne_self
  isPositive_rankOne_self rankOne_comp_rankOne)

namespace ContinuousLinearMap

/-! ### Step 4: Jordan `*-`Automorphism Classification -/

section Step4

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator `P` with `0 ≤ P ≤ 1` is an orthogonal projection (`IsStarProjection P`) iff it is
an extreme point of the order interval `[0, 1]`. -/
private lemma isStarProjection_iff_order_extreme (P : H →L[ℂ] H) :
    IsStarProjection P ↔
      P.IsPositive ∧ (1 - P).IsPositive ∧
        ∀ Q : H →L[ℂ] H, Q.IsPositive → (P - Q).IsPositive → (1 - P - Q).IsPositive → Q = 0 := by
  constructor
  · intro hP
    have h1P : IsStarProjection (1 - P) :=
      ⟨by change (1 - P) * (1 - P) = 1 - P
          calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
            _ = 1 - P := by rw [hP.isIdempotentElem]; abel,
       (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hP.isSelfAdjoint⟩
    refine ⟨IsPositive.of_isStarProjection hP, IsPositive.of_isStarProjection h1P,
      fun Q hQ hPQ h1PQ ↦ ?_⟩
    have hQ_ker : ∀ u : H, (⟪u, Q u⟫_ℂ).re = 0 → Q u = 0 := fun u hu ↦ by
      refine ext_inner_left ℂ fun v ↦ ?_; rw [inner_zero_right]; by_contra hne
      set w : H := ⟪v, Q u⟫_ℂ • v
      have hwu : ⟪w, Q u⟫_ℂ = ((‖⟪v, Q u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_left, Complex.conj_mul', Complex.ofReal_pow]
      have huw : ⟪u, Q w⟫_ℂ = ((‖⟪v, Q u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hQ.isSymmetric.apply_clm u w, ← inner_conj_symm, hwu, Complex.conj_ofReal]
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ‖⟪v, Q u⟫_ℂ‖ ^ 2 + t ^ 2 * (⟪w, Q w⟫_ℂ).re := fun t ↦ by
        have hnn := hQ.re_inner_nonneg_right (u + (t : ℂ) • w)
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_right u (Q w) (t : ℂ), inner_smul_left w (Q u) (t : ℂ),
          inner_smul_left w ((t : ℂ) • Q w) (t : ℂ), inner_smul_right w (Q w) (t : ℂ),
          Complex.conj_ofReal, hwu, huw, RCLike.re_to_complex] at hnn
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hu, zero_add] at hnn; linarith
      set a : ℝ := ‖⟪v, Q u⟫_ℂ‖ ^ 2; set b : ℝ := (⟪w, Q w⟫_ℂ).re
      have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hb : 0 ≤ b := hQ.re_inner_nonneg_right w
      have hbp : 0 < b + 1 := by linarith
      have h1 : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b =
          -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by field_simp [hbp.ne']; ring
      linarith [hquad (-a / (b + 1)), show -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 < 0 from
        div_neg_of_neg_of_pos (by nlinarith) (sq_pos_of_pos hbp)]
    have hkill : ∀ {A : H →L[ℂ] H} {u : H}, (A - Q).IsPositive → A u = 0 → Q u = 0 :=
      fun {A u} hAQ hAu ↦ hQ_ker u (le_antisymm (by
        have hle := hAQ.re_inner_nonneg_right u
        rw [sub_apply, hAu, zero_sub, inner_neg_right, RCLike.re_to_complex,
          Complex.neg_re] at hle; linarith) (hQ.re_inner_nonneg_right u))
    ext x
    have hQ1 : Q (P x) = 0 := hkill h1PQ (by
      simpa [mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x)
        (show (1 - P) * P = 0 by rw [sub_mul, one_mul, hP.isIdempotentElem, sub_self]))
    have hQ2 : Q ((1 - P) x) = 0 := hkill hPQ (by
      simpa [mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x)
        (show P * (1 - P) = 0 by rw [mul_sub, mul_one, hP.isIdempotentElem, sub_self]))
    rw [show x = P x + (1 - P) x by simp, map_add, hQ1, hQ2, add_zero, zero_apply]
  · rintro ⟨hP, h1P, hext⟩
    have hP_sa : IsSelfAdjoint P := hP.isSelfAdjoint
    have h1P_sa : IsSelfAdjoint (1 - P) := (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hP_sa
    have hconj : ∀ {A B : H →L[ℂ] H}, A.IsPositive → IsSelfAdjoint B → (B * A * B).IsPositive :=
      fun {A B} hA hB ↦ by have h := hA.adjoint_conj B; rwa [hB.adjoint_eq] at h
    let Q₁ : H →L[ℂ] H := P * (1 - P) * P; let Q₂ : H →L[ℂ] H := (1 - P) * P * (1 - P)
    have hQ₁ : Q₁.IsPositive := hconj h1P hP_sa
    have hQ₂ : Q₂.IsPositive := hconj hP h1P_sa
    have hP3 : (P * P * P).IsPositive := hconj hP hP_sa
    have h1P3 : ((1 - P) * (1 - P) * (1 - P)).IsPositive := hconj h1P h1P_sa
    have hQ₁0 : Q₁ = 0 := hext Q₁ hQ₁
      ((show P - Q₁ = Q₂ + Q₁ + P * P * P by dsimp [Q₁, Q₂]; noncomm_ring) ▸ (hQ₂.add hQ₁).add hP3)
      ((show 1 - P - Q₁ = Q₂ + Q₂ + (1 - P) * (1 - P) * (1 - P) by dsimp [Q₁, Q₂]; noncomm_ring) ▸
        (hQ₂.add hQ₂).add h1P3)
    have hQ₂0 : Q₂ = 0 := hext Q₂ hQ₂
      ((show P - Q₂ = Q₁ + Q₁ + P * P * P by dsimp [Q₁, Q₂]; noncomm_ring) ▸ (hQ₁.add hQ₁).add hP3)
      ((show 1 - P - Q₂ = Q₁ + Q₂ + (1 - P) * (1 - P) * (1 - P) by dsimp [Q₁, Q₂]; noncomm_ring) ▸
        (hQ₁.add hQ₂).add h1P3)
    refine ⟨?_, hP_sa⟩
    change P * P = P
    have hsum : P - P * P = Q₁ + Q₂ := by dsimp [Q₁, Q₂]; noncomm_ring
    rw [hQ₁0, hQ₂0, add_zero] at hsum; exact (sub_eq_zero.mp hsum).symm

/-- Two orthogonal projections `P, Q` have `P * Q = 0` iff `(1 - (P + Q)).IsPositive`. -/
private lemma isStarProjection_mul_eq_zero_iff {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q = 0 ↔ (1 - (P + Q)).IsPositive := by
  constructor
  · intro hPQ
    have hQP : Q * P = 0 := by
      have := congrArg star hPQ
      rwa [star_mul, star_zero, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at this
    refine IsPositive.of_isStarProjection
      ⟨?_, (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub (hP.isSelfAdjoint.add hQ.isSelfAdjoint)⟩
    change (1 - (P + Q)) * (1 - (P + Q)) = 1 - (P + Q)
    calc (1 - (P + Q)) * (1 - (P + Q))
        = 1 - 2 • P - 2 • Q + P * P + P * Q + Q * P + Q * Q := by noncomm_ring
      _ = 1 - (P + Q) := by rw [hP.isIdempotentElem, hQ.isIdempotentElem, hPQ, hQP]; abel
  · intro h1PQ; ext x
    have hQx : (1 - Q) (Q x) = 0 := by
      simpa [mul_def] using congrArg (fun T : H →L[ℂ] H ↦ T x)
        (show (1 - Q) * Q = 0 by rw [sub_mul, one_mul, hQ.isIdempotentElem, sub_self])
    have hnn := h1PQ.re_inner_nonneg_right (Q x)
    rw [show (1 - (P + Q)) (Q x) = (1 - Q) (Q x) - P (Q x) by simp [sub_eq_add_neg]; abel,
      hQx, zero_sub, inner_neg_right, RCLike.re_to_complex, Complex.neg_re] at hnn
    have hnorm : (⟪Q x, P (Q x)⟫_ℂ).re = ‖P (Q x)‖ ^ 2 := by
      have hP2 : P (P (Q x)) = P (Q x) :=
        congrArg (fun T : H →L[ℂ] H ↦ T (Q x)) hP.isIdempotentElem
      conv_lhs => rw [← hP2, ← hP.isSelfAdjoint.isSymmetric.apply_clm]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (P (Q x))
    rw [hnorm] at hnn
    simpa [mul_def] using norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

omit [CompleteSpace H] in
/-- Squaring a finite linear combination of mutually orthogonal idempotents. -/
private lemma finset_sum_orth_idem_sq {s : Finset ℂ} (P : ℂ → (H →L[ℂ] H))
    (hidem : ∀ c ∈ s, P c * P c = P c)
    (horth : ∀ c₁ ∈ s, ∀ c₂ ∈ s, c₁ ≠ c₂ → P c₁ * P c₂ = 0) :
    (∑ c ∈ s, c • P c) * (∑ c ∈ s, c • P c) = ∑ c ∈ s, (c * c) • P c := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c₁ hc₁ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single c₁]
  · rw [smul_mul_smul_comm, hidem c₁ hc₁]
  · intro c₂ hc₂ hne; rw [smul_mul_smul_comm, horth c₁ hc₁ c₂ hc₂ hne.symm, smul_zero]
  · intro hc₁'; exact absurd hc₁ hc₁'

/-- Every unital `ℂ`-linear `*-`bijection preserving positivity is a Jordan `*-`automorphism. -/
private lemma jordan_automorphism_of_order_iso
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hw : ∀ A, (Ψ A).numericalRadius = A.numericalRadius)
    (h1 : Ψ 1 = 1)
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hpos : ∀ A : H →L[ℂ] H, (Ψ A).IsPositive ↔ A.IsPositive) :
    (∀ P : H →L[ℂ] H, IsStarProjection (Ψ P) ↔ IsStarProjection P) ∧
    (∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A) := by
  have hΨ_cont : Continuous Ψ :=
    AddMonoidHomClass.continuous_of_bound Ψ 2 fun A ↦ by
      calc ‖Ψ A‖ ≤ 2 * (Ψ A).numericalRadius := (Ψ A).opNorm_le_two_mul_numericalRadius
        _ = 2 * A.numericalRadius := by rw [hw A]
        _ ≤ 2 * ‖A‖ := by gcongr; exact A.numericalRadius_le_opNorm
  have hproj : ∀ P : H →L[ℂ] H, IsStarProjection (Ψ P) ↔ IsStarProjection P := fun P ↦ by
    rw [isStarProjection_iff_order_extreme, isStarProjection_iff_order_extreme,
      hpos P, show (1 - Ψ P).IsPositive ↔ (1 - P).IsPositive by rw [← hpos (1 - P), map_sub, h1]]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h Q hQ hPQ h1PQ ↦ ?_,
      fun h Q hQ hPQ h1PQ ↦ ?_⟩
    · exact Ψ.injective ((h (Ψ Q) ((hpos Q).mpr hQ)
        (by rw [← map_sub]; exact (hpos _).mpr hPQ)
        (by rw [← h1, ← map_sub, ← map_sub]; exact (hpos _).mpr h1PQ)).trans (map_zero Ψ).symm)
    · set R : H →L[ℂ] H := Ψ.symm Q; have hR_eq : Ψ R = Q := Ψ.apply_symm_apply Q
      have hR0 : R = 0 := h R ((hpos R).mp (hR_eq.symm ▸ hQ))
        ((hpos _).mp (by rw [map_sub, hR_eq]; exact hPQ))
        ((hpos _).mp (by rw [map_sub, map_sub, h1, hR_eq]; exact h1PQ))
      rw [← hR_eq, hR0, map_zero]
  have horth : ∀ {P Q : H →L[ℂ] H}, IsStarProjection P → IsStarProjection Q →
      P * Q = 0 → Ψ P * Ψ Q = 0 := fun hP hQ hPQ ↦ by
    rw [isStarProjection_mul_eq_zero_iff ((hproj _).mpr hP) ((hproj _).mpr hQ),
      ← h1, ← map_add, ← map_sub, hpos]
    exact (isStarProjection_mul_eq_zero_iff hP hQ).mp hPQ
  have hsq_sa : ∀ A : H →L[ℂ] H, IsSelfAdjoint A → Ψ (A * A) = Ψ A * Ψ A := fun A hA ↦ by
    have : IsStarNormal A := hA.isStarNormal
    have hBorel : ∀ f : TauCeti.BoundedBorelFunction (spectrum ℂ A),
        Ψ (A.borelCalculus f * A.borelCalculus f) =
          Ψ (A.borelCalculus f) * Ψ (A.borelCalculus f) := fun f ↦ by
      induction f using TauCeti.BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
      | hp =>
        have hcont : Continuous A.borelCalculus := by
          rw [← A.integral_spectralPVM]; exact A.spectralPVM.continuous_integral
        exact isClosed_eq (hΨ_cont.comp (hcont.mul hcont))
          ((hΨ_cont.comp hcont).mul (hΨ_cont.comp hcont))
      | ih s =>
        rw [← A.integral_spectralPVM, A.spectralPVM.integral_ofSimpleFunc s]
        let PVM := A.spectralPVM
        let Pf : ℂ → (H →L[ℂ] H) := fun c ↦ PVM.proj (s ⁻¹' {c}) (s.measurableSet_fiber c)
        have hP_proj : ∀ c ∈ s.range, IsStarProjection (Pf c) :=
          fun c _ ↦ ⟨PVM.proj_idem _ _, PVM.isSelfAdjoint_proj _ _⟩
        have hP_orth : ∀ c₁ ∈ s.range, ∀ c₂ ∈ s.range, c₁ ≠ c₂ → Pf c₁ * Pf c₂ = 0 :=
          fun c₁ _ c₂ _ hne ↦ by
            rw [PVM.proj_inter, PVM.proj_congr (show s ⁻¹' {c₁} ∩ s ⁻¹' {c₂} = ∅ by
              ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
                Set.mem_empty_iff_false, iff_false, not_and]
              exact fun h1' h2' ↦ hne (h1'.symm.trans h2')) _ MeasurableSet.empty, PVM.proj_empty]
        have hL := finset_sum_orth_idem_sq Pf (fun c hc ↦ (hP_proj c hc).isIdempotentElem) hP_orth
        have hR := finset_sum_orth_idem_sq (fun c ↦ Ψ (Pf c))
          (fun c hc ↦ ((hproj _).mpr (hP_proj c hc)).isIdempotentElem)
          (fun c₁ hc₁ c₂ hc₂ hne ↦ horth (hP_proj c₁ hc₁) (hP_proj c₂ hc₂)
            (hP_orth c₁ hc₁ c₂ hc₂ hne))
        simp_rw [map_sum, hsmul] at hR ⊢
        rw [hL, map_sum, hR]; exact Finset.sum_congr rfl fun c _ ↦ hsmul (c * c) _
    simpa [A.borelCalculus_restrict_id] using hBorel (TauCeti.BoundedBorelFunction.ofContinuousMap
      ((ContinuousMap.id ℂ).restrict (spectrum ℂ A)))
  have hpol : ∀ {X Y : H →L[ℂ] H}, Ψ (X * X) = Ψ X * Ψ X → Ψ (Y * Y) = Ψ Y * Ψ Y →
      Ψ ((X + Y) * (X + Y)) = Ψ (X + Y) * Ψ (X + Y) →
      Ψ (X * Y + Y * X) = Ψ X * Ψ Y + Ψ Y * Ψ X := fun {X Y} hX hY hXY ↦ by
    have hL : Ψ ((X + Y) * (X + Y)) = Ψ X * Ψ X + Ψ Y * Ψ Y + Ψ (X * Y + Y * X) := by
      rw [show (X + Y) * (X + Y) = X * X + Y * Y + (X * Y + Y * X) by noncomm_ring,
        map_add, map_add, hX, hY]
    have hR : Ψ (X + Y) * Ψ (X + Y) = Ψ X * Ψ X + Ψ Y * Ψ Y + (Ψ X * Ψ Y + Ψ Y * Ψ X) := by
      rw [map_add]; noncomm_ring
    exact add_left_cancel (hL.symm.trans (hXY.trans hR))
  have hsq_all : ∀ A : H →L[ℂ] H, Ψ (A * A) = Ψ A * Ψ A := fun A ↦ by
    obtain ⟨G, K, hG, hK, hA_eq, _⟩ := exists_isSelfAdjoint_cartesian_decomp A
    have hGK := hpol (hsq_sa G hG) (hsq_sa K hK) (hsq_sa (G + K) (hG.add hK))
    have hexp : ∀ X Y : H →L[ℂ] H, (X + Complex.I • Y) * (X + Complex.I • Y) =
        X * X - Y * Y + Complex.I • (X * Y + Y * X) := fun X Y ↦ by
      rw [add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
        smul_smul, Complex.I_mul_I, neg_one_smul, smul_add]; abel
    rw [hA_eq, hexp G K, map_add, map_sub, hsmul, hsq_sa G hG, hsq_sa K hK, hGK, map_add, hsmul,
      hexp (Ψ G) (Ψ K)]
  exact ⟨hproj, fun A B ↦ hpol (hsq_all A) (hsq_all B) (hsq_all (A + B))⟩

omit [CompleteSpace H] in
private lemma rankOne_self_ne_zero {u : H} (hu : ‖u‖ = 1) : rankOne ℂ u u ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (fun T : H →L[ℂ] H ↦ T u) h0
  rw [rankOne_apply, inner_self_eq_norm_sq_to_K, hu, zero_apply] at h1
  norm_num at h1; rw [h1, norm_zero] at hu; norm_num at hu

private lemma isStarProjection_minimal_iff_rankOne (P : H →L[ℂ] H) (hP : IsStarProjection P)
    (hP0 : P ≠ 0) :
    (∀ Q : H →L[ℂ] H, IsStarProjection Q → (P - Q).IsPositive → Q = 0 ∨ Q = P) ↔
      ∃ u : H, ‖u‖ = 1 ∧ P = rankOne ℂ u u := by
  constructor
  · intro hmin
    have ⟨v, hv⟩ : ∃ v : H, P v ≠ 0 := by by_contra hall; push Not at hall; exact hP0 (ext hall)
    set u : H := (‖P v‖⁻¹ : ℂ) • P v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hu_mem : P u = u := by
      rw [map_smul]; congr 1; exact congrArg (fun T : H →L[ℂ] H ↦ T v) hP.isIdempotentElem
    set Q : H →L[ℂ] H := rankOne ℂ u u
    have hQ : IsStarProjection Q := isStarProjection_rankOne_self hu_norm
    have hPQ_mul : P * Q = Q := by ext z; simp [mul_def, Q, rankOne_apply, hu_mem]
    have hQP_mul : Q * P = Q := by
      have := congrArg star hPQ_mul
      rwa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at this
    have hPQ : (P - Q).IsPositive := IsPositive.of_isStarProjection
      ⟨by change (P - Q) * (P - Q) = P - Q
          calc (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
            _ = P - Q := by rw [hP.isIdempotentElem, hPQ_mul, hQP_mul, hQ.isIdempotentElem]; abel,
       hP.isSelfAdjoint.sub hQ.isSelfAdjoint⟩
    exact ⟨u, hu_norm, ((hmin Q hQ hPQ).resolve_left (rankOne_self_ne_zero hu_norm)).symm⟩
  · rintro ⟨u, hu_norm, rfl⟩ Q hQ hPQ
    have hu_inner : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
    have hQ_orth : ∀ z : H, ⟪u, z⟫_ℂ = 0 → Q z = 0 := fun z hz ↦ by
      have hnn := hPQ.re_inner_nonneg_right z
      rw [sub_apply, rankOne_apply, hz, zero_smul, zero_sub, inner_neg_right,
        RCLike.re_to_complex, Complex.neg_re] at hnn
      have hnorm : (⟪z, Q z⟫_ℂ).re = ‖Q z‖ ^ 2 := by
        have hQ2 : Q (Q z) = Q z := congrArg (fun T : H →L[ℂ] H ↦ T z) hQ.isIdempotentElem
        conv_lhs => rw [← hQ2, ← hQ.isSelfAdjoint.isSymmetric.apply_clm]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (Q z)
      rw [hnorm] at hnn
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    have hQP : Q = Q * rankOne ℂ u u := by
      ext z
      have hz0 := hQ_orth (z - ⟪u, z⟫_ℂ • u)
        (by rw [inner_sub_right, inner_smul_right, hu_inner, mul_one, sub_self])
      rw [map_sub, map_smul, sub_eq_zero] at hz0; simpa [mul_def, rankOne_apply] using hz0
    have hPQ_eq : rankOne ℂ u u * Q = Q := by
      have := congrArg star hQP
      rw [star_mul, hQ.isSelfAdjoint.star_eq,
        (isStarProjection_rankOne_self hu_norm).isSelfAdjoint.star_eq] at this; exact this.symm
    set c : ℂ := ⟪u, Q u⟫_ℂ
    have hc : c • u = Q u := by
      simpa [c, mul_def, rankOne_apply] using congrArg (fun T : H →L[ℂ] H ↦ T u) hPQ_eq
    have hc2 : c * c = c := by
      have hQ2 := congrArg (fun T : H →L[ℂ] H ↦ T u) hQ.isIdempotentElem
      rw [mul_def, comp_apply, ← hc, map_smul, ← hc, smul_smul] at hQ2
      rcases smul_eq_zero.mp (show (c * c - c) • u = 0 by rw [sub_smul, hQ2, sub_self]) with h | h
      · exact sub_eq_zero.mp h
      · exfalso; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hQ_eq : Q = c • rankOne ℂ u u := by
      ext z
      calc Q z = (Q * rankOne ℂ u u) z := by rw [← hQP]
        _ = ⟪u, z⟫_ℂ • (c • u) := by rw [mul_def, comp_apply, rankOne_apply, map_smul, ← hc]
        _ = (c • rankOne ℂ u u) z := by rw [smul_comm, smul_apply, rankOne_apply]
    rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hc2) with hc0 | hc1
    · left; rw [hQ_eq, hc0, zero_smul]
    · right; rw [hQ_eq, sub_eq_zero.mp hc1, one_smul]

omit [CompleteSpace H] in
private lemma rankOne_mul_rankOne (a b c d : H) :
    rankOne ℂ a b * rankOne ℂ c d = ⟪b, c⟫_ℂ • rankOne ℂ a d := rankOne_comp_rankOne a b c d

private lemma rankOne_offDiag_decomp {e : H} (S : H →L[ℂ] H)
    (hJ : rankOne ℂ e e * S + S * rankOne ℂ e e = S)
    (hmid : rankOne ℂ e e * S * rankOne ℂ e e = 0) :
    S = rankOne ℂ e ((1 - rankOne ℂ e e) (S.adjoint e)) +
        rankOne ℂ ((1 - rankOne ℂ e e) (S e)) e := by
  set P : H →L[ℂ] H := rankOne ℂ e e
  have hsplit : S = P * S * (1 - P) + (1 - P) * S * P := by
    calc S = (P * S + S * P) - 2 • (P * S * P) := by rw [hJ, hmid, smul_zero, sub_zero]
      _ = P * S * (1 - P) + (1 - P) * S * P := by noncomm_ring
  have hleft : P * S * (1 - P) = rankOne ℂ e ((1 - P) (S.adjoint e)) := by
    ext z; simp only [mul_def, comp_apply, sub_apply, one_def, id_apply, P, rankOne_apply]
    rw [← adjoint_inner_left S (z - ⟪e, z⟫_ℂ • e) e]; congr 1
    rw [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
      ← inner_conj_symm (S.adjoint e) e]; ring
  have hright : (1 - P) * S * P = rankOne ℂ ((1 - P) (S e)) e := by
    ext z; simp only [mul_def, comp_apply, sub_apply, one_def, id_apply, P, rankOne_apply,
      map_smul, smul_sub, smul_smul]
  conv_lhs => rw [hsplit, hleft, hright]

private lemma rankOne_add_smul_self (c : ℂ) (e x₀ : H) :
    rankOne ℂ (c • e + x₀) (c • e + x₀) = (c * conj c) • rankOne ℂ e e +
      c • (rankOne ℂ x₀ e).adjoint + (conj c) • rankOne ℂ x₀ e + rankOne ℂ x₀ x₀ := by
  ext z; simp only [add_apply, smul_apply, adjoint_rankOne, rankOne_apply, inner_add_left,
    inner_smul_left, smul_add, add_smul, smul_smul, add_mul]
  rw [show (conj c * ⟪e, z⟫_ℂ * c) • e = (c * conj c * ⟪e, z⟫_ℂ) • e by congr 1; ring,
    show (⟪x₀, z⟫_ℂ * c) • e = (c * ⟪x₀, z⟫_ℂ) • e by congr 1; ring]; abel

omit [CompleteSpace H] in
private lemma rankOne_mul_op_mul_rankOne (x : H) (A : H →L[ℂ] H) :
    rankOne ℂ x x * A * rankOne ℂ x x = ⟪x, A x⟫_ℂ • rankOne ℂ x x := by
  ext z; simp only [mul_def, comp_apply, smul_apply, rankOne_apply, map_smul, smul_smul, mul_comm]

omit [CompleteSpace H] in
private lemma jordan_triple_of_jordan (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A) :
    (∀ C : H →L[ℂ] H, Ψ (C * C) = Ψ C * Ψ C) ∧
    (∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A) := by
  have hsq : ∀ C : H →L[ℂ] H, Ψ (C * C) = Ψ C * Ψ C := fun C ↦ by
    have hC := hjord C C
    rw [← two_smul ℂ (C * C), ← two_smul ℂ (Ψ C * Ψ C), hsmul] at hC
    exact smul_right_injective (H →L[ℂ] H) (two_ne_zero (α := ℂ)) hC
  refine ⟨hsq, fun A B ↦ ?_⟩
  have h2 : ∀ X Y : H →L[ℂ] H, (2 : ℂ) • (X * Y * X) =
      (X * (X * Y + Y * X) + (X * Y + Y * X) * X) - (X * X * Y + Y * (X * X)) := fun X Y ↦ by
    rw [two_smul]; noncomm_ring
  exact smul_right_injective (H →L[ℂ] H) (two_ne_zero (α := ℂ))
    (by dsimp only; rw [← hsmul, h2 A B, map_sub, hjord, hjord, hjord, hsq, ← h2 (Ψ A) (Ψ B)])

private lemma rankOne_self_eq_jordan_sub {e₀ : H} (he₀ : ⟪e₀, e₀⟫_ℂ = 1) (x₀ : H) :
    rankOne ℂ x₀ x₀ =
      (rankOne ℂ x₀ e₀ * (rankOne ℂ x₀ e₀).adjoint + (rankOne ℂ x₀ e₀).adjoint * rankOne ℂ x₀ e₀) -
        ⟪x₀, x₀⟫_ℂ • rankOne ℂ e₀ e₀ := by
  rw [adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, he₀, one_smul,
    add_sub_cancel_right]

omit [CompleteSpace H] in
private lemma inner_map_jordan_triple_eq (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (htriple : ∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A)
    {F : H → H} (hF_norm : ∀ x : H, ‖F x‖ = ‖x‖)
    (hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (F x) (F x))
    (A : H →L[ℂ] H) {x : H} (hx : ‖x‖ = 1) : ⟪F x, Ψ A (F x)⟫_ℂ = ⟪x, A x⟫_ℂ := by
  have htrip := htriple (rankOne ℂ x x) A
  rw [rankOne_mul_op_mul_rankOne, hsmul, hΨ_diag x] at htrip
  have hFx : ⟪F x, F x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hF_norm, hx]; norm_num
  simpa only [smul_apply, mul_def, comp_apply, rankOne_apply, hFx, one_smul, inner_smul_right,
    mul_one] using (congrArg (fun T : H →L[ℂ] H ↦ ⟪F x, T (F x)⟫_ℂ) htrip).symm

omit [CompleteSpace H] in
/-- Unified promotion helper for a linear (`σ = RingHom.id ℂ`) or antilinear
(`σ = starRingEnd ℂ`) isometric surjection `F₀` into a `LinearIsometryEquiv σ H H`. -/
private lemma jordan_equiv_of_rankOne_e₀ {σ : ℂ →+* ℂ} [RingHomInvPair σ σ]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A)
    (F₀ : H →ₛₗ[σ] H) (hF₀_norm : ∀ x : H, ‖F₀ x‖ = ‖x‖)
    (hF₀_surj : Function.Surjective F₀)
    (hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (F₀ x) (F₀ x)) :
    ∃ F : LinearIsometryEquiv σ H H, ∀ x : H, F x = F₀ x ∧
      ∀ A : H →L[ℂ] H, ‖x‖ = 1 → ⟪F x, Ψ A (F x)⟫_ℂ = ⟪x, A x⟫_ℂ := by
  have htriple := (jordan_triple_of_jordan Ψ hsmul hjord).2
  let F : LinearIsometryEquiv σ H H :=
    { LinearEquiv.ofBijective F₀ ⟨fun x y hxy ↦ sub_eq_zero.mp (norm_eq_zero.mp (by
        rw [← hF₀_norm (x - y), map_sub, hxy, sub_self, norm_zero])), hF₀_surj⟩ with
      norm_map' := hF₀_norm }
  exact ⟨F, fun x ↦ ⟨rfl, fun A hx ↦
    inner_map_jordan_triple_eq Ψ hsmul htriple F.norm_map hΨ_diag A hx⟩⟩

/-- Unitary conjugation implementation in the linear Peirce branch of a Jordan `*-`automorphism. -/
private lemma exists_unitary_conj_of_peirce_linear
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hadj : ∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A)
    (htriple : ∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A)
    {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hΨe₀ : Ψ (rankOne ℂ e₀ e₀) = rankOne ℂ f₀ f₀)
    (vMap : H →ₗ[ℂ] H)
    (hvf₀_orth : ∀ x : H, ⟪f₀, vMap x⟫_ℂ = 0)
    (hv_decomp : ∀ x : H, ⟪e₀, x⟫_ℂ = 0 →
      Ψ (rankOne ℂ x e₀) = rankOne ℂ (vMap x) f₀ ∧ ‖vMap x‖ ^ 2 = ‖x‖ ^ 2) :
    ∃ U : H ≃ₗᵢ[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H)) := by
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
  have hf₀_inner : ⟪f₀, f₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf₀]; norm_num
  set Pe₀ : H →L[ℂ] H := rankOne ℂ e₀ e₀
  set Pf₀ : H →L[ℂ] H := rankOne ℂ f₀ f₀
  have h1Pe₀_orth : ∀ z : H, ⟪e₀, (1 - Pe₀) z⟫_ℂ = 0 := fun z ↦ by
    simp only [sub_apply, one_def, id_apply, Pe₀, rankOne_apply, inner_sub_right,
      inner_smul_right, he₀_inner, mul_one, sub_self]
  have hx₀_orth : ∀ x : H, ⟪e₀, x - ⟪e₀, x⟫_ℂ • e₀⟫_ℂ = 0 := fun x ↦ by
    rw [inner_sub_right, inner_smul_right, he₀_inner, mul_one, sub_self]
  have hpyth_e₀ : ∀ x : H, ‖x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖x - ⟪e₀, x⟫_ℂ • e₀‖ ^ 2 := by
    intro x
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e₀, x⟫_ℂ • e₀)
      (x - ⟪e₀, x⟫_ℂ • e₀) (by rw [inner_smul_left, hx₀_orth x, mul_zero])
    simp only [← sq, add_sub_cancel, norm_smul, he₀, mul_one] at h; exact h
  have hsplit_e₀ : ∀ x : H, rankOne ℂ x e₀ =
      ⟪e₀, x⟫_ℂ • Pe₀ + rankOne ℂ (x - ⟪e₀, x⟫_ℂ • e₀) e₀ := fun x ↦ by
    ext z; simp only [add_apply, smul_apply, Pe₀, rankOne_apply]
    rw [smul_sub, smul_smul, mul_comm, ← smul_smul, add_sub_cancel]
  let U₀ : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ ⟪e₀, x⟫_ℂ • f₀ + vMap (x - ⟪e₀, x⟫_ℂ • e₀)
      map_add' := fun x y ↦ by
        simp only [inner_add_right, add_smul, add_sub_add_comm, map_add]; abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_right, RingHom.id_apply, smul_add, mul_smul, mul_smul, ← smul_sub,
          map_smul] }
  have hU₀_e₀ : U₀ e₀ = f₀ := by
    change ⟪e₀, e₀⟫_ℂ • f₀ + vMap (e₀ - ⟪e₀, e₀⟫_ℂ • e₀) = f₀
    rw [he₀_inner, one_smul, one_smul, sub_self, map_zero, add_zero]
  have hU₀_norm : ∀ x : H, ‖U₀ x‖ = ‖x‖ := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    have hv_sq : ‖vMap x₀‖ ^ 2 = ‖x₀‖ ^ 2 := (hv_decomp x₀ (hx₀_orth x)).2
    have hU_sq : ‖U₀ x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖vMap x₀‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e₀, x⟫_ℂ • f₀) (vMap x₀)
        (by rw [inner_smul_left]; exact mul_eq_zero_of_right _ (hvf₀_orth _))
      simp only [← sq, norm_smul, hf₀, mul_one] at h; exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hU_sq, hv_sq, hpyth_e₀ x])
  have hU₀_inner := (LinearMap.norm_map_iff_inner_map_map U₀).mp hU₀_norm
  have hΨ_e₀ : ∀ x : H, Ψ (rankOne ℂ x e₀) = rankOne ℂ (U₀ x) f₀ := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    rw [hsplit_e₀ x, map_add, hsmul, hΨe₀, (hv_decomp x₀ (hx₀_orth x)).1]
    ext z; simp only [add_apply, smul_apply, Pf₀, rankOne_apply, U₀, LinearMap.coe_mk,
      AddHom.coe_mk, x₀]
    rw [smul_add, smul_smul, mul_comm, ← smul_smul]
  have hU₀_surj : Function.Surjective U₀ := fun w ↦ by
    set c : ℂ := ⟪f₀, w⟫_ℂ; set w₀ : H := w - c • f₀
    have hw₀_orth : ⟪f₀, w₀⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hf₀_inner, mul_one, sub_self]
    set S : H →L[ℂ] H := Ψ.symm (rankOne ℂ w₀ f₀)
    have hS_eq : Ψ S = rankOne ℂ w₀ f₀ := Ψ.apply_symm_apply _
    have hPf₀_mul : Pf₀ * Ψ S = 0 := by rw [hS_eq, rankOne_mul_rankOne, hw₀_orth, zero_smul]
    have hS_mul : Ψ S * Pf₀ = Ψ S := by rw [hS_eq, rankOne_mul_rankOne, hf₀_inner, one_smul]
    set u' : H := (1 - Pe₀) (S.adjoint e₀); set v' : H := (1 - Pe₀) (S e₀)
    have hS_decomp : S = rankOne ℂ e₀ u' + rankOne ℂ v' e₀ :=
      rankOne_offDiag_decomp S (Ψ.injective (by rw [hjord, hΨe₀, hPf₀_mul, hS_mul, zero_add]))
        (Ψ.injective (by rw [htriple, hΨe₀, hPf₀_mul, zero_mul, map_zero]))
    have hΨS_eq : Ψ S = rankOne ℂ f₀ (U₀ u') + rankOne ℂ (U₀ v') f₀ := by
      rw [hS_decomp, map_add, ← adjoint_rankOne u' e₀, hadj, hΨ_e₀ u', adjoint_rankOne, hΨ_e₀ v']
    have hUu'_orth : ⟪U₀ u', f₀⟫_ℂ = 0 := by
      rw [← hU₀_e₀, hU₀_inner, ← inner_conj_symm, h1Pe₀_orth, map_zero]
    have hw₀_val := congrArg (fun T : H →L[ℂ] H ↦ T f₀) (hS_eq.symm.trans hΨS_eq)
    simp only [rankOne_apply, hf₀_inner, one_smul, add_apply, hUu'_orth, zero_smul,
      zero_add] at hw₀_val
    exact ⟨c • e₀ + v', by rw [map_add, map_smul, hU₀_e₀, ← hw₀_val]; simp [w₀]⟩
  have hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (U₀ x) (U₀ x) := fun x ↦ by
    set c : ℂ := ⟪e₀, x⟫_ℂ; set x₀ : H := x - c • e₀
    have hΨx₀ : Ψ (rankOne ℂ x₀ x₀) = rankOne ℂ (U₀ x₀) (U₀ x₀) := by
      rw [rankOne_self_eq_jordan_sub he₀_inner, map_sub, hjord, hadj, hsmul, hΨ_e₀ x₀, hΨe₀,
        adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, hf₀_inner, one_smul,
        hU₀_inner, add_sub_cancel_right]
    have hx_eq : x = c • e₀ + x₀ := by simp [x₀]
    have hUx : U₀ x = c • f₀ + U₀ x₀ := by rw [← hU₀_e₀, ← map_smul, ← map_add, ← hx_eq]
    conv_lhs => rw [hx_eq]
    rw [rankOne_add_smul_self, map_add, map_add, map_add, hsmul, hsmul, hsmul, hadj, hΨe₀,
      hΨ_e₀ x₀, hΨx₀, hUx, rankOne_add_smul_self]
  obtain ⟨U, hU⟩ := jordan_equiv_of_rankOne_e₀ Ψ hsmul hjord U₀ hU₀_norm hU₀_surj hΨ_diag
  refine ⟨U, fun A ↦ ?_⟩
  set B : H →L[ℂ] H := (U.symm : H →L[ℂ] H).comp ((Ψ A).comp (U : H →L[ℂ] H))
  suffices hBA : B = A by
    ext z; simpa [B] using congrArg (fun T : H →L[ℂ] H ↦ U (T (U.symm z))) hBA
  refine eq_of_inner_apply_self_eq fun x hx ↦ ?_
  simp only [B, comp_apply, LinearIsometryEquiv.coe_coe'']
  rw [← U.inner_map_map x (U.symm (Ψ A (U x))), U.apply_symm_apply]; exact (hU x).2 A hx

/-- Antiunitary-adjoint conjugation implementation in the antilinear Peirce branch of a Jordan
`*-`automorphism. -/
private lemma exists_antiunitary_adjoint_conj_of_peirce_antilinear
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hadj : ∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A)
    (htriple : ∀ A B : H →L[ℂ] H, Ψ (A * B * A) = Ψ A * Ψ B * Ψ A)
    {e₀ f₀ : H} (he₀ : ‖e₀‖ = 1) (hf₀ : ‖f₀‖ = 1)
    (hΨe₀ : Ψ (rankOne ℂ e₀ e₀) = rankOne ℂ f₀ f₀)
    (uMap : H →ₛₗ[starRingEnd ℂ] H)
    (huf₀_orth : ∀ x : H, ⟪f₀, uMap x⟫_ℂ = 0)
    (hu_decomp : ∀ x : H, ⟪e₀, x⟫_ℂ = 0 →
      Ψ (rankOne ℂ x e₀) = rankOne ℂ f₀ (uMap x) ∧ ‖uMap x‖ ^ 2 = ‖x‖ ^ 2) :
    ∃ V : H ≃ₗᵢ⋆[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (V : H →L⋆[ℂ] H).comp (A.adjoint.comp (V.symm : H →L⋆[ℂ] H)) := by
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
  have hf₀_inner : ⟪f₀, f₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf₀]; norm_num
  set Pe₀ : H →L[ℂ] H := rankOne ℂ e₀ e₀
  set Pf₀ : H →L[ℂ] H := rankOne ℂ f₀ f₀
  have h1Pe₀_orth : ∀ z : H, ⟪e₀, (1 - Pe₀) z⟫_ℂ = 0 := fun z ↦ by
    simp only [sub_apply, one_def, id_apply, Pe₀, rankOne_apply, inner_sub_right,
      inner_smul_right, he₀_inner, mul_one, sub_self]
  have hx₀_orth : ∀ x : H, ⟪e₀, x - ⟪e₀, x⟫_ℂ • e₀⟫_ℂ = 0 := fun x ↦ by
    rw [inner_sub_right, inner_smul_right, he₀_inner, mul_one, sub_self]
  have hpyth_e₀ : ∀ x : H, ‖x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖x - ⟪e₀, x⟫_ℂ • e₀‖ ^ 2 := fun x ↦ by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e₀, x⟫_ℂ • e₀)
      (x - ⟪e₀, x⟫_ℂ • e₀) (by rw [inner_smul_left, hx₀_orth x, mul_zero])
    simp only [← sq, add_sub_cancel, norm_smul, he₀, mul_one] at h; exact h
  have hsplit_e₀ : ∀ x : H, rankOne ℂ x e₀ =
      ⟪e₀, x⟫_ℂ • Pe₀ + rankOne ℂ (x - ⟪e₀, x⟫_ℂ • e₀) e₀ := fun x ↦ by
    ext z; simp only [add_apply, smul_apply, Pe₀, rankOne_apply]
    rw [smul_sub, smul_smul, mul_comm, ← smul_smul, add_sub_cancel]
  let V₀ : H →ₛₗ[starRingEnd ℂ] H :=
    { toFun := fun x ↦ conj ⟪e₀, x⟫_ℂ • f₀ + uMap (x - ⟪e₀, x⟫_ℂ • e₀)
      map_add' := fun x y ↦ by
        simp only [inner_add_right, map_add, add_smul, add_sub_add_comm]; abel
      map_smul' := fun c x ↦ by
        rw [inner_smul_right, map_mul, smul_add, mul_smul, mul_smul, ← smul_sub, map_smulₛₗ] }
  have hV₀_apply : ∀ x : H, V₀ x = conj ⟪e₀, x⟫_ℂ • f₀ + uMap (x - ⟪e₀, x⟫_ℂ • e₀) := fun _ ↦ rfl
  have hV₀_e₀ : V₀ e₀ = f₀ := by
    rw [hV₀_apply, he₀_inner, map_one, one_smul, one_smul, sub_self, map_zero, add_zero]
  have hV₀_norm : ∀ x : H, ‖V₀ x‖ = ‖x‖ := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    have hu_sq : ‖uMap x₀‖ ^ 2 = ‖x₀‖ ^ 2 := (hu_decomp x₀ (hx₀_orth x)).2
    have hV_sq : ‖V₀ x‖ ^ 2 = ‖⟪e₀, x⟫_ℂ‖ ^ 2 + ‖uMap x₀‖ ^ 2 := by
      rw [hV₀_apply]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (conj ⟪e₀, x⟫_ℂ • f₀) (uMap x₀)
        (by rw [inner_smul_left]; exact mul_eq_zero_of_right _ (huf₀_orth _))
      simp only [← sq, norm_smul, RCLike.norm_conj, hf₀, mul_one] at h; exact h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hV_sq, hu_sq, hpyth_e₀ x])
  have hV₀_inner := inner_antilinear_eq_of_norm_eq V₀ hV₀_norm
  have hΨ_e₀ : ∀ x : H, Ψ (rankOne ℂ x e₀) = rankOne ℂ f₀ (V₀ x) := fun x ↦ by
    set x₀ := x - ⟪e₀, x⟫_ℂ • e₀
    rw [hsplit_e₀ x, map_add, hsmul, hΨe₀, (hu_decomp x₀ (hx₀_orth x)).1]
    ext z
    rw [add_apply, smul_apply, rankOne_apply, rankOne_apply, rankOne_apply, hV₀_apply,
      inner_add_left, inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
      add_smul, smul_smul]
  have hV₀_surj : Function.Surjective V₀ := fun w ↦ by
    set c : ℂ := ⟪f₀, w⟫_ℂ; set w₀ : H := w - c • f₀
    have hw₀_orth : ⟪f₀, w₀⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, hf₀_inner, mul_one, sub_self]
    set S : H →L[ℂ] H := Ψ.symm (rankOne ℂ f₀ w₀)
    have hS_eq : Ψ S = rankOne ℂ f₀ w₀ := Ψ.apply_symm_apply _
    have hPf₀_mul : Pf₀ * Ψ S = Ψ S := by rw [hS_eq, rankOne_mul_rankOne, hf₀_inner, one_smul]
    have hS_mul : Ψ S * Pf₀ = 0 := by
      rw [hS_eq, rankOne_mul_rankOne, show ⟪w₀, f₀⟫_ℂ = 0 by
        rw [← inner_conj_symm, hw₀_orth, map_zero], zero_smul]
    set u' : H := (1 - Pe₀) (S.adjoint e₀); set v' : H := (1 - Pe₀) (S e₀)
    have hS_decomp : S = rankOne ℂ e₀ u' + rankOne ℂ v' e₀ :=
      rankOne_offDiag_decomp S (Ψ.injective (by rw [hjord, hΨe₀, hPf₀_mul, hS_mul, add_zero]))
        (Ψ.injective (by rw [htriple, hΨe₀, hPf₀_mul, hS_mul, map_zero]))
    have hΨS_eq : Ψ S = rankOne ℂ (V₀ u') f₀ + rankOne ℂ f₀ (V₀ v') := by
      rw [hS_decomp, map_add, ← adjoint_rankOne u' e₀, hadj, hΨ_e₀ u', adjoint_rankOne, hΨ_e₀ v']
    have hVu'_f₀ : ⟪V₀ u', f₀⟫_ℂ = 0 := by rw [← hV₀_e₀, hV₀_inner]; exact h1Pe₀_orth _
    have hadj_eq : (rankOne ℂ f₀ w₀).adjoint =
        (rankOne ℂ (V₀ u') f₀ + rankOne ℂ f₀ (V₀ v')).adjoint :=
      congrArg ContinuousLinearMap.adjoint (hS_eq.symm.trans hΨS_eq)
    rw [map_add, adjoint_rankOne, adjoint_rankOne, adjoint_rankOne] at hadj_eq
    have hw₀_val : w₀ = V₀ v' := by
      have happ := congrArg (fun T : H →L[ℂ] H ↦ T f₀) hadj_eq
      rwa [add_apply, rankOne_apply, rankOne_apply, rankOne_apply, hf₀_inner, one_smul, one_smul,
        hVu'_f₀, zero_smul, zero_add] at happ
    refine ⟨conj c • e₀ + v', ?_⟩
    rw [map_add, map_smulₛₗ, hV₀_e₀, RingHomCompTriple.comp_apply, RingHom.id_apply, ← hw₀_val]
    simp [w₀]
  have hΨ_diag : ∀ x : H, Ψ (rankOne ℂ x x) = rankOne ℂ (V₀ x) (V₀ x) := fun x ↦ by
    set c : ℂ := ⟪e₀, x⟫_ℂ; set x₀ : H := x - c • e₀
    have hΨx₀ : Ψ (rankOne ℂ x₀ x₀) = rankOne ℂ (V₀ x₀) (V₀ x₀) := by
      rw [rankOne_self_eq_jordan_sub he₀_inner, map_sub, hjord, hadj, hsmul, hΨ_e₀ x₀, hΨe₀,
        adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, hf₀_inner, one_smul,
        hV₀_inner, add_comm, add_sub_cancel_right]
    have hx_eq : x = c • e₀ + x₀ := by simp [x₀]
    have hVx : V₀ x = conj c • f₀ + V₀ x₀ := by rw [← hV₀_e₀, ← map_smulₛₗ, ← map_add, ← hx_eq]
    conv_lhs => rw [hx_eq]
    rw [rankOne_add_smul_self, map_add, map_add, map_add, hsmul, hsmul, hsmul, hadj, hΨe₀,
      hΨ_e₀ x₀, hΨx₀, hVx, rankOne_add_smul_self, adjoint_rankOne, adjoint_rankOne,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm (conj c) c]; abel
  obtain ⟨V, hV⟩ := jordan_equiv_of_rankOne_e₀ Ψ hsmul hjord V₀ hV₀_norm hV₀_surj hΨ_diag
  refine ⟨V, fun A ↦ ?_⟩
  set B : H →L[ℂ] H := (V.symm : H →L⋆[ℂ] H).comp ((Ψ A).comp (V : H →L⋆[ℂ] H))
  suffices hBA : B = A.adjoint by
    ext z; simpa [B] using congrArg (fun T : H →L[ℂ] H ↦ V (T (V.symm z))) hBA
  refine eq_of_inner_apply_self_eq fun x hx ↦ ?_
  simp only [B, comp_apply, LinearIsometryEquiv.coe_coe'']
  have h1 := inner_antilinearIsometryEquiv_map_map V x (V.symm (Ψ A (V x)))
  rw [V.apply_symm_apply, (hV x).2 A hx] at h1
  rw [adjoint_inner_right, ← inner_conj_symm x (V.symm (Ψ A (V x))), ← h1, inner_conj_symm]

/-- Classification of surjective `ℂ`-linear Jordan `*-`automorphisms on `H →L[ℂ] H`. -/
private lemma unitary_or_antiunitary_of_jordan_star_aut [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hsmul : ∀ (c : ℂ) (A : H →L[ℂ] H), Ψ (c • A) = c • Ψ A)
    (hadj : ∀ A : H →L[ℂ] H, Ψ A.adjoint = (Ψ A).adjoint)
    (hpos : ∀ A : H →L[ℂ] H, (Ψ A).IsPositive ↔ A.IsPositive)
    (hproj : ∀ P : H →L[ℂ] H, IsStarProjection (Ψ P) ↔ IsStarProjection P)
    (hjord : ∀ A B : H →L[ℂ] H, Ψ (A * B + B * A) = Ψ A * Ψ B + Ψ B * Ψ A) :
    (∃ U : H ≃ₗᵢ[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H))) ∨
    (∃ V : H ≃ₗᵢ⋆[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (V : H →L⋆[ℂ] H).comp (A.adjoint.comp (V.symm : H →L⋆[ℂ] H))) := by
  have ⟨hsq, htriple⟩ := jordan_triple_of_jordan Ψ hsmul hjord
  obtain ⟨e_raw, he_ne⟩ := exists_ne (0 : H)
  set e₀ : H := (‖e_raw‖⁻¹ : ℂ) • e_raw
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_ne)]
  set Pe₀ : H →L[ℂ] H := rankOne ℂ e₀ e₀
  have hPe₀ : IsStarProjection Pe₀ := isStarProjection_rankOne_self he₀
  have hPe₀0 : Pe₀ ≠ 0 := rankOne_self_ne_zero he₀
  obtain ⟨f₀, hf₀, hΨe₀⟩ : ∃ v : H, ‖v‖ = 1 ∧ Ψ Pe₀ = rankOne ℂ v v := by
    rw [← isStarProjection_minimal_iff_rankOne (Ψ Pe₀) ((hproj Pe₀).mpr hPe₀)
      (fun h0 ↦ hPe₀0 (Ψ.injective (h0.trans (map_zero Ψ).symm)))]
    intro Q hQ hPQ; set R : H →L[ℂ] H := Ψ.symm Q; have hR_eq : Ψ R = Q := Ψ.apply_symm_apply Q
    rcases (isStarProjection_minimal_iff_rankOne Pe₀ hPe₀ hPe₀0).mpr ⟨e₀, he₀, rfl⟩ R
      ((hproj R).mp (hR_eq.symm ▸ hQ)) ((hpos _).mp (by rw [map_sub, hR_eq]; exact hPQ))
      with h0 | hPeq
    · left; rw [← hR_eq, h0, map_zero]
    · right; rw [← hR_eq, hPeq]
  set Pf₀ : H →L[ℂ] H := rankOne ℂ f₀ f₀
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num
  have hf₀_inner : ⟪f₀, f₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf₀]; norm_num
  let vMap : H →ₗ[ℂ] H :=
    { toFun := fun x ↦ (1 - Pf₀) (Ψ (rankOne ℂ x e₀) f₀)
      map_add' := fun _ _ ↦ by simp only [map_add, add_apply]
      map_smul' := fun _ _ ↦ by simp only [map_smul, hsmul, smul_apply, RingHom.id_apply] }
  let uMap : H →ₛₗ[starRingEnd ℂ] H :=
    { toFun := fun x ↦ (1 - Pf₀) ((Ψ (rankOne ℂ x e₀)).adjoint f₀)
      map_add' := fun _ _ ↦ by simp only [map_add, add_apply]
      map_smul' := fun _ _ ↦ by simp only [map_smul, hsmul, map_smulₛₗ, smul_apply] }
  have h1Pf₀_orth : ∀ z : H, ⟪f₀, (1 - Pf₀) z⟫_ℂ = 0 := fun z ↦ by
    simp only [sub_apply, one_def, id_apply, Pf₀, rankOne_apply, inner_sub_right,
      inner_smul_right, hf₀_inner, mul_one, sub_self]
  have h_decomp_Tx : ∀ x : H, ⟪e₀, x⟫_ℂ = 0 →
      Ψ (rankOne ℂ x e₀) = rankOne ℂ f₀ (uMap x) + rankOne ℂ (vMap x) f₀ ∧
      (uMap x = 0 ∨ vMap x = 0) ∧ ‖uMap x‖ ^ 2 + ‖vMap x‖ ^ 2 = ‖x‖ ^ 2 := fun x hx ↦ by
    set R : H →L[ℂ] H := rankOne ℂ x e₀; set T : H →L[ℂ] H := Ψ R
    have hPe₀_mul : Pe₀ * R = 0 := by rw [rankOne_mul_rankOne, hx, zero_smul]
    have hR_mul : R * Pe₀ = R := by rw [rankOne_mul_rankOne, he₀_inner, one_smul]
    have hT_eq : T = rankOne ℂ f₀ (uMap x) + rankOne ℂ (vMap x) f₀ := rankOne_offDiag_decomp T
      (by have := (hjord Pe₀ R).symm; rwa [hΨe₀, hPe₀_mul, hR_mul, zero_add] at this)
      (by have := (htriple Pe₀ R).symm; rwa [hΨe₀, hPe₀_mul, zero_mul, map_zero] at this)
    set u : H := uMap x; set v : H := vMap x
    have hu_orth : ⟪f₀, u⟫_ℂ = 0 := h1Pf₀_orth _; have hv_orth : ⟪f₀, v⟫_ℂ = 0 := h1Pf₀_orth _
    have hu_f₀ : ⟪u, f₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hu_orth, map_zero]
    have hv_f₀ : ⟪v, f₀⟫_ℂ = 0 := by rw [← inner_conj_symm, hv_orth, map_zero]
    have hT2_exp : ⟪u, v⟫_ℂ • Pf₀ + rankOne ℂ v u = 0 := by
      rw [← show T * T = ⟪u, v⟫_ℂ • Pf₀ + rankOne ℂ v u by
          rw [hT_eq, mul_add, add_mul, add_mul, rankOne_mul_rankOne, rankOne_mul_rankOne,
            rankOne_mul_rankOne, rankOne_mul_rankOne, hu_f₀, hv_orth, hf₀_inner,
            zero_smul, zero_smul, one_smul, zero_add, add_zero, add_comm],
        ← hsq R, rankOne_mul_rankOne, hx, zero_smul, map_zero]
    have huv_or : u = 0 ∨ v = 0 := by
      have hTu := congrArg (fun S : H →L[ℂ] H ↦ S u) hT2_exp
      simp only [add_apply, smul_apply, Pf₀, rankOne_apply, hu_orth, zero_smul, smul_zero,
        zero_add, inner_self_eq_norm_sq_to_K, zero_apply] at hTu
      rcases smul_eq_zero.mp hTu with h | h
      · exact Or.inl (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp
          (by rw [Complex.ofReal_pow]; exact h))))
      · exact Or.inr h
    have hnorm_sum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      have hRR : R.adjoint * R + R * R.adjoint = ((‖x‖ ^ 2 : ℝ) : ℂ) • Pe₀ + rankOne ℂ x x := by
        rw [adjoint_rankOne, rankOne_mul_rankOne, rankOne_mul_rankOne, he₀_inner, one_smul,
          inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      have hTT := hjord R.adjoint R; rw [hadj, hRR, map_add, hsmul, hΨe₀] at hTT
      have hTT_exp : T.adjoint * T + T * T.adjoint =
          ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) • Pf₀ + (rankOne ℂ u u + rankOne ℂ v v) := by
        rw [show T.adjoint = rankOne ℂ u f₀ + rankOne ℂ f₀ v by
          rw [hT_eq, map_add, adjoint_rankOne, adjoint_rankOne], hT_eq]
        simp only [mul_add, add_mul, rankOne_mul_rankOne, hu_orth, hv_orth, hu_f₀, hv_f₀,
          hf₀_inner, zero_smul, one_smul, inner_self_eq_norm_sq_to_K, Complex.ofReal_add,
          Complex.ofReal_pow, add_smul, Pf₀, zero_add, add_zero]
        module
      have hPx_orth : Pe₀ * rankOne ℂ x x = 0 := by rw [rankOne_mul_rankOne, hx, zero_smul]
      have hxP_orth : rankOne ℂ x x * Pe₀ = 0 := by
        have := congrArg star hPx_orth
        rwa [star_mul, hPe₀.isSelfAdjoint.star_eq,
          (isPositive_rankOne_self x).isSelfAdjoint.star_eq, star_zero] at this
      have hf₀_Ψx : ⟪f₀, Ψ (rankOne ℂ x x) f₀⟫_ℂ = 0 := by
        have hJ_x : Pf₀ * Ψ (rankOne ℂ x x) + Ψ (rankOne ℂ x x) * Pf₀ = 0 := by
          have := (hjord Pe₀ (rankOne ℂ x x)).symm
          rwa [hΨe₀, hPx_orth, hxP_orth, add_zero, map_zero] at this
        have hval := congrArg (fun S : H →L[ℂ] H ↦ ⟪f₀, S f₀⟫_ℂ) hJ_x
        rw [add_apply, mul_def, mul_def, comp_apply, comp_apply, rankOne_apply, rankOne_apply,
          hf₀_inner, one_smul, inner_add_right, inner_smul_right, hf₀_inner, mul_one, zero_apply,
          inner_zero_right] at hval
        exact (mul_eq_zero.mp (show (2 : ℂ) * ⟪f₀, Ψ (rankOne ℂ x x) f₀⟫_ℂ = 0 by
          linear_combination hval)).resolve_left (by norm_num)
      have hinner_eq := congrArg (fun S : H →L[ℂ] H ↦ ⟪f₀, S f₀⟫_ℂ) hTT.symm
      rw [hTT_exp] at hinner_eq
      simp only [add_apply, smul_apply, Pf₀, rankOne_apply, hu_f₀, hv_f₀, zero_smul, add_zero,
        hf₀_inner, one_smul, inner_add_right, inner_smul_right, mul_one, hf₀_Ψx] at hinner_eq
      exact Complex.ofReal_inj.mp hinner_eq
    exact ⟨hT_eq, huv_or, hnorm_sum⟩
  have hdich : (∀ x : H, ⟪e₀, x⟫_ℂ = 0 → uMap x = 0) ∨
      (∀ x : H, ⟪e₀, x⟫_ℂ = 0 → vMap x = 0) := by
    by_contra hnot; push Not at hnot
    obtain ⟨⟨x, hx_orth, hx_u⟩, ⟨y, hy_orth, hy_v⟩⟩ := hnot
    have hx_v : vMap x = 0 := ((h_decomp_Tx x hx_orth).2.1).resolve_left hx_u
    have hy_u : uMap y = 0 := ((h_decomp_Tx y hy_orth).2.1).resolve_right hy_v
    have hxy_or := (h_decomp_Tx (x + y) (by rw [inner_add_right, hx_orth, hy_orth, add_zero])).2.1
    rw [map_add, map_add, hy_u, add_zero, hx_v, zero_add] at hxy_or
    exact hxy_or.elim hx_u hy_v
  rcases hdich with hu0 | hv0
  · refine Or.inl (exists_unitary_conj_of_peirce_linear Ψ hsmul hadj hjord htriple he₀ hf₀ hΨe₀
      vMap (fun _ ↦ h1Pf₀_orth _) fun x hx ↦ ?_)
    obtain ⟨h1, -, h3⟩ := h_decomp_Tx x hx
    rw [hu0 x hx, map_zero, zero_add] at h1
    rw [hu0 x hx, norm_zero, sq, zero_mul, zero_add] at h3
    exact ⟨h1, h3⟩
  · refine Or.inr (exists_antiunitary_adjoint_conj_of_peirce_antilinear Ψ hsmul hadj hjord htriple
      he₀ hf₀ hΨe₀ uMap (fun _ ↦ h1Pf₀_orth _) fun x hx ↦ ?_)
    obtain ⟨h1, -, h3⟩ := h_decomp_Tx x hx
    rw [hv0 x hx, map_zero, zero_apply, add_zero] at h1
    rw [hv0 x hx, norm_zero, zero_pow two_ne_zero, add_zero] at h3
    exact ⟨h1, h3⟩

private lemma unitary_or_antiunitary_of_normalized [Nontrivial H]
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hw : ∀ A, (Ψ A).numericalRadius = A.numericalRadius)
    (h1 : Ψ 1 = 1) (hI : Ψ (Complex.I • (1 : H →L[ℂ] H)) = Complex.I • (1 : H →L[ℂ] H)) :
    (∃ U : H ≃ₗᵢ[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H))) ∨
    (∃ V : H ≃ₗᵢ⋆[ℂ] H,
      ∀ A : H →L[ℂ] H, Ψ A = (V : H →L⋆[ℂ] H).comp (A.adjoint.comp (V.symm : H →L⋆[ℂ] H))) := by
  obtain ⟨hsmul, hadj, hpos⟩ := map_smul_and_adjoint_and_isPositive_of_normalized Ψ hw h1 hI
  obtain ⟨hproj, hjord⟩ := jordan_automorphism_of_order_iso Ψ hw h1 hsmul hpos
  exact unitary_or_antiunitary_of_jordan_star_aut Ψ hsmul hadj hpos hproj hjord

end Step4

/-! ### Main Classification Theorems -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Bai–Hou classification (linear form)**: every surjective `ℝ`-linear bijection on `H →L[ℂ] H`
preserving the numerical radius is, up to a unimodular scalar `μ : ℂ`, either unitary conjugation
`A ↦ U A U⁻¹`, unitary-adjoint conjugation `A ↦ U A† U⁻¹`, antiunitary conjugation
`A ↦ V A V⁻¹`, or antiunitary-adjoint conjugation `A ↦ V A† V⁻¹`. -/
theorem exists_unitary_or_antiunitary_of_realLinearEquiv_numericalRadius_eq
    (Ψ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H))
    (hw : ∀ A, (Ψ A).numericalRadius = A.numericalRadius) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧
      ((∃ U : H ≃ₗᵢ[ℂ] H,
          (∀ A, Ψ A = μ • ((U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H)))) ∨
          (∀ A, Ψ A = μ • ((U : H →L[ℂ] H).comp (A.adjoint.comp (U.symm : H →L[ℂ] H))))) ∨
       (∃ U : H ≃ₗᵢ⋆[ℂ] H,
          (∀ A, Ψ A = μ • ((U : H →L⋆[ℂ] H).comp (A.comp (U.symm : H →L⋆[ℂ] H)))) ∨
          (∀ A, Ψ A = μ • ((U : H →L⋆[ℂ] H).comp (A.adjoint.comp (U.symm : H →L⋆[ℂ] H)))))) := by
  by_cases hH : Subsingleton H
  · exact ⟨1, norm_one, Or.inl ⟨LinearIsometryEquiv.refl ℂ H, Or.inl fun _ ↦
      Subsingleton.elim _ _⟩⟩
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    obtain ⟨μ, hμ_norm, hΨ1, hΨI⟩ := eq_smul_one_and_map_I_smul_one_of_numericalRadius_eq Ψ hw
    have hμ_ne : μ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hμ_norm; norm_num at hμ_norm
    refine ⟨μ, hμ_norm, ?_⟩
    rcases hΨI with hΨI | hΨI
    · let Ψ₁ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H) :=
        { toFun := fun A ↦ μ⁻¹ • Ψ A, invFun := fun B ↦ Ψ.symm (μ • B)
          map_add' := fun A B ↦ by rw [map_add, smul_add]
          map_smul' := fun r A ↦ by rw [map_smul, RingHom.id_apply, smul_comm]
          left_inv := fun A ↦ by dsimp only; rw [smul_inv_smul₀ hμ_ne, Ψ.symm_apply_apply]
          right_inv := fun B ↦ by dsimp only; rw [Ψ.apply_symm_apply, inv_smul_smul₀ hμ_ne] }
      rcases unitary_or_antiunitary_of_normalized Ψ₁
        (fun A ↦ by
          simp only [Ψ₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            numericalRadius_smul, norm_inv, hμ_norm, inv_one, one_mul, hw])
        (by change μ⁻¹ • Ψ 1 = 1; rw [hΨ1, inv_smul_smul₀ hμ_ne])
        (by change μ⁻¹ • Ψ (Complex.I • 1) = Complex.I • 1
            rw [hΨI, smul_smul, mul_comm Complex.I μ, ← mul_assoc, inv_mul_cancel₀ hμ_ne, one_mul])
        with ⟨U, hU⟩ | ⟨V, hV⟩
      · exact Or.inl ⟨U, Or.inl fun A ↦ by
          simpa [Ψ₁, smul_inv_smul₀ hμ_ne] using congrArg (μ • ·) (hU A)⟩
      · exact Or.inr ⟨V, Or.inr fun A ↦ by
          simpa [Ψ₁, smul_inv_smul₀ hμ_ne] using congrArg (μ • ·) (hV A)⟩
    · let Ψ₁ : (H →L[ℂ] H) ≃ₗ[ℝ] (H →L[ℂ] H) :=
        { toFun := fun A ↦ (μ⁻¹ • Ψ A).adjoint, invFun := fun B ↦ Ψ.symm (μ • B.adjoint)
          map_add' := fun A B ↦ by rw [map_add, smul_add, map_add]
          map_smul' := fun r A ↦ by
            rw [Ψ.map_smul r A, RingHom.id_apply, smul_comm]
            change ((r : ℂ) • (μ⁻¹ • Ψ A)).adjoint = (r : ℂ) • (μ⁻¹ • Ψ A).adjoint
            rw [map_smulₛₗ, Complex.conj_ofReal]
          left_inv := fun A ↦ by
            dsimp only; rw [adjoint_adjoint, smul_inv_smul₀ hμ_ne, Ψ.symm_apply_apply]
          right_inv := fun B ↦ by
            dsimp only; rw [Ψ.apply_symm_apply, inv_smul_smul₀ hμ_ne, adjoint_adjoint] }
      have hL : ∀ A, μ • (Ψ₁ A).adjoint = Ψ A := fun A ↦ by
        change μ • (μ⁻¹ • Ψ A).adjoint.adjoint = Ψ A; rw [adjoint_adjoint, smul_inv_smul₀ hμ_ne]
      rcases unitary_or_antiunitary_of_normalized Ψ₁
        (fun A ↦ by
          simp only [Ψ₁, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            numericalRadius_adjoint, numericalRadius_smul, norm_inv, hμ_norm, inv_one, one_mul, hw])
        (by change (μ⁻¹ • Ψ 1).adjoint = 1; rw [hΨ1, inv_smul_smul₀ hμ_ne, adjoint_one])
        (by change (μ⁻¹ • Ψ (Complex.I • 1)).adjoint = Complex.I • 1
            rw [hΨI, smul_smul, mul_neg, mul_comm Complex.I μ, ← mul_assoc, inv_mul_cancel₀ hμ_ne,
              one_mul, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, adjoint_one])
        with ⟨U, hU⟩ | ⟨V, hV⟩
      · refine Or.inl ⟨U, Or.inr fun A ↦ ?_⟩
        have h1 := congrArg (fun T : H →L[ℂ] H ↦ μ • T.adjoint) (hU A)
        have hR : ((U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H))).adjoint =
            (U : H →L[ℂ] H).comp (A.adjoint.comp (U.symm : H →L[ℂ] H)) := by
          ext y; refine ext_inner_left ℂ fun x ↦ ?_
          simp only [adjoint_inner_right, comp_apply, LinearIsometryEquiv.coe_coe'']
          rw [U.inner_map_eq_flip, ← adjoint_inner_right, ← U.inner_map_map, U.apply_symm_apply]
        rwa [hL A, hR] at h1
      · refine Or.inr ⟨V, Or.inl fun A ↦ ?_⟩
        have h1 := congrArg (fun T : H →L[ℂ] H ↦ μ • T.adjoint) (hV A)
        have hR : ((V : H →L⋆[ℂ] H).comp (A.adjoint.comp (V.symm : H →L⋆[ℂ] H))).adjoint =
            (V : H →L⋆[ℂ] H).comp (A.comp (V.symm : H →L⋆[ℂ] H)) := by
          ext y; refine ext_inner_left ℂ fun x ↦ ?_
          simp only [adjoint_inner_right, comp_apply, LinearIsometryEquiv.coe_coe'']
          have h2 : ⟪V (A.adjoint (V.symm x)), y⟫_ℂ = ⟪V.symm y, A.adjoint (V.symm x)⟫_ℂ := by
            conv_lhs => rw [← V.apply_symm_apply y]
            exact inner_antilinearIsometryEquiv_map_map V _ _
          have h3 : ⟪x, V (A (V.symm y))⟫_ℂ = ⟪A (V.symm y), V.symm x⟫_ℂ := by
            conv_lhs => rw [← V.apply_symm_apply x]
            exact inner_antilinearIsometryEquiv_map_map V _ _
          rw [h2, h3, adjoint_inner_right]
        rwa [hL A, hR] at h1

/-- **Bai–Hou classification (distance-preserving form)**: every surjective map
`Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)` with `Ψ 0 = 0` preserving the numerical-radius distance
`(Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius` is, up to a unimodular scalar `μ : ℂ`,
either `A ↦ U A U⁻¹`, `A ↦ U A† U⁻¹`, `A ↦ V A V⁻¹`, or `A ↦ V A† V⁻¹` for a unitary
`U : H ≃ₗᵢ[ℂ] H` or antiunitary `V : H ≃ₗᵢ⋆[ℂ] H`. -/
theorem exists_unitary_or_antiunitary_of_numericalRadius_dist_eq
    (Ψ : (H →L[ℂ] H) → (H →L[ℂ] H)) (h0 : Ψ 0 = 0) (hsurj : Function.Surjective Ψ)
    (hdist : ∀ A B, (Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧
      ((∃ U : H ≃ₗᵢ[ℂ] H,
          (∀ A, Ψ A = μ • ((U : H →L[ℂ] H).comp (A.comp (U.symm : H →L[ℂ] H)))) ∨
          (∀ A, Ψ A = μ • ((U : H →L[ℂ] H).comp (A.adjoint.comp (U.symm : H →L[ℂ] H))))) ∨
       (∃ U : H ≃ₗᵢ⋆[ℂ] H,
          (∀ A, Ψ A = μ • ((U : H →L⋆[ℂ] H).comp (A.comp (U.symm : H →L⋆[ℂ] H)))) ∨
          (∀ A, Ψ A = μ • ((U : H →L⋆[ℂ] H).comp (A.adjoint.comp (U.symm : H →L⋆[ℂ] H)))))) := by
  simpa using exists_unitary_or_antiunitary_of_realLinearEquiv_numericalRadius_eq
    (realLinearEquivOfNumericalRadiusDistEq Ψ h0 hsurj hdist)
    fun A ↦ by simpa [h0] using hdist A 0

end MainTheorems

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Coordinatewise complex conjugation as an antiunitary involution on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def conjFinTwo : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  invFun x := WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun i ↦ conj (x.ofLp i))‖ = ‖x‖
    simp only [PiLp.norm_eq_of_L2, RCLike.norm_conj]

@[simp, grind =] lemma conjFinTwo_ofLp_apply (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    (conjFinTwo x).ofLp i = conj (x.ofLp i) := by rfl

@[simp, grind =] lemma conjFinTwo_symm : conjFinTwo.symm = conjFinTwo := by rfl

@[simp, grind =] lemma conjFinTwo_apply_conjFinTwo (x : EuclideanSpace ℂ (Fin 2)) :
    conjFinTwo (conjFinTwo x) = x := by
  ext i; simp

lemma conjFinTwo_def (x : EuclideanSpace ℂ (Fin 2)) :
    conjFinTwo x = WithLp.toLp 2 (fun i ↦ conj (x.ofLp i)) := by rfl

/-- Non-vacuity witness: on `EuclideanSpace ℂ (Fin 2)`, antiunitary conjugation `A ↦ J A J⁻¹`
(with `J = conjFinTwo`) is a surjective numerical-radius isometry fixing `0`, realizing the
antiunitary branch of Bai–Hou's classification. -/
theorem exists_antiunitary_numericalRadius_isometry_finTwo :
    ∃ Ψ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      Ψ 0 = 0 ∧ Function.Surjective Ψ ∧
      (∀ A B, (Ψ A - Ψ B).numericalRadius = (A - B).numericalRadius) ∧
      Ψ (Complex.I • 1) = (-Complex.I) • 1 := by
  let Ψ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) →
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    fun A ↦ (conjFinTwo : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)).comp
      (A.comp (conjFinTwo.symm : EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] EuclideanSpace ℂ (Fin 2)))
  refine ⟨Ψ, by ext x; simp [Ψ], fun B ↦ ⟨Ψ B, ?_⟩, fun A B ↦ ?_, by
    ext x
    simp only [Ψ, comp_apply, smul_apply, one_def, id_apply, LinearIsometryEquiv.coe_coe'',
      map_smulₛₗ, Complex.conj_I, LinearIsometryEquiv.apply_symm_apply]⟩
  · ext x
    change (conjFinTwo (conjFinTwo (B (conjFinTwo (conjFinTwo x))))).ofLp _ = (B x).ofLp _
    rw [conjFinTwo_apply_conjFinTwo, conjFinTwo_apply_conjFinTwo]
  · rw [show Ψ A - Ψ B = Ψ (A - B) by ext x; simp [Ψ]]
    exact numericalRadius_antilinearIsometryEquiv_conj conjFinTwo (A - B)

/-- Sharpness witness: on `EuclideanSpace ℂ (Fin 2)`, the `ℝ`-linear bijection `A ↦ 2 • A` fixes
`0` and is surjective, yet fails to preserve numerical-radius distance (so the isometry hypothesis
in Bai–Hou's theorem is nontrivial). -/
theorem exists_surjective_not_numericalRadius_isometry_finTwo :
    ∃ Ψ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗ[ℝ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ¬ ∀ A, (Ψ A).numericalRadius = A.numericalRadius := by
  let Ψ : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗ[ℝ]
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    { toFun := fun A ↦ (2 : ℝ) • A, invFun := fun A ↦ ((2 : ℝ)⁻¹) • A
      map_add' := fun A B ↦ smul_add (2 : ℝ) A B
      map_smul' := fun r A ↦ smul_comm (2 : ℝ) r A
      left_inv := fun A ↦ by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun A ↦ by dsimp only; rw [smul_smul]; norm_num }
  refine ⟨Ψ, fun h ↦ ?_⟩
  have h1 := h 1
  change ((2 : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).numericalRadius =
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).numericalRadius at h1
  rw [numericalRadius_smul, numericalRadius_one, mul_one] at h1; norm_num at h1

end Witnesses

end ContinuousLinearMap
