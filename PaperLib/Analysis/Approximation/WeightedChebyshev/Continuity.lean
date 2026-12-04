module

public import PaperLib.Analysis.Approximation.WeightedChebyshev.Alternation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact

/-!
# Perturbation Bounds and Weight Continuity for Weighted Chebyshev Constants

This submodule establishes Lipschitz perturbation bounds and convergence theorems for real and
complex weighted Chebyshev constants under uniform and locally uniform weight convergence:
* Lipschitz perturbation bounds (`Polynomial.abs_weightedSupNorm_sub_weight_le`,
  `Polynomial.abs_complexWeightedSupNorm_sub_weight_le`,
  `Polynomial.abs_weightedChebyshevNorm_sub_le`,
  `Polynomial.abs_complexWeightedChebyshevNorm_sub_le`).
* Convergence under uniform weight convergence on compact sets
  (`Polynomial.tendsto_weightedChebyshevNorm_of_tendstoUniformlyOn`,
  `Polynomial.tendsto_complexWeightedChebyshevNorm_of_tendstoUniformlyOn`).
* Interior subinterval exhaustion on `[a, b]`
  (`Polynomial.tendsto_weightedChebyshevNorm_Icc_Ioo_nhdsWithin`) and convergence under locally
  uniform weight convergence on `(a, b)` with endpoint domination
  (`Polynomial.tendsto_weightedChebyshevNorm_of_locallyUniform`,
  `Polynomial.tendsto_weightedChebyshevNorm_of_locallyUniform_le`).
-/

open Filter Metric Set Topology
open scoped Polynomial

namespace Polynomial

section WeightContinuity

public section

/-- Lipschitz bound on weighted supremum norms with respect to uniform weight perturbations. -/
theorem abs_weightedSupNorm_sub_weight_le {w₁ w₂ : ℝ → ℝ} {K : Set ℝ} {p : ℝ[X]} {ε : ℝ}
    (hε : 0 ≤ ε) (hw : ∀ x ∈ K, |w₁ x - w₂ x| ≤ ε)
    (h1 : BddAbove ((fun x ↦ |w₁ x * p.eval x|) '' K))
    (h2 : BddAbove ((fun x ↦ |w₂ x * p.eval x|) '' K))
    (hbdd1 : BddAbove ((fun x ↦ |(1 : ℝ) * p.eval x|) '' K)) :
    |weightedSupNorm w₁ K p - weightedSupNorm w₂ K p| ≤
      ε * weightedSupNorm (fun _ ↦ 1) K p := by
  have half : ∀ (u v : ℝ → ℝ), (∀ x ∈ K, |u x - v x| ≤ ε) →
      BddAbove ((fun x ↦ |v x * p.eval x|) '' K) →
      weightedSupNorm u K p ≤ weightedSupNorm v K p + ε * weightedSupNorm (fun _ ↦ 1) K p := by
    intro u v huv hv
    refine weightedSupNorm_le (add_nonneg (weightedSupNorm_nonneg _ _ _)
      (mul_nonneg hε (weightedSupNorm_nonneg _ _ _))) fun x hx ↦ ?_
    have htri : |u x * p.eval x| ≤ |v x * p.eval x| + |u x - v x| * |(1 : ℝ) * p.eval x| := by
      have heq : u x * p.eval x = v x * p.eval x + (u x - v x) * p.eval x := by ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, one_mul, abs_mul]
    have hle_v := le_weightedSupNorm hv hx
    have hle_1 : |u x - v x| * |(1 : ℝ) * p.eval x| ≤ ε * weightedSupNorm (fun _ ↦ 1) K p :=
      mul_le_mul (huv x hx) (le_weightedSupNorm hbdd1 hx) (abs_nonneg _) hε
    linarith
  have h12 := half w₁ w₂ hw h2
  have h21 := half w₂ w₁ (fun x hx ↦ by rw [abs_sub_comm]; exact hw x hx) h1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Lipschitz bound on complex weighted supremum norms under uniform weight perturbations. -/
theorem abs_complexWeightedSupNorm_sub_weight_le {w₁ w₂ : ℂ → ℝ} {E : Set ℂ} {P : ℂ[X]}
    {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ z ∈ E, |w₁ z - w₂ z| ≤ ε)
    (h1 : BddAbove ((fun z ↦ |w₁ z| * ‖P.eval z‖) '' E))
    (h2 : BddAbove ((fun z ↦ |w₂ z| * ‖P.eval z‖) '' E))
    (hbdd1 : BddAbove ((fun z ↦ |(1 : ℝ)| * ‖P.eval z‖) '' E)) :
    |complexWeightedSupNorm w₁ E P - complexWeightedSupNorm w₂ E P| ≤
      ε * complexWeightedSupNorm (fun _ ↦ 1) E P := by
  have half : ∀ (u v : ℂ → ℝ), (∀ z ∈ E, |u z - v z| ≤ ε) →
      BddAbove ((fun z ↦ |v z| * ‖P.eval z‖) '' E) →
      complexWeightedSupNorm u E P ≤
        complexWeightedSupNorm v E P + ε * complexWeightedSupNorm (fun _ ↦ 1) E P := by
    intro u v huv hv
    refine complexWeightedSupNorm_le (add_nonneg (complexWeightedSupNorm_nonneg _ _ _)
      (mul_nonneg hε (complexWeightedSupNorm_nonneg _ _ _))) fun z hz ↦ ?_
    have htri : |u z| * ‖P.eval z‖ ≤
        |v z| * ‖P.eval z‖ + |u z - v z| * (|(1 : ℝ)| * ‖P.eval z‖) := by
      have hu : |u z| ≤ |v z| + |u z - v z| := by
        simpa [sub_eq_add_neg, add_comm] using abs_add_le (v z) (u z - v z)
      rw [abs_one, one_mul]
      nlinarith [norm_nonneg (P.eval z)]
    have hle_v := le_complexWeightedSupNorm hv hz
    have hle_1 : |u z - v z| * (|(1 : ℝ)| * ‖P.eval z‖) ≤
        ε * complexWeightedSupNorm (fun _ ↦ 1) E P :=
      mul_le_mul (huv z hz) (le_complexWeightedSupNorm hbdd1 hz) (by positivity) hε
    linarith
  have h12 := half w₁ w₂ hw h2
  have h21 := half w₂ w₁ (fun z hz ↦ by rw [abs_sub_comm]; exact hw z hz) h1
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Lipschitz bound on real weighted Chebyshev constants under uniform weight perturbations. -/
theorem abs_weightedChebyshevNorm_sub_le {w₁ w₂ : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hw₁ : ContinuousOn w₁ K) (hw₂ : ContinuousOn w₂ K) {n : ℕ} {p₁ p₂ : ℝ[X]}
    (hp₁ : IsWeightedChebyshev w₁ K n p₁) (hp₂ : IsWeightedChebyshev w₂ K n p₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ x ∈ K, |w₁ x - w₂ x| ≤ ε) :
    |weightedChebyshevNorm w₁ K n - weightedChebyshevNorm w₂ K n| ≤
      ε * max (weightedSupNorm (fun _ ↦ 1) K p₁) (weightedSupNorm (fun _ ↦ 1) K p₂) := by
  have half : ∀ (u v : ℝ → ℝ) (p q : ℝ[X]), ContinuousOn u K → ContinuousOn v K →
      IsWeightedChebyshev u K n p → IsWeightedChebyshev v K n q →
      (∀ x ∈ K, |u x - v x| ≤ ε) →
      weightedChebyshevNorm u K n ≤
        weightedChebyshevNorm v K n + ε * weightedSupNorm (fun _ ↦ 1) K q := by
    intro u v p q hu hv hp hq huv
    have h1 := weightedChebyshevNorm_le (w := u) (K := K) hq.1 hq.2.1
    have h2 := abs_weightedSupNorm_sub_weight_le hε huv
      (Polynomial.bddAbove_weightedSupNorm hK hu q)
      (Polynomial.bddAbove_weightedSupNorm hK hv q)
      (Polynomial.bddAbove_weightedSupNorm hK continuousOn_const q)
    rw [hq.2.2] at h2
    linarith [(abs_sub_le_iff.mp h2).1]
  have h12 := half w₁ w₂ p₁ p₂ hw₁ hw₂ hp₁ hp₂ hw
  have h21 := half w₂ w₁ p₂ p₁ hw₂ hw₁ hp₂ hp₁ (fun x hx ↦ by rw [abs_sub_comm]; exact hw x hx)
  have hm1 : ε * weightedSupNorm (fun _ ↦ 1) K p₁ ≤
      ε * max (weightedSupNorm (fun _ ↦ 1) K p₁) (weightedSupNorm (fun _ ↦ 1) K p₂) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε
  have hm2 : ε * weightedSupNorm (fun _ ↦ 1) K p₂ ≤
      ε * max (weightedSupNorm (fun _ ↦ 1) K p₁) (weightedSupNorm (fun _ ↦ 1) K p₂) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hε
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Lipschitz bound on complex weighted Chebyshev constants under uniform weight perturbations. -/
theorem abs_complexWeightedChebyshevNorm_sub_le {w₁ w₂ : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E)
    (hw₁ : ContinuousOn w₁ E) (hw₂ : ContinuousOn w₂ E) {n : ℕ} {P₁ P₂ : ℂ[X]}
    (hP₁ : IsComplexWeightedChebyshev w₁ E n P₁) (hP₂ : IsComplexWeightedChebyshev w₂ E n P₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ z ∈ E, |w₁ z - w₂ z| ≤ ε) :
    |complexWeightedChebyshevNorm w₁ E n - complexWeightedChebyshevNorm w₂ E n| ≤
      ε * max (complexWeightedSupNorm (fun _ ↦ 1) E P₁)
        (complexWeightedSupNorm (fun _ ↦ 1) E P₂) := by
  have half : ∀ (u v : ℂ → ℝ) (P Q : ℂ[X]), ContinuousOn u E → ContinuousOn v E →
      IsComplexWeightedChebyshev u E n P → IsComplexWeightedChebyshev v E n Q →
      (∀ z ∈ E, |u z - v z| ≤ ε) →
      complexWeightedChebyshevNorm u E n ≤
        complexWeightedChebyshevNorm v E n + ε * complexWeightedSupNorm (fun _ ↦ 1) E Q := by
    intro u v P Q hu hv hP hQ huv
    have h1 := complexWeightedChebyshevNorm_le (w := u) (E := E) hQ.1 hQ.2.1
    have h2 := abs_complexWeightedSupNorm_sub_weight_le hε huv
      (Polynomial.bddAbove_complexWeightedSupNorm hE hu Q)
      (Polynomial.bddAbove_complexWeightedSupNorm hE hv Q)
      (Polynomial.bddAbove_complexWeightedSupNorm hE continuousOn_const Q)
    rw [hQ.2.2] at h2
    linarith [(abs_sub_le_iff.mp h2).1]
  have h12 := half w₁ w₂ P₁ P₂ hw₁ hw₂ hP₁ hP₂ hw
  have h21 := half w₂ w₁ P₂ P₁ hw₂ hw₁ hP₂ hP₁ (fun z hz ↦ by rw [abs_sub_comm]; exact hw z hz)
  have hm1 : ε * complexWeightedSupNorm (fun _ ↦ 1) E P₁ ≤
      ε * max (complexWeightedSupNorm (fun _ ↦ 1) E P₁)
        (complexWeightedSupNorm (fun _ ↦ 1) E P₂) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hε
  have hm2 : ε * complexWeightedSupNorm (fun _ ↦ 1) E P₂ ≤
      ε * max (complexWeightedSupNorm (fun _ ↦ 1) E P₁)
        (complexWeightedSupNorm (fun _ ↦ 1) E P₂) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) hε
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end

private lemma genSup_nonneg_local {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜) (P : 𝕜[X]) :
    0 ≤ Polynomial.genSup w K P :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

private lemma genCheb_nonneg_local {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜 → ℝ) (K : Set 𝕜) (n : ℕ) :
    0 ≤ Polynomial.genCheb w K n := by
  refine Real.sInf_nonneg ?_
  intro x hx
  rcases hx with ⟨P, _, rfl⟩
  exact genSup_nonneg_local w K P

private lemma genCheb_le_local {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜} {n : ℕ}
    {P : 𝕜[X]} (hP : P.Monic) (hdeg : P.natDegree = n) :
    Polynomial.genCheb w K n ≤ Polynomial.genSup w K P :=
  csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact genSup_nonneg_local w K _⟩ ⟨P, ⟨hP, hdeg⟩, rfl⟩

private lemma le_genCheb_local {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜} {n : ℕ} {m : ℝ}
    (h : ∀ P : 𝕜[X], P.Monic → P.natDegree = n → m ≤ Polynomial.genSup w K P) :
    m ≤ Polynomial.genCheb w K n :=
  le_csInf ⟨Polynomial.genSup w K (X ^ n), X ^ n, ⟨monic_X_pow n, natDegree_X_pow n⟩, rfl⟩
    (by rintro _ ⟨P, ⟨hP, hdeg⟩, rfl⟩; exact h P hP hdeg)

private lemma weightedSupNorm_eq_genSup_local (w : ℝ → ℝ) (K : Set ℝ) (p : ℝ[X]) :
    weightedSupNorm w K p = Polynomial.genSup w K p := by
  rw [weightedSupNorm_def, Polynomial.genSup_def]
  congr 1
  ext y
  simp only [Real.norm_eq_abs, abs_mul]

private lemma weightedChebyshevNorm_eq_genCheb_local (w : ℝ → ℝ) (K : Set ℝ) (n : ℕ) :
    weightedChebyshevNorm w K n = Polynomial.genCheb w K n := by
  rw [weightedChebyshevNorm_def, Polynomial.genCheb_def]
  simp_rw [weightedSupNorm_eq_genSup_local]

private lemma complexWeightedChebyshevNorm_eq_genCheb_local (w : ℂ → ℝ) (E : Set ℂ) (n : ℕ) :
    complexWeightedChebyshevNorm w E n = Polynomial.genCheb w E n := rfl

private lemma exists_inj_ne_zero_of_genCheb_pos {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    {n : ℕ} (hpos : 0 < Polynomial.genCheb w K n) :
    ∃ z : Fin n → 𝕜, Function.Injective z ∧ ∀ j, z j ∈ K ∧ w (z j) ≠ 0 := by
  classical
  let S : Set 𝕜 := { z ∈ K | w z ≠ 0 }
  by_cases hfin : S.Finite
  · let F : Finset 𝕜 := hfin.toFinset
    by_cases hlt : F.card < n
    · let P : 𝕜[X] := X ^ (n - F.card) * ∏ b ∈ F, (X - C b)
      have hQF : (∏ b ∈ F, (X - C b)).Monic :=
        monic_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b
      have hP_mon : P.Monic := (monic_X_pow (n - F.card)).mul hQF
      have hP_deg : P.natDegree = n := by
        rw [natDegree_mul' (by simp [hQF.leadingCoeff]), natDegree_X_pow,
          natDegree_prod_of_monic _ _ fun b _ ↦ monic_X_sub_C b]
        simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]; omega
      have hP_zero : Polynomial.genSup w K P ≤ 0 := by
        refine Real.sSup_le ?_ le_rfl
        rintro _ ⟨z, hz, rfl⟩
        by_cases hzF : z ∈ F
        · have hev : (∏ b ∈ F, (X - C b)).eval z = 0 := by
            rw [eval_prod]; exact Finset.prod_eq_zero hzF (by simp)
          simp [P, eval_mul, hev]
        · have hw0 : w z = 0 := by
            by_contra hw_ne; exact hzF (hfin.mem_toFinset.mpr ⟨hz, hw_ne⟩)
          simp [hw0]
      have hle : Polynomial.genCheb w K n ≤ Polynomial.genSup w K P :=
        genCheb_le_local hP_mon hP_deg
      linarith
    · have hm : n ≤ F.card := not_lt.mp hlt
      refine ⟨fun j ↦ (F.equivFin.symm ⟨j.1, lt_of_lt_of_le j.2 hm⟩ : 𝕜), ?_, ?_⟩
      · intro i j eq
        have heq := congrArg Fin.val (F.equivFin.symm.injective (Subtype.ext eq))
        exact Fin.ext (by simpa using heq)
      · intro j
        exact hfin.mem_toFinset.mp (F.equivFin.symm ⟨j.1, lt_of_lt_of_le j.2 hm⟩).2
  · obtain ⟨Z, hZ_sub, hZ_card⟩ := (Set.not_finite.mp hfin).exists_subset_card_eq n
    refine ⟨fun j ↦ (Z.equivFin.symm ⟨j.1, hZ_card ▸ j.2⟩ : 𝕜), ?_, ?_⟩
    · intro i j eq
      have heq := congrArg Fin.val (Z.equivFin.symm.injective (Subtype.ext eq))
      exact Fin.ext (by simpa using heq)
    · intro j
      exact hZ_sub (Z.equivFin.symm ⟨j.1, hZ_card ▸ j.2⟩).2

private lemma exists_linear_bound_eval_of_inj {𝕜 : Type*} [RCLike 𝕜] {w : 𝕜 → ℝ} {K : Set 𝕜}
    (hK : IsCompact K) (hw : ContinuousOn w K) {n : ℕ} {z : Fin n → 𝕜}
    (hz_inj : Function.Injective z) (hz_mem : ∀ j, z j ∈ K) (hz_ne : ∀ j, w (z j) ≠ 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (Q : 𝕜[X]), Q.Monic → Q.natDegree = n → ∀ x ∈ K,
      ‖Q.eval x‖ ≤ A * Polynomial.genSup w K Q + B := by
  obtain ⟨c, hc_pos, hcoerc⟩ :=
    Polynomial.exists_pos_coercive_of_injective_nodes hK hw hz_inj hz_mem hz_ne
  let U : ℝ := ∑ k : Fin n, Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K (X ^ (k : ℕ))
  let U_n : ℝ := Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K (X ^ n)
  let M_0 : ℝ := Polynomial.genSup w K (X ^ n)
  have hU_nn : 0 ≤ U :=
    Finset.sum_nonneg fun k _ ↦ genSup_nonneg_local _ _ _
  have hUn_nn : 0 ≤ U_n := genSup_nonneg_local _ _ _
  have hM0_nn : 0 ≤ M_0 := genSup_nonneg_local _ _ _
  refine ⟨U / c, U_n + (U / c) * M_0, by positivity, by positivity, fun Q hQ hQdeg x hx ↦ ?_⟩
  let a : Fin n → 𝕜 := fun k ↦ Q.coeff k
  have hQ_eq : Q = X ^ n + ∑ k : Fin n, C (a k) * X ^ (k : ℕ) :=
    Polynomial.eq_polyOfCoeffs hQ hQdeg
  have hXn_le : ‖(X ^ n : 𝕜[X]).eval x‖ ≤ U_n := by
    have hbdd : BddAbove ((fun x : 𝕜 ↦ ‖(X ^ n : 𝕜[X]).eval x‖) '' K) :=
      (hK.image_of_continuousOn (Polynomial.continuous (X ^ n : 𝕜[X])).norm.continuousOn).bddAbove
    have hU_eq : U_n = sSup ((fun x : 𝕜 ↦ ‖(X ^ n : 𝕜[X]).eval x‖) '' K) := by
      dsimp only [U_n]; rw [Polynomial.genSup_def]
      congr 1; ext y; simp only [abs_one, one_mul]
    rw [hU_eq]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hsum_le : ‖(∑ k : Fin n, C (a k) * X ^ (k : ℕ)).eval x‖ ≤ ‖a‖ * U := by
    rw [Polynomial.eval_sum_coeffs]
    dsimp only [U]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hbdd : BddAbove ((fun x : 𝕜 ↦ ‖(X ^ (k : ℕ) : 𝕜[X]).eval x‖) '' K) :=
      (hK.image_of_continuousOn
        (Polynomial.continuous (X ^ (k : ℕ) : 𝕜[X])).norm.continuousOn).bddAbove
    have hxk : ‖(X ^ (k : ℕ) : 𝕜[X]).eval x‖ ≤
        Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K (X ^ (k : ℕ)) := by
      have hU_eq : Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K (X ^ (k : ℕ)) =
          sSup ((fun x : 𝕜 ↦ ‖(X ^ (k : ℕ) : 𝕜[X]).eval x‖) '' K) := by
        rw [Polynomial.genSup_def]; congr 1; ext y; simp only [abs_one, one_mul]
      rw [hU_eq]
      exact le_csSup hbdd ⟨x, hx, rfl⟩
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm a k)
      (by simpa only [eval_pow, eval_X] using hxk) (norm_nonneg _) (norm_nonneg a)
  have hcoerc_Q : c * ‖a‖ ≤ Polynomial.genSup w K Q + M_0 := by
    have hsub : ∑ k : Fin n, C (a k) * X ^ (k : ℕ) = Q - X ^ n := by
      rw [hQ_eq]; exact (add_sub_cancel_left _ _).symm
    have h1 := hcoerc a
    rw [hsub] at h1
    refine h1.trans (Real.sSup_le ?_ (add_nonneg (genSup_nonneg_local _ _ _) hM0_nn))
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [eval_sub]
    have hbddQ :=
      (hK.image_of_continuousOn (hw.abs.mul (Polynomial.continuous Q).norm.continuousOn)).bddAbove
    have hbddX := (hK.image_of_continuousOn
      (hw.abs.mul (Polynomial.continuous (X ^ n : 𝕜[X])).norm.continuousOn)).bddAbove
    have hQy : |w y| * ‖Q.eval y‖ ≤ Polynomial.genSup w K Q := le_csSup hbddQ ⟨y, hy, rfl⟩
    have hXy : |w y| * ‖(X ^ n : 𝕜[X]).eval y‖ ≤ M_0 := le_csSup hbddX ⟨y, hy, rfl⟩
    exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans
      ((mul_add _ _ _).trans_le (add_le_add hQy hXy))
  have haU_le : ‖a‖ * U ≤ (U / c) * (Polynomial.genSup w K Q + M_0) := by
    calc ‖a‖ * U = (U / c) * (c * ‖a‖) := by field_simp [hc_pos.ne']
      _ ≤ (U / c) * (Polynomial.genSup w K Q + M_0) :=
          mul_le_mul_of_nonneg_left hcoerc_Q (by positivity)
  have hQ_eval : ‖Q.eval x‖ ≤ U_n + ‖a‖ * U := by
    rw [hQ_eq, eval_add]
    exact (norm_add_le _ _).trans (add_le_add hXn_le hsum_le)
  linarith

private lemma tendsto_genCheb_of_tendstoUniformlyOn {𝕜 : Type*} [RCLike 𝕜] {ι : Type*}
    {l : Filter ι} {W_seq : ι → 𝕜 → ℝ} {w : 𝕜 → ℝ} {K : Set 𝕜} (hK : IsCompact K)
    (hw : ContinuousOn w K) (n : ℕ) (hW : TendstoUniformlyOn W_seq w l K)
    (hexists : ∃ P₀ : 𝕜[X], P₀.Monic ∧ P₀.natDegree = n ∧
      Polynomial.genSup w K P₀ = Polynomial.genCheb w K n) :
    Tendsto (fun i ↦ Polynomial.genCheb (W_seq i) K n) l (𝓝 (Polynomial.genCheb w K n)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro η hη
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine Eventually.of_forall fun i ↦ ?_
    have hgen0 : ∀ (u : 𝕜 → ℝ), Polynomial.genCheb u ∅ n = 0 := fun u ↦ by
      have hle : Polynomial.genCheb u ∅ n ≤ Polynomial.genSup u ∅ (X ^ n) :=
        genCheb_le_local (monic_X_pow n) (natDegree_X_pow n)
      have hsup0 : Polynomial.genSup u ∅ (X ^ n) = 0 := by
        rw [Polynomial.genSup_def]; simp
      exact le_antisymm (hle.trans_eq hsup0) (genCheb_nonneg_local u ∅ n)
    rw [hgen0 (W_seq i), hgen0 w, dist_self]
    exact hη
  · have hunif : ∀ ε > 0, ∀ᶠ i in l, ∀ z ∈ K, |w z - W_seq i z| < ε :=
      Metric.tendstoUniformlyOn_iff.mp hW
    obtain ⟨P₀, hP₀_mon, hP₀_deg, hP₀_min⟩ := hexists
    have hgenSup_nn : ∀ (u : 𝕜 → ℝ) (P : 𝕜[X]), 0 ≤ Polynomial.genSup u K P := fun u P ↦
      Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)
    have hbdd_cont : ∀ (u : 𝕜 → ℝ) (P : 𝕜[X]), ContinuousOn u K →
        BddAbove ((fun z ↦ |u z| * ‖P.eval z‖) '' K) := fun u P hu ↦
      (hK.image_of_continuousOn (hu.abs.mul (Polynomial.continuous P).norm.continuousOn)).bddAbove
    have hle_genSup : ∀ (u : 𝕜 → ℝ) (P : 𝕜[X]) {z : 𝕜}, ContinuousOn u K → z ∈ K →
        |u z| * ‖P.eval z‖ ≤ Polynomial.genSup u K P := fun u P {_z} hu hz ↦
      le_csSup (hbdd_cont u P hu) ⟨_, hz, rfl⟩
    have hexists_max : ∀ (u : 𝕜 → ℝ) (P : 𝕜[X]), ContinuousOn u K →
        ∃ z ∈ K, Polynomial.genSup u K P = |u z| * ‖P.eval z‖ := fun u P hu ↦ by
      obtain ⟨z, hz, hz_max⟩ :=
        hK.exists_isMaxOn hne (hu.abs.mul (Polynomial.continuous P).norm.continuousOn)
      exact ⟨z, hz, le_antisymm
        (Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact hz_max hy) (by positivity))
        (hle_genSup u P hu hz)⟩
    let U₀ : ℝ := Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀ + 1
    have hU₀_pos : 0 < U₀ := by linarith [hgenSup_nn (fun _ : 𝕜 ↦ (1 : ℝ)) P₀]
    have hev_upper : ∀ᶠ i in l,
        Polynomial.genCheb (W_seq i) K n < Polynomial.genCheb w K n + η := by
      refine (hunif (η / (2 * U₀)) (by positivity)).mono fun i hi ↦ ?_
      have hsup : Polynomial.genSup (W_seq i) K P₀ ≤ Polynomial.genCheb w K n +
          (η / (2 * U₀)) * Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀ := by
        refine Real.sSup_le ?_ (add_nonneg (genCheb_nonneg_local w K n)
          (mul_nonneg (by positivity) (hgenSup_nn _ _)))
        rintro _ ⟨z, hz, rfl⟩
        have hwz : |W_seq i z| ≤ |w z| + |w z - W_seq i z| := by
          calc |W_seq i z| = |w z + (W_seq i z - w z)| := by ring_nf
            _ ≤ |w z| + |W_seq i z - w z| := abs_add_le _ _
            _ = |w z| + |w z - W_seq i z| := by rw [abs_sub_comm]
        have htri : |W_seq i z| * ‖P₀.eval z‖ ≤ |w z| * ‖P₀.eval z‖ +
            |w z - W_seq i z| * (|(1 : ℝ)| * ‖P₀.eval z‖) := by
          rw [abs_one, one_mul]; nlinarith [norm_nonneg (P₀.eval z)]
        have hw_le : |w z| * ‖P₀.eval z‖ ≤ Polynomial.genCheb w K n :=
          (hle_genSup w P₀ hw hz).trans_eq hP₀_min
        have h1_le : |(1 : ℝ)| * ‖P₀.eval z‖ ≤ Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀ :=
          hle_genSup (fun _ : 𝕜 ↦ (1 : ℝ)) P₀ continuousOn_const hz
        have hwi_le : |w z - W_seq i z| * (|(1 : ℝ)| * ‖P₀.eval z‖) ≤
            (η / (2 * U₀)) * Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀ :=
          mul_le_mul (hi z hz).le h1_le (by positivity) (by positivity)
        have hsum_le' : |W_seq i z| * ‖P₀.eval z‖ ≤ Polynomial.genCheb w K n +
            (η / (2 * U₀)) * Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀ := by
          calc |W_seq i z| * ‖P₀.eval z‖
              ≤ |w z| * ‖P₀.eval z‖ + |w z - W_seq i z| * (|(1 : ℝ)| * ‖P₀.eval z‖) := htri
            _ ≤ Polynomial.genCheb w K n +
                (η / (2 * U₀)) * Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀ :=
                add_le_add hw_le hwi_le
        exact hsum_le'
      have hmin := genCheb_le_local (w := W_seq i) (K := K) hP₀_mon hP₀_deg
      have hmul_lt : (η / (2 * U₀)) * Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀ < η := by
        calc (η / (2 * U₀)) * Polynomial.genSup (fun _ : 𝕜 ↦ (1 : ℝ)) K P₀
            ≤ (η / (2 * U₀)) * U₀ :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = η / 2 := by field_simp [hU₀_pos.ne']
          _ < η := half_lt_self hη
      linarith
    have hev_lower : ∀ᶠ i in l,
        Polynomial.genCheb w K n - η < Polynomial.genCheb (W_seq i) K n := by
      rcases eq_or_lt_of_le (genCheb_nonneg_local w K n) with hM0 | hM_pos
      · exact Eventually.of_forall fun i ↦ by linarith [genCheb_nonneg_local (W_seq i) K n]
      · obtain ⟨z, hz_inj, hz_spec⟩ := exists_inj_ne_zero_of_genCheb_pos hM_pos
        obtain ⟨A, B, hA_nn, hB_nn, hlin⟩ := exists_linear_bound_eval_of_inj hK hw hz_inj
          (fun j ↦ (hz_spec j).1) (fun j ↦ (hz_spec j).2)
        set M_star : ℝ := Polynomial.genCheb w K n
        let K_lin : ℝ := A * (M_star + 1) + B + 1
        have hK_pos : 0 < K_lin := by positivity
        let δ : ℝ := min (1 / 2) (min (1 / (2 * K_lin)) (η / (2 * K_lin)))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
        have hδ_le_1K : δ ≤ 1 / (2 * K_lin) := (min_le_right _ _).trans (min_le_left _ _)
        have hδ_le_ηK : δ ≤ η / (2 * K_lin) := (min_le_right _ _).trans (min_le_right _ _)
        refine (hunif δ hδ_pos).mono fun i hi ↦ ?_
        have hmin_ge : M_star - η / 2 ≤ Polynomial.genCheb (W_seq i) K n := by
          refine le_genCheb_local fun Q hQ hQdeg ↦ ?_
          set V : ℝ := Polynomial.genSup w K Q
          have hM_le_V : M_star ≤ V := genCheb_le_local hQ hQdeg
          obtain ⟨z_Q, hz_Q, hmax_Q⟩ := hexists_max w Q hw
          have hQ_unw : ∀ y ∈ K, ‖Q.eval y‖ ≤ A * V + B := fun y hy ↦ hlin Q hQ hQdeg y hy
          have hbdd_i : BddAbove ((fun y ↦ |W_seq i y| * ‖Q.eval y‖) '' K) := by
            refine ⟨(Polynomial.genSup w K 1 + 1) * (A * V + B), ?_⟩
            rintro _ ⟨y, hy, rfl⟩
            have hwy1 : |w y| ≤ Polynomial.genSup w K 1 := by
              simpa using hle_genSup w 1 hw hy
            have hwy2 : |W_seq i y| ≤ Polynomial.genSup w K 1 + 1 := by
              have hsub : |W_seq i y - w y| < δ := by rw [abs_sub_comm]; exact hi y hy
              have habs : |W_seq i y| ≤ |w y| + |W_seq i y - w y| := by
                calc |W_seq i y| = |w y + (W_seq i y - w y)| := by ring_nf
                  _ ≤ |w y| + |W_seq i y - w y| := abs_add_le _ _
              have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
              linarith
            exact mul_le_mul hwy2 (hQ_unw y hy) (norm_nonneg _)
              (by linarith [hgenSup_nn w 1])
          have hzq_le : |W_seq i z_Q| * ‖Q.eval z_Q‖ ≤ Polynomial.genSup (W_seq i) K Q :=
            le_csSup hbdd_i ⟨z_Q, hz_Q, rfl⟩
          have hlow_zq : V - δ * (A * V + B) ≤ |W_seq i z_Q| * ‖Q.eval z_Q‖ := by
            have hwz : |w z_Q| ≤ |W_seq i z_Q| + |w z_Q - W_seq i z_Q| := by
              calc |w z_Q| = |W_seq i z_Q + (w z_Q - W_seq i z_Q)| := by ring_nf
                _ ≤ |W_seq i z_Q| + |w z_Q - W_seq i z_Q| := abs_add_le _ _
            have hmul1 : V ≤ |W_seq i z_Q| * ‖Q.eval z_Q‖ +
                |w z_Q - W_seq i z_Q| * ‖Q.eval z_Q‖ := by
              have hV_eq : V = |w z_Q| * ‖Q.eval z_Q‖ := hmax_Q
              rw [hV_eq]; nlinarith [norm_nonneg (Q.eval z_Q)]
            have hmul2 : |w z_Q - W_seq i z_Q| * ‖Q.eval z_Q‖ ≤ δ * (A * V + B) :=
              mul_le_mul (hi z_Q hz_Q).le (hQ_unw z_Q hz_Q) (norm_nonneg _) hδ_pos.le
            linarith
          have hV_bound : M_star - η / 2 ≤ V - δ * (A * V + B) := by
            rcases le_or_gt V (M_star + 1) with hV_le | hV_gt
            · have hAV_le : δ * (A * V + B) ≤ δ * K_lin :=
                mul_le_mul_of_nonneg_left (by nlinarith) hδ_pos.le
              have hδK : δ * K_lin ≤ η / 2 :=
                (mul_le_mul_of_nonneg_right hδ_le_ηK hK_pos.le).trans_eq
                  (by field_simp [hK_pos.ne'])
              linarith
            · have hAV_eq : V - δ * (A * V + B) = (1 - δ * A) * V - δ * B := by ring
              have hA_le : A ≤ K_lin := by nlinarith [hM_pos]
              have h1δA : 0 ≤ 1 - δ * A := by
                have h1 : δ * A ≤ δ * K_lin := mul_le_mul_of_nonneg_left hA_le hδ_pos.le
                have h2 : δ * K_lin ≤ 1 / 2 :=
                  (mul_le_mul_of_nonneg_right hδ_le_1K hK_pos.le).trans_eq
                    (by field_simp [hK_pos.ne'])
                linarith
              have hV_mul : (1 - δ * A) * (M_star + 1) ≤ (1 - δ * A) * V :=
                mul_le_mul_of_nonneg_left hV_gt.le h1δA
              have hδK1 : δ * K_lin ≤ 1 / 2 :=
                (mul_le_mul_of_nonneg_right hδ_le_1K hK_pos.le).trans_eq
                  (by field_simp [hK_pos.ne'])
              nlinarith
          linarith
        linarith
    refine (hev_upper.and hev_lower).mono fun i ⟨hu, hl⟩ ↦ ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

public section

/-- Continuity of real weighted Chebyshev constants with respect to uniform convergence of weights
on a compact set `K : Set ℝ`. -/
theorem tendsto_weightedChebyshevNorm_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {W_seq : ι → ℝ → ℝ} {w : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hw : ContinuousOn w K)
    (n : ℕ) (hW : TendstoUniformlyOn W_seq w l K) :
    Tendsto (fun i ↦ weightedChebyshevNorm (W_seq i) K n) l (𝓝 (weightedChebyshevNorm w K n)) := by
  simp_rw [weightedChebyshevNorm_eq_genCheb_local]
  obtain ⟨p, hp1, hp2, hp3⟩ := exists_isWeightedChebyshev hK hw n
  have hp3' : Polynomial.genSup w K p = Polynomial.genCheb w K n := by
    rw [← weightedSupNorm_eq_genSup_local, hp3, weightedChebyshevNorm_eq_genCheb_local]
  exact tendsto_genCheb_of_tendstoUniformlyOn hK hw n hW ⟨p, hp1, hp2, hp3'⟩

/-- Continuity of complex weighted Chebyshev constants with respect to uniform convergence of
weights on a compact set `E : Set ℂ`. -/
theorem tendsto_complexWeightedChebyshevNorm_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {W_seq : ι → ℂ → ℝ} {w : ℂ → ℝ} {E : Set ℂ} (hE : IsCompact E) (hw : ContinuousOn w E)
    (n : ℕ) (hW : TendstoUniformlyOn W_seq w l E) :
    Tendsto (fun i ↦ complexWeightedChebyshevNorm (W_seq i) E n) l
      (𝓝 (complexWeightedChebyshevNorm w E n)) := by
  simp_rw [complexWeightedChebyshevNorm_eq_genCheb_local]
  obtain ⟨P, hP1, hP2, hP3⟩ := exists_isComplexWeightedChebyshev hE hw n
  exact tendsto_genCheb_of_tendstoUniformlyOn hE hw n hW ⟨P, hP1, hP2, hP3⟩

/-- Exhaustion of the weighted Chebyshev constant on `[a, b]` by compact subintervals
`[a + d, b - d] ⊂ (a, b)` as `d → 0+`. -/
theorem tendsto_weightedChebyshevNorm_Icc_Ioo_nhdsWithin {a b : ℝ} (hab : a < b)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x)
    (n : ℕ) :
    Tendsto (fun d : ℝ ↦ weightedChebyshevNorm w (Set.Icc (a + d) (b - d)) n) (𝓝[>] 0)
      (𝓝 (weightedChebyshevNorm w (Set.Icc a b) n)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  rcases eq_or_lt_of_le (weightedChebyshevNorm_nonneg w (Set.Icc a b) n) with hM0 | hM_pos
  · refine ⟨(b - a) / 4, by positivity, fun d hd_pos hd_lt ↦ ?_⟩
    have hd0 : 0 < d := Set.mem_Ioi.mp hd_pos
    have hd_lt' : d < (b - a) / 4 := by simpa [Real.dist_eq, abs_of_pos hd0] using hd_lt
    have hsub : Set.Icc (a + d) (b - d) ⊆ Set.Icc a b :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hle := weightedChebyshevNorm_mono_set hsub n fun q _ _ ↦
      Polynomial.bddAbove_weightedSupNorm isCompact_Icc hw q
    have hge := weightedChebyshevNorm_nonneg w (Set.Icc (a + d) (b - d)) n
    rw [Real.dist_eq, ← hM0, sub_zero, abs_of_nonneg hge]
    linarith
  · obtain ⟨p, hp_cheb⟩ := exists_isWeightedChebyshev isCompact_Icc hw n
    set M : ℝ := weightedChebyshevNorm w (Set.Icc a b) n
    have hp_norm : weightedSupNorm w (Set.Icc a b) p = M := hp_cheb.2.2
    have hcont : ContinuousOn (fun x ↦ w x * p.eval x) (Set.Icc a b) :=
      hw.mul (Polynomial.continuous p).continuousOn
    obtain ⟨x_max, hx_max, hmax_eq⟩ :=
      exists_mem_weightedSupNorm_eq isCompact_Icc (nonempty_Icc.mpr hab.le) hw p
    obtain ⟨δ_w, hδ_w_pos, hδ_w⟩ :=
      Metric.continuousOn_iff.mp hcont x_max hx_max (M / 2) (half_pos hM_pos)
    let u₀ : ℝ := max a (x_max - δ_w)
    let v₀ : ℝ := min b (x_max + δ_w)
    have huv₀ : u₀ < v₀ := by
      refine lt_min ?_ ?_
      · exact max_lt hab (by linarith [hx_max.2, hδ_w_pos])
      · exact max_lt (by linarith [hx_max.1, hδ_w_pos]) (by linarith [hδ_w_pos])
    let z : Fin (n + 1) → ℝ := fun j ↦ u₀ + ((j : ℝ) + 1) * (v₀ - u₀) / ((n : ℝ) + 2)
    have hz_inj : Function.Injective z := fun i j hij ↦ by
      dsimp only [z] at hij
      have hpos : (0 : ℝ) < (v₀ - u₀) / ((n : ℝ) + 2) := by positivity
      have hij' : ((i : ℝ) + 1) * ((v₀ - u₀) / ((n : ℝ) + 2)) =
          ((j : ℝ) + 1) * ((v₀ - u₀) / ((n : ℝ) + 2)) := by
        have h1 : u₀ + ((i : ℝ) + 1) * (v₀ - u₀) / ((n : ℝ) + 2) =
            u₀ + ((i : ℝ) + 1) * ((v₀ - u₀) / ((n : ℝ) + 2)) := by ring
        have h2 : u₀ + ((j : ℝ) + 1) * (v₀ - u₀) / ((n : ℝ) + 2) =
            u₀ + ((j : ℝ) + 1) * ((v₀ - u₀) / ((n : ℝ) + 2)) := by ring
        linarith
      have hcast := mul_right_cancel₀ hpos.ne' hij'
      have hinj : (i : ℝ) = (j : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hinj)
    have hz_supp : ∀ j, z j ∈ Set.Icc a b ∧ w (z j) ≠ 0 := fun j ↦ by
      have h0 : (0 : ℝ) < ((j : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
      have h1 : ((j : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega : j.1 + 1 < n + 2))
      have hz_eq : z j = u₀ + (((j : ℝ) + 1) / ((n : ℝ) + 2)) * (v₀ - u₀) := by
        dsimp [z]; ring
      have hz_gt : u₀ < z j := by rw [hz_eq]; nlinarith [sub_pos.mpr huv₀]
      have hz_lt : z j < v₀ := by rw [hz_eq]; nlinarith [sub_pos.mpr huv₀]
      have hj_Icc : z j ∈ Set.Icc a b :=
        ⟨(le_max_left a _).trans hz_gt.le, hz_lt.le.trans (min_le_left b _)⟩
      have hj_dist : dist (z j) x_max < δ_w := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right a (x_max - δ_w)],
          by linarith [min_le_right b (x_max + δ_w)]⟩
      have hval_lt := hδ_w _ hj_Icc hj_dist
      rw [Real.dist_eq] at hval_lt
      have hne0 : w (z j) * p.eval (z j) ≠ 0 := fun h0' ↦ by
        rw [h0', zero_sub, abs_neg] at hval_lt
        have hM_eq : |w x_max * p.eval x_max| = M := hmax_eq.symm.trans hp_norm
        linarith
      exact ⟨hj_Icc, left_ne_zero_of_mul hne0⟩
    obtain ⟨x, s, hx_mono, hx_Icc, hs_mem, halt⟩ :=
      exists_alternating_of_isWeightedChebyshev hab hw hw_nonneg ⟨z, hz_inj, hz_supp⟩ hp_cheb
    have hs_abs : |s| = 1 := by rcases hs_mem with rfl | rfl <;> norm_num
    have hs_sq : s * s = 1 := by rcases hs_mem with rfl | rfl <;> norm_num
    have nudge_Ioo : ∀ (u v c : ℝ) (huv : u < v) (hc : c = u ∨ c = v)
        (hsub : Set.Ioo u v ⊆ Set.Icc a b) (ha_u : a ≤ u) (hv_b : v ≤ b) (sgn : ℝ),
        |sgn| = 1 → sgn * (w c * p.eval c) = M →
        ∃ y ∈ Set.Ioo u v, M - η / 2 ≤ sgn * (w y * p.eval y) := by
      intro u v c huv hc hsub ha_u hv_b sgn hsgn hc_eq
      have hc_Icc : c ∈ Set.Icc a b := by
        rcases hc with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      obtain ⟨δc, hδc_pos, hδc⟩ :=
        Metric.continuousOn_iff.mp hcont c hc_Icc (η / 2) (half_pos hη)
      let step : ℝ := min ((v - u) / 2) (δc / 2)
      have hstep_pos : 0 < step := lt_min (half_pos (sub_pos.mpr huv)) (half_pos hδc_pos)
      let y : ℝ := if c = u then u + step else v - step
      have hy_uv : y ∈ Set.Ioo u v := by
        dsimp [y]
        split_ifs
        · exact ⟨lt_add_of_pos_right u hstep_pos,
            by linarith [min_le_left ((v - u) / 2) (δc / 2)]⟩
        · exact ⟨by linarith [min_le_left ((v - u) / 2) (δc / 2)],
            sub_lt_self v hstep_pos⟩
      have hdist : dist y c < δc := by
        rcases hc with hcu | hcv
        · have hy_eq : y = c + step := by dsimp [y]; simp [hcu]
          rw [hy_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hstep_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hδc_pos)
        · have hne : v ≠ u := huv.ne'
          have hy_eq : y = c - step := by dsimp [y]; rw [hcv]; simp [hne]
          rw [hy_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hstep_pos]
          exact (min_le_right _ _).trans_lt (half_lt_self hδc_pos)
      have hval := hδc y (hsub hy_uv) hdist
      rw [Real.dist_eq] at hval
      have hdiff : |sgn * (w y * p.eval y) - M| < η / 2 := by
        have heq : sgn * (w y * p.eval y) - M = sgn * (w y * p.eval y - w c * p.eval c) := by
          rw [← hc_eq]; ring
        rw [heq, abs_mul, hsgn, one_mul]; exact hval
      exact ⟨y, hy_uv, by linarith [(abs_lt.mp hdiff).1]⟩
    have hy_exists : ∃ y : Fin (n + 1) → ℝ, StrictMono y ∧ (∀ j, y j ∈ Set.Ioo a b) ∧
        (∀ j : Fin (n + 1),
          M - η / 2 ≤ s * (-1 : ℝ) ^ (j : ℕ) * (w (y j) * p.eval (y j))) := by
      rcases n with _ | m
      · have h0 : ∃ y₀ ∈ Set.Ioo a b, M - η / 2 ≤ s * (w y₀ * p.eval y₀) := by
          have halt0 : s * (w (x 0) * p.eval (x 0)) = M := by
            have h0 := halt 0
            rw [Fin.val_zero, pow_zero, mul_one, hp_norm] at h0
            rw [h0, ← mul_assoc, hs_sq, one_mul]
          rcases eq_or_lt_of_le (hx_Icc 0).2 with hx0b | hx0b
          · have hax0 : a < x 0 := hx0b ▸ hab
            have hsub0 : Set.Ioo a (x 0) ⊆ Set.Icc a b :=
              Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl (hx_Icc 0).2)
            obtain ⟨y₀, hy₀_sub, hy₀_val⟩ := nudge_Ioo a (x 0) (x 0) hax0 (Or.inr rfl) hsub0
              le_rfl (hx_Icc 0).2 s hs_abs halt0
            exact ⟨y₀, ⟨hy₀_sub.1, hy₀_sub.2.trans_le (hx_Icc 0).2⟩, hy₀_val⟩
          · obtain ⟨y₀, hy₀_sub, hy₀_val⟩ := nudge_Ioo (x 0) b (x 0) hx0b (Or.inl rfl)
              (Ioo_subset_Icc_self.trans (Icc_subset_Icc (hx_Icc 0).1 le_rfl))
              (hx_Icc 0).1 le_rfl s hs_abs halt0
            exact ⟨y₀, ⟨(hx_Icc 0).1.trans_lt hy₀_sub.1, hy₀_sub.2⟩, hy₀_val⟩
        obtain ⟨y₀, hy₀_ab, hy₀_val⟩ := h0
        refine ⟨fun _ ↦ y₀, fun i j hij ↦ False.elim (by
          have := i.2; have := j.2; have : (i : ℕ) < (j : ℕ) := hij; omega),
          fun _ ↦ hy₀_ab, fun j ↦ ?_⟩
        fin_cases j; simpa using hy₀_val
      · have halt0 : (s * (-1 : ℝ) ^ 0) * (w (x 0) * p.eval (x 0)) = M := by
          have h0 := halt 0
          rw [Fin.val_zero, pow_zero, mul_one, hp_norm] at h0
          rw [pow_zero, mul_one, h0, ← mul_assoc, hs_sq, one_mul]
        obtain ⟨y₀, hy₀_uv, hy₀_val⟩ := nudge_Ioo (x 0) (x ⟨1, Nat.succ_lt_succ m.succ_pos⟩) (x 0)
          (hx_mono (Fin.mk_lt_mk.mpr one_pos)) (Or.inl rfl)
          (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc (hx_Icc 0).1 (hx_Icc ⟨1, Nat.succ_lt_succ m.succ_pos⟩).2))
          (hx_Icc 0).1 (hx_Icc ⟨1, Nat.succ_lt_succ m.succ_pos⟩).2
          (s * (-1 : ℝ) ^ 0) (by simpa using hs_abs) halt0
        have hy₀_ab : y₀ ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_lt (hx_Icc 0).1 hy₀_uv.1,
            lt_of_lt_of_le hy₀_uv.2 (hx_Icc ⟨1, Nat.succ_lt_succ m.succ_pos⟩).2⟩
        let prev : ℝ := if m = 0 then y₀ else x ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩
        have hprev_lt : prev < x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
          dsimp [prev]
          split_ifs with hm0
          · subst hm0; exact hy₀_uv.2
          · exact hx_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        have ha_prev : a ≤ prev := by
          dsimp [prev]; split_ifs
          · exact hy₀_ab.1.le
          · exact (hx_Icc ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩).1
        have halt_last : (s * (-1 : ℝ) ^ (m + 1)) *
            (w (x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) *
              p.eval (x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)) = M := by
          have hl := halt ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
          rw [hp_norm] at hl
          change w _ * p.eval _ = s * (-1 : ℝ) ^ (m + 1) * M at hl
          rw [hl]
          have hsq : ((-1 : ℝ) ^ (m + 1)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          calc (s * (-1 : ℝ) ^ (m + 1)) * (s * (-1 : ℝ) ^ (m + 1) * M)
              = (s * s) * ((-1 : ℝ) ^ (m + 1)) ^ 2 * M := by ring
            _ = M := by rw [hs_sq, hsq, one_mul, one_mul]
        obtain ⟨yₙ, hyₙ_uv, hyₙ_val⟩ := nudge_Ioo prev (x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
          (x ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
          hprev_lt (Or.inr rfl)
          (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc ha_prev (hx_Icc ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).2))
          ha_prev (hx_Icc ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).2
          (s * (-1 : ℝ) ^ (m + 1))
          (by rw [abs_mul, hs_abs, one_mul, abs_pow, abs_neg, abs_one, one_pow])
          halt_last
        have hyₙ_ab : yₙ ∈ Set.Ioo a b :=
          ⟨lt_of_le_of_lt ha_prev hyₙ_uv.1,
            lt_of_lt_of_le hyₙ_uv.2 (hx_Icc ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).2⟩
        let y : Fin (m + 2) → ℝ := fun j ↦
          if j.1 = 0 then y₀ else if j.1 = m + 1 then yₙ else x j
        refine ⟨y, fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
        · have hij' : i.1 < j.1 := hij
          have hi_lt : i.1 < m + 2 := i.2
          have hj_lt : j.1 < m + 2 := j.2
          have hj0 : j.1 ≠ 0 := by omega
          have hin : i.1 ≠ m + 1 := by omega
          rcases eq_or_ne i.1 0 with hi0 | hi0_ne <;>
            rcases eq_or_ne j.1 (m + 1) with hjn | hjn_ne
          · have hyi : y i = y₀ := by dsimp [y]; simp [hi0]
            have hyj : y j = yₙ := by dsimp [y]; simp [hjn]
            rw [hyi, hyj]
            rcases eq_or_ne m 0 with rfl | hm0
            · have hprev_eq : prev = y₀ := rfl
              exact hprev_eq ▸ hyₙ_uv.1
            · have hprev_eq : prev = x ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ := by
                dsimp [prev]; simp [hm0]
              have h1m : x ⟨1, Nat.succ_lt_succ m.succ_pos⟩ ≤
                  x ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ :=
                hx_mono.monotone (Fin.mk_le_mk.mpr (by omega))
              exact lt_trans hy₀_uv.2 (lt_of_le_of_lt h1m (hprev_eq ▸ hyₙ_uv.1))
          · have hyi : y i = y₀ := by dsimp [y]; simp [hi0]
            have hyj : y j = x j := by dsimp [y]; simp [hj0, hjn_ne]
            rw [hyi, hyj]
            exact hy₀_uv.2.trans_le (hx_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
          · have hyi : y i = x i := by dsimp [y]; simp [hi0_ne, hin]
            have hyj : y j = yₙ := by dsimp [y]; simp [hjn]
            rw [hyi, hyj]
            have hmn0 : m ≠ 0 := by omega
            have hprev_eq : prev = x ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩ := by
              dsimp [prev]; simp [hmn0]
            exact (hx_mono.monotone (Fin.mk_le_mk.mpr (by omega) :
              i ≤ ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)).trans_lt (hprev_eq ▸ hyₙ_uv.1)
          · have hyi : y i = x i := by dsimp [y]; simp [hi0_ne, hin]
            have hyj : y j = x j := by dsimp [y]; simp [hj0, hjn_ne]
            rw [hyi, hyj]
            exact hx_mono hij
        · have hj_lt : j.1 < m + 2 := j.2
          dsimp [y]
          split_ifs with hj0 hjn
          · exact hy₀_ab
          · exact hyₙ_ab
          · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
            have hj_le : (j : ℕ) < m + 1 := by omega
            exact ⟨lt_of_le_of_lt (hx_Icc 0).1 (hx_mono (Fin.mk_lt_mk.mpr hj_pos)),
              lt_of_lt_of_le (hx_mono (Fin.mk_lt_mk.mpr hj_le))
                (hx_Icc ⟨m + 1, Nat.lt_succ_self (m + 1)⟩).2⟩
        · dsimp [y]
          split_ifs with hj0 hjn
          · rw [hj0]; simpa [mul_assoc] using hy₀_val
          · rw [hjn]; simpa [mul_assoc] using hyₙ_val
          · have hj_alt := halt j
            rw [hp_norm] at hj_alt
            rw [mul_assoc, hj_alt]
            have hsq : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            calc s * ((-1 : ℝ) ^ (j : ℕ) * (s * (-1 : ℝ) ^ (j : ℕ) * M))
                = (s * s) * ((-1 : ℝ) ^ (j : ℕ)) ^ 2 * M := by ring
              _ = M := by rw [hs_sq, hsq, one_mul, one_mul]
              _ ≥ M - η / 2 := by linarith
    obtain ⟨y, hy_mono, hy_ab, hy_alt⟩ := hy_exists
    let lastIdx : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let δ : ℝ := min ((b - a) / 2) (min (y 0 - a) (b - y lastIdx))
    have hδ_pos : 0 < δ := lt_min (by positivity)
      (lt_min (sub_pos.mpr (hy_ab 0).1) (sub_pos.mpr (hy_ab lastIdx).2))
    refine ⟨δ, hδ_pos, fun d hd_pos hd_lt ↦ ?_⟩
    have hd0 : 0 < d := Set.mem_Ioi.mp hd_pos
    have hd' : d < δ := by simpa [Real.dist_eq, abs_of_pos hd0] using hd_lt
    have hd_ba : d < (b - a) / 2 := lt_of_lt_of_le hd' (min_le_left _ _)
    have hd_ya : d < y 0 - a := lt_of_lt_of_le hd' ((min_le_right _ _).trans (min_le_left _ _))
    have hd_by : d < b - y lastIdx :=
      lt_of_lt_of_le hd' ((min_le_right _ _).trans (min_le_right _ _))
    have hsub : Set.Icc (a + d) (b - d) ⊆ Set.Icc a b :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hupper : weightedChebyshevNorm w (Set.Icc (a + d) (b - d)) n ≤ M :=
      weightedChebyshevNorm_mono_set hsub n fun q _ _ ↦
        Polynomial.bddAbove_weightedSupNorm isCompact_Icc hw q
    have hy_Icc_d : ∀ j : Fin (n + 1), y j ∈ Set.Icc (a + d) (b - d) := fun j ↦
      ⟨by linarith [hy_mono.monotone (Fin.zero_le j)],
        by linarith [hy_mono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp j.2) : j ≤ lastIdx)]⟩
    have hlower : M - η / 2 ≤ weightedChebyshevNorm w (Set.Icc (a + d) (b - d)) n :=
      le_weightedChebyshevNorm_of_alternating isCompact_Icc (hw.mono hsub) hp_cheb.1 hp_cheb.2.1
        hy_mono hy_Icc_d (fun j ↦ hw_nonneg _ (Ioo_subset_Icc_self (hy_ab j))) hs_mem
        fun j ↦ by simpa [mul_assoc] using hy_alt j
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Continuity of real weighted Chebyshev constants on `[a, b]` under locally uniform
convergence of weights on `(a, b)` together with uniform endpoint domination at `a` and `b`. -/
theorem tendsto_weightedChebyshevNorm_of_locallyUniform {ι : Type*} {l : Filter ι}
    {W_seq : ι → ℝ → ℝ} {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) (n : ℕ)
    (hW_loc : ∀ a' b' : ℝ, a < a' → b' < b → TendstoUniformlyOn W_seq w l (Set.Icc a' b'))
    (hW_bdry : ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l,
      ∀ x ∈ Set.Icc a b, x ∉ Set.Ioo (a + δ) (b - δ) → |W_seq i x| ≤ w x + ε) :
    Tendsto (fun i ↦ weightedChebyshevNorm (W_seq i) (Set.Icc a b) n) l
      (𝓝 (weightedChebyshevNorm w (Set.Icc a b) n)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  set M : ℝ := weightedChebyshevNorm w (Set.Icc a b) n
  have hpoint_bound : ∀ (ε : ℝ) (hε : 0 < ε),
      ∀ᶠ i in l, ∀ x ∈ Set.Icc a b, |W_seq i x| ≤ w x + ε := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hev_b⟩ := hW_bdry ε hε
    let d : ℝ := min δ ((b - a) / 4)
    have hd_pos : 0 < d := lt_min hδ_pos (by positivity)
    have hev_u := Metric.tendstoUniformlyOn_iff.mp
      (hW_loc (a + d) (b - d) (by linarith) (by linarith)) ε hε
    refine (hev_b.and hev_u).mono fun i ⟨hb, hu⟩ x hx ↦ ?_
    by_cases hx_in : x ∈ Set.Ioo (a + d) (b - d)
    · have hsub : |w x - W_seq i x| < ε := hu x (Ioo_subset_Icc_self hx_in)
      have habs : |W_seq i x| ≤ |w x| + |w x - W_seq i x| := by
        calc |W_seq i x| = |w x + (W_seq i x - w x)| := by ring_nf
          _ ≤ |w x| + |W_seq i x - w x| := abs_add_le _ _
          _ = |w x| + |w x - W_seq i x| := by rw [abs_sub_comm]
      rw [abs_of_nonneg (hw_nonneg x hx)] at habs
      linarith
    · refine hb x hx fun hx_δ ↦ hx_in ?_
      exact ⟨by linarith [min_le_left δ ((b - a) / 4), hx_δ.1],
        by linarith [min_le_left δ ((b - a) / 4), hx_δ.2]⟩
  have hev_bdd : ∃ B_W : ℝ, ∀ᶠ i in l, ∀ x ∈ Set.Icc a b, |W_seq i x| ≤ B_W := by
    refine ⟨weightedSupNorm w (Set.Icc a b) 1 + 1,
      (hpoint_bound 1 one_pos).mono fun i hi x hx ↦ ?_⟩
    have hw_le : w x ≤ weightedSupNorm w (Set.Icc a b) 1 := by
      simpa [abs_of_nonneg (hw_nonneg x hx)] using
        le_weightedSupNorm_of_continuousOn isCompact_Icc hw 1 hx
    linarith [hi x hx]
  obtain ⟨B_W, hB_W⟩ := hev_bdd
  have hev_lower : ∀ᶠ i in l, M - η < weightedChebyshevNorm (W_seq i) (Set.Icc a b) n := by
    rcases eq_or_lt_of_le (weightedChebyshevNorm_nonneg w (Set.Icc a b) n) with hM0 | hM_pos
    · exact Eventually.of_forall fun i ↦ by
        linarith [weightedChebyshevNorm_nonneg (W_seq i) (Set.Icc a b) n]
    · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (tendsto_weightedChebyshevNorm_Icc_Ioo_nhdsWithin hab hw hw_nonneg n) (η / 2) (half_pos hη)
      let d₁ : ℝ := min (δ₁ / 2) ((b - a) / 4)
      have hd₁_pos : 0 < d₁ := lt_min (half_pos hδ₁_pos) (by positivity)
      have hd₁_lt : dist d₁ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hd₁_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
      have hM_d₁ := hδ₁ hd₁_pos hd₁_lt
      rw [Real.dist_eq, abs_lt] at hM_d₁
      let I₁ : Set ℝ := Set.Icc (a + d₁) (b - d₁)
      have hI₁_sub : I₁ ⊆ Set.Icc a b := Icc_subset_Icc (by linarith) (by linarith)
      have hev_I₁ := Metric.tendsto_nhds.mp
        (tendsto_weightedChebyshevNorm_of_tendstoUniformlyOn isCompact_Icc (hw.mono hI₁_sub) n
          (hW_loc (a + d₁) (b - d₁) (by linarith) (by linarith))) (η / 2) (half_pos hη)
      refine (hev_I₁.and hB_W).mono fun i ⟨hi_I₁, hi_bdd⟩ ↦ ?_
      rw [Real.dist_eq, abs_lt] at hi_I₁
      have hB_nn : 0 ≤ B_W := le_trans (abs_nonneg _) (hi_bdd a (left_mem_Icc.mpr hab.le))
      have hmono := weightedChebyshevNorm_mono_set hI₁_sub n fun q _ _ ↦ by
        refine ⟨B_W * weightedSupNorm (fun _ ↦ 1) (Set.Icc a b) q, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [abs_mul]
        have h1c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc a b) := continuousOn_const
        exact mul_le_mul (hi_bdd x hx)
          (by simpa using le_weightedSupNorm_of_continuousOn isCompact_Icc h1c q hx)
          (abs_nonneg _) hB_nn
      linarith
  have hev_upper : ∀ᶠ i in l, weightedChebyshevNorm (W_seq i) (Set.Icc a b) n < M + η := by
    obtain ⟨p₀, hp₀⟩ := exists_isWeightedChebyshev isCompact_Icc hw n
    let U₀ : ℝ := weightedSupNorm (fun _ ↦ 1) (Set.Icc a b) p₀ + 1
    have hU₀_pos : 0 < U₀ := by linarith [weightedSupNorm_nonneg (fun _ ↦ 1) (Set.Icc a b) p₀]
    refine (hpoint_bound (η / (2 * U₀)) (by positivity)).mono fun i hi ↦ ?_
    have hsup : weightedSupNorm (W_seq i) (Set.Icc a b) p₀ ≤ M + η / 2 := by
      refine weightedSupNorm_le_of_nonempty (nonempty_Icc.mpr hab.le) fun x hx ↦ ?_
      have hw_le : w x * |p₀.eval x| ≤ M := by
        simpa [abs_mul, abs_of_nonneg (hw_nonneg x hx), hp₀.2.2] using
          le_weightedSupNorm_of_continuousOn isCompact_Icc hw p₀ hx
      have h1c : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc a b) := continuousOn_const
      have h1_le : |p₀.eval x| ≤ weightedSupNorm (fun _ ↦ 1) (Set.Icc a b) p₀ := by
        simpa using le_weightedSupNorm_of_continuousOn isCompact_Icc h1c p₀ hx
      have hmul_le : (η / (2 * U₀)) * |p₀.eval x| ≤ η / 2 := by
        calc (η / (2 * U₀)) * |p₀.eval x|
            ≤ (η / (2 * U₀)) * U₀ :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = η / 2 := by field_simp [hU₀_pos.ne']
      rw [abs_mul]
      calc |W_seq i x| * |p₀.eval x|
          ≤ (w x + η / (2 * U₀)) * |p₀.eval x| :=
            mul_le_mul_of_nonneg_right (hi x hx) (abs_nonneg _)
        _ = w x * |p₀.eval x| + (η / (2 * U₀)) * |p₀.eval x| := add_mul _ _ _
        _ ≤ M + η / 2 := add_le_add hw_le hmul_le
    have hmin := weightedChebyshevNorm_le (w := W_seq i) (K := Set.Icc a b) hp₀.1 hp₀.2.1
    linarith
  refine (hev_upper.and hev_lower).mono fun i ⟨hu, hl⟩ ↦ ?_
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Continuity of real weighted Chebyshev constants on `[a, b]` when weights converge locally
uniformly on `(a, b)` and are dominated in absolute value by the limit weight on `[a, b]`. -/
theorem tendsto_weightedChebyshevNorm_of_locallyUniform_le {ι : Type*} {l : Filter ι}
    {W_seq : ι → ℝ → ℝ} {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw : ContinuousOn w (Set.Icc a b)) (hw_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ w x) (n : ℕ)
    (hW_loc : ∀ a' b' : ℝ, a < a' → b' < b → TendstoUniformlyOn W_seq w l (Set.Icc a' b'))
    (hW_le : ∀ᶠ i in l, ∀ x ∈ Set.Icc a b, |W_seq i x| ≤ w x) :
    Tendsto (fun i ↦ weightedChebyshevNorm (W_seq i) (Set.Icc a b) n) l
      (𝓝 (weightedChebyshevNorm w (Set.Icc a b) n)) :=
  tendsto_weightedChebyshevNorm_of_locallyUniform hab hw hw_nonneg n hW_loc
    fun ε hε ↦ ⟨(b - a) / 2, by positivity,
      hW_le.mono fun _ hi x hx _ ↦ (hi x hx).trans (le_add_of_nonneg_right hε.le)⟩

end

end WeightContinuity

end Polynomial

