module

public import PaperLib.Analysis.PolyaSchur.Sufficiency

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Polynomial

/-!
# Low-Rank Classification and Wronskian Orientation Locking for Hyperbolicity Preservers

This module establishes the first two pillars of the necessity proof for Borcea–Brändén's
univariate characterization theorem (Borcea–Brändén 2009, Section 3):

1. **Rank-at-most-two classification**: every hyperbolicity preserver `T : ℝ[X] →ₗ[ℝ] ℝ[X]` whose
   image contains no three `ℝ`-linearly independent polynomials (in particular, whenever
   `Module.rank ℝ (LinearMap.range T) ≤ 2`) belongs to `IsRankAtMostTwoInterlacingOp`.
2. **Wronskian orientation locking above rank two**: for `n ≥ 2`, if `T` maps three polynomials of
   degree at most `n` to `ℝ`-linearly independent polynomials, then the multivariate polynomial
   `wronskianMvPoly T (n - 1)` encoding `Im ((T (X q_t))(i) * conj ((T q_t)(i)))` for
   `q_t(X) = ∏ j, (X + t_j)` is nonzero and has constant sign (nonnegative everywhere or
   nonpositive everywhere) on `ℝ^(n - 1)`.

## Main declarations

* `Polynomial.IsHyperbolicityPreserver.isRankAtMostTwoInterlacingOp_of_not_exists_three`,
  `Polynomial.IsHyperbolicityPreserver.isRankAtMostTwoInterlacingOp_of_rank_range_le_two`:
  rank-at-most-two necessity for hyperbolicity preservers.
* `Polynomial.prodLinear`, `Polynomial.isRealHyperbolic_prodLinear`,
  `Polynomial.degree_prodLinear`, `Polynomial.liftProdLinear`, `Polynomial.eval_liftProdLinear`,
  `Polynomial.wronskianVal`, `Polynomial.wronskianMvPoly`, `Polynomial.eval_wronskianMvPoly`:
  real-rooted linear-factor products and the polynomial upper-half-plane Wronskian.
* `Polynomial.eq_zero_of_forall_apply_X_add_C_pow_eq_zero`:
  vanishing on all shifted powers `(X + C t)^n` forces vanishing on polynomials of degree `≤ n`.
* `Polynomial.IsHyperbolicityPreserver.wronskianMvPoly_ne_zero`,
  `Polynomial.IsHyperbolicityPreserver.not_exists_pos_and_neg_wronskianMvPoly`:
  nonvanishing and global sign locking of `wronskianMvPoly` above rank two.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology Nat

namespace Polynomial

/-! ### Section 1: Rank-at-most-two hyperbolicity preserver classification -/

private lemma exists_leftInverse_linearCombination {m : ℕ} {v : Fin m → ℝ[X]}
    (hli : LinearIndependent ℝ v) :
    ∃ L : ℝ[X] →ₗ[ℝ] (Fin m → ℝ),
      L.comp (Fintype.linearCombination ℝ v) = LinearMap.id := by
  refine LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℝ v) ?_
  rw [LinearMap.ker_eq_bot]
  intro x y hxy
  have h0 : (Fintype.linearCombination ℝ v) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hsub := Fintype.linearIndependent_iff.mp hli (x - y)
    (by simpa [Fintype.linearCombination_apply] using h0)
  ext i
  exact sub_eq_zero.mp (hsub i)

private lemma linearMap_ext_X_pow {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {φ ψ : ℝ[X] →ₗ[ℝ] M} (h : ∀ k : ℕ, φ (X ^ k) = ψ (X ^ k)) : φ = ψ := by
  refine LinearMap.ext fun p ↦ ?_
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, map_smul, h n]

private lemma functional_apply_test_poly (φ : ℝ[X] →ₗ[ℝ] ℝ) {r₀ j : ℕ} (hrj : r₀ < j) (t : ℝ)
    (hmid : ∀ r, r₀ < r → r < j → φ (X ^ r) = 0) :
    φ (X ^ r₀ * (X - C t) * (X + 1) ^ (j - r₀ - 1)) = φ (X ^ j) - t * φ (X ^ r₀) := by
  set m : ℕ := j - r₀ - 1
  have hmj : r₀ + m + 1 = j := by omega
  have hpow : (X + 1 : ℝ[X]) ^ m = ∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) • X ^ l := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [one_pow, mul_one, ← map_natCast C, mul_comm, ← smul_eq_C_mul]
  have hexp : X ^ r₀ * (X - C t) * (X + 1) ^ m =
      (∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) • X ^ (r₀ + l + 1)) -
        t • (∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) • X ^ (r₀ + l)) := by
    rw [hpow, mul_sub, sub_mul, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_smul_comm, ← pow_succ, ← pow_add, show r₀ + 1 + l = r₀ + l + 1 by omega]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [smul_eq_C_mul, pow_add]
      ring
  rw [hexp, map_sub, map_smul, smul_eq_mul, map_sum, map_sum]
  have hs1 :
      (∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * φ (X ^ (r₀ + l + 1))) = φ (X ^ j) := by
    rw [Finset.sum_eq_single m]
    · simp [hmj]
    · intro l hl hlm
      have hlt : l < m := by have := Finset.mem_range.mp hl; omega
      rw [hmid (r₀ + l + 1) (by omega) (by omega), mul_zero]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have hs2 : (∑ l ∈ Finset.range (m + 1), (m.choose l : ℝ) * φ (X ^ (r₀ + l))) = φ (X ^ r₀) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro l hl hl0
      have hlt : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [hmid (r₀ + l) (by omega) (by omega), mul_zero]
    · intro h0_not
      exact False.elim (h0_not (Finset.mem_range.mpr (Nat.succ_pos m)))
  have h1 : (∑ x ∈ Finset.range (m + 1), φ ((m.choose x : ℝ) • X ^ (r₀ + x + 1))) = φ (X ^ j) := by
    simpa [map_smul, smul_eq_mul] using hs1
  have h2 : (∑ x ∈ Finset.range (m + 1), φ ((m.choose x : ℝ) • X ^ (r₀ + x))) = φ (X ^ r₀) := by
    simpa [map_smul, smul_eq_mul] using hs2
  rw [h1, h2]

private lemma functional_eq_smul_of_ker_le_on_hyperbolic {α β : ℝ[X] →ₗ[ℝ] ℝ}
    (h : ∀ f : ℝ[X], IsRealHyperbolic f → β f = 0 → α f = 0) :
    ∃ c : ℝ, α = c • β := by
  classical
  by_cases hex : ∃ k : ℕ, β (X ^ k) ≠ 0
  · let i₀ : ℕ := Nat.find hex
    have hβ_i₀ : β (X ^ i₀) ≠ 0 := Nat.find_spec hex
    have hβ_lt : ∀ k < i₀, β (X ^ k) = 0 := fun k hk ↦ by
      by_contra hne; exact Nat.find_min hex hk hne
    set c : ℝ := α (X ^ i₀) / β (X ^ i₀)
    let α' : ℝ[X] →ₗ[ℝ] ℝ := α - c • β
    have hα'_ker : ∀ f : ℝ[X], IsRealHyperbolic f → β f = 0 → α' f = 0 := fun f hf hβ0 ↦ by
      simp [α', h f hf hβ0, hβ0]
    have hα'_i₀ : α' (X ^ i₀) = 0 := by
      simp [α', c, div_mul_cancel₀ _ hβ_i₀]
    have hall : ∀ j : ℕ, α' (X ^ j) = 0 := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases lt_trichotomy j i₀ with hlt | rfl | hgt
        · exact hα'_ker (X ^ j) (isRealHyperbolic_X.pow j) (hβ_lt j hlt)
        · exact hα'_i₀
        · let S : Finset ℕ := (Finset.range j).filter fun r ↦ β (X ^ r) ≠ 0
          have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt, hβ_i₀⟩
          set r₀ : ℕ := S.max' ⟨i₀, hi₀_mem⟩
          have hr₀_mem : r₀ ∈ S := Finset.max'_mem S ⟨i₀, hi₀_mem⟩
          have hr₀_lt : r₀ < j := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
          have hβ_r₀ : β (X ^ r₀) ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
          have hβ_mid : ∀ r, r₀ < r → r < j → β (X ^ r) = 0 := fun r h1 h2 ↦ by
            by_contra hne
            have hrmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hne⟩
            exact not_le_of_gt h1 (Finset.le_max' S r hrmem)
          have hα'_mid : ∀ r, r₀ < r → r < j → α' (X ^ r) = 0 := fun r _ h2 ↦ ih r h2
          set t : ℝ := β (X ^ j) / β (X ^ r₀)
          let p : ℝ[X] := X ^ r₀ * (X - C t) * (X + 1) ^ (j - r₀ - 1)
          have hp_hyp : IsRealHyperbolic p := by
            have hx1 : (X + 1 : ℝ[X]) = X + C 1 := by simp
            dsimp only [p]
            rw [hx1]
            exact ((isRealHyperbolic_X.pow r₀).mul (isRealHyperbolic_X_sub_C t)).mul
              ((isRealHyperbolic_X_add_C 1).pow _)
          have hβp : β p = 0 := by
            rw [functional_apply_test_poly β hr₀_lt t hβ_mid]
            dsimp only [t]
            rw [div_mul_cancel₀ _ hβ_r₀, sub_self]
          have hα'p : α' p = α' (X ^ j) := by
            rw [functional_apply_test_poly α' hr₀_lt t hα'_mid, ih r₀ hr₀_lt, mul_zero, sub_zero]
          rw [← hα'p]
          exact hα'_ker p hp_hyp hβp
    refine ⟨c, ?_⟩
    apply linearMap_ext_X_pow
    intro k
    have hk := hall k
    simp only [α', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at hk
    exact hk
  · push Not at hex
    refine ⟨0, ?_⟩
    apply linearMap_ext_X_pow
    intro k
    simp [h (X ^ k) (isRealHyperbolic_X.pow k) (hex k)]

/-- Every hyperbolicity preserver `T : ℝ[X] →ₗ[ℝ] ℝ[X]` admitting no three `ℝ`-linearly independent
images belongs to `IsRankAtMostTwoInterlacingOp`. -/
theorem IsHyperbolicityPreserver.isRankAtMostTwoInterlacingOp_of_not_exists_three
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : IsHyperbolicityPreserver T)
    (hno3 : ¬ ∃ f₀ f₁ f₂ : ℝ[X], LinearIndependent ℝ ![T f₀, T f₁, T f₂]) :
    IsRankAtMostTwoInterlacingOp T := by
  by_cases hex2 : ∃ f₀ f₁ : ℝ[X], LinearIndependent ℝ ![T f₀, T f₁]
  · obtain ⟨f₀, f₁, hli2⟩ := hex2
    set P : ℝ[X] := T f₀
    set R : ℝ[X] := T f₁
    obtain ⟨L, hL⟩ := exists_leftInverse_linearCombination hli2
    let α : ℝ[X] →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin 2)).comp (L.comp T)
    let β : ℝ[X] →ₗ[ℝ] ℝ := (LinearMap.proj (1 : Fin 2)).comp (L.comp T)
    have hL_PR : ∀ a b : ℝ, L (a • P + b • R) = ![a, b] := fun a b ↦ by
      have happ : (Fintype.linearCombination ℝ ![P, R]) ![a, b] = a • P + b • R := by
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
      rw [← happ]
      exact LinearMap.congr_fun hL ![a, b]
    have hspan : ∀ f : ℝ[X], ∃ a b : ℝ, T f = a • P + b • R := fun f ↦ by
      have hdep : ¬ LinearIndependent ℝ ![P, R, T f] := fun h3 ↦ hno3 ⟨f₀, f₁, f, h3⟩
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨g, hg0, i, hgi⟩ := hdep
      rw [Fin.sum_univ_three] at hg0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg0
      by_cases hg2 : g 2 = 0
      · exfalso
        rw [hg2, zero_smul, add_zero] at hg0
        have hli' := Fintype.linearIndependent_iff.mp hli2 ![g 0, g 1] (by
          simpa [Fin.sum_univ_two] using hg0)
        fin_cases i
        · exact hgi (by simpa using hli' 0)
        · exact hgi (by simpa using hli' 1)
        · exact hgi hg2
      · refine ⟨-(g 0 / g 2), -(g 1 / g 2), ?_⟩
        have h1 : g 2 • T f = -(g 0) • P - (g 1) • R := by
          ext k
          have hc := congrArg (fun q : ℝ[X] ↦ q.coeff k) hg0
          simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero,
            coeff_sub, neg_mul] at hc ⊢
          linarith
        have h2 := congrArg ((g 2)⁻¹ • ·) h1
        simpa [smul_smul, inv_mul_cancel₀ hg2, div_eq_inv_mul, mul_comm, sub_eq_add_neg] using h2
    have hT_eq : T = rankTwoOp α β P R := by
      refine LinearMap.ext fun f ↦ ?_
      obtain ⟨a, b, hab⟩ := hspan f
      have hLf : L (T f) = ![a, b] := by rw [hab, hL_PR]
      have hαf : α f = a := by simp [α, hLf]
      have hβf : β f = b := by simp [β, hLf]
      rw [rankTwoOp_apply, hαf, hβf, hab]
    have hα0 : α f₀ = 1 := by simp [α, P, show L P = ![1, 0] by simpa using hL_PR 1 0]
    have hβ0 : β f₀ = 0 := by simp [β, P, show L P = ![1, 0] by simpa using hL_PR 1 0]
    have hα1 : α f₁ = 0 := by simp [α, R, show L R = ![0, 1] by simpa using hL_PR 0 1]
    have hβ1 : β f₁ = 1 := by simp [β, R, show L R = ![0, 1] by simpa using hL_PR 0 1]
    refine ⟨α, β, P, R, ?_, hT_eq⟩
    rw [hasSymmetricInterlacingRoots_iff_splits_linearCombination]
    intro a b
    by_cases hab : a = 0 ∧ b = 0
    · simp [hab.1, hab.2]
    · let γ : ℝ[X] →ₗ[ℝ] ℝ := b • α - a • β
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := fun h ↦ hab ⟨ha0, h⟩
        have hnot_smul : ¬ ∃ c : ℝ, β = c • γ := by
          rintro ⟨c, hc⟩
          have hval := LinearMap.congr_fun hc f₁
          simp [γ, ha0, hα1, hβ1] at hval
        have hex_f : ∃ f : ℝ[X], IsRealHyperbolic f ∧ γ f = 0 ∧ β f ≠ 0 := by
          by_contra hall; push Not at hall
          exact hnot_smul (functional_eq_smul_of_ker_le_on_hyperbolic hall)
        obtain ⟨f, hf_hyp, hγf, hβf⟩ := hex_f
        have hαf : α f = 0 := by
          simp only [γ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha0, zero_mul,
            sub_zero] at hγf
          exact (mul_eq_zero.mp hγf).resolve_left hb0
        have himg : IsRealHyperbolic (T f) := hT f hf_hyp
        rw [hT_eq, rankTwoOp_apply, hαf, zero_smul, zero_add] at himg
        have hscale : C a * P + C b * R = C (b / β f) * (β f • R) := by
          rw [ha0, C_0, zero_mul, zero_add, smul_eq_C_mul, ← mul_assoc, ← C_mul,
            div_mul_cancel₀ b hβf]
        rw [hscale]
        exact isRealHyperbolic_C_mul _ himg
      · have hnot_smul : ¬ ∃ c : ℝ, α = c • γ := by
          rintro ⟨c, hc⟩
          have hval1 := LinearMap.congr_fun hc f₁
          simp only [γ, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hα1, hβ1,
            mul_zero, zero_sub, mul_neg, mul_one] at hval1
          have hca : c * a = 0 := by linarith
          have hc0 : c = 0 := (mul_eq_zero.mp hca).resolve_right ha0
          have hval0 := LinearMap.congr_fun hc f₀
          simp [hc0, hα0] at hval0
        have hex_f : ∃ f : ℝ[X], IsRealHyperbolic f ∧ γ f = 0 ∧ α f ≠ 0 := by
          by_contra hall; push Not at hall
          exact hnot_smul (functional_eq_smul_of_ker_le_on_hyperbolic hall)
        obtain ⟨f, hf_hyp, hγf, hαf⟩ := hex_f
        have hrel : b * α f = a * β f := by
          simp only [γ, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at hγf
          exact hγf
        have himg : IsRealHyperbolic (T f) := hT f hf_hyp
        rw [hT_eq, rankTwoOp_apply] at himg
        have hscale : C a * P + C b * R = C (a / α f) * (α f • P + β f • R) := by
          have hβ_eq : (a / α f) * β f = b := by
            field_simp [hαf]; linarith
          rw [smul_eq_C_mul, smul_eq_C_mul, mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul,
            div_mul_cancel₀ a hαf, hβ_eq]
        rw [hscale]
        exact isRealHyperbolic_C_mul _ himg
  · by_cases hex1 : ∃ k : ℕ, T (X ^ k) ≠ 0
    · obtain ⟨k₀, hk₀⟩ := hex1
      set P : ℝ[X] := T (X ^ k₀)
      have hP_hyp : IsRealHyperbolic P := hT (X ^ k₀) (isRealHyperbolic_X.pow k₀)
      obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, P.coeff n₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hk₀ (by ext n; simpa using hall n)
      let α : ℝ[X] →ₗ[ℝ] ℝ := (P.coeff n₀)⁻¹ • ((lcoeff ℝ n₀).comp T)
      have hspan1 : ∀ f : ℝ[X], T f = α f • P := fun f ↦ by
        have hdep : ¬ LinearIndependent ℝ ![P, T f] := fun h2 ↦ hex2 ⟨X ^ k₀, f, h2⟩
        rw [Fintype.linearIndependent_iff] at hdep
        push Not at hdep
        obtain ⟨g, hg0, i, hgi⟩ := hdep
        rw [Fin.sum_univ_two] at hg0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg0
        have hg1 : g 1 ≠ 0 := by
          intro hg1_0
          rw [hg1_0, zero_smul, add_zero] at hg0
          have hg0_0 : g 0 = 0 := (smul_eq_zero.mp hg0).resolve_right hk₀
          fin_cases i <;> [exact hgi hg0_0; exact hgi hg1_0]
        have hTf : T f = (-(g 0 / g 1)) • P := by
          have h1 : g 1 • T f = (-(g 0)) • P := by
            ext k
            have hc := congrArg (fun q : ℝ[X] ↦ q.coeff k) hg0
            simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero,
              neg_mul] at hc ⊢
            linarith
          have h2 := congrArg ((g 1)⁻¹ • ·) h1
          simpa [smul_smul, inv_mul_cancel₀ hg1, div_eq_inv_mul, mul_comm] using h2
        have hαf : α f = -(g 0 / g 1) := by
          simp only [α, LinearMap.smul_apply, LinearMap.comp_apply, lcoeff_apply, hTf,
            AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          field_simp [hn₀]
        rw [hαf, hTf]
      refine ⟨α, 0, P, 0, ⟨hP_hyp, isRealHyperbolic_zero, Or.inr (Or.inl rfl)⟩, ?_⟩
      refine LinearMap.ext fun f ↦ ?_
      simp [rankTwoOp_apply, hspan1 f]
    · push Not at hex1
      have hT0 : T = 0 := linearMap_ext_X_pow fun k ↦ by simp [hex1 k]
      refine ⟨0, 0, 0, 0, ⟨isRealHyperbolic_zero, isRealHyperbolic_zero, Or.inl rfl⟩, ?_⟩
      refine LinearMap.ext fun f ↦ ?_
      simp [hT0]

/-- **Rank-at-most-two necessity**: every hyperbolicity preserver `T` on `ℝ[X]` with
`Module.rank ℝ (LinearMap.range T) ≤ 2` satisfies `IsRankAtMostTwoInterlacingOp T`. -/
theorem IsHyperbolicityPreserver.isRankAtMostTwoInterlacingOp_of_rank_range_le_two
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : IsHyperbolicityPreserver T)
    (hrk : Module.rank ℝ (LinearMap.range T) ≤ 2) :
    IsRankAtMostTwoInterlacingOp T := by
  refine hT.isRankAtMostTwoInterlacingOp_of_not_exists_three fun ⟨f₀, f₁, f₂, hli⟩ ↦ ?_
  have h3 : (3 : Cardinal) ≤ Module.rank ℝ (LinearMap.range T) := by
    rw [show (3 : Cardinal) = ((3 : ℕ) : Cardinal) by norm_num, Module.le_rank_iff]
    let v : Fin 3 → LinearMap.range T :=
      ![⟨T f₀, ⟨f₀, rfl⟩⟩, ⟨T f₁, ⟨f₁, rfl⟩⟩, ⟨T f₂, ⟨f₂, rfl⟩⟩]
    refine ⟨v, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
    have hval : (∑ i : Fin 3, g i • (![T f₀, T f₁, T f₂] i)) = 0 := by
      have hv : ∀ i : Fin 3, (v i : ℝ[X]) = ![T f₀, T f₁, T f₂] i := fun i ↦ by
        fin_cases i <;> rfl
      simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, hv] using
        congrArg Subtype.val hg
    exact Fintype.linearIndependent_iff.mp hli g hval
  exact not_le_of_gt (lt_of_lt_of_le (by norm_num : (2 : Cardinal) < 3) h3) hrk

/-! ### Section 2: Polynomial Wronskians of orders 2 and 3 -/

private noncomputable def wronskian2 (p₁ p₂ : ℝ[X]) : ℝ[X] :=
  p₁ * p₂.derivative - p₁.derivative * p₂

private noncomputable def wronskian3 (p₁ p₂ p₃ : ℝ[X]) : ℝ[X] :=
  p₁ * (p₂.derivative * p₃.derivative.derivative - p₂.derivative.derivative * p₃.derivative) -
    p₁.derivative * (p₂ * p₃.derivative.derivative - p₂.derivative.derivative * p₃) +
    p₁.derivative.derivative * (p₂ * p₃.derivative - p₂.derivative * p₃)

private lemma natDegree_eq_of_wronskian2_eq_zero {p₁ p₂ : ℝ[X]} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hw : wronskian2 p₁ p₂ = 0) : p₁.natDegree = p₂.natDegree := by
  have heq : p₁ * p₂.derivative = p₁.derivative * p₂ := sub_eq_zero.mp hw
  by_cases hd₁ : p₁.natDegree = 0
  · have hp₁' : p₁.derivative = 0 := derivative_eq_zero.mpr hd₁
    rw [hp₁', zero_mul] at heq
    have hp₂' : p₂.derivative = 0 := (mul_eq_zero.mp heq).resolve_left hp₁
    rw [hd₁, derivative_eq_zero.mp hp₂']
  · by_cases hd₂ : p₂.natDegree = 0
    · have hp₂' : p₂.derivative = 0 := derivative_eq_zero.mpr hd₂
      rw [hp₂', mul_zero] at heq
      have hp₁' : p₁.derivative = 0 := (mul_eq_zero.mp heq.symm).resolve_right hp₂
      rw [hd₂, derivative_eq_zero.mp hp₁']
    · have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (p₁.natDegree + p₂.natDegree - 1)) heq
      have hlhs : (p₁ * p₂.derivative).coeff (p₁.natDegree + p₂.natDegree - 1) =
          p₁.leadingCoeff * (p₂.leadingCoeff * (p₂.natDegree : ℝ)) := by
        rw [coeff_mul, Finset.sum_eq_single (p₁.natDegree, p₂.natDegree - 1)]
        · rw [coeff_derivative, show p₂.natDegree - 1 + 1 = p₂.natDegree by omega,
            show ((p₂.natDegree - 1 : ℕ) : ℝ) + 1 = (p₂.natDegree : ℝ) by
              exact_mod_cast (by omega : p₂.natDegree - 1 + 1 = p₂.natDegree)]
          rfl
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases ha : p₁.natDegree < a
          · rw [coeff_eq_zero_of_natDegree_lt ha, zero_mul]
          · have hne' : a ≠ p₁.natDegree ∨ b ≠ p₂.natDegree - 1 := by
              by_contra hboth
              push Not at hboth
              exact hne (Prod.ext hboth.1 hboth.2)
            have hb : p₂.natDegree < b + 1 := by omega
            rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt hb, zero_mul, mul_zero]
        · intro hnot
          exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
      have hrhs : (p₁.derivative * p₂).coeff (p₁.natDegree + p₂.natDegree - 1) =
          (p₁.leadingCoeff * (p₁.natDegree : ℝ)) * p₂.leadingCoeff := by
        rw [coeff_mul, Finset.sum_eq_single (p₁.natDegree - 1, p₂.natDegree)]
        · rw [coeff_derivative, show p₁.natDegree - 1 + 1 = p₁.natDegree by omega,
            show ((p₁.natDegree - 1 : ℕ) : ℝ) + 1 = (p₁.natDegree : ℝ) by
              exact_mod_cast (by omega : p₁.natDegree - 1 + 1 = p₁.natDegree)]
          rfl
        · rintro ⟨a, b⟩ hab hne
          rw [Finset.mem_antidiagonal] at hab
          by_cases hb : p₂.natDegree < b
          · rw [coeff_eq_zero_of_natDegree_lt hb, mul_zero]
          · have hne' : a ≠ p₁.natDegree - 1 ∨ b ≠ p₂.natDegree := by
              by_contra hboth
              push Not at hboth
              exact hne (Prod.ext hboth.1 hboth.2)
            have ha : p₁.natDegree < a + 1 := by omega
            rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt ha, zero_mul, zero_mul]
        · intro hnot
          exact False.elim (hnot (Finset.mem_antidiagonal.mpr (by omega)))
      rw [hlhs, hrhs] at hc
      have hlc₁ : p₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp₁
      have hlc₂ : p₂.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp₂
      have hcast : (p₂.natDegree : ℝ) = (p₁.natDegree : ℝ) := by
        apply mul_left_cancel₀ (mul_ne_zero hlc₁ hlc₂)
        linear_combination hc
      exact Nat.cast_injective hcast.symm

private lemma exists_dep2_of_wronskian2_eq_zero {p₁ p₂ : ℝ[X]} (hw : wronskian2 p₁ p₂ = 0) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • p₁ + b • p₂ = 0 := by
  by_cases hp₁ : p₁ = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hp₁]⟩
  by_cases hp₂ : p₂ = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hp₂]⟩
  have hdeg := natDegree_eq_of_wronskian2_eq_zero hp₁ hp₂ hw
  set a : ℝ := p₂.leadingCoeff
  set b : ℝ := -p₁.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hp₂
  refine ⟨a, b, Or.inl ha, ?_⟩
  by_contra hq0
  set q : ℝ[X] := a • p₁ + b • p₂
  have hwq : wronskian2 p₁ q = 0 := by
    have hcalc : wronskian2 p₁ q = b • wronskian2 p₁ p₂ := by
      simp only [wronskian2, q, derivative_add, smul_eq_C_mul, derivative_C_mul]
      ring
    rw [hcalc, hw, smul_zero]
  have hdeg_lt : q.natDegree < p₁.natDegree := by
    have hle : q.natDegree ≤ p₁.natDegree :=
      (natDegree_add_le _ _).trans (max_le (natDegree_smul_le a p₁)
        ((natDegree_smul_le b p₂).trans hdeg.symm.le))
    refine lt_of_le_of_ne hle fun h_eq ↦ ?_
    have htop : q.coeff p₁.natDegree = 0 := by
      simp only [q, coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, a, b]
      rw [← leadingCoeff, hdeg, ← leadingCoeff]
      ring
    exact (leadingCoeff_ne_zero.mpr hq0) (by rwa [leadingCoeff, h_eq])
  exact hdeg_lt.ne' (natDegree_eq_of_wronskian2_eq_zero hp₁ hq0 hwq)

private lemma mul_wronskian3_eq_wronskian2 (p₁ p₂ p₃ : ℝ[X]) :
    p₁ * wronskian3 p₁ p₂ p₃ = wronskian2 (wronskian2 p₁ p₂) (wronskian2 p₁ p₃) := by
  simp only [wronskian2, wronskian3, derivative_sub, derivative_mul]
  ring

private lemma not_linearIndependent_of_wronskian3_eq_zero {p₁ p₂ p₃ : ℝ[X]}
    (hw : wronskian3 p₁ p₂ p₃ = 0) :
    ¬ LinearIndependent ℝ ![p₁, p₂, p₃] := by
  intro hli
  by_cases hp₁ : p₁ = 0
  · have h0 := Fintype.linearIndependent_iff.mp hli ![1, 0, 0] (by
      simp [Fin.sum_univ_three, hp₁]) 0
    norm_num at h0
  · have hw2 : wronskian2 (wronskian2 p₁ p₂) (wronskian2 p₁ p₃) = 0 := by
      rw [← mul_wronskian3_eq_wronskian2, hw, mul_zero]
    obtain ⟨b, c, hbc, hcomb1⟩ := exists_dep2_of_wronskian2_eq_zero hw2
    have hw_comb : wronskian2 p₁ (b • p₂ + c • p₃) = 0 := by
      have hlin : wronskian2 p₁ (b • p₂ + c • p₃) =
          b • wronskian2 p₁ p₂ + c • wronskian2 p₁ p₃ := by
        simp only [wronskian2, derivative_add, smul_eq_C_mul, derivative_C_mul]
        ring
      rw [hlin, hcomb1]
    obtain ⟨u, v, huv, hcomb2⟩ := exists_dep2_of_wronskian2_eq_zero hw_comb
    have hsum : u • p₁ + (v * b) • p₂ + (v * c) • p₃ = 0 := by
      simpa [smul_add, mul_smul, add_assoc] using hcomb2
    have hzero := Fintype.linearIndependent_iff.mp hli ![u, v * b, v * c]
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
    have hu0 : u = 0 := hzero 0
    have hvb0 : v * b = 0 := hzero 1
    have hvc0 : v * c = 0 := hzero 2
    have hv : v ≠ 0 := huv.resolve_left (not_not.mpr hu0)
    rcases hbc with hb | hc
    · exact hb ((mul_eq_zero.mp hvb0).resolve_left hv)
    · exact hc ((mul_eq_zero.mp hvc0).resolve_left hv)

/-! ### Section 3: Uniform sign of the upper-half-plane Wronskian above rank two -/

/-- The monic real-rooted product `∏ j : Fin m, (X + C (t j))` of degree `m`. -/
noncomputable def prodLinear {m : ℕ} (t : Fin m → ℝ) : ℝ[X] :=
  ∏ j : Fin m, (X + C (t j))

theorem prodLinear_def {m : ℕ} (t : Fin m → ℝ) :
    prodLinear t = ∏ j : Fin m, (X + C (t j)) := rfl

/-- Every linear-factor product `prodLinear t` is real hyperbolic. -/
theorem isRealHyperbolic_prodLinear {m : ℕ} (t : Fin m → ℝ) :
    IsRealHyperbolic (prodLinear t) :=
  Splits.prod fun j _ ↦ isRealHyperbolic_X_add_C (t j)

/-- The degree of `prodLinear t` over `Fin m` is `(m : WithBot ℕ)`. -/
theorem degree_prodLinear {m : ℕ} (t : Fin m → ℝ) :
    (prodLinear t).degree = m := by
  rw [prodLinear, degree_prod]
  simp [degree_X_add_C]

/-- Multi-affine polynomial representation of `t ↦ L (prodLinear t)` in `MvPolynomial (Fin m) ℝ`. -/
noncomputable def liftProdLinear :
    (m : ℕ) → (ℝ[X] →ₗ[ℝ] ℝ) → MvPolynomial (Fin m) ℝ
  | 0, L => MvPolynomial.C (L 1)
  | m + 1, L =>
    MvPolynomial.rename Fin.succ (liftProdLinear m (L.comp (LinearMap.mulLeft ℝ X))) +
      MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (liftProdLinear m L)

/-- Evaluating `liftProdLinear m L` at `t : Fin m → ℝ` recovers `L (prodLinear t)`. -/
@[simp, grind =] theorem eval_liftProdLinear (m : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) (t : Fin m → ℝ) :
    MvPolynomial.eval t (liftProdLinear m L) = L (prodLinear t) := by
  induction m generalizing L with
  | zero =>
    simp [liftProdLinear, prodLinear]
  | succ m ih =>
    simp only [liftProdLinear, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    rw [ih (L.comp (LinearMap.mulLeft ℝ X)), ih L]
    have hprod : prodLinear t =
        X * prodLinear (t ∘ Fin.succ) + t 0 • prodLinear (t ∘ Fin.succ) := by
      rw [prodLinear, Fin.prod_univ_succ, smul_eq_C_mul, ← add_mul]
      rfl
    rw [hprod, map_add, map_smul, smul_eq_mul]
    rfl

/-- The upper-half-plane Wronskian functional `Im ((S (X * q))(i) * conj ((S q)(i)))`. -/
noncomputable def wronskianVal (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (q : ℝ[X]) : ℝ :=
  (aeval Complex.I (S (X * q)) * starRingEnd ℂ (aeval Complex.I (S q))).im

theorem wronskianVal_def (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (q : ℝ[X]) :
    wronskianVal S q =
      (aeval Complex.I (S (X * q)) * starRingEnd ℂ (aeval Complex.I (S q))).im := rfl

/-- The `m`-variate polynomial `t ↦ wronskianVal S (prodLinear t)`. -/
noncomputable def wronskianMvPoly (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (m : ℕ) :
    MvPolynomial (Fin m) ℝ :=
  let reMap : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ (aeval Complex.I p).re
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp [Complex.real_smul] }
  let imMap : ℝ[X] →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ (aeval Complex.I p).im
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp [Complex.real_smul] }
  liftProdLinear m (imMap.comp (S.comp (LinearMap.mulLeft ℝ X))) *
      liftProdLinear m (reMap.comp S) -
    liftProdLinear m (reMap.comp (S.comp (LinearMap.mulLeft ℝ X))) *
      liftProdLinear m (imMap.comp S)

/-- Evaluating `wronskianMvPoly S m` at `t` computes `wronskianVal S (prodLinear t)`. -/
@[simp, grind =] theorem eval_wronskianMvPoly (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (m : ℕ) (t : Fin m → ℝ) :
    MvPolynomial.eval t (wronskianMvPoly S m) = wronskianVal S (prodLinear t) := by
  simp only [wronskianMvPoly, map_sub, map_mul, eval_liftProdLinear, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.coe_mk, AddHom.coe_mk, wronskianVal,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma div_im_eq_mul_conj_im (u v : ℂ) :
    (u / v).im = (u * starRingEnd ℂ v).im * (Complex.normSq v)⁻¹ := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma linearDep_of_wronskianVal_eq_zero {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : IsHyperbolicityPreserver S) {q : ℝ[X]} (hq : IsRealHyperbolic q)
    (hw : wronskianVal S q = 0) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • S (X * q) + b • S q = 0 := by
  by_cases hSq0 : S q = 0
  · exact ⟨0, 1, Or.inr one_ne_zero, by simp [hSq0]⟩
  · have hSq_hyp : IsRealHyperbolic (S q) := hS q hq
    have hSqI : aeval Complex.I (S q) ≠ 0 :=
      hSq_hyp.aeval_ne_zero_of_im_pos hSq0 (by simp)
    have hdiv_im : (aeval Complex.I (S (X * q)) / aeval Complex.I (S q)).im = 0 := by
      rw [div_im_eq_mul_conj_im, show (aeval Complex.I (S (X * q)) *
        starRingEnd ℂ (aeval Complex.I (S q))).im = wronskianVal S q from rfl, hw, zero_mul]
    set c : ℝ := (aeval Complex.I (S (X * q)) / aeval Complex.I (S q)).re
    have hc_eq : aeval Complex.I (S (X * q)) = (c : ℂ) * aeval Complex.I (S q) := by
      have hdiv_eq : aeval Complex.I (S (X * q)) / aeval Complex.I (S q) = (c : ℂ) :=
        Complex.ext rfl (by simp [hdiv_im])
      exact (div_eq_iff hSqI).mp hdiv_eq
    let R : ℝ[X] := S (X * q) - c • S q
    have hR_eq : R = S ((X - C c) * q) := by
      simp [R, sub_mul, ← smul_eq_C_mul]
    have hR_hyp : IsRealHyperbolic R := by
      rw [hR_eq]
      exact hS _ ((isRealHyperbolic_X_sub_C c).mul hq)
    have hRI : aeval Complex.I R = 0 := by
      simp [R, Complex.real_smul, hc_eq]
    have hR0 : R = 0 := by
      by_contra hRne
      exact hR_hyp.aeval_ne_zero_of_im_pos hRne (by simp) hRI
    exact ⟨1, -c, Or.inl one_ne_zero, by simpa [R, sub_eq_add_neg] using hR0⟩

private noncomputable def shiftCurvePoly (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) (φ : ℝ[X] →ₗ[ℝ] ℝ) :
    ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℝ) * φ (S (X ^ k))) * X ^ (n - k)

private lemma eval_shiftCurvePoly (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) (φ : ℝ[X] →ₗ[ℝ] ℝ) (t : ℝ) :
    (shiftCurvePoly S n φ).eval t = φ (S ((X + C t) ^ n)) := by
  have hpow : (X + C t) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) * t ^ (n - k)) • X ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← C_pow, ← map_natCast C, smul_eq_C_mul, C_mul]
    ring
  rw [shiftCurvePoly, eval_finsetSum, hpow, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul]
  ring

private lemma derivative_shiftCurvePoly (S : ℝ[X] →ₗ[ℝ] ℝ[X]) {n : ℕ} (hn : 1 ≤ n)
    (φ : ℝ[X] →ₗ[ℝ] ℝ) :
    (shiftCurvePoly S n φ).derivative = C (n : ℝ) * shiftCurvePoly S (n - 1) φ := by
  rw [shiftCurvePoly, shiftCurvePoly, derivative_sum, Finset.mul_sum]
  have hsplit : Finset.range (n + 1) = insert n (Finset.range n) := by
    rw [← Finset.range_add_one]
  rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
  have htop : (C ((n.choose n : ℝ) * φ (S (X ^ n))) * X ^ (n - n)).derivative = 0 := by simp
  rw [htop, zero_add, show n - 1 + 1 = n by omega]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hchoose : (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
    have hnat : n.choose k * (n - k) = n * (n - 1).choose k := by
      have h1 := Nat.choose_mul_succ_eq (n - 1) k
      have h2 : n - 1 + 1 = n := by omega
      rw [h2] at h1
      linarith
    exact_mod_cast hnat
  have hC : C (n.choose k : ℝ) * C ((n - k : ℕ) : ℝ) =
      C (n : ℝ) * C ((n - 1).choose k : ℝ) := by
    simp only [← C_mul, hchoose]
  rw [derivative_C_mul, derivative_X_pow, show n - k - 1 = n - 1 - k by omega]
  simp only [C_mul]
  linear_combination C (φ (S (X ^ k))) * X ^ (n - 1 - k) * hC

private lemma shiftCurvePoly_eq_zero_iff (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) (φ : ℝ[X] →ₗ[ℝ] ℝ) :
    shiftCurvePoly S n φ = 0 ↔ ∀ g : ℝ[X], g.natDegree ≤ n → φ (S g) = 0 := by
  refine ⟨fun h0 g hg ↦ ?_, fun hall ↦ ?_⟩
  · have hmon : ∀ k ≤ n, φ (S (X ^ k)) = 0 := fun k hk ↦ by
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (n - k)) h0
      rw [coeff_zero, shiftCurvePoly, finsetSum_coeff, Finset.sum_eq_single k] at hc
      · simp only [coeff_C_mul, coeff_X_pow, ite_true, mul_one] at hc
        have hch : (n.choose k : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
        exact (mul_eq_zero.mp hc).resolve_left hch
      · intro j hj hjk
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [coeff_C_mul, coeff_X_pow]
        split_ifs with heq
        · omega
        · ring
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    have hsum : g = ∑ k ∈ Finset.range (n + 1), g.coeff k • X ^ k := by
      ext m
      rw [finsetSum_coeff]
      by_cases hmn : m ≤ n
      · rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [Ne.symm hkm]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), eq_comm]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn := Finset.mem_range.mp hk
        simp [show m ≠ k by omega]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [map_smul, map_smul, hmon k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]
  · rw [shiftCurvePoly]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : (X ^ k : ℝ[X]).natDegree ≤ n := by
      simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hall (X ^ k) hkn, mul_zero, C_0, zero_mul]

/-- If `S : ℝ[X] →ₗ[ℝ] ℝ[X]` vanishes on `(X + C t) ^ n` for every `t : ℝ`, then `S` vanishes on
every polynomial of degree at most `n`. -/
theorem eq_zero_of_forall_apply_X_add_C_pow_eq_zero (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ)
    (h : ∀ t : ℝ, S ((X + C t) ^ n) = 0) {f : ℝ[X]} (hf : f.degree ≤ n) :
    S f = 0 := by
  ext r
  rw [coeff_zero]
  have hcurve0 : shiftCurvePoly S n (lcoeff ℝ r) = 0 :=
    Polynomial.funext fun t ↦ by rw [eval_zero, eval_shiftCurvePoly, h t, map_zero]
  exact (shiftCurvePoly_eq_zero_iff S n (lcoeff ℝ r)).mp hcurve0 f (natDegree_le_of_degree_le hf)

/-- If `S` preserves hyperbolicity, `2 ≤ n`, and `S f₀, S f₁` are `ℝ`-linearly independent for
some `f₀, f₁` of degree at most `n`, then `wronskianMvPoly S (n - 1) ≠ 0`. -/
theorem IsHyperbolicityPreserver.wronskianMvPoly_ne_zero {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : IsHyperbolicityPreserver S) {n : ℕ} (hn : 2 ≤ n)
    {f₀ f₁ : ℝ[X]} (hf₀ : f₀.degree ≤ n) (hf₁ : f₁.degree ≤ n)
    (hli : LinearIndependent ℝ ![S f₀, S f₁]) :
    wronskianMvPoly S (n - 1) ≠ 0 := by
  intro hw0
  obtain ⟨L, hL⟩ := exists_leftInverse_linearCombination hli
  let φ₀ : ℝ[X] →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp L
  let φ₁ : ℝ[X] →ₗ[ℝ] ℝ := (LinearMap.proj 1).comp L
  let p₀ : ℝ[X] := shiftCurvePoly S n φ₀
  let p₁ : ℝ[X] := shiftCurvePoly S n φ₁
  have hw2 : wronskian2 p₀ p₁ = 0 := by
    refine Polynomial.funext fun t ↦ ?_
    dsimp only [p₀, p₁]
    rw [eval_zero, wronskian2, eval_sub, eval_mul, eval_mul,
      derivative_shiftCurvePoly S (by omega), derivative_shiftCurvePoly S (by omega),
      eval_mul, eval_mul, eval_C, eval_shiftCurvePoly, eval_shiftCurvePoly,
      eval_shiftCurvePoly, eval_shiftCurvePoly]
    let tVec : Fin (n - 1) → ℝ := fun _ ↦ t
    have hprod : prodLinear tVec = (X + C t) ^ (n - 1) := by simp [prodLinear, tVec]
    have hval0 : wronskianVal S ((X + C t) ^ (n - 1)) = 0 := by
      rw [← hprod, ← eval_wronskianMvPoly, hw0, map_zero]
    obtain ⟨a, b, hne, hab⟩ := linearDep_of_wronskianVal_eq_zero hS
      ((isRealHyperbolic_X_add_C t).pow (n - 1)) hval0
    have hdecomp : (X + C t) ^ n = X * (X + C t) ^ (n - 1) + t • (X + C t) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
      rw [add_mul, smul_eq_C_mul]
    rw [hdecomp, map_add, map_smul, map_add, map_smul, map_add, map_smul, smul_eq_mul,
      smul_eq_mul]
    have h0 : a * φ₀ (S (X * (X + C t) ^ (n - 1))) + b * φ₀ (S ((X + C t) ^ (n - 1))) = 0 := by
      simpa using congrArg φ₀ hab
    have h1 : a * φ₁ (S (X * (X + C t) ^ (n - 1))) + b * φ₁ (S ((X + C t) ^ (n - 1))) = 0 := by
      simpa using congrArg φ₁ hab
    rcases hne with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (n : ℝ) * φ₁ (S ((X + C t) ^ (n - 1))) * h0 -
        (n : ℝ) * φ₀ (S ((X + C t) ^ (n - 1))) * h1
    · apply mul_left_cancel₀ hb
      linear_combination -(n : ℝ) * φ₁ (S (X * (X + C t) ^ (n - 1))) * h0 +
        (n : ℝ) * φ₀ (S (X * (X + C t) ^ (n - 1))) * h1
  obtain ⟨a, b, hab_ne, hcomb⟩ := exists_dep2_of_wronskian2_eq_zero hw2
  have hcomb_eq : shiftCurvePoly S n (a • φ₀ + b • φ₁) = 0 := by
    dsimp only [p₀, p₁] at hcomb
    rw [← hcomb, shiftCurvePoly, shiftCurvePoly, shiftCurvePoly, Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_C_mul,
      mul_add, C_add, C_mul]
    ring
  have hall := (shiftCurvePoly_eq_zero_iff S n (a • φ₀ + b • φ₁)).mp hcomb_eq
  have hLf : ∀ u v : ℝ, L (u • S f₀ + v • S f₁) = ![u, v] := fun u v ↦ by
    have happ : (Fintype.linearCombination ℝ ![S f₀, S f₁]) ![u, v] = u • S f₀ + v • S f₁ := by
      simp [Fintype.linearCombination_apply, Fin.sum_univ_two]
    rw [← happ]; exact LinearMap.congr_fun hL ![u, v]
  have ha0 : a = 0 := by
    have h := hall f₀ (natDegree_le_of_degree_le hf₀)
    have hL0 : L (S f₀) = ![1, 0] := by simpa using hLf 1 0
    simpa [φ₀, φ₁, hL0] using h
  have hb0 : b = 0 := by
    have h := hall f₁ (natDegree_le_of_degree_le hf₁)
    have hL1 : L (S f₁) = ![0, 1] := by simpa using hLf 0 1
    simpa [φ₀, φ₁, hL1] using h
  rcases hab_ne with ha | hb <;> [exact ha ha0; exact hb hb0]

private def det3 {R : Type*} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21) -
    a01 * (a10 * a22 - a12 * a20) +
    a02 * (a10 * a21 - a11 * a20)

private lemma det3_eq_zero_of_col_dep {φ₀ φ₁ φ₂ : ℝ[X] →ₗ[ℝ] ℝ} {v₀ v₁ v₂ : ℝ[X]}
    {c₀ c₁ c₂ : ℝ} (hc : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hdep : c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0) :
    det3 (φ₀ v₀) (φ₀ v₁) (φ₀ v₂) (φ₁ v₀) (φ₁ v₁) (φ₁ v₂) (φ₂ v₀) (φ₂ v₁) (φ₂ v₂) = 0 := by
  have h0 : c₀ * φ₀ v₀ + c₁ * φ₀ v₁ + c₂ * φ₀ v₂ = 0 := by simpa [add_assoc] using congrArg φ₀ hdep
  have h1 : c₀ * φ₁ v₀ + c₁ * φ₁ v₁ + c₂ * φ₁ v₂ = 0 := by simpa [add_assoc] using congrArg φ₁ hdep
  have h2 : c₀ * φ₂ v₀ + c₁ * φ₂ v₁ + c₂ * φ₂ v₂ = 0 := by simpa [add_assoc] using congrArg φ₂ hdep
  dsimp only [det3]
  rcases hc with hc0 | hc1 | hc2
  · apply mul_left_cancel₀ hc0
    linear_combination (φ₁ v₁ * φ₂ v₂ - φ₁ v₂ * φ₂ v₁) * h0 -
      (φ₀ v₁ * φ₂ v₂ - φ₀ v₂ * φ₂ v₁) * h1 +
      (φ₀ v₁ * φ₁ v₂ - φ₀ v₂ * φ₁ v₁) * h2
  · apply mul_left_cancel₀ hc1
    linear_combination -(φ₁ v₀ * φ₂ v₂ - φ₁ v₂ * φ₂ v₀) * h0 +
      (φ₀ v₀ * φ₂ v₂ - φ₀ v₂ * φ₂ v₀) * h1 -
      (φ₀ v₀ * φ₁ v₂ - φ₀ v₂ * φ₁ v₀) * h2
  · apply mul_left_cancel₀ hc2
    linear_combination (φ₁ v₀ * φ₂ v₁ - φ₁ v₁ * φ₂ v₀) * h0 -
      (φ₀ v₀ * φ₂ v₁ - φ₀ v₁ * φ₂ v₀) * h1 +
      (φ₀ v₀ * φ₁ v₁ - φ₀ v₁ * φ₁ v₀) * h2

private lemma exists_ball_root_of_pos_neg_continuous {d : ℕ}
    {W' : (Fin (d + 1) → ℝ) → ℝ} (hW'_cont : Continuous W')
    {uPos uNeg : Fin (d + 1) → ℝ} (huPos : 0 < W' uPos) (huNeg : W' uNeg < 0) :
    ∃ (j₀ : Fin (d + 1)) (s₀ : Fin d → ℝ) (r : ℝ),
      0 < r ∧ ∀ s ∈ Metric.ball s₀ r, ∃ τ₀ : ℝ, W' (j₀.insertNth τ₀ s) = 0 := by
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hW'_cont) uPos huPos
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt hW'_cont continuous_const) uNeg huNeg
  let hyb : ℕ → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun k u v j ↦ if j.1 < k then v j else u j
  let P_step : ℕ → Prop := fun k ↦
    ∃ u ∈ Metric.ball uPos δ₁, ∃ v ∈ Metric.ball uNeg δ₂, 0 < W' (hyb k u v)
  have hP0 : P_step 0 := ⟨uPos, mem_ball_self hδ₁, uNeg, mem_ball_self hδ₂, by
    simpa [hyb] using huPos⟩
  have hnotPd : ¬ P_step (d + 1) := by
    rintro ⟨u, -, v, hv, hgt⟩
    have heq : hyb (d + 1) u v = v := by ext j; simp [hyb, j.2]
    rw [heq] at hgt
    exact lt_asymm hgt (Set.mem_ofPred.mp (hball₂ hv))
  have hex_k : ∃ k < d + 1, P_step k ∧ ¬ P_step (k + 1) := by
    by_contra hall; push Not at hall
    have hind : ∀ k ≤ d + 1, P_step k := by
      intro k; induction k with
      | zero => intro _; exact hP0
      | succ k ih => intro hk; exact hall k (by omega) (ih (by omega))
    exact hnotPd (hind (d + 1) le_rfl)
  obtain ⟨k, hk, ⟨u₀, hu₀, v₀, hv₀, hgt₀⟩, hnot_next⟩ := hex_k
  simp only [P_step, not_exists, not_and, not_lt] at hnot_next
  let j₀ : Fin (d + 1) := ⟨k, hk⟩
  have hhyb_cont : Continuous fun uv : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ) ↦
      W' (hyb k uv.1 uv.2) := by
    refine hW'_cont.comp (continuous_pi fun j ↦ ?_)
    dsimp only [hyb]
    split_ifs
    · exact (continuous_apply j).comp continuous_snd
    · exact (continuous_apply j).comp continuous_fst
  obtain ⟨r₁, hr₁, hball_uv⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt continuous_const hhyb_cont) (u₀, v₀) hgt₀
  obtain ⟨r₂, hr₂, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_ball u₀ hu₀
  obtain ⟨r₃, hr₃, hsub₂⟩ := Metric.isOpen_iff.mp isOpen_ball v₀ hv₀
  set r : ℝ := min r₁ (min r₂ r₃)
  have hr_pos : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  let s₀ : Fin d → ℝ := fun i ↦ hyb k u₀ v₀ (j₀.succAbove i)
  refine ⟨j₀, s₀, r, hr_pos, fun s hs ↦ ?_⟩
  let u_s : Fin (d + 1) → ℝ :=
    j₀.insertNth (u₀ j₀) fun i ↦ if (j₀.succAbove i).1 < k then u₀ (j₀.succAbove i) else s i
  let v_s : Fin (d + 1) → ℝ :=
    j₀.insertNth (v₀ j₀) fun i ↦ if (j₀.succAbove i).1 < k then s i else v₀ (j₀.succAbove i)
  have hu_dist : dist u_s u₀ < r := by
    rw [dist_pi_lt_iff hr_pos]
    intro j
    by_cases hj : j = j₀
    · subst hj; simp [u_s, hr_pos]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [u_s, Fin.insertNth_apply_succAbove]
      split_ifs with hlt
      · simp [hr_pos]
      · have hs₀_i : s₀ i = u₀ (j₀.succAbove i) := by simp [s₀, hyb, hlt]
        rw [← hs₀_i]
        exact (dist_le_pi_dist s s₀ i).trans_lt hs
  have hv_dist : dist v_s v₀ < r := by
    rw [dist_pi_lt_iff hr_pos]
    intro j
    by_cases hj : j = j₀
    · subst hj; simp [v_s, hr_pos]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [v_s, Fin.insertNth_apply_succAbove]
      split_ifs with hlt
      · have hs₀_i : s₀ i = v₀ (j₀.succAbove i) := by simp [s₀, hyb, hlt]
        rw [← hs₀_i]
        exact (dist_le_pi_dist s s₀ i).trans_lt hs
      · simp [hr_pos]
  have hu_mem₁ : u_s ∈ Metric.ball uPos δ₁ :=
    hsub₁ (mem_ball.mpr (hu_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hv_mem₂ : v_s ∈ Metric.ball uNeg δ₂ :=
    hsub₂ (mem_ball.mpr (hv_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have huv_mem : (u_s, v_s) ∈ Metric.ball (u₀, v₀) r₁ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hu_dist.trans_le (min_le_left _ _), hv_dist.trans_le (min_le_left _ _)⟩
  have hhyb_k : hyb k u_s v_s = j₀.insertNth (u₀ j₀) s := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [hyb, j₀, u_s]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [hyb, u_s, v_s, Fin.insertNth_apply_succAbove]
      split_ifs <;> rfl
  have hhyb_succ : hyb (k + 1) u_s v_s = j₀.insertNth (v₀ j₀) s := by
    ext j
    by_cases hj : j = j₀
    · subst hj; simp [hyb, j₀, v_s]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      have hne_k : (j₀.succAbove i).1 ≠ k := Fin.val_ne_of_ne (Fin.succAbove_ne j₀ i)
      simp only [hyb, u_s, v_s, Fin.insertNth_apply_succAbove]
      by_cases hlt : (j₀.succAbove i).1 < k
      · have hlt' : (j₀.succAbove i).1 < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬ (j₀.succAbove i).1 < k + 1 := by omega
        simp [hlt, hlt']
  have hpos_s : 0 < W' (j₀.insertNth (u₀ j₀) s) := by
    rw [← hhyb_k]; exact Set.mem_ofPred.mp (hball_uv huv_mem)
  have hle_s : W' (j₀.insertNth (v₀ j₀) s) ≤ 0 := by
    rw [← hhyb_succ]; exact hnot_next u_s hu_mem₁ v_s hv_mem₂
  let f_τ : ℝ → ℝ := fun τ ↦ W' (j₀.insertNth τ s)
  have hf_cont : Continuous f_τ := by
    refine hW'_cont.comp (continuous_pi fun j ↦ ?_)
    by_cases hj : j = j₀
    · subst hj; simpa using continuous_id'
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using continuous_const
  by_cases hord : u₀ j₀ ≤ v₀ j₀
  · obtain ⟨τ₀, -, hτ₀⟩ := intermediate_value_Icc' hord hf_cont.continuousOn
      ⟨hle_s, hpos_s.le⟩
    exact ⟨τ₀, hτ₀⟩
  · obtain ⟨τ₀, -, hτ₀⟩ := intermediate_value_Icc (le_of_not_ge hord) hf_cont.continuousOn
      ⟨hle_s, hpos_s.le⟩
    exact ⟨τ₀, hτ₀⟩

/-- **Wronskian orientation locking above rank two**: if `S` preserves hyperbolicity, `2 ≤ n`, and
`S f₀, S f₁, S f₂` are `ℝ`-linearly independent for some `f₀, f₁, f₂` of degree at most `n`, then
`wronskianMvPoly S (n - 1)` cannot attain both strictly positive and strictly negative values on
`Fin (n - 1) → ℝ`. -/
theorem IsHyperbolicityPreserver.not_exists_pos_and_neg_wronskianMvPoly {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : IsHyperbolicityPreserver S) {n : ℕ} (hn : 2 ≤ n)
    {f₀ f₁ f₂ : ℝ[X]} (hf₀ : f₀.degree ≤ n) (hf₁ : f₁.degree ≤ n) (hf₂ : f₂.degree ≤ n)
    (hli : LinearIndependent ℝ ![S f₀, S f₁, S f₂])
    {tPos tNeg : Fin (n - 1) → ℝ}
    (hpos : 0 < MvPolynomial.eval tPos (wronskianMvPoly S (n - 1)))
    (hneg : MvPolynomial.eval tNeg (wronskianMvPoly S (n - 1)) < 0) :
    False := by
  set d : ℕ := n - 2
  let e : Fin (d + 1) ≃ Fin (n - 1) := finCongr (by omega)
  let W' : (Fin (d + 1) → ℝ) → ℝ := fun u ↦
    MvPolynomial.eval (u ∘ e.symm) (wronskianMvPoly S (n - 1))
  have hW'_val : ∀ u : Fin (d + 1) → ℝ, W' u = wronskianVal S (prodLinear u) := fun u ↦ by
    rw [show W' u = MvPolynomial.eval (u ∘ e.symm) (wronskianMvPoly S (n - 1)) from rfl,
      eval_wronskianMvPoly]
    have hprod : prodLinear (u ∘ e.symm) = prodLinear u :=
      Equiv.prod_comp e.symm fun j ↦ X + C (u j)
    rw [hprod]
  have hW'_cont : Continuous W' :=
    (MvPolynomial.continuous_eval _).comp
      (continuous_pi fun j ↦ continuous_apply (e.symm j))
  let uPos : Fin (d + 1) → ℝ := tPos ∘ e
  let uNeg : Fin (d + 1) → ℝ := tNeg ∘ e
  have huPos : 0 < W' uPos := by
    have hcomp : uPos ∘ e.symm = tPos := by ext j; simp [uPos]
    simpa [W', hcomp] using hpos
  have huNeg : W' uNeg < 0 := by
    have hcomp : uNeg ∘ e.symm = tNeg := by ext j; simp [uNeg]
    simpa [W', hcomp] using hneg
  obtain ⟨j₀, s₀, r, hr_pos, hroot_ball⟩ :=
    exists_ball_root_of_pos_neg_continuous hW'_cont huPos huNeg
  have hdep_on_ball : ∀ s ∈ Metric.ball s₀ r,
      ∃ c₀ c₁ c₂ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        c₀ • S (X ^ 2 * prodLinear s) + c₁ • S (X * prodLinear s) +
          c₂ • S (prodLinear s) = 0 := by
    intro s hs
    obtain ⟨τ₀, hτ₀⟩ := hroot_ball s hs
    have hprod_eq : prodLinear (j₀.insertNth τ₀ s) = (X + C τ₀) * prodLinear s := by
      rw [prodLinear, Fin.prod_univ_succAbove _ j₀, Fin.insertNth_apply_same]
      simp [prodLinear]
    rw [hW'_val, hprod_eq] at hτ₀
    obtain ⟨a, b, hab_ne, hab⟩ := linearDep_of_wronskianVal_eq_zero hS
      ((isRealHyperbolic_X_add_C τ₀).mul (isRealHyperbolic_prodLinear s)) hτ₀
    refine ⟨a, a * τ₀ + b, b * τ₀, ?_, ?_⟩
    · rcases hab_ne with ha | hb
      · exact Or.inl ha
      · by_cases ha0 : a = 0
        · refine Or.inr (Or.inl ?_)
          rw [ha0, zero_mul, zero_add]; exact hb
        · exact Or.inl ha0
    · have hexp1 : X * ((X + C τ₀) * prodLinear s) =
          X ^ 2 * prodLinear s + τ₀ • (X * prodLinear s) := by
        rw [smul_eq_C_mul]; ring
      have hexp2 : (X + C τ₀) * prodLinear s = X * prodLinear s + τ₀ • prodLinear s := by
        rw [smul_eq_C_mul]; ring
      rw [hexp1, hexp2, map_add, map_smul, map_add, map_smul] at hab
      ext m
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff m) hab
      simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_zero] at hc ⊢
      linarith
  obtain ⟨L, hL⟩ := exists_leftInverse_linearCombination hli
  let φ₀ : ℝ[X] →ₗ[ℝ] ℝ := (LinearMap.proj 0).comp L
  let φ₁ : ℝ[X] →ₗ[ℝ] ℝ := (LinearMap.proj 1).comp L
  let φ₂ : ℝ[X] →ₗ[ℝ] ℝ := (LinearMap.proj 2).comp L
  let D_mv : MvPolynomial (Fin d) ℝ :=
    det3
      (liftProdLinear d (φ₀.comp (S.comp (LinearMap.mulLeft ℝ (X ^ 2)))))
      (liftProdLinear d (φ₀.comp (S.comp (LinearMap.mulLeft ℝ X))))
      (liftProdLinear d (φ₀.comp S))
      (liftProdLinear d (φ₁.comp (S.comp (LinearMap.mulLeft ℝ (X ^ 2)))))
      (liftProdLinear d (φ₁.comp (S.comp (LinearMap.mulLeft ℝ X))))
      (liftProdLinear d (φ₁.comp S))
      (liftProdLinear d (φ₂.comp (S.comp (LinearMap.mulLeft ℝ (X ^ 2)))))
      (liftProdLinear d (φ₂.comp (S.comp (LinearMap.mulLeft ℝ X))))
      (liftProdLinear d (φ₂.comp S))
  have hD_zero : D_mv = 0 := by
    refine MvPolynomial.eq_zero_of_eval_eq_zero_on_nonempty_open isOpen_ball
      ⟨s₀, mem_ball_self hr_pos⟩ fun s hs ↦ ?_
    obtain ⟨c₀, c₁, c₂, hc_ne, hc_dep⟩ := hdep_on_ball s hs
    simpa only [D_mv, det3, map_add, map_sub, map_mul, eval_liftProdLinear,
      LinearMap.comp_apply, LinearMap.mulLeft_apply] using
      det3_eq_zero_of_col_dep (φ₀ := φ₀) (φ₁ := φ₁) (φ₂ := φ₂) hc_ne hc_dep
  let p₀ : ℝ[X] := shiftCurvePoly S n φ₀
  let p₁ : ℝ[X] := shiftCurvePoly S n φ₁
  let p₂ : ℝ[X] := shiftCurvePoly S n φ₂
  have hw3 : wronskian3 p₀ p₁ p₂ = 0 := by
    refine Polynomial.funext fun τ ↦ ?_
    rw [eval_zero, wronskian3]
    have hd1 : ∀ φ, (shiftCurvePoly S n φ).derivative =
        C (n : ℝ) * shiftCurvePoly S (n - 1) φ := fun φ ↦
      derivative_shiftCurvePoly S (by omega) φ
    have hd2 : ∀ φ, (shiftCurvePoly S n φ).derivative.derivative =
        C ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * shiftCurvePoly S d φ := fun φ ↦ by
      rw [hd1 φ, derivative_C_mul, derivative_shiftCurvePoly S (by omega) φ,
        ← mul_assoc, ← C_mul, show n - 1 - 1 = d by omega]
    dsimp only [p₀, p₁, p₂]
    rw [hd2 φ₀, hd2 φ₁, hd2 φ₂, hd1 φ₀, hd1 φ₁, hd1 φ₂]
    simp only [eval_add, eval_sub, eval_mul, eval_C, eval_shiftCurvePoly]
    let τVec : Fin d → ℝ := fun _ ↦ τ
    have hprod_d : prodLinear τVec = (X + C τ) ^ d := by simp [prodLinear, τVec]
    have hdet_τ : det3
        (φ₀ (S (X ^ 2 * (X + C τ) ^ d))) (φ₀ (S (X * (X + C τ) ^ d))) (φ₀ (S ((X + C τ) ^ d)))
        (φ₁ (S (X ^ 2 * (X + C τ) ^ d))) (φ₁ (S (X * (X + C τ) ^ d))) (φ₁ (S ((X + C τ) ^ d)))
        (φ₂ (S (X ^ 2 * (X + C τ) ^ d))) (φ₂ (S (X * (X + C τ) ^ d)))
        (φ₂ (S ((X + C τ) ^ d))) = 0 := by
      have hev := congrArg (MvPolynomial.eval τVec) hD_zero
      simpa only [D_mv, det3, map_add, map_sub, map_mul, eval_liftProdLinear,
        LinearMap.comp_apply, LinearMap.mulLeft_apply, hprod_d, map_zero] using hev
    have hexp_n : (X + C τ) ^ n =
        X ^ 2 * (X + C τ) ^ d + (2 * τ) • (X * (X + C τ) ^ d) + (τ ^ 2) • (X + C τ) ^ d := by
      conv_lhs => rw [show n = 2 + d by omega, pow_add]
      simp only [smul_eq_C_mul, C_mul, C_pow, C_ofNat]
      ring
    have hexp_n1 : (X + C τ) ^ (n - 1) =
        X * (X + C τ) ^ d + τ • (X + C τ) ^ d := by
      conv_lhs => rw [show n - 1 = 1 + d by omega, pow_add, pow_one]
      rw [smul_eq_C_mul]
      ring
    rw [hexp_n, hexp_n1]
    simp only [map_add, map_smul, smul_eq_mul]
    dsimp only [det3] at hdet_τ
    linear_combination ((n : ℝ) ^ 2 * ((n - 1 : ℕ) : ℝ)) * hdet_τ
  have hli_p : LinearIndependent ℝ ![p₀, p₁, p₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have hcomb_eq : shiftCurvePoly S n (g 0 • φ₀ + g 1 • φ₁ + g 2 • φ₂) = 0 := by
      dsimp only [p₀, p₁, p₂] at hg
      rw [← hg, shiftCurvePoly, shiftCurvePoly, shiftCurvePoly, shiftCurvePoly,
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_C_mul,
        mul_add, C_add, C_mul]
      ring
    have hall := (shiftCurvePoly_eq_zero_iff S n (g 0 • φ₀ + g 1 • φ₁ + g 2 • φ₂)).mp hcomb_eq
    have hLf : ∀ a b c : ℝ, L (a • S f₀ + b • S f₁ + c • S f₂) = ![a, b, c] := fun a b c ↦ by
      have happ : (Fintype.linearCombination ℝ ![S f₀, S f₁, S f₂]) ![a, b, c] =
          a • S f₀ + b • S f₁ + c • S f₂ := by
        simp [Fintype.linearCombination_apply, Fin.sum_univ_three, add_assoc]
      rw [← happ]; exact LinearMap.congr_fun hL ![a, b, c]
    have hg0 : g 0 = 0 := by
      have hL0 : L (S f₀) = ![1, 0, 0] := by simpa using hLf 1 0 0
      simpa [φ₀, φ₁, φ₂, hL0] using hall f₀ (natDegree_le_of_degree_le hf₀)
    have hg1 : g 1 = 0 := by
      have hL1 : L (S f₁) = ![0, 1, 0] := by simpa using hLf 0 1 0
      simpa [φ₀, φ₁, φ₂, hL1] using hall f₁ (natDegree_le_of_degree_le hf₁)
    have hg2 : g 2 = 0 := by
      have hL2 : L (S f₂) = ![0, 0, 1] := by simpa using hLf 0 0 1
      simpa [φ₀, φ₁, φ₂, hL2] using hall f₂ (natDegree_le_of_degree_le hf₂)
    intro i; fin_cases i <;> assumption
  exact not_linearIndependent_of_wronskian3_eq_zero hw3 hli_p

end Polynomial
