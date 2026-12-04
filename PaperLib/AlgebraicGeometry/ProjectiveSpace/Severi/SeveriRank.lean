module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Severi.SeveriCramerHessian

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Second Fundamental Form Rank Three

Exclusion of generic second fundamental form ranks $0$ and $1$ and generic rank-three theorem on
smooth nondegenerate $2$-secant defective surfaces in $\mathbb{P}^5_K$.

## Main results

- `PaperLib.AlgebraicGeometry.ProjectiveSpace.exists_generic_sffRank_eq_three`: over an
  algebraically closed field of characteristic zero, the generic second fundamental form rank on any
  closed Severi surface equals $3$.

## References

* F. Severi, *Intorno ai punti doppi impropri di una superficie generale dello spazio a quattro
  dimensioni, e ai suoi punti tripli apparenti*, Rend. Circ. Mat. Palermo **15** (1901), 33–51.
* E. Mezzetti and D. Portelli, *A tour through some classical theorems on algebraic surfaces*,
  An. Ştiinţ. Univ. Ovidius Constanţa Ser. Mat. **5** (1997), no. 2, 51–78.
-/

public section

open MvPolynomial Matrix
open scoped LinearAlgebra.Projectivization

namespace PaperLib.AlgebraicGeometry.ProjectiveSpace

private lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) : ∀ m : Fin 6, P m := fun m ↦ by
  fin_cases m <;> assumption

section GenericRankThree

private lemma pderiv_comm_all {σ K : Type*} [CommRing K] (i j : σ) (P : MvPolynomial σ K) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    simp only [pderiv_mul, map_add, hp]
    by_cases hjk : k = j <;> by_cases hik : k = i
    · subst hjk; subst hik; simp
    · subst hjk; simp [hik]
    · subst hik; simp [hjk]
    · simp [hjk, hik]

private lemma dvd_succ_of_dvd_and_dvd_deriv2 {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {p : Polynomial K} (hd2 : 2 ≤ d) (hp : Polynomial.X ^ d ∣ p)
    (hp2 : Polynomial.X ^ (d - 1) ∣ p.derivative.derivative) :
    Polynomial.X ^ (d + 1) ∣ p := by
  rw [Polynomial.X_pow_dvd_iff] at hp hp2 ⊢
  intro k hk
  by_cases hkd : k < d
  · exact hp k hkd
  · have hkeq : k = d := by omega
    subst k
    have hc := hp2 (d - 2) (by omega)
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hc
    have hidx : d - 2 + 1 + 1 = d := by omega
    have hidx1 : d - 2 + 1 = d - 1 := by omega
    rw [hidx, hidx1] at hc
    have hne1 : ((d - 2 : ℕ) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d - 2)
    have hne2 : ((d - 1 : ℕ) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d - 1)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hne1)).resolve_right hne2

private lemma dvd_succ_of_dvd_and_dvd_deriv1 {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {p : Polynomial K} (hd1 : 1 ≤ d) (hp : Polynomial.X ^ d ∣ p)
    (hp1 : Polynomial.X ^ d ∣ p.derivative) :
    Polynomial.X ^ (d + 1) ∣ p := by
  rw [Polynomial.X_pow_dvd_iff] at hp hp1 ⊢
  intro k hk
  by_cases hkd : k < d
  · exact hp k hkd
  · have hkeq : k = d := by omega
    subst k
    have hc := hp1 (d - 1) (by omega)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hd1] at hc
    have hne : ((d - 1 : ℕ) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d - 1)
    exact (mul_eq_zero.mp hc).resolve_right hne

private lemma X_pow_dvd_cancel_unit {K : Type*} [Field K] {n : ℕ} {u p : Polynomial K}
    (hu : Polynomial.eval 0 u ≠ 0) (hdvd : Polynomial.X ^ n ∣ u * p) :
    Polynomial.X ^ n ∣ p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpn : Polynomial.X ^ n ∣ p := ih ((pow_dvd_pow Polynomial.X (Nat.le_succ n)).trans hdvd)
    obtain ⟨q, rfl⟩ := hpn
    rw [pow_succ] at hdvd ⊢
    have hXq : Polynomial.X ∣ u * q := by
      obtain ⟨r, hr⟩ := hdvd
      have hmul : Polynomial.X ^ n * (u * q) = Polynomial.X ^ n * (Polynomial.X * r) := by
        linear_combination hr
      have hXn0 : (Polynomial.X : Polynomial K) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
      exact ⟨r, mul_left_cancel₀ hXn0 hmul⟩
    have h0 : Polynomial.eval 0 (u * q) = 0 := by
      rcases hXq with ⟨t, ht⟩
      rw [ht, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
    rw [Polynomial.eval_mul] at h0
    have hq0 : Polynomial.X ∣ q := by
      rw [← sub_zero Polynomial.X, ← Polynomial.C_0, Polynomial.dvd_iff_isRoot]
      exact (mul_eq_zero.mp h0).resolve_left hu
    exact mul_dvd_mul_left (Polynomial.X ^ n) hq0

private lemma isHomogeneous_hasMinDeg {σ K : Type*} [CommRing K] {d : ℕ}
    {P : MvPolynomial σ K} (hP : P.IsHomogeneous d) : HasMinDeg d P := fun s hs ↦ by
  have hd := hP (mem_support_iff.mp hs)
  rw [Finsupp.weight_apply,
    show (s.sum fun j e ↦ e • (1 : σ → ℕ) j) = s.sum fun _ e ↦ e by simp] at hd
  omega

private lemma isHomogeneous_pderiv_six {K : Type*} [CommRing K] {d : ℕ} (_hd : 1 ≤ d)
    (i : Fin 6) {F : MvPolynomial (Fin 6) K} (hF : F.IsHomogeneous d) :
    (pderiv i F).IsHomogeneous (d - 1) := by
  intro s hs
  rw [MvPolynomial.coeff_pderiv] at hs
  have hs' : F.coeff (s + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hdeg := hF hs'
  rw [Finsupp.weight_apply] at hdeg ⊢
  have h1 : ((s + Finsupp.single i 1).sum fun j e ↦ e • (1 : Fin 6 → ℕ) j) =
      (s + Finsupp.single i 1).sum fun _ e ↦ e := by simp
  have h2 : (s.sum fun j e ↦ e • (1 : Fin 6 → ℕ) j) = s.sum fun _ e ↦ e := by simp
  rw [h1, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hdeg
  rw [h2]; omega

private lemma eq_C_of_isHomogeneous_zero {σ K : Type*} [CommRing K]
    {P : MvPolynomial σ K} (hP : P.IsHomogeneous 0) : P = C (P.coeff 0) := by
  classical
  ext s
  rw [MvPolynomial.coeff_C]
  by_cases hs0 : s = 0
  · subst hs0; simp
  · rw [ite_eq_right (Ne.symm hs0)]
    by_contra hc
    have hw := hP hc
    rw [Finsupp.weight_apply,
      show (s.sum fun j e ↦ e • (1 : σ → ℕ) j) = s.sum fun _ e ↦ e by simp] at hw
    exact hs0 (Finsupp.ext fun i ↦ by
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hi
      have hle : s i ≤ s.sum fun _ e ↦ e :=
        Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi)
      omega)

private lemma X_pow_dvd_aeval_zero_X_of_hasMinDeg {K : Type*} [CommRing K] {m : ℕ}
    {P : MvPolynomial (Fin 2) K} (hP : HasMinDeg m P) :
    Polynomial.X ^ m ∣ aeval (![0, Polynomial.X] : Fin 2 → Polynomial K) P := by
  classical
  let ψ₀ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![0, Polynomial.X]
  change Polynomial.X ^ m ∣ ψ₀ P
  rw [P.as_sum, map_sum]
  refine Finset.dvd_sum fun s hs ↦ ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  by_cases hs0 : s 0 = 0
  · have hge := hP s hs
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, hs0, zero_add] at hge
    simp only [hs0, pow_zero, one_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hge) _
  · simp [zero_pow hs0]

private lemma jet_slice_of_quadJetW_sq {K : Type*} [Field K] [CharZero K]
    {X₁ : Set (ℙ K (Fin 6 → K))} {f₁ : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K}
    (hX₁' : IsNormalizedSeveriAtOrigin K X₁) (hf₁' : IsLocalImplicitFrame K X₁ f₁)
    (hq0 : quadJetW f₁ 0 = MvPolynomial.X 0 ^ 2)
    (hq1 : quadJetW f₁ 1 = 0) (hq2 : quadJetW f₁ 2 = 0)
    (hD0_mem : hessCram f₁ (0, 0) 0 * hessCram f₁ (1, 1) 0 - hessCram f₁ (0, 1) 0 ^ 2 ∈
      affIdeal K X₁)
    (hM_mem : ∀ (ij : Fin 2 × Fin 2) (c : Fin 3),
      hessCram f₁ (0, 0) 0 * hessCram f₁ ij c - hessCram f₁ ij 0 * hessCram f₁ (0, 0) c ∈
        affIdeal K X₁) :
    let ψ₀ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![0, Polynomial.X]
    ∃ β : K, ∀ M : ℕ,
      let W := jetW f₁ (M + 5)
      (∀ c : Fin 3, Polynomial.X ^ (M + 2) ∣ ψ₀ (W c)) ∧
      (∀ c : Fin 3, Polynomial.X ^ (M + 2) ∣ ψ₀ (pderiv 0 (W c))) ∧
      Polynomial.X ^ (M + 2) ∣
        ((1 + Polynomial.C β * Polynomial.X) * ψ₀ (pderiv 0 (pderiv 0 (W 0))) - 2) ∧
      Polynomial.X ^ (M + 2) ∣ ψ₀ (pderiv 0 (pderiv 0 (W 1))) ∧
      Polynomial.X ^ (M + 2) ∣ ψ₀ (pderiv 0 (pderiv 0 (W 2))) := by
      intro ψ₀
      let H := fun (ij : Fin 2 × Fin 2) (c : Fin 3) ↦ hessCram f₁ ij c
      have hψ₀_deriv : ∀ P : MvPolynomial (Fin 2) K, (ψ₀ P).derivative = ψ₀ (pderiv 1 P) :=
        fun P ↦ by
          induction P using MvPolynomial.induction_on with
          | C a => simp [ψ₀]
          | add p q hp hq => simp [hp, hq]
          | mul_X p l hp =>
            rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
            fin_cases l <;> simp [ψ₀, pderiv_X]
      have hψ₀_minDeg : ∀ {m : ℕ} {P : MvPolynomial (Fin 2) K},
          HasMinDeg m P → Polynomial.X ^ m ∣ ψ₀ P := fun {m P} hP ↦ by
        classical
        rw [P.as_sum, map_sum]
        refine Finset.dvd_sum fun s hs ↦ ?_
        rw [aeval_monomial, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
        by_cases hs0 : s 0 = 0
        · have hge := hP s hs
          rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, hs0, zero_add] at hge
          simp only [hs0, pow_zero, one_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow Polynomial.X hge) _
        · simp [zero_pow hs0]
      have hdvd_deriv : ∀ {n : ℕ} {p : Polynomial K},
          Polynomial.X ^ (n + 1) ∣ p → Polynomial.X ^ n ∣ p.derivative := fun {n p} hp ↦ by
        rw [Polynomial.X_pow_dvd_iff] at hp ⊢
        intro k hk
        rw [Polynomial.coeff_derivative, hp (k + 1) (by omega), zero_mul]
      have hdvd_of_one_deriv : ∀ {m : ℕ} {p : Polynomial K},
          Polynomial.X ∣ p → Polynomial.X ^ m ∣ p.derivative →
            Polynomial.X ^ (m + 1) ∣ p := fun {m p} h1 hm ↦ by
        rw [← pow_one Polynomial.X] at h1
        rw [Polynomial.X_pow_dvd_iff] at h1 hm ⊢
        intro k hk
        rcases k with _ | k
        · exact h1 0 (by decide)
        · have hc := hm k (by omega)
          rw [Polynomial.coeff_derivative] at hc
          have hne : ((k : ℕ) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          exact (mul_eq_zero.mp hc).resolve_right hne
      have hdvd_of_two_deriv2 : ∀ {m : ℕ} {p : Polynomial K},
          Polynomial.X ^ 2 ∣ p → Polynomial.X ^ m ∣ p.derivative.derivative →
            Polynomial.X ^ (m + 2) ∣ p := fun {m p} h2 hm ↦ by
        have h1 : Polynomial.X ∣ p := by
          simpa using (pow_dvd_pow Polynomial.X (by decide : 1 ≤ 2)).trans h2
        have h1' : Polynomial.X ∣ p.derivative := by simpa using hdvd_deriv h2
        exact hdvd_of_one_deriv h1 (hdvd_of_one_deriv h1' hm)
      generalize hβ_def : -(2⁻¹ * (ψ₀ (pderiv 0 (pderiv 0 (jetW f₁ 3 0)))).coeff 1) = β
      have hjet_slice : ∀ M : ℕ,
          let W := jetW f₁ (M + 5)
          (∀ c : Fin 3, Polynomial.X ^ (M + 2) ∣ ψ₀ (W c)) ∧
          (∀ c : Fin 3, Polynomial.X ^ (M + 2) ∣ ψ₀ (pderiv 0 (W c))) ∧
          Polynomial.X ^ (M + 2) ∣
            ((1 + Polynomial.C β * Polynomial.X) * ψ₀ (pderiv 0 (pderiv 0 (W 0))) - 2) ∧
          Polynomial.X ^ (M + 2) ∣ ψ₀ (pderiv 0 (pderiv 0 (W 1))) ∧
          Polynomial.X ^ (M + 2) ∣ ψ₀ (pderiv 0 (pderiv 0 (W 2))) := by
        intro M
        dsimp only
        generalize hW_def : jetW f₁ (M + 5) = W
        let N := M + 5
        let φN : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
          aeval (Sum.elim MvPolynomial.X W)
        have hΔ6_0 : eval 0 (φN (jacW f₁).det ^ 6) ≠ 0 := by
          have hc := AlgHom.congr_fun
            (comp_aeval (Sum.elim MvPolynomial.X W) (aeval (0 : Fin 2 → K))) (jacW f₁).det
          simp only [AlgHom.comp_apply, aeval_eq_eval] at hc
          have hz : (fun k : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K)
              (Sum.elim MvPolynomial.X W k)) = 0 := by
            ext (_ | c)
            · simp
            · rw [Sum.elim_inr, ← hW_def]
              exact (hasMinDeg_one_iff_eval_zero _).mp
                (hasMinDeg_mono (by decide) (hasMinDeg_jetW_two hf₁' (M + 5) c))
          rw [hz] at hc
          rw [map_pow, hc, eval_zero_jacW_det hf₁', one_pow]; exact one_ne_zero
        have hquad_cancel : ∀ (ij₁ ij₂ ij₃ ij₄ : Fin 2 × Fin 2) (c₁ c₂ d₁ d₂ : Fin 3),
            H ij₁ c₁ * H ij₂ c₂ - H ij₃ d₁ * H ij₄ d₂ ∈ affIdeal K X₁ →
            HasMinDeg N
              (pderiv ij₁.1 (pderiv ij₁.2 (W c₁)) * pderiv ij₂.1 (pderiv ij₂.2 (W c₂)) -
                pderiv ij₃.1 (pderiv ij₃.2 (W d₁)) * pderiv ij₄.1 (pderiv ij₄.2 (W d₂))) := by
          intro ij₁ ij₂ ij₃ ij₄ c₁ c₂ d₁ d₂ hmem
          have hmem_N : HasMinDeg N (φN (H ij₁ c₁ * H ij₂ c₂ - H ij₃ d₁ * H ij₄ d₂)) := by
            have h := hasMinDeg_mono (by omega : N ≤ M + 5 + 2)
              ((mem_affIdeal_iff_forall_jetW hX₁' hf₁' _).mp hmem (M + 5))
            rwa [hW_def] at h
          let A₁ := φN (jacW f₁).det ^ 3 * pderiv ij₁.1 (pderiv ij₁.2 (W c₁))
          let B₁ := φN (H ij₁ c₁)
          let A₂ := φN (jacW f₁).det ^ 3 * pderiv ij₂.1 (pderiv ij₂.2 (W c₂))
          let B₂ := φN (H ij₂ c₂)
          let C₁ := φN (jacW f₁).det ^ 3 * pderiv ij₃.1 (pderiv ij₃.2 (W d₁))
          let D₁ := φN (H ij₃ d₁)
          let C₂ := φN (jacW f₁).det ^ 3 * pderiv ij₄.1 (pderiv ij₄.2 (W d₂))
          let D₂ := φN (H ij₄ d₂)
          have he₁ : HasMinDeg N (A₁ - B₁) := by
            have h := hasMinDeg_hessCram_jetW hf₁' (M + 5) ij₁.1 ij₁.2 c₁
            dsimp only at h; rwa [hW_def] at h
          have he₂ : HasMinDeg N (A₂ - B₂) := by
            have h := hasMinDeg_hessCram_jetW hf₁' (M + 5) ij₂.1 ij₂.2 c₂
            dsimp only at h; rwa [hW_def] at h
          have hf₁_e : HasMinDeg N (C₁ - D₁) := by
            have h := hasMinDeg_hessCram_jetW hf₁' (M + 5) ij₃.1 ij₃.2 d₁
            dsimp only at h; rwa [hW_def] at h
          have hf₂_e : HasMinDeg N (C₂ - D₂) := by
            have h := hasMinDeg_hessCram_jetW hf₁' (M + 5) ij₄.1 ij₄.2 d₂
            dsimp only at h; rwa [hW_def] at h
          refine hasMinDeg_of_eval_zero_ne_zero_mul hΔ6_0 ?_
          have hid : φN (jacW f₁).det ^ 6 *
              (pderiv ij₁.1 (pderiv ij₁.2 (W c₁)) * pderiv ij₂.1 (pderiv ij₂.2 (W c₂)) -
                pderiv ij₃.1 (pderiv ij₃.2 (W d₁)) * pderiv ij₄.1 (pderiv ij₄.2 (W d₂))) =
              φN (H ij₁ c₁ * H ij₂ c₂ - H ij₃ d₁ * H ij₄ d₂) +
                ((A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) - (C₁ - D₁) * C₂ - D₁ * (C₂ - D₂)) := by
            dsimp only [A₁, B₁, A₂, B₂, C₁, D₁, C₂, D₂]
            simp only [map_sub, map_mul]; ring
          rw [hid]
          have t1 : HasMinDeg N ((A₁ - B₁) * A₂) := by
            simpa using hasMinDeg_mul he₁ (hasMinDeg_zero_left A₂)
          have t2 : HasMinDeg N (B₁ * (A₂ - B₂)) := by
            simpa using hasMinDeg_mul (hasMinDeg_zero_left B₁) he₂
          have t3 : HasMinDeg N ((C₁ - D₁) * C₂) := by
            simpa using hasMinDeg_mul hf₁_e (hasMinDeg_zero_left C₂)
          have t4 : HasMinDeg N (D₁ * (C₂ - D₂)) := by
            simpa using hasMinDeg_mul (hasMinDeg_zero_left D₁) hf₂_e
          exact hasMinDeg_add hmem_N (hasMinDeg_sub (hasMinDeg_sub (hasMinDeg_add t1 t2) t3) t4)
        -- Base jet congruences from quadJetW f₁ = ![X 0 ^ 2, 0, 0]
        have hW_sub_q : ∀ c : Fin 3, HasMinDeg 3 (W c - quadJetW f₁ c) := fun c ↦ by
          rw [← hW_def, hasMinDeg_iff_homogeneousComponent]
          intro d hd; rw [map_sub]
          by_cases hd2 : d = 2
          · subst hd2
            rw [homogeneousComponent_two_jetW hf₁' (by omega) c,
              MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_two_quadJetW f₁ c),
              ite_eq_left rfl, sub_self]
          · have h1_c := (hasMinDeg_iff_homogeneousComponent 2 (jetW f₁ (M + 5) c)).mp
              (hasMinDeg_jetW_two hf₁' (M + 5) c) d (by omega)
            have h2_c := (hasMinDeg_iff_homogeneousComponent 2 (quadJetW f₁ c)).mp
              (isHomogeneous_hasMinDeg (isHomogeneous_two_quadJetW f₁ c)) d (by omega)
            rw [h1_c, h2_c, sub_zero]
        let a_p : Fin 3 → Polynomial K := fun c ↦ ψ₀ (W c)
        let b_p : Fin 3 → Polynomial K := fun c ↦ ψ₀ (pderiv 0 (W c))
        let g_p : Fin 3 → Polynomial K := fun c ↦ ψ₀ (pderiv 0 (pderiv 0 (W c)))
        let k0_p : Polynomial K := ψ₀ (pderiv 0 (pderiv 0 (pderiv 0 (W 0))))
        let m0_p : Polynomial K := ψ₀ (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 (W 0)))))
        have ha_base : ∀ c : Fin 3, Polynomial.X ^ 3 ∣ a_p c := fun c ↦ by
          have hd := hψ₀_minDeg (hW_sub_q c)
          fin_cases c <;> [simpa [a_p, ψ₀, hq0] using hd; simpa [a_p, ψ₀, hq1] using hd;
            simpa [a_p, ψ₀, hq2] using hd]
        have hb_base : ∀ c : Fin 3, Polynomial.X ^ 2 ∣ b_p c := fun c ↦ by
          have hd := hψ₀_minDeg (hasMinDeg_pderiv 0 (hW_sub_q c))
          fin_cases c
          · change Polynomial.X ^ (3 - 1) ∣ ψ₀ (pderiv 0 (W 0 - quadJetW f₁ 0)) at hd
            rw [map_sub, hq0, show pderiv 0 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) K) =
              2 * MvPolynomial.X 0 by simp [pow_two, pderiv_X]; ring] at hd
            simpa [b_p, ψ₀] using hd
          · simpa [b_p, hq1] using hd
          · simpa [b_p, hq2] using hd
        have hg0_sub2 : Polynomial.X ∣ g_p 0 - 2 := by
          have hd := hψ₀_minDeg (hasMinDeg_pderiv 0 (hasMinDeg_pderiv 0 (hW_sub_q 0)))
          rw [pow_one] at hd
          have hp2 : pderiv 0 (pderiv 0 (quadJetW f₁ 0)) = 2 := by
            rw [hq0]; simp [pow_two, pderiv_X]; ring
          simpa [g_p, ψ₀, hp2] using hd
        have hg0_eval : Polynomial.eval 0 (g_p 0) ≠ 0 := by
          rcases hg0_sub2 with ⟨t, ht⟩
          have hr := congrArg (Polynomial.eval 0) ht
          rw [Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_mul,
            Polynomial.eval_X, zero_mul, sub_eq_zero] at hr
          rw [hr]; exact two_ne_zero
        have hg_base12 : ∀ c : Fin 3, c ≠ 0 → Polynomial.X ^ 1 ∣ g_p c := fun c hc0 ↦ by
          have hd := hψ₀_minDeg (hasMinDeg_pderiv 0 (hasMinDeg_pderiv 0 (hW_sub_q c)))
          fin_cases c
          · exact (hc0 rfl).elim
          · simpa [g_p, hq1] using hd
          · simpa [g_p, hq2] using hd
        have hψ₀_W11 : ∀ c : Fin 3,
            ψ₀ (pderiv 1 (pderiv 1 (W c))) = (a_p c).derivative.derivative :=
          fun c ↦ by rw [← hψ₀_deriv, ← hψ₀_deriv]
        have hψ₀_W01 : ∀ c : Fin 3, ψ₀ (pderiv 0 (pderiv 1 (W c))) = (b_p c).derivative :=
          fun c ↦ by rw [pderiv_comm_all 0 1, ← hψ₀_deriv]
        have hψ₀_W011 : ∀ c : Fin 3,
            ψ₀ (pderiv 0 (pderiv 1 (pderiv 1 (W c)))) = (b_p c).derivative.derivative :=
          fun c ↦ by rw [pderiv_comm_all 0 1, congrArg (pderiv 1) (pderiv_comm_all 0 1 _),
            ← hψ₀_deriv, ← hψ₀_deriv]
        have hψ₀_W001 : ∀ c : Fin 3,
            ψ₀ (pderiv 0 (pderiv 0 (pderiv 1 (W c)))) = (g_p c).derivative :=
          fun c ↦ by rw [congrArg (pderiv 0) (pderiv_comm_all 0 1 _), pderiv_comm_all 0 1,
            ← hψ₀_deriv]
        have hψ₀_W0011 :
            ψ₀ (pderiv 0 (pderiv 0 (pderiv 1 (pderiv 1 (W 0))))) = (g_p 0).derivative.derivative :=
          by rw [congrArg (pderiv 0) (congrArg (pderiv 0) (pderiv_comm_all 1 1 _)),
            congrArg (pderiv 0) (pderiv_comm_all 0 1 _), pderiv_comm_all 0 1, ← hψ₀_deriv,
            congrArg Polynomial.derivative (by
              rw [congrArg (pderiv 0) (pderiv_comm_all 0 1 _), pderiv_comm_all 0 1, ← hψ₀_deriv])]
        -- Hessian identity for W 0 and its u₀-derivatives
        let E_hess := pderiv 0 (pderiv 0 (W 0)) * pderiv 1 (pderiv 1 (W 0)) -
          pderiv 0 (pderiv 1 (W 0)) ^ 2
        have hE_hess : HasMinDeg N E_hess := by
          simpa [E_hess, pow_two] using hquad_cancel (0, 0) (1, 1) (0, 1) (0, 1) 0 0 0 0
            (by simpa [pow_two] using hD0_mem)
        have hdvd_hess0 : Polynomial.X ^ N ∣
            g_p 0 * (a_p 0).derivative.derivative - (b_p 0).derivative ^ 2 := by
          have hd := hψ₀_minDeg hE_hess
          simpa [E_hess, map_sub, map_mul, map_pow, hψ₀_W11, hψ₀_W01] using hd
        have hpE_hess_eq : pderiv 0 E_hess =
            pderiv 0 (pderiv 0 (pderiv 0 (W 0))) * pderiv 1 (pderiv 1 (W 0)) +
              pderiv 0 (pderiv 0 (W 0)) * pderiv 0 (pderiv 1 (pderiv 1 (W 0))) -
              2 * pderiv 0 (pderiv 1 (W 0)) * pderiv 0 (pderiv 0 (pderiv 1 (W 0))) := by
          dsimp only [E_hess]; simp only [map_sub, pow_two, pderiv_mul]; ring
        have hdvd_hess1 : Polynomial.X ^ (M + 4) ∣
            k0_p * (a_p 0).derivative.derivative + g_p 0 * (b_p 0).derivative.derivative -
              2 * (b_p 0).derivative * (g_p 0).derivative := by
          have hd := hψ₀_minDeg (hasMinDeg_pderiv 0 hE_hess)
          rw [show N - 1 = M + 4 by omega, hpE_hess_eq] at hd
          simpa [k0_p, g_p, map_sub, map_add, map_mul, map_ofNat, hψ₀_W11, hψ₀_W011, hψ₀_W01,
            hψ₀_W001] using hd
        -- Step 1: Induction for a_p 0 and b_p 0
        have hab0_ind : ∀ d : ℕ, d ≤ M + 2 →
            Polynomial.X ^ (d + 3) ∣ a_p 0 ∧ Polynomial.X ^ (d + 2) ∣ b_p 0 := by
          intro d
          induction d with
          | zero => intro _; exact ⟨ha_base 0, hb_base 0⟩
          | succ d ih =>
            intro hd
            obtain ⟨ha_d, hb_d⟩ := ih (by omega)
            have ha_dd : Polynomial.X ^ (d + 1) ∣ (a_p 0).derivative.derivative :=
              hdvd_deriv (hdvd_deriv ha_d)
            have hb_d1 : Polynomial.X ^ (d + 1) ∣ (b_p 0).derivative := hdvd_deriv hb_d
            have h1_tot : Polynomial.X ^ (d + 1) ∣
                k0_p * (a_p 0).derivative.derivative + g_p 0 * (b_p 0).derivative.derivative -
                  2 * (b_p 0).derivative * (g_p 0).derivative :=
              (pow_dvd_pow Polynomial.X (by omega : d + 1 ≤ M + 4)).trans hdvd_hess1
            have hgb_dd : Polynomial.X ^ (d + 1) ∣ g_p 0 * (b_p 0).derivative.derivative := by
              have hsub1 : g_p 0 * (b_p 0).derivative.derivative =
                  (k0_p * (a_p 0).derivative.derivative + g_p 0 * (b_p 0).derivative.derivative -
                    2 * (b_p 0).derivative * (g_p 0).derivative) -
                  k0_p * (a_p 0).derivative.derivative +
                  2 * (g_p 0).derivative * (b_p 0).derivative := by ring
              rw [hsub1]
              exact dvd_add (dvd_sub h1_tot (dvd_mul_of_dvd_right ha_dd _))
                (dvd_mul_of_dvd_right hb_d1 _)
            have hb_next : Polynomial.X ^ (d + 3) ∣ b_p 0 :=
              dvd_succ_of_dvd_and_dvd_deriv2 (by omega) hb_d
                (by simpa using X_pow_dvd_cancel_unit hg0_eval hgb_dd)
            have hb_next1 : Polynomial.X ^ (d + 2) ∣ (b_p 0).derivative := hdvd_deriv hb_next
            have hb_sq : Polynomial.X ^ (d + 2) ∣ (b_p 0).derivative ^ 2 := by
              rw [pow_two]; exact dvd_mul_of_dvd_left hb_next1 _
            have h0_tot : Polynomial.X ^ (d + 2) ∣
                g_p 0 * (a_p 0).derivative.derivative - (b_p 0).derivative ^ 2 :=
              (pow_dvd_pow Polynomial.X (by omega : d + 2 ≤ N)).trans hdvd_hess0
            have hga_dd : Polynomial.X ^ (d + 2) ∣ g_p 0 * (a_p 0).derivative.derivative := by
              rw [← sub_add_cancel (g_p 0 * (a_p 0).derivative.derivative) ((b_p 0).derivative ^ 2)]
              exact dvd_add h0_tot hb_sq
            have ha_next : Polynomial.X ^ (d + 4) ∣ a_p 0 :=
              dvd_succ_of_dvd_and_dvd_deriv2 (by omega) ha_d
                (by simpa using X_pow_dvd_cancel_unit hg0_eval hga_dd)
            exact ⟨ha_next, hb_next⟩
        obtain ⟨ha0_M, hb0_M⟩ := hab0_ind (M + 2) le_rfl
        have ha0_dd_M : Polynomial.X ^ (M + 3) ∣ (a_p 0).derivative.derivative :=
          hdvd_deriv (hdvd_deriv ha0_M)
        have hb0_d_M : Polynomial.X ^ (M + 3) ∣ (b_p 0).derivative := hdvd_deriv hb0_M
        have hb0_dd_M : Polynomial.X ^ (M + 2) ∣ (b_p 0).derivative.derivative :=
          hdvd_deriv hb0_d_M
        -- Step 2: Deduce a_p c and b_p c for all c : Fin 3
        have hb_all : ∀ c : Fin 3, Polynomial.X ^ (M + 4) ∣ b_p c := fun c ↦ by
          let E_M1 := pderiv 0 (pderiv 0 (W 0)) * pderiv 0 (pderiv 1 (W c)) -
            pderiv 0 (pderiv 1 (W 0)) * pderiv 0 (pderiv 0 (W c))
          have hE_M1 : HasMinDeg N E_M1 :=
            hquad_cancel (0, 0) (0, 1) (0, 1) (0, 0) 0 c 0 c (hM_mem (0, 1) c)
          have hd : Polynomial.X ^ (M + 3) ∣
              g_p 0 * (b_p c).derivative - (b_p 0).derivative * g_p c := by
            have h1_d := (pow_dvd_pow Polynomial.X (by omega : M + 3 ≤ N)).trans (hψ₀_minDeg hE_M1)
            simpa [E_M1, map_sub, map_mul, hψ₀_W01] using h1_d
          have hgb : Polynomial.X ^ (M + 3) ∣ g_p 0 * (b_p c).derivative := by
            rw [← sub_add_cancel (g_p 0 * (b_p c).derivative) ((b_p 0).derivative * g_p c)]
            exact dvd_add hd (dvd_mul_of_dvd_left hb0_d_M _)
          have h1_bc : Polynomial.X ∣ b_p c := by
            simpa using (pow_dvd_pow Polynomial.X (by decide : 1 ≤ 2)).trans (hb_base c)
          exact hdvd_of_one_deriv h1_bc (X_pow_dvd_cancel_unit hg0_eval hgb)
        have ha_all : ∀ c : Fin 3, Polynomial.X ^ (M + 5) ∣ a_p c := fun c ↦ by
          let E_M2 := pderiv 0 (pderiv 0 (W 0)) * pderiv 1 (pderiv 1 (W c)) -
            pderiv 1 (pderiv 1 (W 0)) * pderiv 0 (pderiv 0 (W c))
          have hE_M2 : HasMinDeg N E_M2 :=
            hquad_cancel (0, 0) (1, 1) (1, 1) (0, 0) 0 c 0 c (hM_mem (1, 1) c)
          have hd : Polynomial.X ^ (M + 3) ∣
              g_p 0 * (a_p c).derivative.derivative - (a_p 0).derivative.derivative * g_p c := by
            have h1_d := (pow_dvd_pow Polynomial.X (by omega : M + 3 ≤ N)).trans (hψ₀_minDeg hE_M2)
            simpa [E_M2, map_sub, map_mul, hψ₀_W11] using h1_d
          have hga : Polynomial.X ^ (M + 3) ∣ g_p 0 * (a_p c).derivative.derivative := by
            rw [← sub_add_cancel (g_p 0 * (a_p c).derivative.derivative)
              ((a_p 0).derivative.derivative * g_p c)]
            exact dvd_add hd (dvd_mul_of_dvd_left ha0_dd_M _)
          have h2_ac : Polynomial.X ^ 2 ∣ a_p c :=
            (pow_dvd_pow Polynomial.X (by decide : 2 ≤ 3)).trans (ha_base c)
          exact hdvd_of_two_deriv2 h2_ac (X_pow_dvd_cancel_unit hg0_eval hga)
        -- Step 3: Deduce g_p 1 and g_p 2
        have hg12_M : ∀ c : Fin 3, c ≠ 0 → Polynomial.X ^ (M + 2) ∣ g_p c := fun c hc0 ↦ by
          let E_M1 := pderiv 0 (pderiv 0 (W 0)) * pderiv 0 (pderiv 1 (W c)) -
            pderiv 0 (pderiv 1 (W 0)) * pderiv 0 (pderiv 0 (W c))
          have hE_M1 : HasMinDeg N E_M1 :=
            hquad_cancel (0, 0) (0, 1) (0, 1) (0, 0) 0 c 0 c (hM_mem (0, 1) c)
          have hpE_M1_eq : pderiv 0 E_M1 =
              pderiv 0 (pderiv 0 (pderiv 0 (W 0))) * pderiv 0 (pderiv 1 (W c)) +
                pderiv 0 (pderiv 0 (W 0)) * pderiv 0 (pderiv 0 (pderiv 1 (W c))) -
                pderiv 0 (pderiv 0 (pderiv 1 (W 0))) * pderiv 0 (pderiv 0 (W c)) -
                pderiv 0 (pderiv 1 (W 0)) * pderiv 0 (pderiv 0 (pderiv 0 (W c))) := by
            dsimp only [E_M1]; simp only [map_sub, pderiv_mul]; ring
          have hd_raw : Polynomial.X ^ (M + 2) ∣
              k0_p * (b_p c).derivative + g_p 0 * (g_p c).derivative -
                (g_p 0).derivative * g_p c -
                (b_p 0).derivative * ψ₀ (pderiv 0 (pderiv 0 (pderiv 0 (W c)))) := by
            have h1_d := (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ N - 1)).trans
              (hψ₀_minDeg (hasMinDeg_pderiv 0 hE_M1))
            rw [hpE_M1_eq] at h1_d
            simpa [map_sub, map_add, map_mul, hψ₀_W01, hψ₀_W001] using h1_d
          have hbc_d : Polynomial.X ^ (M + 2) ∣ (b_p c).derivative :=
            (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 3)).trans (hdvd_deriv (hb_all c))
          have hb0_d2 : Polynomial.X ^ (M + 2) ∣ (b_p 0).derivative :=
            (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 3)).trans hb0_d_M
          have hdiff_g : Polynomial.X ^ (M + 2) ∣
              g_p 0 * (g_p c).derivative - (g_p 0).derivative * g_p c := by
            have hid : g_p 0 * (g_p c).derivative - (g_p 0).derivative * g_p c =
                (k0_p * (b_p c).derivative + g_p 0 * (g_p c).derivative -
                  (g_p 0).derivative * g_p c -
                  (b_p 0).derivative * ψ₀ (pderiv 0 (pderiv 0 (pderiv 0 (W c))))) -
                k0_p * (b_p c).derivative +
                (b_p 0).derivative * ψ₀ (pderiv 0 (pderiv 0 (pderiv 0 (W c)))) := by ring
            rw [hid]
            exact dvd_add (dvd_sub hd_raw (dvd_mul_of_dvd_right hbc_d _))
              (dvd_mul_of_dvd_left hb0_d2 _)
          have hgc_ind : ∀ d : ℕ, d ≤ M + 1 → Polynomial.X ^ (d + 1) ∣ g_p c := by
            intro d
            induction d with
            | zero => intro _; exact hg_base12 c hc0
            | succ d ih =>
              intro hd
              have hgd := ih (by omega)
              have hd_sub := (pow_dvd_pow Polynomial.X (by omega : d + 1 ≤ M + 2)).trans hdiff_g
              have hgg : Polynomial.X ^ (d + 1) ∣ g_p 0 * (g_p c).derivative := by
                rw [← sub_add_cancel (g_p 0 * (g_p c).derivative) ((g_p 0).derivative * g_p c)]
                exact dvd_add hd_sub (dvd_mul_of_dvd_right hgd _)
              exact dvd_succ_of_dvd_and_dvd_deriv1 (by omega) hgd
                (X_pow_dvd_cancel_unit hg0_eval hgg)
          exact hgc_ind (M + 1) le_rfl
        -- Step 4: Deduce (1 + C β * X) * g_p 0 - 2
        have hp2E_hess_eq : pderiv 0 (pderiv 0 E_hess) =
            pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 (W 0)))) * pderiv 1 (pderiv 1 (W 0)) +
              2 * pderiv 0 (pderiv 0 (pderiv 0 (W 0))) *
                pderiv 0 (pderiv 1 (pderiv 1 (W 0))) +
              pderiv 0 (pderiv 0 (W 0)) * pderiv 0 (pderiv 0 (pderiv 1 (pderiv 1 (W 0)))) -
              2 * pderiv 0 (pderiv 0 (pderiv 1 (W 0))) ^ 2 -
              2 * pderiv 0 (pderiv 1 (W 0)) *
                pderiv 0 (pderiv 0 (pderiv 0 (pderiv 1 (W 0)))) := by
          have hp0_2 : pderiv (0 : Fin 2) (2 : MvPolynomial (Fin 2) K) = 0 := by
            rw [← map_ofNat C 2, pderiv_C]
          rw [hpE_hess_eq]
          simp only [map_sub, map_add, pow_two, pderiv_mul, hp0_2]
          ring
        have hdvd_g0_ode : Polynomial.X ^ (M + 2) ∣
            g_p 0 * (g_p 0).derivative.derivative - 2 * (g_p 0).derivative ^ 2 := by
          have h1_d := (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ N - 1 - 1)).trans
            (hψ₀_minDeg (hasMinDeg_pderiv 0 (hasMinDeg_pderiv 0 hE_hess)))
          rw [hp2E_hess_eq] at h1_d
          have hk0_d : ψ₀ (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 1 (W 0))))) = k0_p.derivative := by
            rw [congrArg (pderiv 0) (congrArg (pderiv 0) (pderiv_comm_all 0 1 _)),
              congrArg (pderiv 0) (pderiv_comm_all 0 1 _), pderiv_comm_all 0 1, ← hψ₀_deriv]
          have h2_d : Polynomial.X ^ (M + 2) ∣
              m0_p * (a_p 0).derivative.derivative +
                2 * k0_p * (b_p 0).derivative.derivative +
                g_p 0 * (g_p 0).derivative.derivative -
                2 * (g_p 0).derivative ^ 2 -
                2 * (b_p 0).derivative * k0_p.derivative := by
            simpa [m0_p, k0_p, g_p, map_sub, map_add, map_mul, map_ofNat, pow_two, hψ₀_W11,
              hψ₀_W011, hψ₀_W0011, hψ₀_W001, hψ₀_W01, hk0_d] using h1_d
          have ha0_dd2 : Polynomial.X ^ (M + 2) ∣ (a_p 0).derivative.derivative :=
            (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 3)).trans ha0_dd_M
          have hb0_d2 : Polynomial.X ^ (M + 2) ∣ (b_p 0).derivative :=
            (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 3)).trans hb0_d_M
          have hid : g_p 0 * (g_p 0).derivative.derivative - 2 * (g_p 0).derivative ^ 2 =
              (m0_p * (a_p 0).derivative.derivative +
                2 * k0_p * (b_p 0).derivative.derivative +
                g_p 0 * (g_p 0).derivative.derivative -
                2 * (g_p 0).derivative ^ 2 -
                2 * (b_p 0).derivative * k0_p.derivative) -
              m0_p * (a_p 0).derivative.derivative -
              2 * k0_p * (b_p 0).derivative.derivative +
              2 * k0_p.derivative * (b_p 0).derivative := by ring
          rw [hid]
          exact dvd_add (dvd_sub (dvd_sub h2_d (dvd_mul_of_dvd_right ha0_dd2 _))
            (dvd_mul_of_dvd_right hb0_dd_M _)) (dvd_mul_of_dvd_right hb0_d2 _)
        -- Relate W 0 to jetW f₁ 3 0 up to degree 5 for X ^ 2 ∣ h_p
        have hW_sub_3 : HasMinDeg 5 (W 0 - jetW f₁ 3 0) := by
          have hstep3 : ∀ m : ℕ, HasMinDeg 5 (jetW f₁ (m + 3) 0 - jetW f₁ 3 0) := by
            intro m
            induction m with
            | zero => simp [hasMinDeg_zero_right]
            | succ m ih =>
              have h1_s := hasMinDeg_mono (by omega : 5 ≤ (m + 3) + 2)
                (hasMinDeg_jetW_sub hf₁' (m + 3) 0)
              have hid : jetW f₁ (m + 1 + 3) 0 - jetW f₁ 3 0 =
                  (jetW f₁ (m + 3 + 1) 0 - jetW f₁ (m + 3) 0) +
                    (jetW f₁ (m + 3) 0 - jetW f₁ 3 0) := by
                rw [show m + 1 + 3 = m + 3 + 1 by omega]; abel
              rw [hid]; exact hasMinDeg_add h1_s ih
          rw [← hW_def, show M + 5 = M + 2 + 3 by omega]
          exact hstep3 (M + 2)
        let h_p : Polynomial K := (1 + Polynomial.C β * Polynomial.X) * g_p 0 - 2
        have hh_base2 : Polynomial.X ^ 2 ∣ h_p := by
          have hd_g3 := hψ₀_minDeg (hasMinDeg_pderiv 0 (hasMinDeg_pderiv 0 hW_sub_3))
          rw [map_sub, map_sub, map_sub] at hd_g3
          have hc1_eq : (g_p 0).coeff 1 = (ψ₀ (pderiv 0 (pderiv 0 (jetW f₁ 3 0)))).coeff 1 := by
            have h0_c := (Polynomial.X_pow_dvd_iff.mp hd_g3) 1 (by decide)
            rwa [Polynomial.coeff_sub, sub_eq_zero] at h0_c
          have hc0_eq : (g_p 0).coeff 0 = 2 := by
            have h1 : (Polynomial.X : Polynomial K) ^ 1 ∣ g_p 0 - 2 := by simpa using hg0_sub2
            have h0_c := (Polynomial.X_pow_dvd_iff.mp h1) 0 (by decide)
            rw [Polynomial.coeff_sub, sub_eq_zero] at h0_c
            simpa using h0_c
          rw [Polynomial.X_pow_dvd_iff]
          intro k hk
          rcases k with _ | _ | k
          · simp [h_p, Polynomial.mul_coeff_zero, hc0_eq]
          · dsimp only [h_p]
            rw [Polynomial.coeff_sub, show (2 : Polynomial K).coeff 1 = 0 by simp, sub_zero,
              add_mul, Polynomial.coeff_add, one_mul, mul_assoc, Polynomial.coeff_C_mul,
              Polynomial.coeff_X_mul, hc1_eq, hc0_eq]
            rw [← hβ_def]
            have h2 : (2 : K) ≠ 0 := two_ne_zero
            field_simp [h2]; ring
          · omega
        have hh_ode : Polynomial.X ^ (M + 2) ∣
            2 * h_p.derivative.derivative + h_p * h_p.derivative.derivative -
              2 * h_p.derivative ^ 2 + 2 * Polynomial.C β * g_p 0 * h_p.derivative := by
          let L_p : Polynomial K := 1 + Polynomial.C β * Polynomial.X
          have hL_d : L_p.derivative = Polynomial.C β := by simp [L_p]
          have hhp_d : h_p.derivative = Polynomial.C β * g_p 0 + L_p * (g_p 0).derivative := by
            dsimp only [h_p]; rw [Polynomial.derivative_sub, Polynomial.derivative_ofNat, sub_zero,
              Polynomial.derivative_mul, hL_d]
          have hhp_dd : h_p.derivative.derivative =
              2 * Polynomial.C β * (g_p 0).derivative + L_p * (g_p 0).derivative.derivative := by
            rw [hhp_d, Polynomial.derivative_add, Polynomial.derivative_mul,
              Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_mul, hL_d]
            ring
          have hid : 2 * h_p.derivative.derivative + h_p * h_p.derivative.derivative -
                2 * h_p.derivative ^ 2 + 2 * Polynomial.C β * g_p 0 * h_p.derivative =
              L_p ^ 2 * (g_p 0 * (g_p 0).derivative.derivative - 2 * (g_p 0).derivative ^ 2) := by
            rw [hhp_dd, hhp_d]; dsimp only [h_p, L_p]; ring
          rw [hid]
          exact dvd_mul_of_dvd_right hdvd_g0_ode _
        have hh_ind : ∀ d : ℕ, d ≤ M → Polynomial.X ^ (d + 2) ∣ h_p := by
          intro d
          induction d with
          | zero => intro _; exact hh_base2
          | succ d ih =>
            intro hd
            have hhd := ih (by omega)
            have hhd1 : Polynomial.X ^ (d + 1) ∣ h_p.derivative := hdvd_deriv hhd
            have hhd_weak : Polynomial.X ^ (d + 1) ∣ h_p :=
              (pow_dvd_pow Polynomial.X (by omega : d + 1 ≤ d + 2)).trans hhd
            have htot_d : Polynomial.X ^ (d + 1) ∣
                2 * h_p.derivative.derivative + h_p * h_p.derivative.derivative -
                  2 * h_p.derivative ^ 2 + 2 * Polynomial.C β * g_p 0 * h_p.derivative :=
              (pow_dvd_pow Polynomial.X (by omega : d + 1 ≤ M + 2)).trans hh_ode
            have h2_dd : Polynomial.X ^ (d + 1) ∣ 2 * h_p.derivative.derivative := by
              have hid : 2 * h_p.derivative.derivative =
                  (2 * h_p.derivative.derivative + h_p * h_p.derivative.derivative -
                    2 * h_p.derivative ^ 2 + 2 * Polynomial.C β * g_p 0 * h_p.derivative) -
                  h_p * h_p.derivative.derivative +
                  2 * h_p.derivative * h_p.derivative -
                  2 * Polynomial.C β * g_p 0 * h_p.derivative := by ring
              rw [hid]
              exact dvd_sub (dvd_add (dvd_sub htot_d (dvd_mul_of_dvd_left hhd_weak _))
                (dvd_mul_of_dvd_right hhd1 _)) (dvd_mul_of_dvd_right hhd1 _)
            have hev2 : Polynomial.eval 0 (2 : Polynomial K) ≠ 0 := by simp
            have hdd_d : Polynomial.X ^ (d + 1) ∣ h_p.derivative.derivative :=
              X_pow_dvd_cancel_unit hev2 h2_dd
            exact dvd_succ_of_dvd_and_dvd_deriv2 (by omega) hhd (by simpa using hdd_d)
        exact ⟨fun c ↦ (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 5)).trans (ha_all c),
          fun c ↦ (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 4)).trans (hb_all c),
          hh_ind M le_rfl, hg12_M 1 (by decide), hg12_M 2 (by decide)⟩
      exact ⟨β, hjet_slice⟩

private lemma false_of_quadJetW_sq_and_hess_rels {K : Type*} [Field K] [CharZero K]
    {X₁ : Set (ℙ K (Fin 6 → K))} {f₁ : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K}
    (hX₁' : IsNormalizedSeveriAtOrigin K X₁) (hf₁' : IsLocalImplicitFrame K X₁ f₁)
    (hq0 : quadJetW f₁ 0 = MvPolynomial.X 0 ^ 2)
    (hq1 : quadJetW f₁ 1 = 0) (hq2 : quadJetW f₁ 2 = 0)
    (hD0_mem : hessCram f₁ (0, 0) 0 * hessCram f₁ (1, 1) 0 - hessCram f₁ (0, 1) 0 ^ 2 ∈
      affIdeal K X₁)
    (hM_mem : ∀ (ij : Fin 2 × Fin 2) (c : Fin 3),
      hessCram f₁ (0, 0) 0 * hessCram f₁ ij c - hessCram f₁ ij 0 * hessCram f₁ (0, 0) c ∈
        affIdeal K X₁) : False := by
      let ψ₀ : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![0, Polynomial.X]
      have hψ₀_minDeg : ∀ {m : ℕ} {P : MvPolynomial (Fin 2) K},
          HasMinDeg m P → Polynomial.X ^ m ∣ ψ₀ P := fun hP ↦
        X_pow_dvd_aeval_zero_X_of_hasMinDeg hP
      obtain ⟨β, hjet_slice⟩ := jet_slice_of_quadJetW_sq hX₁' hf₁' hq0 hq1 hq2 hD0_mem hM_mem
      -- Deduce vanishing along γ_aff and tangent space dimension ≥ 4 at v_* = ![-β, 0, 1, 0, 0, 0]
      let γ_aff : Fin 2 ⊕ Fin 3 → Polynomial K := Sum.elim ![0, Polynomial.X] 0
      let γ_hom : Fin 6 → Polynomial K := ![1, 0, Polynomial.X, 0, 0, 0]
      have hγ_dehom : ∀ P : MvPolynomial (Fin 6) K,
          aeval γ_hom P = aeval γ_aff (dehomAlgHom K P) := fun P ↦ by
        refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _ <|
          Set.infinite_univ.mono fun t _ ↦ ?_)
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub]
        have hc1 := AlgHom.congr_fun (comp_aeval γ_hom (Polynomial.aeval t)) P
        simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc1
        have hc2 := AlgHom.congr_fun (comp_aeval γ_aff (Polynomial.aeval t)) (dehomAlgHom K P)
        simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc2
        rw [hc1, hc2, eval_dehomAlgHom]
        have hvec : (fun i : Fin 6 ↦ Polynomial.eval t (γ_hom i)) =
            affLift (fun k : Fin 2 ⊕ Fin 3 ↦ Polynomial.eval t (γ_aff k)) := by
          ext i; fin_cases i
          · simp [γ_hom]
          · change Polynomial.eval t (γ_hom 1) = affLift _ (liftIdx (Sum.inl 0))
            rw [affLift_liftIdx]; simp [γ_hom, γ_aff]
          · change Polynomial.eval t (γ_hom 2) = affLift _ (liftIdx (Sum.inl 1))
            rw [affLift_liftIdx]; simp [γ_hom, γ_aff]
          · change Polynomial.eval t (γ_hom 3) = affLift _ (liftIdx (Sum.inr 0))
            rw [affLift_liftIdx]; simp [γ_hom, γ_aff]
          · change Polynomial.eval t (γ_hom 4) = affLift _ (liftIdx (Sum.inr 1))
            rw [affLift_liftIdx]; simp [γ_hom, γ_aff]
          · change Polynomial.eval t (γ_hom 5) = affLift _ (liftIdx (Sum.inr 2))
            rw [affLift_liftIdx]; simp [γ_hom, γ_aff]
        rw [hvec, sub_self]
      have hcong_γ : ∀ (M : ℕ) (G : MvPolynomial (Fin 2 ⊕ Fin 3) K),
          Polynomial.X ^ (M + 2) ∣
            ψ₀ (aeval (Sum.elim MvPolynomial.X (jetW f₁ (M + 5))) G) - aeval γ_aff G := by
        intro M G
        have hslice_c : ∀ c : Fin 3,
            Polynomial.X ^ (M + 2) ∣ ψ₀ (jetW f₁ (M + 5) c) := (hjet_slice M).1
        generalize jetW f₁ (M + 5) = W at hslice_c ⊢
        let φM : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
          aeval (Sum.elim MvPolynomial.X W)
        induction G using MvPolynomial.induction_on with
        | C r =>
          rw [aeval_C, aeval_C, ψ₀.commutes, sub_self]
          exact dvd_zero _
        | add p q hp hq =>
          rw [map_add, map_add, map_add, add_sub_add_comm]
          exact dvd_add hp hq
        | mul_X p k hp =>
          rw [map_mul, map_mul, map_mul]
          let Xk : MvPolynomial (Fin 2 ⊕ Fin 3) K := MvPolynomial.X k
          have hid : ψ₀ (φM p) * ψ₀ (φM Xk) - aeval γ_aff p * aeval γ_aff Xk =
              (ψ₀ (φM p) - aeval γ_aff p) * ψ₀ (φM Xk) +
                aeval γ_aff p * (ψ₀ (φM Xk) - aeval γ_aff Xk) := by ring
          change Polynomial.X ^ (M + 2) ∣
            ψ₀ (φM p) * ψ₀ (φM Xk) - aeval γ_aff p * aeval γ_aff Xk
          rw [hid]
          refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
          dsimp only [Xk]
          rcases k with i | c
          · fin_cases i <;> simp [φM, ψ₀, γ_aff]
          · simpa [φM, γ_aff] using hslice_c c
      have heq0_of_forall_dvd : ∀ p : Polynomial K,
          (∀ M : ℕ, Polynomial.X ^ (M + 2) ∣ p) → p = 0 := fun p hp ↦ by
        ext n; rw [Polynomial.coeff_zero]
        exact (Polynomial.X_pow_dvd_iff.mp (hp n)) n (by omega)
      have hγ_aff_zero : ∀ G ∈ affIdeal K X₁, aeval γ_aff G = 0 := fun G hG ↦
        heq0_of_forall_dvd _ fun M ↦ by
          have h1_d := (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 5 + 2)).trans
            (hψ₀_minDeg ((mem_affIdeal_iff_forall_jetW hX₁' hf₁' G).mp hG (M + 5)))
          have h2_d := hcong_γ M G
          have hid : aeval γ_aff G =
              ψ₀ (aeval (Sum.elim MvPolynomial.X (jetW f₁ (M + 5))) G) -
                (ψ₀ (aeval (Sum.elim MvPolynomial.X (jetW f₁ (M + 5))) G) - aeval γ_aff G) := by
            ring
          rw [hid]; exact dvd_sub h1_d h2_d
      have hγ_aff_p0 : ∀ G ∈ affIdeal K X₁, aeval γ_aff (pderiv (Sum.inl 0) G) = 0 := fun G hG ↦
        heq0_of_forall_dvd _ fun M ↦ by
          let W := jetW f₁ (M + 5)
          let φM : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
            aeval (Sum.elim MvPolynomial.X W)
          have hmin : HasMinDeg (M + 6) (pderiv 0 (φM G)) :=
            hasMinDeg_pderiv 0 ((mem_affIdeal_iff_forall_jetW hX₁' hf₁' G).mp hG (M + 5))
          have hd_tot : Polynomial.X ^ (M + 2) ∣ ψ₀ (pderiv 0 (φM G)) :=
            (pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 6)).trans (hψ₀_minDeg hmin)
          have hchain := pderiv_aeval_sum_elim W 0 G
          rw [hchain, map_add, map_sum] at hd_tot
          have hsum_dvd : Polynomial.X ^ (M + 2) ∣
              ∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G) * pderiv 0 (W c)) :=
            Finset.dvd_sum fun c _ ↦ by
              rw [map_mul]; exact dvd_mul_of_dvd_right ((hjet_slice M).2.1 c) _
          have hφ_dvd : Polynomial.X ^ (M + 2) ∣ ψ₀ (φM (pderiv (Sum.inl 0) G)) := by
            rw [← add_sub_cancel_right (ψ₀ (φM (pderiv (Sum.inl 0) G)))
              (∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G) * pderiv 0 (W c)))]
            exact dvd_sub hd_tot hsum_dvd
          have hid : aeval γ_aff (pderiv (Sum.inl 0) G) =
              ψ₀ (φM (pderiv (Sum.inl 0) G)) -
                (ψ₀ (φM (pderiv (Sum.inl 0) G)) - aeval γ_aff (pderiv (Sum.inl 0) G)) := by ring
          rw [hid]; exact dvd_sub hφ_dvd (hcong_γ M (pderiv (Sum.inl 0) G))
      have hγ_aff_p00_w0 : ∀ G ∈ affIdeal K X₁,
          (1 + Polynomial.C β * Polynomial.X) *
              aeval γ_aff (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G)) +
            2 * aeval γ_aff (pderiv (Sum.inr 0) G) = 0 := fun G hG ↦
        heq0_of_forall_dvd _ fun M ↦ by
          let W := jetW f₁ (M + 5)
          let φM : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
            aeval (Sum.elim MvPolynomial.X W)
          let L_p : Polynomial K := 1 + Polynomial.C β * Polynomial.X
          have hmin : HasMinDeg (M + 5) (pderiv 0 (pderiv 0 (φM G))) :=
            hasMinDeg_pderiv 0 (hasMinDeg_pderiv 0
              ((mem_affIdeal_iff_forall_jetW hX₁' hf₁' G).mp hG (M + 5)))
          have hd_tot : Polynomial.X ^ (M + 2) ∣ L_p * ψ₀ (pderiv 0 (pderiv 0 (φM G))) :=
            dvd_mul_of_dvd_right ((pow_dvd_pow Polynomial.X (by omega : M + 2 ≤ M + 5)).trans
              (hψ₀_minDeg hmin)) _
          have hc1 := pderiv_aeval_sum_elim W 0 G
          have hc2 : pderiv 0 (pderiv 0 (φM G)) =
              φM (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G)) +
                (∑ d : Fin 3, φM (pderiv (Sum.inr d) (pderiv (Sum.inl 0) G)) * pderiv 0 (W d)) +
                ∑ c : Fin 3,
                  ((φM (pderiv (Sum.inl 0) (pderiv (Sum.inr c) G)) +
                    ∑ d : Fin 3, φM (pderiv (Sum.inr d) (pderiv (Sum.inr c) G)) * pderiv 0 (W d)) *
                      pderiv 0 (W c) +
                    φM (pderiv (Sum.inr c) G) * pderiv 0 (pderiv 0 (W c))) := by
            rw [hc1, map_add, pderiv_aeval_sum_elim W 0 (pderiv (Sum.inl 0) G), map_sum]
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [pderiv_mul, pderiv_aeval_sum_elim W 0 (pderiv (Sum.inr c) G)]
          rw [hc2] at hd_tot
          have hmid1 : Polynomial.X ^ (M + 2) ∣
              L_p * ψ₀ (∑ d : Fin 3,
                φM (pderiv (Sum.inr d) (pderiv (Sum.inl 0) G)) * pderiv 0 (W d)) :=
            dvd_mul_of_dvd_right (by
              rw [map_sum]; exact Finset.dvd_sum fun d _ ↦ by
                rw [map_mul]; exact dvd_mul_of_dvd_right ((hjet_slice M).2.1 d) _) _
          have hmid2 : Polynomial.X ^ (M + 2) ∣
              L_p * ∑ c : Fin 3, ψ₀
                ((φM (pderiv (Sum.inl 0) (pderiv (Sum.inr c) G)) +
                  ∑ d : Fin 3, φM (pderiv (Sum.inr d) (pderiv (Sum.inr c) G)) * pderiv 0 (W d)) *
                    pderiv 0 (W c)) :=
            dvd_mul_of_dvd_right (Finset.dvd_sum fun c _ ↦ by
              rw [map_mul]; exact dvd_mul_of_dvd_right ((hjet_slice M).2.1 c) _) _
          have hmain : Polynomial.X ^ (M + 2) ∣
              L_p * ψ₀ (φM (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) +
                L_p * ∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G)) *
                  ψ₀ (pderiv 0 (pderiv 0 (W c))) := by
            have hexp_tot : L_p * ψ₀
                (φM (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G)) +
                  (∑ d : Fin 3, φM (pderiv (Sum.inr d) (pderiv (Sum.inl 0) G)) * pderiv 0 (W d)) +
                  ∑ c : Fin 3,
                    ((φM (pderiv (Sum.inl 0) (pderiv (Sum.inr c) G)) +
                      ∑ d : Fin 3,
                        φM (pderiv (Sum.inr d) (pderiv (Sum.inr c) G)) * pderiv 0 (W d)) *
                        pderiv 0 (W c) +
                      φM (pderiv (Sum.inr c) G) * pderiv 0 (pderiv 0 (W c)))) =
                (L_p * ψ₀ (φM (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) +
                  L_p * ∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G)) *
                    ψ₀ (pderiv 0 (pderiv 0 (W c)))) +
                L_p * ψ₀ (∑ d : Fin 3,
                  φM (pderiv (Sum.inr d) (pderiv (Sum.inl 0) G)) * pderiv 0 (W d)) +
                L_p * ∑ c : Fin 3, ψ₀
                  ((φM (pderiv (Sum.inl 0) (pderiv (Sum.inr c) G)) +
                    ∑ d : Fin 3, φM (pderiv (Sum.inr d) (pderiv (Sum.inr c) G)) * pderiv 0 (W d)) *
                      pderiv 0 (W c)) := by
              simp only [map_add, map_sum, map_mul, Finset.sum_add_distrib]; ring
            rw [hexp_tot] at hd_tot
            have hsub := dvd_sub (dvd_sub hd_tot hmid2) hmid1
            convert hsub using 1; ring
          have hsum3 : L_p * ∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G)) *
                ψ₀ (pderiv 0 (pderiv 0 (W c))) -
              2 * aeval γ_aff (pderiv (Sum.inr 0) G) =
              ψ₀ (φM (pderiv (Sum.inr 0) G)) * (L_p * ψ₀ (pderiv 0 (pderiv 0 (W 0))) - 2) +
                2 * (ψ₀ (φM (pderiv (Sum.inr 0) G)) - aeval γ_aff (pderiv (Sum.inr 0) G)) +
                L_p * ψ₀ (φM (pderiv (Sum.inr 1) G)) * ψ₀ (pderiv 0 (pderiv 0 (W 1))) +
                L_p * ψ₀ (φM (pderiv (Sum.inr 2) G)) * ψ₀ (pderiv 0 (pderiv 0 (W 2))) := by
            rw [Fin.sum_univ_three]; ring
          have hd_sum3 : Polynomial.X ^ (M + 2) ∣
              L_p * ∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G)) *
                ψ₀ (pderiv 0 (pderiv 0 (W c))) -
              2 * aeval γ_aff (pderiv (Sum.inr 0) G) := by
            rw [hsum3]
            exact dvd_add (dvd_add (dvd_add
              (dvd_mul_of_dvd_right (hjet_slice M).2.2.1 _)
              (dvd_mul_of_dvd_right (hcong_γ M (pderiv (Sum.inr 0) G)) _))
              (dvd_mul_of_dvd_right (hjet_slice M).2.2.2.1 _))
              (dvd_mul_of_dvd_right (hjet_slice M).2.2.2.2 _)
          have hd_first : Polynomial.X ^ (M + 2) ∣
              L_p * (ψ₀ (φM (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) -
                aeval γ_aff (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) :=
            dvd_mul_of_dvd_right (hcong_γ M (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) _
          have hid : L_p * aeval γ_aff (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G)) +
                2 * aeval γ_aff (pderiv (Sum.inr 0) G) =
              (L_p * ψ₀ (φM (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) +
                L_p * ∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G)) *
                  ψ₀ (pderiv 0 (pderiv 0 (W c)))) -
              L_p * (ψ₀ (φM (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) -
                aeval γ_aff (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) G))) -
              (L_p * ∑ c : Fin 3, ψ₀ (φM (pderiv (Sum.inr c) G)) *
                  ψ₀ (pderiv 0 (pderiv 0 (W c))) -
                2 * aeval γ_aff (pderiv (Sum.inr 0) G)) := by ring
          rw [hid]
          exact dvd_sub (dvd_sub hmain hd_first) hd_sum3
      -- Line polynomial evaluation lemma along ![X, 0, 1, 0, 0, 0]
      let γ_line : Fin 6 → Polynomial K := ![Polynomial.X, 0, 1, 0, 0, 0]
      have hline_zero_of_γ_hom : ∀ {k : ℕ} {P : MvPolynomial (Fin 6) K},
          P.IsHomogeneous k → aeval γ_hom P = 0 → aeval γ_line P = 0 := fun {k P} hPk hP0 ↦ by
        refine Polynomial.eq_zero_of_infinite_isRoot _ <|
          (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono fun s hs ↦ ?_
        have hs0 : s ≠ 0 := hs.2
        have hc_l := AlgHom.congr_fun (comp_aeval γ_line (Polynomial.aeval s)) P
        simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc_l
        have hc_h := AlgHom.congr_fun (comp_aeval γ_hom (Polynomial.aeval s⁻¹)) P
        simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc_h
        have hvec_l : (fun i : Fin 6 ↦ Polynomial.eval s (γ_line i)) =
            s • (fun i : Fin 6 ↦ Polynomial.eval s⁻¹ (γ_hom i)) := by
          ext i; revert i
          refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [γ_line, γ_hom, mul_inv_cancel₀ hs0]
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hc_l, hvec_l, hPk.eval_smul, ← hc_h, hP0,
          Polynomial.eval_zero, mul_zero]
      let v_foc : Fin 6 → K := ![-β, 0, 1, 0, 0, 0]
      have hv_foc0 : v_foc ≠ 0 := fun h0 ↦ by
        have h2 : v_foc 2 = 0 := congrFun h0 2
        simp [v_foc] at h2
      have heval_foc_of_line : ∀ {P : MvPolynomial (Fin 6) K},
          aeval γ_line P = 0 → eval v_foc P = 0 := fun {P} hP0 ↦ by
        have hc := AlgHom.congr_fun (comp_aeval γ_line (Polynomial.aeval (-β))) P
        simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, aeval_eq_eval] at hc
        have hvec : (fun i : Fin 6 ↦ Polynomial.eval (-β) (γ_line i)) = v_foc := by
          ext i; revert i
          refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [γ_line, v_foc]
        rw [← hvec, ← hc, hP0, Polynomial.eval_zero]
      let I₁ := MvPolynomial.vanishingIdeal K (Projectivization.affineCone X₁)
      have hFd_van : ∀ (d : ℕ) {Fd : MvPolynomial (Fin 6) K},
          Fd.IsHomogeneous d → Fd ∈ I₁ →
          eval v_foc Fd = 0 ∧
            eval v_foc (pderiv 0 Fd) = 0 ∧
            eval v_foc (pderiv 1 Fd) = 0 ∧
            eval v_foc (pderiv 2 Fd) = 0 ∧
            eval v_foc (pderiv 3 Fd) = 0 := by
        intro d Fd hFd hFd_I
        have hdehom : dehomAlgHom K Fd ∈ affIdeal K X₁ := dehomAlgHom_mem_affIdeal hFd_I
        have hγFd : aeval γ_hom Fd = 0 := (hγ_dehom Fd).trans (hγ_aff_zero _ hdehom)
        have hline_Fd : aeval γ_line Fd = 0 := hline_zero_of_γ_hom hFd hγFd
        have hv0_Fd : eval v_foc Fd = 0 := heval_foc_of_line hline_Fd
        by_cases hd0 : d = 0
        · subst hd0
          refine ⟨hv0_Fd, ?_⟩
          rw [eq_C_of_isHomogeneous_zero hFd]
          exact ⟨by simp, by simp, by simp, by simp⟩
        · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
          -- pderiv 0 via derivative along γ_line
          have hγ_line_deriv : ∀ Q : MvPolynomial (Fin 6) K,
              (aeval γ_line Q).derivative = aeval γ_line (pderiv 0 Q) := fun Q ↦ by
            induction Q using MvPolynomial.induction_on with
            | C a => simp
            | add p q hp hq => simp [hp, hq]
            | mul_X p j hp =>
              rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
              revert j; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [γ_line]
          have hv_p0 : eval v_foc (pderiv 0 Fd) = 0 :=
            heval_foc_of_line (by rw [← hγ_line_deriv, hline_Fd, Polynomial.derivative_zero])
          -- pderiv 1
          have hγ_p1 : aeval γ_hom (pderiv 1 Fd) = 0 := by
            rw [hγ_dehom, ← liftIdx_inl_zero, ← pderiv_dehomAlgHom]
            exact hγ_aff_p0 _ hdehom
          have hv_p1 : eval v_foc (pderiv 1 Fd) = 0 :=
            heval_foc_of_line (hline_zero_of_γ_hom (isHomogeneous_pderiv_six hd1 1 hFd) hγ_p1)
          -- pderiv 2 via derivative along γ_hom
          have hγ_hom_deriv : ∀ Q : MvPolynomial (Fin 6) K,
              (aeval γ_hom Q).derivative = aeval γ_hom (pderiv 2 Q) := fun Q ↦ by
            induction Q using MvPolynomial.induction_on with
            | C a => simp
            | add p q hp hq => simp [hp, hq]
            | mul_X p j hp =>
              rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
              revert j; refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [γ_hom]
          have hγ_p2 : aeval γ_hom (pderiv 2 Fd) = 0 := by
            rw [← hγ_hom_deriv, hγFd, Polynomial.derivative_zero]
          have hv_p2 : eval v_foc (pderiv 2 Fd) = 0 :=
            heval_foc_of_line (hline_zero_of_γ_hom (isHomogeneous_pderiv_six hd1 2 hFd) hγ_p2)
          -- pderiv 3 via Φ := (X 0 + C β * X 2) * pderiv 1 (pderiv 1 Fd) + C 2 * pderiv 3 Fd
          let Φ : MvPolynomial (Fin 6) K :=
            (MvPolynomial.X 0 + C β * MvPolynomial.X 2) * pderiv 1 (pderiv 1 Fd) +
              C 2 * pderiv 3 Fd
          have hΦ_hom : Φ.IsHomogeneous (d - 1) := by
            have hterm2 : (C (2 : K) * pderiv 3 Fd).IsHomogeneous (d - 1) :=
              (isHomogeneous_pderiv_six hd1 3 hFd).C_mul 2
            by_cases hd2 : 2 ≤ d
            · have hp11 : (pderiv 1 (pderiv 1 Fd)).IsHomogeneous (d - 2) := by
                simpa [Nat.sub_sub] using
                  isHomogeneous_pderiv_six (by omega) 1 (isHomogeneous_pderiv_six hd1 1 hFd)
              have hlin : (MvPolynomial.X 0 + C β * MvPolynomial.X 2 :
                  MvPolynomial (Fin 6) K).IsHomogeneous 1 :=
                (isHomogeneous_X K 0).add ((isHomogeneous_X K 2).C_mul β)
              have hterm1 : ((MvPolynomial.X 0 + C β * MvPolynomial.X 2) *
                  pderiv 1 (pderiv 1 Fd)).IsHomogeneous (d - 1) := by
                have hm := hlin.mul hp11
                rwa [show 1 + (d - 2) = d - 1 by omega] at hm
              exact hterm1.add hterm2
            · have hd_eq1 : d = 1 := by omega
              subst hd_eq1
              have hp1_hom0 : (pderiv 1 Fd).IsHomogeneous 0 := isHomogeneous_pderiv_six le_rfl 1 hFd
              have hp11_0 : pderiv 1 (pderiv 1 Fd) = 0 := by
                rw [eq_C_of_isHomogeneous_zero hp1_hom0]; simp
              dsimp only [Φ]; rw [hp11_0, mul_zero, zero_add]
              exact hterm2
          have hγ_Φ : aeval γ_hom Φ = 0 := by
            dsimp only [Φ]
            rw [map_add, map_mul, map_mul, map_add, map_mul, aeval_C, Polynomial.algebraMap_eq,
              aeval_C, Polynomial.algebraMap_eq]
            have hX02 : aeval γ_hom (MvPolynomial.X 0 : MvPolynomial (Fin 6) K) +
                Polynomial.C β * aeval γ_hom (MvPolynomial.X 2 : MvPolynomial (Fin 6) K) =
                1 + Polynomial.C β * Polynomial.X := by simp [γ_hom]
            have hp11_eq : aeval γ_hom (pderiv 1 (pderiv 1 Fd)) =
                aeval γ_aff (pderiv (Sum.inl 0) (pderiv (Sum.inl 0) (dehomAlgHom K Fd))) := by
              rw [hγ_dehom, ← liftIdx_inl_zero, ← pderiv_dehomAlgHom, ← pderiv_dehomAlgHom]
            have hp3_eq : aeval γ_hom (pderiv 3 Fd) =
                aeval γ_aff (pderiv (Sum.inr 0) (dehomAlgHom K Fd)) := by
              rw [hγ_dehom, ← liftIdx_inr_zero, ← pderiv_dehomAlgHom]
            rw [hX02, hp11_eq, hp3_eq, Polynomial.C_ofNat]
            exact hγ_aff_p00_w0 _ hdehom
          have hlin0 : v_foc 0 + β * v_foc 2 = 0 := by
            have h0_v : v_foc 0 = -β := rfl
            have h2_v : v_foc 2 = 1 := rfl
            rw [h0_v, h2_v]; ring
          have hv_Φ' : (v_foc 0 + β * v_foc 2) * eval v_foc (pderiv 1 (pderiv 1 Fd)) +
              2 * eval v_foc (pderiv 3 Fd) = 0 := by
            simpa [Φ] using heval_foc_of_line (hline_zero_of_γ_hom hΦ_hom hγ_Φ)
          rw [hlin0, zero_mul, zero_add] at hv_Φ'
          exact ⟨hv0_Fd, hv_p0, hv_p1, hv_p2, (mul_eq_zero.mp hv_Φ').resolve_left two_ne_zero⟩
      have hF_all : ∀ F ∈ I₁,
          eval v_foc F = 0 ∧
            ∀ m : Fin 4, eval v_foc (pderiv m.castSucc.castSucc F) = 0 := fun F hF ↦ by
        have hsum := (MvPolynomial.sum_homogeneousComponent F).symm
        have hmem_d : ∀ d : ℕ, MvPolynomial.homogeneousComponent d F ∈ I₁ :=
          homogeneousComponent_mem_vanishingIdeal_affineCone hF
        refine ⟨?_, fun m ↦ ?_⟩
        · conv_lhs => rw [hsum]
          rw [map_sum]
          exact Finset.sum_eq_zero fun d _ ↦
            (hFd_van d (MvPolynomial.homogeneousComponent_isHomogeneous d F) (hmem_d d)).1
        · conv_lhs => rw [hsum]
          rw [map_sum (pderiv m.castSucc.castSucc), map_sum (eval v_foc)]
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          have hv := hFd_van d (MvPolynomial.homogeneousComponent_isHomogeneous d F) (hmem_d d)
          fin_cases m <;> [exact hv.2.1; exact hv.2.2.1; exact hv.2.2.2.1; exact hv.2.2.2.2]
      have hv_foc_cone : v_foc ∈ Projectivization.affineCone X₁ :=
        (mem_affineCone_iff_forall_vanishingIdeal hX₁'.1.1).mpr fun F hF ↦ (hF_all F hF).1
      let p_foc := Projectivization.mk K v_foc hv_foc0
      have hp_foc_X : p_foc ∈ X₁ := (Projectivization.mem_affineCone_iff_mk_mem hv_foc0).mp
        hv_foc_cone
      let T_foc := Projectivization.affineTangentSpace X₁ p_foc
      have hbasis_mem : ∀ m : Fin 4, (Pi.single m.castSucc.castSucc (1 : K) : Fin 6 → K) ∈ T_foc :=
        fun m ↦ by
          dsimp only [T_foc, p_foc]
          rw [Projectivization.affineTangentSpace_eq_zariskiTangentSubspace_of_mk_eq X₁ hv_foc0
            rfl, MvPolynomial.mem_zariskiTangentSubspace_iff]
          ext ⟨F, hF⟩
          simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.single_apply, mul_ite,
            mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
          exact (hF_all F hF).2 m
      let b4 : Fin 4 → Fin 6 → K := fun m ↦ Pi.single m.castSucc.castSucc 1
      have hb4_li : LinearIndependent K b4 := Fintype.linearIndependent_iff.mpr fun g hg m ↦ by
        have hc := congrFun hg m.castSucc.castSucc
        simp only [Finset.sum_apply, Pi.smul_apply, b4, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Fin.castSucc_inj] at hc
        simpa using hc
      have hle_T : Submodule.span K (Set.range b4) ≤ T_foc :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hbasis_mem)
      have hge4 : 4 ≤ Module.finrank K T_foc := by
        have hm := Submodule.finrank_mono hle_T
        rwa [finrank_span_eq_card hb4_li, Fintype.card_fin] at hm
      have heq3 : Module.finrank K T_foc = 3 := hX₁'.1.2.2.2.2.2.1 p_foc hp_foc_X
      omega

/-- **Generic Second Fundamental Form Rank Three**: over an algebraically closed field of
characteristic zero, every `IsClosedSeveriSurface` admits $h_{\mathrm{II}} \notin I(\widehat{X})$
such that every coordinate normalization on $\{h_{\mathrm{II}} \neq 0\}$ has `sffQuadRank = 3`. -/
theorem exists_generic_sffRank_eq_three {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Set (ℙ K (Fin 6 → K))} (hX : IsClosedSeveriSurface K X) :
    ∃ h_II : MvPolynomial (Fin 6) K,
      h_II ∉ MvPolynomial.vanishingIdeal K (Projectivization.affineCone X) ∧
      ∀ v ∈ Projectivization.affineCone X, v ≠ 0 → eval v h_II ≠ 0 →
        ∀ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)),
          e (Pi.single 0 1) = v →
          let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
          IsNormalizedSeveriAtOrigin K X' →
          ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
            IsLocalImplicitFrame K X' f → sffQuadRank K f = 3 := by
  obtain ⟨r_max, Δ_osc, h_II, w_osc, hr_le3, _, hh_II_notI, _, _, hgen⟩ :=
    exists_generic_sffRank_locus hX
  have hr_eq3 : r_max = 3 := by
    obtain ⟨v₀, hv₀C, hv₀0, hv₀_h⟩ := exists_cone_ne_zero_eval_ne_zero hX hh_II_notI
    obtain ⟨e₀, he₀_v₀, _, hX'₀_cl, he₀_in, he₀_tan⟩ :=
      exists_coord_normalization_at_point hX hv₀C hv₀0
    let X'₀ := Projectivization.map e₀.symm.toLinearMap e₀.symm.injective '' X
    have hX'₀ : IsNormalizedSeveriAtOrigin K X'₀ := ⟨hX'₀_cl, he₀_in, he₀_tan⟩
    obtain ⟨f₀, hf₀⟩ := exists_localImplicitFrame hX'₀
    have hrk_f₀ : sffQuadRank K f₀ = r_max := (hgen v₀ hv₀C hv₀0 hv₀_h).2.2 e₀ he₀_v₀ hX'₀ f₀ hf₀
    have hpull_hII : ∀ (e : (Fin 6 → K) ≃ₗ[K] (Fin 6 → K)),
        e (Pi.single 0 1) = v₀ →
        let X' := Projectivization.map e.symm.toLinearMap e.symm.injective '' X
        IsNormalizedSeveriAtOrigin K X' →
        ∀ f : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K,
        IsLocalImplicitFrame K X' f →
        ∃ h_aff : MvPolynomial (Fin 2 ⊕ Fin 3) K,
          h_aff ∉ affIdeal K X' ∧
          ∀ uw ∈ affChart X', eval uw h_aff ≠ 0 → eval uw (jacW f).det ≠ 0 →
            ∃ (X_uw : Set (ℙ K (Fin 6 → K))) (f_uw : Fin 3 → MvPolynomial (Fin 2 ⊕ Fin 3) K),
              IsNormalizedSeveriAtOrigin K X_uw ∧ IsLocalImplicitFrame K X_uw f_uw ∧
              sffQuadRank K f_uw = r_max ∧
              ∀ (i j : Fin 2) (c : Fin 3),
                eval 0 (pderiv i (pderiv j (quadJetW f_uw c))) =
                  (eval uw (jacW f).det)⁻¹ ^ 3 * eval uw (hessCram f (i, j) c) := by
      intro e he_v₀ X' hX' f hf
      let φe : MvPolynomial (Fin 6) K →ₐ[K] MvPolynomial (Fin 6) K :=
        aeval fun a ↦ ∑ b : Fin 6, C (e (Pi.single b 1) a) * MvPolynomial.X b
      have hev_φe : ∀ (z : Fin 6 → K) (P : MvPolynomial (Fin 6) K),
          eval z (φe P) = eval (e z) P := fun z P ↦ by
        have hz_eq : ∀ a : Fin 6, (∑ b : Fin 6, e (Pi.single b 1) a * z b) = e z a := fun a ↦ by
          conv_rhs => rw [show z = ∑ b : Fin 6, z b • Pi.single b (1 : K) by
            ext b; simp [Pi.single_apply]]
          simp [mul_comm]
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p a hp =>
          rw [map_mul, eval_mul, hp]; dsimp only [φe]; rw [aeval_X]; simp [hz_eq a]
      let h_aff := dehomAlgHom K (φe h_II)
      have hh_aff_not : h_aff ∉ affIdeal K X' := fun hm ↦ hv₀_h <| by
        have h0 := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX')
        rwa [aeval_eq_eval, eval_dehomAlgHom, affLift_zero, hev_φe, he_v₀] at h0
      refine ⟨h_aff, hh_aff_not, fun uw huw h_uw hδ ↦ ?_⟩
      obtain ⟨e_uw, f_uw, he_uw0, hX_uw, hf_uw, hhess_eq⟩ :=
        exists_shifted_frame_hessCram hX' hf huw hδ
      let e_tot := e_uw.trans e
      have hv_uw_eq : e_tot (Pi.single 0 1) = e (affLift uw) := by
        change e (e_uw (Pi.single 0 1)) = _; rw [he_uw0]
      have hv_uw_cone : e (affLift uw) ∈ Projectivization.affineCone X := by
        have hc : affLift uw ∈ Projectivization.affineCone X' := huw
        rw [Projectivization.affineCone_image_map_linearEquiv] at hc
        obtain ⟨w, hwC, hw_eq⟩ := hc
        have : e (affLift uw) = w := by rw [← hw_eq, e.apply_symm_apply]
        exact this ▸ hwC
      have hv_uw_ne0 : e (affLift uw) ≠ 0 := e.map_ne_zero_iff.mpr (affLift_ne_zero uw)
      have hv_uw_h : eval (e (affLift uw)) h_II ≠ 0 := by
        rwa [← hev_φe, ← eval_dehomAlgHom]
      have hX_tot_eq : Projectivization.map e_tot.symm.toLinearMap e_tot.symm.injective '' X =
          Projectivization.map e_uw.symm.toLinearMap e_uw.symm.injective '' X' := by
        ext p; simp only [Set.mem_image]
        constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨Projectivization.map e.symm.toLinearMap e.symm.injective q, ⟨q, hq, rfl⟩, ?_⟩
          induction q using Projectivization.ind with | h u hu =>
          simp [Projectivization.map_mk, e_tot]
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          refine ⟨q, hq, ?_⟩
          induction q using Projectivization.ind with | h u hu =>
          simp [Projectivization.map_mk, e_tot]
      have hrk_uw : sffQuadRank K f_uw = r_max :=
        (hgen (e (affLift uw)) hv_uw_cone hv_uw_ne0 hv_uw_h).2.2 e_tot hv_uw_eq
          (hX_tot_eq.symm ▸ hX_uw) f_uw (hX_tot_eq.symm ▸ hf_uw)
      exact ⟨_, f_uw, hX_uw, hf_uw, hrk_uw, hhess_eq⟩
    have hr_ne2 : r_max ≠ 2 := fun h2 ↦ not_sffQuadRank_eq_two hX'₀ hf₀ (hrk_f₀.trans h2)
    have hr_ne0 : r_max ≠ 0 := by
      intro h0
      obtain ⟨h_aff, hh_aff_not, hshift⟩ := hpull_hII e₀ he₀_v₀ hX'₀ f₀ hf₀
      have hΔ_not : (jacW f₀).det ∉ affIdeal K X'₀ := fun hm ↦ by
        have hv := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX'₀)
        rw [aeval_eq_eval, eval_zero_jacW_det hf₀] at hv; exact one_ne_zero hv
      have hhc_mem : ∀ i j : Fin 2, hessCram f₀ (i, j) 0 ∈ affIdeal K X'₀ := fun i j ↦ by
        have hprod : h_aff * (jacW f₀).det * hessCram f₀ (i, j) 0 ∈ affIdeal K X'₀ :=
          MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
            rw [aeval_eq_eval, eval_mul, eval_mul]
            by_cases hh : eval uw h_aff = 0
            · simp [hh]
            · by_cases hδ : eval uw (jacW f₀).det = 0
              · simp [hδ]
              · obtain ⟨_, f_uw, _, _, hrk_uw, hhess⟩ := hshift uw huw hh hδ
                rw [h0] at hrk_uw
                have hq0_uw : quadJetW f_uw 0 = 0 := by
                  let U_uw := Submodule.span K (Set.range (quadJetW f_uw))
                  have : FiniteDimensional K ↥U_uw :=
                    FiniteDimensional.span_of_finite K (Set.finite_range (quadJetW f_uw))
                  have hbot : U_uw = ⊥ := Submodule.finrank_eq_zero.mp hrk_uw
                  exact (Submodule.mem_bot K).mp (hbot ▸ Submodule.subset_span ⟨0, rfl⟩)
                have heq := hhess i j 0
                rw [hq0_uw] at heq; simp only [map_zero] at heq
                have hinv0 : (eval uw (jacW f₀).det)⁻¹ ^ 3 ≠ 0 := pow_ne_zero 3 (inv_ne_zero hδ)
                rw [(mul_eq_zero.mp heq.symm).resolve_left hinv0, mul_zero]
        rcases (isPrime_affIdeal hX'₀).mem_or_mem hprod with h12 | h3
        · exact False.elim (((isPrime_affIdeal hX'₀).mem_or_mem h12).elim hh_aff_not hΔ_not)
        · exact h3
      have hjet_all : ∀ N : ℕ, HasMinDeg (N + 2)
          ((aeval (Sum.elim MvPolynomial.X (jetW f₀ N)) :
            MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K)
              (MvPolynomial.X (Sum.inr 0))) := fun N ↦ by
        simp only [aeval_X, Sum.elim_inr]
        let φN : MvPolynomial (Fin 2 ⊕ Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
          aeval (Sum.elim MvPolynomial.X (jetW f₀ N))
        have hΔ3_0 : eval 0 (φN (jacW f₀).det ^ 3) ≠ 0 := by
          have hc := AlgHom.congr_fun
            (comp_aeval (Sum.elim MvPolynomial.X (jetW f₀ N)) (aeval (0 : Fin 2 → K)))
            (jacW f₀).det
          simp only [AlgHom.comp_apply, aeval_eq_eval] at hc
          have hz : (fun k : Fin 2 ⊕ Fin 3 ↦ eval (0 : Fin 2 → K)
              (Sum.elim MvPolynomial.X (jetW f₀ N) k)) = 0 := by
            ext (_ | c)
            · simp
            · exact (hasMinDeg_one_iff_eval_zero _).mp
                (hasMinDeg_mono (by decide : 1 ≤ 2) (hasMinDeg_jetW_two hf₀ N c))
          rw [hz] at hc
          rw [map_pow, hc, eval_zero_jacW_det hf₀, one_pow]; exact one_ne_zero
        have hp2_N : ∀ i j : Fin 2, HasMinDeg N (pderiv i (pderiv j (jetW f₀ N 0))) := fun i j ↦ by
          have h1 := hasMinDeg_hessCram_jetW hf₀ N i j 0
          have h2 := hasMinDeg_mono (by omega : N ≤ N + 2)
            ((mem_affIdeal_iff_forall_jetW hX'₀ hf₀ _).mp (hhc_mem i j) N)
          refine hasMinDeg_of_eval_zero_ne_zero_mul hΔ3_0 ?_
          rw [← sub_add_cancel (φN (jacW f₀).det ^ 3 * pderiv i (pderiv j (jetW f₀ N 0)))
            (φN (hessCram f₀ (i, j) 0))]
          exact hasMinDeg_add h1 h2
        have hw_min2 := hasMinDeg_jetW_two hf₀ N 0
        have hw0 : eval 0 (jetW f₀ N 0) = 0 :=
          (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_mono (by decide : 1 ≤ 2) hw_min2)
        have hpw0 : ∀ j : Fin 2, eval 0 (pderiv j (jetW f₀ N 0)) = 0 := fun j ↦
          (hasMinDeg_one_iff_eval_zero _).mp (hasMinDeg_pderiv j hw_min2)
        exact hasMinDeg_succ_of_pderiv hw0 fun j ↦
          hasMinDeg_succ_of_pderiv (hpw0 j) fun i ↦ hp2_N i j
      exact coord_inr_notMem_affIdeal hX'₀ 0
        ((mem_affIdeal_iff_forall_jetW hX'₀ hf₀ _).mpr hjet_all)
    have hr_ne1 : r_max ≠ 1 := by
      intro h1
      have hrk1 : sffQuadRank K f₀ = 1 := hrk_f₀.trans h1
      have hdet0_f₀ : ∀ c : Fin 3, hessDet2 (quadJetW f₀ c) = 0 :=
        hessDet2_eq_zero_of_sffQuadRank_eq_one hX'₀ hf₀ hrk1
      obtain ⟨e_tn, f₁, he_tn0, hX₁, hf₁, hq0, hq1, hq2⟩ :=
        exists_tangNormal_quadJetW_sq hX'₀ hf₀ hrk1 hdet0_f₀
      let e₁ := e_tn.trans e₀
      have he₁_v₀ : e₁ (Pi.single 0 1) = v₀ := by
        change e₀ (e_tn (Pi.single 0 1)) = v₀; rw [he_tn0, he₀_v₀]
      let X₁ := Projectivization.map e₁.symm.toLinearMap e₁.symm.injective '' X
      have hX₁_eq : X₁ = Projectivization.map e_tn.symm.toLinearMap e_tn.symm.injective '' X'₀ := by
        ext p; simp only [Set.mem_image]
        constructor
        · rintro ⟨q, hq, rfl⟩
          refine ⟨Projectivization.map e₀.symm.toLinearMap e₀.symm.injective q, ⟨q, hq, rfl⟩, ?_⟩
          induction q using Projectivization.ind with | h u hu =>
          simp [Projectivization.map_mk, e₁]
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          refine ⟨q, hq, ?_⟩
          induction q using Projectivization.ind with | h u hu =>
          simp [Projectivization.map_mk, e₁]
      have hX₁' : IsNormalizedSeveriAtOrigin K X₁ := hX₁_eq.symm ▸ hX₁
      have hf₁' : IsLocalImplicitFrame K X₁ f₁ := hX₁_eq.symm ▸ hf₁
      obtain ⟨h_aff, hh_aff_not, hshift⟩ := hpull_hII e₁ he₁_v₀ hX₁' f₁ hf₁'
      have hΔ_not : (jacW f₁).det ∉ affIdeal K X₁ := fun hm ↦ by
        have hv := MvPolynomial.mem_vanishingIdeal_iff.mp hm 0 (zero_mem_affChart hX₁')
        rw [aeval_eq_eval, eval_zero_jacW_det hf₁'] at hv; exact one_ne_zero hv
      have hmem_of_gen : ∀ Q : MvPolynomial (Fin 2 ⊕ Fin 3) K,
          (∀ uw ∈ affChart X₁, eval uw h_aff ≠ 0 → eval uw (jacW f₁).det ≠ 0 → eval uw Q = 0) →
          Q ∈ affIdeal K X₁ := fun Q hQ ↦ by
        have hprod : h_aff * (jacW f₁).det * Q ∈ affIdeal K X₁ :=
          MvPolynomial.mem_vanishingIdeal_iff.mpr fun uw huw ↦ by
            rw [aeval_eq_eval, eval_mul, eval_mul]
            by_cases hh : eval uw h_aff = 0
            · simp [hh]
            · by_cases hδ : eval uw (jacW f₁).det = 0
              · simp [hδ]
              · rw [hQ uw huw hh hδ, mul_zero]
        rcases (isPrime_affIdeal hX₁').mem_or_mem hprod with h12 | h3
        · exact False.elim (((isPrime_affIdeal hX₁').mem_or_mem h12).elim hh_aff_not hΔ_not)
        · exact h3
      let H := fun (ij : Fin 2 × Fin 2) (c : Fin 3) ↦ hessCram f₁ ij c
      have hD0_mem : H (0, 0) 0 * H (1, 1) 0 - H (0, 1) 0 ^ 2 ∈ affIdeal K X₁ :=
        hmem_of_gen _ fun uw huw hh hδ ↦ by
          obtain ⟨X_uw, f_uw, hX_uw, hf_uw, hrk_uw, hhess⟩ := hshift uw huw hh hδ
          have hd0 := hessDet2_eq_zero_of_sffQuadRank_eq_one hX_uw hf_uw (hrk_uw.trans h1) 0
          change eval 0 (pderiv 0 (pderiv 0 (quadJetW f_uw 0))) *
              eval 0 (pderiv 1 (pderiv 1 (quadJetW f_uw 0))) -
            eval 0 (pderiv 0 (pderiv 1 (quadJetW f_uw 0))) ^ 2 = 0 at hd0
          rw [hhess 0 0 0, hhess 1 1 0, hhess 0 1 0] at hd0
          have hinv6 : ((eval uw (jacW f₁).det)⁻¹ ^ 3) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (pow_ne_zero 3 (inv_ne_zero hδ))
          have hsc : ((eval uw (jacW f₁).det)⁻¹ ^ 3) ^ 2 *
              eval uw (H (0, 0) 0 * H (1, 1) 0 - H (0, 1) 0 ^ 2) = 0 := by
            simp only [map_sub, map_mul, map_pow]; linear_combination hd0
          exact (mul_eq_zero.mp hsc).resolve_left hinv6
      have hM_mem : ∀ (ij : Fin 2 × Fin 2) (c : Fin 3),
          H (0, 0) 0 * H ij c - H ij 0 * H (0, 0) c ∈ affIdeal K X₁ := fun ij c ↦
        hmem_of_gen _ fun uw huw hh hδ ↦ by
          obtain ⟨_, f_uw, _, _, hrk_uw, hhess⟩ := hshift uw huw hh hδ
          have hrk1_uw := hrk_uw.trans h1
          let Q₀ := quadJetW f_uw 0
          let Qc := quadJetW f_uw c
          have hprop_det : eval 0 (pderiv 0 (pderiv 0 Q₀)) * eval 0 (pderiv ij.1 (pderiv ij.2 Qc)) -
              eval 0 (pderiv ij.1 (pderiv ij.2 Q₀)) * eval 0 (pderiv 0 (pderiv 0 Qc)) = 0 := by
            by_cases hQ₀ : Q₀ = 0
            · simp [hQ₀]
            · let U_uw := Submodule.span K (Set.range (quadJetW f_uw))
              have : FiniteDimensional K ↥U_uw :=
                FiniteDimensional.span_of_finite K (Set.finite_range (quadJetW f_uw))
              have hQ₀_U : Q₀ ∈ U_uw := Submodule.subset_span ⟨0, rfl⟩
              have hspan : Submodule.span K {Q₀} = U_uw :=
                Submodule.eq_of_le_of_finrank_eq
                  (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hQ₀_U))
                  (by rw [finrank_span_singleton hQ₀]; exact hrk1_uw.symm)
              obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp
                (hspan.symm ▸ Submodule.subset_span ⟨c, rfl⟩ : Qc ∈ Submodule.span K {Q₀})
              rw [← hγ, MvPolynomial.smul_eq_C_mul]
              simp only [pderiv_mul, pderiv_C, zero_mul, zero_add, eval_mul, eval_C]
              ring
          dsimp only [Q₀, Qc] at hprop_det
          rw [hhess 0 0 0, hhess ij.1 ij.2 c, hhess ij.1 ij.2 0, hhess 0 0 c] at hprop_det
          have hinv6 : ((eval uw (jacW f₁).det)⁻¹ ^ 3) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (pow_ne_zero 3 (inv_ne_zero hδ))
          have hsc : ((eval uw (jacW f₁).det)⁻¹ ^ 3) ^ 2 *
              eval uw (H (0, 0) 0 * H ij c - H ij 0 * H (0, 0) c) = 0 := by
            simp only [map_sub, map_mul]; linear_combination hprop_det
          exact (mul_eq_zero.mp hsc).resolve_left hinv6
      exact false_of_quadJetW_sq_and_hess_rels hX₁' hf₁' hq0 hq1 hq2 hD0_mem hM_mem
    omega
  exact ⟨h_II, hh_II_notI, fun v hvC hv0 hvh e he_v hX' f hf ↦
    hr_eq3 ▸ (hgen v hvC hv0 hvh).2.2 e he_v hX' f hf⟩

end GenericRankThree

end PaperLib.AlgebraicGeometry.ProjectiveSpace
