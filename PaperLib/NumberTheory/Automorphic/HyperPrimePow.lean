module

public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Data.ZMod.Basic

import PaperLib.NumberTheory.Kloosterman.StationaryPhase
import PaperLib.NumberTheory.LanglandsTrace.DeligneHyperKloosterman
import TauCeti.Data.ZMod.PrincipalUnits
import TauCeti.Data.ZMod.Units

/-!
# Prime-Power Rank-$3$ Hyper-Kloosterman Sums and Stationary Phase

Prime-power evaluation, $p$-adic stationary-phase reduction, asymmetric divisibility vanishing,
cube-root coset counting across all primes (including $p = 2$ and $p = 3$), two-variable
$\mathbb{F}_p$ quadratic Gauss-sum factorization, and uniform archimedean bounds for the weighted
rank-$3$ hyper-Kloosterman sum
$H(a_1, a_2, a_3; c) = \sum_{u_1, u_2 \in (\mathbb{Z}/c\mathbb{Z})^\times}
\psi_c(a_1 u_1 + a_2 u_2 + a_3 (u_1 u_2)^{-1})$:
* **Weighted rank-$3$ hyper-Kloosterman sum and symmetries**: `AutomorphicForm.hyper3Gcd`,
  `AutomorphicForm.hyper3Sum`, coordinate transpositions `AutomorphicForm.hyper3Sum_swap12` and
  `AutomorphicForm.hyper3Sum_swap23`, and exact modulus-$4$ evaluation
  `AutomorphicForm.hyper3Sum_one_one_one_four`;
* **Prime-modulus bound and common-$p$ reduction**: `AutomorphicForm.norm_hyper3Sum_prime_le`
  (combining Deligne's rank-$3$ bound `AddChar.norm_hyperKloostermanSum_zmod_prime_le_deligne` on
  nondegenerate triples with Ramanujan factorization when $p \mid a_1 a_2 a_3$), common-$p$ scaling
  `AutomorphicForm.hyper3Sum_prime_mul_prime_pow`, and asymmetric vanishing
  `AutomorphicForm.hyper3Sum_prime_pow_eq_zero_of_dvd`;
* **Prime-power stationary-phase bound**: `AutomorphicForm.norm_hyper3Sum_prime_pow_le`, proving
  $\|H(a_1, a_2, a_3; p^m)\| \le c_p\,p^m \gcd(|a_1|, |a_2|, |a_3|, p^m)$ for all $m \ge 1$ with
  $c_p = 9$ for $p \le 3$ and $c_p = 3$ for $p \ge 5$, together with constant-sharpness witness
  `AutomorphicForm.not_norm_hyper3Sum_four_le_half`.

## Main declarations

- `AutomorphicForm.hyper3Gcd`, `AutomorphicForm.hyper3Gcd_def`
- `AutomorphicForm.hyper3Sum`, `AutomorphicForm.hyper3Sum_def`,
  `AutomorphicForm.hyper3Sum_swap12`, `AutomorphicForm.hyper3Sum_swap23`
- `AutomorphicForm.norm_hyper3Sum_prime_le`, `AutomorphicForm.hyper3Sum_prime_mul_prime_pow`,
  `AutomorphicForm.hyper3Sum_prime_pow_eq_zero_of_dvd`,
  `AutomorphicForm.norm_hyper3Sum_prime_pow_le`
- `AutomorphicForm.hyper3Sum_one_one_one_four`, `AutomorphicForm.not_norm_hyper3Sum_four_le_half`
-/

@[expose] public section

open Complex Finset

namespace AutomorphicForm

section HyperKloostermanPrimePow

/-- Four-term greatest common divisor $\gcd(|a_1|, |a_2|, |a_3|, c)$ governing prime-power rank-$3$
hyper-Kloosterman bounds. -/
def hyper3Gcd (a₁ a₂ a₃ : ℤ) (c : ℕ) : ℕ :=
  Nat.gcd (Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs) c

/-- Unfolding formula for `AutomorphicForm.hyper3Gcd`. -/
lemma hyper3Gcd_def (a₁ a₂ a₃ : ℤ) (c : ℕ) :
    hyper3Gcd a₁ a₂ a₃ c = Nat.gcd (Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs) c := rfl

/-- Weighted rank-$3$ hyper-Kloosterman sum
$H(a_1, a_2, a_3; c) = \sum_{u_1, u_2 \in (\mathbb{Z}/c\mathbb{Z})^\times}
\psi_c(a_1 u_1 + a_2 u_2 + a_3 (u_1 u_2)^{-1})$ for $c \ge 1$. -/
noncomputable def hyper3Sum (a₁ a₂ a₃ : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ u : (ZMod c)ˣ × (ZMod c)ˣ,
    ZMod.stdExpChar c
      ((a₁ : ZMod c) * (u.1 : ZMod c) + (a₂ : ZMod c) * (u.2 : ZMod c) +
        (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- Unfolding formula for `AutomorphicForm.hyper3Sum`. -/
lemma hyper3Sum_def (a₁ a₂ a₃ : ℤ) (c : ℕ) [NeZero c] :
    hyper3Sum a₁ a₂ a₃ c =
      ∑ u : (ZMod c)ˣ × (ZMod c)ˣ,
        ZMod.stdExpChar c
          ((a₁ : ZMod c) * (u.1 : ZMod c) + (a₂ : ZMod c) * (u.2 : ZMod c) +
            (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)) := rfl

private noncomputable def kl3Unit (c : ℕ) [NeZero c] (w₀ : (ZMod c)ˣ) : ℂ :=
  ∑ u : (ZMod c)ˣ × (ZMod c)ˣ,
    ZMod.stdExpChar c
      ((u.1 : ZMod c) + (u.2 : ZMod c) +
        ((w₀ * (u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- Symmetry of `AutomorphicForm.hyper3Sum` under swapping the first two coefficients. -/
theorem hyper3Sum_swap12 (a₁ a₂ a₃ : ℤ) (c : ℕ) [NeZero c] :
    hyper3Sum a₁ a₂ a₃ c = hyper3Sum a₂ a₁ a₃ c := by
  rw [hyper3Sum_def, hyper3Sum_def]
  refine Fintype.sum_equiv (Equiv.prodComm (ZMod c)ˣ (ZMod c)ˣ) _ _ fun u ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, mul_comm u.1 u.2]
  congr 1; ring

/-- Symmetry of `AutomorphicForm.hyper3Sum` under swapping the last two coefficients. -/
theorem hyper3Sum_swap23 (a₁ a₂ a₃ : ℤ) (c : ℕ) [NeZero c] :
    hyper3Sum a₁ a₂ a₃ c = hyper3Sum a₁ a₃ a₂ c := by
  rw [hyper3Sum_def, hyper3Sum_def]
  let e : (ZMod c)ˣ × (ZMod c)ˣ ≃ (ZMod c)ˣ × (ZMod c)ˣ :=
    { toFun := fun u ↦ (u.1, (u.1 * u.2)⁻¹)
      invFun := fun u ↦ (u.1, (u.1 * u.2)⁻¹)
      left_inv := fun ⟨u₁, u₂⟩ ↦ Prod.ext rfl (by simp)
      right_inv := fun ⟨u₁, u₂⟩ ↦ Prod.ext rfl (by simp) }
  refine Fintype.sum_equiv e _ _ fun ⟨u₁, u₂⟩ ↦ ?_
  have hinv : (u₁ * (u₁ * u₂)⁻¹)⁻¹ = u₂ := by simp
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hinv]; congr 1; ring

private lemma hyper3Sum_eq_kl3Unit_of_units {c : ℕ} [NeZero c] {a₁ a₂ a₃ : ℤ}
    (v₁ v₂ v₃ : (ZMod c)ˣ) (hv₁ : (v₁ : ZMod c) = a₁) (hv₂ : (v₂ : ZMod c) = a₂)
    (hv₃ : (v₃ : ZMod c) = a₃) :
    hyper3Sum a₁ a₂ a₃ c = kl3Unit c (v₁ * v₂ * v₃) := by
  rw [hyper3Sum_def]
  dsimp only [kl3Unit]
  let e : (ZMod c)ˣ × (ZMod c)ˣ ≃ (ZMod c)ˣ × (ZMod c)ˣ :=
    { toFun := fun u ↦ (v₁ * u.1, v₂ * u.2)
      invFun := fun u ↦ (v₁⁻¹ * u.1, v₂⁻¹ * u.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp) }
  refine Fintype.sum_equiv e _ _ fun ⟨u₁, u₂⟩ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  congr 1
  have h3 : (v₁ * v₂ * v₃) * ((v₁ * u₁) * (v₂ * u₂))⁻¹ = v₃ * (u₁ * u₂)⁻¹ := by
    have hm : (v₁ * u₁) * (v₂ * u₂) = (v₁ * v₂) * (u₁ * u₂) := by
      simp only [mul_assoc, mul_left_comm u₁ v₂ u₂]
    rw [hm, mul_inv_rev, mul_comm (u₁ * u₂)⁻¹, mul_comm (v₁ * v₂) v₃, mul_assoc v₃,
      mul_inv_cancel_left]
  rw [h3]; simp only [Units.val_mul, hv₁, hv₂, hv₃]

private lemma hyper3Sum_eq_kl3Unit_of_not_dvd {p m : ℕ} (hp : p.Prime) [NeZero (p ^ m)]
    {a₁ a₂ a₃ : ℤ} (ha₁ : ¬ (p : ℤ) ∣ a₁) (ha₂ : ¬ (p : ℤ) ∣ a₂) (ha₃ : ¬ (p : ℤ) ∣ a₃) :
    ∃ w₀ : (ZMod (p ^ m))ˣ, hyper3Sum a₁ a₂ a₃ (p ^ m) = kl3Unit (p ^ m) w₀ := by
  obtain ⟨v₁, hv₁⟩ := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp m ha₁
  obtain ⟨v₂, hv₂⟩ := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp m ha₂
  obtain ⟨v₃, hv₃⟩ := ZMod.isUnit_intCast_prime_pow_of_not_dvd hp m ha₃
  exact ⟨v₁ * v₂ * v₃, hyper3Sum_eq_kl3Unit_of_units v₁ v₂ v₃ hv₁ hv₂ hv₃⟩

private lemma norm_kloostermanSum_zero_right_prime_le (u : ℤ) {p : ℕ} (hp : p.Prime) :
    ‖Int.kloostermanSum u 0 p‖ ≤ (Nat.gcd u.natAbs p : ℝ) := by
  have hk := Int.kloostermanSum_zero_right_prime_pow_eq hp le_rfl u
  simp only [pow_one, Nat.sub_self, pow_zero, one_dvd, ite_true] at hk
  rw [hk]
  split_ifs with h1
  · rw [Nat.gcd_eq_right h1, ← Nat.cast_one, ← Nat.cast_sub hp.pos, Complex.norm_natCast]
    exact_mod_cast Nat.sub_le p 1
  · rw [norm_neg, norm_one]
    exact_mod_cast Nat.gcd_pos_of_pos_right u.natAbs hp.pos

private lemma norm_hyper3Sum_prime_le_of_dvd_right {p : ℕ} (hp : p.Prime) [NeZero p]
    {a₁ a₂ a₃ : ℤ} (ha₁ : ¬ (p : ℤ) ∣ a₁) (ha₃ : (p : ℤ) ∣ a₃) :
    ‖hyper3Sum a₁ a₂ a₃ p‖ ≤ 3 * (p : ℝ) := by
  have ha₃0 : (a₃ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a₃ p).mpr ha₃
  have hfac : hyper3Sum a₁ a₂ a₃ p = Int.kloostermanSum a₁ 0 p * Int.kloostermanSum a₂ 0 p := by
    rw [hyper3Sum_def, Fintype.sum_prod_type, Int.kloostermanSum_zero_right_eq_sum,
      Int.kloostermanSum_zero_right_eq_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [ha₃0, zero_mul, add_zero, ZMod.stdExpChar_add]
  rw [hfac, norm_mul]
  have h1 : ‖Int.kloostermanSum a₁ 0 p‖ ≤ 1 := by
    have hcop : Nat.gcd a₁.natAbs p = 1 :=
      (hp.coprime_iff_not_dvd.mpr fun h ↦ ha₁ (Int.natCast_dvd.mpr h)).symm
    simpa [hcop] using norm_kloostermanSum_zero_right_prime_le a₁ hp
  have h2 : ‖Int.kloostermanSum a₂ 0 p‖ ≤ (p : ℝ) :=
    (norm_kloostermanSum_zero_right_prime_le a₂ hp).trans
      (by exact_mod_cast Nat.le_of_dvd hp.pos (Nat.gcd_dvd_right _ _))
  nlinarith [norm_nonneg (Int.kloostermanSum a₁ 0 p), norm_nonneg (Int.kloostermanSum a₂ 0 p)]

/-- **Prime-modulus rank-$3$ hyper-Kloosterman bound**: for every prime $p$ and all
$a_1, a_2, a_3 \in \mathbb{Z}$,
$\|H(a_1, a_2, a_3; p)\| \le 3 p \gcd(|a_1|, |a_2|, |a_3|, p)$. -/
theorem norm_hyper3Sum_prime_le {p : ℕ} (hp : p.Prime) [NeZero p] (a₁ a₂ a₃ : ℤ) :
    ‖hyper3Sum a₁ a₂ a₃ p‖ ≤ 3 * (p : ℝ) * (hyper3Gcd a₁ a₂ a₃ p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hall : (p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂ ∧ (p : ℤ) ∣ a₃
  · rcases hall with ⟨h1, h2, h3⟩
    have hg : hyper3Gcd a₁ a₂ a₃ p = p := Nat.gcd_eq_right
      (Nat.dvd_gcd (Nat.dvd_gcd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2))
        (Int.natCast_dvd.mp h3))
    rw [hg]
    have htriv : ‖hyper3Sum a₁ a₂ a₃ p‖ ≤ ((p - 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) := by
      rw [hyper3Sum_def]
      refine (norm_sum_le _ _).trans ?_
      simp only [ZMod.norm_stdExpChar, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        ZMod.card_units, nsmul_eq_mul, mul_one, Nat.cast_mul, le_rfl]
    have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
    have hsub_nn : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul hle hle hsub_nn (Nat.cast_nonneg p)]
  · have hndvd : ¬ p ∣ Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs := fun hd ↦ hall
      ⟨Int.natCast_dvd.mpr (hd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))),
       Int.natCast_dvd.mpr (hd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))),
       Int.natCast_dvd.mpr (hd.trans (Nat.gcd_dvd_right _ _))⟩
    have hg : hyper3Gcd a₁ a₂ a₃ p = 1 := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    rw [hg, Nat.cast_one, mul_one]
    by_cases h1 : (p : ℤ) ∣ a₁
    · by_cases h2 : (p : ℤ) ∣ a₂
      · have h3 : ¬ (p : ℤ) ∣ a₃ := fun h3 ↦ hall ⟨h1, h2, h3⟩
        rw [hyper3Sum_swap23, hyper3Sum_swap12]
        exact norm_hyper3Sum_prime_le_of_dvd_right hp h3 h2
      · rw [hyper3Sum_swap12, hyper3Sum_swap23]
        exact norm_hyper3Sum_prime_le_of_dvd_right hp h2 h1
    · by_cases h2 : (p : ℤ) ∣ a₂
      · rw [hyper3Sum_swap23]
        exact norm_hyper3Sum_prime_le_of_dvd_right hp h1 h2
      · by_cases h3 : (p : ℤ) ∣ a₃
        · exact norm_hyper3Sum_prime_le_of_dvd_right hp h1 h3
        · let v₁ : (ZMod p)ˣ :=
            Units.mk0 (a₁ : ZMod p) ((ZMod.intCast_zmod_eq_zero_iff_dvd a₁ p).not.mpr h1)
          let v₂ : (ZMod p)ˣ :=
            Units.mk0 (a₂ : ZMod p) ((ZMod.intCast_zmod_eq_zero_iff_dvd a₂ p).not.mpr h2)
          let v₃ : (ZMod p)ˣ :=
            Units.mk0 (a₃ : ZMod p) ((ZMod.intCast_zmod_eq_zero_iff_dvd a₃ p).not.mpr h3)
          let w₀ : (ZMod p)ˣ := v₁ * v₂ * v₃
          rw [hyper3Sum_eq_kl3Unit_of_units v₁ v₂ v₃ rfl rfl rfl]
          have hkl : kl3Unit p w₀ =
              AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) 3 w₀ := by
            classical
            dsimp only [kl3Unit]
            rw [AddChar.hyperKloostermanSum_def]
            refine Finset.sum_bij (fun u _ ↦ ![u.1, u.2, w₀ * (u.1 * u.2)⁻¹])
              (fun u _ ↦ ?_) (fun u₁ _ u₂ _ heq ↦ ?_) (fun v hv ↦ ?_) (fun u _ ↦ ?_)
            · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_three]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.tail_cons, Matrix.head_cons]
              rw [mul_comm (u.1 * u.2), inv_mul_cancel_right]
            · exact Prod.ext (congrFun heq 0) (congrFun heq 1)
            · rw [Units.mem_hyperbolaFinset, Fin.prod_univ_three] at hv
              refine ⟨(v 0, v 1), Finset.mem_univ _, ?_⟩
              ext i; fin_cases i
              · rfl
              · rfl
              · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
                rw [← hv, mul_comm (v 0 * v 1) (v 2), mul_inv_cancel_right]
            · rw [Fin.sum_univ_three, ZMod.stdExpChar_eq_stdAddChar]
              rfl
          rw [hkl]
          have hdel := AddChar.norm_hyperKloostermanSum_zmod_prime_le_deligne p
            (by decide : 1 ≤ 3) w₀
          simpa [show ((3 : ℝ) - 1) / 2 = 1 by norm_num] using hdel

private lemma sum_comp_surjective_units {G H : Type*} [Group G] [Fintype G] [Group H]
    [Fintype H] {φ : G →* H} (hφ : Function.Surjective φ) (f : H → ℂ) :
    (∑ g : G, f (φ g)) = (Nat.card φ.ker : ℂ) * ∑ h : H, f h := by
  classical
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hφ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  obtain ⟨g₀, rfl⟩ := hφ h
  have hcard : #{g : G | φ g = φ g₀} = Nat.card φ.ker := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
    · rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp hg).2, inv_mul_cancel]
    · rintro ⟨k, hk⟩ _
      exact ⟨g₀ * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩, by simp⟩
  rw [hcard, nsmul_eq_mul]

/-- **Common-$p$ reduction**: $H(p a_1, p a_2, p a_3; p^m) = p^2\,H(a_1, a_2, a_3; p^{m - 1})$
for prime $p$ and $m \ge 2$. -/
theorem hyper3Sum_prime_mul_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    [NeZero (p ^ m)] [NeZero (p ^ (m - 1))] (a₁ a₂ a₃ : ℤ) :
    hyper3Sum ((p : ℤ) * a₁) ((p : ℤ) * a₂) ((p : ℤ) * a₃) (p ^ m) =
      ((p : ℂ) ^ 2) * hyper3Sum a₁ a₂ a₃ (p ^ (m - 1)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle : m - 1 ≤ m := Nat.sub_le m 1
  have hdvd : p ^ (m - 1) ∣ p ^ m := pow_dvd_pow p hle
  have hdq : p * p ^ (m - 1) = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  let g : (ZMod (p ^ (m - 1)))ˣ → (ZMod (p ^ (m - 1)))ˣ → ℂ := fun v₁ v₂ ↦
    ZMod.stdExpChar (p ^ (m - 1))
      ((a₁ : ZMod (p ^ (m - 1))) * (v₁ : ZMod (p ^ (m - 1))) +
        (a₂ : ZMod (p ^ (m - 1))) * (v₂ : ZMod (p ^ (m - 1))) +
        (a₃ : ZMod (p ^ (m - 1))) * (((v₁ * v₂)⁻¹ : (ZMod (p ^ (m - 1)))ˣ) : ZMod (p ^ (m - 1))))
  have hterm (u₁ u₂ : (ZMod (p ^ m))ˣ) :
      ZMod.stdExpChar (p ^ m)
          ((((p : ℤ) * a₁ : ℤ) : ZMod (p ^ m)) * (u₁ : ZMod (p ^ m)) +
            (((p : ℤ) * a₂ : ℤ) : ZMod (p ^ m)) * (u₂ : ZMod (p ^ m)) +
            (((p : ℤ) * a₃ : ℤ) : ZMod (p ^ m)) *
              (((u₁ * u₂)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) =
        g (ZMod.unitsMap hdvd u₁) (ZMod.unitsMap hdvd u₂) := by
    rw [show ((((p : ℤ) * a₁ : ℤ) : ZMod (p ^ m)) * (u₁ : ZMod (p ^ m)) +
          (((p : ℤ) * a₂ : ℤ) : ZMod (p ^ m)) * (u₂ : ZMod (p ^ m)) +
          (((p : ℤ) * a₃ : ℤ) : ZMod (p ^ m)) *
            (((u₁ * u₂)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) =
        (p : ZMod (p ^ m)) * ((a₁ : ZMod (p ^ m)) * (u₁ : ZMod (p ^ m)) +
          (a₂ : ZMod (p ^ m)) * (u₂ : ZMod (p ^ m)) +
          (a₃ : ZMod (p ^ m)) * (((u₁ * u₂)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) by
        push_cast; ring,
      ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd)]
    simp only [map_add, map_mul, map_intCast]
    dsimp only [g]
    have hinv : ZMod.castHom hdvd (ZMod (p ^ (m - 1)))
        (((u₁ * u₂)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) =
        (((ZMod.unitsMap hdvd u₁ * ZMod.unitsMap hdvd u₂)⁻¹ :
          (ZMod (p ^ (m - 1)))ˣ) : ZMod (p ^ (m - 1))) := by
      rw [← map_mul (ZMod.unitsMap hdvd), ← map_inv (ZMod.unitsMap hdvd)]; rfl
    rw [hinv]; rfl
  rw [hyper3Sum_def, hyper3Sum_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hterm]
  have hker : (Nat.card (ZMod.unitsMap hdvd).ker : ℂ) = (p : ℂ) := by
    rw [ZMod.card_ker_unitsMap_prime_pow_sub hp (by omega) hle,
      show m - (m - 1) = 1 by omega, pow_one]
  simp_rw [sum_comp_surjective_units (ZMod.unitsMap_surjective hdvd) (g _), hker, ← Finset.mul_sum]
  rw [sum_comp_surjective_units (ZMod.unitsMap_surjective hdvd) (fun v₁ ↦ ∑ v₂, g v₁ v₂), hker]
  ring

private def linShiftUnit {d q c : ℕ} (hd2 : c ∣ d ^ 2) (t : ZMod q) : (ZMod c)ˣ :=
  have hd0 : ((d ^ 2 : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff (d ^ 2) c).mpr hd2
  have hmul :
      (1 + (d : ZMod c) * (t.val : ZMod c)) * (1 - (d : ZMod c) * (t.val : ZMod c)) = 1 := by
    calc _ = 1 - ((d ^ 2 : ℕ) : ZMod c) * (t.val : ZMod c) ^ 2 := by push_cast; ring
      _ = 1 := by rw [hd0, zero_mul, sub_zero]
  ⟨1 + (d : ZMod c) * (t.val : ZMod c), 1 - (d : ZMod c) * (t.val : ZMod c),
    hmul, mul_comm (1 + (d : ZMod c) * (t.val : ZMod c)) _ ▸ hmul⟩

private lemma sum_stdExpChar_linShift {d q c : ℕ} [NeZero d] [NeZero q] [NeZero c]
    (hdq : d * q = c) (r : ZMod c) :
    (∑ t : ZMod q, ZMod.stdExpChar c (r * ((d : ZMod c) * (t.val : ZMod c)))) =
      if (r.cast : ZMod q) = 0 then (q : ℂ) else 0 := by
  have hdvd : q ∣ c := ⟨d, by rw [← hdq, mul_comm]⟩
  have hterm (t : ZMod q) :
      ZMod.stdExpChar c (r * ((d : ZMod c) * (t.val : ZMod c))) =
        ZMod.stdExpChar q ((r.cast : ZMod q) * t) := by
    rw [show r * ((d : ZMod c) * (t.val : ZMod c)) = (d : ZMod c) * (r * (t.val : ZMod c)) by ring,
      ZMod.stdExpChar_mul_of_mul_eq hdq, ← ZMod.castHom_apply (h := hdvd), map_mul, map_natCast,
      ZMod.natCast_zmod_val, ZMod.castHom_apply]
  simp_rw [hterm]
  exact ZMod.sum_stdExpChar_mul q (r.cast : ZMod q)

private lemma hyper3Sum_eq_sum_stationary {d q c : ℕ} [NeZero d] [NeZero q] [NeZero c]
    (hdq : d * q = c) (hd2 : c ∣ d ^ 2) (a₁ a₂ a₃ : ℤ) :
    hyper3Sum a₁ a₂ a₃ c =
      ∑ u : (ZMod c)ˣ × (ZMod c)ˣ,
        if (((a₁ : ZMod c) * (u.1 : ZMod c) -
              (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) = 0 ∧
            (((a₂ : ZMod c) * (u.2 : ZMod c) -
              (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) = 0 then
          ZMod.stdExpChar c
            ((a₁ : ZMod c) * (u.1 : ZMod c) + (a₂ : ZMod c) * (u.2 : ZMod c) +
              (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c))
        else 0 := by
  classical
  have hq0 : ((q : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne q))
  refine mul_left_cancel₀ hq0 ?_
  let f : (ZMod c)ˣ × (ZMod c)ˣ → ℂ := fun u ↦
    ZMod.stdExpChar c
      ((a₁ : ZMod c) * (u.1 : ZMod c) + (a₂ : ZMod c) * (u.2 : ZMod c) +
        (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c))
  have hshift (t₁ t₂ : ZMod q) :
      (∑ u : (ZMod c)ˣ × (ZMod c)ˣ,
        f (u.1 * linShiftUnit hd2 t₁, u.2 * linShiftUnit hd2 t₂)) = hyper3Sum a₁ a₂ a₃ c :=
    Fintype.sum_equiv
      ((Equiv.mulRight (linShiftUnit hd2 t₁)).prodCongr (Equiv.mulRight (linShiftUnit hd2 t₂)))
      _ _ fun _ ↦ rfl
  have hlhs : ((q : ℂ) ^ 2) * hyper3Sum a₁ a₂ a₃ c =
      ∑ u : (ZMod c)ˣ × (ZMod c)ˣ, ∑ t₁ : ZMod q, ∑ t₂ : ZMod q,
        f (u.1 * linShiftUnit hd2 t₁, u.2 * linShiftUnit hd2 t₂) := by
    conv_rhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; ext t₁; rw [Finset.sum_comm]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    ring
  rw [hlhs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hd0 : ((d ^ 2 : ℕ) : ZMod c) = 0 := (ZMod.natCast_eq_zero_iff (d ^ 2) c).mpr hd2
  have hexp (t₁ t₂ : ZMod q) :
      f (u.1 * linShiftUnit hd2 t₁, u.2 * linShiftUnit hd2 t₂) =
        f u *
          ZMod.stdExpChar c (((a₁ : ZMod c) * (u.1 : ZMod c) -
              (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)) *
            ((d : ZMod c) * (t₁.val : ZMod c))) *
          ZMod.stdExpChar c (((a₂ : ZMod c) * (u.2 : ZMod c) -
              (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)) *
            ((d : ZMod c) * (t₂.val : ZMod c))) := by
    dsimp only [f]
    have hv1 : ((u.1 * linShiftUnit hd2 t₁ : (ZMod c)ˣ) : ZMod c) =
        (u.1 : ZMod c) * (1 + (d : ZMod c) * (t₁.val : ZMod c)) := rfl
    have hv2 : ((u.2 * linShiftUnit hd2 t₂ : (ZMod c)ˣ) : ZMod c) =
        (u.2 : ZMod c) * (1 + (d : ZMod c) * (t₂.val : ZMod c)) := rfl
    have hinv : ((((u.1 * linShiftUnit hd2 t₁) * (u.2 * linShiftUnit hd2 t₂))⁻¹ :
          (ZMod c)ˣ) : ZMod c) =
        (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c) *
          (1 - (d : ZMod c) * (t₁.val : ZMod c) - (d : ZMod c) * (t₂.val : ZMod c)) := by
      have hmul : (u.1 * linShiftUnit hd2 t₁) * (u.2 * linShiftUnit hd2 t₂) =
          (u.1 * u.2) * (linShiftUnit hd2 t₁ * linShiftUnit hd2 t₂) := by
        simp only [mul_assoc, mul_left_comm (linShiftUnit hd2 t₁) u.2]
      have hli1 : (((linShiftUnit hd2 t₁)⁻¹ : (ZMod c)ˣ) : ZMod c) =
          1 - (d : ZMod c) * (t₁.val : ZMod c) := rfl
      have hli2 : (((linShiftUnit hd2 t₂)⁻¹ : (ZMod c)ˣ) : ZMod c) =
          1 - (d : ZMod c) * (t₂.val : ZMod c) := rfl
      rw [hmul, mul_inv (u.1 * u.2), mul_inv (linShiftUnit hd2 t₁),
        Units.val_mul, Units.val_mul, hli1, hli2]
      have hprod : (1 - (d : ZMod c) * (t₁.val : ZMod c)) *
          (1 - (d : ZMod c) * (t₂.val : ZMod c)) =
          1 - (d : ZMod c) * (t₁.val : ZMod c) - (d : ZMod c) * (t₂.val : ZMod c) +
            ((d ^ 2 : ℕ) : ZMod c) * ((t₁.val : ZMod c) * (t₂.val : ZMod c)) := by
        push_cast; ring
      rw [hprod, hd0, zero_mul, add_zero]
    rw [hv1, hv2, hinv, ← ZMod.stdExpChar_add, ← ZMod.stdExpChar_add]
    congr 1; ring
  let r₁ : ZMod c :=
    (a₁ : ZMod c) * (u.1 : ZMod c) - (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)
  let r₂ : ZMod c :=
    (a₂ : ZMod c) * (u.2 : ZMod c) - (a₃ : ZMod c) * (((u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)
  have hsum2 : (∑ t₁ : ZMod q, ∑ t₂ : ZMod q,
        f (u.1 * linShiftUnit hd2 t₁, u.2 * linShiftUnit hd2 t₂)) =
      f u * (∑ t₁ : ZMod q, ZMod.stdExpChar c (r₁ * ((d : ZMod c) * (t₁.val : ZMod c)))) *
        (∑ t₂ : ZMod q, ZMod.stdExpChar c (r₂ * ((d : ZMod c) * (t₂.val : ZMod c)))) := by
    simp_rw [hexp]
    change (∑ t₁ : ZMod q, ∑ t₂ : ZMod q,
      f u * ZMod.stdExpChar c (r₁ * ((d : ZMod c) * (t₁.val : ZMod c))) *
        ZMod.stdExpChar c (r₂ * ((d : ZMod c) * (t₂.val : ZMod c)))) = _
    simp_rw [← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum2, sum_stdExpChar_linShift hdq, sum_stdExpChar_linShift hdq]
  change f u * (if (r₁.cast : ZMod q) = 0 then (q : ℂ) else 0) *
      (if (r₂.cast : ZMod q) = 0 then (q : ℂ) else 0) =
    (q : ℂ) ^ 2 * if (r₁.cast : ZMod q) = 0 ∧ (r₂.cast : ZMod q) = 0 then f u else 0
  by_cases hc1 : (r₁.cast : ZMod q) = 0 <;> by_cases hc2 : (r₂.cast : ZMod q) = 0 <;>
    simp [hc1, hc2, sq, mul_assoc, mul_comm, mul_left_comm]

/-- **Asymmetric divisibility vanishing**: for prime $p$ and $m \ge 2$, if $p$ divides at least one
of $a_1, a_2, a_3$ without dividing all three, then $H(a_1, a_2, a_3; p^m) = 0$. -/
theorem hyper3Sum_prime_pow_eq_zero_of_dvd {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    [NeZero (p ^ m)] {a₁ a₂ a₃ : ℤ}
    (hnot_all : ¬ ((p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂ ∧ (p : ℤ) ∣ a₃))
    (hsome : (p : ℤ) ∣ a₁ ∨ (p : ℤ) ∣ a₂ ∨ (p : ℤ) ∣ a₃) :
    hyper3Sum a₁ a₂ a₃ (p ^ m) = 0 := by
  let r := m / 2
  let d := m - r
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  have hdq : p ^ d * p ^ r = p ^ m := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self m 2)]
  have hd2 : p ^ m ∣ (p ^ d) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  have hpr : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
  have hrm : p ^ r ∣ p ^ m := pow_dvd_pow p (Nat.div_le_self m 2)
  rw [hyper3Sum_eq_sum_stationary hdq hd2 a₁ a₂ a₃]
  refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ False.elim ?_
  have hp1 : ZMod.castHom hpm (ZMod p)
      ((a₁ : ZMod (p ^ m)) * (u.1 : ZMod (p ^ m)) -
        (a₃ : ZMod (p ^ m)) * (((u.1 * u.2)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) = 0 := by
    rw [← ZMod.castHom_comp hpr hrm, RingHom.comp_apply, ZMod.castHom_apply (h := hrm), h1,
      map_zero]
  have hp2 : ZMod.castHom hpm (ZMod p)
      ((a₂ : ZMod (p ^ m)) * (u.2 : ZMod (p ^ m)) -
        (a₃ : ZMod (p ^ m)) * (((u.1 * u.2)⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) = 0 := by
    rw [← ZMod.castHom_comp hpr hrm, RingHom.comp_apply, ZMod.castHom_apply (h := hrm), h2,
      map_zero]
  simp only [map_sub, map_mul, map_intCast] at hp1 hp2
  let z₁ := ZMod.unitsMap hpm u.1
  let z₂ := ZMod.unitsMap hpm u.2
  let z₃ := ZMod.unitsMap hpm (u.1 * u.2)⁻¹
  have heq1 : (a₁ : ZMod p) * (z₁ : ZMod p) = (a₃ : ZMod p) * (z₃ : ZMod p) := sub_eq_zero.mp hp1
  have heq2 : (a₂ : ZMod p) * (z₂ : ZMod p) = (a₃ : ZMod p) * (z₃ : ZMod p) := sub_eq_zero.mp hp2
  have : Fact p.Prime := ⟨hp⟩
  have hz1 : (z₁ : ZMod p) ≠ 0 := z₁.ne_zero
  have hz2 : (z₂ : ZMod p) ≠ 0 := z₂.ne_zero
  have hz3 : (z₃ : ZMod p) ≠ 0 := z₃.ne_zero
  have ha3_zero : (a₃ : ZMod p) = 0 := by
    rcases hsome with hd1 | hd2' | hd3
    · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a₁ p).mpr hd1, zero_mul] at heq1
      exact (mul_eq_zero.mp heq1.symm).resolve_right hz3
    · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd a₂ p).mpr hd2', zero_mul] at heq2
      exact (mul_eq_zero.mp heq2.symm).resolve_right hz3
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd a₃ p).mpr hd3
  rw [ha3_zero, zero_mul] at heq1 heq2
  exact hnot_all
    ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a₁ p).mp ((mul_eq_zero.mp heq1).resolve_right hz1),
     (ZMod.intCast_zmod_eq_zero_iff_dvd a₂ p).mp ((mul_eq_zero.mp heq2).resolve_right hz2),
     (ZMod.intCast_zmod_eq_zero_iff_dvd a₃ p).mp ha3_zero⟩

private lemma kl3Unit_eq_sum_stationary {d q c : ℕ} [NeZero d] [NeZero q] [NeZero c]
    (hdq : d * q = c) (hd2 : c ∣ d ^ 2) (hq : q ∣ c) (w₀ : (ZMod c)ˣ) :
    kl3Unit c w₀ =
      ∑ u ∈ Finset.univ.filter (fun u : (ZMod c)ˣ × (ZMod c)ˣ ↦
          (ZMod.unitsMap hq u.1) ^ 3 = ZMod.unitsMap hq w₀ ∧
            ZMod.unitsMap hq u.2 = ZMod.unitsMap hq u.1),
        ZMod.stdExpChar c
          ((u.1 : ZMod c) + (u.2 : ZMod c) + ((w₀ * (u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
  classical
  have hbridge : kl3Unit c w₀ = hyper3Sum 1 1 ((w₀ : ZMod c).val : ℤ) c := by
    dsimp only [kl3Unit]
    rw [hyper3Sum_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Int.cast_one, one_mul, one_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_mul]
  rw [hbridge, hyper3Sum_eq_sum_stationary hdq hd2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hw₀_cast : (((w₀ : ZMod c).val : ℤ) : ZMod c) = (w₀ : ZMod c) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  simp only [Int.cast_one, one_mul, hw₀_cast, ← Units.val_mul]
  let z₁ := ZMod.unitsMap hq u.1
  let z₂ := ZMod.unitsMap hq u.2
  let c₀ := ZMod.unitsMap hq w₀
  have hc1 : (((u.1 : ZMod c) - ((w₀ * (u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) = 0 ↔
      z₁ = c₀ * (z₁ * z₂)⁻¹ := by
    rw [← ZMod.castHom_apply (h := hq), map_sub]
    have hm1 : ZMod.castHom hq (ZMod q) (u.1 : ZMod c) = (z₁ : ZMod q) := rfl
    have hm2 : ZMod.castHom hq (ZMod q) ((w₀ * (u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c) =
        ((c₀ * (z₁ * z₂)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      change (ZMod.unitsMap hq (w₀ * (u.1 * u.2)⁻¹) : ZMod q) = _
      rw [map_mul, map_inv, map_mul]
    rw [hm1, hm2, sub_eq_zero, Units.ext_iff]
  have hc2 : (((u.2 : ZMod c) - ((w₀ * (u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c)).cast : ZMod q) = 0 ↔
      z₂ = c₀ * (z₁ * z₂)⁻¹ := by
    rw [← ZMod.castHom_apply (h := hq), map_sub]
    have hm1 : ZMod.castHom hq (ZMod q) (u.2 : ZMod c) = (z₂ : ZMod q) := rfl
    have hm2 : ZMod.castHom hq (ZMod q) ((w₀ * (u.1 * u.2)⁻¹ : (ZMod c)ˣ) : ZMod c) =
        ((c₀ * (z₁ * z₂)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      change (ZMod.unitsMap hq (w₀ * (u.1 * u.2)⁻¹) : ZMod q) = _
      rw [map_mul, map_inv, map_mul]
    rw [hm1, hm2, sub_eq_zero, Units.ext_iff]
  have hiff : (z₁ = c₀ * (z₁ * z₂)⁻¹ ∧ z₂ = c₀ * (z₁ * z₂)⁻¹) ↔ (z₁ ^ 3 = c₀ ∧ z₂ = z₁) := by
    refine ⟨fun ⟨e1, e2⟩ ↦ ?_, fun ⟨hcube, heq⟩ ↦ ?_⟩
    · have hz21 : z₂ = z₁ := e2.trans e1.symm
      refine ⟨?_, hz21⟩
      rw [hz21] at e1
      calc z₁ ^ 3 = z₁ * (z₁ * z₁) := by rw [pow_succ', sq]
        _ = c₀ := by nth_rw 1 [e1]; exact inv_mul_cancel_right c₀ (z₁ * z₁)
    · rw [heq]
      have he : z₁ = c₀ * (z₁ * z₁)⁻¹ := by
        rw [← hcube]
        calc z₁ = (z₁ * (z₁ * z₁)) * (z₁ * z₁)⁻¹ := (mul_inv_cancel_right z₁ (z₁ * z₁)).symm
          _ = z₁ ^ 3 * (z₁ * z₁)⁻¹ := by rw [← sq, ← pow_succ']
      exact ⟨he, he⟩
  exact if_congr ((hc1.and hc2).trans hiff) rfl rfl

private lemma card_cube_roots_field_le_three {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    #(Finset.univ.filter fun x : F ↦ x ^ 3 = 1) ≤ 3 := by
  let S := Finset.univ.filter fun x : F ↦ x ^ 3 = 1 ∧ x ≠ 1
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨_, hx₀_cube, hx₀_ne⟩ := Finset.mem_filter.mp hx₀
    have hx₀_quad : x₀ ^ 2 + x₀ + 1 = 0 := by
      have hfac : (x₀ - 1) * (x₀ ^ 2 + x₀ + 1) = 0 := by linear_combination hx₀_cube
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx₀_ne)
    have hsub : (Finset.univ.filter fun x : F ↦ x ^ 3 = 1) ⊆ {1, x₀, -x₀ - 1} := fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      by_cases hx1 : x = 1
      · simp [hx1]
      · have hquad : x ^ 2 + x + 1 = 0 := by
          have hfac : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination hx.2
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hx1)
        have hdiff : (x - x₀) * (x + x₀ + 1) = 0 := by linear_combination hquad - hx₀_quad
        rcases mul_eq_zero.mp hdiff with h_eq | h_neg
        · simp [sub_eq_zero.mp h_eq]
        · have hx_eq : x = -x₀ - 1 := by linear_combination h_neg
          simp [hx_eq]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp))))
  · have hsub : (Finset.univ.filter fun x : F ↦ x ^ 3 = 1) ⊆ {1} := fun x hx ↦ by
      rw [Finset.mem_singleton]
      by_contra hx1
      exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hx1⟩⟩
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma unitsMap_eq_one_of_cube_eq_one_three_pow :
    ∀ (r : ℕ) (v : (ZMod (3 ^ (r + 2)))ˣ),
      v ^ 3 = 1 → ZMod.unitsMap (pow_dvd_pow 3 (by omega : r + 1 ≤ r + 2)) v = 1
  | 0 => by decide
  | r + 1 => fun v hv ↦ by
    have : NeZero (3 ^ (r + 3)) := ⟨pow_ne_zero _ (by decide)⟩
    have : NeZero (3 ^ (r + 2)) := ⟨pow_ne_zero _ (by decide)⟩
    have : NeZero (3 ^ (r + 1)) := ⟨pow_ne_zero _ (by decide)⟩
    have h1 : 3 ^ (r + 2) ∣ 3 ^ (r + 3) := pow_dvd_pow 3 (by omega)
    have h0 : 3 ^ (r + 1) ∣ 3 ^ (r + 2) := pow_dvd_pow 3 (by omega)
    have h01 : 3 ^ (r + 1) ∣ 3 ^ (r + 3) := pow_dvd_pow 3 (by omega)
    have hv_red : (ZMod.unitsMap h1 v) ^ 3 = 1 := by rw [← map_pow, hv, map_one]
    have hih := unitsMap_eq_one_of_cube_eq_one_three_pow r (ZMod.unitsMap h1 v) hv_red
    have hv01 : ZMod.unitsMap h01 v = 1 := by
      have hc := DFunLike.congr_fun (ZMod.unitsMap_comp h0 h1) v
      rw [MonoidHom.comp_apply, hih] at hc; exact hc.symm
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective ((v : ZMod (3 ^ (r + 3))) - 1)
    have hz0 : (z : ZMod (3 ^ (r + 1))) = 0 := by
      rw [← ZMod.cast_intCast h01, hz, ← ZMod.castHom_apply (h := h01), map_sub, map_one]
      exact sub_eq_zero.mpr (congrArg Units.val hv01)
    obtain ⟨t, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z (3 ^ (r + 1))).mp hz0
    have hv_val : (v : ZMod (3 ^ (r + 3))) =
        1 + ((3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 3))) * (t : ZMod (3 ^ (r + 3))) := by
      have hz' : (v : ZMod (3 ^ (r + 3))) - 1 =
          ((3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 3))) * (t : ZMod (3 ^ (r + 3))) := by
        rw [← hz]; push_cast; rfl
      linear_combination hz'
    have hsq0 : ((3 * (3 ^ (r + 1)) ^ 2 : ℕ) : ZMod (3 ^ (r + 3))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (by
        rw [← pow_mul, show 3 * 3 ^ ((r + 1) * 2) = 3 ^ ((r + 1) * 2 + 1) by rw [pow_succ']]
        exact pow_dvd_pow 3 (by omega))
    have hcb0 : (((3 ^ (r + 1)) ^ 3 : ℕ) : ZMod (3 ^ (r + 3))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [← pow_mul]; exact pow_dvd_pow 3 (by omega))
    have hv3 : (v : ZMod (3 ^ (r + 3))) ^ 3 = 1 := by
      simpa using congrArg Units.val hv
    rw [hv_val] at hv3
    have hlin : ((3 ^ (r + 2) : ℕ) : ZMod (3 ^ (r + 3))) * (t : ZMod (3 ^ (r + 3))) = 0 := by
      have hexp : (1 + ((3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 3))) * (t : ZMod (3 ^ (r + 3)))) ^ 3 =
          1 + ((3 ^ (r + 2) : ℕ) : ZMod (3 ^ (r + 3))) * (t : ZMod (3 ^ (r + 3))) +
            ((3 * (3 ^ (r + 1)) ^ 2 : ℕ) : ZMod (3 ^ (r + 3))) * (t : ZMod (3 ^ (r + 3))) ^ 2 +
            (((3 ^ (r + 1)) ^ 3 : ℕ) : ZMod (3 ^ (r + 3))) * (t : ZMod (3 ^ (r + 3))) ^ 3 := by
        rw [show 3 ^ (r + 2) = 3 * 3 ^ (r + 1) by rw [pow_succ']]; push_cast; ring
      rw [hexp, hsq0, hcb0, zero_mul, zero_mul, add_zero, add_zero] at hv3
      linear_combination hv3
    have hdvd_t : (3 : ℤ) ∣ t := by
      have hdvd_prod : ((3 ^ (r + 3) : ℕ) : ℤ) ∣ ((3 ^ (r + 2) : ℕ) : ℤ) * t :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ (r + 3))).mp
          (by rw [Int.cast_mul, Int.cast_natCast]; exact hlin)
      rw [show ((3 ^ (r + 3) : ℕ) : ℤ) = ((3 ^ (r + 2) : ℕ) : ℤ) * 3 by
        rw [pow_succ]; push_cast; rfl] at hdvd_prod
      exact (mul_dvd_mul_iff_left (by positivity : ((3 ^ (r + 2) : ℕ) : ℤ) ≠ 0)).mp hdvd_prod
    obtain ⟨s, rfl⟩ := hdvd_t
    refine Units.ext ?_
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := h1), hv_val]
    have hmul3 : ((3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 3))) * (((3 * s : ℤ)) : ZMod (3 ^ (r + 3))) =
        ((3 ^ (r + 2) : ℕ) : ZMod (3 ^ (r + 3))) * (s : ZMod (3 ^ (r + 3))) := by
      rw [show 3 ^ (r + 2) = 3 ^ (r + 1) * 3 by rw [pow_succ]]; push_cast; ring
    rw [hmul3, map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    rfl

private lemma card_cube_roots_units_prime_pow_le_three {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    [NeZero (p ^ k)] (c₀ : (ZMod (p ^ k))ˣ) :
    #(Finset.univ.filter fun z : (ZMod (p ^ k))ˣ ↦ z ^ 3 = c₀) ≤ 3 := by
  classical
  set R := Finset.univ.filter fun z : (ZMod (p ^ k))ˣ ↦ z ^ 3 = c₀
  by_cases hne : R.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    have hz₀_cube : z₀ ^ 3 = c₀ := (Finset.mem_filter.mp hz₀).2
    have hbij : #R = #(Finset.univ.filter fun v : (ZMod (p ^ k))ˣ ↦ v ^ 3 = 1) := by
      refine Finset.card_bij (fun z _ ↦ z * z₀⁻¹) (fun z hz ↦ ?_)
        (fun _ _ _ _ h ↦ mul_right_cancel h) (fun v hv ↦ ?_)
      · rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [mul_pow, inv_pow, hz.2, ← hz₀_cube, mul_inv_cancel]
      · rw [Finset.mem_filter] at hv
        refine ⟨v * z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_right v z₀⟩
        rw [mul_pow, hv.2, one_mul, hz₀_cube]
    rw [hbij]
    rcases eq_or_ne p 3 with rfl | hp3
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · have hcard3 : Fintype.card (ZMod (3 ^ 1))ˣ ≤ 3 :=
          (Fintype.card_le_of_injective (fun u : (ZMod (3 ^ 1))ˣ ↦ (u : ZMod (3 ^ 1)))
            Units.val_injective).trans_eq (ZMod.card (3 ^ 1))
        exact (Finset.card_le_univ _).trans hcard3
      · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
        have : Fact (Nat.Prime 3) := ⟨by decide⟩
        have h1 : 3 ^ (r + 1) ∣ 3 ^ (r + 2) := pow_dvd_pow 3 (by omega)
        have hsub : (Finset.univ.filter fun v : (ZMod (3 ^ (r + 2)))ˣ ↦ v ^ 3 = 1) ⊆
            Finset.univ.filter (fun v : (ZMod (3 ^ (r + 2)))ˣ ↦ ZMod.unitsMap h1 v = 1) :=
          fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            unitsMap_eq_one_of_cube_eq_one_three_pow r v (Finset.mem_filter.mp hv).2⟩
        have hfib := ZMod.card_fiber_unitsMap_prime_pow_sub (p := 3) (by omega : 1 ≤ r + 1)
          (by omega : r + 1 ≤ r + 2) 1
        rw [show r + 2 - (r + 1) = 1 by omega, pow_one] at hfib
        exact (Finset.card_le_card hsub).trans_eq hfib
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hdvd : p ∣ p ^ (k' + 1) := dvd_pow_self p k'.succ_ne_zero
      have hcop3 : Nat.Coprime 3 p := (Nat.coprime_primes (by decide) hp).mpr hp3.symm
      have hinj : Set.InjOn (fun v : (ZMod (p ^ (k' + 1)))ˣ ↦ (ZMod.unitsMap hdvd v : ZMod p))
          ↑(Finset.univ.filter fun v : (ZMod (p ^ (k' + 1)))ˣ ↦ v ^ 3 = 1) := by
        intro v₁ hv₁ v₂ hv₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hv₁ hv₂
        have hu1 : ZMod.unitsMap hdvd (v₁ * v₂⁻¹) = 1 := by
          rw [map_mul, map_inv, Units.ext heq, mul_inv_cancel]
        have hu3 : (v₁ * v₂⁻¹) ^ 3 = 1 := by rw [mul_pow, inv_pow, hv₁.2, hv₂.2, inv_one, mul_one]
        have huniq := ZMod.existsUnique_pow_eq_of_unitsMap_eq_one hp hcop3 (map_one _) (h := hdvd)
        have heq1 : v₁ * v₂⁻¹ = 1 := huniq.unique ⟨hu1, hu3⟩ ⟨map_one _, one_pow 3⟩
        exact mul_inv_eq_one.mp heq1
      have himg : Finset.image (fun v : (ZMod (p ^ (k' + 1)))ˣ ↦ (ZMod.unitsMap hdvd v : ZMod p))
          (Finset.univ.filter fun v : (ZMod (p ^ (k' + 1)))ˣ ↦ v ^ 3 = 1) ⊆
          Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = 1) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hv.2, map_one, Units.val_one]
      calc #(Finset.univ.filter fun v : (ZMod (p ^ (k' + 1)))ˣ ↦ v ^ 3 = 1)
          = #(Finset.image (fun v : (ZMod (p ^ (k' + 1)))ˣ ↦ (ZMod.unitsMap hdvd v : ZMod p))
              (Finset.univ.filter fun v : (ZMod (p ^ (k' + 1)))ˣ ↦ v ^ 3 = 1)) :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ.filter fun x : ZMod p ↦ x ^ 3 = 1) := Finset.card_le_card himg
        _ ≤ 3 := card_cube_roots_field_le_three
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

private lemma norm_kl3Unit_prime_pow_le_trivial {p m : ℕ} (hp : p.Prime) (hm : 2 ≤ m)
    [NeZero (p ^ m)] (w₀ : (ZMod (p ^ m))ˣ) :
    ‖kl3Unit (p ^ m) w₀‖ ≤ 3 * ((p ^ (2 * (m - m / 2)) : ℕ) : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let r := m / 2
  let d := m - r
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ d) := ⟨pow_ne_zero d hp.ne_zero⟩
  have hdq : p ^ d * p ^ r = p ^ m := by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self m 2)]
  have hd2 : p ^ m ∣ (p ^ d) ^ 2 := by rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  have hq : p ^ r ∣ p ^ m := pow_dvd_pow p (Nat.div_le_self m 2)
  rw [kl3Unit_eq_sum_stationary hdq hd2 hq w₀]
  let R := Finset.univ.filter fun z : (ZMod (p ^ r))ˣ ↦ z ^ 3 = ZMod.unitsMap hq w₀
  let S := Finset.univ.filter fun u : (ZMod (p ^ m))ˣ × (ZMod (p ^ m))ˣ ↦
    (ZMod.unitsMap hq u.1) ^ 3 = ZMod.unitsMap hq w₀ ∧ ZMod.unitsMap hq u.2 = ZMod.unitsMap hq u.1
  have hcard_S : #S ≤ 3 * p ^ (2 * d) := by
    have hfib : #S = ∑ z ∈ R,
        #(Finset.univ.filter (fun u₁ : (ZMod (p ^ m))ˣ ↦ ZMod.unitsMap hq u₁ = z) ×ˢ
          Finset.univ.filter (fun u₂ : (ZMod (p ^ m))ˣ ↦ ZMod.unitsMap hq u₂ = z)) := by
      rw [Finset.card_eq_sum_card_fiberwise
        (f := fun u : (ZMod (p ^ m))ˣ × (ZMod (p ^ m))ˣ ↦ ZMod.unitsMap hq u.1) (t := R)]
      · refine Finset.sum_congr rfl fun z hz ↦ congrArg Finset.card (Finset.ext fun u ↦ ?_)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        have hz_cube : z ^ 3 = ZMod.unitsMap hq w₀ := (Finset.mem_filter.mp hz).2
        exact ⟨fun ⟨⟨_, h21⟩, h1⟩ ↦ ⟨h1, h21.trans h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ hz_cube, h2.trans h1.symm⟩, h1⟩⟩
      · intro u hu
        rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, hu.2.1⟩
    have hterm (z : (ZMod (p ^ r))ˣ) :
        #(Finset.univ.filter (fun u₁ : (ZMod (p ^ m))ˣ ↦ ZMod.unitsMap hq u₁ = z) ×ˢ
          Finset.univ.filter (fun u₂ : (ZMod (p ^ m))ˣ ↦ ZMod.unitsMap hq u₂ = z)) =
          p ^ (2 * d) := by
      rw [Finset.card_product,
        ZMod.card_fiber_unitsMap_prime_pow_sub (by omega : 1 ≤ r) (Nat.div_le_self m 2) z,
        ← pow_add, two_mul]
    rw [hfib]
    simp_rw [hterm]
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_cube_roots_units_prime_pow_le_three hp (by omega) _)
  refine (norm_sum_le _ _).trans ?_
  simp only [ZMod.norm_stdExpChar, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard_S

private lemma norm_quadGauss_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [NeZero p]
    {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ y : ZMod p, ZMod.stdExpChar p (a * y ^ 2)‖ ^ 2 = (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  have h2_inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  let G : ℂ := ∑ y : ZMod p, ZMod.stdExpChar p (a * y ^ 2)
  suffices hC : ((‖G‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) by exact_mod_cast hC
  have hnorm : ((‖G‖ ^ 2 : ℝ) : ℂ) = G * star G := by
    rw [Complex.ofReal_pow, RCLike.star_def, ← Complex.mul_conj']
  rw [hnorm]
  have hstar : star G = ∑ z : ZMod p, ZMod.stdExpChar p (-(a * z ^ 2)) := by
    dsimp only [G]; rw [star_sum]
    exact Finset.sum_congr rfl fun z _ ↦ ZMod.star_stdExpChar p (a * z ^ 2)
  dsimp only [G]
  rw [hstar, Finset.sum_mul_sum]
  have hcomb (y z : ZMod p) :
      ZMod.stdExpChar p (a * y ^ 2) * ZMod.stdExpChar p (-(a * z ^ 2)) =
        ZMod.stdExpChar p (a * ((y - z) * (y + z))) := by
    rw [← ZMod.stdExpChar_add]; congr 1; ring
  simp_rw [hcomb]
  rw [← Fintype.sum_prod_type']
  let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    { toFun := fun yz ↦ (yz.1 - yz.2, yz.1 + yz.2)
      invFun := fun uv ↦ (2⁻¹ * (uv.1 + uv.2), 2⁻¹ * (uv.2 - uv.1))
      left_inv := fun ⟨y, z⟩ ↦ Prod.ext (by linear_combination y * h2_inv)
        (by linear_combination z * h2_inv)
      right_inv := fun ⟨u, v⟩ ↦ Prod.ext (by linear_combination u * h2_inv)
        (by linear_combination v * h2_inv) }
  rw [Fintype.sum_equiv e _ (fun uv : ZMod p × ZMod p ↦ ZMod.stdExpChar p ((a * uv.1) * uv.2))
    (fun yz ↦ by dsimp only [e, Equiv.coe_fn_mk]; rw [mul_assoc])]
  rw [Fintype.sum_prod_type]
  simp_rw [ZMod.sum_stdExpChar_mul p, mul_eq_zero_iff_left ha]
  simp

private lemma norm_quadForm_zmod_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    [NeZero p] {b : ZMod p} (hb : b ≠ 0) :
    ‖∑ s : ZMod p, ∑ t : ZMod p, ZMod.stdExpChar p (b * (s ^ 2 + s * t + t ^ 2))‖ = (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := fun h0 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
  have h2_inv : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  have h3 : (3 : ZMod p) ≠ 0 := fun h0 ↦
    hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h0))
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h4_inv : (4 : ZMod p)⁻¹ * 4 = 1 := inv_mul_cancel₀ h4
  let a₁ : ZMod p := b * 4⁻¹
  let a₂ : ZMod p := 3 * b * 4⁻¹
  have ha₁ : a₁ ≠ 0 := mul_ne_zero hb (inv_ne_zero h4)
  have ha₂ : a₂ ≠ 0 := mul_ne_zero (mul_ne_zero h3 hb) (inv_ne_zero h4)
  have hfac : (∑ s : ZMod p, ∑ t : ZMod p, ZMod.stdExpChar p (b * (s ^ 2 + s * t + t ^ 2))) =
      (∑ y : ZMod p, ZMod.stdExpChar p (a₁ * y ^ 2)) *
        (∑ t : ZMod p, ZMod.stdExpChar p (a₂ * t ^ 2)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
    let e : ZMod p ≃ ZMod p :=
      { toFun := fun s ↦ 2 * s + t
        invFun := fun y ↦ 2⁻¹ * (y - t)
        left_inv := fun s ↦ by linear_combination (s : ZMod p) * h2_inv
        right_inv := fun y ↦ by linear_combination (y - t) * h2_inv }
    refine Fintype.sum_equiv e _ _ fun s ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk, a₁, a₂]
    rw [← ZMod.stdExpChar_add]
    congr 1
    linear_combination -b * (s ^ 2 + s * t + t ^ 2) * h4_inv
  rw [hfac, norm_mul]
  have hsq : (‖∑ y : ZMod p, ZMod.stdExpChar p (a₁ * y ^ 2)‖ *
        ‖∑ t : ZMod p, ZMod.stdExpChar p (a₂ * t ^ 2)‖) ^ 2 = (p : ℝ) ^ 2 := by
    rw [mul_pow, norm_quadGauss_sq hp hp2 ha₁, norm_quadGauss_sq hp hp2 ha₂, sq]
  exact (sq_eq_sq₀ (by positivity) (Nat.cast_nonneg p)).mp hsq

private def quadPrinUnit {p k : ℕ} (hk : 1 ≤ k) (x : ZMod (p ^ (k + 1))) :
    (ZMod (p ^ (2 * k + 1)))ˣ :=
  let M := p ^ (2 * k + 1)
  let P : ZMod M := ((p ^ k : ℕ) : ZMod M)
  let X : ZMod M := (x.val : ZMod M)
  have hp3 : ((p ^ (3 * k) : ℕ) : ZMod M) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))
  have hmul : (1 + P * X) * (1 - P * X + P ^ 2 * X ^ 2) = 1 := by
    calc (1 + P * X) * (1 - P * X + P ^ 2 * X ^ 2)
        = 1 + ((p ^ (3 * k) : ℕ) : ZMod M) * X ^ 3 := by
          dsimp only [P]; rw [show 3 * k = k * 3 by ring, pow_mul]; push_cast; ring
      _ = 1 := by rw [hp3, zero_mul, add_zero]
  ⟨1 + P * X, 1 - P * X + P ^ 2 * X ^ 2, hmul, mul_comm (1 + P * X) _ ▸ hmul⟩

private lemma cube_mul_inv_mul_eq {G : Type*} [CommGroup G] (w u₁ u₂ : G) :
    w ^ 3 * ((w * u₁) * (w * u₂))⁻¹ = w * (u₁⁻¹ * u₂⁻¹) := by
  have hm : (w * u₁) * (w * u₂) = (w * w) * (u₁ * u₂) := by
    simp only [mul_assoc, mul_left_comm u₁ w]
  rw [pow_succ w 2, sq w, hm, mul_inv (w * w), mul_inv u₁, mul_comm (w * w) w, mul_assoc w,
    mul_inv_cancel_left]

private lemma norm_kl3Unit_odd_prime_pow_le {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hk : 1 ≤ k) [NeZero (p ^ (2 * k + 1))] (c : (ZMod (p ^ (2 * k + 1)))ˣ) :
    ‖kl3Unit (p ^ (2 * k + 1)) c‖ ≤ 3 * ((p ^ (2 * k + 1) : ℕ) : ℝ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let M := p ^ (2 * k + 1)
  let q := p ^ k
  let d := p ^ (k + 1)
  have : NeZero q := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero d := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
  have : NeZero (p ^ (2 * k)) := ⟨pow_ne_zero (2 * k) hp.ne_zero⟩
  have hdq : d * q = M := by dsimp only [d, q, M]; rw [← pow_add]; congr 1; omega
  have hd2 : M ∣ d ^ 2 := by dsimp only [M, d]; rw [← pow_mul]; exact pow_dvd_pow p (by omega)
  have hq : q ∣ M := pow_dvd_pow p (by omega)
  rw [kl3Unit_eq_sum_stationary hdq hd2 hq c]
  let R := Finset.univ.filter fun z : (ZMod q)ˣ ↦ z ^ 3 = ZMod.unitsMap hq c
  let f : (ZMod M)ˣ × (ZMod M)ˣ → ℂ := fun u ↦
    ZMod.stdExpChar M ((u.1 : ZMod M) + (u.2 : ZMod M) + ((c * (u.1 * u.2)⁻¹ : (ZMod M)ˣ) : ZMod M))
  have hsplit :
      (∑ u ∈ Finset.univ.filter (fun u : (ZMod M)ˣ × (ZMod M)ˣ ↦
          (ZMod.unitsMap hq u.1) ^ 3 = ZMod.unitsMap hq c ∧
            ZMod.unitsMap hq u.2 = ZMod.unitsMap hq u.1), f u) =
      ∑ z ∈ R, ∑ u₁ ∈ Finset.univ.filter (fun u₁ : (ZMod M)ˣ ↦ ZMod.unitsMap hq u₁ = z),
        ∑ u₂ ∈ Finset.univ.filter (fun u₂ : (ZMod M)ˣ ↦ ZMod.unitsMap hq u₂ = z), f (u₁, u₂) := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun u : (ZMod M)ˣ × (ZMod M)ˣ ↦ ZMod.unitsMap hq u.1) (t := R)]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz_cube : z ^ 3 = ZMod.unitsMap hq c := (Finset.mem_filter.mp hz).2
      have hset : Finset.filter (fun u : (ZMod M)ˣ × (ZMod M)ˣ ↦ ZMod.unitsMap hq u.1 = z)
            (Finset.univ.filter fun u : (ZMod M)ˣ × (ZMod M)ˣ ↦
              (ZMod.unitsMap hq u.1) ^ 3 = ZMod.unitsMap hq c ∧
                ZMod.unitsMap hq u.2 = ZMod.unitsMap hq u.1) =
          Finset.univ.filter (fun u₁ : (ZMod M)ˣ ↦ ZMod.unitsMap hq u₁ = z) ×ˢ
            Finset.univ.filter (fun u₂ : (ZMod M)ˣ ↦ ZMod.unitsMap hq u₂ = z) := by
        ext ⟨u₁, u₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        exact ⟨fun ⟨⟨_, h21⟩, h1⟩ ↦ ⟨h1, h21.trans h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨⟨h1 ▸ hz_cube, h2.trans h1.symm⟩, h1⟩⟩
      rw [hset, Finset.sum_product]
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2.1⟩
  rw [hsplit]
  have hcoset : ∀ z ∈ R,
      ‖∑ u₁ ∈ Finset.univ.filter (fun u₁ : (ZMod M)ˣ ↦ ZMod.unitsMap hq u₁ = z),
        ∑ u₂ ∈ Finset.univ.filter (fun u₂ : (ZMod M)ˣ ↦ ZMod.unitsMap hq u₂ = z), f (u₁, u₂)‖ ≤
      ((p ^ (2 * k + 1) : ℕ) : ℝ) := by
    intro z hz
    have hz_cube : z ^ 3 = ZMod.unitsMap hq c := (Finset.mem_filter.mp hz).2
    obtain ⟨v₀, hv₀⟩ := ZMod.unitsMap_surjective hq z
    have herr : ZMod.unitsMap hq (c * (v₀ ^ 3)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hv₀, ← hz_cube, mul_inv_cancel]
    have hcop_ker : (Nat.card (ZMod.unitsMap hq).ker).Coprime 3 := by
      rw [ZMod.card_ker_unitsMap_prime_pow_sub hp hk (by omega : k ≤ 2 * k + 1)]
      exact ((Nat.coprime_primes hp (by decide)).mpr hp3).pow_left _
    obtain ⟨⟨u_ker, hu_ker⟩, hu_cube⟩ :=
      (Nat.Coprime.pow_left_bijective hcop_ker).surjective ⟨c * (v₀ ^ 3)⁻¹, herr⟩
    let w₀ : (ZMod M)ˣ := v₀ * u_ker
    have hw₀_map : ZMod.unitsMap hq w₀ = z := by
      dsimp only [w₀]; rw [map_mul, hv₀, MonoidHom.mem_ker.mp hu_ker, mul_one]
    have hw₀_cube : w₀ ^ 3 = c := by
      have hu3 : u_ker ^ 3 = c * (v₀ ^ 3)⁻¹ := congrArg Subtype.val hu_cube
      dsimp only [w₀]; rw [mul_pow, hu3, mul_comm c, mul_inv_cancel_left]
    let emb : ZMod d → (ZMod M)ˣ := fun x ↦ w₀ * quadPrinUnit hk x
    have hemb_mem (x : ZMod d) :
        emb x ∈ Finset.univ.filter (fun u : (ZMod M)ˣ ↦ ZMod.unitsMap hq u = z) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [emb]; rw [map_mul, hw₀_map]
      have h1 : ZMod.unitsMap hq (quadPrinUnit hk x) = 1 := Units.ext <| by
        rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := hq)]
        change ZMod.castHom hq (ZMod q)
          (1 + ((p ^ k : ℕ) : ZMod M) * (x.val : ZMod M)) = 1
        rw [map_add, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      rw [h1, mul_one]
    have hemb_inj : Function.Injective emb := fun x₁ x₂ heq ↦ by
      have hval := congrArg Units.val (mul_left_cancel heq)
      change (1 : ZMod M) + ((p ^ k : ℕ) : ZMod M) * (x₁.val : ZMod M) =
        1 + ((p ^ k : ℕ) : ZMod M) * (x₂.val : ZMod M) at hval
      have hnat : ((p ^ k * x₁.val : ℕ) : ZMod M) = ((p ^ k * x₂.val : ℕ) : ZMod M) := by
        rw [Nat.cast_mul, Nat.cast_mul]; linear_combination hval
      have hmod := (ZMod.natCast_eq_natCast_iff _ _ M).mp hnat
      rw [Nat.ModEq, show M = p ^ k * d by dsimp only [M, d]; rw [← pow_add]; congr 1; omega,
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt x₁.val_lt, Nat.mod_eq_of_lt x₂.val_lt] at hmod
      exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k) hmod)
    have hfib_eq : Finset.univ.filter (fun u : (ZMod M)ˣ ↦ ZMod.unitsMap hq u = z) =
        Finset.univ.image emb := by
      refine (Finset.eq_of_subset_of_card_le (fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨x, _, rfl⟩; exact hemb_mem x) ?_).symm
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, ZMod.card,
        ZMod.card_fiber_unitsMap_prime_pow_sub hk (by omega : k ≤ 2 * k + 1) z]
      have hexp_eq : 2 * k + 1 - k = k + 1 := by omega
      rw [hexp_eq]
    rw [hfib_eq, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    simp_rw [Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
    have hp3_0 : ((p ^ (3 * k) : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))
    have hp4_0 : ((p ^ (4 * k) : ℕ) : ZMod M) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p (by omega))
    have hdq_2k : p ^ (2 * k) * p = M := by dsimp only [M]; rw [← pow_succ]
    have hp_M : p ∣ M := dvd_pow_self p (by omega)
    have hp_d : p ∣ d := dvd_pow_self p (by omega)
    let π : ZMod d →+* ZMod p := ZMod.castHom hp_d (ZMod p)
    let b : ZMod p := (ZMod.unitsMap hp_M w₀ : ZMod p)
    have hb : b ≠ 0 := (ZMod.unitsMap hp_M w₀).ne_zero
    have hphase (x₁ x₂ : ZMod d) :
        f (emb x₁, emb x₂) =
          ZMod.stdExpChar M (3 * (w₀ : ZMod M)) *
            ZMod.stdExpChar p (b * ((π x₁) ^ 2 + (π x₁) * (π x₂) + (π x₂) ^ 2)) := by
      dsimp only [f, emb]
      have hinv : c * ((w₀ * quadPrinUnit hk x₁) * (w₀ * quadPrinUnit hk x₂))⁻¹ =
          w₀ * ((quadPrinUnit hk x₁)⁻¹ * (quadPrinUnit hk x₂)⁻¹) := by
        rw [← hw₀_cube]; exact cube_mul_inv_mul_eq w₀ _ _
      rw [hinv, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul]
      change ZMod.stdExpChar M
        ((w₀ : ZMod M) * (1 + ((p ^ k : ℕ) : ZMod M) * (x₁.val : ZMod M)) +
          (w₀ : ZMod M) * (1 + ((p ^ k : ℕ) : ZMod M) * (x₂.val : ZMod M)) +
          (w₀ : ZMod M) *
            ((1 - ((p ^ k : ℕ) : ZMod M) * (x₁.val : ZMod M) +
                ((p ^ k : ℕ) : ZMod M) ^ 2 * (x₁.val : ZMod M) ^ 2) *
              (1 - ((p ^ k : ℕ) : ZMod M) * (x₂.val : ZMod M) +
                ((p ^ k : ℕ) : ZMod M) ^ 2 * (x₂.val : ZMod M) ^ 2))) = _
      have halg :
          (w₀ : ZMod M) * (1 + ((p ^ k : ℕ) : ZMod M) * (x₁.val : ZMod M)) +
            (w₀ : ZMod M) * (1 + ((p ^ k : ℕ) : ZMod M) * (x₂.val : ZMod M)) +
            (w₀ : ZMod M) *
              ((1 - ((p ^ k : ℕ) : ZMod M) * (x₁.val : ZMod M) +
                  ((p ^ k : ℕ) : ZMod M) ^ 2 * (x₁.val : ZMod M) ^ 2) *
                (1 - ((p ^ k : ℕ) : ZMod M) * (x₂.val : ZMod M) +
                  ((p ^ k : ℕ) : ZMod M) ^ 2 * (x₂.val : ZMod M) ^ 2)) =
          3 * (w₀ : ZMod M) + ((p ^ (2 * k) : ℕ) : ZMod M) *
            ((w₀ : ZMod M) * ((x₁.val : ZMod M) ^ 2 +
              (x₁.val : ZMod M) * (x₂.val : ZMod M) + (x₂.val : ZMod M) ^ 2)) := by
        have h2k : ((p ^ k : ℕ) : ZMod M) ^ 2 = ((p ^ (2 * k) : ℕ) : ZMod M) := by
          push_cast; rw [← pow_mul, mul_comm k 2]
        have h3k : ((p ^ k : ℕ) : ZMod M) * ((p ^ (2 * k) : ℕ) : ZMod M) = 0 := by
          rw [← hp3_0]; push_cast; rw [← pow_add, show k + 2 * k = 3 * k by ring]
        have h4k : ((p ^ (2 * k) : ℕ) : ZMod M) * ((p ^ (2 * k) : ℕ) : ZMod M) = 0 := by
          rw [← hp4_0]; push_cast; rw [← pow_add, show 2 * k + 2 * k = 4 * k by ring]
        rw [h2k]
        linear_combination
          (w₀ : ZMod M) * (x₁.val : ZMod M) * (x₂.val : ZMod M) * h2k -
          (w₀ : ZMod M) * ((x₁.val : ZMod M) ^ 2 * (x₂.val : ZMod M) +
            (x₁.val : ZMod M) * (x₂.val : ZMod M) ^ 2) * h3k +
          (w₀ : ZMod M) * (x₁.val : ZMod M) ^ 2 * (x₂.val : ZMod M) ^ 2 * h4k
      rw [halg, ZMod.stdExpChar_add, ZMod.stdExpChar_mul_of_mul_eq hdq_2k,
        ← ZMod.castHom_apply (h := hp_M)]
      congr 2
      simp only [map_mul, map_add, map_pow, map_natCast]
      have hx1 : (x₁.val : ZMod p) = π x₁ := by
        dsimp only [π]; rw [← map_natCast π, ZMod.natCast_zmod_val]
      have hx2 : (x₂.val : ZMod p) = π x₂ := by
        dsimp only [π]; rw [← map_natCast π, ZMod.natCast_zmod_val]
      rw [hx1, hx2]; rfl
    simp_rw [hphase, ← Finset.mul_sum]
    have hsum_pi (g : ZMod p → ℂ) :
        (∑ x : ZMod d, g (π x)) = ((p ^ k : ℕ) : ℂ) * ∑ s : ZMod p, g s := by
      have hbij : (∑ x : ZMod d, g (π x)) =
          ∑ r ∈ Finset.range p, ∑ y ∈ Finset.range (p ^ k), g (r : ZMod p) := by
        rw [← Finset.sum_product']
        refine (Finset.sum_nbij (fun ry : ℕ × ℕ ↦ ((ry.1 + p * ry.2 : ℕ) : ZMod d))
          (fun _ _ ↦ Finset.mem_univ _) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
          (fun x _ ↦ ?_) (fun ry _ ↦ ?_)).symm
        · obtain ⟨h1, h1'⟩ := Finset.mem_product.mp hp₁
          obtain ⟨h2, h2'⟩ := Finset.mem_product.mp hp₂
          rw [Finset.mem_range] at h1 h1' h2 h2'
          have hlt1 : p₁.1 + p * p₁.2 < d := by dsimp only [d]; rw [pow_succ']; nlinarith
          have hlt2 : p₂.1 + p * p₂.2 < d := by dsimp only [d]; rw [pow_succ']; nlinarith
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          have hmod := congrArg (· % p) hv
          simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
          rw [hmod] at hv
          exact Prod.ext hmod (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel hv))
        · refine ⟨(x.val % p, x.val / p), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp.pos),
              Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr
                (by rw [mul_comm, ← pow_succ']; exact x.val_lt))⟩, ?_⟩
          dsimp only
          rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
        · dsimp only [π]
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      rw [hbij]
      simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum]; congr 1
      refine Finset.sum_nbij (fun r : ℕ ↦ (r : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
        (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
        (fun s _ ↦ ⟨s.val, Finset.mem_coe.mpr (Finset.mem_range.mpr s.val_lt),
          ZMod.natCast_zmod_val s⟩)
        (fun _ _ ↦ rfl)
      rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at hv
    have hinner (x₁ : ZMod d) :
        (∑ x₂ : ZMod d, ZMod.stdExpChar p (b * (π x₁ ^ 2 + π x₁ * π x₂ + π x₂ ^ 2))) =
          ((p ^ k : ℕ) : ℂ) *
            ∑ t : ZMod p, ZMod.stdExpChar p (b * (π x₁ ^ 2 + π x₁ * t + t ^ 2)) :=
      hsum_pi (fun t ↦ ZMod.stdExpChar p (b * (π x₁ ^ 2 + π x₁ * t + t ^ 2)))
    simp_rw [hinner, ← Finset.mul_sum]
    rw [hsum_pi (fun s ↦ ∑ t : ZMod p, ZMod.stdExpChar p (b * (s ^ 2 + s * t + t ^ 2))),
      norm_mul, ZMod.norm_stdExpChar, one_mul, norm_mul, norm_mul,
      Complex.norm_natCast, norm_quadForm_zmod_prime hp hp2 hp3 hb]
    have hpow :
        ((p ^ k : ℕ) : ℝ) * (((p ^ k : ℕ) : ℝ) * (p : ℝ)) = ((p ^ (2 * k + 1) : ℕ) : ℝ) := by
      norm_cast; rw [← mul_assoc, ← pow_add, ← two_mul, ← pow_succ]
    exact hpow.le
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hcoset).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_cube_roots_units_prime_pow_le_three hp hk _) (Nat.cast_nonneg _)

private lemma norm_hyper3Sum_prime_pow_le_aux {p : ℕ} (hp : p.Prime) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ [NeZero (p ^ m)] (a₁ a₂ a₃ : ℤ),
      ‖hyper3Sum a₁ a₂ a₃ (p ^ m)‖ ≤
        (if p ≤ 3 then 9 else 3) * ((p ^ m : ℕ) : ℝ) * (hyper3Gcd a₁ a₂ a₃ (p ^ m) : ℝ) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _ a₁ a₂ a₃
    have : NeZero p := ⟨hp.ne_zero⟩
    have hc : (3 : ℝ) ≤ (if p ≤ 3 then 9 else 3) := by split_ifs <;> norm_num
    have hb := norm_hyper3Sum_prime_le hp a₁ a₂ a₃
    simpa only [pow_one] using hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg p)) (Nat.cast_nonneg _))
  | succ m hm ih =>
    intro _ a₁ a₂ a₃
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    by_cases hall : (p : ℤ) ∣ a₁ ∧ (p : ℤ) ∣ a₂ ∧ (p : ℤ) ∣ a₃
    · rcases hall with ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩⟩
      have : NeZero (p ^ (m + 1 - 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hred := hyper3Sum_prime_mul_prime_pow hp (by omega : 2 ≤ m + 1) b₁ b₂ b₃
      simp only [Nat.add_sub_cancel] at hred
      rw [hred, norm_mul, norm_pow, Complex.norm_natCast]
      have hgcd_p : hyper3Gcd ((p : ℤ) * b₁) ((p : ℤ) * b₂) ((p : ℤ) * b₃) (p ^ (m + 1)) =
          p * hyper3Gcd b₁ b₂ b₃ (p ^ m) := by
        simp only [hyper3Gcd_def]
        have habs (x : ℤ) : ((p : ℤ) * x).natAbs = p * x.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [habs, habs, habs, pow_succ', ← Nat.gcd_mul_left, ← Nat.gcd_mul_left,
          ← Nat.gcd_mul_left]
      rw [hgcd_p]
      have hih := ih b₁ b₂ b₃
      calc (p : ℝ) ^ 2 * ‖hyper3Sum b₁ b₂ b₃ (p ^ m)‖
          ≤ (p : ℝ) ^ 2 * ((if p ≤ 3 then 9 else 3) * ((p ^ m : ℕ) : ℝ) *
              (hyper3Gcd b₁ b₂ b₃ (p ^ m) : ℝ)) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (if p ≤ 3 then 9 else 3) * ((p ^ (m + 1) : ℕ) : ℝ) *
              ((p * hyper3Gcd b₁ b₂ b₃ (p ^ m) : ℕ) : ℝ) := by
            rw [pow_succ']; push_cast; ring
    · have hndvd : ¬ p ∣ Nat.gcd (Nat.gcd a₁.natAbs a₂.natAbs) a₃.natAbs := fun hd ↦ hall
        ⟨Int.natCast_dvd.mpr (hd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))),
         Int.natCast_dvd.mpr (hd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))),
         Int.natCast_dvd.mpr (hd.trans (Nat.gcd_dvd_right _ _))⟩
      have hg1 : hyper3Gcd a₁ a₂ a₃ (p ^ (m + 1)) = 1 :=
        ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (m + 1))
      rw [hg1, Nat.cast_one, mul_one]
      by_cases hsome : (p : ℤ) ∣ a₁ ∨ (p : ℤ) ∣ a₂ ∨ (p : ℤ) ∣ a₃
      · rw [hyper3Sum_prime_pow_eq_zero_of_dvd hp (by omega : 2 ≤ m + 1) hall hsome, norm_zero]
        split_ifs <;> positivity
      · push Not at hsome
        obtain ⟨w₀, hw₀⟩ :=
          hyper3Sum_eq_kl3Unit_of_not_dvd (m := m + 1) hp hsome.1 hsome.2.1 hsome.2.2
        rw [hw₀]
        by_cases hp_le3 : p ≤ 3
        · rw [ite_eq_left hp_le3]
          refine (norm_kl3Unit_prime_pow_le_trivial hp (by omega : 2 ≤ m + 1) w₀).trans ?_
          have hexp : 2 * (m + 1 - (m + 1) / 2) ≤ (m + 1) + 1 := by omega
          have hpow_le : ((p ^ (2 * (m + 1 - (m + 1) / 2)) : ℕ) : ℝ) ≤
              ((p ^ ((m + 1) + 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right hp.pos hexp
          have hp3_r : (p : ℝ) ≤ 3 := by exact_mod_cast hp_le3
          calc 3 * ((p ^ (2 * (m + 1 - (m + 1) / 2)) : ℕ) : ℝ)
              ≤ 3 * ((p ^ ((m + 1) + 1) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hpow_le (by norm_num)
            _ = 3 * (p : ℝ) * ((p ^ (m + 1) : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
            _ ≤ 9 * ((p ^ (m + 1) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        · rw [ite_eq_right hp_le3]
          have hp2 : p ≠ 2 := by omega
          have hp3 : p ≠ 3 := by omega
          rcases Nat.even_or_odd' (m + 1) with ⟨k, hk_eq | hk_eq⟩
          · refine (norm_kl3Unit_prime_pow_le_trivial hp (by omega : 2 ≤ m + 1) w₀).trans ?_
            have hexp : 2 * (m + 1 - (m + 1) / 2) = m + 1 := by omega
            rw [hexp]
          · have hk1 : 1 ≤ k := by omega
            clear ih hm this
            obtain rfl : m = 2 * k := by omega
            exact norm_kl3Unit_odd_prime_pow_le hp hp2 hp3 hk1 w₀

/-- **Prime-power rank-$3$ hyper-Kloosterman bound**: for every prime $p$, $m \ge 1$, and
$a_1, a_2, a_3 \in \mathbb{Z}$,
$\|H(a_1, a_2, a_3; p^m)\| \le c_p\,p^m \gcd(|a_1|, |a_2|, |a_3|, p^m)$,
where $c_p = 9$ for $p \le 3$ and $c_p = 3$ for $p \ge 5$. -/
theorem norm_hyper3Sum_prime_pow_le {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m)
    [NeZero (p ^ m)] (a₁ a₂ a₃ : ℤ) :
    ‖hyper3Sum a₁ a₂ a₃ (p ^ m)‖ ≤
      (if p ≤ 3 then 9 else 3) * ((p ^ m : ℕ) : ℝ) * (hyper3Gcd a₁ a₂ a₃ (p ^ m) : ℝ) :=
  norm_hyper3Sum_prime_pow_le_aux hp hm a₁ a₂ a₃

/-- Exact evaluation $H(1, 1, 1; 4) = -4i$, witnessing exact modulus $\|H(1, 1, 1; 4)\| = 4$. -/
theorem hyper3Sum_one_one_one_four : hyper3Sum 1 1 1 4 = -4 * Complex.I := by
  rw [hyper3Sum_def]
  have huniv : (Finset.univ : Finset ((ZMod 4)ˣ × (ZMod 4)ˣ)) =
      {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by decide
  rw [huniv]
  have hterm : ∀ u ∈ ({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset ((ZMod 4)ˣ × (ZMod 4)ˣ)),
      ZMod.stdExpChar 4
        (((1 : ℤ) : ZMod 4) * (u.1 : ZMod 4) + ((1 : ℤ) : ZMod 4) * (u.2 : ZMod 4) +
          ((1 : ℤ) : ZMod 4) * (((u.1 * u.2)⁻¹ : (ZMod 4)ˣ) : ZMod 4)) =
      ZMod.stdExpChar 4 (-(1 : ZMod 4)) := by
    intro u hu
    congr 1
    revert u hu; decide
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    show #({(1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset ((ZMod 4)ˣ × (ZMod 4)ˣ)) = 4 by decide,
    ZMod.stdExpChar_neg, show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
    ZMod.stdExpChar_natCast, CircleMethod.stdExp_def]
  push_cast
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 / 4) = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I, nsmul_eq_mul]
  ring

/-- Non-tautology sharpness witness at $p^m = 4$: constant $1/2$ fails the bound
$\|H(1, 1, 1; 4)\| \le C \cdot 4 \cdot \gcd(1, 1, 1, 4)$. -/
theorem not_norm_hyper3Sum_four_le_half :
    ¬ (‖hyper3Sum 1 1 1 4‖ ≤ (1 / 2 : ℝ) * 4 * (hyper3Gcd 1 1 1 4 : ℝ)) := by
  rw [hyper3Sum_one_one_one_four, show hyper3Gcd 1 1 1 4 = 1 by decide]
  simp; norm_num

end HyperKloostermanPrimePow

end AutomorphicForm
