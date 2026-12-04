module

public import PaperLib.RingTheory.MvFormalGroup.FunctionalEquation.Congruence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.LaurentSeries

import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Sharpness Counterexample for Hazewinkel's Multivariate Functional Equation Lemma

This module constructs the equal-characteristic-`3` sharpness counterexample for Hazewinkel's
multivariate functional equation lemma over `K = (ZMod 3)⸨t⸩` and `R = (ZMod 3)⟦t⟧` with
uniformizer `π = t`, shift endomorphism `σ : t ↦ t^{10}`, `s₁ = t⁻¹`, `s_k = 0` (`k ≥ 2`),
`g(X) = X`, and `h(Y) = Y + t Y^2`, showing that `∃ u : Rˣ, σ π = u * π` cannot be omitted from
either the composition stability of functional-equation solutions
(`MvFormalGroup.sharpness_substComp_not_satisfiesFeq`) or the integrality of `L_g⁻¹ ∘ L_h`
(`MvFormalGroup.sharpness_inv_comp_not_mem`).

## Main declarations

- `MvFormalGroup.sharpnessR`, `MvFormalGroup.sharpnessPi`, `MvFormalGroup.sharpnessSigma`:
  the subring `𝔽₃⟦t⟧ ⊆ 𝔽₃⸨t⸩`, uniformizer `π = t`, and endomorphism `σ(t) = t^{10}` with
  `mapsTo_sharpnessSigma_sharpnessR` and `sharpnessSigma_congr_and_pi`.
- `MvFormalGroup.sharpness_substComp_not_satisfiesFeq`:
  `L_g ∘ h` fails `SatisfiesFeq 3 σ s R` at degree `18` (`coeff 18 = t^{-2} - t^{19} ∉ 𝔽₃⟦t⟧`).
- `MvFormalGroup.sharpness_inv_comp_not_mem`:
  `L_g⁻¹ ∘ L_h` fails integrality at degree `18`
  (`coeff 18 = -t^{-2} + t^5 - t^{26} + t^{89} ∉ 𝔽₃⟦t⟧`).
-/

public section

open MvPowerSeries

namespace MvFormalGroup

/-! ### Equal-characteristic sharpness counterexample (`p = q = 3`, `t ↦ t^{10}`) -/

section Sharpness

/-- The subring `𝔽₃⟦t⟧ ⊆ 𝔽₃⸨t⸩` of formal power series embedded in formal Laurent series. -/
noncomputable def sharpnessR : Subring (LaurentSeries (ZMod 3)) :=
  (HahnSeries.ofPowerSeries ℤ (ZMod 3)).range

theorem mem_sharpnessR_iff (x : LaurentSeries (ZMod 3)) :
    x ∈ sharpnessR ↔ ∃ f : PowerSeries (ZMod 3), HahnSeries.ofPowerSeries ℤ (ZMod 3) f = x :=
  Iff.rfl

/-- The uniformizer `π = t` in `𝔽₃⸨t⸩`. -/
noncomputable def sharpnessPi : LaurentSeries (ZMod 3) :=
  HahnSeries.single 1 1

@[simp] theorem coeff_sharpnessPi (k : ℤ) :
    sharpnessPi.coeff k = if k = 1 then 1 else 0 := by
  classical
  dsimp [sharpnessPi]
  convert HahnSeries.coeff_single

/-- `π = t` belongs to `sharpnessR = 𝔽₃⟦t⟧`. -/
theorem sharpnessPi_mem_sharpnessR : sharpnessPi ∈ sharpnessR :=
  ⟨PowerSeries.X, by simp [sharpnessPi]⟩

private def sharpnessMulTen : ℤ →+ ℤ where
  toFun k := 10 * k
  map_zero' := by simp
  map_add' a b := by ring

private lemma sharpnessMulTen_inj : Function.Injective sharpnessMulTen := fun a b h ↦ by
  dsimp [sharpnessMulTen] at h; omega

private lemma sharpnessMulTen_order : ∀ a b : ℤ, sharpnessMulTen a ≤ sharpnessMulTen b ↔ a ≤ b :=
  fun a b ↦ by dsimp [sharpnessMulTen]; omega

/-- The `3`-adic shift endomorphism `σ : 𝔽₃⸨t⸩ →+* 𝔽₃⸨t⸩` sending `∑ aₙ tⁿ ↦ ∑ aₙ t^{10 n}`
(continuous `𝔽₃`-algebra endomorphism `t ↦ t^{10}`), which preserves `R = 𝔽₃⟦t⟧` and satisfies
`σ(a) ≡ a³ (mod t R)` while `σ(t) = t^{10}` (not a unit multiple of `t`). -/
noncomputable def sharpnessSigma : LaurentSeries (ZMod 3) →+* LaurentSeries (ZMod 3) :=
  HahnSeries.embDomainRingHom sharpnessMulTen sharpnessMulTen_inj sharpnessMulTen_order

@[simp] theorem sharpnessSigma_coeff_eq (x : LaurentSeries (ZMod 3)) (k : ℤ) :
    (sharpnessSigma x).coeff k = if 10 ∣ k then x.coeff (k / 10) else 0 := by
  classical
  dsimp [sharpnessSigma]
  rw [HahnSeries.embDomainRingHom_apply]
  split_ifs with hk
  · rcases hk with ⟨m, rfl⟩
    rw [Int.mul_ediv_cancel_left _ (by decide)]
    exact HahnSeries.embDomain_coeff (x := x) (a := m)
  · rw [HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    exact hk ⟨m, hm.symm⟩

private lemma sharpnessSigma_single (n : ℤ) (c : ZMod 3) :
    sharpnessSigma (HahnSeries.single n c) = HahnSeries.single (10 * n) c := by
  ext k
  rw [sharpnessSigma_coeff_eq, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h1 : 10 ∣ k
  · rcases h1 with ⟨m, rfl⟩
    rw [ite_eq_left ⟨m, rfl⟩, Int.mul_ediv_cancel_left _ (by decide)]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hne : 10 * m ≠ 10 * n := by omega
      simp [hmn, hne]
  · rw [ite_eq_right h1]
    have hne : k ≠ 10 * n := fun hk ↦ h1 ⟨n, hk⟩
    simp [hne]

private lemma ofPowerSeries_coeff_neg {f : PowerSeries (ZMod 3)} {k : ℤ} (hk : k < 0) :
    (HahnSeries.ofPowerSeries ℤ (ZMod 3) f).coeff k = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  have hcast : (n : ℤ) = k := hn
  omega

/-- `sharpnessSigma` preserves `sharpnessR = 𝔽₃⟦t⟧`. -/
theorem mapsTo_sharpnessSigma_sharpnessR :
    Set.MapsTo sharpnessSigma sharpnessR sharpnessR := by
  rintro x ⟨f, rfl⟩
  refine ⟨MvPowerSeries.expand 10 (by decide) f, ?_⟩
  ext k
  rw [sharpnessSigma_coeff_eq]
  rcases lt_or_ge k 0 with hkneg | hk0
  · rw [ofPowerSeries_coeff_neg hkneg]
    split_ifs with h10
    · rcases h10 with ⟨m, rfl⟩
      rw [Int.mul_ediv_cancel_left _ (by decide), ofPowerSeries_coeff_neg (by omega)]
    · rfl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    rw [HahnSeries.ofPowerSeries_apply_coeff]
    have hL : (if 10 ∣ (n : ℤ) then (HahnSeries.ofPowerSeries ℤ (ZMod 3) f).coeff ((n : ℤ) / 10)
        else 0) = if 10 ∣ n then PowerSeries.coeff (n / 10) f else 0 := by
      by_cases hd : 10 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        have h10 : (10 : ℤ) ∣ ↑(10 * m) := ⟨m, by push_cast; rfl⟩
        rw [ite_eq_left h10, ite_eq_left ⟨m, rfl⟩,
          show (↑(10 * m) : ℤ) / 10 = (m : ℕ) by push_cast; omega,
          Nat.mul_div_cancel_left _ (by decide), HahnSeries.ofPowerSeries_apply_coeff]
      · have h10 : ¬ (10 : ℤ) ∣ (n : ℤ) := by omega
        rw [ite_eq_right h10, ite_eq_right hd]
    have hcoeff_exp : PowerSeries.coeff n (MvPowerSeries.expand 10 (by decide) f) =
        if 10 ∣ n then PowerSeries.coeff (n / 10) f else 0 := by
      change MvPowerSeries.coeff (Finsupp.single () n) (MvPowerSeries.expand 10 (by decide) f) = _
      by_cases hn : 10 ∣ n
      · obtain ⟨m, rfl⟩ := hn
        rw [ite_eq_left ⟨m, rfl⟩, Nat.mul_div_cancel_left _ (by decide), ← smul_eq_mul,
          ← Finsupp.smul_single, MvPowerSeries.coeff_expand_smul]; rfl
      · rw [ite_eq_right hn]
        exact MvPowerSeries.coeff_expand_of_not_dvd 10 (by decide) f (i := ()) (by simpa using hn)
    rw [hL, hcoeff_exp]

private lemma sharpness_pi_pow (m : ℕ) :
    sharpnessPi ^ m = HahnSeries.single (m : ℤ) (1 : ZMod 3) := by
  induction m with
  | zero => simp [HahnSeries.single_zero_one]
  | succ m ih =>
    rw [pow_succ, ih, show sharpnessPi = HahnSeries.single (1 : ℤ) (1 : ZMod 3) from rfl,
      HahnSeries.single_mul_single, one_mul, Nat.cast_succ]

private lemma sharpness_pi_ne_zero : sharpnessPi ≠ 0 := by
  intro h0
  have := congrArg (fun x : LaurentSeries (ZMod 3) ↦ x.coeff 1) h0
  simp [sharpnessPi] at this

private lemma sharpness_pi_inv_eq :
    sharpnessPi⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ZMod 3) := by
  apply mul_left_cancel₀ sharpness_pi_ne_zero
  rw [mul_inv_cancel₀ sharpness_pi_ne_zero]
  simp [sharpnessPi, HahnSeries.single_mul_single]

/-- `sharpnessSigma` satisfies `σ(a) - a ^ 3 ∈ t * R` for all `a ∈ R = 𝔽₃⟦t⟧`, while
`σ(t) = t ^ 10` (which is not `u * t` for any unit `u : Rˣ`). -/
theorem sharpnessSigma_congr_and_pi :
    (∀ a ∈ sharpnessR, ∃ b ∈ sharpnessR, sharpnessSigma a - a ^ 3 = sharpnessPi * b) ∧
      sharpnessSigma sharpnessPi = sharpnessPi ^ 10 ∧
      ¬ (∃ u : sharpnessRˣ,
          sharpnessSigma sharpnessPi = (u : LaurentSeries (ZMod 3)) * sharpnessPi) := by
  have hpi10 : sharpnessSigma sharpnessPi = sharpnessPi ^ 10 := by
    rw [sharpness_pi_pow 10, show sharpnessPi = HahnSeries.single (1 : ℤ) (1 : ZMod 3) from rfl,
      sharpnessSigma_single, mul_one]
    norm_num
  refine ⟨?_, hpi10, ?_⟩
  · rintro a ⟨f, rfl⟩
    have hdiff_R : sharpnessSigma (HahnSeries.ofPowerSeries ℤ (ZMod 3) f) -
        (HahnSeries.ofPowerSeries ℤ (ZMod 3) f) ^ 3 ∈ sharpnessR :=
      sub_mem (mapsTo_sharpnessSigma_sharpnessR ⟨f, rfl⟩)
        (Subring.pow_mem sharpnessR ⟨f, rfl⟩ 3)
    rcases hdiff_R with ⟨hdiff_ps, hdiff_eq⟩
    have hc0 : PowerSeries.constantCoeff hdiff_ps = 0 := by
      have h0 := congrArg (fun x : LaurentSeries (ZMod 3) ↦ x.coeff (0 : ℤ)) hdiff_eq
      rw [← Nat.cast_zero, HahnSeries.ofPowerSeries_apply_coeff] at h0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, h0, HahnSeries.coeff_sub,
        Nat.cast_zero, sharpnessSigma_coeff_eq, ite_eq_left (by decide : (10 : ℤ) ∣ 0),
        show (0 : ℤ) / 10 = 0 by norm_num]
      have hpow0 : ((HahnSeries.ofPowerSeries ℤ (ZMod 3) f) ^ 3).coeff (0 : ℤ) =
          (PowerSeries.coeff 0 f) ^ 3 := by
        rw [← map_pow, ← Nat.cast_zero, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_pow]
        simp [pow_three]
      rw [← Nat.cast_zero, HahnSeries.ofPowerSeries_apply_coeff, Nat.cast_zero, hpow0,
        ZMod.pow_card, sub_self]
    obtain ⟨q_ps, hq_ps⟩ := PowerSeries.X_dvd_iff.mpr hc0
    refine ⟨HahnSeries.ofPowerSeries ℤ (ZMod 3) q_ps, ⟨q_ps, rfl⟩, ?_⟩
    rw [← hdiff_eq, hq_ps, map_mul]
    simp [sharpnessPi]
  · intro ⟨u, hu⟩
    rw [hpi10] at hu
    have hmul : sharpnessPi ^ 9 = (u : LaurentSeries (ZMod 3)) := by
      have hpow : sharpnessPi * sharpnessPi ^ 9 = sharpnessPi * (u : LaurentSeries (ZMod 3)) := by
        calc sharpnessPi * sharpnessPi ^ 9 = sharpnessPi ^ 10 := by ring
          _ = (u : LaurentSeries (ZMod 3)) * sharpnessPi := hu
          _ = sharpnessPi * (u : LaurentSeries (ZMod 3)) := by ring
      exact mul_left_cancel₀ sharpness_pi_ne_zero hpow
    have huinv : ((u⁻¹ : sharpnessRˣ) : LaurentSeries (ZMod 3)) ∈ sharpnessR := (u⁻¹).val.2
    rcases huinv with ⟨g, hg⟩
    have h1 : (sharpnessPi ^ 9) * ((u⁻¹ : sharpnessRˣ) : LaurentSeries (ZMod 3)) = 1 := by
      rw [hmul]; exact_mod_cast Units.mul_inv u
    rw [← hg] at h1
    have hc0 := congrArg (fun x : LaurentSeries (ZMod 3) ↦ x.coeff 0) h1
    have hc_lhs : (sharpnessPi ^ 9 * HahnSeries.ofPowerSeries ℤ (ZMod 3) g).coeff 0 = 0 := by
      rw [sharpness_pi_pow 9, show (0 : ℤ) = (-9 : ℤ) + ((9 : ℕ) : ℤ) by norm_num,
        HahnSeries.coeff_single_mul_add]
      simpa using ofPowerSeries_coeff_neg (f := g) (by omega : (-9 : ℤ) < 0)
    rw [hc_lhs] at hc0
    simp at hc0

private lemma sharpness_add_pow_three {A : Type*} [CommRing A] (h3 : (3 : A) = 0) (a b : A) :
    (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
  have h : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by ring
  rw [h, h3, zero_mul, zero_mul, zero_mul, zero_mul, add_zero, add_zero]

private lemma sharpness_not_mem_of_coeff_neg {x : LaurentSeries (ZMod 3)} {k : ℤ}
    (hk : k < 0) (hx : x.coeff k ≠ 0) : x ∉ sharpnessR := by
  rintro ⟨f, rfl⟩
  exact hx (ofPowerSeries_coeff_neg hk)

private lemma sharpness_coeff_subst_eq {f : MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))}
    {h : Fin 1 → MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))}
    (hh₀ : ∀ a, constantCoeff (h a) = 0) (D : Fin 1 →₀ ℕ) :
    coeff D (subst h f) = ∑ d ∈ (Finsupp.finite_of_degree_le (σ := Fin 1) D.degree).toFinset,
      coeff d f * coeff D (d.prod fun a m ↦ h a ^ m) := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hh₀), finsum_eq_sum_of_support_subset _
    (s := (Finsupp.finite_of_degree_le (σ := Fin 1) D.degree).toFinset)]
  · simp [smul_eq_mul]
  · intro d hd
    simp only [Function.mem_support, ne_eq, SetLike.mem_coe, Set.Finite.mem_toFinset] at hd ⊢
    change d.degree ≤ D.degree
    by_contra hdeg
    have hlt : D.degree < d.degree := Nat.lt_of_not_le hdeg
    apply hd
    rw [coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le (degree_le_order_prod_pow hh₀ d)),
      smul_zero]

private lemma sharpness_feq_rec_s1 (s : ℕ → Matrix (Fin 1) (Fin 1) (LaurentSeries (ZMod 3)))
    (hs : ∀ k, s k 0 0 = if k = 1 then sharpnessPi⁻¹ else 0)
    (g : Fin 1 → MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) (n : ℕ) :
    coeff (Finsupp.single (0 : Fin 1) n) (feqSolution 3 sharpnessSigma s g 0) =
      coeff (Finsupp.single (0 : Fin 1) n) (g 0) +
        if 1 ≤ n ∧ 3 ∣ n then
          sharpnessPi⁻¹ * sharpnessSigma
            (coeff (Finsupp.single (0 : Fin 1) (n / 3)) (feqSolution 3 sharpnessSigma s g 0))
        else 0 := by
  classical
  have hrec := coeff_feqSolution_rec 3 (by decide) sharpnessSigma s g 0
    (Finsupp.single (0 : Fin 1) n)
  rw [hrec, Finsupp.degree_single]
  congr 1
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (∑ j : Fin 1, (if ∀ t : Fin 1, 3 ^ k ∣ (Finsupp.single (0 : Fin 1) n) t then
        s k 0 j * (sharpnessSigma ^ k)
          (coeff (multiIndexDiv (Finsupp.single (0 : Fin 1) n) (3 ^ k))
            (feqSolution 3 sharpnessSigma s g j)) else 0)) =
      if k = 1 ∧ 3 ∣ n then
        sharpnessPi⁻¹ * sharpnessSigma
          (coeff (Finsupp.single (0 : Fin 1) (n / 3)) (feqSolution 3 sharpnessSigma s g 0))
      else 0 := fun k _ ↦ by
    rw [Finset.sum_eq_single (0 : Fin 1) (fun j _ hj ↦ absurd (Subsingleton.elim j 0) hj)
      (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]
    by_cases hk1 : k = 1
    · subst hk1
      have hdiv_iff : (∀ t : Fin 1, 3 ^ 1 ∣ (Finsupp.single (0 : Fin 1) n) t) ↔ 3 ∣ n :=
        ⟨fun h ↦ by simpa using h 0, fun h t ↦ by fin_cases t; simpa using h⟩
      by_cases h3 : 3 ∣ n
      · have h3' : ∀ t : Fin 1, 3 ^ 1 ∣ (Finsupp.single (0 : Fin 1) n) t := hdiv_iff.mpr h3
        have hmd : multiIndexDiv (Finsupp.single (0 : Fin 1) n) (3 ^ 1) =
            Finsupp.single (0 : Fin 1) (n / 3) :=
          Finsupp.ext fun t ↦ by fin_cases t; simp [multiIndexDiv_apply]
        rw [ite_eq_left h3', ite_eq_left ⟨rfl, h3⟩, hs 1, pow_one, hmd]; simp
      · have h3' : ¬ ∀ t : Fin 1, 3 ^ 1 ∣ (Finsupp.single (0 : Fin 1) n) t :=
          fun hv ↦ h3 (hdiv_iff.mp hv)
        simp only [h3, ↓reduceIte, and_false, ite_eq_right h3']
    · simp only [hk1, false_and, ↓reduceIte]
      split_ifs
      · simp [hs k, hk1]
      · rfl
  refine (Finset.sum_congr rfl fun k hk ↦ by convert hterm k hk).trans ?_
  by_cases hn : 1 ≤ n
  · rw [Finset.sum_eq_single 1 (fun k _ hk1 ↦ ite_eq_right (by tauto))
      (fun h1 ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) h1)]
    simp [hn]
  · have hn0 : n = 0 := by omega
    subst hn0; simp

private lemma sharpness_feq_X_deg (s : ℕ → Matrix (Fin 1) (Fin 1) (LaurentSeries (ZMod 3)))
    (hs : ∀ k, s k 0 0 = if k = 1 then sharpnessPi⁻¹ else 0) (n : ℕ) (hn : n ≤ 18) :
    coeff (Finsupp.single (0 : Fin 1) n) (feqSolution 3 sharpnessSigma s (fun _ ↦ X 0) 0) =
      if n = 1 then 1
      else if n = 3 then sharpnessPi⁻¹
      else if n = 9 then sharpnessPi⁻¹ * sharpnessSigma sharpnessPi⁻¹
      else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [sharpness_feq_rec_s1 s hs (fun _ ↦ X 0) n]
    have hg : coeff (Finsupp.single (0 : Fin 1) n)
        (X 0 : MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) = if n = 1 then 1 else 0 := by
      rw [coeff_X]
      rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · have hne : Finsupp.single (0 : Fin 1) n ≠ Finsupp.single 0 1 := fun h ↦
          hn1 (by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h)
        simp [hn1, hne]
    rw [hg]
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num
    · rw [ite_eq_right hn1, zero_add]
      rcases eq_or_ne n 3 with rfl | hn3
      · have h1 := ih 1 (by omega) (by omega)
        norm_num at h1 ⊢; rw [h1]; simp
      · rw [ite_eq_right hn3]
        rcases eq_or_ne n 9 with rfl | hn9
        · have h3 := ih 3 (by omega) (by omega)
          norm_num at h3
          rw [ite_eq_left (by decide : 1 ≤ 9 ∧ 3 ∣ 9), ite_eq_right (by decide : 9 ≠ 1),
            ite_eq_left rfl, show (9 : ℕ) / 3 = 3 by decide, h3, map_inv₀]
        · rw [ite_eq_right hn9]
          split_ifs with hcond
          · have ihd := ih (n / 3) (Nat.div_lt_self hcond.1 (by decide)) (by omega)
            have hne1 : n / 3 ≠ 1 := by omega
            have hne3 : n / 3 ≠ 3 := by omega
            have hne9 : n / 3 ≠ 9 := by omega
            rw [ihd, ite_eq_right hne1, ite_eq_right hne3, ite_eq_right hne9, map_zero, mul_zero]
          · rfl

private lemma sharpness_feq_h_deg (s : ℕ → Matrix (Fin 1) (Fin 1) (LaurentSeries (ZMod 3)))
    (hs : ∀ k, s k 0 0 = if k = 1 then sharpnessPi⁻¹ else 0) (n : ℕ) (hn : n ≤ 18) :
    coeff (Finsupp.single (0 : Fin 1) n)
        (feqSolution 3 sharpnessSigma s (fun _ ↦ X 0 + C sharpnessPi * X 0 ^ 2) 0) =
      if n = 1 then 1
      else if n = 2 then sharpnessPi
      else if n = 3 then sharpnessPi⁻¹
      else if n = 6 then sharpnessPi ^ 9
      else if n = 9 then sharpnessPi⁻¹ * sharpnessSigma sharpnessPi⁻¹
      else if n = 18 then sharpnessPi ^ 89
      else 0 := by
  have hsig_pi : ∀ k : ℕ, sharpnessSigma (sharpnessPi ^ k) = sharpnessPi ^ (10 * k) := fun k ↦ by
    rw [map_pow, sharpnessSigma_congr_and_pi.2.1, ← pow_mul]
  have hpow_mul_inv : ∀ k : ℕ, 1 ≤ k → sharpnessPi⁻¹ * sharpnessPi ^ k = sharpnessPi ^ (k - 1) :=
    fun k hk ↦ by
      calc sharpnessPi⁻¹ * sharpnessPi ^ k
          = sharpnessPi⁻¹ * (sharpnessPi * sharpnessPi ^ (k - 1)) := by
            rw [← pow_succ', Nat.sub_add_cancel hk]
        _ = (sharpnessPi⁻¹ * sharpnessPi) * sharpnessPi ^ (k - 1) := by ring
        _ = sharpnessPi ^ (k - 1) := by rw [inv_mul_cancel₀ sharpness_pi_ne_zero, one_mul]
  have hh_coeff : ∀ m : ℕ, coeff (Finsupp.single (0 : Fin 1) m)
      (X 0 + C sharpnessPi * X 0 ^ 2 : MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) =
      if m = 1 then 1 else if m = 2 then sharpnessPi else 0 := fun m ↦ by
    rw [map_add, coeff_X, coeff_C_mul, show (X (0 : Fin 1) :
      MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 2 =
      monomial (Finsupp.single 0 2) 1 from by rw [X, monomial_pow, one_pow]; simp,
      coeff_monomial]
    rcases eq_or_ne m 1 with rfl | hm1
    · simp
    · have hm1' : Finsupp.single (0 : Fin 1) m ≠ Finsupp.single 0 1 := fun h ↦
        hm1 (by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h)
      rcases eq_or_ne m 2 with rfl | hm2
      · simp [hm1']
      · simp [hm1, hm2, hm1']
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [sharpness_feq_rec_s1 s hs (fun _ ↦ X 0 + C sharpnessPi * X 0 ^ 2) n, hh_coeff n]
    rcases eq_or_ne n 1 with rfl | hn1
    · norm_num
    · rw [ite_eq_right hn1]
      rcases eq_or_ne n 2 with rfl | hn2
      · norm_num
      · rw [ite_eq_right hn2, zero_add]
        rcases eq_or_ne n 3 with rfl | hn3
        · have h1 := ih 1 (by omega) (by omega); norm_num at h1 ⊢; rw [h1]; simp
        · rw [ite_eq_right hn3]
          rcases eq_or_ne n 6 with rfl | hn6
          · have h2 := ih 2 (by omega) (by omega)
            norm_num at h2 ⊢; rw [h2, sharpnessSigma_congr_and_pi.2.1]
            exact hpow_mul_inv 10 (by omega)
          · rw [ite_eq_right hn6]
            rcases eq_or_ne n 9 with rfl | hn9
            · have h3 := ih 3 (by omega) (by omega); norm_num at h3
              rw [ite_eq_left (by decide : 1 ≤ 9 ∧ 3 ∣ 9), ite_eq_right (by decide : 9 ≠ 1),
                ite_eq_right (by decide : 9 ≠ 2), ite_eq_left rfl,
                show (9 : ℕ) / 3 = 3 by decide, h3, map_inv₀]
            · rw [ite_eq_right hn9]
              rcases eq_or_ne n 18 with rfl | hn18
              · have h6 := ih 6 (by omega) (by omega)
                norm_num at h6 ⊢; rw [h6, hsig_pi 9]; exact hpow_mul_inv 90 (by omega)
              · rw [ite_eq_right hn18]
                split_ifs with hcond
                · have ihd := ih (n / 3) (Nat.div_lt_self hcond.1 (by decide)) (by omega)
                  have hne1 : n / 3 ≠ 1 := by omega
                  have hne2 : n / 3 ≠ 2 := by omega
                  have hne3 : n / 3 ≠ 3 := by omega
                  have hne6 : n / 3 ≠ 6 := by omega
                  have hne9 : n / 3 ≠ 9 := by omega
                  have hne18 : n / 3 ≠ 18 := by omega
                  rw [ihd, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3,
                    ite_eq_right hne6, ite_eq_right hne9, ite_eq_right hne18, map_zero, mul_zero]
                · rfl

private lemma laurent_three_eq_zero : (3 : LaurentSeries (ZMod 3)) = 0 := by
  have h1 : (3 : ZMod 3) = 0 := by decide
  rw [show (3 : LaurentSeries (ZMod 3)) = HahnSeries.C (3 : ZMod 3) from rfl, h1, map_zero]

private lemma mvps_three_eq_zero :
    (3 : MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) = 0 := by
  rw [show (3 : MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) = C (3 : LaurentSeries (ZMod 3))
    from rfl, laurent_three_eq_zero, map_zero]

/-- **Equal-characteristic sharpness counterexample** (`L_g ∘ h` fails `SatisfiesFeq`):
over `K = 𝔽₃⸨t⸩` and `R = 𝔽₃⟦t⟧` with `π = t`, `p = q = 3`, `s₁ = t⁻¹`, `s_k = 0` (`k ≥ 2`),
`σ(t) = t^{10}`, `g(X) = X`, and `h(Y) = Y + t Y^2`, the composite `L_g ∘ h` fails
`SatisfiesFeq 3 σ s R` at degree `18`, with `[Y^{18}]((L_g ∘ h)(Y) - t⁻¹ σ(L_g ∘ h)(Y^3)) =
t^{-2} - t^{19} ∉ 𝔽₃⟦t⟧`. -/
theorem sharpness_substComp_not_satisfiesFeq :
    let s : ℕ → Matrix (Fin 1) (Fin 1) (LaurentSeries (ZMod 3)) := fun k _ _ ↦
      if k = 1 then sharpnessPi⁻¹ else 0
    let g : Fin 1 → MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3)) := fun _ ↦ X 0
    let h : Fin 1 → MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3)) :=
      fun _ ↦ X 0 + C sharpnessPi * X 0 ^ 2
    ¬ SatisfiesFeq 3 sharpnessSigma s sharpnessR
        (substComp (feqSolution 3 sharpnessSigma s g) h) := by
  intro s g h hsat
  let L := feqSolution 3 sharpnessSigma s g
  let e18 : Fin 1 →₀ ℕ := Finsupp.single 0 18
  let e6 : Fin 1 →₀ ℕ := Finsupp.single 0 6
  have hmem := (satisfiesFeq_iff 3 sharpnessSigma s sharpnessR (substComp L h)).mp hsat 0 e18
  have hh₀ : ∀ a, constantCoeff (h a) = 0 := fun _ ↦ by simp [h]
  have hh3 : h 0 ^ 3 = X 0 ^ 3 + C (sharpnessPi ^ 3) * X 0 ^ 6 := by
    dsimp [h]; rw [sharpness_add_pow_three mvps_three_eq_zero, mul_pow, ← map_pow C, ← pow_mul]
  have hh9 : h 0 ^ 9 = X 0 ^ 9 + C (sharpnessPi ^ 9) * X 0 ^ 18 := by
    rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, hh3,
      sharpness_add_pow_three mvps_three_eq_zero, mul_pow, ← map_pow C, ← pow_mul, ← pow_mul,
      ← pow_mul]
  have hd_eq : ∀ d : Fin 1 →₀ ℕ, d = Finsupp.single 0 (d 0) := fun d ↦
    Finsupp.ext fun t ↦ by fin_cases t; simp
  have hs_spec : ∀ k, s k 0 0 = if k = 1 then sharpnessPi⁻¹ else 0 := fun _ ↦ rfl
  have hsingle_ne : ∀ a b : ℕ, a ≠ b → Finsupp.single (0 : Fin 1) a ≠ Finsupp.single 0 b :=
    fun a b hab he ↦ hab (by have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) he; simpa using this)
  have hLh_18 : coeff e18 (substComp L h 0) = sharpnessPi⁻¹ * sharpnessPi⁻¹ := by
    rw [substComp_apply, sharpness_coeff_subst_eq hh₀ e18]
    have he18_deg : e18.degree = 18 := Finsupp.degree_single 0 18
    have hterm : ∀ d ∈ (Finsupp.finite_of_degree_le (σ := Fin 1) e18.degree).toFinset,
        coeff d (L 0) * coeff e18 (d.prod fun a m ↦ h a ^ m) =
        if d = Finsupp.single 0 9 then sharpnessPi⁻¹ * sharpnessPi⁻¹ else 0 := fun d hd ↦ by
      simp only [Set.Finite.mem_toFinset] at hd
      change d.degree ≤ e18.degree at hd
      have hd18 : d 0 ≤ 18 := by
        have h' := hd; rw [hd_eq d, Finsupp.degree_single, he18_deg] at h'; exact h'
      have hL_val : coeff d (L 0) = coeff (Finsupp.single (0 : Fin 1) (d 0))
          (feqSolution 3 sharpnessSigma s (fun _ ↦ X 0) 0) := by
        rw [← hd_eq d]
      rw [hL_val, sharpness_feq_X_deg s hs_spec (d 0) hd18]
      by_cases h1 : d 0 = 1
      · have he1 : d = Finsupp.single 0 1 := by rw [hd_eq d, h1]
        rw [ite_eq_left h1, he1, Finsupp.prod_single_index (by simp), pow_one,
          ite_eq_right (hsingle_ne 1 9 (by decide))]
        have hp1 : coeff e18 (h 0) = 0 := by
          have hne1 : e18 ≠ Finsupp.single 0 1 := Ne.symm (hsingle_ne 1 18 (by decide))
          have hne2 : e18 ≠ Finsupp.single 0 2 := Ne.symm (hsingle_ne 2 18 (by decide))
          dsimp [h]
          rw [map_add, coeff_X, coeff_C_mul, show (X (0 : Fin 1) :
            MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 2 =
            monomial (Finsupp.single 0 2) 1 from by rw [X, monomial_pow, one_pow]; simp,
            coeff_monomial, ite_eq_right hne1, ite_eq_right hne2, mul_zero, add_zero]
        rw [hp1, mul_zero]
      · by_cases h3 : d 0 = 3
        · have he3 : d = Finsupp.single 0 3 := by rw [hd_eq d, h3]
          rw [ite_eq_right h1, ite_eq_left h3, he3, Finsupp.prod_single_index (by simp), hh3,
            ite_eq_right (hsingle_ne 3 9 (by decide))]
          have hne3 : e18 ≠ 3 • Finsupp.single 0 1 := by
            intro hc; apply hsingle_ne 3 18 (by decide)
            calc Finsupp.single (0 : Fin 1) 3 = 3 • Finsupp.single 0 1 := by simp
              _ = e18 := hc.symm
          have hne6 : e18 ≠ 6 • Finsupp.single 0 1 := by
            intro hc; apply hsingle_ne 6 18 (by decide)
            calc Finsupp.single (0 : Fin 1) 6 = 6 • Finsupp.single 0 1 := by simp
              _ = e18 := hc.symm
          have hX3 : coeff e18 ((X (0 : Fin 1) :
              MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 3) = 0 := by
            rw [X, monomial_pow, one_pow, coeff_monomial, ite_eq_right hne3]
          have hX6 : coeff e18 ((X (0 : Fin 1) :
              MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 6) = 0 := by
            rw [X, monomial_pow, one_pow, coeff_monomial, ite_eq_right hne6]
          rw [map_add, coeff_C_mul, hX3, hX6, mul_zero, add_zero, mul_zero]
        · by_cases h9 : d 0 = 9
          · have he9 : d = Finsupp.single 0 9 := by rw [hd_eq d, h9]
            rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left h9, he9,
              Finsupp.prod_single_index (by simp), hh9, map_add, coeff_C_mul, ite_eq_left rfl]
            have hne9 : e18 ≠ 9 • Finsupp.single 0 1 := by
              intro hc; apply hsingle_ne 9 18 (by decide)
              calc Finsupp.single (0 : Fin 1) 9 = 9 • Finsupp.single 0 1 := by simp
                _ = e18 := hc.symm
            have heq18 : e18 = 18 • Finsupp.single 0 1 := Finsupp.ext fun t ↦ by
              fin_cases t; simp [e18]
            have hX9 : coeff e18 ((X (0 : Fin 1) :
                MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 9) = 0 := by
              rw [X, monomial_pow, one_pow, coeff_monomial, ite_eq_right hne9]
            have hX18 : coeff e18 ((X (0 : Fin 1) :
                MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 18) = 1 := by
              rw [X, monomial_pow, one_pow, coeff_monomial]; simp [heq18]
            rw [hX9, hX18, mul_one, zero_add]
            have hsig_inv : sharpnessSigma sharpnessPi⁻¹ = (sharpnessPi ^ 10)⁻¹ := by
              rw [map_inv₀, sharpnessSigma_congr_and_pi.2.1]
            rw [hsig_inv]
            calc sharpnessPi⁻¹ * (sharpnessPi ^ 10)⁻¹ * sharpnessPi ^ 9
                = sharpnessPi⁻¹ * ((sharpnessPi ^ 10)⁻¹ * sharpnessPi ^ 9) := by ring
              _ = sharpnessPi⁻¹ * sharpnessPi⁻¹ := by
                congr 1
                calc (sharpnessPi ^ 10)⁻¹ * sharpnessPi ^ 9
                    = (sharpnessPi⁻¹ * (sharpnessPi ^ 9)⁻¹) * sharpnessPi ^ 9 := by
                      rw [show sharpnessPi ^ 10 = sharpnessPi ^ 9 * sharpnessPi by ring,
                        mul_inv_rev]
                  _ = sharpnessPi⁻¹ * ((sharpnessPi ^ 9)⁻¹ * sharpnessPi ^ 9) := by ring
                  _ = sharpnessPi⁻¹ := by
                    rw [inv_mul_cancel₀ (pow_ne_zero 9 sharpness_pi_ne_zero), mul_one]
          · have hne9 : d ≠ Finsupp.single 0 9 := fun he ↦ h9 (by
              have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) he; simpa using this)
            rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h9, zero_mul, ite_eq_right hne9]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (by simp [e18, he18_deg])]
  have hLh_6 : coeff e6 (substComp L h 0) = sharpnessPi ^ 2 := by
    rw [substComp_apply, sharpness_coeff_subst_eq hh₀ e6]
    have he6_deg : e6.degree = 6 := Finsupp.degree_single 0 6
    have hterm : ∀ d ∈ (Finsupp.finite_of_degree_le (σ := Fin 1) e6.degree).toFinset,
        coeff d (L 0) * coeff e6 (d.prod fun a m ↦ h a ^ m) =
        if d = Finsupp.single 0 3 then sharpnessPi ^ 2 else 0 := fun d hd ↦ by
      simp only [Set.Finite.mem_toFinset] at hd
      change d.degree ≤ e6.degree at hd
      have hd6 : d 0 ≤ 18 := by
        have h' := hd; rw [hd_eq d, Finsupp.degree_single, he6_deg] at h'; omega
      have hL_val : coeff d (L 0) = coeff (Finsupp.single (0 : Fin 1) (d 0))
          (feqSolution 3 sharpnessSigma s (fun _ ↦ X 0) 0) := by
        rw [← hd_eq d]
      rw [hL_val, sharpness_feq_X_deg s hs_spec (d 0) hd6]
      by_cases h1 : d 0 = 1
      · have he1 : d = Finsupp.single 0 1 := by rw [hd_eq d, h1]
        rw [ite_eq_left h1, he1, Finsupp.prod_single_index (by simp), pow_one,
          ite_eq_right (hsingle_ne 1 3 (by decide))]
        have hp1 : coeff e6 (h 0) = 0 := by
          have hne1 : e6 ≠ Finsupp.single 0 1 := Ne.symm (hsingle_ne 1 6 (by decide))
          have hne2 : e6 ≠ Finsupp.single 0 2 := Ne.symm (hsingle_ne 2 6 (by decide))
          dsimp [h]
          rw [map_add, coeff_X, coeff_C_mul, show (X (0 : Fin 1) :
            MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 2 =
            monomial (Finsupp.single 0 2) 1 from by rw [X, monomial_pow, one_pow]; simp,
            coeff_monomial, ite_eq_right hne1, ite_eq_right hne2, mul_zero, add_zero]
        rw [hp1, mul_zero]
      · by_cases h3 : d 0 = 3
        · have he3 : d = Finsupp.single 0 3 := by rw [hd_eq d, h3]
          rw [ite_eq_right h1, ite_eq_left h3, he3, Finsupp.prod_single_index (by simp), hh3,
            map_add, coeff_C_mul, ite_eq_left rfl]
          have hne3 : e6 ≠ 3 • Finsupp.single 0 1 := by
            intro hc; apply hsingle_ne 3 6 (by decide)
            calc Finsupp.single (0 : Fin 1) 3 = 3 • Finsupp.single 0 1 := by simp
              _ = e6 := hc.symm
          have heq6 : e6 = 6 • Finsupp.single 0 1 := Finsupp.ext fun t ↦ by
            fin_cases t; simp [e6]
          have hX3 : coeff e6 ((X (0 : Fin 1) :
              MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 3) = 0 := by
            rw [X, monomial_pow, one_pow, coeff_monomial, ite_eq_right hne3]
          have hX6 : coeff e6 ((X (0 : Fin 1) :
              MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 6) = 1 := by
            rw [X, monomial_pow, one_pow, coeff_monomial]; simp [heq6]
          rw [hX3, hX6, mul_one, zero_add]
          field_simp [sharpness_pi_ne_zero]
        · by_cases h9 : d 0 = 9
          · have he9 : d = Finsupp.single 0 9 := by rw [hd_eq d, h9]
            rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left h9, he9,
              Finsupp.prod_single_index (by simp), hh9, ite_eq_right (hsingle_ne 9 3 (by decide))]
            have hne9 : e6 ≠ 9 • Finsupp.single 0 1 := by
              intro hc; apply hsingle_ne 9 6 (by decide)
              calc Finsupp.single (0 : Fin 1) 9 = 9 • Finsupp.single 0 1 := by simp
                _ = e6 := hc.symm
            have hne18 : e6 ≠ 18 • Finsupp.single 0 1 := by
              intro hc; apply hsingle_ne 18 6 (by decide)
              calc Finsupp.single (0 : Fin 1) 18 = 18 • Finsupp.single 0 1 := by simp
                _ = e6 := hc.symm
            have hX9 : coeff e6 ((X (0 : Fin 1) :
                MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 9) = 0 := by
              rw [X, monomial_pow, one_pow, coeff_monomial, ite_eq_right hne9]
            have hX18 : coeff e6 ((X (0 : Fin 1) :
                MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 18) = 0 := by
              rw [X, monomial_pow, one_pow, coeff_monomial, ite_eq_right hne18]
            rw [map_add, coeff_C_mul, hX9, hX18, mul_zero, add_zero, mul_zero]
          · have hne3 : d ≠ Finsupp.single 0 3 := fun he ↦ h3 (by
              have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) he; simpa using this)
            rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h9, zero_mul, ite_eq_right hne3]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (by simp [e6, he6_deg])]
  have hfeq_18 : coeff e18 (feqOp 3 sharpnessSigma s (substComp L h) 0) = sharpnessPi ^ 19 := by
    rw [coeff_feqOp, show e18.degree = 18 from Finsupp.degree_single 0 18]
    have hterm : ∀ k ∈ Finset.Icc 1 18, (∑ j : Fin 1, s k 0 j * coeff e18
        (expand (3 ^ k) (pow_ne_zero k (by decide))
          (MvPowerSeries.map (sharpnessSigma ^ k) (substComp L h j)))) =
        if k = 1 then sharpnessPi ^ 19 else 0 := fun k hk ↦ by
      rw [Finset.sum_eq_single (0 : Fin 1) (fun j _ hj ↦ absurd (Subsingleton.elim j 0) hj)
        (fun h0 ↦ absurd (Finset.mem_univ 0) h0)]
      split_ifs with hk1
      · subst hk1
        have he18_eq : e18 = 3 ^ 1 • e6 := Finsupp.ext fun j ↦ by
          fin_cases j; simp [e18, e6]
        conv_lhs => rw [he18_eq, coeff_expand_smul, coeff_map, pow_one, hLh_6]
        rw [map_pow, sharpnessSigma_congr_and_pi.2.1]
        rw [show s 1 0 0 = sharpnessPi⁻¹ from by simp [s]]
        rw [← pow_mul, show (10 * 2 : ℕ) = 1 + 19 by decide, pow_add, pow_one,
          ← mul_assoc, inv_mul_cancel₀ sharpness_pi_ne_zero, one_mul]
      · simp [s, hk1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left]
    simp
  have hcoeff_18 : coeff e18 (substComp L h 0 - feqOp 3 sharpnessSigma s (substComp L h) 0) =
      sharpnessPi⁻¹ * sharpnessPi⁻¹ - sharpnessPi ^ 19 := by
    rw [map_sub, hLh_18, hfeq_18]
  rw [hcoeff_18] at hmem
  have hneg2 : (sharpnessPi⁻¹ * sharpnessPi⁻¹ - sharpnessPi ^ 19).coeff (-2) ≠ 0 := by
    rw [HahnSeries.coeff_sub, sharpness_pi_inv_eq, HahnSeries.single_mul_single,
      sharpness_pi_pow 19, HahnSeries.coeff_single, HahnSeries.coeff_single]
    simp
  exact sharpness_not_mem_of_coeff_neg (by omega : (-2 : ℤ) < 0) hneg2 hmem

private lemma coeff_single_cube_of_three_eq_zero
    (f : MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) (m : ℕ) :
    coeff (Finsupp.single 0 m) (f ^ 3) =
      if 3 ∣ m then (coeff (Finsupp.single 0 (m / 3)) f) ^ 3 else 0 := by
  have hc_eq : coeff (Finsupp.single 0 m) (f ^ 3) =
      coeff (Finsupp.single 0 m) ((trunc' (LaurentSeries (ZMod 3)) (Finsupp.single 0 m) f :
        MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ 3) := by
    have hgen : ∀ k : ℕ, ∀ e : Fin 1 →₀ ℕ, e ≤ Finsupp.single 0 m →
        coeff e (f ^ k) = coeff e ((trunc' (LaurentSeries (ZMod 3)) (Finsupp.single 0 m) f :
          MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) ^ k) := fun k ↦ by
      induction k with
      | zero => intro e _; simp
      | succ k ih =>
        intro e he
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun uv huv ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
        have hu : uv.1 ≤ Finsupp.single 0 m := (le_iff_exists_add.mpr ⟨uv.2, huv.symm⟩).trans he
        have hv : uv.2 ≤ Finsupp.single 0 m := (le_iff_exists_add'.mpr ⟨uv.1, huv.symm⟩).trans he
        rw [ih uv.1 hu, MvPolynomial.coeff_coe, coeff_trunc', ite_eq_left hv]
    exact hgen 3 (Finsupp.single 0 m) le_rfl
  rw [hc_eq, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  set P := trunc' (LaurentSeries (ZMod 3)) (Finsupp.single 0 m) f
  have hP : ∀ (Q : MvPolynomial (Fin 1) (LaurentSeries (ZMod 3))) (k : ℕ),
      (Q ^ 3).coeff (Finsupp.single 0 k) =
        if 3 ∣ k then (Q.coeff (Finsupp.single 0 (k / 3))) ^ 3 else 0 := by
    intro Q
    have h3L : (3 : LaurentSeries (ZMod 3)) = 0 := laurent_three_eq_zero
    have h3P : (3 : MvPolynomial (Fin 1) (LaurentSeries (ZMod 3))) = 0 := by
      rw [show (3 : MvPolynomial (Fin 1) (LaurentSeries (ZMod 3))) = MvPolynomial.C (3 :
        LaurentSeries (ZMod 3)) from rfl, h3L, map_zero]
    induction Q using MvPolynomial.induction_on with
    | C a =>
      intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [← MvPolynomial.C_pow, show (0 : ℕ) / 3 = 0 by decide,
          show Finsupp.single (0 : Fin 1) 0 = 0 from Finsupp.single_zero 0,
          MvPolynomial.coeff_C, MvPolynomial.coeff_C]
        simp [dvd_zero]
      · have hne0 : Finsupp.single (0 : Fin 1) k ≠ 0 := by
          intro h0; have := congrArg (fun x : Fin 1 →₀ ℕ ↦ x 0) h0; simp at this; omega
        have hne0' : (3 ∣ k) → Finsupp.single (0 : Fin 1) (k / 3) ≠ 0 := by
          intro hdiv h0; obtain ⟨q, rfl⟩ := hdiv
          have := congrArg (fun x : Fin 1 →₀ ℕ ↦ x 0) h0; simp at this; omega
        rw [← MvPolynomial.C_pow, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hne0)]
        split_ifs with hd
        · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm (hne0' hd))]
          simp
        · rfl
    | add Q R ihQ ihR =>
      intro k
      rw [sharpness_add_pow_three h3P]
      change (Q ^ 3).coeff (Finsupp.single 0 k) + (R ^ 3).coeff (Finsupp.single 0 k) = _
      rw [ihQ k, ihR k]
      change _ = if 3 ∣ k then
        (Q.coeff (Finsupp.single 0 (k / 3)) + R.coeff (Finsupp.single 0 (k / 3))) ^ 3 else 0
      rw [sharpness_add_pow_three h3L]
      split_ifs <;> simp
    | mul_X Q t ihQ =>
      have ht0 : t = 0 := Subsingleton.elim t 0
      subst ht0
      intro k
      rw [mul_pow, show (MvPolynomial.X (0 : Fin 1) :
          MvPolynomial (Fin 1) (LaurentSeries (ZMod 3))) ^ 3 =
          MvPolynomial.monomial (Finsupp.single 0 3) 1 from by
            rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow]; simp]
      by_cases hk3 : 3 ≤ k
      · have heq : Finsupp.single (0 : Fin 1) k = Finsupp.single 0 (k - 3) + Finsupp.single 0 3 :=
          Finsupp.ext fun j ↦ by fin_cases j; simp; omega
        rw [heq, MvPolynomial.coeff_mul_monomial, mul_one, ihQ (k - 3)]
        have hdiv3 : (3 ∣ k - 3) ↔ (3 ∣ k) := ⟨fun ⟨q, hq⟩ ↦ ⟨q + 1, by omega⟩,
          fun ⟨q, hq⟩ ↦ ⟨q - 1, by omega⟩⟩
        by_cases h3k : 3 ∣ k
        · have h3k' : 3 ∣ k - 3 := hdiv3.mpr h3k
          simp only [h3k, h3k', ↓reduceIte]
          have heq1 : Finsupp.single (0 : Fin 1) (k / 3) =
              Finsupp.single 0 (k / 3 - 1) + Finsupp.single 0 1 :=
            Finsupp.ext fun j ↦ by fin_cases j; simp; omega
          rw [show (k - 3) / 3 = k / 3 - 1 by omega, heq1, MvPolynomial.X,
            MvPolynomial.coeff_mul_monomial, mul_one]
        · have h3k' : ¬ (3 ∣ k - 3) := mt hdiv3.mp h3k
          simp only [h3k, h3k', ↓reduceIte]
      · have hnot3 : ¬ (3 ∣ k) ∨ k = 0 := by omega
        have hc0 : (Q ^ 3 * MvPolynomial.monomial (Finsupp.single 0 3) 1).coeff
            (Finsupp.single 0 k) = 0 := by
          rw [MvPolynomial.coeff_mul, Finset.sum_eq_zero]
          intro uv huv
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
          by_cases huv2 : uv.2 = Finsupp.single 0 3
          · exfalso
            have := congrArg (fun x : Fin 1 →₀ ℕ ↦ x 0) huv
            rw [huv2] at this; simp at this; omega
          · rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm huv2), mul_zero]
        rw [hc0]
        rcases hnot3 with hnd | rfl
        · simp [hnd]
        · have hc_q : (Q * MvPolynomial.X 0).coeff (0 : Fin 1 →₀ ℕ) = 0 := by
            rw [MvPolynomial.X, MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun uv huv ↦ ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
            have huv2 : uv.2 ≠ Finsupp.single 0 1 := fun he ↦ by
              have := congrArg (fun x : Fin 1 →₀ ℕ ↦ x 0) huv
              rw [he] at this; simp at this
            rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm huv2), mul_zero]
          simp [Finsupp.single_zero, hc_q]
  rw [hP P m]
  split_ifs with hd
  · congr 1
    change MvPowerSeries.coeff (Finsupp.single 0 (m / 3))
      (trunc' (LaurentSeries (ZMod 3)) (Finsupp.single 0 m) f :
        MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3))) = _
    rw [MvPolynomial.coeff_coe, coeff_trunc', ite_eq_left]
    intro t; simp [Subsingleton.elim t 0, Nat.div_le_self]
  · rfl

/-- **Equal-characteristic sharpness counterexample** (`L_g⁻¹ ∘ L_h` fails integrality):
with the same datum `(K, R, π, σ, s)` and `g(X) = X`, `h(Y) = Y + t Y^2`, the degree-`18`
coefficient of `(L_g⁻¹ ∘ L_h)(Y)` is `-t^{-2} + t^5 - t^{26} + t^{89} ∉ 𝔽₃⟦t⟧`. -/
theorem sharpness_inv_comp_not_mem :
    let s : ℕ → Matrix (Fin 1) (Fin 1) (LaurentSeries (ZMod 3)) := fun k _ _ ↦
      if k = 1 then sharpnessPi⁻¹ else 0
    let g : Fin 1 → MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3)) := fun _ ↦ X 0
    let h : Fin 1 → MvPowerSeries (Fin 1) (LaurentSeries (ZMod 3)) :=
      fun _ ↦ X 0 + C sharpnessPi * X 0 ^ 2
    ∃ i D, coeff D (substComp (formalCoordInv (feqSolution 3 sharpnessSigma s g))
      (feqSolution 3 sharpnessSigma s h) i) ∉ sharpnessR := by
  intro s g h
  let L := feqSolution 3 sharpnessSigma s g
  let Lh := feqSolution 3 sharpnessSigma s h
  let α := substComp (formalCoordInv L) Lh
  have hL₀ : ∀ i, constantCoeff (L i) = 0 := coeff_feqSolution_zero 3 sharpnessSigma s fun _ ↦
    constantCoeff_X _
  have hLh₀ : ∀ i, constantCoeff (Lh i) = 0 := coeff_feqSolution_zero 3 sharpnessSigma s fun _ ↦ by
    simp [h]
  have hJ_L : originJacobian L = 1 := by
    rw [originJacobian_feqSolution 3 (by decide) sharpnessSigma s g]
    ext i j; fin_cases i; fin_cases j; simp [g]
  have hdetL : IsUnit (originJacobian L).det := by rw [hJ_L, Matrix.det_one]; exact isUnit_one
  have hinv₀ : ∀ i, constantCoeff (formalCoordInv L i) = 0 :=
    constantCoeff_formalCoordInv hL₀ hdetL
  have hα₀ : ∀ i, constantCoeff (α i) = 0 := fun i ↦ by
    rw [constantCoeff_substComp _ hLh₀, hinv₀]
  have hLα : substComp L α = Lh := by
    rw [← substComp_assoc L hinv₀ hLh₀, substComp_formalCoordInv_right hL₀ hdetL, X_substComp hLh₀]
  have hd_eq : ∀ d : Fin 1 →₀ ℕ, d = Finsupp.single 0 (d 0) := fun d ↦
    Finsupp.ext fun t ↦ by fin_cases t; simp
  have hs_spec : ∀ k, s k 0 0 = if k = 1 then sharpnessPi⁻¹ else 0 := fun _ ↦ rfl
  have hsingle_ne : ∀ a b : ℕ, a ≠ b → Finsupp.single (0 : Fin 1) a ≠ Finsupp.single 0 b :=
    fun a b hab he ↦ hab (by have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) he; simpa using this)
  have hLα_deg : ∀ m : ℕ, m ≤ 18 → coeff (Finsupp.single 0 m) (Lh 0) =
      coeff (Finsupp.single 0 m) (α 0) +
      (if 3 ∣ m then sharpnessPi⁻¹ * (coeff (Finsupp.single 0 (m / 3)) (α 0)) ^ 3 else 0) +
      (if 9 ∣ m then (sharpnessPi⁻¹ * sharpnessSigma sharpnessPi⁻¹) *
        (coeff (Finsupp.single 0 (m / 9)) (α 0)) ^ 9 else 0) := by
    intro m hm
    rw [← hLα, substComp_apply, sharpness_coeff_subst_eq hα₀ (Finsupp.single 0 m)]
    have hdeg_m : (Finsupp.single (0 : Fin 1) m).degree = m := Finsupp.degree_single 0 m
    have hterm : ∀ d ∈ (Finsupp.finite_of_degree_le (σ := Fin 1)
          (Finsupp.single (0 : Fin 1) m).degree).toFinset,
        coeff d (L 0) * coeff (Finsupp.single 0 m) (d.prod fun a k ↦ α a ^ k) =
        (if d = Finsupp.single 0 1 then coeff (Finsupp.single 0 m) (α 0) else 0) +
        (if d = Finsupp.single 0 3 then
          sharpnessPi⁻¹ * coeff (Finsupp.single 0 m) (α 0 ^ 3) else 0) +
        (if d = Finsupp.single 0 9 then
          (sharpnessPi⁻¹ * sharpnessSigma sharpnessPi⁻¹) *
            coeff (Finsupp.single 0 m) (α 0 ^ 9) else 0) := fun d hd ↦ by
      simp only [Set.Finite.mem_toFinset] at hd
      change d.degree ≤ (Finsupp.single (0 : Fin 1) m).degree at hd
      have hd18 : d 0 ≤ 18 := by
        have h' := hd; rw [hd_eq d, Finsupp.degree_single, hdeg_m] at h'; omega
      have hL_val : coeff d (L 0) = coeff (Finsupp.single (0 : Fin 1) (d 0))
          (feqSolution 3 sharpnessSigma s (fun _ ↦ X 0) 0) := by
        rw [← hd_eq d]
      rw [hL_val, sharpness_feq_X_deg s hs_spec (d 0) hd18]
      by_cases h1 : d 0 = 1
      · have he1 : d = Finsupp.single 0 1 := by rw [hd_eq d, h1]
        rw [ite_eq_left h1, he1, Finsupp.prod_single_index (by simp), pow_one, one_mul,
          ite_eq_left rfl, ite_eq_right (hsingle_ne 1 3 (by decide)),
          ite_eq_right (hsingle_ne 1 9 (by decide)), add_zero, add_zero]
      · by_cases h3 : d 0 = 3
        · have he3 : d = Finsupp.single 0 3 := by rw [hd_eq d, h3]
          rw [ite_eq_right h1, ite_eq_left h3, he3, Finsupp.prod_single_index (by simp),
            ite_eq_right (hsingle_ne 3 1 (by decide)), ite_eq_left rfl,
            ite_eq_right (hsingle_ne 3 9 (by decide)), zero_add, add_zero]
        · by_cases h9 : d 0 = 9
          · have he9 : d = Finsupp.single 0 9 := by rw [hd_eq d, h9]
            rw [ite_eq_right h1, ite_eq_right h3, ite_eq_left h9, he9,
              Finsupp.prod_single_index (by simp), ite_eq_right (hsingle_ne 9 1 (by decide)),
              ite_eq_right (hsingle_ne 9 3 (by decide)), ite_eq_left rfl, zero_add, zero_add]
          · have hne1 : d ≠ Finsupp.single 0 1 := fun he ↦ h1 (by
              have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) he; simpa using this)
            have hne3 : d ≠ Finsupp.single 0 3 := fun he ↦ h3 (by
              have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) he; simpa using this)
            have hne9 : d ≠ Finsupp.single 0 9 := fun he ↦ h9 (by
              have := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) he; simpa using this)
            rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h9, zero_mul,
              ite_eq_right hne1, ite_eq_right hne3, ite_eq_right hne9, zero_add, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
    have h1_mem : Finsupp.single (0 : Fin 1) 1 ∈
        (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset ↔
        1 ≤ m := by simp [hdeg_m, Finsupp.degree_single]
    have h3_mem : Finsupp.single (0 : Fin 1) 3 ∈
        (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset ↔
        3 ≤ m := by simp [hdeg_m, Finsupp.degree_single]
    have h9_mem : Finsupp.single (0 : Fin 1) 9 ∈
        (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset ↔
        9 ≤ m := by simp [hdeg_m, Finsupp.degree_single]
    have hc1 : (if Finsupp.single (0 : Fin 1) 1 ∈
        (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset
        then coeff (Finsupp.single 0 m) (α 0) else 0) = coeff (Finsupp.single 0 m) (α 0) := by
      split_ifs with hm1
      · rfl
      · have hm0 : m = 0 := by rw [h1_mem] at hm1; omega
        subst hm0; simp [coeff_zero_eq_constantCoeff_apply, hα₀]
    have hc3 : (if Finsupp.single (0 : Fin 1) 3 ∈
        (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset
        then sharpnessPi⁻¹ * coeff (Finsupp.single 0 m) (α 0 ^ 3) else 0) =
        if 3 ∣ m then sharpnessPi⁻¹ * (coeff (Finsupp.single 0 (m / 3)) (α 0)) ^ 3 else 0 := by
      rw [coeff_single_cube_of_three_eq_zero (α 0) m]
      by_cases hm3 : Finsupp.single (0 : Fin 1) 3 ∈
          (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset
      · simp only [hm3, ↓reduceIte]
        by_cases hd3 : 3 ∣ m
        · simp only [hd3, ↓reduceIte]
        · simp only [hd3, ↓reduceIte, mul_zero]
      · simp only [hm3, ↓reduceIte]
        have hm_lt : m < 3 := by rw [h3_mem] at hm3; omega
        split_ifs with hd3
        · have hm0 : m = 0 := by obtain ⟨q, rfl⟩ := hd3; omega
          subst hm0; simp [coeff_zero_eq_constantCoeff_apply, hα₀]
        · rfl
    have hc9 : (if Finsupp.single (0 : Fin 1) 9 ∈
        (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset
        then (sharpnessPi⁻¹ * sharpnessSigma sharpnessPi⁻¹) *
          coeff (Finsupp.single 0 m) (α 0 ^ 9) else 0) =
        if 9 ∣ m then (sharpnessPi⁻¹ * sharpnessSigma sharpnessPi⁻¹) *
          (coeff (Finsupp.single 0 (m / 9)) (α 0)) ^ 9 else 0 := by
      have hc9_eq : coeff (Finsupp.single 0 m) (α 0 ^ 9) =
          if 9 ∣ m then (coeff (Finsupp.single 0 (m / 9)) (α 0)) ^ 9 else 0 := by
        rw [show (9 : ℕ) = 3 * 3 by decide, pow_mul, coeff_single_cube_of_three_eq_zero,
          coeff_single_cube_of_three_eq_zero]
        by_cases h3 : 3 ∣ m
        · simp only [h3, ↓reduceIte]
          by_cases h3' : 3 ∣ m / 3
          · have h9 : 9 ∣ m := by obtain ⟨q, hq⟩ := h3'; exact ⟨q, by omega⟩
            simp only [h3', h9, ↓reduceIte, Nat.div_div_eq_div_mul, pow_mul]
          · have h9 : ¬ 9 ∣ m := fun ⟨q, hq⟩ ↦ h3' ⟨q, by omega⟩
            simp [h3', h9]
        · have h9 : ¬ 9 ∣ m := fun ⟨q, hq⟩ ↦ h3 ⟨3 * q, by omega⟩
          simp [h3, h9]
      rw [hc9_eq]
      by_cases hm9 : Finsupp.single (0 : Fin 1) 9 ∈
          (Finsupp.finite_of_degree_le (σ := Fin 1) (Finsupp.single (0 : Fin 1) m).degree).toFinset
      · simp only [hm9, ↓reduceIte]
        by_cases hd9 : 9 ∣ m
        · simp only [hd9, ↓reduceIte]
        · simp only [hd9, ↓reduceIte, mul_zero]
      · simp only [hm9, ↓reduceIte]
        have hm_lt : m < 9 := by rw [h9_mem] at hm9; omega
        split_ifs with hd9
        · have hm0 : m = 0 := by obtain ⟨q, rfl⟩ := hd9; omega
          subst hm0; simp [coeff_zero_eq_constantCoeff_apply, hα₀]
        · rfl
    rw [hc1, hc3, hc9]
  have hc2 : coeff (Finsupp.single 0 2) (α 0) = sharpnessPi := by
    have h2 := hLα_deg 2 (by omega)
    have hLh2 : coeff (Finsupp.single (0 : Fin 1) 2) (Lh 0) = sharpnessPi := by
      have hres := sharpness_feq_h_deg s hs_spec 2 (by omega)
      norm_num at hres
      exact hres
    rw [hLh2] at h2
    norm_num at h2
    exact h2.symm
  have hc6 : coeff (Finsupp.single 0 6) (α 0) = sharpnessPi ^ 9 - sharpnessPi ^ 2 := by
    have h6 := hLα_deg 6 (by omega)
    have hLh6 : coeff (Finsupp.single (0 : Fin 1) 6) (Lh 0) = sharpnessPi ^ 9 := by
      have hres := sharpness_feq_h_deg s hs_spec 6 (by omega)
      norm_num at hres
      exact hres
    rw [hLh6] at h6
    norm_num at h6
    rw [hc2] at h6
    have hp0 := sharpness_pi_ne_zero
    have hpow2 : sharpnessPi⁻¹ * sharpnessPi ^ 3 = sharpnessPi ^ 2 := by
      rw [show sharpnessPi ^ 3 = sharpnessPi * sharpnessPi ^ 2 by ring, ← mul_assoc,
        inv_mul_cancel₀ hp0, one_mul]
    rw [hpow2] at h6
    exact eq_sub_of_add_eq h6.symm
  have hc18 : coeff (Finsupp.single 0 18) (α 0) =
      sharpnessPi ^ 89 - sharpnessPi ^ 26 + sharpnessPi ^ 5 - sharpnessPi⁻¹ * sharpnessPi⁻¹ := by
    have h18 := hLα_deg 18 (by omega)
    have hLh18 : coeff (Finsupp.single (0 : Fin 1) 18) (Lh 0) = sharpnessPi ^ 89 := by
      have hres := sharpness_feq_h_deg s hs_spec 18 (by omega)
      norm_num at hres
      exact hres
    rw [hLh18] at h18
    norm_num at h18
    rw [hc6, hc2] at h18
    have hsub3 : (sharpnessPi ^ 9 - sharpnessPi ^ 2) ^ 3 = sharpnessPi ^ 27 - sharpnessPi ^ 6 := by
      rw [sub_eq_add_neg, sharpness_add_pow_three laurent_three_eq_zero, ← pow_mul,
        show (-sharpnessPi ^ 2) ^ 3 = -(sharpnessPi ^ 6) by ring, ← sub_eq_add_neg]
    have hp0 := sharpness_pi_ne_zero
    have hterm1 : sharpnessPi⁻¹ * (sharpnessPi ^ 9 - sharpnessPi ^ 2) ^ 3 =
        sharpnessPi ^ 26 - sharpnessPi ^ 5 := by
      rw [hsub3, mul_sub, show sharpnessPi ^ 27 = sharpnessPi * sharpnessPi ^ 26 by ring,
        show sharpnessPi ^ 6 = sharpnessPi * sharpnessPi ^ 5 by ring,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul, one_mul]
    have hterm2 : sharpnessPi⁻¹ * (sharpnessSigma sharpnessPi)⁻¹ * sharpnessPi ^ 9 =
        sharpnessPi⁻¹ * sharpnessPi⁻¹ := by
      rw [sharpnessSigma_congr_and_pi.2.1, mul_assoc,
        show (sharpnessPi ^ 10)⁻¹ * sharpnessPi ^ 9 = sharpnessPi⁻¹ by
          calc (sharpnessPi ^ 10)⁻¹ * sharpnessPi ^ 9
              = (sharpnessPi⁻¹ * (sharpnessPi ^ 9)⁻¹) * sharpnessPi ^ 9 := by
                rw [show sharpnessPi ^ 10 = sharpnessPi ^ 9 * sharpnessPi by ring, mul_inv_rev]
            _ = sharpnessPi⁻¹ * ((sharpnessPi ^ 9)⁻¹ * sharpnessPi ^ 9) := by ring
            _ = sharpnessPi⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero 9 hp0), mul_one]]
    rw [hterm1, hterm2] at h18
    calc coeff (Finsupp.single 0 18) (α 0)
        = sharpnessPi ^ 89 - (sharpnessPi ^ 26 - sharpnessPi ^ 5) -
            sharpnessPi⁻¹ * sharpnessPi⁻¹ := by
          rw [h18]; ring
      _ = sharpnessPi ^ 89 - sharpnessPi ^ 26 + sharpnessPi ^ 5 -
            sharpnessPi⁻¹ * sharpnessPi⁻¹ := by ring
  refine ⟨0, Finsupp.single 0 18, ?_⟩
  rw [show coeff (Finsupp.single 0 18) (substComp (formalCoordInv L) Lh 0) =
      coeff (Finsupp.single 0 18) (α 0) from rfl, hc18]
  refine sharpness_not_mem_of_coeff_neg (by omega : (-2 : ℤ) < 0) ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    sharpness_pi_pow 89, sharpness_pi_pow 26, sharpness_pi_pow 5,
    sharpness_pi_inv_eq, HahnSeries.single_mul_single]
  simp

end Sharpness

end MvFormalGroup
