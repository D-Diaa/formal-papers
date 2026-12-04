module

public import PaperLib.NumberTheory.FlatExponentialSum.ChirpPhaseFoundations
public import PaperLib.NumberTheory.FlatExponentialSum.ComplexRIP
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Shifted Quadratic Progressions and Chirp Sensing Columns

This module constructs the explicit reciprocally $m$-dissociative polynomial progression
$\{x^2 + U x : 1 \le x \le L\} \subseteq \mathbb{Z}/p\mathbb{Z}$ and the normalized quadratic-chirp
column dictionary $u_{a,b}(x) = p^{-1/2} e_p(a x^2 + b x)$, evaluating off-diagonal inner products
in closed form via quadratic Gauss sums:

1. **Shifted Quadratic Polynomial Progressions**: explicit construction of
   $\{x^2 + U x : 1 \le x \le L\} \subseteq \mathbb{Z}/p\mathbb{Z}$ with
   $L = \lfloor p^\alpha \rfloor$, $\alpha = \frac{1}{8m^2}$, and $U = L^{4m - 1}$, proving exact
   cardinality $L$ and reciprocal $m$-dissociativity for all primes $p \ge (2m)^{8m^2}$.
2. **Quadratic Chirp Columns & Gauss-Sum Inner Products**: normalized chirp columns
   $u_{a,b}(x) = p^{-1/2} e_p(a x^2 + b x)$, unit $\ell^2$ norm, same-chirp orthogonality, exact
   evaluation of off-diagonal inner products via quadratic Gauss sums, mutual coherence
   $1 / \sqrt{p}$, and exact reduction of disjoint flat inner-product sums to Legendre-weighted
   quadratic-phase sums.

## Main declarations

- `FlatExponentialSum.chirpPolyAlpha`, `FlatExponentialSum.chirpPolyLen`,
  `FlatExponentialSum.chirpPolyShift`, `FlatExponentialSum.chirpPolyMap`,
  `FlatExponentialSum.chirpPolySet`, `FlatExponentialSum.card_chirpPolySet`,
  `FlatExponentialSum.isReciprocalDissociative_chirpPolySet`: explicit dissociative polynomial set.
- `FlatExponentialSum.chirpCol`, `FlatExponentialSum.chirpMatrix`,
  `FlatExponentialSum.chirpGaussPhase`, `FlatExponentialSum.cvecL2Norm_chirpCol`,
  `FlatExponentialSum.isUnitNormCols_chirpMatrix`, `FlatExponentialSum.cvecInner_chirpCol_of_ne`,
  `FlatExponentialSum.isCoherenceBounded_chirpMatrix`,
  `FlatExponentialSum.norm_sum_cvecInner_chirpCol_eq`: chirp columns and Gauss-sum identities.
-/

@[expose] public section

namespace FlatExponentialSum

section PolynomialProgression

/-- Exponent `α = 1 / (8 * m^2)` for the polynomial chirp-parameter set. -/
noncomputable def chirpPolyAlpha (m : ℕ) : ℝ :=
  1 / (8 * (m : ℝ) ^ 2)

/-- Definitional expansion of `chirpPolyAlpha`. -/
lemma chirpPolyAlpha_def (m : ℕ) : chirpPolyAlpha m = 1 / (8 * (m : ℝ) ^ 2) :=
  rfl

/-- Progression length `L = ⌊p^α⌋₊`. -/
noncomputable def chirpPolyLen (p m : ℕ) : ℕ :=
  ⌊(p : ℝ) ^ chirpPolyAlpha m⌋₊

/-- Definitional expansion of `chirpPolyLen`. -/
lemma chirpPolyLen_def (p m : ℕ) : chirpPolyLen p m = ⌊(p : ℝ) ^ chirpPolyAlpha m⌋₊ :=
  rfl

/-- Linear-coefficient shift `U = L^(4m - 1)`. -/
noncomputable def chirpPolyShift (p m : ℕ) : ℕ :=
  (chirpPolyLen p m) ^ (4 * m - 1)

/-- Definitional expansion of `chirpPolyShift`. -/
lemma chirpPolyShift_def (p m : ℕ) : chirpPolyShift p m = (chirpPolyLen p m) ^ (4 * m - 1) :=
  rfl

/-- Shifted quadratic polynomial map `x ↦ x^2 + U x` in `ZMod p`. -/
noncomputable def chirpPolyMap (p m x : ℕ) : ZMod p :=
  (x : ZMod p) ^ 2 + (chirpPolyShift p m : ZMod p) * (x : ZMod p)

/-- Definitional expansion of `chirpPolyMap`. -/
lemma chirpPolyMap_def (p m x : ℕ) :
    chirpPolyMap p m x = (x : ZMod p) ^ 2 + (chirpPolyShift p m : ZMod p) * (x : ZMod p) :=
  rfl

/-- Shifted quadratic progression `{x^2 + U x : 1 ≤ x ≤ L} ⊆ ZMod p`. -/
noncomputable def chirpPolySet (p m : ℕ) : Finset (ZMod p) :=
  (Finset.Icc 1 (chirpPolyLen p m)).image (chirpPolyMap p m)

/-- Definitional expansion of `chirpPolySet`. -/
lemma chirpPolySet_def (p m : ℕ) :
    chirpPolySet p m = (Finset.Icc 1 (chirpPolyLen p m)).image (chirpPolyMap p m) :=
  rfl

/-- When `1 ≤ m` and `(2 * m)^(8 * m^2) ≤ p`, we have `2 * m ≤ L` and `L^(8 * m^2) ≤ p`. -/
theorem chirpPolyLen_bounds {p m : ℕ} (hm : 1 ≤ m) (hp : (2 * m) ^ (8 * m ^ 2) ≤ p) :
    2 * m ≤ chirpPolyLen p m ∧ (chirpPolyLen p m) ^ (8 * m ^ 2) ≤ p := by
  have hmR : (0 : ℝ) < 8 * (m : ℝ) ^ 2 := by positivity
  have hα_pos : 0 < chirpPolyAlpha m := by rw [chirpPolyAlpha]; positivity
  have hpR : ((2 * m : ℝ) ^ (8 * m ^ 2)) ≤ (p : ℝ) := by exact_mod_cast hp
  have h2m_le : (2 * m : ℝ) ≤ (p : ℝ) ^ chirpPolyAlpha m := by
    have h1 := Real.rpow_le_rpow (by positivity) hpR hα_pos.le
    rw [← Real.rpow_natCast (2 * m : ℝ), ← Real.rpow_mul (by positivity)] at h1
    have hexp : ((8 * m ^ 2 : ℕ) : ℝ) * chirpPolyAlpha m = 1 := by
      rw [chirpPolyAlpha]; push_cast; field_simp [hmR.ne']
    rwa [hexp, Real.rpow_one] at h1
  have hL_ge : 2 * m ≤ chirpPolyLen p m := Nat.le_floor (by exact_mod_cast h2m_le)
  have hL_le : (chirpPolyLen p m : ℝ) ≤ (p : ℝ) ^ chirpPolyAlpha m :=
    Nat.floor_le (by positivity)
  have hL_pow : ((chirpPolyLen p m : ℝ) ^ (8 * m ^ 2)) ≤ (p : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le (8 * m ^ 2)
    rw [← Real.rpow_natCast ((p : ℝ) ^ chirpPolyAlpha m), ← Real.rpow_mul (by positivity)] at h1
    have hexp : chirpPolyAlpha m * ((8 * m ^ 2 : ℕ) : ℝ) = 1 := by
      rw [chirpPolyAlpha]; push_cast; field_simp [hmR.ne']
    rwa [hexp, Real.rpow_one] at h1
  exact ⟨hL_ge, by exact_mod_cast hL_pow⟩

private lemma two_mul_lt_cube_of_two_le {L : ℕ} (hL2 : 2 ≤ L) : 2 * L < L ^ 3 := by
  calc 2 * L < 2 * 2 * L := by omega
    _ ≤ L * L * L := Nat.mul_le_mul_right L (Nat.mul_le_mul hL2 hL2)
    _ = L ^ 3 := by ring

private lemma prod_int_nonneg_le {α : Type*} (s : Finset α) (f g : α → ℤ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (∏ x ∈ s, f x) ≤ ∏ x ∈ s, g x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a t)
    have hag : f a ≤ g a := hfg a (Finset.mem_cons_self a t)
    have ht0 : 0 ≤ ∏ x ∈ t, f x :=
      Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_cons.mpr (Or.inr hx))
    have htg : (∏ x ∈ t, f x) ≤ ∏ x ∈ t, g x :=
      ih (fun x hx ↦ hf x (Finset.mem_cons.mpr (Or.inr hx)))
        (fun x hx ↦ hfg x (Finset.mem_cons.mpr (Or.inr hx)))
    exact mul_le_mul hag htg ht0 (ha0.trans hag)

private lemma le_abs_of_dvd_ne_zero {d n : ℤ} (hd : 0 < d) (hn : n ≠ 0) (hdvd : d ∣ n) :
    d ≤ |n| := by
  rcases hdvd with ⟨k, rfl⟩
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk
  rw [abs_mul, abs_of_pos hd]
  nlinarith

private lemma chirpPolyMap_injOn {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hp : (2 * m) ^ (8 * m ^ 2) ≤ p) :
    Set.InjOn (chirpPolyMap p m) ↑(Finset.Icc 1 (chirpPolyLen p m)) := by
  obtain ⟨hL_ge, hL_pow⟩ := chirpPolyLen_bounds hm hp
  set L := chirpPolyLen p m
  have hL2 : 2 ≤ L := by omega
  have hLp : L < p := by
    have h2 : L ^ 1 < L ^ (8 * m ^ 2) := Nat.pow_lt_pow_right (by omega) (by nlinarith)
    rw [pow_one] at h2
    exact h2.trans_le hL_pow
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
  have hmul0 : ((x : ZMod p) - (y : ZMod p)) *
      ((x : ZMod p) + (y : ZMod p) + (chirpPolyShift p m : ZMod p)) = 0 := by
    have hsub : chirpPolyMap p m x - chirpPolyMap p m y = 0 := sub_eq_zero.mpr hxy
    simp only [chirpPolyMap] at hsub
    linear_combination hsub
  rcases mul_eq_zero.mp hmul0 with hdiff | hsum
  · have hcast : (x : ZMod p) = (y : ZMod p) := sub_eq_zero.mp hdiff
    have hx_val := ZMod.val_natCast_of_lt (hx.2.trans_lt hLp)
    have hy_val := ZMod.val_natCast_of_lt (hy.2.trans_lt hLp)
    rw [← hx_val, ← hy_val, hcast]
  · exfalso
    have hsum_cast : ((x + y + chirpPolyShift p m : ℕ) : ZMod p) = 0 := by
      push_cast; exact hsum
    have hU_lt : x + y + chirpPolyShift p m < p := by
      have h3 : 3 ≤ 4 * m - 1 := by omega
      have h2L_lt : 2 * L < L ^ (4 * m - 1) :=
        (two_mul_lt_cube_of_two_le hL2).trans_le (Nat.pow_le_pow_right (by omega) h3)
      have hsum_lt : x + y + L ^ (4 * m - 1) < L ^ (4 * m) := by
        calc x + y + L ^ (4 * m - 1) ≤ 2 * L + L ^ (4 * m - 1) := by omega
          _ < 2 * L ^ (4 * m - 1) := by omega
          _ ≤ L * L ^ (4 * m - 1) := Nat.mul_le_mul_right _ hL2
          _ = L ^ (4 * m) := by rw [← pow_succ', show 4 * m - 1 + 1 = 4 * m by omega]
      have hpow_le : L ^ (4 * m) ≤ L ^ (8 * m ^ 2) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)
      rw [chirpPolyShift_def]
      exact hsum_lt.trans_le (hpow_le.trans hL_pow)
    have hval := ZMod.val_natCast_of_lt hU_lt
    rw [hsum_cast, ZMod.val_zero] at hval
    omega

/-- For `1 ≤ m` and prime `p ≥ (2 * m)^(8 * m^2)`, `(chirpPolySet p m).card = chirpPolyLen p m`,
satisfying `(p^α) / 2 ≤ |chirpPolySet p m| ≤ p^α`. -/
theorem card_chirpPolySet {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hp : (2 * m) ^ (8 * m ^ 2) ≤ p) :
    (chirpPolySet p m).card = chirpPolyLen p m ∧
      (p : ℝ) ^ chirpPolyAlpha m / 2 ≤ ((chirpPolySet p m).card : ℝ) ∧
      ((chirpPolySet p m).card : ℝ) ≤ (p : ℝ) ^ chirpPolyAlpha m := by
  have hcard : (chirpPolySet p m).card = chirpPolyLen p m := by
    rw [chirpPolySet, Finset.card_image_of_injOn (chirpPolyMap_injOn hm hp), Nat.card_Icc]
    omega
  obtain ⟨hL_ge, _⟩ := chirpPolyLen_bounds hm hp
  have hL_le : (chirpPolyLen p m : ℝ) ≤ (p : ℝ) ^ chirpPolyAlpha m :=
    Nat.floor_le (by positivity)
  have hL_lo : (p : ℝ) ^ chirpPolyAlpha m / 2 ≤ (chirpPolyLen p m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((p : ℝ) ^ chirpPolyAlpha m)
    have h2 : (2 : ℝ) ≤ (chirpPolyLen p m : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ chirpPolyLen p m)
    dsimp only [chirpPolyLen] at h2 ⊢
    linarith
  rw [hcard]
  exact ⟨rfl, hL_lo, hL_le⟩

private def polyNumTerm (x₀ U : ℕ) (S : Finset ℕ) (lam : ℕ → ℤ) : ℤ :=
  ∑ y ∈ S, lam y * (∏ z ∈ S.erase y, ((x₀ : ℤ) - (z : ℤ))) *
    (∏ z ∈ S.erase y, ((x₀ : ℤ) + (z : ℤ) + (U : ℤ)))

private lemma polyNumTerm_ne_zero {m L x₀ : ℕ} {S : Finset ℕ} {lam : ℕ → ℤ}
    (hm : 1 ≤ m) (hL_ge : 2 * m ≤ L) (hx₀ : 1 ≤ x₀ ∧ x₀ ≤ L)
    (hS_ne : S.Nonempty) (hS_Icc : ∀ z ∈ S, 1 ≤ z ∧ z ≤ L ∧ z ≠ x₀)
    (hS_lam : ∀ z ∈ S, lam z ≠ 0) (hlam_sum : (∑ y ∈ S, |lam y|) ≤ 2 * (m : ℤ))
    (hS_card : S.card ≤ 2 * m) :
    polyNumTerm x₀ (L ^ (4 * m - 1)) S lam ≠ 0 := by
  set U := L ^ (4 * m - 1)
  obtain ⟨y₁, hy₁⟩ := hS_ne
  let P₁ : ℕ → ℤ := fun y ↦ ∏ z ∈ S.erase y, ((x₀ : ℤ) - (z : ℤ))
  let P₂ : ℕ → ℤ := fun y ↦ ∏ z ∈ S.erase y, ((x₀ : ℤ) + (z : ℤ) + (U : ℤ))
  let M_mod : ℤ := (x₀ : ℤ) + (y₁ : ℤ) + (U : ℤ)
  let V₁ : ℤ := lam y₁ * (∏ z ∈ S.erase y₁, ((x₀ : ℤ) - (z : ℤ))) *
    (∏ z ∈ S.erase y₁, ((z : ℤ) - (y₁ : ℤ)))
  have hmod_dvd : M_mod ∣ (polyNumTerm x₀ U S lam - V₁) := by
    dsimp [polyNumTerm, V₁]
    rw [← Finset.add_sum_erase S _ hy₁]
    have hrest : M_mod ∣ ∑ y ∈ S.erase y₁, lam y * P₁ y * P₂ y := by
      refine Finset.dvd_sum fun y hy ↦ ?_
      have hy₁_in : y₁ ∈ S.erase y :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1.symm, hy₁⟩
      have hdvd_P₂ : M_mod ∣ P₂ y := by
        dsimp only [M_mod, P₂]
        exact Finset.dvd_prod_of_mem (fun z : ℕ ↦ (x₀ : ℤ) + (z : ℤ) + (U : ℤ)) hy₁_in
      exact dvd_mul_of_dvd_right hdvd_P₂ _
    have hfirst : M_mod ∣ (lam y₁ * P₁ y₁ * P₂ y₁ -
        lam y₁ * (∏ z ∈ S.erase y₁, ((x₀ : ℤ) - (z : ℤ))) *
          (∏ z ∈ S.erase y₁, ((z : ℤ) - (y₁ : ℤ)))) := by
      dsimp [P₁, P₂]
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ?_ _
      have hprod_cong : ∀ T : Finset ℕ,
          (∏ z ∈ T, ((x₀ : ℤ) + (z : ℤ) + (U : ℤ))) ≡
            (∏ z ∈ T, ((z : ℤ) - (y₁ : ℤ))) [ZMOD M_mod] := by
        intro T
        induction T using Finset.cons_induction with
        | empty => rfl
        | cons b t _ ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          have hb : ((x₀ : ℤ) + (b : ℤ) + (U : ℤ)) ≡ ((b : ℤ) - (y₁ : ℤ)) [ZMOD M_mod] := by
            rw [Int.modEq_iff_dvd]
            exact ⟨-1, by dsimp [M_mod]; ring⟩
          exact hb.mul ih
      exact Int.modEq_iff_dvd.mp (hprod_cong (S.erase y₁)).symm
    have hsplit : lam y₁ * P₁ y₁ * P₂ y₁ + (∑ y ∈ S.erase y₁, lam y * P₁ y * P₂ y) -
        lam y₁ * (∏ z ∈ S.erase y₁, ((x₀ : ℤ) - (z : ℤ))) *
          (∏ z ∈ S.erase y₁, ((z : ℤ) - (y₁ : ℤ))) =
        (lam y₁ * P₁ y₁ * P₂ y₁ -
          lam y₁ * (∏ z ∈ S.erase y₁, ((x₀ : ℤ) - (z : ℤ))) *
            (∏ z ∈ S.erase y₁, ((z : ℤ) - (y₁ : ℤ)))) +
          ∑ y ∈ S.erase y₁, lam y * P₁ y * P₂ y := by ring
    rw [hsplit]
    exact dvd_add hfirst hrest
  have hV₁_ne : V₁ ≠ 0 := by
    dsimp [V₁]
    refine mul_ne_zero (mul_ne_zero (hS_lam y₁ hy₁) ?_) ?_
    · rw [Finset.prod_ne_zero_iff]
      intro z hz
      have hne := (hS_Icc z (Finset.mem_of_mem_erase hz)).2.2
      omega
    · rw [Finset.prod_ne_zero_iff]
      intro z hz
      have hne := (Finset.mem_erase.mp hz).1
      omega
  have herase_card : (S.erase y₁).card ≤ 2 * m - 1 := by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨y₁, hy₁⟩
    rw [Finset.card_erase_of_mem hy₁]
    omega
  have hL_pos_int : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
  have hV₁_lt : |V₁| < M_mod := by
    dsimp [V₁]
    rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have hlam1 : |lam y₁| ≤ (L : ℤ) := by
      have hle := Finset.single_le_sum (fun y _ ↦ abs_nonneg (lam y)) hy₁
      have h2mL : (2 * (m : ℤ)) ≤ (L : ℤ) := by exact_mod_cast hL_ge
      linarith
    have hp1 : (∏ z ∈ S.erase y₁, |(x₀ : ℤ) - (z : ℤ)|) ≤ (L : ℤ) ^ (2 * m - 1) := by
      calc (∏ z ∈ S.erase y₁, |(x₀ : ℤ) - (z : ℤ)|)
          ≤ ∏ _z ∈ S.erase y₁, (L : ℤ) := prod_int_nonneg_le _ _ _ (fun _ _ ↦ abs_nonneg _)
              fun z hz ↦ by
                obtain ⟨hz1, hz2, _⟩ := hS_Icc z (Finset.mem_of_mem_erase hz)
                exact abs_le.mpr ⟨by omega, by omega⟩
        _ = (L : ℤ) ^ (S.erase y₁).card := Finset.prod_const (L : ℤ)
        _ ≤ (L : ℤ) ^ (2 * m - 1) := pow_le_pow_right₀ (by omega) herase_card
    have hp2 : (∏ z ∈ S.erase y₁, |(z : ℤ) - (y₁ : ℤ)|) ≤ (L : ℤ) ^ (2 * m - 1) := by
      obtain ⟨hy1_lo, hy1_hi, _⟩ := hS_Icc y₁ hy₁
      calc (∏ z ∈ S.erase y₁, |(z : ℤ) - (y₁ : ℤ)|)
          ≤ ∏ _z ∈ S.erase y₁, (L : ℤ) := prod_int_nonneg_le _ _ _ (fun _ _ ↦ abs_nonneg _)
              fun z hz ↦ by
                obtain ⟨hz1, hz2, _⟩ := hS_Icc z (Finset.mem_of_mem_erase hz)
                exact abs_le.mpr ⟨by omega, by omega⟩
        _ = (L : ℤ) ^ (S.erase y₁).card := Finset.prod_const (L : ℤ)
        _ ≤ (L : ℤ) ^ (2 * m - 1) := pow_le_pow_right₀ (by omega) herase_card
    have hprod_le : |lam y₁| * (∏ z ∈ S.erase y₁, |(x₀ : ℤ) - (z : ℤ)|) *
        (∏ z ∈ S.erase y₁, |(z : ℤ) - (y₁ : ℤ)|) ≤ (U : ℤ) := by
      have hpow_eq : (L : ℤ) * (L : ℤ) ^ (2 * m - 1) * (L : ℤ) ^ (2 * m - 1) = (U : ℤ) := by
        dsimp [U]
        rw [← pow_succ', ← pow_add]
        norm_cast
        congr 1; omega
      rw [← hpow_eq]
      exact mul_le_mul (mul_le_mul hlam1 hp1 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
        hL_pos_int) hp2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    obtain ⟨hy1_lo, _, _⟩ := hS_Icc y₁ hy₁
    dsimp [M_mod]
    linarith
  have hM_pos : 0 < M_mod := by dsimp [M_mod]; omega
  intro h0
  rw [h0, zero_sub, dvd_neg] at hmod_dvd
  have hle := le_abs_of_dvd_ne_zero hM_pos hV₁_ne hmod_dvd
  linarith

private lemma polyNumTerm_abs_lt {p m L x₀ : ℕ} {S : Finset ℕ} {lam : ℕ → ℤ}
    (hm : 1 ≤ m) (hL_ge : 2 * m ≤ L) (hL_pow : L ^ (8 * m ^ 2) ≤ p)
    (hx₀ : 1 ≤ x₀ ∧ x₀ ≤ L) (hS_Icc : ∀ z ∈ S, 1 ≤ z ∧ z ≤ L ∧ z ≠ x₀)
    (hlam_sum : (∑ y ∈ S, |lam y|) ≤ 2 * (m : ℤ)) (hS_card : S.card ≤ 2 * m) :
    |polyNumTerm x₀ (L ^ (4 * m - 1)) S lam| < (p : ℤ) := by
  set U := L ^ (4 * m - 1)
  have hL2 : 2 ≤ L := by omega
  have hL_pos_int : (0 : ℤ) ≤ (L : ℤ) := Nat.cast_nonneg L
  have herase_card : ∀ y ∈ S, (S.erase y).card ≤ 2 * m - 1 := fun y hy ↦ by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨y, hy⟩
    rw [Finset.card_erase_of_mem hy]
    omega
  have hU2L : (U : ℤ) + 2 * (L : ℤ) ≤ (L : ℤ) ^ (4 * m) := by
    have h3 : 3 ≤ 4 * m - 1 := by omega
    have h2L : 2 * L ≤ L ^ (4 * m - 1) :=
      (two_mul_lt_cube_of_two_le hL2).le.trans (Nat.pow_le_pow_right (by omega) h3)
    have hnat : U + 2 * L ≤ L ^ (4 * m) := by
      calc L ^ (4 * m - 1) + 2 * L ≤ 2 * L ^ (4 * m - 1) := by omega
        _ ≤ L * L ^ (4 * m - 1) := Nat.mul_le_mul_right _ hL2
        _ = L ^ (4 * m) := by rw [← pow_succ', show 4 * m - 1 + 1 = 4 * m by omega]
    exact_mod_cast hnat
  let P₁ : ℕ → ℤ := fun y ↦ ∏ z ∈ S.erase y, ((x₀ : ℤ) - (z : ℤ))
  let P₂ : ℕ → ℤ := fun y ↦ ∏ z ∈ S.erase y, ((x₀ : ℤ) + (z : ℤ) + (U : ℤ))
  have hP1_le : ∀ y ∈ S, |P₁ y| ≤ (L : ℤ) ^ (2 * m - 1) := fun y hy ↦ by
    dsimp [P₁]
    rw [Finset.abs_prod]
    calc (∏ z ∈ S.erase y, |(x₀ : ℤ) - (z : ℤ)|)
        ≤ ∏ _z ∈ S.erase y, (L : ℤ) := prod_int_nonneg_le _ _ _ (fun _ _ ↦ abs_nonneg _)
            fun z hz ↦ by
              obtain ⟨hz1, hz2, _⟩ := hS_Icc z (Finset.mem_of_mem_erase hz)
              exact abs_le.mpr ⟨by omega, by omega⟩
      _ = (L : ℤ) ^ (S.erase y).card := Finset.prod_const (L : ℤ)
      _ ≤ (L : ℤ) ^ (2 * m - 1) := pow_le_pow_right₀ (by omega) (herase_card y hy)
  have hP2_le : ∀ y ∈ S, |P₂ y| ≤ (L : ℤ) ^ (8 * m ^ 2 - 4 * m) := fun y hy ↦ by
    dsimp [P₂]
    rw [Finset.abs_prod]
    have hbase : (1 : ℤ) ≤ (L : ℤ) ^ (4 * m) := one_le_pow₀ (by omega)
    calc (∏ z ∈ S.erase y, |(x₀ : ℤ) + (z : ℤ) + (U : ℤ)|)
        ≤ ∏ _z ∈ S.erase y, ((L : ℤ) ^ (4 * m)) :=
          prod_int_nonneg_le _ _ _ (fun _ _ ↦ abs_nonneg _)
            fun z hz ↦ by
              obtain ⟨hz1, hz2, _⟩ := hS_Icc z (Finset.mem_of_mem_erase hz)
              rw [abs_of_pos (by positivity)]
              linarith
      _ = ((L : ℤ) ^ (4 * m)) ^ (S.erase y).card := Finset.prod_const _
      _ ≤ ((L : ℤ) ^ (4 * m)) ^ (2 * m - 1) := pow_le_pow_right₀ hbase (herase_card y hy)
      _ = (L : ℤ) ^ (8 * m ^ 2 - 4 * m) := by
          rw [← pow_mul]
          congr 1
          rw [Nat.mul_sub_left_distrib, mul_one]
          ring_nf
  have hsum_abs : |polyNumTerm x₀ U S lam| ≤ (L : ℤ) ^ (8 * m ^ 2 - 2 * m) := by
    dsimp [polyNumTerm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ y ∈ S, |lam y * P₁ y * P₂ y| ≤
        |lam y| * ((L : ℤ) ^ (2 * m - 1) * (L : ℤ) ^ (8 * m ^ 2 - 4 * m)) := fun y hy ↦ by
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hP1_le y hy) (hP2_le y hy) (abs_nonneg _) (pow_nonneg hL_pos_int _))
        (abs_nonneg _)
    calc (∑ y ∈ S, |lam y * P₁ y * P₂ y|)
        ≤ ∑ y ∈ S, |lam y| * ((L : ℤ) ^ (2 * m - 1) * (L : ℤ) ^ (8 * m ^ 2 - 4 * m)) :=
          Finset.sum_le_sum hterm
      _ = (∑ y ∈ S, |lam y|) * ((L : ℤ) ^ (2 * m - 1) * (L : ℤ) ^ (8 * m ^ 2 - 4 * m)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (L : ℤ) * ((L : ℤ) ^ (2 * m - 1) * (L : ℤ) ^ (8 * m ^ 2 - 4 * m)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg hL_pos_int _)
            (pow_nonneg hL_pos_int _))
          exact hlam_sum.trans (by exact_mod_cast hL_ge)
      _ = (L : ℤ) ^ (8 * m ^ 2 - 2 * m) := by
          rw [← mul_assoc, ← pow_succ', ← pow_add]
          congr 1
          have : 4 * m ≤ 8 * m ^ 2 := by nlinarith
          omega
  have hm_pos : 2 * m ≤ 8 * m ^ 2 := by nlinarith
  have hlt_exp : 8 * m ^ 2 - 2 * m < 8 * m ^ 2 := by omega
  have hlt_pow : (L : ℤ) ^ (8 * m ^ 2 - 2 * m) < (L : ℤ) ^ (8 * m ^ 2) :=
    pow_lt_pow_right₀ (by omega) hlt_exp
  exact hsum_abs.trans_lt (hlt_pow.trans_le (by exact_mod_cast hL_pow))

private lemma exists_index_lift_erase {p m : ℕ} {x₀ : ℕ} {w : Fin m → ZMod p}
    (hw : ∀ i, w i ∈ (chirpPolySet p m).erase (chirpPolyMap p m x₀)) :
    ∃ xw : Fin m → ℕ, (∀ i, xw i ∈ (Finset.Icc 1 (chirpPolyLen p m)).erase x₀) ∧
      ∀ i, w i = chirpPolyMap p m (xw i) := by
  classical
  have hex : ∀ i, ∃ x ∈ (Finset.Icc 1 (chirpPolyLen p m)).erase x₀,
      w i = chirpPolyMap p m x := fun i ↦ by
    rcases Finset.mem_erase.mp (hw i) with ⟨hne, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hwx⟩
    exact ⟨x, Finset.mem_erase.mpr ⟨fun h ↦ hne (hwx.symm.trans (h ▸ rfl)), hx⟩, hwx.symm⟩
  exact ⟨fun i ↦ Classical.choose (hex i), fun i ↦ (Classical.choose_spec (hex i)).1,
    fun i ↦ (Classical.choose_spec (hex i)).2⟩

/-- **Shifted Quadratic Progression Dissociativity**: for every integer `m ≥ 1` and every prime
`p ≥ (2 * m)^(8 * m^2)`, `chirpPolySet p m` is reciprocally `m`-dissociative. -/
theorem isReciprocalDissociative_chirpPolySet {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (hp : (2 * m) ^ (8 * m ^ 2) ≤ p) :
    IsReciprocalDissociative (chirpPolySet p m) m := by
  classical
  obtain ⟨hL_ge, hL_pow⟩ := chirpPolyLen_bounds hm hp
  set L := chirpPolyLen p m
  have hinj := chirpPolyMap_injOn hm hp
  intro a ha u v hu hv hsum
  rcases Finset.mem_image.mp ha with ⟨x₀, hx₀, rfl⟩
  obtain ⟨xu, hxu_mem, hxu_eq⟩ := exists_index_lift_erase hu
  obtain ⟨xv, hxv_mem, hxv_eq⟩ := exists_index_lift_erase hv
  let lam : ℕ → ℤ := fun y ↦
    ((Finset.univ.filter fun i : Fin m ↦ xu i = y).card : ℤ) -
      ((Finset.univ.filter fun i : Fin m ↦ xv i = y).card : ℤ)
  let S : Finset ℕ := ((Finset.Icc 1 L).erase x₀).filter fun y ↦ lam y ≠ 0
  by_cases hS : S = ∅
  · have hfib_idx : ∀ y : ℕ,
        (Finset.univ.filter fun i : Fin m ↦ xu i = y).card =
          (Finset.univ.filter fun i : Fin m ↦ xv i = y).card := by
      intro y
      by_cases hy : y ∈ (Finset.Icc 1 L).erase x₀
      · have h0 : lam y = 0 := by
          by_contra hne
          have hmem : y ∈ S := Finset.mem_filter.mpr ⟨hy, hne⟩
          rw [hS] at hmem
          exact Finset.notMem_empty y hmem
        dsimp [lam] at h0; omega
      · have hu0 : (Finset.univ.filter fun i : Fin m ↦ xu i = y) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
            hy ((Finset.mem_filter.mp hi).2 ▸ hxu_mem i)
        have hv0 : (Finset.univ.filter fun i : Fin m ↦ xv i = y) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
            hy ((Finset.mem_filter.mp hi).2 ▸ hxv_mem i)
        rw [hu0, hv0]
    obtain ⟨σ, hσ⟩ := exists_perm_of_fiber_card_eq xu xv hfib_idx
    refine ⟨σ, funext fun i ↦ ?_⟩
    have hi_eq : xu (σ i) = xv i := congrFun hσ i
    rw [Function.comp_apply, hxu_eq (σ i), hxv_eq i, hi_eq]
  exfalso
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  have hlam_sum : (∑ y ∈ S, |lam y|) ≤ 2 * (m : ℤ) := by
    have htri : ∀ y ∈ S, |lam y| ≤
        ((Finset.univ.filter fun i : Fin m ↦ xu i = y).card : ℤ) +
          ((Finset.univ.filter fun i : Fin m ↦ xv i = y).card : ℤ) := fun y _ ↦
      (abs_sub _ _).trans (by simp)
    have hcount : ∀ f : Fin m → ℕ,
        (∑ y ∈ S, ((Finset.univ.filter fun i : Fin m ↦ f i = y).card : ℤ)) ≤ (m : ℤ) := by
      intro f; norm_cast
      have hdisj_f : (↑S : Set ℕ).PairwiseDisjoint
          (fun y ↦ Finset.univ.filter fun i : Fin m ↦ f i = y) := fun _ _ _ _ hne ↦ by
        change Disjoint _ _; rw [Finset.disjoint_left]
        exact fun i h1 h2 ↦ hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj_f]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    linarith [Finset.sum_le_sum htri, Finset.sum_add_distrib (s := S)
      (f := fun y ↦ ((Finset.univ.filter fun i : Fin m ↦ xu i = y).card : ℤ))
      (g := fun y ↦ ((Finset.univ.filter fun i : Fin m ↦ xv i = y).card : ℤ)),
      hcount xu, hcount xv]
  have hS_card : S.card ≤ 2 * m := by
    have h1 : (S.card : ℤ) ≤ ∑ y ∈ S, |lam y| := by
      rw [show (S.card : ℤ) = ∑ _y ∈ S, (1 : ℤ) by simp]
      exact Finset.sum_le_sum fun y hy ↦ Int.one_le_abs (Finset.mem_filter.mp hy).2
    omega
  have hN_dvd : (p : ℤ) ∣ polyNumTerm x₀ (L ^ (4 * m - 1)) S lam := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    set U := L ^ (4 * m - 1)
    let D₁ : ZMod p := ∏ z ∈ S, ((x₀ : ZMod p) - (z : ZMod p))
    let D₂ : ZMod p := ∏ z ∈ S, ((x₀ : ZMod p) + (z : ZMod p) + (U : ZMod p))
    have hfac : ∀ y ∈ S, chirpPolyMap p m x₀ - chirpPolyMap p m y =
        ((x₀ : ZMod p) - (y : ZMod p)) * ((x₀ : ZMod p) + (y : ZMod p) + (U : ZMod p)) := by
      intro _ _; simp only [chirpPolyMap, chirpPolyShift_def]; ring
    have hne_term : ∀ y ∈ S, chirpPolyMap p m x₀ - chirpPolyMap p m y ≠ 0 := fun y hy h0 ↦ by
      rcases Finset.mem_erase.mp (Finset.mem_filter.mp hy).1 with ⟨hyx, hyI⟩
      exact hyx (hinj hx₀ hyI (sub_eq_zero.mp h0)).symm
    have hN_cast : (polyNumTerm x₀ U S lam : ZMod p) =
        D₁ * D₂ * ∑ y ∈ S, (lam y : ZMod p) * (chirpPolyMap p m x₀ - chirpPolyMap p m y)⁻¹ := by
      dsimp only [polyNumTerm, D₁, D₂]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [← Finset.mul_prod_erase S (fun z ↦ (x₀ : ZMod p) - (z : ZMod p)) hy,
        ← Finset.mul_prod_erase S (fun z ↦ (x₀ : ZMod p) + (z : ZMod p) + (U : ZMod p)) hy]
      have hinv := mul_inv_cancel₀ (hne_term y hy)
      calc (lam y : ZMod p) * (∏ z ∈ S.erase y, ((x₀ : ZMod p) - (z : ZMod p))) *
              (∏ z ∈ S.erase y, ((x₀ : ZMod p) + (z : ZMod p) + (U : ZMod p)))
          = ((chirpPolyMap p m x₀ - chirpPolyMap p m y) *
              (chirpPolyMap p m x₀ - chirpPolyMap p m y)⁻¹) *
            ((lam y : ZMod p) * (∏ z ∈ S.erase y, ((x₀ : ZMod p) - (z : ZMod p))) *
              (∏ z ∈ S.erase y, ((x₀ : ZMod p) + (z : ZMod p) + (U : ZMod p)))) := by
            rw [hinv, one_mul]
        _ = _ := by rw [hfac y hy]; ring
    have hvanish : (∑ y ∈ S, (lam y : ZMod p) *
        (chirpPolyMap p m x₀ - chirpPolyMap p m y)⁻¹) = 0 := by
      let I_er : Finset ℕ := (Finset.Icc 1 L).erase x₀
      have hsup : (∑ y ∈ S, (lam y : ZMod p) * (chirpPolyMap p m x₀ - chirpPolyMap p m y)⁻¹) =
          ∑ y ∈ I_er, (lam y : ZMod p) * (chirpPolyMap p m x₀ - chirpPolyMap p m y)⁻¹ :=
        Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ by
          have h0 : lam y = 0 := Classical.not_not.mp fun hne ↦
            hnot (Finset.mem_filter.mpr ⟨hy, hne⟩)
          simp [h0]
      have hfiber_sum : ∀ f : Fin m → ℕ, (∀ i, f i ∈ I_er) →
          (∑ y ∈ I_er, (((Finset.univ.filter fun i : Fin m ↦ f i = y).card : ℤ) : ZMod p) *
              (chirpPolyMap p m x₀ - chirpPolyMap p m y)⁻¹) =
            ∑ i : Fin m, (chirpPolyMap p m x₀ - chirpPolyMap p m (f i))⁻¹ := by
        intro f hf
        have hpart : (Finset.univ : Finset (Fin m)) =
            I_er.biUnion fun y ↦ Finset.univ.filter fun i : Fin m ↦ f i = y := by
          ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and,
            true_iff]; exact ⟨f i, hf i, rfl⟩
        have hdisj_i : (↑I_er : Set ℕ).PairwiseDisjoint
            (fun y ↦ Finset.univ.filter fun i : Fin m ↦ f i = y) := fun _ _ _ _ hne ↦ by
          change Disjoint _ _; rw [Finset.disjoint_left]
          exact fun i h1 h2 ↦ hne ((Finset.mem_filter.mp h1).2.symm.trans
            (Finset.mem_filter.mp h2).2)
        conv_rhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj_i]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        trans ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ f i = y),
          (chirpPolyMap p m x₀ - chirpPolyMap p m y)⁻¹
        · simp
        · exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      have hu_sum : (∑ i : Fin m, (chirpPolyMap p m x₀ - chirpPolyMap p m (xu i))⁻¹) =
          ∑ i : Fin m, (chirpPolyMap p m x₀ - u i)⁻¹ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hxu_eq i]
      have hv_sum : (∑ i : Fin m, (chirpPolyMap p m x₀ - chirpPolyMap p m (xv i))⁻¹) =
          ∑ i : Fin m, (chirpPolyMap p m x₀ - v i)⁻¹ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hxv_eq i]
      rw [hsup]
      simp only [lam, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
        hfiber_sum xu hxu_mem, hfiber_sum xv hxv_mem]
      rw [hu_sum, hv_sum, hsum, sub_self]
    rw [hN_cast, hvanish, mul_zero]
  have hx₀_Icc : 1 ≤ x₀ ∧ x₀ ≤ L := Finset.mem_Icc.mp hx₀
  have hS_Icc : ∀ z ∈ S, 1 ≤ z ∧ z ≤ L ∧ z ≠ x₀ := fun z hz ↦ by
    rcases Finset.mem_erase.mp (Finset.mem_filter.mp hz).1 with ⟨hne, hI⟩
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hne⟩
  have hN_ne := polyNumTerm_ne_zero hm hL_ge hx₀_Icc hS_ne hS_Icc
    (fun z hz ↦ (Finset.mem_filter.mp hz).2) hlam_sum hS_card
  have hN_lt := polyNumTerm_abs_lt hm hL_ge hL_pow hx₀_Icc hS_Icc hlam_sum hS_card
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  exact absurd (le_abs_of_dvd_ne_zero hp_pos hN_ne hN_dvd) (not_le.mpr hN_lt)

end PolynomialProgression

section ChirpColumnsAndGaussSum

/-- Normalized quadratic chirp vector `u_{a, b}(x) = (1 / √p) e_p(a x^2 + b x)` on `ZMod p`. -/
noncomputable def chirpCol (p : ℕ) [NeZero p] (ab : ZMod p × ZMod p) (x : ZMod p) : ℂ :=
  (1 / Real.sqrt (p : ℝ) : ℂ) * ZMod.stdAddChar (ab.1 * x ^ 2 + ab.2 * x)

/-- Definitional expansion of `chirpCol`. -/
lemma chirpCol_def (p : ℕ) [NeZero p] (ab : ZMod p × ZMod p) (x : ZMod p) :
    chirpCol p ab x = (1 / Real.sqrt (p : ℝ) : ℂ) * ZMod.stdAddChar (ab.1 * x ^ 2 + ab.2 * x) :=
  rfl

/-- Matrix whose `j`-th column is the quadratic chirp vector `chirpCol p (colParam j)`. -/
noncomputable def chirpMatrix (p : ℕ) [NeZero p] {ι : Type*} (colParam : ι → ZMod p × ZMod p) :
    Matrix (ZMod p) ι ℂ :=
  Matrix.of fun x j ↦ chirpCol p (colParam j) x

/-- Definitional expansion of `chirpMatrix`. -/
lemma chirpMatrix_def (p : ℕ) [NeZero p] {ι : Type*} (colParam : ι → ZMod p × ZMod p) :
    chirpMatrix p colParam = Matrix.of fun x j ↦ chirpCol p (colParam j) x :=
  rfl

/-- Normalized quadratic Gauss-sum phase `G_p / √p` over `ZMod p`. -/
noncomputable def chirpGaussPhase (p : ℕ) [Fact p.Prime] : ℂ :=
  (1 / Real.sqrt (p : ℝ) : ℂ) *
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar

/-- Definitional expansion of `chirpGaussPhase`. -/
lemma chirpGaussPhase_def (p : ℕ) [Fact p.Prime] :
    chirpGaussPhase p = (1 / Real.sqrt (p : ℝ) : ℂ) *
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar :=
  rfl

/-- Every chirp column `chirpCol p ab` has unit Euclidean norm for `p ≥ 1`. -/
@[simp] theorem cvecL2Norm_chirpCol {p : ℕ} [NeZero p] (ab : ZMod p × ZMod p) :
    Matrix.cvecL2Norm (chirpCol p ab) = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [Matrix.cvecL2Norm_def, Matrix.cvecL2NormSq_def]
  have hterm : ∀ x : ZMod p, ‖chirpCol p ab x‖ ^ 2 = 1 / (p : ℝ) := fun x ↦ by
    rw [chirpCol, norm_mul, norm_stdAddChar, mul_one, one_div, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hp_pos.le, one_div]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one_div_cancel hp_pos.ne', Real.sqrt_one]

/-- Every `chirpMatrix p colParam` has unit-norm columns. -/
theorem isUnitNormCols_chirpMatrix {p : ℕ} [NeZero p] {ι : Type*}
    (colParam : ι → ZMod p × ZMod p) :
    (chirpMatrix p colParam).IsUnitNormCols := fun j ↦
  cvecL2Norm_chirpCol (colParam j)

/-- Chirp vectors sharing the same quadratic parameter `a` and distinct linear parameters `b₁ ≠ b₂`
are orthogonal. -/
theorem cvecInner_chirpCol_same_first {p : ℕ} [NeZero p] {a b₁ b₂ : ZMod p} (hb : b₁ ≠ b₂) :
    Matrix.cvecInner (chirpCol p (a, b₁)) (chirpCol p (a, b₂)) = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [Matrix.cvecInner_def]
  have hsum : (∑ x : ZMod p, chirpCol p (a, b₁) x * starRingEnd ℂ (chirpCol p (a, b₂) x)) =
      (1 / (p : ℂ)) * ∑ x : ZMod p, ZMod.stdAddChar (x * (b₁ - b₂)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [chirpCol, chirpCol, (starRingEnd ℂ).map_mul, conj_stdAddChar]
    have hconj_c : starRingEnd ℂ (1 / Real.sqrt (p : ℝ) : ℂ) = (1 / Real.sqrt (p : ℝ) : ℂ) := by
      simp
    rw [hconj_c]
    have hinv_sq : (1 / Real.sqrt (p : ℝ) : ℂ) * (1 / Real.sqrt (p : ℝ) : ℂ) = 1 / (p : ℂ) := by
      rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le,
        Complex.ofReal_natCast]
    have harg : (a * x ^ 2 + b₁ * x) + -(a * x ^ 2 + b₂ * x) = x * (b₁ - b₂) := by ring
    calc ((1 / Real.sqrt (p : ℝ) : ℂ) * ZMod.stdAddChar (a * x ^ 2 + b₁ * x)) *
            ((1 / Real.sqrt (p : ℝ) : ℂ) * ZMod.stdAddChar (-(a * x ^ 2 + b₂ * x)))
        = ((1 / Real.sqrt (p : ℝ) : ℂ) * (1 / Real.sqrt (p : ℝ) : ℂ)) *
            (ZMod.stdAddChar (a * x ^ 2 + b₁ * x) *
              ZMod.stdAddChar (-(a * x ^ 2 + b₂ * x))) := by ring
      _ = (1 / (p : ℂ)) * ZMod.stdAddChar (x * (b₁ - b₂)) := by
          rw [hinv_sq, ← AddChar.map_add_eq_mul, harg]
  rw [hsum, GaussSum.sum_stdAddChar_mul_eq_ite (b₁ - b₂), ite_eq_right (sub_ne_zero.mpr hb),
    mul_zero]

private lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n p]
  exact hp2

/-- For an odd prime `p`, `‖chirpGaussPhase p‖ = 1`. -/
theorem norm_chirpGaussPhase {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖chirpGaussPhase p‖ = 1 := by
  have hchar := ringChar_zmod_ne_two hp2
  let χc : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χc ≠ 1 := by
    obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hchar
    intro h1
    have happ : χc a = 1 := by
      rw [h1]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr fun h0 ↦ by
        rw [h0, quadraticChar_zero] at ha; omega)
    simp only [χc, MulChar.ringHomComp_apply, eq_intCast, ha, Int.cast_neg, Int.cast_one] at happ
    norm_num at happ
  have hχ_quad : χc.IsQuadratic := by
    intro a
    rcases quadraticChar_isQuadratic (ZMod p) a with h0 | h1 | hm1
    · left; simp [χc, h0]
    · right; left; simp [χc, h1]
    · right; right; simp [χc, hm1]
  have hsq := gaussSum_sq hχ_ne hχ_quad (ZMod.isPrimitive_stdAddChar p)
  have hneg1 : ‖χc (-1)‖ = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) with h1 | hm1
    · simp [χc, h1]
    · simp [χc, hm1]
  have hnorm_sq : ‖gaussSum χc ZMod.stdAddChar‖ ^ 2 = (p : ℝ) := by
    rw [← norm_pow, hsq, norm_mul, hneg1, one_mul, ZMod.card, Complex.norm_natCast]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hnorm_G : ‖gaussSum χc ZMod.stdAddChar‖ = Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  rw [chirpGaussPhase, norm_mul, hnorm_G, one_div, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hp_pos).ne']

/-- Evaluation of the pure quadratic exponential sum `∑ x, e_p(d * x^2)` for odd prime `p` and
`d ≠ 0` in terms of `quadraticChar` and `gaussSum`. -/
theorem sum_stdAddChar_mul_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d : ZMod p} (hd : d ≠ 0) :
    (∑ x : ZMod p, (ZMod.stdAddChar (d * x ^ 2) : ℂ)) =
      (quadraticChar (ZMod p) d : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  classical
  have hchar := ringChar_zmod_ne_two hp2
  let χc : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hpart : (Finset.univ : Finset (ZMod p)) =
      Finset.univ.biUnion fun y : ZMod p ↦ Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y := by
    ext x; simp
  have hdisj : (Set.univ : Set (ZMod p)).PairwiseDisjoint
      (fun y : ZMod p ↦ Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y) := by
    intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    exact fun x h1 h2 ↦ hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_y : (∑ x : ZMod p, (ZMod.stdAddChar (d * x ^ 2) : ℂ)) =
      ∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℂ) + 1) * ZMod.stdAddChar (d * y) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion (by simpa using hdisj)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    trans ∑ _x ∈ Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y),
      (ZMod.stdAddChar (d * y) : ℂ)
    · exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    · rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard := quadraticChar_card_sqrts hchar y
      have hset : {x : ZMod p | x ^ 2 = y}.toFinset =
          Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = y) := by
        ext x; simp
      rw [hset] at hcard
      have hcast : (((Finset.univ.filter fun x : ZMod p ↦ x ^ 2 = y).card : ℤ) : ℂ) =
          ((quadraticChar (ZMod p) y + 1 : ℤ) : ℂ) := by rw [hcard]
      simpa using hcast
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib] at hsum_y
  have hzero : (∑ y : ZMod p, (ZMod.stdAddChar (d * y) : ℂ)) = 0 := by
    have hcomm : (∑ y : ZMod p, (ZMod.stdAddChar (d * y) : ℂ)) =
        ∑ y : ZMod p, ZMod.stdAddChar (y * d) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm]
    rw [hcomm, GaussSum.sum_stdAddChar_mul_eq_ite d, ite_eq_right hd]
  rw [hzero, add_zero] at hsum_y
  rw [hsum_y]
  let du : (ZMod p)ˣ := Units.mk0 d hd
  have hshift : (∑ y : ZMod p, (quadraticChar (ZMod p) y : ℂ) * ZMod.stdAddChar (d * y)) =
      gaussSum χc (ZMod.stdAddChar.mulShift du) := by
    simp [gaussSum, χc, AddChar.mulShift_apply, du, mul_comm d]
  have hχ_quad : χc.IsQuadratic := by
    intro a
    rcases quadraticChar_isQuadratic (ZMod p) a with h0 | h1 | hm1
    · left; simp [χc, h0]
    · right; left; simp [χc, h1]
    · right; right; simp [χc, hm1]
  rw [hshift, gaussSum_mulShift_eq, hχ_quad.inv]
  rfl

/-- **Exact Quadratic Chirp Inner-Product Formula**: for an odd prime `p` and `a₁ ≠ a₂` in `ZMod p`,
`⟨u_{a₁, b₁}, u_{a₂, b₂}⟩ =
  (chirpGaussPhase p / √p) * (a₁ - a₂ | p) * e_p(-(b₁ - b₂)^2 / (4(a₁ - a₂)))`. -/
theorem cvecInner_chirpCol_of_ne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a₁ b₁ a₂ b₂ : ZMod p} (ha : a₁ ≠ a₂) :
    Matrix.cvecInner (chirpCol p (a₁, b₁)) (chirpCol p (a₂, b₂)) =
      (chirpGaussPhase p / Real.sqrt (p : ℝ)) *
        (quadraticChar (ZMod p) (a₁ - a₂) : ℂ) *
        ZMod.stdAddChar (-(b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hd : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr ha
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h4_ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2_ne h2_ne
  have h2d : 2 * (a₁ - a₂) ≠ 0 := mul_ne_zero h2_ne hd
  have h4d : 4 * (a₁ - a₂) ≠ 0 := mul_ne_zero h4_ne hd
  rw [Matrix.cvecInner_def]
  have hsum : (∑ x : ZMod p, chirpCol p (a₁, b₁) x * starRingEnd ℂ (chirpCol p (a₂, b₂) x)) =
      ((1 / (p : ℝ) : ℂ) * ZMod.stdAddChar (-(b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹)) *
        ∑ x : ZMod p, ZMod.stdAddChar ((a₁ - a₂) * (x + (b₁ - b₂) * (2 * (a₁ - a₂))⁻¹) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [chirpCol, chirpCol, (starRingEnd ℂ).map_mul, conj_stdAddChar]
    have hconj_c : starRingEnd ℂ (1 / Real.sqrt (p : ℝ) : ℂ) = (1 / Real.sqrt (p : ℝ) : ℂ) := by
      simp
    rw [hconj_c]
    have hinv_sq :
        (1 / Real.sqrt (p : ℝ) : ℂ) * (1 / Real.sqrt (p : ℝ) : ℂ) = (1 / (p : ℝ) : ℂ) := by
      rw [one_div, one_div, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le]
    have hsq_id : (a₁ * x ^ 2 + b₁ * x) + -(a₂ * x ^ 2 + b₂ * x) =
        -(b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹ +
          (a₁ - a₂) * (x + (b₁ - b₂) * (2 * (a₁ - a₂))⁻¹) ^ 2 := by
      have h4eq : (4 : ZMod p) = 2 * 2 := by ring
      field_simp [hd, h2_ne, h2d, h4d, h4eq]
      ring
    calc ((1 / Real.sqrt (p : ℝ) : ℂ) * ZMod.stdAddChar (a₁ * x ^ 2 + b₁ * x)) *
            ((1 / Real.sqrt (p : ℝ) : ℂ) * ZMod.stdAddChar (-(a₂ * x ^ 2 + b₂ * x)))
        = ((1 / Real.sqrt (p : ℝ) : ℂ) * (1 / Real.sqrt (p : ℝ) : ℂ)) *
            (ZMod.stdAddChar (a₁ * x ^ 2 + b₁ * x) *
              ZMod.stdAddChar (-(a₂ * x ^ 2 + b₂ * x))) := by ring
      _ = (1 / (p : ℝ) : ℂ) *
            (ZMod.stdAddChar (-(b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) *
              ZMod.stdAddChar ((a₁ - a₂) * (x + (b₁ - b₂) * (2 * (a₁ - a₂))⁻¹) ^ 2)) := by
          rw [hinv_sq, ← AddChar.map_add_eq_mul, hsq_id, AddChar.map_add_eq_mul]
      _ = _ := by ring
  have hshift_sum :
      (∑ x : ZMod p, ZMod.stdAddChar ((a₁ - a₂) * (x + (b₁ - b₂) * (2 * (a₁ - a₂))⁻¹) ^ 2)) =
        ∑ y : ZMod p, (ZMod.stdAddChar ((a₁ - a₂) * y ^ 2) : ℂ) :=
    Fintype.sum_bijective (fun x ↦ x + (b₁ - b₂) * (2 * (a₁ - a₂))⁻¹)
      (Equiv.addRight _).bijective _ _ fun _ ↦ rfl
  rw [hsum, hshift_sum, sum_stdAddChar_mul_sq hp2 hd, chirpGaussPhase]
  have hsqrt_ne : (Real.sqrt (p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_pos).ne'
  have hp_eq : ((p : ℝ) : ℂ) = (Real.sqrt (p : ℝ) : ℂ) * (Real.sqrt (p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_pos.le]
  rw [hp_eq]
  field_simp [hsqrt_ne]

/-- Every distinct-parameter chirp matrix over an odd prime `p` has mutual coherence bounded by
`1 / √p`. -/
theorem isCoherenceBounded_chirpMatrix {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {ι : Type*}
    {colParam : ι → ZMod p × ZMod p} (hinj : Function.Injective colParam) :
    (chirpMatrix p colParam).IsCoherenceBounded (1 / Real.sqrt (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨by positivity, fun j₁ j₂ hj ↦ ?_⟩
  have hne : colParam j₁ ≠ colParam j₂ := fun h ↦ hj (hinj h)
  change ‖Matrix.cvecInner (chirpCol p (colParam j₁)) (chirpCol p (colParam j₂))‖ ≤
    1 / Real.sqrt (p : ℝ)
  rcases h1 : colParam j₁ with ⟨a₁, b₁⟩
  rcases h2 : colParam j₂ with ⟨a₂, b₂⟩
  rw [h1, h2] at hne
  by_cases ha : a₁ = a₂
  · subst ha
    have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (Prod.mk a₁) h)
    rw [cvecInner_chirpCol_same_first hb, norm_zero]
    positivity
  · rw [cvecInner_chirpCol_of_ne hp2 ha, norm_mul, norm_mul, norm_div,
      norm_chirpGaussPhase hp2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      norm_stdAddChar, mul_one]
    have hq : ‖(quadraticChar (ZMod p) (a₁ - a₂) : ℂ)‖ = 1 := by
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr ha) with hq1 | hqm1
      · simp [hq1]
      · simp [hqm1]
    rw [hq, mul_one]

/-- **Exact Flat Inner-Product Reduction**: for an odd prime `p` and disjoint parameter subsets
`Ω₁, Ω₂ ⊆ ZMod p × ZMod p`,
`‖∑_{p₁ ∈ Ω₁} ∑_{p₂ ∈ Ω₂} ⟨u_{p₁}, u_{p₂}⟩‖ =
  (1 / √p) ‖∑_{p₁ ∈ Ω₁} ∑_{p₂ ∈ Ω₂} (p₁.1 - p₂.1 | p) e_p((p₁.2 - p₂.2)^2 / (4(p₁.1 - p₂.1)))‖`. -/
theorem norm_sum_cvecInner_chirpCol_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {Ω₁ Ω₂ : Finset (ZMod p × ZMod p)} (hdisj : Disjoint Ω₁ Ω₂) :
    ‖∑ p₁ ∈ Ω₁, ∑ p₂ ∈ Ω₂, Matrix.cvecInner (chirpCol p p₁) (chirpCol p p₂)‖ =
      (1 / Real.sqrt (p : ℝ)) *
        ‖∑ p₁ ∈ Ω₁, ∑ p₂ ∈ Ω₂,
          (quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
            ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹)‖ := by
  have hterm : ∀ p₁ ∈ Ω₁, ∀ p₂ ∈ Ω₂,
      Matrix.cvecInner (chirpCol p p₁) (chirpCol p p₂) =
        (chirpGaussPhase p / Real.sqrt (p : ℝ)) *
          starRingEnd ℂ ((quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
            ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹)) := by
    intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂
    by_cases ha : a₁ = a₂
    · subst ha
      have hne : (a₁, b₁) ≠ (a₁, b₂) := fun h ↦ Finset.disjoint_left.mp hdisj hp₁ (h ▸ hp₂)
      have hb : b₁ ≠ b₂ := fun h ↦ hne (congrArg (Prod.mk a₁) h)
      rw [cvecInner_chirpCol_same_first hb]
      simp
    · rw [cvecInner_chirpCol_of_ne hp2 ha, (starRingEnd ℂ).map_mul, map_intCast (starRingEnd ℂ),
        conj_stdAddChar]
      dsimp only
      have hneg : -((b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹) =
          -(b₁ - b₂) ^ 2 * (4 * (a₁ - a₂))⁻¹ := by ring
      rw [hneg, mul_assoc]
  have hsum : (∑ p₁ ∈ Ω₁, ∑ p₂ ∈ Ω₂, Matrix.cvecInner (chirpCol p p₁) (chirpCol p p₂)) =
      (chirpGaussPhase p / Real.sqrt (p : ℝ)) *
        starRingEnd ℂ (∑ p₁ ∈ Ω₁, ∑ p₂ ∈ Ω₂,
          (quadraticChar (ZMod p) (p₁.1 - p₂.1) : ℂ) *
            ZMod.stdAddChar ((p₁.2 - p₂.2) ^ 2 * (4 * (p₁.1 - p₂.1))⁻¹)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p₂ hp₂ ↦ hterm p₁ hp₁ p₂ hp₂
  rw [hsum, norm_mul, RCLike.norm_conj, norm_div, norm_chirpGaussPhase hp2,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Concrete non-vacuity witness verifying polynomial progression dissociativity on `ZMod 257`
(`257 ≥ 2^8`) and chirp column unit norms and coherence `1 / √5` on `ZMod 5`. -/
theorem chirpColumns_witness :
    IsReciprocalDissociative (chirpPolySet 257 1) 1 ∧
      (chirpMatrix 5 (id : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5)).IsUnitNormCols ∧
      (chirpMatrix 5 (id : ZMod 5 × ZMod 5 → ZMod 5 × ZMod 5)).IsCoherenceBounded
        (1 / Real.sqrt 5) := by
  have _ : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp257 : (2 * 1) ^ (8 * 1 ^ 2) ≤ 257 := by omega
  exact ⟨isReciprocalDissociative_chirpPolySet le_rfl hp257,
    isUnitNormCols_chirpMatrix id,
    by simpa using isCoherenceBounded_chirpMatrix (p := 5) (by decide) Function.injective_id⟩

end ChirpColumnsAndGaussSum

end FlatExponentialSum
