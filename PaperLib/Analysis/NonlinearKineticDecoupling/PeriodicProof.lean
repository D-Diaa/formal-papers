module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BallCapDecoupling

/-!
# Full-Dimension Paraboloid Decoupling and Schwartz-Space Bridge

This module bridges the critical-exponent grid-cap Bourgain–Demeter theorem
(`bourgainDemeter_paraboloid_decoupling_critical`) to separated ball-cap paraboloid decoupling
(`hasBallCapDecoupling_all_dim`) across the full exponent range `2 ≤ p < ∞`, and deduces the
canonical Schwartz-space paraboloid decoupling theorem over `paraboloidCapPartition`.

## Main declarations

* `MeasureTheory.hasBallCapDecoupling_all_dim`: full-dimension, full-range (`2 ≤ p < ∞`) separated
  ball-cap paraboloid decoupling with sharp exponent
  `max 0 ((d - 1) / 4 - (d + 1) / (2 * p)) + ε`.
* `MeasureTheory.bourgainDemeter_paraboloid_decoupling_schwartz_aux`: Schwartz-space paraboloid
  decoupling over `paraboloidCapPartition` via modular coloring and parabolic rescaling.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap RealInnerProductSpace Real

namespace MeasureTheory

section CriticalBridge

private noncomputable def euclidCongr {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin ((d - 1) + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (Nat.sub_add_cancel hd))

private lemma euclidInit_euclidCongr {d : ℕ} (hd : 1 ≤ d)
    (ξ : EuclideanSpace ℝ (Fin ((d - 1) + 1))) (i : Fin (d - 1)) :
    euclidInit (euclidCongr hd ξ) i = ξ (Fin.castSucc i) := by
  have heq : (⟨i.1, by omega⟩ : Fin d) = finCongr (Nat.sub_add_cancel hd) (Fin.castSucc i) :=
    Fin.ext rfl
  rw [euclidInit_apply, heq, euclidCongr, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp

private lemma euclidLast_euclidCongr {d : ℕ} (hd : 1 ≤ d)
    (ξ : EuclideanSpace ℝ (Fin ((d - 1) + 1))) :
    euclidLast (euclidCongr hd ξ) = ξ (Fin.last (d - 1)) := by
  have heq : (⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ : Fin d) =
      finCongr (Nat.sub_add_cancel hd) (Fin.last (d - 1)) := Fin.ext rfl
  rw [euclidLast_of_pos hd, heq, euclidCongr, LinearIsometryEquiv.piLpCongrLeft_apply]
  simp

private lemma half_cell_shift_coord {N : ℕ} (hN : 4 ≤ N) {r : ℝ} (hr : |r| ≤ 1) {b : Bool}
    (hb : b = false ↔
      1 / 4 ≤ (N : ℝ) * ((r + 2) / 5) - (Nat.floor ((N : ℝ) * ((r + 2) / 5)) : ℝ) ∧
        (N : ℝ) * ((r + 2) / 5) - (Nat.floor ((N : ℝ) * ((r + 2) / 5)) : ℝ) < 3 / 4) :
    let u : ℝ := (N : ℝ) * ((r + 2) / 5 + if b then 1 / (2 * (N : ℝ)) else 0)
    Nat.floor u < N ∧ (Nat.floor u : ℝ) + 1 / 4 ≤ u ∧ u < (Nat.floor u : ℝ) + 3 / 4 := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hr_bd := abs_le.mp hr
  let x : ℝ := (r + 2) / 5
  have hx_lo : 1 / 5 ≤ x := by dsimp only [x]; linarith
  have hx_hi : x ≤ 3 / 5 := by dsimp only [x]; linarith
  let q : ℕ := Nat.floor ((N : ℝ) * x)
  have hq_le : (q : ℝ) ≤ (N : ℝ) * x := Nat.floor_le (by nlinarith)
  have hq_lt : (N : ℝ) * x < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  let t : ℝ := (N : ℝ) * x - (q : ℝ)
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t < 1 := by dsimp only [t]; linarith
  cases b with
  | false =>
    have ht := hb.mp rfl
    have hu_eq : (N : ℝ) * (x + if false then 1 / (2 * (N : ℝ)) else 0) = (N : ℝ) * x := by simp
    dsimp only
    rw [hu_eq]
    refine ⟨(Nat.floor_lt (by nlinarith)).mpr (by nlinarith), ?_, ?_⟩
    · change (q : ℝ) + 1 / 4 ≤ (N : ℝ) * x; dsimp only [q, x]; linarith [ht.1]
    · change (N : ℝ) * x < (q : ℝ) + 3 / 4; dsimp only [q, x]; linarith [ht.2]
  | true =>
    have hnot : ¬ (1 / 4 ≤ t ∧ t < 3 / 4) := fun h ↦ Bool.noConfusion (hb.mpr h)
    have hu_eq : (N : ℝ) * (x + if true then 1 / (2 * (N : ℝ)) else 0) = (N : ℝ) * x + 1 / 2 := by
      simp only [↓reduceIte, mul_add]
      field_simp [hNpos.ne']
    dsimp only
    rw [hu_eq]
    refine ⟨(Nat.floor_lt (by nlinarith)).mpr (by nlinarith), ?_⟩
    by_cases ht_lt : t < 1 / 4
    · have hfl : Nat.floor ((N : ℝ) * x + 1 / 2) = q :=
        (Nat.floor_eq_iff (by nlinarith)).mpr ⟨by dsimp only [t] at *; linarith,
          by dsimp only [t] at *; linarith⟩
      rw [hfl]
      exact ⟨by dsimp only [t] at *; linarith, by dsimp only [t] at *; linarith⟩
    · have ht_ge : 3 / 4 ≤ t := by
        by_contra hlt; push Not at hlt; exact hnot ⟨not_lt.mp ht_lt, hlt⟩
      have hfl : Nat.floor ((N : ℝ) * x + 1 / 2) = q + 1 :=
        (Nat.floor_eq_iff (by nlinarith)).mpr ⟨by push_cast; dsimp only [t] at *; linarith,
          by push_cast; dsimp only [t] at *; linarith⟩
      rw [hfl]
      push_cast
      exact ⟨by dsimp only [t] at *; linarith, by dsimp only [t] at *; linarith⟩

private lemma mem_paraboloidCap_of_ballCap {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {δ : ℝ} (hδ0 : 0 < δ) (hN_le : (N : ℝ) * δ ^ (1 / 2 : ℝ) ≤ 1)
    {c' : EuclideanSpace ℝ (Fin (d - 1))} {k : Fin (d - 1) → Fin N}
    (hcell : ∀ i : Fin (d - 1),
      ((k i : ℕ) : ℝ) + 1 / 4 ≤ (N : ℝ) * c' i ∧ (N : ℝ) * c' i < ((k i : ℕ) : ℝ) + 3 / 4)
    {ξ : EuclideanSpace ℝ (Fin ((d - 1) + 1))}
    (hξ : euclidCongr (by omega : 1 ≤ d) ξ ∈ paraboloidBallCap d c' (δ / (5 : ℝ) ^ 2)) :
    ξ ∈ paraboloidCap (d - 1) N k := by
  have hd1 : 1 ≤ d := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [mem_paraboloidBallCap_iff] at hξ
  rw [mem_paraboloidCap_iff]
  have hsqrt : (δ / (5 : ℝ) ^ 2) ^ (1 / 2 : ℝ) = δ ^ (1 / 2 : ℝ) / 5 := by
    rw [Real.div_rpow hδ0.le (by norm_num), ← Real.rpow_natCast (5 : ℝ) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · intro i
    have hdiff : |ξ (Fin.castSucc i) - c' i| ≤ δ ^ (1 / 2 : ℝ) / 5 := by
      have h1 : |ξ (Fin.castSucc i) - c' i| = ‖(euclidInit (euclidCongr hd1 ξ) - c') i‖ := by
        rw [PiLp.sub_apply, euclidInit_euclidCongr hd1 ξ i, Real.norm_eq_abs]
      rw [h1]
      exact (PiLp.norm_apply_le _ i).trans (hξ.1.trans_eq hsqrt)
    have hNd : (N : ℝ) * |ξ (Fin.castSucc i) - c' i| ≤ 1 / 5 := by
      calc (N : ℝ) * |ξ (Fin.castSucc i) - c' i|
          ≤ (N : ℝ) * (δ ^ (1 / 2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left hdiff hNpos.le
        _ = ((N : ℝ) * δ ^ (1 / 2 : ℝ)) / 5 := by ring
        _ ≤ 1 / 5 := by linarith
    have habs := abs_le.mp (show |(N : ℝ) * (ξ (Fin.castSucc i) - c' i)| ≤ 1 / 5 by
      rwa [abs_mul, abs_of_pos hNpos])
    have hk := hcell i
    constructor
    · rw [div_le_iff₀ hNpos]; linarith [habs.1, hk.1]
    · rw [lt_div_iff₀ hNpos]; push_cast; linarith [habs.2, hk.2]
  · have hnorm_sq : ‖euclidInit (euclidCongr hd1 ξ)‖ ^ 2 =
        ∑ i : Fin (d - 1), (ξ (Fin.castSucc i)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [euclidInit_euclidCongr hd1 ξ i, Real.norm_eq_abs, sq_abs]
    rw [euclidLast_euclidCongr hd1 ξ, hnorm_sq] at hξ
    have hδ_le : δ ≤ ((N : ℝ)⁻¹) ^ 2 := by
      have hsq : ((N : ℝ) * δ ^ (1 / 2 : ℝ)) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (by positivity) hN_le 2
      have hδsq : (δ ^ (1 / 2 : ℝ)) ^ 2 = δ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]; norm_num
      rw [mul_pow, hδsq, one_pow] at hsq
      rw [inv_pow, le_inv_comm₀ hδ0 (by positivity), ← one_div, le_div_iff₀ hδ0]
      exact hsq
    exact hξ.2.trans (by linarith)

private lemma card_cell_le {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    {δ : ℝ} (hN_gt : 1 < 2 * (N : ℝ) * δ ^ (1 / 2 : ℝ))
    (c₀ : EuclideanSpace ℝ (Fin (d - 1)))
    (T : Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hsep : ∀ c₁ ∈ T, ∀ c₂ ∈ T, c₁ ≠ c₂ → 4 * δ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖)
    (k : Fin (d - 1) → Fin N)
    (hcell : ∀ c ∈ T, ∀ i : Fin (d - 1),
      ((k i : ℕ) : ℝ) / (N : ℝ) ≤ ((5 : ℝ)⁻¹ • (c - c₀)) i ∧
        ((5 : ℝ)⁻¹ • (c - c₀)) i ≤ (((k i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)) :
    T.card ≤ (10 * d ^ 2 + 2) ^ (d - 1) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p : EuclideanSpace ℝ (Fin (d - 1)) := WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ) / (N : ℝ)
  let ψ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun c ↦ (5 : ℝ)⁻¹ • (c - c₀) - p
  have hψ_inj : Function.Injective ψ := fun c₁ c₂ h ↦ by
    have h1 : (5 : ℝ)⁻¹ • (c₁ - c₀) = (5 : ℝ)⁻¹ • (c₂ - c₀) := sub_left_inj.mp h
    have h2 : c₁ - c₀ = c₂ - c₀ := by
      have := congrArg ((5 : ℝ) • ·) h1
      simpa [smul_smul] using this
    exact sub_left_inj.mp h2
  have hball : ∀ y ∈ T.image ψ, ‖y‖ ≤ (d : ℝ) / (N : ℝ) := by
    intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    have hsq : ‖ψ c‖ ^ 2 ≤ ((d : ℝ) / (N : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin (d - 1), ‖ψ c i‖ ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := fun i ↦ by
        have hi := hcell c hc i
        rw [Real.norm_eq_abs, sq_abs]
        have hlo : 0 ≤ ψ c i := by
          change 0 ≤ ((5 : ℝ)⁻¹ • (c - c₀)) i - ((k i : ℕ) : ℝ) / (N : ℝ)
          linarith [hi.1]
        have hhi : ψ c i ≤ 1 / (N : ℝ) := by
          change ((5 : ℝ)⁻¹ • (c - c₀)) i - ((k i : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ)
          have h1 : (((k i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) =
              ((k i : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by push_cast; ring
          linarith [hi.2]
        exact pow_le_pow_left₀ hlo hhi 2
      calc ∑ i : Fin (d - 1), ‖ψ c i‖ ^ 2
          ≤ ∑ _i : Fin (d - 1), (1 / (N : ℝ)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = ((d - 1 : ℕ) : ℝ) * (1 / (N : ℝ)) ^ 2 := by simp
        _ ≤ ((d : ℝ) ^ 2) * (1 / (N : ℝ)) ^ 2 := by
            gcongr
            have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
            have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
            nlinarith
        _ = ((d : ℝ) / (N : ℝ)) ^ 2 := by ring
    nlinarith [norm_nonneg (ψ c), div_nonneg (Nat.cast_nonneg (α := ℝ) d) hNpos.le]
  have hsep' : ∀ y₁ ∈ T.image ψ, ∀ y₂ ∈ T.image ψ, y₁ ≠ y₂ →
      2 / (5 * (N : ℝ)) ≤ ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hy₂
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg ψ h)
    have hsub : ψ c₁ - ψ c₂ = (5 : ℝ)⁻¹ • (c₁ - c₂) := by
      simp only [ψ, sub_sub_sub_cancel_right, ← smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < (5 : ℝ)⁻¹)]
    have h1 : 1 / (2 * (N : ℝ)) < δ ^ (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have h2 := hsep c₁ hc₁ c₂ hc₂ hc_ne
    calc 2 / (5 * (N : ℝ)) = (5 : ℝ)⁻¹ * (4 * (1 / (2 * (N : ℝ)))) := by ring
      _ ≤ (5 : ℝ)⁻¹ * (4 * δ ^ (1 / 2 : ℝ)) := by gcongr
      _ ≤ (5 : ℝ)⁻¹ * ‖c₁ - c₂‖ := by gcongr
  have hcard := card_le_of_separated (by positivity : (0 : ℝ) ≤ (d : ℝ) / (N : ℝ))
    (by positivity : (0 : ℝ) < 2 / (5 * (N : ℝ))) hball hsep'
  rw [Finset.card_image_of_injective T hψ_inj] at hcard
  have hratio : 2 * ((d : ℝ) / (N : ℝ)) * (((d - 1 : ℕ) : ℝ) + 1) / (2 / (5 * (N : ℝ))) =
      ((5 * d ^ 2 : ℕ) : ℝ) := by
    have hd_sub : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; simp
    rw [hd_sub]
    push_cast
    field_simp [hNpos.ne']
  rw [hratio, Nat.ceil_natCast] at hcard
  simpa [show 2 * (5 * d ^ 2) + 2 = 10 * d ^ 2 + 2 by ring] using hcard

private lemma hasBallCapDecoupling_critical {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      HasBallCapDecoupling d (paraboloidCriticalExponent (d - 1)) δ
        (ENNReal.ofReal (C * δ ^ (-ε))) := by
  classical
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d - 1 := by omega
  let pc : ℝ≥0∞ := paraboloidCriticalExponent (d - 1)
  have hpc1 : (1 : ℝ≥0∞) ≤ pc := le_trans one_le_two (two_lt_paraboloidCriticalExponent hd1).le
  obtain ⟨C_bd, hbd⟩ := bourgainDemeter_paraboloid_decoupling_critical hd1 hε
  let M_cell : ℕ := (10 * d ^ 2 + 2) ^ (d - 1)
  let C_triv : ℝ :=
    ((((d : ℝ) + 4) ^ (d - 1)) * (1 / 16 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ)
  let C_small : ℝ :=
    ((2 ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (M_cell : ℝ) ^ (1 / 2 : ℝ) * ((C_bd : ℝ) + 1)
  let C : ℝ := max C_triv C_small
  have hC_pos : 0 < C := lt_of_lt_of_le (by dsimp only [C_triv]; positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun δ hδ0 hδ1 ↦ ?_⟩
  by_cases hδ16 : 1 / 16 ≤ δ
  · refine (hasBallCapDecoupling_trivial hpc1 hδ0 hδ1).mono ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : δ ^ (-((d - 1 : ℕ) : ℝ) / 2) ≤ (1 / 16 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hδ16
        (by have : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    have htriv : ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ) ≤
        C_triv :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity))
        (by norm_num)
    have hge1 : (1 : ℝ) ≤ δ ^ (-ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
    calc ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ)
        ≤ C_triv := htriv
      _ ≤ C := le_max_left _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * δ ^ (-ε) := by gcongr
  · push Not at hδ16
    have hsqrt_pos : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
    have hsqrt_lt : δ ^ (1 / 2 : ℝ) < 1 / 4 := by
      have hsq : (δ ^ (1 / 2 : ℝ)) ^ 2 = δ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]; norm_num
      nlinarith [hsqrt_pos]
    let N : ℕ := Nat.floor (1 / δ ^ (1 / 2 : ℝ))
    have hN4 : 4 ≤ N := Nat.le_floor (by rw [le_div_iff₀ hsqrt_pos]; linarith)
    have hN1 : 1 ≤ N := by omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_le : (N : ℝ) * δ ^ (1 / 2 : ℝ) ≤ 1 :=
      (le_div_iff₀ hsqrt_pos).mp (Nat.floor_le (by positivity))
    have hN_gt : 1 < 2 * (N : ℝ) * δ ^ (1 / 2 : ℝ) := by
      have h1 : 1 / δ ^ (1 / 2 : ℝ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : 1 < ((N : ℝ) + 1) * δ ^ (1 / 2 : ℝ) := (div_lt_iff₀ hsqrt_pos).mp h1
      have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith
    have hN_eps : (N : ℝ) ^ (2 * ε) ≤ δ ^ (-ε) := by
      have hN_le' : (N : ℝ) ≤ δ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hδ0.le, ← one_div]
        exact Nat.floor_le (by positivity)
      calc (N : ℝ) ^ (2 * ε) ≤ (δ ^ (-(1 / 2 : ℝ))) ^ (2 * ε) :=
            Real.rpow_le_rpow hNpos.le hN_le' (by positivity)
        _ = δ ^ (-ε) := by rw [← Real.rpow_mul hδ0.le]; congr 1; ring
    intro S hS f hf
    let σ : ℝ := 5
    have hσ : 0 < σ := by norm_num
    let U := euclidCongr (by omega : 1 ≤ d)
    let bOf : EuclideanSpace ℝ (Fin (d - 1)) → (Fin (d - 1) → Bool) := fun c i ↦
      if 1 / 4 ≤ (N : ℝ) * ((c i + 2) / 5) - (Nat.floor ((N : ℝ) * ((c i + 2) / 5)) : ℝ) ∧
        (N : ℝ) * ((c i + 2) / 5) - (Nat.floor ((N : ℝ) * ((c i + 2) / 5)) : ℝ) < 3 / 4
      then false else true
    let c₀ : (Fin (d - 1) → Bool) → EuclideanSpace ℝ (Fin (d - 1)) := fun b ↦
      WithLp.toLp 2 fun i ↦ -(2 : ℝ) - if b i then (5 : ℝ) / (2 * (N : ℝ)) else 0
    have hshift_apply : ∀ (b : Fin (d - 1) → Bool) (c : EuclideanSpace ℝ (Fin (d - 1)))
        (i : Fin (d - 1)),
        (σ⁻¹ • (c - c₀ b)) i = (c i + 2) / 5 + if b i then 1 / (2 * (N : ℝ)) else 0 := by
      intro b c i
      simp only [σ, c₀, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      split_ifs <;> ring
    let S_b : (Fin (d - 1) → Bool) → Finset (EuclideanSpace ℝ (Fin (d - 1))) :=
      fun b ↦ S.filter fun c ↦ bOf c = b
    let fac : ℝ≥0∞ :=
      ENNReal.ofReal (σ⁻¹ ^ (d + 1)) * ENNReal.ofReal (σ ^ (d + 1)) ^ (1 / pc).toReal
    have hfac0 : fac ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
    have hfac_top : fac ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
    have hshift_bd : ∀ b : Fin (d - 1) → Bool,
        eLpNorm (fun x ↦ ∑ c ∈ S_b b, f c x) pc volume ≤
          (C_bd : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) * (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            finsetL2Norm (S_b b)
              (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) := by
      intro b
      let cellOf : EuclideanSpace ℝ (Fin (d - 1)) → (Fin (d - 1) → Fin N) := fun c i ↦
        if hlt : Nat.floor ((N : ℝ) * (σ⁻¹ • (c - c₀ b)) i) < N then
          ⟨Nat.floor ((N : ℝ) * (σ⁻¹ • (c - c₀ b)) i), hlt⟩
        else ⟨0, hN1⟩
      have hcell_prop : ∀ c ∈ S_b b, ∀ i : Fin (d - 1),
          ((cellOf c i : ℕ) : ℝ) + 1 / 4 ≤ (N : ℝ) * (σ⁻¹ • (c - c₀ b)) i ∧
            (N : ℝ) * (σ⁻¹ • (c - c₀ b)) i < ((cellOf c i : ℕ) : ℝ) + 3 / 4 := by
        intro c hc i
        have hcS : c ∈ S := (Finset.mem_filter.mp hc).1
        have hcb : bOf c = b := (Finset.mem_filter.mp hc).2
        have hr : |c i| ≤ 1 := by
          simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le c i).trans (hS.1 c hcS)
        have hbi : b i = false ↔
            1 / 4 ≤ (N : ℝ) * ((c i + 2) / 5) - (Nat.floor ((N : ℝ) * ((c i + 2) / 5)) : ℝ) ∧
              (N : ℝ) * ((c i + 2) / 5) - (Nat.floor ((N : ℝ) * ((c i + 2) / 5)) : ℝ) < 3 / 4 := by
          rw [← hcb]; dsimp only [bOf]
          split_ifs with h
          · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
          · exact ⟨False.elim, fun h1 ↦ absurd h1 h⟩
        have hhalf := half_cell_shift_coord hN4 hr hbi
        dsimp only at hhalf
        rw [← hshift_apply b c i] at hhalf
        simp only [cellOf, hhalf.1, ↓reduceDIte]
        exact ⟨hhalf.2.1, hhalf.2.2⟩
      let hZoom : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
        fun c ↦ parabolicZoomIn hd0 (c₀ b) hσ (f c)
      let hU : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin ((d - 1) + 1)) → ℂ :=
        fun c ↦ (hZoom c : EuclideanSpace ℝ (Fin d) → ℂ) ∘ U
      let G : (Fin (d - 1) → Fin N) → EuclideanSpace ℝ (Fin ((d - 1) + 1)) → ℂ := fun k ↦
        ∑ c ∈ (S_b b).filter (fun c ↦ cellOf c = k), hU c
      have hG_memLp : ∀ k ∈ (Finset.univ : Finset (Fin (d - 1) → Fin N)),
          MemLp (G k) pc volume := by
        intro k _
        have hG_eq : G k = ((∑ c ∈ (S_b b).filter (fun c ↦ cellOf c = k), hZoom c :
            𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ∘ U := by
          ext x; simp [G, hU]
        rw [hG_eq]
        exact ((∑ c ∈ (S_b b).filter (fun c ↦ cellOf c = k), hZoom c).memLp pc
          volume).comp_measurePreserving U.measurePreserving
      have hG_supp : ∀ k ∈ (Finset.univ : Finset (Fin (d - 1) → Fin N)),
          G k ∈ fourierSupportedIn (paraboloidCap (d - 1) N k) := by
        intro k _
        refine sum_mem_fourierSupportedIn fun c hc ↦ ?_
        have hcb : c ∈ S_b b := (Finset.mem_filter.mp hc).1
        have hck : cellOf c = k := (Finset.mem_filter.mp hc).2
        refine ⟨memLp_one_iff_integrable.mp
          (((hZoom c).memLp 1 volume).comp_measurePreserving U.measurePreserving), fun ξ hξ ↦ ?_⟩
        rw [show 𝓕 (hU c) ξ = (𝓕 (hZoom c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (U ξ) by
          rw [SchwartzMap.fourier_coe]; exact Real.fourier_comp_linearIsometry U _ ξ,
          fourier_parabolicZoomIn_apply hd0 (c₀ b) hσ (f c) (U ξ)]
        by_contra hne
        have hmem_cap : parabolicAffineInv hd0 (c₀ b) hσ (U ξ) ∈ paraboloidBallCap d c δ :=
          hf c (Finset.mem_filter.mp hcb).1 (subset_tsupport _ hne)
        have hmem_res : U ξ ∈ paraboloidBallCap d (σ⁻¹ • (c - c₀ b)) (δ / σ ^ 2) := by
          have hiff := mem_paraboloidBallCap_parabolicAffine_iff hd0 (c₀ b) c hσ hδ0
            (parabolicAffineInv hd0 (c₀ b) hσ (U ξ))
          simpa using hiff.mpr hmem_cap
        exact hξ (mem_paraboloidCap_of_ballCap hd hN1 hδ0 hN_le
          (fun i ↦ hck ▸ hcell_prop c hcb i) hmem_res)
      have hdec := hbd N hN1 G hG_memLp hG_supp
      have hlhs : eLpNorm (∑ k : Fin (d - 1) → Fin N, G k) pc volume =
          fac * eLpNorm (fun x ↦ ∑ c ∈ S_b b, f c x) pc volume := by
        have hsum_eq : (∑ k : Fin (d - 1) → Fin N, G k) =
            ((parabolicZoomIn hd0 (c₀ b) hσ (∑ c ∈ S_b b, f c) :
              𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) ∘ U := by
          ext x
          simp only [G, hU, Finset.sum_apply, Function.comp_apply, map_sum, sum_apply]
          exact Finset.sum_fiberwise_of_maps_to (g := cellOf) (fun _ _ ↦ Finset.mem_univ _) _
        have hf_eq : (fun x ↦ ∑ c ∈ S_b b, f c x) =
            ((∑ c ∈ S_b b, f c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) := by ext x; simp
        rw [hsum_eq, eLpNorm_comp_measurePreserving
          (parabolicZoomIn hd0 (c₀ b) hσ (∑ c ∈ S_b b, f c)).continuous.aestronglyMeasurable
          U.measurePreserving, eLpNorm_parabolicZoomIn hd0 (c₀ b) hσ pc, hf_eq]
      have hrhs_k : ∀ k : Fin (d - 1) → Fin N,
          eLpNorm (G k) pc volume ≤
            (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) * fac *
              finsetL2Norm ((S_b b).filter (fun c ↦ cellOf c = k))
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) := by
        intro k
        let T := (S_b b).filter (fun c ↦ cellOf c = k)
        have hT_card : T.card ≤ M_cell := card_cell_le hd hN1 hN_gt (c₀ b) T
          (fun c₁ hc₁ c₂ hc₂ hne ↦ hS.2 c₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).1
            c₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).1 hne) k
          (fun c hc i ↦ by
            have hp := (Finset.mem_filter.mp hc).2 ▸ hcell_prop c (Finset.mem_filter.mp hc).1 i
            constructor
            · rw [div_le_iff₀ hNpos]; linarith [hp.1]
            · rw [le_div_iff₀ hNpos]; push_cast; linarith [hp.2])
        have hU_norm : ∀ c, eLpNorm (hU c) pc volume =
            fac * eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume := fun c ↦ by
          rw [eLpNorm_comp_measurePreserving (hZoom c).continuous.aestronglyMeasurable
            U.measurePreserving, eLpNorm_parabolicZoomIn hd0 (c₀ b) hσ pc]
        calc eLpNorm (G k) pc volume
            ≤ ∑ c ∈ T, eLpNorm (hU c) pc volume := eLpNorm_sum_le hpc1
          _ ≤ (T.card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
                finsetL2Norm T (fun c ↦ eLpNorm (hU c) pc volume) :=
              sum_le_sqrt_card_mul_finsetL2Norm T _
          _ ≤ (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) *
                finsetL2Norm T (fun c ↦ fac * eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc
                  volume) := by
              simp_rw [hU_norm]
              gcongr
          _ = (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) * fac *
                finsetL2Norm T
                  (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) := by
              rw [finsetL2Norm_const_mul]; dsimp only [fac]; ring
      have hmix_le : finsetLpMixedNorm Finset.univ 2 pc G volume ≤
          (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) * fac *
            finsetL2Norm (S_b b)
              (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) := by
        rw [finsetLpMixedNorm_of_ne_zero_of_ne_top _ two_ne_zero ENNReal.ofNat_ne_top]
        simp only [show (2 : ℝ≥0∞).toReal = 2 by simp, ENNReal.rpow_two]
        change finsetL2Norm Finset.univ (fun k ↦ eLpNorm (G k) pc volume) ≤ _
        calc finsetL2Norm Finset.univ (fun k ↦ eLpNorm (G k) pc volume)
            ≤ finsetL2Norm Finset.univ (fun k ↦
                (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) * fac *
                  finsetL2Norm ((S_b b).filter (fun c ↦ cellOf c = k))
                    (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume)) :=
              finsetL2Norm_mono fun k _ ↦ hrhs_k k
          _ = (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) * fac *
                finsetL2Norm Finset.univ (fun k ↦
                  finsetL2Norm ((S_b b).filter (fun c ↦ cellOf c = k))
                    (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume)) :=
              finsetL2Norm_const_mul _ _ _
          _ = (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) * fac *
                finsetL2Norm (S_b b)
                  (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) := by
              congr 1
              simp only [finsetL2Norm_def]
              congr 1
              have hsq : ∀ k : Fin (d - 1) → Fin N,
                  ((∑ c ∈ (S_b b).filter (fun c ↦ cellOf c = k),
                    eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume ^ 2) ^
                      (1 / 2 : ℝ)) ^ 2 =
                  ∑ c ∈ (S_b b).filter (fun c ↦ cellOf c = k),
                    eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume ^ 2 := fun k ↦ by
                rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
              simp_rw [hsq]
              exact Finset.sum_fiberwise_of_maps_to (g := cellOf) (fun _ _ ↦ Finset.mem_univ _) _
      have hcomb := hdec.trans (mul_le_mul_right hmix_le _)
      rw [hlhs] at hcomb
      have hrearr : (C_bd : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) *
            ((M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) * fac *
              finsetL2Norm (S_b b) (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc
                volume)) =
          fac * ((C_bd : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) *
            (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            finsetL2Norm (S_b b) (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc
              volume)) := by ring
      rw [hrearr] at hcomb
      exact (ENNReal.mul_le_mul_iff_right hfac0 hfac_top).mp hcomb
    have hsplit : (fun x ↦ ∑ c ∈ S, f c x) =
        ∑ b : Fin (d - 1) → Bool, fun x ↦ ∑ c ∈ S_b b, f c x := by
      ext x
      simp only [Finset.sum_apply]
      exact (Finset.sum_fiberwise_of_maps_to (g := bOf) (fun _ _ ↦ Finset.mem_univ _) _).symm
    have hL2_shifts : finsetL2Norm (Finset.univ : Finset (Fin (d - 1) → Bool))
        (fun b ↦ finsetL2Norm (S_b b)
          (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume)) =
        finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) := by
      simp only [finsetL2Norm_def]
      congr 1
      have hsq : ∀ b : Fin (d - 1) → Bool,
          ((∑ c ∈ S_b b, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume ^ 2) ^
            (1 / 2 : ℝ)) ^ 2 =
          ∑ c ∈ S_b b, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume ^ 2 := fun b ↦ by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      simp_rw [hsq]
      exact Finset.sum_fiberwise_of_maps_to (g := bOf) (fun _ _ ↦ Finset.mem_univ _) _
    have hcard_bool : (Finset.univ : Finset (Fin (d - 1) → Bool)).card = 2 ^ (d - 1) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    calc eLpNorm (fun x ↦ ∑ c ∈ S, f c x) pc volume
        ≤ ∑ b : Fin (d - 1) → Bool, eLpNorm (fun x ↦ ∑ c ∈ S_b b, f c x) pc volume := by
          rw [hsplit]; exact eLpNorm_sum_le hpc1
      _ ≤ ∑ b : Fin (d - 1) → Bool,
            (C_bd : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) * (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              finsetL2Norm (S_b b)
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) :=
          Finset.sum_le_sum fun b _ ↦ hshift_bd b
      _ = ((C_bd : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) * (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ)) *
            ∑ b : Fin (d - 1) → Bool,
              finsetL2Norm (S_b b)
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_bd : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) * (M_cell : ℝ≥0∞) ^ (1 / 2 : ℝ)) *
            (((Finset.univ : Finset (Fin (d - 1) → Bool)).card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
              finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume)) := by
          gcongr
          rw [← hL2_shifts]
          exact sum_le_sqrt_card_mul_finsetL2Norm Finset.univ _
      _ ≤ ENNReal.ofReal (C * δ ^ (-ε)) *
            finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) pc volume) := by
          rw [← mul_assoc, hcard_bool]
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast (M_cell),
            ← ENNReal.ofReal_natCast (2 ^ (d - 1)),
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg C_bd),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hC_ge : C_small ≤ C := le_max_right _ _
          have h1 : (C_bd : ℝ) ≤ (C_bd : ℝ) + 1 := by linarith
          calc (C_bd : ℝ) * (N : ℝ) ^ (2 * ε) * (M_cell : ℝ) ^ (1 / 2 : ℝ) *
                ((2 ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
              = (((2 ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (M_cell : ℝ) ^ (1 / 2 : ℝ) *
                  (C_bd : ℝ)) * (N : ℝ) ^ (2 * ε) := by ring
            _ ≤ C_small * δ ^ (-ε) :=
                mul_le_mul (by dsimp only [C_small]; gcongr) hN_eps (by positivity) (by positivity)
            _ ≤ C * δ ^ (-ε) := by gcongr

end CriticalBridge

section AllDimensions

/-- **Full-dimension, full-range Bourgain–Demeter separated ball-cap paraboloid decoupling**:
for every `d ≥ 2`, `2 ≤ p < ∞`, and `ε > 0`, there exists `C > 0` such that separated ball-cap
decoupling holds at all scales `δ ∈ (0, 1]` with sharp exponent
`max 0 ((d - 1) / 4 - (d + 1) / (2 * p)) + ε`. -/
theorem hasBallCapDecoupling_all_dim :
    ∀ {d : ℕ}, 2 ≤ d → ∀ {p : ℝ}, 2 ≤ p → ∀ {ε : ℝ}, 0 < ε →
      ∃ C > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        HasBallCapDecoupling d (ENNReal.ofReal p) δ
          (ENNReal.ofReal (C * δ ^ (-(max 0 (((d : ℝ) - 1) / 4 -
            ((d : ℝ) + 1) / (2 * p)) + ε)))) := by
  intro d hd p hp ε hε
  exact hasBallCapDecoupling_full_range_of_critical hd
    (fun _ hε' ↦ hasBallCapDecoupling_critical hd hε') hp hε

end AllDimensions

section SchwartzBridge

private lemma nat_abs_sub_ge_of_mod_eq {a b m : ℕ} (hne : a ≠ b) (hmod : a % m = b % m) :
    (m : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : m ∣ (b - a) := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    have hge : m ≤ b - a := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    have hgeR : (m : ℝ) + (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show m + a ≤ b by omega)
    have hltR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]
    linarith
  · have hdvd : m ∣ (a - b) := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
    have hge : m ≤ a - b := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
    have hgeR : (m : ℝ) + (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show m + b ≤ a by omega)
    have hgtR : (b : ℝ) < (a : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]
    linarith

private noncomputable def paraboloidCubeCenter (d : ℕ) (δ : ℝ)
    (m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))) :
    EuclideanSpace ℝ (Fin (d - 1)) :=
  let M : ℝ := (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)
  WithLp.toLp 2 fun i ↦ (((m i : ℕ) : ℝ) + 1 / 2 - M) * δ ^ (1 / 2 : ℝ)

private lemma paraboloidCubeCenter_apply (d : ℕ) (δ : ℝ)
    (m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))) (i : Fin (d - 1)) :
    paraboloidCubeCenter d δ m i =
      (((m i : ℕ) : ℝ) + 1 / 2 - (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ) := rfl

private lemma paraboloidCubeCenter_mem {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))) :
    paraboloidCubeCenter d δ m ∈ paraboloidFreqCube d δ m := by
  have hsqrt : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  intro i
  rw [paraboloidCubeCenter_apply]
  constructor <;> nlinarith

private lemma paraboloidFreqCube_inj {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) :
    Function.Injective (paraboloidFreqCube d δ) := by
  have hsqrt : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  intro m₁ m₂ heq
  have hmem : paraboloidCubeCenter d δ m₁ ∈ paraboloidFreqCube d δ m₂ :=
    heq ▸ paraboloidCubeCenter_mem hδ0 m₁
  funext i
  have hi := mem_paraboloidFreqCube_iff.mp hmem i
  rw [paraboloidCubeCenter_apply] at hi
  have hlt1 : ((m₂ i : ℕ) : ℝ) < ((m₁ i : ℕ) : ℝ) + 1 := by nlinarith [hi.1, hsqrt]
  have hlt2 : ((m₁ i : ℕ) : ℝ) < ((m₂ i : ℕ) : ℝ) + 1 := by nlinarith [hi.2, hsqrt]
  have hn1 : (m₂ i : ℕ) < (m₁ i : ℕ) + 1 := by exact_mod_cast hlt1
  have hn2 : (m₁ i : ℕ) < (m₂ i : ℕ) + 1 := by exact_mod_cast hlt2
  exact Fin.ext (by omega)

private lemma paraboloidCubeCenter_inj {d : ℕ} {δ : ℝ} (hδ0 : 0 < δ) :
    Function.Injective (paraboloidCubeCenter d δ) := by
  have hsqrt : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  intro m₁ m₂ heq
  funext i
  have hi : paraboloidCubeCenter d δ m₁ i = paraboloidCubeCenter d δ m₂ i :=
    congrArg (fun v ↦ v i) heq
  rw [paraboloidCubeCenter_apply, paraboloidCubeCenter_apply] at hi
  have hreal : ((m₁ i : ℕ) : ℝ) = ((m₂ i : ℕ) : ℝ) := by
    have h1 := mul_right_cancel₀ hsqrt.ne' hi; linarith
  exact Fin.ext (by exact_mod_cast hreal)

private lemma paraboloidCubeCenter_norm_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    {M : ℕ} (hM : δ ^ (-(1 / 2 : ℝ)) = (M : ℝ))
    (m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))) :
    ‖paraboloidCubeCenter d δ m‖ ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsqrt : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  have hM_mul : (M : ℝ) * δ ^ (1 / 2 : ℝ) = 1 := by
    rw [← hM, ← Real.rpow_add hδ0]; norm_num
  have hfloor : Nat.floor (δ ^ (-(1 / 2 : ℝ))) = M := by rw [hM, Nat.floor_natCast]
  have hfloorR : (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ) = (M : ℝ) := by exact_mod_cast hfloor
  have hσ_sq : ((d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (d : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]; norm_num
  have hsq : ‖paraboloidCubeCenter d δ m‖ ^ 2 ≤ ((d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hσ_sq]
    have hcoord : ∀ i : Fin (d - 1), ‖paraboloidCubeCenter d δ m i‖ ^ 2 ≤ 1 := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs, paraboloidCubeCenter_apply, hfloorR]
      have hlt : (m i : ℕ) < 2 * M := by rw [← hfloor]; exact (m i).isLt
      have hm_le : ((m i : ℕ) : ℝ) + 1 ≤ 2 * (M : ℝ) := by
        exact_mod_cast (show (m i : ℕ) + 1 ≤ 2 * M by omega)
      have hlo : -(1 : ℝ) ≤ (((m i : ℕ) : ℝ) + 1 / 2 - (M : ℝ)) * δ ^ (1 / 2 : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (m i : ℕ), hsqrt, hM_mul]
      have hhi : (((m i : ℕ) : ℝ) + 1 / 2 - (M : ℝ)) * δ ^ (1 / 2 : ℝ) ≤ 1 := by
        nlinarith [hsqrt, hM_mul, hm_le]
      nlinarith
    calc ∑ i : Fin (d - 1), ‖paraboloidCubeCenter d δ m i‖ ^ 2
        ≤ ∑ _i : Fin (d - 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((d - 1 : ℕ) : ℝ) := by simp
      _ ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
  nlinarith [norm_nonneg (paraboloidCubeCenter d δ m), Real.rpow_pos_of_pos hd_pos (1 / 2 : ℝ)]

private lemma paraboloidCapNbhd_subset_ballCap {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (m : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))) :
    paraboloidCapNbhd d δ (paraboloidFreqCube d δ m) ⊆
      paraboloidBallCap d (paraboloidCubeCenter d δ m) ((d : ℝ) * δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hsqrt : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  have hδ'_pos : 0 < (d : ℝ) * δ := mul_pos hd_pos hδ0
  intro ζ hζ
  rw [mem_paraboloidCapNbhd_iff] at hζ
  rw [mem_paraboloidBallCap_iff]
  refine ⟨?_, hζ.2.trans (by nlinarith [hd_ge1, hδ0])⟩
  have hsq : ‖euclidInit ζ - paraboloidCubeCenter d δ m‖ ^ 2 ≤ (d : ℝ) * δ := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin (d - 1),
        ‖(euclidInit ζ - paraboloidCubeCenter d δ m) i‖ ^ 2 ≤ δ := fun i ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, paraboloidCubeCenter_apply]
      have hi := mem_paraboloidFreqCube_iff.mp hζ.1 i
      have habs : |euclidInit ζ i - (((m i : ℕ) : ℝ) + 1 / 2 -
          (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ)| ≤
          (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith [hi.1, hi.2, hsqrt]
      have hsq1 : (euclidInit ζ i - (((m i : ℕ) : ℝ) + 1 / 2 -
          (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ)) ^ 2 ≤
          ((1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hδ_sq : (δ ^ (1 / 2 : ℝ)) ^ 2 = δ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ0.le]; norm_num
      nlinarith [hδ_sq]
    calc ∑ i : Fin (d - 1), ‖(euclidInit ζ - paraboloidCubeCenter d δ m) i‖ ^ 2
        ≤ ∑ _i : Fin (d - 1), δ := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((d - 1 : ℕ) : ℝ) * δ := by simp
      _ ≤ (d : ℝ) * δ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.sub_le d 1) hδ0.le
  have hδ'_sq : (((d : ℝ) * δ) ^ (1 / 2 : ℝ)) ^ 2 = (d : ℝ) * δ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hδ'_pos.le]; norm_num
  nlinarith [norm_nonneg (euclidInit ζ - paraboloidCubeCenter d δ m),
    Real.rpow_pos_of_pos hδ'_pos (1 / 2 : ℝ), hδ'_sq]

private lemma paraboloidCubeCenter_sep_of_mod_eq {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    {m₁ m₂ : Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))}
    (hne : m₁ ≠ m₂) (hmod : ∀ i, (m₁ i : ℕ) % (4 * d + 1) = (m₂ i : ℕ) % (4 * d + 1)) :
    4 * ((d : ℝ) * δ) ^ (1 / 2 : ℝ) ≤
      ‖paraboloidCubeCenter d δ m₁ - paraboloidCubeCenter d δ m₂‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hsqrt : 0 < δ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hδ0 _
  have hex_i : ∃ i : Fin (d - 1), m₁ i ≠ m₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi_ne⟩ := hex_i
  have hnat_ne : (m₁ i : ℕ) ≠ (m₂ i : ℕ) := fun h ↦ hi_ne (Fin.ext h)
  have hdiff_ge : ((4 * d + 1 : ℕ) : ℝ) ≤ |((m₁ i : ℕ) : ℝ) - ((m₂ i : ℕ) : ℝ)| :=
    nat_abs_sub_ge_of_mod_eq hnat_ne (hmod i)
  have hcoord_le : |(paraboloidCubeCenter d δ m₁ - paraboloidCubeCenter d δ m₂) i| ≤
      ‖paraboloidCubeCenter d δ m₁ - paraboloidCubeCenter d δ m₂‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (paraboloidCubeCenter d δ m₁ - paraboloidCubeCenter d δ m₂) i
  have hcoord_eq : |(paraboloidCubeCenter d δ m₁ - paraboloidCubeCenter d δ m₂) i| =
      |((m₁ i : ℕ) : ℝ) - ((m₂ i : ℕ) : ℝ)| * δ ^ (1 / 2 : ℝ) := by
    rw [PiLp.sub_apply, paraboloidCubeCenter_apply, paraboloidCubeCenter_apply,
      show (((m₁ i : ℕ) : ℝ) + 1 / 2 - (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ) -
          (((m₂ i : ℕ) : ℝ) + 1 / 2 - (Nat.floor (δ ^ (-(1 / 2 : ℝ))) : ℝ)) * δ ^ (1 / 2 : ℝ) =
          (((m₁ i : ℕ) : ℝ) - ((m₂ i : ℕ) : ℝ)) * δ ^ (1 / 2 : ℝ) by ring,
      abs_mul, abs_of_pos hsqrt]
  have hσ_sq : ((d : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (d : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]; norm_num
  have hσ_le : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (d : ℝ) := by
    nlinarith [hσ_sq, hd_ge1, Real.rpow_pos_of_pos hd_pos (1 / 2 : ℝ)]
  have h4σ_le : 4 * (d : ℝ) ^ (1 / 2 : ℝ) ≤ ((4 * d + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hδ'_sqrt : ((d : ℝ) * δ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * δ ^ (1 / 2 : ℝ) :=
    Real.mul_rpow hd_pos.le hδ0.le
  calc 4 * ((d : ℝ) * δ) ^ (1 / 2 : ℝ)
      = (4 * (d : ℝ) ^ (1 / 2 : ℝ)) * δ ^ (1 / 2 : ℝ) := by rw [hδ'_sqrt]; ring
    _ ≤ ((4 * d + 1 : ℕ) : ℝ) * δ ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4σ_le hsqrt.le
    _ ≤ |((m₁ i : ℕ) : ℝ) - ((m₂ i : ℕ) : ℝ)| * δ ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hdiff_ge hsqrt.le
    _ = |(paraboloidCubeCenter d δ m₁ - paraboloidCubeCenter d δ m₂) i| := hcoord_eq.symm
    _ ≤ ‖paraboloidCubeCenter d δ m₁ - paraboloidCubeCenter d δ m₂‖ := hcoord_le

/-- **Bourgain–Demeter $\ell^2$ paraboloid decoupling on Schwartz space** (auxiliary form using
`WavePacket` definitions, wired into `PeriodicStrichartz` without circular imports). -/
theorem bourgainDemeter_paraboloid_decoupling_schwartz_aux {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → (∃ M : ℕ, δ ^ (-(1 / 2 : ℝ)) = (M : ℝ)) →
      ∀ (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (fCap : Set (EuclideanSpace ℝ (Fin (d - 1))) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        f = ∑ θ ∈ paraboloidCapPartition d δ, fCap θ →
        (∀ θ ∈ paraboloidCapPartition d δ,
          tsupport ((𝓕 (fCap θ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
            EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidCapNbhd d δ θ) →
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (C * δ ^ (-(max 0 (((d : ℝ) - 1) / 4 -
              ((d : ℝ) + 1) / (2 * p)) + ε))) *
            (∑ θ ∈ paraboloidCapPartition d δ,
              eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨C₀, hC₀_pos, hball⟩ := hasBallCapDecoupling_all_dim hd hp hε
  let Mcol : ℕ := 4 * d + 1
  have hMcol_pos : 0 < Mcol := by omega
  let Ncol : ℕ := Mcol ^ (d - 1)
  have hNcol_pos : (0 : ℝ) < (Ncol : ℝ) := by dsimp only [Ncol]; positivity
  let C : ℝ := (Ncol : ℝ) ^ (1 / 2 : ℝ) * C₀
  refine ⟨C, by positivity, fun δ hδ0 hδ1 ⟨M, hM⟩ f fCap hf_sum hf_supp ↦ ?_⟩
  let κ : ℝ := max 0 (((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p))
  let Idx := Fin (d - 1) → Fin (2 * Nat.floor (δ ^ (-(1 / 2 : ℝ))))
  let centerOf : Idx → EuclideanSpace ℝ (Fin (d - 1)) := paraboloidCubeCenter d δ
  have hcube_inj : Function.Injective (paraboloidFreqCube d δ) := paraboloidFreqCube_inj hδ0
  have hcenter_inj : Function.Injective centerOf := paraboloidCubeCenter_inj hδ0
  have hpart_eq : paraboloidCapPartition d δ = Finset.univ.image (paraboloidFreqCube d δ) := by
    ext θ; simp [mem_paraboloidCapPartition_iff]
  let σ : ℝ := (d : ℝ) ^ (1 / 2 : ℝ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hd_pos _
  have hσ_sq : σ ^ 2 = (d : ℝ) := by
    dsimp only [σ]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hd_pos.le]; norm_num
  let δ' : ℝ := (d : ℝ) * δ
  have hδ'_pos : 0 < δ' := mul_pos hd_pos hδ0
  have hδ'_div : δ' / σ ^ 2 = δ := by
    dsimp only [δ']; rw [hσ_sq, mul_div_cancel_left₀ _ hd_pos.ne']
  -- Color `Idx` modulo `Mcol = 4 d + 1` so each color class is `4 δ'^{1/2}`-separated.
  let Col := Fin (d - 1) → Fin Mcol
  let colorOf : Idx → Col := fun m i ↦ ⟨(m i : ℕ) % Mcol, Nat.mod_lt _ hMcol_pos⟩
  let Idx_a : Col → Finset Idx := fun a ↦ Finset.univ.filter fun m ↦ colorOf m = a
  let S_a : Col → Finset (EuclideanSpace ℝ (Fin (d - 1))) := fun a ↦ (Idx_a a).image centerOf
  let g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun c ↦
    if h : ∃ m : Idx, centerOf m = c then fCap (paraboloidFreqCube d δ h.choose) else 0
  have hg_center : ∀ m : Idx, g (centerOf m) = fCap (paraboloidFreqCube d δ m) := fun m ↦ by
    dsimp only [g]
    have hex : ∃ m' : Idx, centerOf m' = centerOf m := ⟨m, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg (fun m' ↦ fCap (paraboloidFreqCube d δ m')) (hcenter_inj hex.choose_spec)
  have hSa_sep : ∀ a : Col, ∀ c₁ ∈ S_a a, ∀ c₂ ∈ S_a a, c₁ ≠ c₂ →
      4 * δ' ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖ := by
    intro a c₁ hc₁ c₂ hc₂ hne
    obtain ⟨m₁, hm₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨m₂, hm₂, rfl⟩ := Finset.mem_image.mp hc₂
    have hm_ne : m₁ ≠ m₂ := fun h ↦ hne (congrArg centerOf h)
    have hmod : ∀ i, (m₁ i : ℕ) % Mcol = (m₂ i : ℕ) % Mcol := fun i ↦
      congrArg Fin.val (congrFun ((Finset.mem_filter.mp hm₁).2.trans
        (Finset.mem_filter.mp hm₂).2.symm) i)
    exact paraboloidCubeCenter_sep_of_mod_eq hd hδ0 hm_ne hmod
  -- Per-color decoupling via `hasBallCapDecoupling_rescale` at `(0, σ = √d, δ' = d * δ)`.
  have hcolor_bd : ∀ a : Col,
      eLpNorm (fun x ↦ ∑ c ∈ S_a a, g c x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C₀ * δ ^ (-(κ + ε))) *
          finsetL2Norm (S_a a) (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal p) volume) := by
    intro a
    refine hasBallCapDecoupling_rescale hd0 hδ'_pos hσ_pos (hδ'_div.symm ▸ hball δ hδ0 hδ1)
      0 (S_a a) ?_ (hSa_sep a) g ?_
    · intro c hc
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
      rw [sub_zero]
      exact paraboloidCubeCenter_norm_le hd hδ0 hM m
    · intro c hc
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
      rw [hg_center m]
      exact (hf_supp (paraboloidFreqCube d δ m)
        (mem_paraboloidCapPartition_iff.mpr ⟨m, rfl⟩)).trans
        (paraboloidCapNbhd_subset_ballCap hd hδ0 m)
  -- Reconstruct `f` as the sum over colors `a : Col`.
  have hf_decomp : (f : EuclideanSpace ℝ (Fin d) → ℂ) =
      ∑ a ∈ (Finset.univ : Finset Col), fun x ↦ ∑ c ∈ S_a a, g c x := by
    ext x
    rw [hf_sum]
    simp only [sum_apply, Finset.sum_apply]
    rw [hpart_eq, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hcube_inj h),
      ← Finset.sum_fiberwise_of_maps_to (g := colorOf) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [S_a]
    rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ hcenter_inj h)]
    refine Finset.sum_congr rfl fun m _ ↦ by rw [hg_center m]
  have hcard_Col : (Finset.univ : Finset Col).card = Ncol := by
    dsimp only [Col, Ncol]; simp [Fintype.card_pi, Fintype.card_fin]
  have hl2_collapse :
      finsetL2Norm (Finset.univ : Finset Col) (fun a ↦
        finsetL2Norm (S_a a) (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume)) =
        (∑ θ ∈ paraboloidCapPartition d δ,
          eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
            (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
    rw [finsetL2Norm_def]
    congr 1
    have hsq1 : ∀ a : Col,
        finsetL2Norm (S_a a) (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume) ^ 2 =
          ∑ m ∈ Idx_a a, eLpNorm (fCap (paraboloidFreqCube d δ m) :
            EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ 2 := by
      intro a
      rw [finsetL2Norm_def, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
      dsimp only [S_a]
      rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ hcenter_inj h)]
      refine Finset.sum_congr rfl fun m _ ↦ by rw [hg_center m]
    simp_rw [hsq1]
    rw [Finset.sum_fiberwise_of_maps_to (g := colorOf) (fun _ _ ↦ Finset.mem_univ _),
      hpart_eq, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hcube_inj h)]
  calc eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume
      ≤ ∑ a ∈ (Finset.univ : Finset Col),
          eLpNorm (fun x ↦ ∑ c ∈ S_a a, g c x) (ENNReal.ofReal p) volume := by
        rw [hf_decomp]; exact eLpNorm_sum_le hp1
    _ ≤ ∑ a ∈ (Finset.univ : Finset Col),
          ENNReal.ofReal (C₀ * δ ^ (-(κ + ε))) *
            finsetL2Norm (S_a a) (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal p) volume) :=
        Finset.sum_le_sum fun a _ ↦ hcolor_bd a
    _ = ENNReal.ofReal (C₀ * δ ^ (-(κ + ε))) *
          ∑ a ∈ (Finset.univ : Finset Col),
            finsetL2Norm (S_a a) (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal p) volume) := (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (C₀ * δ ^ (-(κ + ε))) *
          (((Finset.univ : Finset Col).card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            (∑ θ ∈ paraboloidCapPartition d δ,
              eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
                (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ)) := by
        refine mul_le_mul_right ?_ _
        rw [← hl2_collapse]
        exact sum_le_sqrt_card_mul_finsetL2Norm _ _
    _ = ENNReal.ofReal (C * δ ^ (-(κ + ε))) *
          (∑ θ ∈ paraboloidCapPartition d δ,
            eLpNorm (fCap θ : EuclideanSpace ℝ (Fin d) → ℂ)
              (ENNReal.ofReal p) volume ^ 2) ^ (1 / 2 : ℝ) := by
        rw [hcard_Col, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C]; ring

end SchwartzBridge

end MeasureTheory
