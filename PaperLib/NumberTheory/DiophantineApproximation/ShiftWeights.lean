module

public import PaperLib.NumberTheory.DiophantineApproximation.ExteriorCluster

/-!
# Davenport Grid Shift and Filtration Dichotomy

Implements Evertse–Schlickewei's Davenport weight shift (`exists_davenport_shift_bucket`) on the
exterior cluster flag produced by `exists_exterior_cluster_flag`:

1. Rounds the normalized log-minima `r_a = log(ν^*_a / G^*) / log Q` onto a zero-sum integer grid
   of mesh `davenportGrid n q δ` inside a bounded box `[-R_box, R_box]^N`.
2. Applies weighted partial pivoting (`exists_pivoted_elim_weighted`) at `v₀ ∈ S` to shift weights
   `c' := shiftWeights (wedgeQWeights q c) v₀ π r'` while preserving a uniform lower bound on
   `twistedHeight` over all extensions `F / K` (Estimate A) and an upper bound on
   `twistedSubspaceDet L̂ c' Q H` (Estimate B).
3. Represents a codimension-one subspace as `ker (dotForm M_hyp)`.
-/

public noncomputable section

open Finset Function Module Set Set.powersetCard Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

/-! ### Grid parameters and shifted weights -/

/-- Davenport rounding mesh in the `q`-th exterior power. -/
def davenportGrid (n q : ℕ) (δ : ℝ) : ℝ :=
  δ / (32 * (n : ℝ) * (extDim n q : ℝ) ^ 3)

/-- Integer box radius for Davenport grid shifts `k_shift : Fin N → ℤ`. -/
def davenportBoxRadius (n q : ℕ) (C_c δ : ℝ) : ℕ :=
  extDim n q * (⌈((q : ℝ) * ((n : ℝ) * C_c + 1) + δ / (2 * (n : ℝ))) /
    davenportGrid n q δ⌉₊ + 1)

/-- Uniform `ℓ¹` bound on the shifted weights `c'`. -/
def davenportWeightBound (n q : ℕ) (C_c δ : ℝ) : ℝ :=
  max 1 (((n - 1).choose (q - 1) : ℝ) * C_c +
    (extDim n q : ℝ) * ((q : ℝ) * ((n : ℝ) * C_c + 1) + δ))

/-- Common logarithmic height and small-basis exponent `η` for the shifted exterior problem. -/
def davenportEta (n q s : ℕ) (δ : ℝ) : ℝ :=
  δ / (8 * (n : ℝ) * (extDim n q : ℝ) * (max s 1 : ℕ))

/-- Weights obtained by adding the permuted shift `r ∘ π.symm` at a single index `v₀`. -/
def shiftWeights {Ω : Type*} {N : ℕ} (c : Ω → Fin N → ℝ) (v₀ : Ω)
    (π : Equiv.Perm (Fin N)) (r : Fin N → ℝ) : Ω → Fin N → ℝ := by
  classical
  exact fun v a ↦ if v = v₀ then c v a + r (π.symm a) else c v a

@[simp]
theorem shiftWeights_apply_eq {Ω : Type*} {N : ℕ} (c : Ω → Fin N → ℝ) (v₀ : Ω)
    (π : Equiv.Perm (Fin N)) (r : Fin N → ℝ) (a : Fin N) :
    shiftWeights c v₀ π r v₀ a = c v₀ a + r (π.symm a) := by
  classical
  simp [shiftWeights]

@[simp]
theorem shiftWeights_apply_ne {Ω : Type*} {N : ℕ} (c : Ω → Fin N → ℝ) {v v₀ : Ω}
    (hv : v ≠ v₀) (π : Equiv.Perm (Fin N)) (r : Fin N → ℝ) (a : Fin N) :
    shiftWeights c v₀ π r v a = c v a := by
  classical
  simp [shiftWeights, hv]

theorem davenportGrid_def (n q : ℕ) (δ : ℝ) :
    davenportGrid n q δ = δ / (32 * (n : ℝ) * (extDim n q : ℝ) ^ 3) := by rfl

theorem davenportBoxRadius_def (n q : ℕ) (C_c δ : ℝ) :
    davenportBoxRadius n q C_c δ =
      extDim n q * (⌈((q : ℝ) * ((n : ℝ) * C_c + 1) + δ / (2 * (n : ℝ))) /
        davenportGrid n q δ⌉₊ + 1) := by rfl

theorem davenportWeightBound_def (n q : ℕ) (C_c δ : ℝ) :
    davenportWeightBound n q C_c δ =
      max 1 (((n - 1).choose (q - 1) : ℝ) * C_c +
        (extDim n q : ℝ) * ((q : ℝ) * ((n : ℝ) * C_c + 1) + δ)) := by rfl

theorem davenportEta_def (n q s : ℕ) (δ : ℝ) :
    davenportEta n q s δ = δ / (8 * (n : ℝ) * (extDim n q : ℝ) * (max s 1 : ℕ)) := by rfl

theorem davenportGrid_pos {n q : ℕ} (hn : 1 ≤ n) (hq : q ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    0 < davenportGrid n q δ := by
  have hN : 0 < extDim n q := by rw [extDim_eq_choose]; exact Nat.choose_pos hq
  dsimp only [davenportGrid]
  positivity

theorem davenportEta_pos {n q s : ℕ} (hn : 1 ≤ n) (hq : q ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    0 < davenportEta n q s δ := by
  have hN : 0 < extDim n q := by rw [extDim_eq_choose]; exact Nat.choose_pos hq
  have hs : 0 < max s 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  dsimp only [davenportEta]
  positivity

theorem one_le_davenportWeightBound (n q : ℕ) (C_c δ : ℝ) :
    1 ≤ davenportWeightBound n q C_c δ :=
  le_max_left _ _

theorem shiftWeights_out {Ω : Type*} {N : ℕ} {S : Finset Ω}
    {c : Ω → Fin N → ℝ} {v₀ : Ω} (hv₀ : v₀ ∈ S)
    (hcout : ∀ v ∉ S, c v = 0) (π : Equiv.Perm (Fin N)) (r : Fin N → ℝ)
    {v : Ω} (hv : v ∉ S) :
    shiftWeights c v₀ π r v = 0 := by
  have hne : v ≠ v₀ := fun h ↦ hv (h ▸ hv₀)
  ext a
  rw [shiftWeights_apply_ne c hne π r a, hcout v hv, Pi.zero_apply]

theorem sum_shiftWeights {Ω : Type*} {N : ℕ} (S : Finset Ω)
    (c : Ω → Fin N → ℝ) {v₀ : Ω} (hv₀ : v₀ ∈ S)
    (π : Equiv.Perm (Fin N)) {r : Fin N → ℝ} (hr : ∑ a : Fin N, r a = 0) :
    ∑ v ∈ S, ∑ a : Fin N, shiftWeights c v₀ π r v a =
      ∑ v ∈ S, ∑ a : Fin N, c v a := by
  classical
  rw [← Finset.add_sum_erase _ _ hv₀, ← Finset.add_sum_erase S (fun v ↦ ∑ a, c v a) hv₀]
  congr 1
  · simp_rw [shiftWeights_apply_eq, Finset.sum_add_distrib]
    rw [Equiv.sum_comp π.symm r, hr, add_zero]
  · refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    exact shiftWeights_apply_ne c (Finset.mem_erase.mp hv).1 π r a

theorem sum_abs_shiftWeights_le {Ω : Type*} {N : ℕ} (S : Finset Ω)
    (c : Ω → Fin N → ℝ) {v₀ : Ω} (hv₀ : v₀ ∈ S)
    (π : Equiv.Perm (Fin N)) (r : Fin N → ℝ) :
    ∑ v ∈ S, ∑ a : Fin N, |shiftWeights c v₀ π r v a| ≤
      (∑ v ∈ S, ∑ a : Fin N, |c v a|) + ∑ a : Fin N, |r a| := by
  classical
  rw [← Finset.add_sum_erase S (fun v ↦ ∑ a, |shiftWeights c v₀ π r v a|) hv₀,
    ← Finset.add_sum_erase S (fun v ↦ ∑ a, |c v a|) hv₀]
  have hv₀_le : ∑ a : Fin N, |shiftWeights c v₀ π r v₀ a| ≤
      (∑ a : Fin N, |c v₀ a|) + ∑ a : Fin N, |r a| := by
    calc ∑ a : Fin N, |shiftWeights c v₀ π r v₀ a|
        = ∑ a : Fin N, |c v₀ a + r (π.symm a)| := by simp_rw [shiftWeights_apply_eq]
      _ ≤ ∑ a : Fin N, (|c v₀ a| + |r (π.symm a)|) :=
          Finset.sum_le_sum fun a _ ↦ abs_add_le _ _
      _ = (∑ a : Fin N, |c v₀ a|) + ∑ a : Fin N, |r (π.symm a)| := Finset.sum_add_distrib
      _ = (∑ a : Fin N, |c v₀ a|) + ∑ a : Fin N, |r a| := by
          rw [Equiv.sum_comp π.symm (fun a ↦ |r a|)]
  have hrest : ∑ v ∈ S.erase v₀, ∑ a : Fin N, |shiftWeights c v₀ π r v a| =
      ∑ v ∈ S.erase v₀, ∑ a : Fin N, |c v a| :=
    Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [shiftWeights_apply_ne c (Finset.mem_erase.mp hv).1 π r a]
  linarith

/-! ### Private helper 1: Davenport grid rounding -/

theorem davenport_grid_rounding {N : ℕ} (hN2 : 2 ≤ N) {Q ε_grid B_r : ℝ}
    (hQ1 : 1 < Q) (hε : 0 < ε_grid) (_hBr : 0 < B_r)
    {νstar : Fin N → ℝ} (hν_pos : ∀ a, 0 < νstar a) (hν_mono : Monotone νstar)
    (hrat : ∀ a b : Fin N, νstar a / νstar b ≤ Q ^ B_r) :
    let Gstar : ℝ := (∏ a : Fin N, νstar a) ^ ((1 : ℝ) / (N : ℝ))
    0 < Gstar ∧
    ∃ k_shift : Fin N → ℤ,
      let r' : Fin N → ℝ := fun a ↦ (k_shift a : ℝ) * ε_grid
      (∑ a : Fin N, k_shift a = 0) ∧
      Monotone r' ∧
      (∀ a : Fin N, |k_shift a| ≤ ((N * (⌈B_r / ε_grid⌉₊ + 1) : ℕ) : ℤ)) ∧
      (∀ a : Fin N, |r' a| ≤ B_r + (N : ℝ) * ε_grid) ∧
      (∀ a : Fin N, Q ^ (r' a) ≤ Q ^ ((N : ℝ) * ε_grid) * (νstar a / Gstar)) := by
  classical
  intro Gstar
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hprod_pos : 0 < ∏ a : Fin N, νstar a := Finset.prod_pos fun a _ ↦ hν_pos a
  have hG_pos : 0 < Gstar := Real.rpow_pos_of_pos hprod_pos _
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ1
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ1
  let r : Fin N → ℝ := fun a ↦ (Real.log (νstar a) - Real.log Gstar) / Real.log Q
  have hlogG : Real.log Gstar = (∑ a : Fin N, Real.log (νstar a)) / (N : ℝ) := by
    dsimp only [Gstar]
    rw [Real.log_rpow hprod_pos, Real.log_prod fun a _ ↦ (hν_pos a).ne']
    ring
  have hr_sum : ∑ a : Fin N, r a = 0 := by
    have hnum : ∑ a : Fin N, (Real.log (νstar a) - Real.log Gstar) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hlogG, mul_div_cancel₀ _ hN_pos.ne', sub_self]
    simp only [r, ← Finset.sum_div, hnum, zero_div]
  have hr_mono : Monotone r := fun a b hab ↦
    div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.log_le_log (hν_pos a) (hν_mono hab)) _) hlogQ_pos.le
  have hr_abs (a : Fin N) : |r a| ≤ B_r := by
    have hdiff (x y : Fin N) : Real.log (νstar x) - Real.log (νstar y) ≤ B_r * Real.log Q := by
      have h1 := Real.log_le_log (div_pos (hν_pos x) (hν_pos y)) (hrat x y)
      rwa [Real.log_div (hν_pos x).ne' (hν_pos y).ne', Real.log_rpow hQ_pos] at h1
    have hup : Real.log (νstar a) - Real.log Gstar ≤ B_r * Real.log Q := by
      have h1 : (N : ℝ) * (Real.log (νstar a) - Real.log Gstar) =
          ∑ b : Fin N, (Real.log (νstar a) - Real.log (νstar b)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hlogG, mul_sub, mul_div_cancel₀ _ hN_pos.ne']
      have h2 : ∑ b : Fin N, (Real.log (νstar a) - Real.log (νstar b)) ≤
          (N : ℝ) * (B_r * Real.log Q) := by
        calc ∑ b : Fin N, (Real.log (νstar a) - Real.log (νstar b))
            ≤ ∑ _b : Fin N, (B_r * Real.log Q) := Finset.sum_le_sum fun b _ ↦ hdiff a b
          _ = (N : ℝ) * (B_r * Real.log Q) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    have hlo : -(B_r * Real.log Q) ≤ Real.log (νstar a) - Real.log Gstar := by
      have h1 : (N : ℝ) * (Real.log Gstar - Real.log (νstar a)) =
          ∑ b : Fin N, (Real.log (νstar b) - Real.log (νstar a)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hlogG, mul_sub, mul_div_cancel₀ _ hN_pos.ne']
      have h2 : ∑ b : Fin N, (Real.log (νstar b) - Real.log (νstar a)) ≤
          (N : ℝ) * (B_r * Real.log Q) := by
        calc ∑ b : Fin N, (Real.log (νstar b) - Real.log (νstar a))
            ≤ ∑ _b : Fin N, (B_r * Real.log Q) := Finset.sum_le_sum fun b _ ↦ hdiff b a
          _ = (N : ℝ) * (B_r * Real.log Q) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    rw [abs_le]
    constructor
    · exact (le_div_iff₀ hlogQ_pos).mpr (by linarith)
    · exact (div_le_iff₀ hlogQ_pos).mpr (by linarith)
  have hQ_r (a : Fin N) : Q ^ (r a) = νstar a / Gstar := by
    rw [Real.rpow_def_of_pos hQ_pos]
    have hmul : Real.log Q * r a = Real.log (νstar a / Gstar) := by
      dsimp only [r]
      rw [mul_div_cancel₀ _ hlogQ_pos.ne', Real.log_div (hν_pos a).ne' hG_pos.ne']
    rw [hmul, Real.exp_log (div_pos (hν_pos a) hG_pos)]
  let last : Fin N := ⟨N - 1, by omega⟩
  let k_shift : Fin N → ℤ := fun a ↦
    if a = last then -∑ b ∈ Finset.univ.erase last, ⌊r b / ε_grid⌋ else ⌊r a / ε_grid⌋
  have hk_sum : ∑ a : Fin N, k_shift a = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    have hlast : k_shift last = -∑ b ∈ Finset.univ.erase last, ⌊r b / ε_grid⌋ := by
      simp [k_shift]
    have hrest : ∑ b ∈ Finset.univ.erase last, k_shift b =
        ∑ b ∈ Finset.univ.erase last, ⌊r b / ε_grid⌋ :=
      Finset.sum_congr rfl fun b hb ↦ by simp [k_shift, (Finset.mem_erase.mp hb).1]
    rw [hlast, hrest, neg_add_cancel]
  have hsum_erase_r : ∑ b ∈ Finset.univ.erase last, r b = -r last := by
    have h := hr_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)] at h
    linarith
  have hk_last_ge : r last / ε_grid ≤ (k_shift last : ℝ) := by
    have hlast : (k_shift last : ℝ) =
        -∑ b ∈ Finset.univ.erase last, (⌊r b / ε_grid⌋ : ℝ) := by
      simp [k_shift]
    have hle : ∑ b ∈ Finset.univ.erase last, (⌊r b / ε_grid⌋ : ℝ) ≤
        ∑ b ∈ Finset.univ.erase last, (r b / ε_grid) :=
      Finset.sum_le_sum fun b _ ↦ Int.floor_le _
    rw [← Finset.sum_div, hsum_erase_r, neg_div] at hle
    linarith
  have hk_last_le : (k_shift last : ℝ) ≤ r last / ε_grid + (N : ℝ) := by
    have hlast : (k_shift last : ℝ) =
        -∑ b ∈ Finset.univ.erase last, (⌊r b / ε_grid⌋ : ℝ) := by
      simp [k_shift]
    have hge : ∑ b ∈ Finset.univ.erase last, (r b / ε_grid - 1) ≤
        ∑ b ∈ Finset.univ.erase last, (⌊r b / ε_grid⌋ : ℝ) :=
      Finset.sum_le_sum fun b _ ↦ (Int.sub_one_lt_floor _).le
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_erase_r, neg_div, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hge
    have hNcast : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    linarith
  have hr'_mono : Monotone (fun a ↦ (k_shift a : ℝ) * ε_grid) := by
    intro a b hab
    refine mul_le_mul_of_nonneg_right ?_ hε.le
    by_cases hbl : b = last
    · subst hbl
      by_cases hal : a = last
      · rw [hal]
      · have ha : (k_shift a : ℝ) = (⌊r a / ε_grid⌋ : ℝ) := by simp [k_shift, hal]
        rw [ha]
        exact (Int.floor_le _).trans ((div_le_div_of_nonneg_right (hr_mono hab) hε.le).trans
          hk_last_ge)
    · have hal : a ≠ last := fun h ↦ hbl (le_antisymm
        (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt b.isLt)) (h ▸ hab))
      simp only [k_shift, hal, hbl, ↓reduceIte, Int.cast_le]
      exact Int.floor_mono (div_le_div_of_nonneg_right (hr_mono hab) hε.le)
  let M_ceil : ℕ := ⌈B_r / ε_grid⌉₊ + 1
  have hk_ne_abs (b : Fin N) (hb : b ≠ last) : |k_shift b| ≤ (M_ceil : ℤ) := by
    have hkb : k_shift b = ⌊r b / ε_grid⌋ := by simp [k_shift, hb]
    rw [hkb]
    have hdiv : |r b / ε_grid| ≤ (⌈B_r / ε_grid⌉₊ : ℝ) := by
      rw [abs_div, abs_of_pos hε]
      exact (div_le_div_of_nonneg_right (hr_abs b) hε.le).trans (Nat.le_ceil _)
    rw [abs_le] at hdiv
    have hup : (⌊r b / ε_grid⌋ : ℝ) ≤ (M_ceil : ℝ) := by
      have : (⌊r b / ε_grid⌋ : ℝ) ≤ r b / ε_grid := Int.floor_le _
      have : (⌈B_r / ε_grid⌉₊ : ℝ) ≤ (M_ceil : ℝ) := by
        dsimp only [M_ceil]; push_cast; linarith
      linarith
    have hlo : -(M_ceil : ℝ) ≤ (⌊r b / ε_grid⌋ : ℝ) := by
      have : r b / ε_grid - 1 < (⌊r b / ε_grid⌋ : ℝ) := Int.sub_one_lt_floor _
      have : (M_ceil : ℝ) = (⌈B_r / ε_grid⌉₊ : ℝ) + 1 := by
        dsimp only [M_ceil]; push_cast; rfl
      linarith
    rw [abs_le]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hup⟩
  have hk_abs (a : Fin N) : |k_shift a| ≤ ((N * M_ceil : ℕ) : ℤ) := by
    by_cases hal : a = last
    · subst hal
      have hlast : k_shift last = -∑ b ∈ Finset.univ.erase last, ⌊r b / ε_grid⌋ := by
        simp [k_shift]
      rw [hlast, abs_neg]
      calc |∑ b ∈ Finset.univ.erase last, ⌊r b / ε_grid⌋|
          ≤ ∑ b ∈ Finset.univ.erase last, |⌊r b / ε_grid⌋| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ Finset.univ.erase last, (M_ceil : ℤ) := by
            refine Finset.sum_le_sum fun b hb ↦ ?_
            have hne : b ≠ last := (Finset.mem_erase.mp hb).1
            simpa [k_shift, hne] using hk_ne_abs b hne
        _ = ((N - 1 : ℕ) : ℤ) * (M_ceil : ℤ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ last),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((N * M_ceil : ℕ) : ℤ) := by
            push_cast
            exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.sub_le N 1))
              (Int.natCast_nonneg M_ceil)
    · refine (hk_ne_abs a hal).trans ?_
      have hle : M_ceil ≤ N * M_ceil := Nat.le_mul_of_pos_left M_ceil (by omega)
      exact_mod_cast hle
  have hr'_diff (a : Fin N) : |(k_shift a : ℝ) * ε_grid - r a| ≤ (N : ℝ) * ε_grid := by
    by_cases hal : a = last
    · subst hal
      rw [abs_le]
      constructor
      · have := mul_le_mul_of_nonneg_right hk_last_ge hε.le
        rw [div_mul_cancel₀ _ hε.ne'] at this
        have hNε : 0 ≤ (N : ℝ) * ε_grid := by positivity
        linarith
      · have := mul_le_mul_of_nonneg_right hk_last_le hε.le
        rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
        linarith
    · have ha : (k_shift a : ℝ) = (⌊r a / ε_grid⌋ : ℝ) := by simp [k_shift, hal]
      rw [ha, abs_le]
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (r a / ε_grid)) hε.le
      have h2 := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (r a / ε_grid)).le hε.le
      rw [div_mul_cancel₀ _ hε.ne'] at h1
      rw [sub_mul, div_mul_cancel₀ _ hε.ne', one_mul] at h2
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
      constructor <;> nlinarith
  have hr'_abs (a : Fin N) : |(k_shift a : ℝ) * ε_grid| ≤ B_r + (N : ℝ) * ε_grid := by
    have h1 := abs_add_le ((k_shift a : ℝ) * ε_grid - r a) (r a)
    rw [sub_add_cancel] at h1
    linarith [hr'_diff a, hr_abs a]
  have hQr' (a : Fin N) :
      Q ^ ((k_shift a : ℝ) * ε_grid) ≤ Q ^ ((N : ℝ) * ε_grid) * (νstar a / Gstar) := by
    rw [← hQ_r a, ← Real.rpow_add hQ_pos]
    exact Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith [(abs_le.mp (hr'_diff a)).2])
  exact ⟨hG_pos, k_shift, hk_sum, hr'_mono, hk_abs, hr'_abs, hQr'⟩

/-! ### Estimate A: uniform lower bound on shifted twisted height -/

theorem twistedHeight_shift_ge.{u}
    {K F : Type u} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {N : ℕ} (hN1 : 1 ≤ N) {S : Finset (Place K)} {v₀ : Place K} (hv₀ : v₀ ∈ S)
    {Lhat : Place K → Fin N → Fin N → K} {c₀ : Place K → Fin N → ℝ} {Q : ℝ}
    (hLhat : ∀ v, LinearIndependent K (Lhat v))
    (hLhat_out : ∀ v ∉ S, Lhat v = coordForms K N v)
    (hc₀_out : ∀ v ∉ S, c₀ v = 0) (hQ1 : 1 ≤ Q)
    {e : Fin N → Fin N → K} {π : Equiv.Perm (Fin N)}
    (hα : ∀ k : Fin N, ∃ α : Fin N → Fin N → K,
      (∀ a b : Fin N, b ≤ k →
        Lhat v₀ (π a) ⬝ᵥ e b =
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ≤ k),
            α a i * (Lhat v₀ (π i) ⬝ᵥ e b)) ∧
      (∀ a i : Fin N, i ≤ k →
        Q ^ (-c₀ v₀ (π a)) * normAbs v₀ (α a i) ≤
          (max 1 (N : ℝ)) ^ (N + 1) * Q ^ (-c₀ v₀ (π i))))
    {r' : Fin N → ℝ} (hr'_mono : Monotone r')
    {k : Fin N} {y : Fin N → F} (hy0 : y ≠ 0)
    (hy_mem : y ∈ liftSubmodule K F
      (Submodule.span K (Set.range fun i : Fin (k.1 + 1) ↦ e ⟨i.1, by omega⟩))) :
    twistedHeight (liftForms K F Lhat) (liftWeights K F c₀) Q y ≤
      (max 1 (N : ℝ)) ^ (N + 2) * Q ^ (r' k) *
        twistedHeight (liftForms K F Lhat)
          (liftWeights K F (shiftWeights c₀ v₀ π r')) Q y := by
  classical
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1
  let c' := shiftWeights c₀ v₀ π r'
  have hc'_out : ∀ v ∉ S, c' v = 0 := fun _ hv ↦ shiftWeights_out hv₀ hc₀_out π r' hv
  have hmaxN_pos : (0 : ℝ) < max 1 (N : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmaxN_ge1 : (1 : ℝ) ≤ max 1 (N : ℝ) := le_max_left _ _
  have hN_nonempty : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  -- Express `y` as an `F`-linear combination of `liftVec K F (e b)` for `b ≤ k`.
  obtain ⟨α, hα_eq, hα_bd⟩ := hα k
  let s_k : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i ≤ k)
  have hs_k_card : s_k.card ≤ N := (Finset.card_le_univ s_k).trans (by rw [Fintype.card_fin])
  have hs_k_nonempty : s_k.Nonempty :=
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩⟩
  have hlin_y (w : Place F) (hw : placeDown K w = v₀) (a : Fin N) :
      liftForms K F Lhat w (π a) ⬝ᵥ y =
        ∑ i ∈ s_k, algebraMap K F (α a i) * (liftForms K F Lhat w (π i) ⬝ᵥ y) := by
    let W_k : Submodule K (Fin N → K) :=
      Submodule.span K (Set.range fun i : Fin (k.1 + 1) ↦ e ⟨i.1, by omega⟩)
    have hpred_u : ∀ u ∈ W_k,
        liftForms K F Lhat w (π a) ⬝ᵥ liftVec K F u =
          ∑ i ∈ s_k, algebraMap K F (α a i) *
            (liftForms K F Lhat w (π i) ⬝ᵥ liftVec K F u) := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, rfl⟩
        have hj_le : (⟨j.1, by omega⟩ : Fin N) ≤ k := Fin.mk_le_mk.mpr (by omega)
        have h1 (m : Fin N) :
            liftForms K F Lhat w m ⬝ᵥ liftVec K F (e ⟨j.1, by omega⟩) =
              algebraMap K F (Lhat v₀ m ⬝ᵥ e ⟨j.1, by omega⟩) := by
          rw [liftForms_dotProduct, hw]
        rw [h1 (π a), hα_eq a ⟨j.1, by omega⟩ hj_le, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, h1 (π i)]
      · have h0 : liftVec K F (0 : Fin N → K) = 0 := (liftVec_eq_zero_iff 0).mpr rfl
        simp [h0]
      · intro u₁ u₂ _ _ hu₁ hu₂
        have hadd : liftVec K F (u₁ + u₂) = liftVec K F u₁ + liftVec K F u₂ := by
          ext l; simp [liftVec_apply]
        rw [hadd, dotProduct_add, hu₁, hu₂, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotProduct_add, mul_add]
      · intro r u _ hu
        have hsmul : liftVec K F (r • u) = algebraMap K F r • liftVec K F u := by
          ext l; simp [liftVec_apply]
        rw [hsmul, dotProduct_smul, smul_eq_mul, hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [dotProduct_smul, smul_eq_mul]; ring
    let b := Module.finBasis K W_k
    let bF := liftBasis (E := F) b
    have hy_eq : y = ∑ r, bF.repr ⟨y, hy_mem⟩ r • liftVec K F (b r : Fin N → K) := by
      have hsum := congrArg (fun z : liftSubmodule K F W_k ↦ (z : Fin N → F))
        (bF.sum_repr ⟨y, hy_mem⟩).symm
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, bF, liftBasis_coe] using hsum
    rw [hy_eq, dotProduct_sum]
    simp_rw [dotProduct_smul, smul_eq_mul, hpred_u _ (b _).2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul]; ring
  -- Local comparison at every place `w : Place F`.
  let f : Place F → ℝ := fun w ↦
    placeArchFactor (max 1 (N : ℝ)) w *
      if placeDown K w = v₀ then
        ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
          ((localDeg K w : ℝ) / Module.finrank K F)
      else 1
  have hf_pos (w : Place F) : 0 < f w := by
    have hpa : 0 < placeArchFactor (max 1 (N : ℝ)) w :=
      zero_lt_one.trans_le (one_le_placeArchFactor hmaxN_ge1 w)
    dsimp only [f]
    split_ifs <;> positivity
  have hloc (w : Place F) :
      twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c₀) Q w y ≤
        f w * twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c') Q w y := by
    by_cases hw : placeDown K w = v₀
    · have hρ_nn : 0 ≤ (localDeg K w : ℝ) / Module.finrank K F := by positivity
      rw [twistedLocalHeight_def]
      refine ciSup_le fun a₀ ↦ ?_
      set a := π.symm a₀
      have hπa : π a = a₀ := π.apply_symm_apply a₀
      rw [← hπa, hlin_y w hw a]
      have hsum_le := normAbs_sum_le w s_k
        (fun i ↦ algebraMap K F (α a i) * (liftForms K F Lhat w (π i) ⬝ᵥ y))
      have hpa_le : placeArchFactor (max 1 (s_k.card : ℝ)) w ≤
          placeArchFactor (max 1 (N : ℝ)) w := by
        cases w with
        | inl _ => simp only [placeArchFactor_inl, le_refl]
        | inr w' =>
          simp only [placeArchFactor_inr]
          exact Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _))
            (max_le_max_left 1 (Nat.cast_le.mpr hs_k_card)) (by positivity)
      have hiSup_le : (⨆ i : s_k, normAbs w
            (algebraMap K F (α a i.1) * (liftForms K F Lhat w (π i.1) ⬝ᵥ y))) *
          Q ^ (-liftWeights K F c₀ w (π a)) ≤
          ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
            ((localDeg K w : ℝ) / Module.finrank K F) *
          twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c') Q w y := by
        have : Nonempty s_k := hs_k_nonempty.to_subtype
        have hqpow_pos : 0 < Q ^ (-liftWeights K F c₀ w (π a)) := Real.rpow_pos_of_pos hQpos _
        rw [← le_div_iff₀ hqpow_pos]
        refine ciSup_le fun ⟨i, hi⟩ ↦ (le_div_iff₀ hqpow_pos).mpr ?_
        have hik : i ≤ k := (Finset.mem_filter.mp hi).2
        have hwt_a : Q ^ (-liftWeights K F c₀ w (π a)) =
            (Q ^ (-c₀ v₀ (π a))) ^ ((localDeg K w : ℝ) / Module.finrank K F) := by
          rw [liftWeights_apply, hw, ← Real.rpow_mul hQpos.le]
          congr 1; ring
        have hwt_i : Q ^ (-c₀ v₀ (π i)) = Q ^ (r' i) * Q ^ (-c' v₀ (π i)) := by
          rw [← Real.rpow_add hQpos]
          congr 1
          simp only [c', shiftWeights_apply_eq, Equiv.symm_apply_apply]
          ring
        have hwt_i_le : Q ^ (-c₀ v₀ (π i)) ≤ Q ^ (r' k) * Q ^ (-c' v₀ (π i)) := by
          rw [hwt_i]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hQ1 (hr'_mono hik)) (Real.rpow_nonneg hQpos.le _)
        have hα_rpow : (Q ^ (-c₀ v₀ (π a)) * normAbs v₀ (α a i)) ^
              ((localDeg K w : ℝ) / Module.finrank K F) ≤
            ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
              ((localDeg K w : ℝ) / Module.finrank K F) *
            Q ^ (-liftWeights K F c' w (π i)) := by
          have hstep : Q ^ (-c₀ v₀ (π a)) * normAbs v₀ (α a i) ≤
              ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) * Q ^ (-c' v₀ (π i)) := by
            calc Q ^ (-c₀ v₀ (π a)) * normAbs v₀ (α a i)
                ≤ (max 1 (N : ℝ)) ^ (N + 1) * Q ^ (-c₀ v₀ (π i)) := hα_bd a i hik
              _ ≤ (max 1 (N : ℝ)) ^ (N + 1) * (Q ^ (r' k) * Q ^ (-c' v₀ (π i))) :=
                  mul_le_mul_of_nonneg_left hwt_i_le (by positivity)
              _ = ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) * Q ^ (-c' v₀ (π i)) := by ring
          calc (Q ^ (-c₀ v₀ (π a)) * normAbs v₀ (α a i)) ^
                ((localDeg K w : ℝ) / Module.finrank K F)
              ≤ (((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) * Q ^ (-c' v₀ (π i))) ^
                  ((localDeg K w : ℝ) / Module.finrank K F) :=
                Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hQpos.le _) (normAbs_nonneg _ _))
                  hstep hρ_nn
            _ = ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
                  ((localDeg K w : ℝ) / Module.finrank K F) *
                (Q ^ (-c' v₀ (π i))) ^ ((localDeg K w : ℝ) / Module.finrank K F) :=
                Real.mul_rpow (by positivity) (Real.rpow_nonneg hQpos.le _)
            _ = ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
                  ((localDeg K w : ℝ) / Module.finrank K F) *
                Q ^ (-liftWeights K F c' w (π i)) := by
                congr 1
                rw [liftWeights_apply, hw, ← Real.rpow_mul hQpos.le]
                congr 1; ring
        calc normAbs w (algebraMap K F (α a i) * (liftForms K F Lhat w (π i) ⬝ᵥ y)) *
              Q ^ (-liftWeights K F c₀ w (π a))
            = (Q ^ (-c₀ v₀ (π a)) * normAbs v₀ (α a i)) ^
                ((localDeg K w : ℝ) / Module.finrank K F) *
              normAbs w (liftForms K F Lhat w (π i) ⬝ᵥ y) := by
              rw [map_mul, normAbs_algebraMap, hw, hwt_a,
                Real.mul_rpow (Real.rpow_nonneg hQpos.le _) (normAbs_nonneg _ _)]
              ring
          _ ≤ (((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
                ((localDeg K w : ℝ) / Module.finrank K F) *
              Q ^ (-liftWeights K F c' w (π i))) *
              normAbs w (liftForms K F Lhat w (π i) ⬝ᵥ y) :=
              mul_le_mul_of_nonneg_right hα_rpow (normAbs_nonneg _ _)
          _ = ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
                ((localDeg K w : ℝ) / Module.finrank K F) *
              (normAbs w (liftForms K F Lhat w (π i) ⬝ᵥ y) *
                Q ^ (-liftWeights K F c' w (π i))) := by ring
          _ ≤ ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
                ((localDeg K w : ℝ) / Module.finrank K F) *
              twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c') Q w y := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [twistedLocalHeight_def]
              exact le_ciSup
                (f := fun j ↦ normAbs w (liftForms K F Lhat w j ⬝ᵥ y) *
                  Q ^ (-liftWeights K F c' w j))
                (Set.finite_range _).bddAbove (π i)
      calc normAbs w (∑ i ∈ s_k,
              algebraMap K F (α a i) * (liftForms K F Lhat w (π i) ⬝ᵥ y)) *
            Q ^ (-liftWeights K F c₀ w (π a))
          ≤ (placeArchFactor (max 1 (N : ℝ)) w *
              ⨆ i : s_k, normAbs w
                (algebraMap K F (α a i.1) * (liftForms K F Lhat w (π i.1) ⬝ᵥ y))) *
            Q ^ (-liftWeights K F c₀ w (π a)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hQpos.le _)
            exact hsum_le.trans (mul_le_mul_of_nonneg_right hpa_le
              (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
        _ = placeArchFactor (max 1 (N : ℝ)) w *
            ((⨆ i : s_k, normAbs w
                (algebraMap K F (α a i.1) * (liftForms K F Lhat w (π i.1) ⬝ᵥ y))) *
              Q ^ (-liftWeights K F c₀ w (π a))) := by ring
        _ ≤ placeArchFactor (max 1 (N : ℝ)) w *
            (((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
              ((localDeg K w : ℝ) / Module.finrank K F) *
              twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c') Q w y) :=
            mul_le_mul_of_nonneg_left hiSup_le (placeArchFactor_nonneg hmaxN_pos.le w)
        _ = f w * twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c') Q w y := by
            simp only [f, hw, ↓reduceIte]; ring
    · have hwt_eq : liftWeights K F c' w = liftWeights K F c₀ w := by
        ext a; simp only [c', liftWeights_apply, shiftWeights_apply_ne c₀ hw π r' a]
      have hpa_ge1 : 1 ≤ placeArchFactor (max 1 (N : ℝ)) w :=
        one_le_placeArchFactor hmaxN_ge1 w
      have hloc_eq : twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c') Q w y =
          twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c₀) Q w y := by
        rw [twistedLocalHeight_def, twistedLocalHeight_def, hwt_eq]
      rw [hloc_eq]
      simp only [f, hw, ↓reduceIte, mul_one]
      exact le_mul_of_one_le_left (twistedLocalHeight_nonneg hQpos.le w y) hpa_ge1
  -- Multiply over all places of `F`.
  have hfin_pa : Function.HasFiniteMulSupport (placeArchFactor (K := F) (max 1 (N : ℝ))) :=
    hasFiniteMulSupport_placeArchFactor _
  let g : Place F → ℝ := fun w ↦
    if placeDown K w = v₀ then
      ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
        ((localDeg K w : ℝ) / Module.finrank K F)
    else 1
  have hfin_g : Function.HasFiniteMulSupport g := by
    refine (placesAbove K F v₀).finite_toSet.subset fun w hw ↦ ?_
    simp only [Function.mem_mulSupport, g] at hw
    by_contra hnot
    exact hw (ite_eq_right_iff.mpr fun h ↦ (hnot (mem_placesAbove.mpr h)).elim)
  have hfin_f : Function.HasFiniteMulSupport f := hfin_pa.mul hfin_g
  have hprod_f : ∏ᶠ w : Place F, f w = (max 1 (N : ℝ)) ^ (N + 2) * Q ^ (r' k) := by
    change ∏ᶠ w : Place F, placeArchFactor (max 1 (N : ℝ)) w * g w = _
    rw [finprod_mul_distrib hfin_pa hfin_g, finprod_placeArchFactor_eq hmaxN_pos]
    have hg_eq : ∏ᶠ w : Place F, g w = (max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k) := by
      rw [finprod_eq_prod_of_mulSupport_subset g (s := placesAbove K F v₀) (fun w hw ↦ by
        simp only [Function.mem_mulSupport, g] at hw
        by_contra hnot
        exact hw (ite_eq_right_iff.mpr fun h ↦ (hnot (mem_placesAbove.mpr h)).elim))]
      have hcongr : ∏ w ∈ placesAbove K F v₀, g w =
          ∏ w ∈ placesAbove K F v₀, ((max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k)) ^
            ((localDeg K w : ℝ) / Module.finrank K F) :=
        Finset.prod_congr rfl fun w hw ↦ by simp only [g, mem_placesAbove.mp hw, ↓reduceIte]
      have hbase_nn : 0 ≤ (max 1 (N : ℝ)) ^ (N + 1) * Q ^ (r' k) := by positivity
      rw [hcongr, prod_rpow_localDeg_div_finrank (K := K) (E := F) hbase_nn v₀]
    rw [hg_eq]; ring
  have hfin_L : (Set.range (liftForms K F Lhat)).Finite := by
    let f₀ : Fin N → Fin N → F := fun i ↦ Pi.single i (1 : F)
    refine (insert f₀ ((liftPlaces K S).image (liftForms K F Lhat))).finite_toSet.subset ?_
    rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ liftPlaces K S
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
    · refine Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl ?_))
      rw [liftForms_out hLhat_out hw]; ext i j; simp [f₀, coordForms_apply]
  have hfin_c0 : Function.HasFiniteMulSupport
      (fun w : Place F ↦ twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c₀) Q w y) :=
    hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hLhat) hfin_L
      (hasFiniteSupport_of_out_eq_zero (S := liftPlaces K S)
        fun w hw ↦ liftWeights_out hc₀_out hw) hy0
  have hfin_c' : Function.HasFiniteMulSupport
      (fun w : Place F ↦ twistedLocalHeight (liftForms K F Lhat) (liftWeights K F c') Q w y) :=
    hasFiniteMulSupport_twistedLocalHeight (liftForms_linearIndependent hLhat) hfin_L
      (hasFiniteSupport_of_out_eq_zero (S := liftPlaces K S)
        fun w hw ↦ liftWeights_out hc'_out hw) hy0
  let T : Finset (Place F) := hfin_c0.toFinset ∪ (hfin_f.toFinset ∪ hfin_c'.toFinset)
  rw [twistedHeight_of_ne_zero hy0, twistedHeight_of_ne_zero hy0,
    ← hprod_f,
    finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun w hw ↦ Finset.mem_union_left _ (hfin_c0.mem_toFinset.mpr hw)),
    finprod_eq_prod_of_mulSupport_subset f (s := T)
      (fun w hw ↦ Finset.mem_union_right _
        (Finset.mem_union_left _ (hfin_f.mem_toFinset.mpr hw))),
    finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun w hw ↦ Finset.mem_union_right _
        (Finset.mem_union_right _ (hfin_c'.mem_toFinset.mpr hw))),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun w _ ↦ twistedLocalHeight_nonneg hQpos.le w y)
    fun w _ ↦ hloc w

/-! ### Estimate B: hyperplane determinant under Davenport shift -/

theorem twistedSubspaceDet_shift_hyperplane_le {K : Type*} [Field K] [NumberField K]
    {N : ℕ} (hN2 : 2 ≤ N) {S : Finset (Place K)} {v₀ : Place K} (hv₀ : v₀ ∈ S)
    {Lhat : Place K → Fin N → Fin N → K} {c₀ : Place K → Fin N → ℝ} {Q : ℝ}
    (hLhat_out : ∀ v ∉ S, Lhat v = coordForms K N v)
    (hc₀_out : ∀ v ∉ S, c₀ v = 0) (hQ1 : 1 ≤ Q)
    (π : Equiv.Perm (Fin N)) {r' : Fin N → ℝ} (hr'_sum : ∑ a : Fin N, r' a = 0)
    (hr'_mono : Monotone r')
    {H : Submodule K (Fin N → K)} (hH : Module.finrank K H = N - 1) :
    twistedSubspaceDet Lhat (shiftWeights c₀ v₀ π r') Q H ≤
      Q ^ (r' ⟨N - 1, by omega⟩) * twistedSubspaceDet Lhat c₀ Q H := by
  classical
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1
  let c' := shiftWeights c₀ v₀ π r'
  have hc'_out : ∀ v ∉ S, c' v = 0 := fun _ hv ↦ shiftWeights_out hv₀ hc₀_out π r' hv
  let b : Module.Basis (Fin (N - 1)) K H := Module.finBasisOfFinrankEq K H hH
  let x : Fin (N - 1) → Fin N → K := fun k ↦ (b k : Fin N → K)
  have hx_li : LinearIndependent K x := b.linearIndependent.map' H.subtype H.ker_subtype
  rw [twistedSubspaceDet_eq_of_basis Lhat c' Q b, twistedSubspaceDet_eq_of_basis Lhat c₀ Q b]
  have hloc_v0 : localTwistedSubspaceDet Lhat c' Q v₀ x ≤
      Q ^ (r' ⟨N - 1, by omega⟩) * localTwistedSubspaceDet Lhat c₀ Q v₀ x := by
    rw [localTwistedSubspaceDet_def]
    have : Nonempty (powersetCard (Fin N) (N - 1)) := by
      refine ⟨⟨Finset.univ.erase ⟨N - 1, by omega⟩, ?_⟩⟩
      change (Finset.univ.erase (⟨N - 1, by omega⟩ : Fin N)).card = N - 1
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    refine ciSup_le fun s ↦ ?_
    have hcomp_card : (Finset.univ \ s.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, s.2]
      omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hcomp_card
    have hs_eq : s.1 = Finset.univ.erase a₀ := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      have hmem : a ∈ Finset.univ \ s.1 ↔ a = a₀ := by rw [ha₀, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
      tauto
    have hsum_c' : ∑ a ∈ s.1, c' v₀ a = (∑ a ∈ s.1, c₀ v₀ a) - r' (π.symm a₀) := by
      simp_rw [c', shiftWeights_apply_eq, Finset.sum_add_distrib]
      have hr_s : ∑ a ∈ s.1, r' (π.symm a) = -r' (π.symm a₀) := by
        have htot : ∑ a : Fin N, r' (π.symm a) = 0 := by rw [Equiv.sum_comp π.symm r', hr'_sum]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at htot
        rw [hs_eq]
        linarith
      rw [hr_s]; ring
    have hpow_le : Q ^ (-∑ a ∈ s.1, c' v₀ a) ≤
        Q ^ (r' ⟨N - 1, by omega⟩) * Q ^ (-∑ a ∈ s.1, c₀ v₀ a) := by
      rw [hsum_c', neg_sub, sub_eq_add_neg, Real.rpow_add hQpos]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hQpos.le _)
      exact Real.rpow_le_rpow_of_exponent_le hQ1
        (hr'_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (π.symm a₀).isLt)))
    calc normAbs v₀ (plucker (fun k i ↦ Lhat v₀ i ⬝ᵥ x k) s) *
            Q ^ (-∑ a ∈ s.1, c' v₀ a)
        ≤ normAbs v₀ (plucker (fun k i ↦ Lhat v₀ i ⬝ᵥ x k) s) *
            (Q ^ (r' ⟨N - 1, by omega⟩) * Q ^ (-∑ a ∈ s.1, c₀ v₀ a)) :=
          mul_le_mul_of_nonneg_left hpow_le (normAbs_nonneg _ _)
      _ = Q ^ (r' ⟨N - 1, by omega⟩) *
            (normAbs v₀ (plucker (fun k i ↦ Lhat v₀ i ⬝ᵥ x k) s) *
              Q ^ (-∑ a ∈ s.1, c₀ v₀ a)) := by
          ring
      _ ≤ Q ^ (r' ⟨N - 1, by omega⟩) * localTwistedSubspaceDet Lhat c₀ Q v₀ x := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hQpos.le _)
          rw [localTwistedSubspaceDet_def]
          exact le_ciSup
            (f := fun t : powersetCard (Fin N) (N - 1) ↦
              normAbs v₀ (plucker (fun k i ↦ Lhat v₀ i ⬝ᵥ x k) t) *
                Q ^ (-∑ i ∈ t.1, c₀ v₀ i))
            (Set.finite_range _).bddAbove s
  have hloc_ne (v : Place K) (hv : v ≠ v₀) :
      localTwistedSubspaceDet Lhat c' Q v x = localTwistedSubspaceDet Lhat c₀ Q v x := by
    rw [localTwistedSubspaceDet_def, localTwistedSubspaceDet_def]
    congr 1 with s
    congr 3
    exact Finset.sum_congr rfl fun a _ ↦ shiftWeights_apply_ne c₀ hv π r' a
  have hfin_c' := hasFiniteMulSupport_localTwistedSubspaceDet hLhat_out hc'_out Q hx_li
  have hfin_c0 := hasFiniteMulSupport_localTwistedSubspaceDet hLhat_out hc₀_out Q hx_li
  let T : Finset (Place K) := insert v₀ (hfin_c'.toFinset ∪ hfin_c0.toFinset)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun v hv ↦ Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (hfin_c'.mem_toFinset.mpr hv))),
    finprod_eq_prod_of_mulSupport_subset _ (s := T)
      (fun v hv ↦ Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (hfin_c0.mem_toFinset.mpr hv))),
    ← Finset.mul_prod_erase T _ (Finset.mem_insert_self v₀ _),
    ← Finset.mul_prod_erase T (fun v ↦ localTwistedSubspaceDet Lhat c₀ Q v x)
      (Finset.mem_insert_self v₀ _),
    ← mul_assoc]
  have hrest_eq : ∏ v ∈ T.erase v₀, localTwistedSubspaceDet Lhat c' Q v x =
      ∏ v ∈ T.erase v₀, localTwistedSubspaceDet Lhat c₀ Q v x :=
    Finset.prod_congr rfl fun v hv ↦ hloc_ne v (Finset.mem_erase.mp hv).1
  rw [hrest_eq]
  exact mul_le_mul_of_nonneg_right hloc_v0
    (Finset.prod_nonneg fun v _ ↦ localTwistedSubspaceDet_nonneg Lhat c₀ hQpos.le v x)

/-! ### Hyperplane linear functional representation -/

theorem exists_ker_dotForm_of_finrank_sub_one {K : Type*} [Field K] {N : ℕ}
    (hN1 : 1 ≤ N) {H : Submodule K (Fin N → K)} (hH : Module.finrank K H = N - 1) :
    ∃ M_hyp : Fin N → K, M_hyp ≠ 0 ∧ H = LinearMap.ker (dotForm M_hyp) := by
  have hne_top : H ≠ ⊤ := by
    intro htop
    have := hH
    rw [htop, finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨φ, hφne, hH_le⟩ := exists_nonzero_dual_le_ker hne_top
  let M_hyp : Fin N → K := fun j ↦ φ (Pi.single j 1)
  have hφ_eq : φ = dotForm M_hyp := by
    apply LinearMap.ext
    intro x
    have hx : x = ∑ j : Fin N, x j • Pi.single j (1 : K) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotForm_apply, dotProduct, M_hyp, mul_comm]
  have hMne : M_hyp ≠ 0 := by
    intro h0
    apply hφne
    rw [hφ_eq, h0]
    apply LinearMap.ext
    intro x; simp [dotForm_apply]
  have hker_rank : Module.finrank K (LinearMap.ker (dotForm M_hyp)) = N - 1 := by
    have hsurj : LinearMap.range (dotForm M_hyp) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro r
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hMne
      exact ⟨(r * (M_hyp j₀)⁻¹) • Pi.single j₀ 1, by
        simp [dotForm_apply, dotProduct_single, inv_mul_cancel_right₀ hj₀]⟩
    have hrt := LinearMap.finrank_range_add_finrank_ker (dotForm M_hyp)
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrt
    omega
  refine ⟨M_hyp, hMne, Submodule.eq_of_le_of_finrank_eq ?_ (hH.trans hker_rank.symm)⟩
  rwa [← hφ_eq]

end NumberField

end
