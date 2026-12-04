module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharp Behrend Lower Bound for 3AP-Free Sets

This module sharpens Mathlib's `Behrend.roth_lower_bound` (which gives an exponent constant of
`-4`) to Behrend's sharp asymptotic constant `-2 * √(log 4) + o(1)`.

By optimizing the dimension and digit-base parameters in `Behrend.bound_aux` via
`PaperLib.Behrend.sharpN N = ⌊√(2 * log N / log 2)⌋₊` and
`PaperLib.Behrend.sharpD N = ⌊(N : ℝ) ^ (sharpN N)⁻¹ / 2⌋₊`, we control both the `n` rounding
error and the `n * d ^ 2` denominator loss within `O((log N) ^ (1 / 4))`, obtaining the
`(2 * √(log 4) + o(1)) * √(log N)` lower bound on `rothNumberNat N` and on `3AP`-free subsets of
`Finset.Icc 1 N`.

## Main definitions

* `PaperLib.Behrend.sharpN`: optimal dimension parameter `⌊√(2 * log N / log 2)⌋₊` for Behrend's
  sharp construction.
* `PaperLib.Behrend.sharpD`: optimal half-base parameter `⌊(N : ℝ) ^ (sharpN N)⁻¹ / 2⌋₊` for
  Behrend's sharp construction.

## Main results

* `PaperLib.Behrend.sharpN_def`, `PaperLib.Behrend.sharpD_def`,
  `PaperLib.Behrend.two_le_sharpN`, `PaperLib.Behrend.sharpN_le_sqrt`,
  `PaperLib.Behrend.one_le_sharpD`, `PaperLib.Behrend.two_mul_sharpD_sub_one_pow_sharpN_le`,
  `PaperLib.Behrend.sharp_bound_aux`: unfolding, positivity, and growth bounds for `sharpN` and
  `sharpD`.
* `PaperLib.Behrend.exists_threeAPFree_Icc_of_sphere`: shifts a large Behrend sphere image into
  `Finset.Icc 1 N` while preserving `ThreeAPFree` and cardinality.
* `PaperLib.Behrend.exists_const_rothNumberNat_ge_sharp_behrend`: explicit `(log N) ^ (1 / 4)`
  error bound for `N ≥ 16`.
* `PaperLib.Behrend.exists_rothNumberNat_sharp_lower_bound`: sharp
  `(2 * √(log 4) + ε) * √(log N)` strict lower bound on `rothNumberNat N`.
* `PaperLib.Behrend.exists_threeAPFree_Icc_sharp_lower_bound`: sharp lower bound for `3AP`-free
  subsets of `Finset.Icc 1 N`.
* `PaperLib.Behrend.exists_rothNumberNat_o_bound_of_forall_pos`,
  `PaperLib.Behrend.exists_rothNumberNat_sharp_o_bound`: `o(1)`-error function forms valid for all
  `N ≥ 2`.
* `PaperLib.Behrend.threeAPFree_witness_sixteen`, `PaperLib.Behrend.four_le_rothNumberNat_sixteen`:
  concrete `N = 16` witness `{1, 2, 4, 5} ⊆ Finset.Icc 1 16`.

## References

* F. A. Behrend (1946), *On sets of integers which contain no three terms in arithmetical
  progression*, Proc. Nat. Acad. Sci. U.S.A. **32**, 331–332,
  DOI `10.1073/pnas.32.12.331`.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge University Press,
  DOI `10.1017/cbo9780511755149`.
-/

public section

namespace PaperLib.Behrend

open Finset

/-! ### 1. Sharp Behrend parameters and admissibility for `N ≥ 16` -/

/-- Optimal dimension parameter `⌊√(2 * log N / log 2)⌋₊` for Behrend's sharp construction. -/
noncomputable def sharpN (N : ℕ) : ℕ :=
  ⌊Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)⌋₊

/-- Unfolding equation for `PaperLib.Behrend.sharpN`. -/
theorem sharpN_def (N : ℕ) :
    sharpN N = ⌊Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2)⌋₊ := by
  rw [sharpN]

/-- Optimal half-base parameter `⌊(N : ℝ) ^ (sharpN N : ℝ)⁻¹ / 2⌋₊` for Behrend's sharp
construction. -/
noncomputable def sharpD (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ (sharpN N : ℝ)⁻¹ / 2⌋₊

/-- Unfolding equation for `PaperLib.Behrend.sharpD`. -/
theorem sharpD_def (N : ℕ) :
    sharpD N = ⌊(N : ℝ) ^ (sharpN N : ℝ)⁻¹ / 2⌋₊ := by
  rw [sharpD]

private lemma log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_lt_one : Real.log 2 < 1 :=
  Real.log_two_lt_d9.trans (by norm_num)

private lemma one_lt_log_sixteen : 1 < Real.log 16 := by
  have h4 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h4]
  linarith [Real.log_two_gt_d9]

private lemma log_sixteen_le_log {N : ℕ} (hN : 16 ≤ N) : Real.log 16 ≤ Real.log (N : ℝ) :=
  Real.log_le_log (by norm_num) (by exact_mod_cast hN)

private lemma four_le_two_mul_log_div_log_two {N : ℕ} (hN : 16 ≤ N) :
    4 ≤ 2 * Real.log (N : ℝ) / Real.log 2 := by
  have h16 : (4 : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hpow : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by norm_num; exact_mod_cast hN)
    rwa [Real.log_pow, Nat.cast_ofNat] at hpow
  rw [le_div_iff₀ log_two_pos]
  linarith [log_two_pos]

/-- For `N ≥ 16`, the dimension parameter satisfies `2 ≤ PaperLib.Behrend.sharpN N`. -/
theorem two_le_sharpN {N : ℕ} (hN : 16 ≤ N) : 2 ≤ sharpN N := by
  rw [sharpN_def, Nat.le_floor_iff (Real.sqrt_nonneg _), Nat.cast_ofNat]
  refine Real.le_sqrt_of_sq_le ?_
  norm_num
  exact four_le_two_mul_log_div_log_two hN

/-- `PaperLib.Behrend.sharpN N` is bounded above by `√(2 * log N / log 2)`. -/
theorem sharpN_le_sqrt (N : ℕ) :
    (sharpN N : ℝ) ≤ Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) := by
  rw [sharpN_def]
  exact Nat.floor_le (Real.sqrt_nonneg _)

private lemma sharpN_mul_log_two_le_log {N : ℕ} (hN : 16 ≤ N) :
    (sharpN N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
  have hL : 2 * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h4 : 4 * Real.log 2 ≤ Real.log (N : ℝ) := by
      have hpow : Real.log ((2 : ℝ) ^ (4 : ℕ)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) (by norm_num; exact_mod_cast hN)
      rwa [Real.log_pow, Nat.cast_ofNat] at hpow
    linarith [log_two_pos]
  have hsqrt : Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) ≤ Real.log (N : ℝ) / Real.log 2 := by
    refine Real.sqrt_le_iff.mpr ⟨div_nonneg (by linarith [log_two_pos]) log_two_pos.le, ?_⟩
    rw [div_pow, le_div_iff₀ (pow_pos log_two_pos 2)]
    have hdiv : 2 * Real.log (N : ℝ) / Real.log 2 * (Real.log 2) ^ 2 =
        2 * Real.log 2 * Real.log (N : ℝ) := by
      field_simp [log_two_pos.ne']
    rw [hdiv]
    nlinarith [log_two_pos]
  calc
    (sharpN N : ℝ) * Real.log 2
        ≤ Real.sqrt (2 * Real.log (N : ℝ) / Real.log 2) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (sharpN_le_sqrt N) log_two_pos.le
    _ ≤ (Real.log (N : ℝ) / Real.log 2) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hsqrt log_two_pos.le
    _ = Real.log (N : ℝ) := div_mul_cancel₀ _ log_two_pos.ne'

/-- For `N ≥ 16`, the half-base parameter satisfies `1 ≤ PaperLib.Behrend.sharpD N`. -/
theorem one_le_sharpD {N : ℕ} (hN : 16 ≤ N) : 1 ≤ sharpD N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (sharpN N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (two_le_sharpN hN))
  rw [sharpD_def, Nat.one_le_floor_iff, one_le_div zero_lt_two]
  rw [← Real.log_le_log_iff zero_lt_two (Real.rpow_pos_of_pos hNpos _), Real.log_rpow hNpos]
  rw [inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm]
  exact sharpN_mul_log_two_le_log hN

/-- For `N ≥ 16`, `(2 * PaperLib.Behrend.sharpD N - 1) ^ PaperLib.Behrend.sharpN N ≤ N`. -/
theorem two_mul_sharpD_sub_one_pow_sharpN_le {N : ℕ} (hN : 16 ≤ N) :
    (2 * sharpD N - 1) ^ sharpN N ≤ N := by
  have hpow : (2 * sharpD N - 1) ^ sharpN N ≤ (2 * sharpD N) ^ sharpN N :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) _
  refine hpow.trans ?_
  suffices hreal : ((2 * sharpD N : ℕ) : ℝ) ^ sharpN N ≤ (N : ℝ) by exact_mod_cast hreal
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have h2d : ((2 * sharpD N : ℕ) : ℝ) ≤ (N : ℝ) ^ (sharpN N : ℝ)⁻¹ := by
    push_cast
    rw [← le_div_iff₀' zero_lt_two, sharpD_def]
    exact Nat.floor_le (by positivity)
  have hn_ne : (sharpN N : ℝ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (two_le_sharpN hN)).ne'
  calc
    ((2 * sharpD N : ℕ) : ℝ) ^ sharpN N
        ≤ ((N : ℝ) ^ (sharpN N : ℝ)⁻¹) ^ sharpN N :=
          pow_le_pow_left₀ (by positivity) h2d _
    _ = (N : ℝ) ^ ((sharpN N : ℝ)⁻¹ * (sharpN N : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNnonneg]
    _ = (N : ℝ) := by rw [inv_mul_cancel₀ hn_ne, Real.rpow_one]

/-- For `N ≥ 16`, `Behrend.bound_aux` instantiated at `sharpN N` and `sharpD N` bounds
`rothNumberNat N` from below. -/
theorem sharp_bound_aux {N : ℕ} (hN : 16 ≤ N) :
    (sharpD N : ℝ) ^ (sharpN N - 2) / (sharpN N : ℝ) ≤ (rothNumberNat N : ℝ) := by
  have hd : sharpD N ≠ 0 := Nat.ne_of_gt (one_le_sharpD hN)
  have hn : 2 ≤ sharpN N := two_le_sharpN hN
  refine (_root_.Behrend.bound_aux hd hn).trans ?_
  exact_mod_cast rothNumberNat.mono (two_mul_sharpD_sub_one_pow_sharpN_le hN)

/-! ### 2. Shifting Behrend spheres into `Finset.Icc 1 N` -/

/-- Shifting a large Behrend sphere image `(Behrend.sphere n d k).image (Behrend.map (2 * d - 1))`
by `+ 1` yields a `ThreeAPFree` subset of `Finset.Icc 1 N` of cardinality `#(Behrend.sphere n d k)`
whenever `1 ≤ d` and `(2 * d - 1) ^ n ≤ N`. -/
theorem exists_threeAPFree_Icc_of_sphere {n d N : ℕ} (hd : 1 ≤ d)
    (hpow : (2 * d - 1) ^ n ≤ N) :
    ∃ k : ℕ, ∃ S ⊆ Finset.Icc 1 N,
      S = ((_root_.Behrend.sphere n d k).image (_root_.Behrend.map (2 * d - 1))).image (· + 1) ∧
      ThreeAPFree (S : Set ℕ) ∧
      ((d ^ n : ℕ) : ℝ) / ((n : ℝ) * (d : ℝ) ^ 2) ≤ (S.card : ℝ) := by
  obtain ⟨k, hk⟩ := _root_.Behrend.exists_large_sphere n d
  set T : Finset ℕ := (_root_.Behrend.sphere n d k).image (_root_.Behrend.map (2 * d - 1))
  set S : Finset ℕ := T.image (· + 1)
  refine ⟨k, S, ?_, rfl, ?_, ?_⟩
  · intro y hy
    rcases mem_image.mp hy with ⟨z, hz, rfl⟩
    rcases mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [mem_Icc]
    refine ⟨Nat.le_add_left 1 _, ?_⟩
    have hx_box : x ∈ _root_.Behrend.box n d := _root_.Behrend.sphere_subset_box hx
    have hmap_le :
        _root_.Behrend.map (2 * d - 1) x ≤ ∑ i : Fin n, (d - 1) * (2 * d - 1) ^ (i : ℕ) :=
      _root_.Behrend.map_le_of_mem_box hx_box
    have hbase : 2 * d - 1 = 2 * (d - 1) + 1 := by omega
    have hlt : _root_.Behrend.map (2 * d - 1) x < (2 * d - 1) ^ n := by
      calc
        _root_.Behrend.map (2 * d - 1) x
            ≤ ∑ i : Fin n, (d - 1) * (2 * (d - 1) + 1) ^ (i : ℕ) := by
              simpa [hbase] using hmap_le
        _ < (2 * (d - 1) + 1) ^ n := _root_.Behrend.sum_lt
        _ = (2 * d - 1) ^ n := by rw [hbase]
    exact lt_of_lt_of_le hlt hpow
  · have hT : ThreeAPFree (T : Set ℕ) := _root_.Behrend.threeAPFree_image_sphere
    intro a ha b hb c hc habc
    rw [coe_image, Set.mem_image] at ha hb hc
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    rcases hc with ⟨c', hc', rfl⟩
    have habc' : a' + c' = b' + b' := by omega
    have ha_eq := hT ha' hb' hc' habc'
    omega
  · have hinj_shift : Set.InjOn (· + 1 : ℕ → ℕ) (T : Set ℕ) :=
      fun _ _ _ _ h ↦ Nat.add_right_cancel h
    have hinj_map :
        Set.InjOn (_root_.Behrend.map (2 * d - 1))
          (_root_.Behrend.sphere n d k : Set (Fin n → ℕ)) := by
      refine _root_.Behrend.map_injOn.mono fun x hx ↦ ?_
      rw [mem_coe] at hx
      intro i
      have hxi : x i < d := _root_.Behrend.mem_box.mp (_root_.Behrend.sphere_subset_box hx) i
      omega
    have hcard : S.card = #(_root_.Behrend.sphere n d k) := by
      rw [card_image_of_injOn hinj_shift, card_image_of_injOn hinj_map]
    rw [hcard]
    simpa [Nat.cast_pow, Nat.cast_mul] using hk

private lemma addRothNumber_Icc_one (N : ℕ) :
    addRothNumber (Finset.Icc 1 N) = rothNumberNat N := by
  rw [← Finset.Ico_add_one_right_eq_Icc 1 N, addRothNumber_Ico]
  simp

/-! ### 3. Analytic estimates for the sharp Behrend lower bound -/

private lemma exp_four_add_nonneg_ge {t : ℝ} (ht : 4 ≤ t) : 12 * t ≤ Real.exp t := by
  have h1 : (2.718 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have h4 : (48 : ℝ) ≤ Real.exp 4 := by
    have hpow : (2.718 : ℝ) ^ (4 : ℕ) ≤ (Real.exp 1) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1.le 4
    have h4eq : (Real.exp 1) ^ (4 : ℕ) = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith [show (48 : ℝ) ≤ (2.718 : ℝ) ^ (4 : ℕ) by norm_num, h4eq]
  have hs : t - 4 + 1 ≤ Real.exp (t - 4) := Real.add_one_le_exp (t - 4)
  have hexp : Real.exp t = Real.exp 4 * Real.exp (t - 4) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  have : 0 ≤ t - 4 := sub_nonneg.mpr ht
  nlinarith

private lemma log_rpow_quarter_bound {L : ℝ} (hL : 1 ≤ L) :
    Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hq : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos (1 / 4)
  have h1 : Real.log (L ^ (1 / 4 : ℝ)) ≤ L ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hq
  rw [Real.log_rpow hLpos] at h1
  linarith

private lemma small_log_le_const_rpow_quarter {L : ℝ} (hL1 : 1 ≤ L) (hL64 : L ≤ 64) :
    L ≤ 24 * L ^ (1 / 4 : ℝ) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have h34_pow : (L ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (24 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    have hmul : (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) := by norm_num
    rw [hmul, Real.rpow_natCast]
    have hL3 : L ^ (3 : ℕ) ≤ (64 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ hLpos.le hL64 3
    linarith [show (64 : ℝ) ^ (3 : ℕ) ≤ (24 : ℝ) ^ (4 : ℕ) by norm_num]
  have h34_le : L ^ (3 / 4 : ℝ) ≤ 24 := by
    by_contra hlt
    push Not at hlt
    have hgt : (24 : ℝ) ^ (4 : ℕ) < (L ^ (3 / 4 : ℝ)) ^ (4 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hsplit : L = L ^ (3 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  conv_lhs => rw [hsplit]
  exact mul_le_mul_of_nonneg_right h34_le (Real.rpow_nonneg hLpos.le _)

private lemma one_le_rpow_quarter {L : ℝ} (hL : 1 ≤ L) : 1 ≤ L ^ (1 / 4 : ℝ) :=
  Real.one_le_rpow hL (by norm_num)

private lemma two_mul_sqrt_log_four_eq {L : ℝ} (hL : 0 ≤ L) :
    Real.sqrt (2 * L / Real.log 2) * Real.log 2 = Real.sqrt (Real.log 4) * Real.sqrt L ∧
    2 * L / Real.sqrt (2 * L / Real.log 2) = Real.sqrt (Real.log 4) * Real.sqrt L := by
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have hlog4_nonneg : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : Real.sqrt (2 * L / Real.log 2) * Real.log 2 =
      Real.sqrt (Real.log 4) * Real.sqrt L := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog4_nonneg, Real.sq_sqrt hL,
      hlog4]
    field_simp [log_two_pos.ne']
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · simp
  have hu_pos : 0 < Real.sqrt (2 * L / Real.log 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_iff hu_pos.ne']
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog4_nonneg, Real.sq_sqrt hL,
    Real.sq_sqrt (by positivity), hlog4]
  field_simp [log_two_pos.ne']

private lemma sharp_behrend_small_N {N : ℕ} (hN : 16 ≤ N) (hL64 : Real.log (N : ℝ) ≤ 64) :
    (N : ℝ) * Real.exp
      (-2 * Real.sqrt (Real.log 4) * Real.sqrt (Real.log (N : ℝ)) -
        30 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ≤
      (rothNumberNat N : ℝ) := by
  set L : ℝ := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL1 : 1 ≤ L := le_trans one_lt_log_sixteen.le (log_sixteen_le_log hN)
  have hq1 : 1 ≤ L ^ (1 / 4 : ℝ) := one_le_rpow_quarter hL1
  have hL24 : L ≤ 24 * L ^ (1 / 4 : ℝ) := small_log_le_const_rpow_quarter hL1 hL64
  have hn_lt_16 : (sharpN N : ℝ) < 16 := by
    refine lt_of_le_of_lt (sharpN_le_sqrt N) ?_
    rw [Real.sqrt_lt' (by norm_num)]
    have hlog2_lb : (0.6 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    rw [div_lt_iff₀ log_two_pos]
    nlinarith
  have hn_pos : (0 : ℝ) < (sharpN N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (two_le_sharpN hN))
  have hd_ge1 : (1 : ℝ) ≤ (sharpD N : ℝ) := by exact_mod_cast one_le_sharpD hN
  have hbound : (1 / 16 : ℝ) ≤ (rothNumberNat N : ℝ) := by
    calc
      (1 / 16 : ℝ) ≤ 1 / (sharpN N : ℝ) :=
        one_div_le_one_div_of_le hn_pos hn_lt_16.le
      _ ≤ (sharpD N : ℝ) ^ (sharpN N - 2) / (sharpN N : ℝ) := by
        gcongr
        exact one_le_pow₀ hd_ge1
      _ ≤ (rothNumberNat N : ℝ) := sharp_bound_aux hN
  have hexp_neg : L - 2 * Real.sqrt (Real.log 4) * Real.sqrt L - 30 * L ^ (1 / 4 : ℝ) ≤
      -Real.log 16 := by
    have hlog16 : Real.log 16 ≤ 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
      linarith [log_two_lt_one]
    have hsqrt_nonneg : 0 ≤ 2 * Real.sqrt (Real.log 4) * Real.sqrt L := by positivity
    linarith
  have hLHS : (N : ℝ) * Real.exp
      (-2 * Real.sqrt (Real.log 4) * Real.sqrt L - 30 * L ^ (1 / 4 : ℝ)) ≤ 1 / 16 := by
    calc
      (N : ℝ) * Real.exp (-2 * Real.sqrt (Real.log 4) * Real.sqrt L - 30 * L ^ (1 / 4 : ℝ))
          = Real.exp L *
              Real.exp (-2 * Real.sqrt (Real.log 4) * Real.sqrt L - 30 * L ^ (1 / 4 : ℝ)) := by
            rw [Real.exp_log hNpos]
      _ = Real.exp (L - 2 * Real.sqrt (Real.log 4) * Real.sqrt L - 30 * L ^ (1 / 4 : ℝ)) := by
            rw [← Real.exp_add]
            ring_nf
      _ ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr hexp_neg
      _ = 1 / 16 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  exact hLHS.trans hbound

private lemma sharp_behrend_large_N {N : ℕ} (hN : 16 ≤ N) (hL64 : 64 ≤ Real.log (N : ℝ)) :
    (N : ℝ) * Real.exp
      (-2 * Real.sqrt (Real.log 4) * Real.sqrt (Real.log (N : ℝ)) -
        30 * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ≤
      (rothNumberNat N : ℝ) := by
  set L : ℝ := Real.log (N : ℝ)
  set u : ℝ := Real.sqrt (2 * L / Real.log 2)
  set n : ℕ := sharpN N
  set x : ℝ := (N : ℝ) ^ (n : ℝ)⁻¹ / 2
  set d : ℕ := sharpD N
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hq1 : 1 ≤ L ^ (1 / 4 : ℝ) := one_le_rpow_quarter hL1
  have hu_gt_13 : 13 < u := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hlog2_ub : Real.log 2 < (0.7 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
    rw [lt_div_iff₀ log_two_pos]
    nlinarith
  have hn_le_u : (n : ℝ) ≤ u := sharpN_le_sqrt N
  have hu_sub_one_lt_n : u - 1 < (n : ℝ) := by
    simpa [n, sharpN_def] using Nat.sub_one_lt_floor u
  have hu_half_le_n : u / 2 ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge2 : 2 ≤ n := two_le_sharpN hN
  set t : ℝ := Real.sqrt (L * Real.log 2 / 2)
  have ht_ge4 : 4 ≤ t := by
    refine Real.le_sqrt_of_sq_le ?_
    have hlog2_lb : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
    nlinarith
  have ht_eq : t = L / u := by
    have hu_pos : 0 < u := by linarith
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hLpos.le hu_pos.le)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [log_two_pos.ne', hLpos.ne']
  have hu_eq_t : u = (2 / Real.log 2) * t := by
    rw [ht_eq]
    have hu_pos : 0 < u := by linarith
    have hu2 : u ^ 2 = 2 * L / Real.log 2 := Real.sq_sqrt (by positivity)
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero log_two_pos.ne' hu_pos.ne')]
    have hmul : u * (Real.log 2 * u) = u ^ 2 * Real.log 2 := by ring
    rw [hmul, hu2, div_mul_cancel₀ _ log_two_pos.ne']
  have h4u_le_expt : 4 * u ≤ Real.exp t := by
    have h8_le : 4 * u ≤ 12 * t := by
      rw [hu_eq_t]
      have hlog2_lb : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
      have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
      have hcoef : 4 * (2 / Real.log 2) ≤ 12 := by
        rw [mul_div_assoc', div_le_iff₀ log_two_pos]
        linarith
      calc
        4 * ((2 / Real.log 2) * t) = (4 * (2 / Real.log 2)) * t := by ring
        _ ≤ 12 * t := mul_le_mul_of_nonneg_right hcoef ht_nonneg
    exact h8_le.trans (exp_four_add_nonneg_ge ht_ge4)
  have h2n_le_x : 2 * (n : ℝ) ≤ x := by
    have ht_le_Ln : t ≤ L / (n : ℝ) := by
      rw [ht_eq]
      exact div_le_div_of_nonneg_left hLpos.le hn_pos hn_le_u
    have hexpt_le : Real.exp t ≤ (N : ℝ) ^ (n : ℝ)⁻¹ := by
      calc
        Real.exp t ≤ Real.exp (L / (n : ℝ)) := Real.exp_le_exp.mpr ht_le_Ln
        _ = Real.exp (Real.log (N : ℝ) * (n : ℝ)⁻¹) := by rw [div_eq_mul_inv]
        _ = (N : ℝ) ^ (n : ℝ)⁻¹ := (Real.rpow_def_of_pos hNpos _).symm
    calc
      2 * (n : ℝ) ≤ 2 * u := by linarith
      _ ≤ Real.exp t / 2 := by linarith
      _ ≤ (N : ℝ) ^ (n : ℝ)⁻¹ / 2 := div_le_div_of_nonneg_right hexpt_le zero_le_two
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hd_ge_half_x : x * (1 - 1 / x) ≤ (d : ℝ) := by
    have hsub : x - 1 < (d : ℝ) := by
      simpa [d, sharpD_def, x, n] using Nat.sub_one_lt_floor x
    have heq : x * (1 - 1 / x) = x - 1 := by
      field_simp [hx_pos.ne']
    linarith
  have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / x) ^ n := by
    have ha : (-2 : ℝ) ≤ -(1 / x) := by
      rw [neg_le_neg_iff]
      exact (div_le_one hx_pos).mpr hx_ge1 |>.trans (by norm_num)
    have hb := one_add_mul_le_pow ha n
    have hnx : (n : ℝ) / x ≤ 1 / 2 := by
      rw [div_le_iff₀ hx_pos]
      linarith
    have h12 : 1 / 2 ≤ 1 + (n : ℝ) * -(1 / x) := by
      have hmul : (n : ℝ) * -(1 / x) = -((n : ℝ) / x) := by ring
      linarith
    simpa [sub_eq_add_neg] using h12.trans hb
  have hdn_lb : (N : ℝ) / (2 * (2 : ℝ) ^ n) ≤ (d : ℝ) ^ n := by
    have h0 : 0 ≤ x * (1 - 1 / x) := by
      have : 0 ≤ 1 - 1 / x := sub_nonneg.mpr ((div_le_one hx_pos).mpr hx_ge1)
      exact mul_nonneg hx_pos.le this
    have hpow_d : (x * (1 - 1 / x)) ^ n ≤ (d : ℝ) ^ n := pow_le_pow_left₀ h0 hd_ge_half_x n
    have hxn : x ^ n = (N : ℝ) / (2 : ℝ) ^ n := by
      rw [show x = (N : ℝ) ^ (n : ℝ)⁻¹ / 2 from rfl, div_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hNpos.le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    calc
      (N : ℝ) / (2 * (2 : ℝ) ^ n) = x ^ n * (1 / 2) := by rw [hxn]; ring
      _ ≤ x ^ n * (1 - 1 / x) ^ n := by gcongr
      _ = (x * (1 - 1 / x)) ^ n := (mul_pow _ _ _).symm
      _ ≤ (d : ℝ) ^ n := hpow_d
  have hd2_ub : (d : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / (n : ℝ)) / 4 := by
    have hd_le_x : (d : ℝ) ≤ x := by
      simpa [d, sharpD_def, x, n] using Nat.floor_le hx_pos.le
    have hd_sq : (d : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_x 2
    have hx2 : x ^ 2 = (N : ℝ) ^ (2 / (n : ℝ)) / 4 := by
      rw [show x = (N : ℝ) ^ (n : ℝ)⁻¹ / 2 from rfl, div_pow, ← Real.rpow_natCast,
        ← Real.rpow_mul hNpos.le, inv_mul_eq_div, Nat.cast_ofNat]
      norm_num
    linarith [hd_sq, hx2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast one_le_sharpD hN
  have haux_exp :
      (N : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 - (2 / (n : ℝ)) * L -
          Real.log ((n : ℝ) / 2)) ≤
        (d : ℝ) ^ (n - 2) / (n : ℝ) := by
    have hd_sub : (d : ℝ) ^ (n - 2) = (d : ℝ) ^ n / (d : ℝ) ^ 2 :=
      pow_sub₀ (d : ℝ) hd_pos.ne' hn_ge2
    have h2n_eq : Real.exp (-(n : ℝ) * Real.log 2) = ((2 : ℝ) ^ n)⁻¹ := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two]
    have hN2n_eq : Real.exp (2 / (n : ℝ) * L) = (N : ℝ) ^ (2 / (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hNpos, mul_comm L (2 / (n : ℝ))]
    have hn2_eq : Real.exp (Real.log ((n : ℝ) / 2)) = (n : ℝ) / 2 :=
      Real.exp_log (div_pos hn_pos zero_lt_two)
    have hsplit_exp :
        (N : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 - (2 / (n : ℝ)) * L -
            Real.log ((n : ℝ) / 2)) =
          ((N : ℝ) / (2 * (2 : ℝ) ^ n)) / ((n : ℝ) * ((N : ℝ) ^ (2 / (n : ℝ)) / 4)) := by
      rw [Real.exp_sub, Real.exp_sub, h2n_eq, hN2n_eq, hn2_eq]
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hN2n_ne : (N : ℝ) ^ (2 / (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      field_simp [hn_pos.ne', h2n_ne, hN2n_ne]
      norm_num
    rw [hsplit_exp, hd_sub]
    conv_rhs => rw [div_div, mul_comm]
    gcongr
  have hu_ident := two_mul_sqrt_log_four_eq hLpos.le
  have hround :
      (n : ℝ) * Real.log 2 + (2 / (n : ℝ)) * L - 2 * Real.sqrt (Real.log 4) * Real.sqrt L ≤
        2 * L ^ (1 / 4 : ℝ) := by
    have hdiff :
        (n : ℝ) * Real.log 2 + (2 / (n : ℝ)) * L - 2 * Real.sqrt (Real.log 4) * Real.sqrt L =
          -((u - (n : ℝ)) * Real.log 2) + 2 * L * (u - (n : ℝ)) / ((n : ℝ) * u) := by
      have hu_pos : 0 < u := by linarith
      have hmain : 2 * Real.sqrt (Real.log 4) * Real.sqrt L = u * Real.log 2 + 2 * L / u := by
        linarith [hu_ident.1, hu_ident.2]
      rw [hmain]
      field_simp [hn_pos.ne', hu_pos.ne']
      ring
    have hu_n_nonneg : 0 ≤ u - (n : ℝ) := sub_nonneg.mpr hn_le_u
    have hu_n_lt1 : u - (n : ℝ) < 1 := by linarith
    have hu_pos : 0 < u := by linarith
    have h1 : -((u - (n : ℝ)) * Real.log 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg hu_n_nonneg log_two_pos.le)
    have hnu : u ^ 2 / 2 ≤ (n : ℝ) * u := by
      have : u / 2 * u ≤ (n : ℝ) * u := mul_le_mul_of_nonneg_right hu_half_le_n hu_pos.le
      linarith [show u / 2 * u = u ^ 2 / 2 by ring]
    have hu2 : u ^ 2 = 2 * L / Real.log 2 := Real.sq_sqrt (by positivity)
    have h2 : 2 * L * (u - (n : ℝ)) / ((n : ℝ) * u) ≤ 2 * Real.log 2 := by
      calc
        2 * L * (u - (n : ℝ)) / ((n : ℝ) * u)
            ≤ 2 * L * 1 / ((n : ℝ) * u) := by
              gcongr
        _ ≤ 2 * L * 1 / (u ^ 2 / 2) := by
              gcongr
        _ = 2 * Real.log 2 := by
              rw [hu2]
              field_simp [log_two_pos.ne', hLpos.ne']
    have h2log2 : 2 * Real.log 2 ≤ 2 * L ^ (1 / 4 : ℝ) := by
      calc
        2 * Real.log 2 ≤ 2 * 1 := by linarith [log_two_lt_one]
        _ ≤ 2 * L ^ (1 / 4 : ℝ) := by linarith [hq1]
    linarith
  have hlog_n2 : Real.log ((n : ℝ) / 2) ≤ 2 * L ^ (1 / 4 : ℝ) := by
    have hn2_pos : 0 < (n : ℝ) / 2 := div_pos hn_pos zero_lt_two
    have h2log2_ge1 : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hn2_le_sqrt : (n : ℝ) / 2 ≤ Real.sqrt L := by
      have hu2_le : u / 2 ≤ Real.sqrt L := by
        have hu_sq : (u / 2) ^ 2 ≤ L := by
          rw [div_pow, show u ^ 2 = 2 * L / Real.log 2 from Real.sq_sqrt (by positivity)]
          norm_num
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), div_le_iff₀ log_two_pos]
          nlinarith [h2log2_ge1]
        exact Real.le_sqrt_of_sq_le hu_sq
      linarith
    have hlog_le : Real.log ((n : ℝ) / 2) ≤ Real.log (Real.sqrt L) :=
      Real.log_le_log hn2_pos hn2_le_sqrt
    have hsqrt_log : Real.log (Real.sqrt L) = Real.log L / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow hLpos]
      ring
    linarith [log_rpow_quarter_bound hL1, hlog_le, hsqrt_log]
  have hq_nonneg : 0 ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg hLpos.le (1 / 4)
  have hexp_cmp :
      -2 * Real.sqrt (Real.log 4) * Real.sqrt L - 30 * L ^ (1 / 4 : ℝ) ≤
        -(n : ℝ) * Real.log 2 - (2 / (n : ℝ)) * L - Real.log ((n : ℝ) / 2) := by
    linarith [hround, hlog_n2, hq_nonneg]
  calc
    (N : ℝ) * Real.exp (-2 * Real.sqrt (Real.log 4) * Real.sqrt L - 30 * L ^ (1 / 4 : ℝ))
        ≤ (N : ℝ) * Real.exp
            (-(n : ℝ) * Real.log 2 - (2 / (n : ℝ)) * L - Real.log ((n : ℝ) / 2)) := by
          gcongr
    _ ≤ (d : ℝ) ^ (n - 2) / (n : ℝ) := haux_exp
    _ ≤ (rothNumberNat N : ℝ) := sharp_bound_aux hN

/-! ### 4. Main sharp Behrend lower bounds and `N = 16` witness -/

/-- **Sharp Behrend lower bound with `(log N) ^ (1 / 4)` error term**: there exists `C > 0` such
that for every `N ≥ 16`,
`N * exp (-2 * √(log 4) * √(log N) - C * (log N) ^ (1 / 4)) ≤ rothNumberNat N`. -/
theorem exists_const_rothNumberNat_ge_sharp_behrend :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
      (N : ℝ) * Real.exp
        (-2 * Real.sqrt (Real.log 4) * Real.sqrt (Real.log (N : ℝ)) -
          C * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ≤
        (rothNumberNat N : ℝ) := by
  refine ⟨30, by norm_num, fun N hN ↦ ?_⟩
  rcases le_total (Real.log (N : ℝ)) 64 with h64 | h64
  · exact sharp_behrend_small_N hN h64
  · exact sharp_behrend_large_N hN h64

/-- **Behrend's sharp asymptotic lower bound on `rothNumberNat`**: for every `ε > 0`, there exists
`N₀` such that for all `N ≥ N₀`,
`N * exp (-(2 * √(log 4) + ε) * √(log N)) < rothNumberNat N`. -/
theorem exists_rothNumberNat_sharp_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp
        (-(2 * Real.sqrt (Real.log 4) + ε) * Real.sqrt (Real.log (N : ℝ))) <
        (rothNumberNat N : ℝ) := by
  obtain ⟨C, _, hbound⟩ := exists_const_rothNumberNat_ge_sharp_behrend
  refine ⟨max 16 (Nat.ceil (Real.exp ((C / ε) ^ 4)) + 1), fun N hN ↦ ?_⟩
  have hN16 : 16 ≤ N := le_trans (le_max_left _ _) hN
  have hN_gt : Real.exp ((C / ε) ^ 4) < (N : ℝ) := by
    have hceil : Nat.ceil (Real.exp ((C / ε) ^ 4)) + 1 ≤ N :=
      le_trans (le_max_right _ _) hN
    have h1 : Real.exp ((C / ε) ^ 4) ≤ (Nat.ceil (Real.exp ((C / ε) ^ 4)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp ((C / ε) ^ 4)) : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (Real.exp ((C / ε) ^ 4)) < N)
    exact lt_of_le_of_lt h1 h2
  set L : ℝ := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le (by linarith [one_lt_log_sixteen])
    (log_sixteen_le_log hN16)
  have hpow4 : (C / ε) ^ (4 : ℕ) < L := by
    rwa [← Real.lt_log_iff_exp_lt hNpos] at hN_gt
  have hCdiv_lt : C / ε < L ^ (1 / 4 : ℝ) := by
    by_contra hle
    push Not at hle
    have hpow_le : (L ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (C / ε) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hle 4
    have hL_eq : (L ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      norm_num
    linarith
  have hq_pos : 0 < L ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hLpos (1 / 4)
  have hsqrt_eq : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) = Real.sqrt L := by
    rw [← Real.rpow_add hLpos, Real.sqrt_eq_rpow]
    norm_num
  have herr_lt : C * L ^ (1 / 4 : ℝ) < ε * Real.sqrt L := by
    have h1 : C < ε * L ^ (1 / 4 : ℝ) := by
      rw [mul_comm]
      exact (div_lt_iff₀ hε).mp hCdiv_lt
    have h2 : C * L ^ (1 / 4 : ℝ) < (ε * L ^ (1 / 4 : ℝ)) * L ^ (1 / 4 : ℝ) :=
      mul_lt_mul_of_pos_right h1 hq_pos
    rw [mul_assoc, hsqrt_eq] at h2
    exact h2
  have hexp_lt :
      -(2 * Real.sqrt (Real.log 4) + ε) * Real.sqrt L <
        -2 * Real.sqrt (Real.log 4) * Real.sqrt L - C * L ^ (1 / 4 : ℝ) := by
    linarith
  calc
    (N : ℝ) * Real.exp (-(2 * Real.sqrt (Real.log 4) + ε) * Real.sqrt L)
        < (N : ℝ) * Real.exp
            (-2 * Real.sqrt (Real.log 4) * Real.sqrt L - C * L ^ (1 / 4 : ℝ)) := by
          gcongr
    _ ≤ (rothNumberNat N : ℝ) := hbound N hN16

/-- **Behrend's sharp asymptotic lower bound on `{1, ..., N}`**: for every `ε > 0`, there exists
`N₀` such that for all `N ≥ N₀`, there exists a `ThreeAPFree` subset `S ⊆ Finset.Icc 1 N` with
`N * exp (-(2 * √(log 4) + ε) * √(log N)) < S.card`. -/
theorem exists_threeAPFree_Icc_sharp_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ S ⊆ Finset.Icc 1 N, ThreeAPFree (S : Set ℕ) ∧
        (N : ℝ) * Real.exp
          (-(2 * Real.sqrt (Real.log 4) + ε) * Real.sqrt (Real.log (N : ℝ))) <
          (S.card : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := exists_rothNumberNat_sharp_lower_bound ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨S, hSsub, hScard, hSAP⟩ := addRothNumber_spec (Finset.Icc 1 N)
  rw [addRothNumber_Icc_one] at hScard
  refine ⟨S, hSsub, hSAP, ?_⟩
  rw [hScard]
  exact hN₀ N hN

private lemma one_le_rothNumberNat {N : ℕ} (hN : 1 ≤ N) : 1 ≤ rothNumberNat N := by
  have hsub : ({0} : Finset ℕ) ⊆ Finset.range N := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_range.mpr hN
  have hfree : ThreeAPFree (({0} : Finset ℕ) : Set ℕ) := by
    simp
  rw [rothNumberNat_def]
  simpa using hfree.le_addRothNumber hsub

/-- **`o(1)` function form of a Behrend-type lower bound**: given `c ≥ 0`, if for every `ε > 0`
all sufficiently large `N` satisfy `N * exp (-(c + ε) * √(log N)) ≤ rothNumberNat N`, then there
exists `o : ℕ → ℝ` with `o N → 0` as `N → ∞` such that for all `N ≥ 2`,
`N * exp (-(c + o N) * √(log N)) ≤ rothNumberNat N`. -/
theorem exists_rothNumberNat_o_bound_of_forall_pos {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-(c + ε) * Real.sqrt (Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ)) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 2 ≤ N →
        (N : ℝ) * Real.exp (-(c + o N) * Real.sqrt (Real.log (N : ℝ))) ≤
          (rothNumberNat N : ℝ) := by
  classical
  let rawN0 : ℕ → ℕ := fun k ↦
    Classical.choose (hbound (1 / ((k + 1 : ℕ) : ℝ)) (by positivity))
  have rawN0_spec : ∀ k N : ℕ, rawN0 k ≤ N →
      (N : ℝ) * Real.exp
        (-(c + 1 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (N : ℝ))) ≤
        (rothNumberNat N : ℝ) := fun k ↦
    Classical.choose_spec (hbound (1 / ((k + 1 : ℕ) : ℝ)) (by positivity))
  have hts : ∃ thresholdSeq : ℕ → ℕ,
      thresholdSeq 0 = Nat.max 2 (rawN0 0) ∧
      (∀ k, thresholdSeq (k + 1) = Nat.max (thresholdSeq k + 1) (rawN0 (k + 1))) ∧
      StrictMono thresholdSeq := by
    refine ⟨Nat.rec (Nat.max 2 (rawN0 0)) (fun k prev ↦ Nat.max (prev + 1) (rawN0 (k + 1))),
      rfl, fun _ ↦ rfl, ?_⟩
    exact strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  obtain ⟨thresholdSeq, thresholdSeq_zero, thresholdSeq_succ, thresholdSeq_strictMono⟩ := hts
  have exists_lt_thresholdSeq : ∀ N : ℕ, ∃ k : ℕ, N < thresholdSeq k := fun N ↦
    ⟨N + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (thresholdSeq_strictMono.id_le (N + 1))⟩
  have thresholdSeq_bound : ∀ k N : ℕ, thresholdSeq k ≤ N →
      (N : ℝ) * Real.exp
        (-(c + 1 / ((k + 1 : ℕ) : ℝ)) * Real.sqrt (Real.log (N : ℝ))) ≤
        (rothNumberNat N : ℝ) := by
    intro k N hN
    cases k with
    | zero =>
      rw [thresholdSeq_zero] at hN
      exact rawN0_spec 0 N (le_trans (le_max_right _ _) hN)
    | succ k =>
      rw [thresholdSeq_succ] at hN
      exact rawN0_spec (k + 1) N (le_trans (le_max_right _ _) hN)
  let idx : ℕ → ℕ := fun N ↦ Nat.find (exists_lt_thresholdSeq N)
  let o : ℕ → ℝ := fun N ↦
    if N < thresholdSeq 0 then Real.sqrt (Real.log (N : ℝ))
    else 1 / (((idx N - 1) + 1 : ℕ) : ℝ)
  refine ⟨o, ?_, fun N hN2 ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨thresholdSeq (K + 1), fun N hN ↦ ?_⟩
    have hnot_lt : ¬ N < thresholdSeq 0 :=
      not_lt.mpr (le_trans (thresholdSeq_strictMono.monotone (Nat.zero_le _)) hN)
    have hidx_gt : K + 1 < idx N := by
      by_contra hle
      push Not at hle
      have hspec : N < thresholdSeq (idx N) :=
        Nat.find_spec (exists_lt_thresholdSeq N)
      have hmono := thresholdSeq_strictMono.monotone hle
      omega
    have hK_le : K + 1 ≤ idx N - 1 + 1 := by omega
    have hdiv_lt : 1 / (((idx N - 1) + 1 : ℕ) : ℝ) < ε := by
      refine lt_of_le_of_lt ?_ hK
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hK_le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg]
    · simpa [o, hnot_lt] using hdiv_lt
    · simp only [o, hnot_lt, ↓reduceIte]
      positivity
  · by_cases hlt : N < thresholdSeq 0
    · have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
      have hsqrt_pos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hsq : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) = Real.log (N : ℝ) :=
        Real.mul_self_sqrt hlog_pos.le
      have hexp_le :
          Real.exp (-(c + o N) * Real.sqrt (Real.log (N : ℝ))) ≤
            Real.exp (-Real.log (N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hc_nonneg : 0 ≤ c * Real.sqrt (Real.log (N : ℝ)) :=
          mul_nonneg hc hsqrt_pos.le
        simp only [o, hlt, ↓reduceIte]
        nlinarith
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      calc
        (N : ℝ) * Real.exp (-(c + o N) * Real.sqrt (Real.log (N : ℝ)))
            ≤ (N : ℝ) * Real.exp (-Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left hexp_le hNpos.le
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hNpos, mul_inv_cancel₀ hNpos.ne']
        _ ≤ (rothNumberNat N : ℝ) := by exact_mod_cast one_le_rothNumberNat (by omega)
    · have : thresholdSeq 0 ≤ N := not_lt.mp hlt
      have hidx_pos : 0 < idx N := by
        by_contra h0
        have h0eq : idx N = 0 := by omega
        have hspec : N < thresholdSeq (idx N) :=
          Nat.find_spec (exists_lt_thresholdSeq N)
        rw [h0eq] at hspec
        omega
      have hk_le : thresholdSeq (idx N - 1) ≤ N := by
        have hmin := Nat.find_min (exists_lt_thresholdSeq N)
          (Nat.sub_lt hidx_pos one_pos)
        exact not_lt.mp hmin
      simpa [o, hlt] using thresholdSeq_bound (idx N - 1) N hk_le

/-- **`o(1)` function form of Behrend's sharp lower bound**: there exists `o : ℕ → ℝ` with
`o N → 0` as `N → ∞` such that for all `N ≥ 2`,
`N * exp (-(2 * √(log 4) + o N) * √(log N)) ≤ rothNumberNat N`. -/
theorem exists_rothNumberNat_sharp_o_bound :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ N : ℕ, 2 ≤ N →
        (N : ℝ) * Real.exp
          (-(2 * Real.sqrt (Real.log 4) + o N) * Real.sqrt (Real.log (N : ℝ))) ≤
          (rothNumberNat N : ℝ) := by
  refine exists_rothNumberNat_o_bound_of_forall_pos (by positivity) fun ε hε ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_rothNumberNat_sharp_lower_bound ε hε
  exact ⟨N₀, fun N hN ↦ (hN₀ N hN).le⟩

/-- Concrete `N = 16` witness: `{1, 2, 4, 5}` is a `ThreeAPFree` subset of `Finset.Icc 1 16` of
cardinality `4`. -/
theorem threeAPFree_witness_sixteen :
    ({1, 2, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 16 ∧
      ThreeAPFree (({1, 2, 4, 5} : Finset ℕ) : Set ℕ) ∧
      ({1, 2, 4, 5} : Finset ℕ).card = 4 := by
  refine ⟨by decide, ?_, by decide⟩
  simp only [ThreeAPFree, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) c (rfl | rfl | rfl | rfl) h <;>
    omega

/-- Concrete `N = 16` lower bound `4 ≤ rothNumberNat 16` via
`PaperLib.Behrend.threeAPFree_witness_sixteen`. -/
theorem four_le_rothNumberNat_sixteen : 4 ≤ rothNumberNat 16 := by
  obtain ⟨hsub, hAP, hcard⟩ := threeAPFree_witness_sixteen
  rw [← addRothNumber_Icc_one 16, ← hcard]
  exact hAP.le_addRothNumber hsub

end PaperLib.Behrend
