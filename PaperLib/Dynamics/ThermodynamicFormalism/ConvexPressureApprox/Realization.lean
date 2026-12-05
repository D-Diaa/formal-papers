module

public import PaperLib.Dynamics.ThermodynamicFormalism.ConvexPressureApprox.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Marker-Separated Block-Coding Realization & Kucherenko–Quas Convex-Pressure Approximation

Marker-separated block-coding realization of finite piecewise-affine convex functions as
topological pressures of locally constant potentials on a fixed full shift
`OneSidedMarkovSpace (FullRel (Fin M))` (`M ≥ 2`), the Kucherenko–Quas convex-pressure
approximation theorems on compact subintervals and open half-lines `(α, ∞)`, and nontrivial
positive/negative witnesses.

## Main declarations

- Piecewise-affine realization: `Dynamics.exists_locallyConstant_approx_max_affine`.
- Kucherenko–Quas convex-pressure approximation:
  `Dynamics.exists_locallyConstant_approx_of_hasSupportingInterceptsInOn`,
  `Dynamics.exists_seq_locallyConstant_tendsto_pressure_of_Ioi`,
  `Dynamics.exists_fullShift_seq_locallyConstant_tendsto_pressure`.
- Nontrivial positive and negative witnesses: `Dynamics.hasSupportingInterceptsIn_const_half`,
  `Dynamics.hasSupportingInterceptsIn_max_zero_id_add`,
  `Dynamics.not_hasSupportingInterceptsIn_log_two_add_one`,
  `Dynamics.exists_isLocallyConstantPotential_nontrivial`,
  `Dynamics.exists_continuous_not_isLocallyConstantPotential`.
-/

@[expose] public section

open Filter Finset Set Topology

namespace Dynamics

/-! ### 1. Marker-Separated Block Coding on Fixed Full Shifts -/

section MarkerBlockCoding

private abbrev FullSpace (M : ℕ) := OneSidedMarkovSpace (FullRel (Fin M))

private abbrev fullShift (M : ℕ) := oneSidedMarkovShift (FullRel (Fin M))

private abbrev blockLen (k r m : ℕ) : ℕ := r + (2 * k + 1) + m * r

private lemma blockLen_eq (k r m : ℕ) : blockLen k r m = r + (2 * k + 1) + m * r := rfl

private lemma blockLen_pos (k r m : ℕ) : 0 < blockLen k r m := by dsimp [blockLen]; omega

private def sym0 {M : ℕ} (hM : 2 ≤ M) : Fin M := ⟨0, by omega⟩

private def sym1 {M : ℕ} (hM : 2 ≤ M) : Fin M := ⟨1, by omega⟩

private lemma sym0_ne_sym1 {M : ℕ} (hM : 2 ≤ M) : sym0 hM ≠ sym1 hM := fun h ↦ by
  simpa [sym0, sym1] using congrArg Fin.val h

private def blockTag {M k : ℕ} (hM : 2 ≤ M) (j : Fin k) (i : Fin (2 * k + 1)) : Fin M :=
  if i.1 = 2 * j.1 + 1 then sym0 hM else sym1 hM

private lemma blockTag_injective {M k : ℕ} (hM : 2 ≤ M) {j₁ j₂ : Fin k}
    (h : blockTag hM j₁ = blockTag hM j₂) : j₁ = j₂ := by
  have h1 := congrFun h ⟨2 * j₁.1 + 1, by omega⟩
  dsimp only [blockTag] at h1; rw [ite_eq_left rfl] at h1
  by_contra hne; rw [ite_eq_right (by omega : 2 * j₁.1 + 1 ≠ 2 * j₂.1 + 1)] at h1
  exact sym0_ne_sym1 hM h1

private def encodePayload {M : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    (u : Fin m → Fin (r - 1) → Fin M) (idx : Fin (m * r)) : Fin M :=
  if h : idx.1 % r < r - 1 then
    u ⟨idx.1 / r, Nat.div_lt_of_lt_mul (mul_comm m r ▸ idx.2)⟩ ⟨idx.1 % r, h⟩
  else sym1 hM

private lemma encodePayload_injective {M : ℕ} (hM : 2 ≤ M) {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    Function.Injective (encodePayload hM r m) := by
  intro u₁ u₂ h; refine funext fun blk ↦ funext fun rem ↦ ?_
  have hidx_lt : blk.1 * r + rem.1 < m * r := by
    have : blk.1 + 1 ≤ m := blk.2; have : rem.1 < r := by omega
    nlinarith
  have hdiv : (blk.1 * r + rem.1) / r = blk.1 := by
    rw [mul_comm blk.1 r, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (blk.1 * r + rem.1) % r = rem.1 := by
    rw [mul_comm blk.1 r, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have heval := congrFun h ⟨blk.1 * r + rem.1, hidx_lt⟩
  simp only [encodePayload, hmod, hdiv, dite_eq_left rem.2] at heval; exact heval

private noncomputable def safePayloads {M : ℕ} (hM : 2 ≤ M) (r m : ℕ) :
    Finset (Fin (m * r) → Fin M) := by classical exact univ.image (encodePayload hM r m)

private lemma card_safePayloads {M : ℕ} (hM : 2 ≤ M) {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (safePayloads hM r m).card = M ^ (m * (r - 1)) := by
  classical
  rw [safePayloads, card_image_of_injective _ (encodePayload_injective hM hr m), card_univ,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    ← pow_mul, mul_comm]

private def mkBlock {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ) (j : Fin k) (v : Fin (m * r) → Fin M)
    (idx : Fin (blockLen k r m)) : Fin M :=
  if idx.1 < r then sym0 hM
  else if h2 : idx.1 < r + (2 * k + 1) then blockTag hM j ⟨idx.1 - r, by omega⟩
  else v ⟨idx.1 - (r + (2 * k + 1)), by have := blockLen_eq k r m; omega⟩

private lemma mkBlock_no_internal_marker {M k r m : ℕ} (hM : 2 ≤ M) (hr : 2 ≤ r) {j : Fin k}
    {v : Fin (m * r) → Fin M} (hv : v ∈ safePayloads hM r m) {x : FullSpace M}
    (hx : ∀ i : Fin (blockLen k r m), x.1 i.1 = mkBlock hM r m j v i) {d : ℕ}
    (hd1 : 1 ≤ d) (hd2 : d < blockLen k r m) : ∃ i : Fin r, x.1 (d + i.1) ≠ sym0 hM := by
  classical
  have hbl := blockLen_eq k r m
  by_cases h1 : d ≤ r
  · refine ⟨⟨r - d, by omega⟩, ?_⟩
    rw [show d + (r - d) = r by omega, hx ⟨r, by omega⟩]
    simp [mkBlock, blockTag, (sym0_ne_sym1 hM).symm]
  · by_cases h2 : d < r + (2 * k + 1)
    · by_cases h3 : d + 1 < r + (2 * k + 1) ∧ d - r = 2 * j.1 + 1
      · refine ⟨⟨1, by omega⟩, ?_⟩; rw [hx ⟨d + 1, by omega⟩]
        simp [mkBlock, blockTag, show ¬ d + 1 < r by omega, h3.1,
          show d + 1 - r ≠ 2 * j.1 + 1 by omega, (sym0_ne_sym1 hM).symm]
      · refine ⟨⟨0, by omega⟩, ?_⟩; rw [add_zero, hx ⟨d, by omega⟩]
        simp [mkBlock, blockTag, show ¬ d < r by omega, h2,
          show d - r ≠ 2 * j.1 + 1 by omega, (sym0_ne_sym1 hM).symm]
    · obtain ⟨u, _, rfl⟩ := mem_image.mp hv; let p₀ := d - (r + (2 * k + 1))
      have hq : p₀ / r < m := Nat.div_lt_of_lt_mul (mul_comm m r ▸ (by omega : p₀ < m * r))
      let t := p₀ / r * r + (r - 1)
      have hdm : p₀ / r * r + p₀ % r = p₀ := by rw [mul_comm]; exact Nat.div_add_mod p₀ r
      have hml : p₀ % r < r := Nat.mod_lt p₀ (by omega)
      have ht_ge : p₀ ≤ t := by dsimp only [t]; omega
      have ht_lt : t < p₀ + r := by dsimp only [t]; omega
      have ht_mr : t < m * r := by
        have hmul : (p₀ / r + 1) * r ≤ m * r := Nat.mul_le_mul_right r hq
        dsimp only [t]; rw [add_mul, one_mul] at hmul; omega
      have ht_mod : t % r = r - 1 := by
        dsimp only [t]; rw [mul_comm (p₀ / r) r, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨t - p₀, by omega⟩, ?_⟩
      rw [show d + (t - p₀) = r + (2 * k + 1) + t by omega, hx ⟨r + (2 * k + 1) + t, by omega⟩]
      simp only [mkBlock, ite_eq_right (by omega : ¬ r + (2 * k + 1) + t < r),
        dite_eq_right (by omega : ¬ r + (2 * k + 1) + t < r + (2 * k + 1)),
        Nat.add_sub_cancel_left, encodePayload, dite_eq_right (by omega : ¬ t % r < r - 1)]
      exact (sym0_ne_sym1 hM).symm

private abbrev hasMarker {M : ℕ} (hM : 2 ≤ M) (r : ℕ) (x : FullSpace M) : Prop :=
  ∀ i : Fin r, x.1 i.1 = sym0 hM

private def isValidBlock {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    (W : Fin k → Finset (Fin (m * r) → Fin M)) (j : Fin k) (x : FullSpace M) : Prop :=
  ∃ v ∈ W j, ∀ i : Fin (blockLen k r m), x.1 i.1 = mkBlock hM r m j v i

private lemma isValidBlock_unique {M k r m : ℕ} (hM : 2 ≤ M)
    {W : Fin k → Finset (Fin (m * r) → Fin M)} {j₁ j₂ : Fin k} {x : FullSpace M}
    (h1 : isValidBlock hM r m W j₁ x) (h2 : isValidBlock hM r m W j₂ x) : j₁ = j₂ := by
  have hbl := blockLen_eq k r m; obtain ⟨v₁, _, hv₁⟩ := h1; obtain ⟨v₂, _, hv₂⟩ := h2
  refine blockTag_injective hM (funext fun i ↦ ?_)
  have e1 := hv₁ ⟨r + i.1, by omega⟩; have e2 := hv₂ ⟨r + i.1, by omega⟩
  simp only [mkBlock, ite_eq_right (by omega : ¬ r + i.1 < r),
    dite_eq_left (by omega : r + i.1 < r + (2 * k + 1)), Nat.add_sub_cancel_left] at e1 e2
  exact e1.symm.trans e2

private noncomputable def blockPot {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    (W : Fin k → Finset (Fin (m * r) → Fin M)) (s : Fin k → ℝ) (P : ℝ) (x : FullSpace M) : ℝ := by
  classical
  exact if hasMarker hM r x then
    if h : ∃ j : Fin k, isValidBlock hM r m W j x ∧
        hasMarker hM r ((fullShift M)^[blockLen k r m] x) then (blockLen k r m : ℝ) * s h.choose
    else -P
  else if ∃ d : Fin (blockLen k r m), hasMarker hM r ((fullShift M)^[d.1] x) then 0 else -P

private lemma blockPot_of_valid {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    {W : Fin k → Finset (Fin (m * r) → Fin M)} (s : Fin k → ℝ) (P : ℝ) {j : Fin k} {x : FullSpace M}
    (hv : isValidBlock hM r m W j x) (hn : hasMarker hM r ((fullShift M)^[blockLen k r m] x)) :
    blockPot hM r m W s P x = (blockLen k r m : ℝ) * s j := by
  classical
  have hbl := blockLen_eq k r m; have ⟨v, _, hvx⟩ := hv
  have hm : hasMarker hM r x := fun i ↦ by rw [hvx ⟨i.1, by omega⟩]; simp [mkBlock, i.2]
  have hex : ∃ j', isValidBlock hM r m W j' x ∧
      hasMarker hM r ((fullShift M)^[blockLen k r m] x) := ⟨j, hv, hn⟩
  dsimp only [blockPot]; rw [ite_eq_left hm, dite_eq_left hex]
  congr 1; exact congrArg s (isValidBlock_unique hM hex.choose_spec.1 hv)

private lemma blockPot_of_nomark_next {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    (W : Fin k → Finset (Fin (m * r) → Fin M)) (s : Fin k → ℝ) (P : ℝ) {x : FullSpace M}
    (hnm : ¬ hasMarker hM r x)
    (hn : ∃ d : Fin (blockLen k r m), hasMarker hM r ((fullShift M)^[d.1] x)) :
    blockPot hM r m W s P x = 0 := by
  classical dsimp only [blockPot]; rw [ite_eq_right hnm, ite_eq_left hn]

private lemma isLocallyConstantAtLevel_blockPot {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    (W : Fin k → Finset (Fin (m * r) → Fin M)) (s : Fin k → ℝ) (P : ℝ) :
    IsLocallyConstantAtLevel (FullRel (Fin M)) (blockLen k r m + r) (blockPot hM r m W s P) := by
  classical
  intro x y hxy
  have hm (d : ℕ) (hd : d ≤ blockLen k r m) :
      hasMarker hM r ((fullShift M)^[d] x) ↔ hasMarker hM r ((fullShift M)^[d] y) :=
    forall_congr' fun i ↦ by
      simp only [oneSidedMarkovShift_iterate_val_apply, hxy (i.1 + d) (by omega)]
  have hv (j : Fin k) : isValidBlock hM r m W j x ↔ isValidBlock hM r m W j y :=
    exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ by rw [hxy i.1 (by omega)]
  have h1 : hasMarker hM r x ↔ hasMarker hM r y := by simpa using hm 0 (Nat.zero_le _)
  have h2 := exists_congr fun j ↦ and_congr (hv j) (hm (blockLen k r m) le_rfl)
  have h3 := exists_congr fun d : Fin (blockLen k r m) ↦ hm d.1 d.2.le
  dsimp only [blockPot]; by_cases hx : hasMarker hM r x
  · rw [ite_eq_left hx, ite_eq_left (h1.mp hx)]
    by_cases hvx : ∃ j : Fin k, isValidBlock hM r m W j x ∧
        hasMarker hM r ((fullShift M)^[blockLen k r m] x)
    · rw [dite_eq_left hvx, dite_eq_left (h2.mp hvx)]; congr 2
      exact isValidBlock_unique hM hvx.choose_spec.1 ((hv _).mpr (h2.mp hvx).choose_spec.1)
    · rw [dite_eq_right hvx, dite_eq_right (mt h2.mpr hvx)]
  · rw [ite_eq_right hx, ite_eq_right (mt h1.mpr hx)]
    by_cases hdx : ∃ d : Fin (blockLen k r m), hasMarker hM r ((fullShift M)^[d.1] x)
    · rw [ite_eq_left hdx, ite_eq_left (h3.mp hdx)]
    · rw [ite_eq_right hdx, ite_eq_right (mt h3.mpr hdx)]

private lemma blockPot_bounds {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    (W : Fin k → Finset (Fin (m * r) → Fin M)) (s : Fin k → ℝ) {P S : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hs : ∀ j, |s j| ≤ S) (x : FullSpace M) :
    -((blockLen k r m : ℝ) * S + P) ≤ blockPot hM r m W s P x ∧
      blockPot hM r m W s P x ≤ (blockLen k r m : ℝ) * S := by
  classical
  have hnn : (0 : ℝ) ≤ (blockLen k r m : ℝ) := Nat.cast_nonneg _
  dsimp only [blockPot]; split_ifs with h1 h2 h3
  · have := abs_le.mp (hs h2.choose); exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

private lemma blockPot_smul_bounds {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ)
    (W : Fin k → Finset (Fin (m * r) → Fin M)) (s : Fin k → ℝ) {P S : ℝ}
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hs : ∀ j, |s j| ≤ S) (t : ℝ) (x : FullSpace M) :
    -(|t| * ((blockLen k r m : ℝ) * S + P)) ≤ (t • blockPot hM r m W s P) x ∧
      (t • blockPot hM r m W s P) x ≤ |t| * ((blockLen k r m : ℝ) * S + P) :=
  abs_le.mp (by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨(blockPot_bounds hM r m W s hP hS hs x).1,
      (blockPot_bounds hM r m W s hP hS hs x).2.trans (by linarith)⟩) (abs_nonneg t))

private def concatBlocks {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ) (j : Fin k) {p : ℕ}
    (u : Fin p → Fin (m * r) → Fin M) (idx : Fin (p * blockLen k r m)) : Fin M :=
  mkBlock hM r m j
    (u ⟨idx.1 / blockLen k r m, Nat.div_lt_of_lt_mul (mul_comm p (blockLen k r m) ▸ idx.2)⟩)
    ⟨idx.1 % blockLen k r m, Nat.mod_lt _ (blockLen_pos k r m)⟩

private lemma concatBlocks_injective {M k : ℕ} (hM : 2 ≤ M) (r m : ℕ) (j : Fin k) (p : ℕ) :
    Function.Injective (concatBlocks hM r m j (p := p)) := by
  intro u₁ u₂ h; refine funext fun blk ↦ funext fun t ↦ ?_
  have hbl := blockLen_eq k r m; have hN0 := blockLen_pos k r m
  have hoff : r + (2 * k + 1) + t.1 < blockLen k r m := by omega
  have hidx : blk.1 * blockLen k r m + (r + (2 * k + 1) + t.1) < p * blockLen k r m := by
    have : blk.1 + 1 ≤ p := blk.2; nlinarith
  have hdiv : (blk.1 * blockLen k r m + (r + (2 * k + 1) + t.1)) / blockLen k r m = blk.1 := by
    rw [mul_comm blk.1 _, Nat.mul_add_div hN0, Nat.div_eq_of_lt hoff, add_zero]
  have hmod : (blk.1 * blockLen k r m + (r + (2 * k + 1) + t.1)) % blockLen k r m =
      r + (2 * k + 1) + t.1 := by rw [mul_comm blk.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  have heval := congrFun h ⟨blk.1 * blockLen k r m + (r + (2 * k + 1) + t.1), hidx⟩
  simp only [concatBlocks, hdiv, hmod, mkBlock,
    ite_eq_right (by omega : ¬ r + (2 * k + 1) + t.1 < r),
    dite_eq_right (by omega : ¬ r + (2 * k + 1) + t.1 < r + (2 * k + 1)),
    Nat.add_sub_cancel_left] at heval; exact heval

private lemma birkhoffSum_blockPot_of_valid {M k r m : ℕ} (hM : 2 ≤ M) (hr : 2 ≤ r)
    {W : Fin k → Finset (Fin (m * r) → Fin M)} (hW : ∀ j, W j ⊆ safePayloads hM r m)
    {s : Fin k → ℝ} {P : ℝ} {j : Fin k} {x : FullSpace M} (hvalid : isValidBlock hM r m W j x)
    (hnext : hasMarker hM r ((fullShift M)^[blockLen k r m] x)) :
    birkhoffSum (fullShift M) (blockPot hM r m W s P) (blockLen k r m) x =
      (blockLen k r m : ℝ) * s j := by
  have hN0 := blockLen_pos k r m; obtain ⟨v, hvW, hvx⟩ := hvalid
  have hrest : ∀ i ∈ range (blockLen k r m), i ≠ 0 →
      blockPot hM r m W s P ((fullShift M)^[i] x) = 0 := fun i hi h0 ↦ by
    have hi_lt : i < blockLen k r m := mem_range.mp hi
    refine blockPot_of_nomark_next hM r m W s P (fun hm ↦ ?_)
      ⟨⟨blockLen k r m - i, by omega⟩, by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi_lt.le]; exact hnext⟩
    obtain ⟨l, hl⟩ := mkBlock_no_internal_marker hM hr (hW j hvW) hvx (by omega) hi_lt
    have hml := hm l; rw [oneSidedMarkovShift_iterate_val_apply, Nat.add_comm] at hml; exact hl hml
  rw [birkhoffSum, sum_eq_single 0 hrest (fun h ↦ (h (mem_range.mpr hN0)).elim)]
  simpa using blockPot_of_valid hM r m s P ⟨v, hvW, hvx⟩ hnext

private lemma le_sftTopologicalPressure_blockPot {M k r m : ℕ} (hM : 2 ≤ M) (hr : 2 ≤ r)
    {W : Fin k → Finset (Fin (m * r) → Fin M)} (hW : ∀ j, W j ⊆ safePayloads hM r m)
    {s : Fin k → ℝ} {P S : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S) (hs : ∀ j, |s j| ≤ S)
    {j : Fin k} (hj_ne : (W j).Nonempty) (t : ℝ) :
    Real.log ((W j).card : ℝ) / (blockLen k r m : ℝ) + t * s j ≤
      sftTopologicalPressure (FullRel (Fin M)) (t • blockPot hM r m W s P) := by
  classical
  have hbl := blockLen_eq k r m; have hN0 := blockLen_pos k r m
  have hNpos : (0 : ℝ) < (blockLen k r m : ℝ) := Nat.cast_pos.mpr hN0
  have : Nonempty (FullSpace M) := ⟨constOneSidedFull (sym0 hM)⟩
  let φ := blockPot hM r m W s P
  have htφ := blockPot_smul_bounds hM r m W s hP hS hs t
  refine le_sftTopologicalPressure_of_frequently (fun y ↦ (htφ y).1) (fun y ↦ (htφ y).2)
    fun K ↦ ?_
  let p := max K 1; refine ⟨p * blockLen k r m, Nat.le_mul_of_pos_right p hN0, ?_⟩
  let x₀ := constOneSidedFull (sym0 hM)
  let U : Finset (Fin p → Fin (m * r) → Fin M) := Fintype.piFinset fun _ ↦ W j
  have hsum_u (u) (hu : u ∈ U) : birkhoffSum (fullShift M) φ (p * blockLen k r m)
      (prependFull (concatBlocks hM r m j u) x₀) = (p : ℝ) * ((blockLen k r m : ℝ) * s j) := by
    let y := prependFull (concatBlocks hM r m j u) x₀
    have hblk (blk : Fin p) : birkhoffSum (fullShift M) φ (blockLen k r m)
        ((fullShift M)^[blk.1 * blockLen k r m] y) = (blockLen k r m : ℝ) * s j := by
      refine birkhoffSum_blockPot_of_valid hM hr hW
        ⟨u blk, (Fintype.mem_piFinset.mp hu) blk, fun i ↦ ?_⟩ (fun i ↦ ?_)
      · rw [oneSidedMarkovShift_iterate_val_apply, prependFull_val_apply,
          dite_eq_left (by have : blk.1 + 1 ≤ p := blk.2; nlinarith [i.2])]
        have hdiv : (i.1 + blk.1 * blockLen k r m) / blockLen k r m = blk.1 := by
          rw [Nat.add_comm, mul_comm blk.1 _, Nat.mul_add_div hN0, Nat.div_eq_of_lt i.2, add_zero]
        have hmod : (i.1 + blk.1 * blockLen k r m) % blockLen k r m = i.1 := by
          rw [Nat.add_comm, mul_comm blk.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        simp only [concatBlocks, hdiv, hmod]
      · rw [← Function.iterate_add_apply, oneSidedMarkovShift_iterate_val_apply,
          prependFull_val_apply]
        by_cases hlt : i.1 + (blockLen k r m + blk.1 * blockLen k r m) < p * blockLen k r m
        · rw [dite_eq_left hlt]
          have hmod : (i.1 + (blockLen k r m + blk.1 * blockLen k r m)) % blockLen k r m = i.1 := by
            rw [show i.1 + (blockLen k r m + blk.1 * blockLen k r m) =
                blockLen k r m * (blk.1 + 1) + i.1 by ring,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i.1 < blockLen k r m)]
          simp only [concatBlocks, hmod, mkBlock, ite_eq_left i.2]
        · rw [dite_eq_right hlt]; rfl
    have hind (q : ℕ) (hq : q ≤ p) : birkhoffSum (fullShift M) φ
        (q * blockLen k r m) y = (q : ℝ) * ((blockLen k r m : ℝ) * s j) := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.succ_mul, birkhoffSum_add_right_apply, ih (Nat.le_of_succ_le hq),
          hblk ⟨q, hq⟩, Nat.cast_succ, add_mul, one_mul]
    exact hind p le_rfl
  have hZ_ge : ((W j).card : ℝ) ^ p * Real.exp (t * ((p : ℝ) * ((blockLen k r m : ℝ) * s j))) ≤
      sftPartitionSum (FullRel (Fin M)) (t • φ) (p * blockLen k r m) := by
    refine le_trans ?_
      (le_csSup (bddAbove_sftTransferOp_iterate_one (fun y ↦ (htφ y).2) (p * blockLen k r m))
        ⟨x₀, rfl⟩)
    dsimp only; rw [sftTransferOp_iterate_fullRel_eq_sum]
    calc _ = ∑ _u ∈ U, Real.exp (t * ((p : ℝ) * ((blockLen k r m : ℝ) * s j))) := by
          rw [sum_const, nsmul_eq_mul, show U.card = (W j).card ^ p by
            simp [U, Fintype.card_piFinset], Nat.cast_pow]
      _ = ∑ u ∈ U, Real.exp (birkhoffSum (fullShift M) (t • φ) (p * blockLen k r m)
            (prependFull (concatBlocks hM r m j u) x₀)) :=
          sum_congr rfl fun u hu ↦ by
            rw [show birkhoffSum (fullShift M) (t • φ) (p * blockLen k r m)
              (prependFull (concatBlocks hM r m j u) x₀) =
              t * birkhoffSum (fullShift M) φ (p * blockLen k r m)
                (prependFull (concatBlocks hM r m j u) x₀) by simp [birkhoffSum, mul_sum],
              hsum_u u hu]
      _ = ∑ w ∈ U.image (concatBlocks hM r m j), Real.exp (birkhoffSum (fullShift M)
            (t • φ) (p * blockLen k r m) (prependFull w x₀)) :=
          (sum_image (f := fun w ↦ Real.exp (birkhoffSum (fullShift M) (t • φ)
            (p * blockLen k r m) (prependFull w x₀)))
            fun _ _ _ _ h ↦ concatBlocks_injective hM r m j p h).symm
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have hW_pos : (0 : ℝ) < ((W j).card : ℝ) := Nat.cast_pos.mpr hj_ne.card_pos
  have hp_pos : 0 < p := lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
  have hpN_pos : (0 : ℝ) < ((p * blockLen k r m : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hlog := Real.log_le_log (mul_pos (pow_pos hW_pos p) (Real.exp_pos _)) hZ_ge
  rw [Real.log_mul (pow_pos hW_pos p).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
  rw [le_div_iff₀ hpN_pos, Nat.cast_mul]
  have : (Real.log ((W j).card : ℝ) / (blockLen k r m : ℝ) + t * s j) *
      ((p : ℝ) * (blockLen k r m : ℝ)) =
      (p : ℝ) * Real.log ((W j).card : ℝ) + t * ((p : ℝ) * ((blockLen k r m : ℝ) * s j)) := by
    field_simp [hNpos.ne']
  linarith

private def takeWord {A : Type*} {L : ℕ} (d : ℕ) (hd : d ≤ L) (w : Fin L → A) : Fin d → A :=
  fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 hd⟩

private def dropWord {A : Type*} {L : ℕ} (d : ℕ) (w : Fin L → A) : Fin (L - d) → A :=
  fun i ↦ w ⟨d + i.1, by omega⟩

private def appendWord {A : Type*} {d L : ℕ} (hd : d ≤ L) (u : Fin d → A)
    (v : Fin (L - d) → A) : Fin L → A :=
  fun i ↦ if h : i.1 < d then u ⟨i.1, h⟩ else v ⟨i.1 - d, by omega⟩

private def wordSplitEquiv {A : Type*} {d L : ℕ} (hd : d ≤ L) :
    (Fin L → A) ≃ (Fin d → A) × (Fin (L - d) → A) where
  toFun w := (takeWord d hd w, dropWord d w)
  invFun p := appendWord hd p.1 p.2
  left_inv w := funext fun i ↦ by
    dsimp [appendWord, takeWord, dropWord]; split_ifs with h
    · rfl
    · congr 1; exact Fin.ext (Nat.add_sub_cancel' (not_lt.mp h))
  right_inv p := Prod.ext (funext fun i ↦ by simp [takeWord, appendWord, i.2])
    (funext fun i ↦ by simp [dropWord, appendWord, show ¬ d + i.1 < d by omega])

private lemma sum_comp_dropWord {M d L : ℕ} (hd : d ≤ L) (f : (Fin (L - d) → Fin M) → ℝ) :
    (∑ w : Fin L → Fin M, f (dropWord d w)) = (M : ℝ) ^ d * ∑ w' : Fin (L - d) → Fin M, f w' := by
  rw [Fintype.sum_equiv (wordSplitEquiv hd) (fun w ↦ f (dropWord d w))
    (fun p : (Fin d → Fin M) × (Fin (L - d) → Fin M) ↦ f p.2) fun _ ↦ rfl, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

private lemma shift_prependFull_drop {A : Type*} {d L : ℕ} (hd : d ≤ L) (w : Fin L → A)
    (x : OneSidedMarkovSpace (FullRel A)) :
    (oneSidedMarkovShift (FullRel A))^[d] (prependFull w x) = prependFull (dropWord d w) x := by
  refine Subtype.ext (funext fun k ↦ ?_)
  rw [oneSidedMarkovShift_iterate_val_apply, prependFull_val_apply, prependFull_val_apply]
  by_cases hk : k + d < L
  · rw [dite_eq_left hk, dite_eq_left (by omega : k < L - d)]; simp only [dropWord, Nat.add_comm]
  · rw [dite_eq_right hk, dite_eq_right (by omega : ¬ k < L - d),
      show k + d - L = k - (L - d) by omega]

private noncomputable def blockWt {M : ℕ} (φ : FullSpace M → ℝ) (t μ : ℝ) (L : ℕ)
    (x : FullSpace M) (w : Fin L → Fin M) : ℝ :=
  Real.exp (t * birkhoffSum (fullShift M) φ L (prependFull w x) - (L : ℝ) * μ)

private lemma blockWt_nonneg {M : ℕ} (φ : FullSpace M → ℝ) (t μ : ℝ) (L : ℕ) (x : FullSpace M)
    (w : Fin L → Fin M) : 0 ≤ blockWt φ t μ L x w := (Real.exp_pos _).le

private lemma blockWt_pen_step {M L : ℕ} (hL1 : 1 ≤ L) (φ : FullSpace M → ℝ) {P : ℝ} (t μ : ℝ)
    (x : FullSpace M) (F : Finset (Fin L → Fin M)) (hF : ∀ w ∈ F, φ (prependFull w x) = -P) :
    ∑ w ∈ F, blockWt φ t μ L x w ≤
      (M : ℝ) * Real.exp (-t * P - μ) * ∑ w : Fin (L - 1) → Fin M, blockWt φ t μ (L - 1) x w := by
  have hterm (w : Fin L → Fin M) (hw : w ∈ F) :
      blockWt φ t μ L x w = Real.exp (-t * P - μ) * blockWt φ t μ (L - 1) x (dropWord 1 w) := by
    have hS : birkhoffSum (fullShift M) φ L (prependFull w x) = -P +
        birkhoffSum (fullShift M) φ (L - 1) (prependFull (dropWord 1 w) x) := by
      have hsplit := birkhoffSum_add_right_apply (fullShift M) φ 1 (L - 1) (prependFull w x)
      rw [Nat.add_sub_cancel' hL1, birkhoffSum_one_apply, shift_prependFull_drop hL1,
        hF w hw] at hsplit
      exact hsplit
    simp only [blockWt, hS, ← Real.exp_add]; congr 1
    have hLc : (L : ℝ) = 1 + ((L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L = 1 + (L - 1))
    rw [hLc]; ring
  calc _ = ∑ w ∈ F, Real.exp (-t * P - μ) * blockWt φ t μ (L - 1) x (dropWord 1 w) :=
        sum_congr rfl hterm
    _ ≤ ∑ w : Fin L → Fin M, Real.exp (-t * P - μ) * blockWt φ t μ (L - 1) x (dropWord 1 w) :=
        sum_le_univ_sum_of_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (blockWt_nonneg ..)
    _ = _ := by
        rw [sum_comp_dropWord hL1 (fun w' ↦ Real.exp (-t * P - μ) * blockWt φ t μ (L - 1) x w'),
          pow_one, ← mul_sum]; ring

private lemma blockWt_good_step {M k r m L : ℕ} (hM : 2 ≤ M) (hr : 2 ≤ r)
    (hLN : blockLen k r m ≤ L) {W : Fin k → Finset (Fin (m * r) → Fin M)}
    (hW : ∀ j, W j ⊆ safePayloads hM r m) {s : Fin k → ℝ} {P t μ C₁ : ℝ} (x : FullSpace M)
    (S_good : Finset (Fin L → Fin M))
    (hS_good : ∀ w ∈ S_good, ∃ j : Fin k, isValidBlock hM r m W j (prependFull w x) ∧
      hasMarker hM r ((fullShift M)^[blockLen k r m] (prependFull w x)))
    (hgood : ∑ j : Fin k, ((W j).card : ℝ) * Real.exp ((blockLen k r m : ℝ) * (t * s j - μ)) ≤
      1 / 4)
    (hih : ∑ w' ∈ univ.filter (fun w' : Fin (L - blockLen k r m) → Fin M ↦
      hasMarker hM r (prependFull w' x)),
      blockWt (blockPot hM r m W s P) t μ (L - blockLen k r m) x w' ≤ C₁) :
    ∑ w ∈ S_good, blockWt (blockPot hM r m W s P) t μ L x w ≤ (1 / 4) * C₁ := by
  classical
  let φ := blockPot hM r m W s P
  let M_suf := univ.filter (fun w' : Fin (L - blockLen k r m) → Fin M ↦
    hasMarker hM r (prependFull w' x))
  let f : (Σ _ : Fin k, Fin (m * r) → Fin M) × (Fin (L - blockLen k r m) → Fin M) →
      (Fin L → Fin M) := fun p ↦ appendWord hLN (mkBlock hM r m p.1.1 p.1.2) p.2
  let Dom := (univ.sigma W) ×ˢ M_suf
  have hsub_img : S_good ⊆ Dom.image f := fun w hw ↦ by
    obtain ⟨j, ⟨v, hvW, hvx⟩, hnext⟩ := hS_good w hw
    refine mem_image.mpr ⟨(⟨j, v⟩, dropWord (blockLen k r m) w),
      mem_product.mpr ⟨mem_sigma.mpr ⟨mem_univ j, hvW⟩, mem_filter.mpr ⟨mem_univ _, by
        rwa [← shift_prependFull_drop hLN]⟩⟩, ?_⟩
    have htake : takeWord (blockLen k r m) hLN w = mkBlock hM r m j v := funext fun i ↦ by
      have := hvx i; simpa [takeWord, prependFull_val_apply, lt_of_lt_of_le i.2 hLN] using this
    have hinv : appendWord hLN (takeWord (blockLen k r m) hLN w)
        (dropWord (blockLen k r m) w) = w := (wordSplitEquiv hLN).left_inv w
    simpa [f, htake] using hinv
  have hwt_f : ∀ p ∈ Dom, blockWt φ t μ L x (f p) ≤
      Real.exp ((blockLen k r m : ℝ) * (t * s p.1.1 - μ)) *
        blockWt φ t μ (L - blockLen k r m) x p.2 := by
    intro ⟨⟨j, v⟩, w'⟩ hp; obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have hshift : (fullShift M)^[blockLen k r m] (prependFull (f (⟨j, v⟩, w')) x) =
        prependFull w' x := by
      rw [shift_prependFull_drop hLN]
      exact congrArg (fun z ↦ prependFull z x)
        (congrArg Prod.snd ((wordSplitEquiv hLN).right_inv (mkBlock hM r m j v, w')))
    have hval : isValidBlock hM r m W j (prependFull (f (⟨j, v⟩, w')) x) :=
      ⟨v, (mem_sigma.mp hp1).2, fun i ↦ by
        dsimp only [f]; rw [prependFull_val_apply, dite_eq_left (lt_of_lt_of_le i.2 hLN)]
        dsimp only [appendWord]; rw [dite_eq_left i.2]⟩
    have hSL : birkhoffSum (fullShift M) φ L (prependFull (f (⟨j, v⟩, w')) x) =
        (blockLen k r m : ℝ) * s j +
          birkhoffSum (fullShift M) φ (L - blockLen k r m) (prependFull w' x) := by
      have hsplit := birkhoffSum_add_right_apply (fullShift M) φ (blockLen k r m)
        (L - blockLen k r m) (prependFull (f (⟨j, v⟩, w')) x)
      rw [Nat.add_sub_cancel' hLN,
        birkhoffSum_blockPot_of_valid hM hr hW hval (hshift.symm ▸ (mem_filter.mp hp2).2),
        hshift] at hsplit
      exact hsplit
    simp only [blockWt, hSL, ← Real.exp_add]; refine le_of_eq (congrArg Real.exp ?_)
    have hLc : (L : ℝ) = (blockLen k r m : ℝ) + ((L - blockLen k r m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : L = blockLen k r m + (L - blockLen k r m))
    rw [hLc]; ring
  calc ∑ w ∈ S_good, blockWt φ t μ L x w
      ≤ ∑ w ∈ Dom.image f, blockWt φ t μ L x w :=
        sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦ blockWt_nonneg ..
    _ ≤ ∑ p ∈ Dom, blockWt φ t μ L x (f p) := sum_image_le_of_nonneg fun _ _ ↦ blockWt_nonneg ..
    _ ≤ ∑ p ∈ Dom, Real.exp ((blockLen k r m : ℝ) * (t * s p.1.1 - μ)) *
          blockWt φ t μ (L - blockLen k r m) x p.2 := sum_le_sum hwt_f
    _ = (∑ j : Fin k, ((W j).card : ℝ) * Real.exp ((blockLen k r m : ℝ) * (t * s j - μ))) *
          ∑ w' ∈ M_suf, blockWt φ t μ (L - blockLen k r m) x w' := by
        rw [sum_product, sum_sigma]; simp only [← mul_sum, sum_const, nsmul_eq_mul, sum_mul]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 / 4) * C₁ := mul_le_mul hgood hih (sum_nonneg fun _ _ ↦ blockWt_nonneg ..) (by norm_num)

private lemma blockWt_first_marker_step {M k r m L : ℕ} (hM : 2 ≤ M) (hLN : blockLen k r m ≤ L)
    {W : Fin k → Finset (Fin (m * r) → Fin M)} {s : Fin k → ℝ} {P t μ₀ μ C₁ : ℝ} (hμ₀ : μ₀ ≤ μ)
    (x : FullSpace M) (S_Q : Finset (Fin L → Fin M))
    (hS_Q : ∀ w ∈ S_Q, ∃ d : Fin (blockLen k r m),
      hasMarker hM r ((fullShift M)^[d.1] (prependFull w x)))
    (hbm_all : ∀ d < blockLen k r m, ∑ w' ∈ univ.filter (fun w' : Fin (L - d) → Fin M ↦
      hasMarker hM r (prependFull w' x)), blockWt (blockPot hM r m W s P) t μ (L - d) x w' ≤ C₁) :
    ∑ w ∈ S_Q, blockWt (blockPot hM r m W s P) t μ L x w ≤
      (∑ d ∈ range (blockLen k r m), (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀)) * C₁ := by
  classical
  let φ := blockPot hM r m W s P
  let term (w : Fin L → Fin M) (d : ℕ) : ℝ :=
    if hd : d ≤ L then if hasMarker hM r (prependFull (dropWord d w) x) then
      Real.exp (-(d : ℝ) * μ) * blockWt φ t μ (L - d) x (dropWord d w) else 0 else 0
  have hterm_nn (w : Fin L → Fin M) (d : ℕ) : 0 ≤ term w d := by
    dsimp only [term]; split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (blockWt_nonneg ..)
    · exact le_rfl
    · exact le_rfl
  have hterm (w : Fin L → Fin M) (hw : w ∈ S_Q) :
      blockWt φ t μ L x w ≤ ∑ d ∈ range (blockLen k r m), term w d := by
    have hQw : ∃ d : ℕ, d < blockLen k r m ∧
        hasMarker hM r ((fullShift M)^[d] (prependFull w x)) := by
      obtain ⟨⟨d, hd⟩, hm⟩ := hS_Q w hw; exact ⟨d, hd, hm⟩
    let d₀ := Nat.find hQw; have hd₀_spec := Nat.find_spec hQw; have hd₀_le : d₀ ≤ L := by omega
    have hd₀_mark : hasMarker hM r (prependFull (dropWord d₀ w) x) := by
      rw [← shift_prependFull_drop hd₀_le]; exact hd₀_spec.2
    have hpre0 : birkhoffSum (fullShift M) φ d₀ (prependFull w x) = 0 :=
      sum_eq_zero fun i hi ↦
        have hi_lt : i < d₀ := mem_range.mp hi
        blockPot_of_nomark_next hM r m W s P
          (fun hm ↦ Nat.find_min hQw hi_lt ⟨lt_trans hi_lt hd₀_spec.1, hm⟩)
          ⟨⟨d₀ - i, by omega⟩, by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi_lt.le]; exact hd₀_spec.2⟩
    have hwt_eq : blockWt φ t μ L x w = term w d₀ := by
      simp only [term, dite_eq_left hd₀_le, ite_eq_left hd₀_mark]
      have hSL : birkhoffSum (fullShift M) φ L (prependFull w x) =
          birkhoffSum (fullShift M) φ (L - d₀) (prependFull (dropWord d₀ w) x) := by
        have hsplit := birkhoffSum_add_right_apply (fullShift M) φ d₀ (L - d₀) (prependFull w x)
        rw [Nat.add_sub_cancel' hd₀_le, hpre0, zero_add, shift_prependFull_drop hd₀_le] at hsplit
        exact hsplit
      simp only [blockWt, hSL, ← Real.exp_add]; congr 1
      have hLc : (L : ℝ) = (d₀ : ℝ) + ((L - d₀ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : L = d₀ + (L - d₀))
      rw [hLc]; ring
    rw [hwt_eq]; exact single_le_sum (fun d _ ↦ hterm_nn w d) (mem_range.mpr hd₀_spec.1)
  calc ∑ w ∈ S_Q, blockWt φ t μ L x w
      ≤ ∑ w : Fin L → Fin M, ∑ d ∈ range (blockLen k r m), term w d :=
        (sum_le_sum hterm).trans
          (sum_le_univ_sum_of_nonneg fun w ↦ sum_nonneg fun d _ ↦ hterm_nn w d)
    _ = ∑ d ∈ range (blockLen k r m), ∑ w : Fin L → Fin M, term w d := sum_comm
    _ ≤ ∑ d ∈ range (blockLen k r m), ((M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀)) * C₁ := by
        refine sum_le_sum fun d hd ↦ ?_
        have hd_lt : d < blockLen k r m := mem_range.mp hd; have hd_le : d ≤ L := by omega
        have hcongr : ∑ w : Fin L → Fin M, term w d = ∑ w : Fin L → Fin M,
            (if hasMarker hM r (prependFull (dropWord d w) x) then
              Real.exp (-(d : ℝ) * μ) * blockWt φ t μ (L - d) x (dropWord d w) else 0) :=
          sum_congr rfl fun w _ ↦ by simp only [term, dite_eq_left hd_le]
        rw [hcongr, sum_comp_dropWord hd_le (fun w' ↦ if hasMarker hM r (prependFull w' x) then
          Real.exp (-(d : ℝ) * μ) * blockWt φ t μ (L - d) x w' else 0),
          ← sum_filter, ← mul_sum, ← mul_assoc]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity)) (hbm_all d hd_lt)
          (sum_nonneg fun _ _ ↦ blockWt_nonneg ..) (by positivity)
    _ = _ := by rw [← sum_mul]

private lemma blockPot_renewal_bound {M k r m : ℕ} (hM : 2 ≤ M) (hr : 2 ≤ r)
    {W : Fin k → Finset (Fin (m * r) → Fin M)} (hW : ∀ j, W j ⊆ safePayloads hM r m)
    {s : Fin k → ℝ} {P S t μ₀ μ : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S) (hs : ∀ j, |s j| ≤ S)
    (ht : 0 < t) (hμ₀ : μ₀ ≤ μ)
    (hgood : ∑ j : Fin k, ((W j).card : ℝ) *
      Real.exp ((blockLen k r m : ℝ) * (t * s j - μ)) ≤ 1 / 4)
    (hpen : (M : ℝ) * Real.exp (-t * P - μ₀) *
      (2 * ∑ d ∈ range (blockLen k r m), (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀)) ≤ 1 / 4) :
    let C_pre := ∑ d ∈ range (blockLen k r m), (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀)
    let C₁ := (M : ℝ) ^ (blockLen k r m + r) *
      Real.exp (((blockLen k r m + r : ℕ) : ℝ) * (t * (blockLen k r m : ℝ) * S + |μ₀|))
    ∀ (L : ℕ) (x : FullSpace M),
      (∑ w ∈ univ.filter (fun w : Fin L → Fin M ↦ hasMarker hM r (prependFull w x)),
        blockWt (blockPot hM r m W s P) t μ L x w) ≤ C₁ ∧
      (∑ w : Fin L → Fin M, blockWt (blockPot hM r m W s P) t μ L x w) ≤ 2 * C_pre * C₁ := by
  classical
  intro C_pre C₁
  have hN0 := blockLen_pos k r m; let φ := blockPot hM r m W s P
  have hCpre_ge1 : 1 ≤ C_pre := (by simp : (1 : ℝ) = (M : ℝ) ^ (0 : ℕ) *
    Real.exp (-((0 : ℕ) : ℝ) * μ₀)).trans_le (single_le_sum
      (f := fun d : ℕ ↦ (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀))
      (fun d _ ↦ by positivity) (mem_range.mpr hN0))
  have hpen_le : (M : ℝ) * Real.exp (-t * P - μ) * (2 * C_pre) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg M)) (by linarith)).trans hpen
  have hC₁_pos : 0 < C₁ := by positivity
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro x
    by_cases hL : L < blockLen k r m + r
    · have hBall_le : ∑ w : Fin L → Fin M, blockWt φ t μ L x w ≤ C₁ := by
        have hwt (w : Fin L → Fin M) : blockWt φ t μ L x w ≤ Real.exp
            (((blockLen k r m + r : ℕ) : ℝ) * (t * (blockLen k r m : ℝ) * S + |μ₀|)) := by
          have hS_le : birkhoffSum (fullShift M) φ L (prependFull w x) ≤
              (L : ℝ) * ((blockLen k r m : ℝ) * S) :=
            (sum_le_sum fun _ _ ↦ (blockPot_bounds hM r m W s hP hS hs _).2).trans_eq (by simp)
          have hneg_le : -μ ≤ |μ₀| := by linarith [neg_abs_le μ₀]
          refine Real.exp_le_exp.mpr ((show t * birkhoffSum (fullShift M) φ L
            (prependFull w x) - (L : ℝ) * μ ≤ (L : ℝ) * (t * (blockLen k r m : ℝ) * S + |μ₀|) by
              nlinarith).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL.le) (by positivity)))
        calc ∑ w : Fin L → Fin M, blockWt φ t μ L x w
            ≤ ∑ _w : Fin L → Fin M, Real.exp (((blockLen k r m + r : ℕ) : ℝ) *
                (t * (blockLen k r m : ℝ) * S + |μ₀|)) := sum_le_sum fun w _ ↦ hwt w
          _ ≤ C₁ := by
              simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ M)) hL.le) (Real.exp_pos _).le
      exact ⟨(sum_le_univ_sum_of_nonneg fun _ ↦ blockWt_nonneg ..).trans hBall_le,
        hBall_le.trans (by nlinarith)⟩
    · have hLN : blockLen k r m ≤ L := by omega
      have hL1 : 1 ≤ L := by omega
      let S_m := univ.filter (fun w : Fin L → Fin M ↦ hasMarker hM r (prependFull w x))
      let P1 (w : Fin L → Fin M) : Prop := ∃ j : Fin k, isValidBlock hM r m W j (prependFull w x) ∧
        hasMarker hM r ((fullShift M)^[blockLen k r m] (prependFull w x))
      have hBmark : ∑ w ∈ S_m, blockWt φ t μ L x w ≤ C₁ := by
        rw [← sum_filter_add_sum_filter_not S_m P1]
        have hbad : ∑ w ∈ S_m.filter (fun w ↦ ¬ P1 w), blockWt φ t μ L x w ≤ (1 / 4) * C₁ := by
          have h1 := blockWt_pen_step hL1 φ t μ x (S_m.filter (fun w ↦ ¬ P1 w)) fun w hw ↦ by
            obtain ⟨hwm, hwnp⟩ := mem_filter.mp hw
            dsimp only [φ, blockPot]; rw [ite_eq_left (mem_filter.mp hwm).2, dite_eq_right hwnp]
          have h2 := h1.trans
            (mul_le_mul_of_nonneg_left (ih (L - 1) (by omega) x).2 (by positivity))
          have h3 := mul_le_mul_of_nonneg_right hpen_le hC₁_pos.le; nlinarith
        have hgood_sum := blockWt_good_step hM hr hLN hW x (S_m.filter P1)
          (fun _ hw ↦ (mem_filter.mp hw).2) hgood (ih (L - blockLen k r m) (by omega) x).1
        linarith
      let Q (w : Fin L → Fin M) : Prop := ∃ d : Fin (blockLen k r m),
        hasMarker hM r ((fullShift M)^[d.1] (prependFull w x))
      have hBall : ∑ w : Fin L → Fin M, blockWt φ t μ L x w ≤ 2 * C_pre * C₁ := by
        rw [← sum_filter_add_sum_filter_not univ Q]
        have hnoQ : ∑ w ∈ univ.filter (fun w ↦ ¬ Q w), blockWt φ t μ L x w ≤ C_pre * C₁ := by
          have h1 := blockWt_pen_step hL1 φ t μ x (univ.filter (fun w ↦ ¬ Q w)) fun w hw ↦ by
            have hnq : ¬ Q w := (mem_filter.mp hw).2
            have hnm : ¬ hasMarker hM r (prependFull w x) :=
              fun hm ↦ hnq ⟨⟨0, hN0⟩, by simpa using hm⟩
            dsimp only [φ, blockPot]; rw [ite_eq_right hnm, ite_eq_right hnq]
          have h2 := h1.trans
            (mul_le_mul_of_nonneg_left (ih (L - 1) (by omega) x).2 (by positivity))
          have h3 := mul_le_mul_of_nonneg_right hpen_le hC₁_pos.le; nlinarith
        have hhasQ := blockWt_first_marker_step hM hLN hμ₀ x (univ.filter Q)
          (fun _ hw ↦ (mem_filter.mp hw).2) fun d hd ↦ by
            by_cases hd0 : d = 0
            · subst hd0; simpa using hBmark
            · exact (ih (L - d) (by omega) x).1
        linarith
      exact ⟨hBmark, hBall⟩

private lemma sftTopologicalPressure_blockPot_le {M k r m : ℕ} (hM : 2 ≤ M) (hr : 2 ≤ r)
    {W : Fin k → Finset (Fin (m * r) → Fin M)} (hW : ∀ j, W j ⊆ safePayloads hM r m)
    {s : Fin k → ℝ} {P S t μ₀ μ : ℝ} (hP : 0 ≤ P) (hS : 0 ≤ S) (hs : ∀ j, |s j| ≤ S)
    (ht : 0 < t) (hμ₀ : μ₀ ≤ μ)
    (hgood : ∑ j : Fin k, ((W j).card : ℝ) *
      Real.exp ((blockLen k r m : ℝ) * (t * s j - μ)) ≤ 1 / 4)
    (hpen : (M : ℝ) * Real.exp (-t * P - μ₀) *
      (2 * ∑ d ∈ range (blockLen k r m), (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀)) ≤ 1 / 4) :
    sftTopologicalPressure (FullRel (Fin M)) (t • blockPot hM r m W s P) ≤ μ := by
  let C_pre := ∑ d ∈ range (blockLen k r m), (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀)
  let C₁ := (M : ℝ) ^ (blockLen k r m + r) *
    Real.exp (((blockLen k r m + r : ℕ) : ℝ) * (t * (blockLen k r m : ℝ) * S + |μ₀|))
  have hmain := blockPot_renewal_bound hM hr hW hP hS hs ht hμ₀ hgood hpen
  have hCpre_pos : 0 < C_pre := (by simp : (0 : ℝ) < (M : ℝ) ^ (0 : ℕ) *
    Real.exp (-((0 : ℕ) : ℝ) * μ₀)).trans_le (single_le_sum
      (f := fun d : ℕ ↦ (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀))
      (fun d _ ↦ by positivity) (mem_range.mpr (blockLen_pos k r m)))
  have hC₁_pos : 0 < C₁ := by positivity
  have : Nonempty (FullSpace M) := ⟨constOneSidedFull (sym0 hM)⟩
  let φ := blockPot hM r m W s P
  have htφ := blockPot_smul_bounds hM r m W s hP hS hs t
  have hZ_bound (L : ℕ) : sftPartitionSum (FullRel (Fin M)) (t • φ) L ≤
      (2 * C_pre * C₁) * Real.exp ((L : ℝ) * μ) := by
    refine csSup_le ⟨_, ⟨constOneSidedFull (sym0 hM), rfl⟩⟩ fun _ ⟨x, hr'⟩ ↦ hr' ▸ ?_
    dsimp only
    have heq : (sftTransferOp (FullRel (Fin M)) (t • φ))^[L] (fun _ ↦ 1) x =
        (∑ w : Fin L → Fin M, blockWt φ t μ L x w) * Real.exp ((L : ℝ) * μ) := by
      rw [sftTransferOp_iterate_fullRel_eq_sum, sum_mul]
      refine sum_congr rfl fun w _ ↦ ?_
      rw [blockWt, show birkhoffSum (fullShift M) (t • φ) L (prependFull w x) =
        t * birkhoffSum (fullShift M) φ L (prependFull w x) by simp [birkhoffSum, mul_sum],
        ← Real.exp_add]
      ring_nf
    rw [heq]; exact mul_le_mul_of_nonneg_right (hmain L x).2 (Real.exp_pos _).le
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|Real.log (2 * C_pre * C₁)| / δ)
  refine sftTopologicalPressure_le_of_eventually (fun y ↦ (htφ y).1) (fun y ↦ (htφ y).2)
    ⟨max N₀ 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ_pos : 0 < sftPartitionSum (FullRel (Fin M)) (t • φ) n :=
    sftPartitionSum_pos (fun y ↦ abs_le.mpr (htφ y)) n
  have hlog := Real.log_le_log hZ_pos (hZ_bound n)
  rw [Real.log_mul (by positivity : (2 * C_pre * C₁) ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
    at hlog
  have hdiv : Real.log (2 * C_pre * C₁) / (n : ℝ) ≤ δ := by
    have h2 : |Real.log (2 * C_pre * C₁)| < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)))
    rw [div_le_iff₀ hn_pos]; linarith [le_abs_self (Real.log (2 * C_pre * C₁))]
  calc Real.log (sftPartitionSum (FullRel (Fin M)) (t • φ) n) / (n : ℝ)
      ≤ (Real.log (2 * C_pre * C₁) + (n : ℝ) * μ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hlog hn_pos.le
    _ = Real.log (2 * C_pre * C₁) / (n : ℝ) + μ := by
        rw [add_div, mul_div_cancel_left₀ μ hn_pos.ne']
    _ ≤ μ + δ := by linarith

/-- **Piecewise-affine pressure realization on a fixed full shift**: for any `M ≥ 2`, nonempty
finite family of affine lines `s j * t + c j` with intercepts in `(0, Real.log M)`, compact
`[a, b] ⊂ (0, ∞)`, and `ε > 0`, there is a locally constant potential `φ` on
`OneSidedMarkovSpace (FullRel (Fin M))` whose pressure approximates `max_j (s j * t + c j)`
within `ε` uniformly on `[a, b]`. -/
theorem exists_locallyConstant_approx_max_affine {M k : ℕ} (hM : 2 ≤ M) (hk : 1 ≤ k)
    (s c : Fin k → ℝ) (hc0 : ∀ j, 0 < c j) (hcM : ∀ j, c j < Real.log (M : ℝ))
    {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ φ : OneSidedMarkovSpace (FullRel (Fin M)) → ℝ,
      IsLocallyConstantPotential (FullRel (Fin M)) φ ∧
      ∀ t ∈ Set.Icc a b,
        |sftTopologicalPressure (FullRel (Fin M)) (t • φ) -
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
            (fun j ↦ s j * t + c j)| < ε := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let cMax : ℝ := univ.sup' hne c
  have hcMax_lt : cMax < Real.log (M : ℝ) := (sup'_lt_iff hne).mpr fun j _ ↦ hcM j
  let S : ℝ := univ.sup' hne fun j ↦ |s j|
  have hS : 0 ≤ S := (abs_nonneg _).trans (le_sup' (f := fun j ↦ |s j|) (mem_univ ⟨0, by omega⟩))
  have hs_le : ∀ j, |s j| ≤ S := fun j ↦ le_sup' (f := fun j ↦ |s j|) (mem_univ j)
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (Real.log (M : ℝ) / (Real.log (M : ℝ) - cMax))
  let r : ℕ := max r₀ 2; have hr : 2 ≤ r := le_max_right r₀ 2
  have hgap : 0 < ((r - 1 : ℕ) : ℝ) * Real.log (M : ℝ) - (r : ℝ) * cMax := by
    have := (div_lt_iff₀ (sub_pos.mpr hcMax_lt)).mp
      (lt_of_lt_of_le hr₀ (Nat.cast_le.mpr (le_max_left r₀ 2)))
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; nlinarith
  let q := 2 * k + 1
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (((r + q : ℕ) : ℝ) * cMax /
    (((r - 1 : ℕ) : ℝ) * Real.log (M : ℝ) - (r : ℝ) * cMax))
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (2 * Real.log 2 / ε)
  obtain ⟨m₃, hm₃⟩ := exists_nat_gt (2 * Real.log (4 * (k : ℝ)) / ε)
  let m : ℕ := max (max m₁ m₂) (max m₃ 1)
  have hN0 := blockLen_pos k r m; have hbl := blockLen_eq k r m
  have hN_ge_m : (m : ℝ) ≤ (blockLen k r m : ℝ) := by
    exact_mod_cast (show m ≤ blockLen k r m by nlinarith)
  have hN_pos : (0 : ℝ) < (blockLen k r m : ℝ) := Nat.cast_pos.mpr hN0
  have hcap : (blockLen k r m : ℝ) * cMax ≤ ((m * (r - 1) : ℕ) : ℝ) * Real.log (M : ℝ) := by
    have hm1_le : m₁ ≤ m := (le_max_left m₁ m₂).trans (le_max_left (max m₁ m₂) (max m₃ 1))
    have := (div_lt_iff₀ hgap).mp (lt_of_lt_of_le hm₁ (Nat.cast_le.mpr hm1_le))
    have hNc : (blockLen k r m : ℝ) = ((r + q : ℕ) : ℝ) + (m : ℝ) * (r : ℝ) := by
      dsimp only [blockLen, q]; push_cast; ring
    rw [hNc, Nat.cast_mul]; nlinarith
  have hW_ex (j : Fin k) : ∃ Wj : Finset (Fin (m * r) → Fin M),
      Wj ⊆ safePayloads hM r m ∧ Wj.card = Nat.floor (Real.exp ((blockLen k r m : ℝ) * c j)) := by
    refine exists_subset_card_eq ?_; rw [card_safePayloads hM hr m]
    have h1 := (mul_le_mul_of_nonneg_left (le_sup' c (mem_univ j)) hN_pos.le).trans hcap
    refine Nat.floor_le_of_le ((Real.exp_le_exp.mpr h1).trans_eq ?_)
    rw [← Real.log_pow, Real.exp_log (pow_pos (by exact_mod_cast (by omega : 0 < M)) _)]
    push_cast; rfl
  choose W hW_sub hW_card using hW_ex
  let μ₀ : ℝ := -(b * S)
  let C_pre : ℝ := ∑ d ∈ range (blockLen k r m), (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀)
  have hCpre_pos : 0 < C_pre := (by simp : (0 : ℝ) < (M : ℝ) ^ (0 : ℕ) *
    Real.exp (-((0 : ℕ) : ℝ) * μ₀)).trans_le (single_le_sum
      (f := fun d : ℕ ↦ (M : ℝ) ^ d * Real.exp (-(d : ℝ) * μ₀))
      (fun d _ ↦ by positivity) (mem_range.mpr hN0))
  let P : ℝ := max 0 ((Real.log (8 * (M : ℝ) * C_pre) - μ₀) / a)
  have hP0 : 0 ≤ P := le_max_left _ _
  refine ⟨blockPot hM r m W s P,
    (isLocallyConstantAtLevel_blockPot hM r m W s P).isLocallyConstantPotential, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ha.trans_le ht.1
  set G : ℝ := univ.sup' hne fun j ↦ s j * t + c j
  have hG_lo : G - ε < sftTopologicalPressure (FullRel (Fin M)) (t • blockPot hM r m W s P) := by
    obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' hne fun j ↦ s j * t + c j
    have hexp1 : 1 ≤ Real.exp ((blockLen k r m : ℝ) * c j₀) :=
      Real.one_le_exp (mul_nonneg hN_pos.le (hc0 j₀).le)
    have hcard1 : 1 ≤ (W j₀).card := by
      rw [hW_card j₀]; exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hexp1).ne'
    have hcard_half : Real.exp ((blockLen k r m : ℝ) * c j₀) / 2 ≤ ((W j₀).card : ℝ) := by
      rw [hW_card j₀]
      by_cases h2 : Real.exp ((blockLen k r m : ℝ) * c j₀) < 2
      · have : (1 : ℝ) ≤ (Nat.floor (Real.exp ((blockLen k r m : ℝ) * c j₀)) : ℝ) := by
          exact_mod_cast Nat.floor_pos.mpr hexp1
        linarith
      · linarith [Nat.sub_one_lt_floor (Real.exp ((blockLen k r m : ℝ) * c j₀))]
    have hlog_card : (blockLen k r m : ℝ) * c j₀ - Real.log 2 ≤ Real.log ((W j₀).card : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hcard_half
      rwa [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp] at h1
    have hlog2_lt : Real.log 2 / (blockLen k r m : ℝ) < ε / 2 := by
      have hm2_le : m₂ ≤ m := (le_max_right m₁ m₂).trans (le_max_left (max m₁ m₂) (max m₃ 1))
      have := (div_lt_iff₀ hε).mp
        ((lt_of_lt_of_le hm₂ (Nat.cast_le.mpr hm2_le)).trans_le hN_ge_m)
      rw [div_lt_iff₀ hN_pos]; linarith
    have hlo := le_sftTopologicalPressure_blockPot hM hr hW_sub hP0 hS hs_le (card_pos.mp hcard1) t
    have hdiv_ge : c j₀ - Real.log 2 / (blockLen k r m : ℝ) ≤
        Real.log ((W j₀).card : ℝ) / (blockLen k r m : ℝ) := by
      rw [le_div_iff₀ hN_pos, sub_mul, div_mul_cancel₀ _ hN_pos.ne']; linarith
    linarith
  have hG_hi :
      sftTopologicalPressure (FullRel (Fin M)) (t • blockPot hM r m W s P) ≤ G + ε / 2 := by
    refine sftTopologicalPressure_blockPot_le (μ₀ := μ₀) hM hr hW_sub hP0 hS hs_le ht_pos ?_ ?_ ?_
    · have hj0 : s ⟨0, by omega⟩ * t + c ⟨0, by omega⟩ ≤ G :=
        le_sup' (f := fun j ↦ s j * t + c j) (mem_univ _)
      have := (abs_le.mp (hs_le ⟨0, by omega⟩)).1; have := hc0 ⟨0, by omega⟩; have := ht.2
      dsimp only [μ₀]; nlinarith
    · calc ∑ j : Fin k, ((W j).card : ℝ) *
              Real.exp ((blockLen k r m : ℝ) * (t * s j - (G + ε / 2)))
          ≤ ∑ j : Fin k, Real.exp ((blockLen k r m : ℝ) * c j) *
              Real.exp ((blockLen k r m : ℝ) * (t * s j - (G + ε / 2))) :=
            sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (by rw [hW_card j]; exact Nat.floor_le (Real.exp_pos _).le) (Real.exp_pos _).le
        _ ≤ ∑ _j : Fin k, Real.exp (-((blockLen k r m : ℝ) * (ε / 2))) := sum_le_sum fun j _ ↦ by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have := le_sup' (f := fun j ↦ s j * t + c j) (mem_univ j); nlinarith
        _ = (k : ℝ) * Real.exp (-((blockLen k r m : ℝ) * (ε / 2))) := by simp
        _ ≤ 1 / 4 := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hm3_le : m₃ ≤ m := (le_max_left m₃ 1).trans (le_max_right (max m₁ m₂) (max m₃ 1))
            have h1 : Real.log (4 * (k : ℝ)) ≤ (blockLen k r m : ℝ) * (ε / 2) := by
              have := (div_lt_iff₀ hε).mp
                ((lt_of_lt_of_le hm₃ (Nat.cast_le.mpr hm3_le)).trans_le hN_ge_m)
              linarith
            have h2 : Real.exp (-((blockLen k r m : ℝ) * (ε / 2))) ≤ (4 * (k : ℝ))⁻¹ := by
              rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
              exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr h1)
            calc (k : ℝ) * Real.exp (-((blockLen k r m : ℝ) * (ε / 2)))
                ≤ (k : ℝ) * (4 * (k : ℝ))⁻¹ := mul_le_mul_of_nonneg_left h2 hk_pos.le
              _ = 1 / 4 := by field_simp [hk_pos.ne']
    · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have haP : Real.log (8 * (M : ℝ) * C_pre) - μ₀ ≤ t * P :=
        (((div_le_iff₀ ha).mp (le_max_right 0 _)).trans_eq (mul_comm P a)).trans
          (mul_le_mul_of_nonneg_right ht.1 hP0)
      have hexp : Real.exp (-t * P - μ₀) ≤ (8 * (M : ℝ) * C_pre)⁻¹ := by
        rw [show -t * P - μ₀ = -(t * P + μ₀) by ring, Real.exp_neg,
          inv_le_inv₀ (Real.exp_pos _) (by positivity)]
        exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
      calc (M : ℝ) * Real.exp (-t * P - μ₀) * (2 * C_pre)
          ≤ (M : ℝ) * (8 * (M : ℝ) * C_pre)⁻¹ * (2 * C_pre) := by gcongr
        _ = 1 / 4 := by field_simp [hM_pos.ne', hCpre_pos.ne']; ring
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
end MarkerBlockCoding

/-! ### 2. Kucherenko–Quas Convex-Pressure Approximation & Non-Vacuity Witnesses -/

section KucherenkoQuasAndWitnesses

/-- **Compact uniform Kucherenko–Quas approximation on a fixed full shift**: if `F` is continuous
on `[a, b] ⊆ s` (`0 < a ≤ b`) and has supporting intercepts in `[0, Real.log M]` on `s` (`M ≥ 2`),
then for every `ε > 0` there is a locally constant potential `φ` on `FullRel (Fin M)` with
`|P(t • φ) - F t| < ε` for all `t ∈ [a, b]`. -/
theorem exists_locallyConstant_approx_of_hasSupportingInterceptsInOn {M : ℕ} (hM : 2 ≤ M)
    {F : ℝ → ℝ} {s : Set ℝ} {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ s) (hcont : ContinuousOn F (Set.Icc a b))
    (hsupp : HasSupportingInterceptsInOn F s 0 (Real.log (M : ℝ))) (hε : 0 < ε) :
    ∃ φ : OneSidedMarkovSpace (FullRel (Fin M)) → ℝ,
      IsLocallyConstantPotential (FullRel (Fin M)) φ ∧
      ∀ t ∈ Set.Icc a b, |sftTopologicalPressure (FullRel (Fin M)) (t • φ) - F t| < ε := by
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  obtain ⟨k, hk, slope, intercept, hic, haff⟩ :=
    exists_finset_affine_approx_of_hasSupportingInterceptsInOn hlogM hab hsub hcont hsupp
      (half_pos hε)
  obtain ⟨φ, hφ_lc, hφ_app⟩ := exists_locallyConstant_approx_max_affine hM hk slope intercept
    (fun j ↦ (hic j).1) (fun j ↦ (hic j).2) ha (half_pos hε)
  refine ⟨φ, hφ_lc, fun t ht ↦ ?_⟩
  have h1 := hφ_app t ht
  have h2 := haff (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) t ht
  set G := univ.sup' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun j ↦ slope j * t + intercept j)
  calc |sftTopologicalPressure (FullRel (Fin M)) (t • φ) - F t|
      = |(sftTopologicalPressure (FullRel (Fin M)) (t • φ) - G) + (G - F t)| := by ring_nf
    _ ≤ |sftTopologicalPressure (FullRel (Fin M)) (t • φ) - G| + |G - F t| := abs_add_le _ _
    _ < ε := by linarith

/-- **Kucherenko–Quas sequence approximation on `(α, ∞)` over a fixed full shift**: for `α ≥ 0`,
`M ≥ 2`, and `F` with supporting intercepts in `[0, Real.log M]` on `(α, ∞)`, there exists a
sequence of locally constant potentials on `FullRel (Fin M)` whose pressures converge to `F`
pointwise on `(α, ∞)` and uniformly on every compact subinterval `[a, b] ⊂ (α, ∞)`. -/
theorem exists_seq_locallyConstant_tendsto_pressure_of_Ioi {M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} (hα : 0 ≤ α) {F : ℝ → ℝ}
    (hsupp : HasSupportingInterceptsInOn F (Set.Ioi α) 0 (Real.log (M : ℝ))) :
    ∃ φ : ℕ → OneSidedMarkovSpace (FullRel (Fin M)) → ℝ,
      (∀ n, IsLocallyConstantPotential (FullRel (Fin M)) (φ n)) ∧
      (∀ t > α, Tendsto (fun n ↦ sftTopologicalPressure (FullRel (Fin M)) (t • φ n))
        atTop (𝓝 (F t))) ∧
      (∀ a b, α < a → a ≤ b → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b,
        |sftTopologicalPressure (FullRel (Fin M)) (t • φ n) - F t| < ε) := by
  have hcont : ContinuousOn F (Set.Ioi α) := hsupp.continuousOn_of_isOpen isOpen_Ioi
  have hex (n : ℕ) : ∃ φ : OneSidedMarkovSpace (FullRel (Fin M)) → ℝ,
      IsLocallyConstantPotential (FullRel (Fin M)) φ ∧
      ∀ t ∈ Set.Icc (α + 1 / ((n + 1 : ℕ) : ℝ)) (α + ((n + 1 : ℕ) : ℝ)),
        |sftTopologicalPressure (FullRel (Fin M)) (t • φ) - F t| < 1 / ((n + 1 : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hsub : Set.Icc (α + 1 / ((n + 1 : ℕ) : ℝ)) (α + ((n + 1 : ℕ) : ℝ)) ⊆ Set.Ioi α :=
      fun t ht ↦ by simp only [Set.mem_Ioi]; linarith [ht.1, div_pos zero_lt_one hn_pos]
    exact exists_locallyConstant_approx_of_hasSupportingInterceptsInOn hM
      (by linarith [div_pos zero_lt_one hn_pos]) (by linarith) hsub (hcont.mono hsub) hsupp
      (div_pos zero_lt_one hn_pos)
  choose φ hφ_lc hφ_app using hex
  have hunif : ∀ a b, α < a → a ≤ b → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b,
      |sftTopologicalPressure (FullRel (Fin M)) (t • φ n) - F t| < ε := by
    intro a b ha hab ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / (a - α))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (b - α)
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (1 / ε)
    refine ⟨max (max N₁ N₂) N₃, fun n hn t ht ↦ ?_⟩
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h1 : 1 / ((n + 1 : ℕ) : ℝ) < a - α := by
      rw [div_lt_iff₀ hn_pos, mul_comm, ← div_lt_iff₀ (sub_pos.mpr ha)]
      exact lt_trans hN₁ (by exact_mod_cast (by omega : N₁ < n + 1))
    have h2 : b - α < ((n + 1 : ℕ) : ℝ) :=
      lt_trans hN₂ (by exact_mod_cast (by omega : N₂ < n + 1))
    have h3 : 1 / ((n + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hn_pos, mul_comm, ← div_lt_iff₀ hε]
      exact lt_trans hN₃ (by exact_mod_cast (by omega : N₃ < n + 1))
    exact (hφ_app n t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans h3
  refine ⟨φ, hφ_lc, fun t ht ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, hunif⟩
  obtain ⟨N, hN⟩ := hunif t t ht le_rfl ε hε
  exact ⟨N, fun n hn ↦ by rw [Real.dist_eq]; exact hN n hn t ⟨le_rfl, le_rfl⟩⟩

/-- **Unbounded-alphabet Kucherenko–Quas sequence approximation**: for any `α ≥ 0`, `0 ≤ γ₁`, and
`F` with supporting intercepts in `[γ₁, γ₂]` on `(α, ∞)`, there exists a full shift `Fin M`
(`M ≥ 2`) and locally constant potentials whose pressures converge to `F` pointwise on `(α, ∞)`
and uniformly on every compact `[a, b] ⊂ (α, ∞)`. -/
theorem exists_fullShift_seq_locallyConstant_tendsto_pressure {α γ₁ γ₂ : ℝ}
    (hα : 0 ≤ α) (hγ₁ : 0 ≤ γ₁) {F : ℝ → ℝ}
    (hsupp : HasSupportingInterceptsInOn F (Set.Ioi α) γ₁ γ₂) :
    ∃ M ≥ 2, ∃ φ : ℕ → OneSidedMarkovSpace (FullRel (Fin M)) → ℝ,
      (∀ n, IsLocallyConstantPotential (FullRel (Fin M)) (φ n)) ∧
      (∀ t > α, Tendsto (fun n ↦ sftTopologicalPressure (FullRel (Fin M)) (t • φ n))
        atTop (𝓝 (F t))) ∧
      (∀ a b, α < a → a ≤ b → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b,
        |sftTopologicalPressure (FullRel (Fin M)) (t • φ n) - F t| < ε) := by
  let M : ℕ := max 2 (Nat.ceil (Real.exp γ₂))
  have hM : 2 ≤ M := le_max_left 2 (Nat.ceil (Real.exp γ₂))
  have hγ₂_le : γ₂ ≤ Real.log (M : ℝ) := by
    have h2 := Real.log_le_log (Real.exp_pos γ₂)
      ((Nat.le_ceil (Real.exp γ₂)).trans (Nat.cast_le.mpr (le_max_right 2 _)))
    rwa [Real.log_exp] at h2
  obtain ⟨φ, hlc, hpt, hunif⟩ := exists_seq_locallyConstant_tendsto_pressure_of_Ioi hM hα
    (hsupp.mono_interval hγ₁ hγ₂_le)
  exact ⟨M, hM, φ, hlc, hpt, hunif⟩

/-! #### Non-Vacuity and Negative Witnesses -/

/-- Positive witness: `F t = 1 / 2` satisfies `HasSupportingInterceptsIn F 0 (Real.log 2)`. -/
theorem hasSupportingInterceptsIn_const_half :
    HasSupportingInterceptsIn (fun _ : ℝ ↦ (1 : ℝ) / 2) 0 (Real.log 2) := fun _ _ ↦
  ⟨0, 1 / 2, by norm_num, by linarith [Real.log_two_gt_d9], by ring, fun _ _ ↦ by linarith⟩

/-- Positive non-differentiable piecewise-affine witness for `HasSupportingInterceptsIn`. -/
theorem hasSupportingInterceptsIn_max_zero_id_add :
    HasSupportingInterceptsIn (fun t : ℝ ↦ max 0 t + Real.log 2 / 2) 0 (Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  intro t _; by_cases ht : 0 ≤ t
  · exact ⟨1, Real.log 2 / 2, by linarith, by linarith, by dsimp only; rw [max_eq_right ht]; ring,
      fun u _ ↦ by dsimp only; linarith [le_max_right (0 : ℝ) u]⟩
  · exact ⟨0, Real.log 2 / 2, by linarith, by linarith,
      by dsimp only; rw [max_eq_left (le_of_not_ge ht)]; ring,
      fun u _ ↦ by dsimp only; linarith [le_max_left (0 : ℝ) u]⟩

/-- Negative witness: `F t = Real.log 2 + 1` fails `HasSupportingInterceptsIn F 0 (Real.log 2)`. -/
theorem not_hasSupportingInterceptsIn_log_two_add_one :
    ¬ HasSupportingInterceptsIn (fun _ : ℝ ↦ Real.log 2 + 1) 0 (Real.log 2) := fun h ↦ by
  obtain ⟨m, c, _, hc, hEq, _⟩ := h 0 trivial; linarith

/-- Positive nontrivial witness: a non-constant locally constant potential on `FullRel (Fin 2)`. -/
theorem exists_isLocallyConstantPotential_nontrivial :
    ∃ φ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ,
      IsLocallyConstantPotential (FullRel (Fin 2)) φ ∧ ∃ x y, φ x ≠ φ y :=
  ⟨fun x ↦ if x.1 0 = 0 then 1 else 0,
    ⟨1, fun x y hxy ↦ by simp only [hxy 0 zero_lt_one]⟩,
    constOneSidedFull 0, constOneSidedFull 1, by simp⟩

/-- Negative witness: a continuous potential on `FullRel (Fin 2)` that is not locally constant at
any level. -/
theorem exists_continuous_not_isLocallyConstantPotential :
    ∃ φ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ,
      Continuous φ ∧ ¬ IsLocallyConstantPotential (FullRel (Fin 2)) φ := by
  let f (k : ℕ) (x : OneSidedMarkovSpace (FullRel (Fin 2))) : ℝ :=
    (1 / 2 : ℝ) ^ k * if x.1 k = 0 then 1 else 0
  let φ (x : OneSidedMarkovSpace (FullRel (Fin 2))) : ℝ := ∑' k : ℕ, f k x
  have hnorm (k : ℕ) (x : OneSidedMarkovSpace (FullRel (Fin 2))) : ‖f k x‖ ≤ (1 / 2 : ℝ) ^ k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
    split_ifs <;> simp
  have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k :=
    summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hsumm (x) : Summable fun k ↦ f k x := .of_norm_bounded hgeom (fun k ↦ hnorm k x)
  have hcont : Continuous φ := continuous_tsum (fun k ↦ continuous_const.mul
    ((continuous_of_discreteTopology (f := fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)).comp
      ((continuous_apply k).comp continuous_subtype_val))) hgeom hnorm
  refine ⟨φ, hcont, fun ⟨m, hm⟩ ↦ ?_⟩
  let x₀ := constOneSidedFull (0 : Fin 2)
  let y₀ : OneSidedMarkovSpace (FullRel (Fin 2)) :=
    ⟨fun k ↦ if k = m then 1 else 0, fun _ ↦ trivial⟩
  have hagr : OneSidedAgreesUpTo m x₀ y₀ := fun k hk ↦ by simp [x₀, y₀, Nat.ne_of_lt hk]
  have hdiff : φ x₀ - φ y₀ = (1 / 2 : ℝ) ^ m := by
    dsimp only [φ]; rw [← (hsumm x₀).tsum_sub (hsumm y₀),
      tsum_eq_single m fun k hk ↦ by simp [f, x₀, y₀, hk]]
    simp [f, x₀, y₀]
  have hzero : φ x₀ - φ y₀ = 0 := sub_eq_zero.mpr (hm x₀ y₀ hagr)
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  linarith

end KucherenkoQuasAndWitnesses

end Dynamics
