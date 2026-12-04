module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.SignFlipTaylor

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Step Woodbury Stability, Product-Measure Coupling, and Remainder Bounds

Support infrastructure for `CovarianceSignFlip.lean`:

* Multi-step Woodbury stability for `linearizedResolvent (multiEntryUpdate X rows cols z) w`
  (`norm_linearizedResolvent_multiEntryUpdate_sub_le`,
  `norm_linearizedResolvent_multiEntryUpdate_bounds`).
* Curried matrix entry replacement (`putEntry`, `putEntries`), zeroing (`zeroEntries`), and
  sign-flipping (`flipEntries`), together with exact measure preservation
  (`measurePreserving_putEntry`, `measurePreserving_putEntries`) on product entry measures
  `Measure.pi (entryRowMeasure ν)`.
* Spectral-control lower bound (`inv_sqrt_mul_le_mpControl`), product-moment bounds
  (`integral_prod_norm_pow_le`), Markov entry tails (`entry_norm_tail_le`), and factored good/bad
  pointwise and Young-inequality bounds for the `ℓ`-fold sign-flip Taylor remainder.
-/

public section
noncomputable section

open Complex Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Multi-Step Woodbury Stability -/

/-- Entrywise Woodbury stability after `ℓ` single-entry updates: if `‖G(X)_{a,b}‖ ≤ B_all` for
all `a, b`, `‖z s‖ ≤ δ` for all `s`, `8 * B_all * δ ≤ 1`, and `16 * ℓ * B_all ^ 2 * δ ≤ B_all`,
then every entry of `G(multiEntryUpdate X rows cols z) - G(X)` is bounded by
`16 * ℓ * B_all ^ 2 * δ`. -/
theorem norm_linearizedResolvent_multiEntryUpdate_sub_le {p n : ℕ} {w : ℂ} (hw : w.im ≠ 0) :
    ∀ {ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
      (z : Fin ℓ → ℂ) {B_all δ : ℝ}, 1 ≤ B_all → 0 ≤ δ →
      (∀ a b : Fin p ⊕ Fin n, ‖linearizedResolvent X w a b‖ ≤ B_all) →
      (∀ s : Fin ℓ, ‖z s‖ ≤ δ) →
      8 * B_all * δ ≤ 1 →
      16 * (ℓ : ℝ) * B_all ^ 2 * δ ≤ B_all →
      ∀ a b : Fin p ⊕ Fin n,
        ‖linearizedResolvent (multiEntryUpdate X rows cols z) w a b -
            linearizedResolvent X w a b‖ ≤
          16 * (ℓ : ℝ) * B_all ^ 2 * δ
  | 0, X, rows, cols, z, _, _, _, _, _, _, _, _, a, b => by
    simp [multiEntryUpdate_zero]
  | m + 1, X, rows, cols, z, B_all, δ, hB1, hδ, hX, hz, h8, h16, a, b => by
    have hB_pos : 0 < B_all := zero_lt_one.trans_le hB1
    have h16m : 16 * (m : ℝ) * B_all ^ 2 * δ ≤ B_all := by
      have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hfac : 0 ≤ 16 * B_all ^ 2 * δ := by positivity
      nlinarith
    set Ym := multiEntryUpdate X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc)
    have hIH := norm_linearizedResolvent_multiEntryUpdate_sub_le hw X
      (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc) hB1 hδ hX
      (fun s ↦ hz s.castSucc) h8 h16m
    have hYm_le (x y : Fin p ⊕ Fin n) : ‖linearizedResolvent Ym w x y‖ ≤ 2 * B_all := by
      have hsub := hIH x y
      have htri := norm_le_norm_sub_add (linearizedResolvent Ym w x y) (linearizedResolvent X w x y)
      linarith [hX x y]
    set zm := z (Fin.last m)
    set u : ℂ := if zm = 0 then 1 else ((‖zm‖ : ℝ) : ℂ)⁻¹ * zm
    have hu : ‖u‖ = 1 := by
      by_cases h0 : zm = 0
      · simp [u, h0]
      · simp only [u, h0, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg zm)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)
    have hup_eq : multiEntryUpdate X rows cols z =
        singleEntryUpdate Ym (rows (Fin.last m)) (cols (Fin.last m)) u ‖zm‖ := by
      rw [multiEntryUpdate_succ, singleEntryUpdate_def, singleEntryUpdate_def]
      congr 1; rw [smul_smul, smul_smul]; congr 1
      by_cases h0 : zm = 0
      · simp [u, h0, zm]
      · simp only [u, h0, ↓reduceIte, Complex.ofReal_one, one_mul]
        have hne : ((‖zm‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        field_simp [hne]; rfl
    have hB0 : ∀ x y : Fin 2,
        ‖resolventBlock2x2 Ym (rows (Fin.last m)) (cols (Fin.last m)) w x y‖ ≤ 2 * B_all := by
      intro x y; fin_cases x <;> fin_cases y <;> simpa [resolventBlock2x2_def] using hYm_le _ _
    have hs_le : |‖zm‖| ≤ (4 * (2 * B_all))⁻¹ := by
      rw [abs_of_nonneg (norm_nonneg zm)]
      have hzm : ‖zm‖ ≤ δ := hz (Fin.last m)
      have h8pos : 0 < 8 * B_all := by positivity
      have hinv : δ ≤ (8 * B_all)⁻¹ := calc
        δ = (8 * B_all * δ) * (8 * B_all)⁻¹ := by field_simp [h8pos.ne']
        _ ≤ 1 * (8 * B_all)⁻¹ := mul_le_mul_of_nonneg_right h8 (by positivity)
        _ = (8 * B_all)⁻¹ := one_mul _
      calc ‖zm‖ ≤ δ := hzm
        _ ≤ (8 * B_all)⁻¹ := hinv
        _ = (4 * (2 * B_all))⁻¹ := by ring_nf
    have hstep := norm_linearizedResolvent_singleEntryUpdate_sub_le Ym
      (rows (Fin.last m)) (cols (Fin.last m)) hu hw (by positivity : 0 < 2 * B_all) hs_le hB0 a b
    have hstep_le :
        ‖linearizedResolvent (multiEntryUpdate X rows cols z) w a b -
            linearizedResolvent Ym w a b‖ ≤
          16 * B_all ^ 2 * δ := by
      rw [hup_eq]
      refine hstep.trans ?_
      rw [abs_of_nonneg (norm_nonneg zm)]
      have hR : max ‖linearizedResolvent Ym w a (Sum.inl (rows (Fin.last m)))‖
          ‖linearizedResolvent Ym w a (Sum.inr (cols (Fin.last m)))‖ ≤ 2 * B_all :=
        max_le (hYm_le _ _) (hYm_le _ _)
      have hC : max ‖linearizedResolvent Ym w (Sum.inl (rows (Fin.last m))) b‖
          ‖linearizedResolvent Ym w (Sum.inr (cols (Fin.last m))) b‖ ≤ 2 * B_all :=
        max_le (hYm_le _ _) (hYm_le _ _)
      have hR_nn : 0 ≤ max ‖linearizedResolvent Ym w a (Sum.inl (rows (Fin.last m)))‖
          ‖linearizedResolvent Ym w a (Sum.inr (cols (Fin.last m)))‖ :=
        le_trans (norm_nonneg _) (le_max_left _ _)
      have hC_nn : 0 ≤ max ‖linearizedResolvent Ym w (Sum.inl (rows (Fin.last m))) b‖
          ‖linearizedResolvent Ym w (Sum.inr (cols (Fin.last m))) b‖ :=
        le_trans (norm_nonneg _) (le_max_left _ _)
      have hzm : ‖zm‖ ≤ δ := hz (Fin.last m)
      have hprod : max ‖linearizedResolvent Ym w a (Sum.inl (rows (Fin.last m)))‖
            ‖linearizedResolvent Ym w a (Sum.inr (cols (Fin.last m)))‖ *
          max ‖linearizedResolvent Ym w (Sum.inl (rows (Fin.last m))) b‖
            ‖linearizedResolvent Ym w (Sum.inr (cols (Fin.last m))) b‖ ≤
          (2 * B_all) * (2 * B_all) :=
        mul_le_mul hR hC hC_nn (by positivity)
      calc 4 * ‖zm‖ * _ * _
          = 4 * ‖zm‖ * (max ‖linearizedResolvent Ym w a (Sum.inl (rows (Fin.last m)))‖
              ‖linearizedResolvent Ym w a (Sum.inr (cols (Fin.last m)))‖ *
            max ‖linearizedResolvent Ym w (Sum.inl (rows (Fin.last m))) b‖
              ‖linearizedResolvent Ym w (Sum.inr (cols (Fin.last m))) b‖) := by ring
        _ ≤ 4 * δ * ((2 * B_all) * (2 * B_all)) :=
            mul_le_mul (by linarith) hprod (mul_nonneg hR_nn hC_nn) (by positivity)
        _ = 16 * B_all ^ 2 * δ := by ring
    have hsplit : linearizedResolvent (multiEntryUpdate X rows cols z) w a b -
          linearizedResolvent X w a b =
        (linearizedResolvent (multiEntryUpdate X rows cols z) w a b -
            linearizedResolvent Ym w a b) +
          (linearizedResolvent Ym w a b - linearizedResolvent X w a b) := by ring
    rw [hsplit]
    calc ‖_ + _‖ ≤ ‖linearizedResolvent (multiEntryUpdate X rows cols z) w a b -
            linearizedResolvent Ym w a b‖ +
          ‖linearizedResolvent Ym w a b - linearizedResolvent X w a b‖ := norm_add_le _ _
      _ ≤ 16 * B_all ^ 2 * δ + 16 * (m : ℝ) * B_all ^ 2 * δ := add_le_add hstep_le (hIH a b)
      _ = 16 * ((m + 1 : ℕ) : ℝ) * B_all ^ 2 * δ := by push_cast; ring

/-- Simultaneous all-entry and off-diagonal stability bounds under `multiEntryUpdate`. -/
theorem norm_linearizedResolvent_multiEntryUpdate_bounds {p n ℓ : ℕ}
    (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
    (z : Fin ℓ → ℂ) {w : ℂ} (hw : w.im ≠ 0) {B_all B_off δ : ℝ}
    (hB1 : 1 ≤ B_all) (hB_off_le : B_off ≤ B_all) (hδ : 0 ≤ δ)
    (hall : ∀ a b : Fin p ⊕ Fin n, ‖linearizedResolvent X w a b‖ ≤ B_all)
    (hoff : ∀ a b : Fin p ⊕ Fin n, a ≠ b → ‖linearizedResolvent X w a b‖ ≤ B_off)
    (hz : ∀ s : Fin ℓ, ‖z s‖ ≤ δ)
    (h8 : 8 * B_all * δ ≤ 1)
    (h16 : 16 * (ℓ : ℝ) * B_all ^ 2 * δ ≤ B_off) :
    (∀ a b : Fin p ⊕ Fin n,
      ‖linearizedResolvent (multiEntryUpdate X rows cols z) w a b‖ ≤ 2 * B_all) ∧
    (∀ a b : Fin p ⊕ Fin n, a ≠ b →
      ‖linearizedResolvent (multiEntryUpdate X rows cols z) w a b‖ ≤ 2 * B_off) := by
  have hsub := norm_linearizedResolvent_multiEntryUpdate_sub_le hw X rows cols z hB1 hδ hall hz
    h8 (h16.trans hB_off_le)
  refine ⟨fun a b ↦ ?_, fun a b hab ↦ ?_⟩
  · have htri := norm_le_norm_sub_add
      (linearizedResolvent (multiEntryUpdate X rows cols z) w a b) (linearizedResolvent X w a b)
    linarith [hsub a b, hall a b]
  · have htri := norm_le_norm_sub_add
      (linearizedResolvent (multiEntryUpdate X rows cols z) w a b) (linearizedResolvent X w a b)
    linarith [hsub a b, hoff a b hab]

/-! ### Section 2: Entry Replacement, Zeroing, Sign-Flipping, and Coupling -/

/-- Replace the single `(i, μ)` entry of a curried matrix `X : Fin p → Fin n → ℂ` with `u`. -/
def putEntry {p n : ℕ} (X : Fin p → Fin n → ℂ) (i : Fin p) (μ : Fin n) (u : ℂ) :
    Fin p → Fin n → ℂ :=
  Function.update X i (Function.update (X i) μ u)

/-- Definitional expansion of `putEntry`. -/
theorem putEntry_def {p n : ℕ} (X : Fin p → Fin n → ℂ) (i : Fin p) (μ : Fin n) (u : ℂ) :
    putEntry X i μ u = Function.update X i (Function.update (X i) μ u) := by rfl

/-- Entrywise evaluation of `putEntry`. -/
theorem putEntry_apply {p n : ℕ} (X : Fin p → Fin n → ℂ) (i : Fin p) (μ : Fin n) (u : ℂ)
    (a : Fin p) (b : Fin n) :
    putEntry X i μ u a b = if a = i ∧ b = μ then u else X a b := by
  rw [putEntry_def]
  by_cases ha : a = i
  · subst ha; simp only [Function.update_self, true_and]
    by_cases hb : b = μ
    · subst hb; simp
    · simp [hb]
  · simp [ha]

/-- Replace the `ℓ` entries `(rows s, cols s)` of `X : Fin p → Fin n → ℂ` with `z s`. -/
def putEntries {p n : ℕ} : ∀ {ℓ : ℕ}, (Fin p → Fin n → ℂ) → (Fin ℓ → Fin p) → (Fin ℓ → Fin n) →
    (Fin ℓ → ℂ) → (Fin p → Fin n → ℂ)
  | 0, X, _, _, _ => X
  | m + 1, X, rows, cols, z =>
      putEntry (putEntries X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc))
        (rows (Fin.last m)) (cols (Fin.last m)) (z (Fin.last m))

/-- Base case of `putEntries`. -/
@[simp] theorem putEntries_zero {p n : ℕ} (X : Fin p → Fin n → ℂ) (rows : Fin 0 → Fin p)
    (cols : Fin 0 → Fin n) (z : Fin 0 → ℂ) :
    putEntries X rows cols z = X := by rfl

/-- Inductive step of `putEntries`. -/
theorem putEntries_succ {p n m : ℕ} (X : Fin p → Fin n → ℂ) (rows : Fin (m + 1) → Fin p)
    (cols : Fin (m + 1) → Fin n) (z : Fin (m + 1) → ℂ) :
    putEntries X rows cols z =
      putEntry (putEntries X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc))
        (rows (Fin.last m)) (cols (Fin.last m)) (z (Fin.last m)) := by rfl

/-- Zero out the `ℓ` entries `(rows s, cols s)` of a matrix `X` via `multiEntryUpdate`. -/
def zeroEntries {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (cols : Fin ℓ → Fin n) : Matrix (Fin p) (Fin n) ℂ :=
  multiEntryUpdate X rows cols (fun s ↦ -X (rows s) (cols s))

/-- Definitional expansion of `zeroEntries`. -/
theorem zeroEntries_def {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (cols : Fin ℓ → Fin n) :
    zeroEntries X rows cols = multiEntryUpdate X rows cols (fun s ↦ -X (rows s) (cols s)) := by
  rfl

/-- Negate the entries `(rows s, cols s)` for `s ∈ S` via `multiEntryUpdate`. -/
def flipEntries {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (cols : Fin ℓ → Fin n) (S : Finset (Fin ℓ)) : Matrix (Fin p) (Fin n) ℂ :=
  multiEntryUpdate X rows cols (fun s ↦ if s ∈ S then (-2 : ℂ) * X (rows s) (cols s) else 0)

/-- Definitional expansion of `flipEntries`. -/
theorem flipEntries_def {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p)
    (cols : Fin ℓ → Fin n) (S : Finset (Fin ℓ)) :
    flipEntries X rows cols S =
      multiEntryUpdate X rows cols
        (fun s ↦ if s ∈ S then (-2 : ℂ) * X (rows s) (cols s) else 0) := by rfl

/-- Composition of two `multiEntryUpdate` calls on the same coordinates adds the increments. -/
theorem multiEntryUpdate_add_vec {p n : ℕ} :
    ∀ {ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
      (u v : Fin ℓ → ℂ),
      multiEntryUpdate (multiEntryUpdate X rows cols u) rows cols v =
        multiEntryUpdate X rows cols (fun s ↦ u s + v s)
  | 0, X, _, _, _, _ => by simp [multiEntryUpdate_zero]
  | m + 1, X, rows, cols, u, v => by
    rw [multiEntryUpdate_succ, multiEntryUpdate_succ, multiEntryUpdate_singleEntryUpdate_comm]
    have hcomb : singleEntryUpdate (singleEntryUpdate
        (multiEntryUpdate X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (u ∘ Fin.castSucc))
        (rows (Fin.last m)) (cols (Fin.last m)) (u (Fin.last m)) 1)
        (rows (Fin.last m)) (cols (Fin.last m)) (v (Fin.last m)) 1 =
      singleEntryUpdate
        (multiEntryUpdate X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (u ∘ Fin.castSucc))
        (rows (Fin.last m)) (cols (Fin.last m)) (u (Fin.last m) + v (Fin.last m)) 1 := by
      simp only [singleEntryUpdate_def, Complex.ofReal_one, one_smul]
      rw [add_assoc, ← add_smul]
    rw [hcomb, ← multiEntryUpdate_singleEntryUpdate_comm,
      multiEntryUpdate_add_vec X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
        (u ∘ Fin.castSucc) (v ∘ Fin.castSucc),
      multiEntryUpdate_succ]
    rfl

/-- Shifting `zeroEntries X rows cols` by `u` equals shifting `X` by `u s - X (rows s) (cols s)`. -/
theorem multiEntryUpdate_zeroEntries_eq {p n ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n) (u : Fin ℓ → ℂ) :
    multiEntryUpdate (zeroEntries X rows cols) rows cols u =
      multiEntryUpdate X rows cols (fun s ↦ u s - X (rows s) (cols s)) := by
  rw [zeroEntries_def, multiEntryUpdate_add_vec]
  congr 1; ext s; ring

/-- Entrywise formula for `multiEntryUpdate` on pairwise distinct coordinates. -/
theorem multiEntryUpdate_apply_of_inj {p n : ℕ} :
    ∀ {ℓ : ℕ} (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n),
      Function.Injective (fun s ↦ (rows s, cols s)) →
      ∀ (u : Fin ℓ → ℂ) (a : Fin p) (b : Fin n),
        multiEntryUpdate X rows cols u a b =
          X a b + ∑ s : Fin ℓ, if a = rows s ∧ b = cols s then u s else 0
  | 0, X, _, _, _, _, a, b => by simp [multiEntryUpdate_zero]
  | m + 1, X, rows, cols, hinj, u, a, b => by
    have hinj' : Function.Injective (fun s : Fin m ↦ (rows s.castSucc, cols s.castSucc)) :=
      fun s₁ s₂ h ↦ Fin.castSucc_injective m (hinj h)
    rw [multiEntryUpdate_succ, singleEntryUpdate_def, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.single_apply,
      multiEntryUpdate_apply_of_inj X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) hinj',
      Fin.sum_univ_castSucc]
    by_cases h : rows (Fin.last m) = a ∧ cols (Fin.last m) = b
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, Complex.ofReal_one, smul_eq_mul, one_mul,
        mul_one, Function.comp_apply]
      ring
    · have h' : ¬(a = rows (Fin.last m) ∧ b = cols (Fin.last m)) :=
        fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      simp only [h, h', ↓reduceIte, smul_zero, add_zero, Function.comp_apply]

/-- Entrywise formula for `putEntries` on pairwise distinct coordinates. -/
theorem putEntries_apply_of_inj {p n : ℕ} :
    ∀ {ℓ : ℕ} (X : Fin p → Fin n → ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n),
      Function.Injective (fun s ↦ (rows s, cols s)) →
      ∀ (z : Fin ℓ → ℂ) (a : Fin p) (b : Fin n),
        putEntries X rows cols z a b =
          X a b + ∑ s : Fin ℓ, if a = rows s ∧ b = cols s then z s - X a b else 0
  | 0, X, _, _, _, _, a, b => by simp [putEntries_zero]
  | m + 1, X, rows, cols, hinj, z, a, b => by
    have hinj' : Function.Injective (fun s : Fin m ↦ (rows s.castSucc, cols s.castSucc)) :=
      fun s₁ s₂ h ↦ Fin.castSucc_injective m (hinj h)
    rw [putEntries_succ, putEntry_apply,
      putEntries_apply_of_inj X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) hinj',
      Fin.sum_univ_castSucc]
    by_cases hlast : a = rows (Fin.last m) ∧ b = cols (Fin.last m)
    · rcases hlast with ⟨rfl, rfl⟩
      have hnone : ∀ s : Fin m,
          ¬(rows (Fin.last m) = rows s.castSucc ∧ cols (Fin.last m) = cols s.castSucc) :=
        fun s hs ↦ Fin.castSucc_ne_last s (hinj (Prod.ext hs.1.symm hs.2.symm))
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hc ↦ (hnone s hc).elim]; ring
    · simp [hlast]

/-- On pairwise distinct coordinates, `flipEntries` of `putEntries X rows cols z` equals
`multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols (signFlipVec S z)`. -/
theorem flipEntries_putEntries_eq {p n ℓ : ℕ} (X : Fin p → Fin n → ℂ)
    (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
    (hinj : Function.Injective (fun s ↦ (rows s, cols s)))
    (z : Fin ℓ → ℂ) (S : Finset (Fin ℓ)) :
    flipEntries (Matrix.of (putEntries X rows cols z)) rows cols S =
      multiEntryUpdate (zeroEntries (Matrix.of X) rows cols) rows cols (signFlipVec S z) := by
  rw [flipEntries_def, multiEntryUpdate_zeroEntries_eq]
  ext a b
  rw [multiEntryUpdate_apply_of_inj _ rows cols hinj,
    multiEntryUpdate_apply_of_inj _ rows cols hinj]
  simp only [Matrix.of_apply]
  rw [putEntries_apply_of_inj X rows cols hinj z a b, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : a = rows s ∧ b = cols s
  · rcases hs with ⟨rfl, rfl⟩
    have hput_s : putEntries X rows cols z (rows s) (cols s) = z s := by
      rw [putEntries_apply_of_inj X rows cols hinj z (rows s) (cols s)]
      have huniq : ∀ t : Fin ℓ, (rows s = rows t ∧ cols s = cols t) ↔ t = s := fun t ↦
        ⟨fun h ↦ (hinj (Prod.ext h.1 h.2)).symm, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
      simp_rw [huniq]
      simp
    simp only [and_self, ↓reduceIte, hput_s, signFlipVec_apply]
    split_ifs <;> ring
  · simp [hs]

/-- Continuity of `flipEntries (Matrix.of X) rows cols S` in `X : Fin p → Fin n → ℂ`. -/
theorem continuous_flipEntries_entry {p n ℓ : ℕ} (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
    (S : Finset (Fin ℓ)) (a : Fin p) (b : Fin n) :
    Continuous (fun X : Fin p → Fin n → ℂ ↦ flipEntries (Matrix.of X) rows cols S a b) := by
  have hbase (i : Fin p) (μ : Fin n) : Continuous (fun X : Fin p → Fin n → ℂ ↦ Matrix.of X i μ) :=
    (continuous_apply μ).comp (continuous_apply i)
  have hstep : ∀ {m : ℕ} (r : Fin m → Fin p) (c : Fin m → Fin n)
      (u : Fin m → (Fin p → Fin n → ℂ) → ℂ), (∀ s, Continuous (u s)) →
      ∀ (i : Fin p) (μ : Fin n),
        Continuous (fun X : Fin p → Fin n → ℂ ↦
          multiEntryUpdate (Matrix.of X) r c (fun s ↦ u s X) i μ) := by
    intro m
    induction m with
    | zero => intro _ _ _ _ i μ; simpa [multiEntryUpdate_zero] using hbase i μ
    | succ m ih =>
      intro r c u hu i μ
      have heq : (fun X : Fin p → Fin n → ℂ ↦
          multiEntryUpdate (Matrix.of X) r c (fun s ↦ u s X) i μ) =
          fun X ↦ singleEntryUpdate
            (multiEntryUpdate (Matrix.of X) (r ∘ Fin.castSucc) (c ∘ Fin.castSucc)
              (fun s ↦ u s.castSucc X)) (r (Fin.last m)) (c (Fin.last m)) (u (Fin.last m) X) 1
            i μ := funext fun X ↦ by rw [multiEntryUpdate_succ]; rfl
      rw [heq]
      exact continuous_singleEntryUpdate_entry (ih _ _ _ (fun s ↦ hu s.castSucc))
        (r (Fin.last m)) (c (Fin.last m)) (hu (Fin.last m)) continuous_const i μ
  have hcont := hstep rows cols
    (fun s X ↦ if s ∈ S then (-2 : ℂ) * X (rows s) (cols s) else 0)
    (fun s ↦ by
      by_cases hs : s ∈ S
      · simp only [hs, ↓reduceIte]
        exact continuous_const.mul ((continuous_apply (cols s)).comp (continuous_apply (rows s)))
      · simp only [hs, ↓reduceIte]; exact continuous_const) a b
  convert hcont using 1; ext X; rw [flipEntries_def]; rfl

/-- Updating a single coordinate of a finite product measure with an independent draw from the
same marginal preserves the product measure. -/
private lemma measurePreserving_update_pi {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin m → Measure α) [∀ j, IsProbabilityMeasure (μ j)] (j₀ : Fin m) :
    MeasurePreserving (fun q : (Fin m → α) × α ↦ Function.update q.1 j₀ q.2)
      ((Measure.pi μ).prod (μ j₀)) (Measure.pi μ) := by
  cases m with
  | zero => exact j₀.elim0
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ α) j₀
    let μ' : Fin k → Measure α := fun j ↦ μ (j₀.succAbove j)
    have hmp : MeasurePreserving e (Measure.pi μ) ((μ j₀).prod (Measure.pi μ')) :=
      measurePreserving_piFinSuccAbove μ j₀
    have hstep1 : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl α))
        ((Measure.pi μ).prod (μ j₀)) (((μ j₀).prod (Measure.pi μ')).prod (μ j₀)) :=
      hmp.prod (MeasurePreserving.id (μ j₀))
    have hstep2 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : (α × (Fin k → α)) × α ≃ᵐ α × ((Fin k → α) × α))
        (((μ j₀).prod (Measure.pi μ')).prod (μ j₀))
        ((μ j₀).prod ((Measure.pi μ').prod (μ j₀))) :=
      measurePreserving_prodAssoc (μ j₀) (Measure.pi μ') (μ j₀)
    have hstep3 : MeasurePreserving Prod.snd
        ((μ j₀).prod ((Measure.pi μ').prod (μ j₀))) ((Measure.pi μ').prod (μ j₀)) :=
      measurePreserving_snd
    have hstep4 : MeasurePreserving Prod.swap
        ((Measure.pi μ').prod (μ j₀)) ((μ j₀).prod (Measure.pi μ')) :=
      Measure.measurePreserving_swap
    have hcomp := hmp.symm.comp (hstep4.comp (hstep3.comp (hstep2.comp hstep1)))
    have hfun : (fun q : (Fin (k + 1) → α) × α ↦ Function.update q.1 j₀ q.2) =
        (⇑e.symm ∘ Prod.swap ∘ Prod.snd ∘
          ⇑(MeasurableEquiv.prodAssoc : (α × (Fin k → α)) × α ≃ᵐ _) ∘
          ⇑(e.prodCongr (MeasurableEquiv.refl α))) := by
      funext ⟨x, b⟩
      ext s
      change Function.update x j₀ b s =
        Fin.insertNth (α := fun _ ↦ α) j₀ b (fun i ↦ x (j₀.succAbove i)) s
      by_cases hs : s = j₀
      · subst hs; simp
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hs
        simp [Fin.succAbove_ne]
    rw [hfun]; exact hcomp

/-- Replacing a single matrix entry `(i, μ)` by an independent copy from `ν i μ` preserves
`Measure.pi (entryRowMeasure ν)`. -/
theorem measurePreserving_putEntry {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    [∀ i μ, IsProbabilityMeasure (ν i μ)] (i : Fin p) (μ : Fin n) :
    MeasurePreserving (fun q : (Fin p → Fin n → ℂ) × ℂ ↦ putEntry q.1 i μ q.2)
      ((Measure.pi (entryRowMeasure ν)).prod (ν i μ)) (Measure.pi (entryRowMeasure ν)) := by
  cases p with
  | zero => exact i.elim0
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Fin n → ℂ) i
    let ρ' : Fin k → Measure (Fin n → ℂ) := fun j ↦ entryRowMeasure ν (i.succAbove j)
    have hmp : MeasurePreserving e (Measure.pi (entryRowMeasure ν))
        ((entryRowMeasure ν i).prod (Measure.pi ρ')) :=
      measurePreserving_piFinSuccAbove (entryRowMeasure ν) i
    have hcol : MeasurePreserving (fun q : (Fin n → ℂ) × ℂ ↦ Function.update q.1 μ q.2)
        ((entryRowMeasure ν i).prod (ν i μ)) (entryRowMeasure ν i) := by
      simpa only [entryRowMeasure_def] using measurePreserving_update_pi (ν i) μ
    have h1 : MeasurePreserving (e.prodCongr (MeasurableEquiv.refl ℂ))
        ((Measure.pi (entryRowMeasure ν)).prod (ν i μ))
        (((entryRowMeasure ν i).prod (Measure.pi ρ')).prod (ν i μ)) :=
      hmp.prod (MeasurePreserving.id (ν i μ))
    have h2 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : ((Fin n → ℂ) × (Fin k → Fin n → ℂ)) × ℂ ≃ᵐ _)
        (((entryRowMeasure ν i).prod (Measure.pi ρ')).prod (ν i μ))
        ((entryRowMeasure ν i).prod ((Measure.pi ρ').prod (ν i μ))) :=
      measurePreserving_prodAssoc (entryRowMeasure ν i) (Measure.pi ρ') (ν i μ)
    have h3 : MeasurePreserving
        ((MeasurableEquiv.refl (Fin n → ℂ)).prodCongr
          (MeasurableEquiv.prodComm : (Fin k → Fin n → ℂ) × ℂ ≃ᵐ _))
        ((entryRowMeasure ν i).prod ((Measure.pi ρ').prod (ν i μ)))
        ((entryRowMeasure ν i).prod ((ν i μ).prod (Measure.pi ρ'))) :=
      (MeasurePreserving.id _).prod Measure.measurePreserving_swap
    have h4 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : ((Fin n → ℂ) × ℂ) × (Fin k → Fin n → ℂ) ≃ᵐ _).symm
        ((entryRowMeasure ν i).prod ((ν i μ).prod (Measure.pi ρ')))
        (((entryRowMeasure ν i).prod (ν i μ)).prod (Measure.pi ρ')) :=
      (measurePreserving_prodAssoc (entryRowMeasure ν i) (ν i μ) (Measure.pi ρ')).symm
    have h5 : MeasurePreserving
        (Prod.map (fun q : (Fin n → ℂ) × ℂ ↦ Function.update q.1 μ q.2) id)
        (((entryRowMeasure ν i).prod (ν i μ)).prod (Measure.pi ρ'))
        ((entryRowMeasure ν i).prod (Measure.pi ρ')) :=
      hcol.prod (MeasurePreserving.id (Measure.pi ρ'))
    have hcomp := hmp.symm.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
    have hfun : (fun q : (Fin (k + 1) → Fin n → ℂ) × ℂ ↦ putEntry q.1 i μ q.2) =
        (⇑e.symm ∘ Prod.map (fun q : (Fin n → ℂ) × ℂ ↦ Function.update q.1 μ q.2) id ∘
          ⇑(MeasurableEquiv.prodAssoc : ((Fin n → ℂ) × ℂ) × (Fin k → Fin n → ℂ) ≃ᵐ _).symm ∘
          ⇑((MeasurableEquiv.refl (Fin n → ℂ)).prodCongr
            (MeasurableEquiv.prodComm : (Fin k → Fin n → ℂ) × ℂ ≃ᵐ _)) ∘
          ⇑(MeasurableEquiv.prodAssoc : ((Fin n → ℂ) × (Fin k → Fin n → ℂ)) × ℂ ≃ᵐ _) ∘
          ⇑(e.prodCongr (MeasurableEquiv.refl ℂ))) := by
      funext ⟨X, u⟩
      ext a b
      rw [putEntry_def]
      change Function.update X i (Function.update (X i) μ u) a b =
        Fin.insertNth (α := fun _ ↦ Fin n → ℂ) i (Function.update (X i) μ u)
          (fun j ↦ X (i.succAbove j)) a b
      by_cases ha : a = i
      · subst ha; simp
      · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq ha
        simp [Fin.succAbove_ne]
    rw [hfun]; exact hcomp

/-- Replacing `ℓ` entries `(rows s, cols s)` by independent copies from `ν (rows s) (cols s)`
preserves `Measure.pi (entryRowMeasure ν)`. -/
theorem measurePreserving_putEntries {p n : ℕ} (ν : Fin p → Fin n → Measure ℂ)
    [∀ i μ, IsProbabilityMeasure (ν i μ)] :
    ∀ {ℓ : ℕ} (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n),
      MeasurePreserving
        (fun q : (Fin p → Fin n → ℂ) × (Fin ℓ → ℂ) ↦ putEntries q.1 rows cols q.2)
        ((Measure.pi (entryRowMeasure ν)).prod (Measure.pi fun s ↦ ν (rows s) (cols s)))
        (Measure.pi (entryRowMeasure ν))
  | 0, _, _ => by
    simpa only [putEntries_zero] using measurePreserving_fst
  | m + 1, rows, cols => by
    let P := Measure.pi (entryRowMeasure ν)
    let ν' : Fin m → Measure ℂ := fun s ↦ ν (rows s.castSucc) (cols s.castSucc)
    let ν_l : Measure ℂ := ν (rows (Fin.last m)) (cols (Fin.last m))
    let eC := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmpC : MeasurePreserving eC (Measure.pi fun s ↦ ν (rows s) (cols s))
        (ν_l.prod (Measure.pi ν')) := by
      simpa only [Fin.succAbove_last] using
        measurePreserving_piFinSuccAbove (fun s ↦ ν (rows s) (cols s)) (Fin.last m)
    have h1 : MeasurePreserving ((MeasurableEquiv.refl (Fin p → Fin n → ℂ)).prodCongr eC)
        (P.prod (Measure.pi fun s ↦ ν (rows s) (cols s))) (P.prod (ν_l.prod (Measure.pi ν'))) :=
      (MeasurePreserving.id P).prod hmpC
    have h2 : MeasurePreserving
        ((MeasurableEquiv.refl (Fin p → Fin n → ℂ)).prodCongr
          (MeasurableEquiv.prodComm : ℂ × (Fin m → ℂ) ≃ᵐ _))
        (P.prod (ν_l.prod (Measure.pi ν'))) (P.prod ((Measure.pi ν').prod ν_l)) :=
      (MeasurePreserving.id P).prod Measure.measurePreserving_swap
    have h3 : MeasurePreserving
        (MeasurableEquiv.prodAssoc : ((Fin p → Fin n → ℂ) × (Fin m → ℂ)) × ℂ ≃ᵐ _).symm
        (P.prod ((Measure.pi ν').prod ν_l)) ((P.prod (Measure.pi ν')).prod ν_l) :=
      (measurePreserving_prodAssoc P (Measure.pi ν') ν_l).symm
    have hIH := measurePreserving_putEntries ν (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
    have h4 : MeasurePreserving
        (Prod.map (fun q : (Fin p → Fin n → ℂ) × (Fin m → ℂ) ↦
          putEntries q.1 (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) q.2) id)
        ((P.prod (Measure.pi ν')).prod ν_l) (P.prod ν_l) :=
      hIH.prod (MeasurePreserving.id ν_l)
    have h5 := measurePreserving_putEntry ν (rows (Fin.last m)) (cols (Fin.last m))
    have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
    have hfun : (fun q : (Fin p → Fin n → ℂ) × (Fin (m + 1) → ℂ) ↦ putEntries q.1 rows cols q.2) =
        ((fun q : (Fin p → Fin n → ℂ) × ℂ ↦
            putEntry q.1 (rows (Fin.last m)) (cols (Fin.last m)) q.2) ∘
          Prod.map (fun q : (Fin p → Fin n → ℂ) × (Fin m → ℂ) ↦
            putEntries q.1 (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) q.2) id ∘
          ⇑(MeasurableEquiv.prodAssoc : ((Fin p → Fin n → ℂ) × (Fin m → ℂ)) × ℂ ≃ᵐ _).symm ∘
          ⇑((MeasurableEquiv.refl (Fin p → Fin n → ℂ)).prodCongr
            (MeasurableEquiv.prodComm : ℂ × (Fin m → ℂ) ≃ᵐ _)) ∘
          ⇑((MeasurableEquiv.refl (Fin p → Fin n → ℂ)).prodCongr eC)) := by
      funext ⟨X, z⟩
      rw [putEntries_succ]
      change putEntry (putEntries X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc) (z ∘ Fin.castSucc))
          (rows (Fin.last m)) (cols (Fin.last m)) (z (Fin.last m)) =
        putEntry (putEntries X (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
          (fun j ↦ z ((Fin.last m).succAbove j))) (rows (Fin.last m)) (cols (Fin.last m))
          (z (Fin.last m))
      have hsucc : (fun j : Fin m ↦ z ((Fin.last m).succAbove j)) = z ∘ Fin.castSucc :=
        funext fun j ↦ by simp [Fin.succAbove_last]
      rw [hsucc]
    rw [hfun]; exact hcomp

/-! ### Section 3: Spectral Control, Moment Tails, and Factored Remainder Bounds -/

/-- Lower bound `((τ⁻¹ + 1 + √γMax) * √n)⁻¹ ≤ mpControl 1 γ n w` on `mpSpectralDomain n τ`. -/
theorem inv_sqrt_mul_le_mpControl {γMax γ τ : ℝ} {n : ℕ} {w : ℂ}
    (hγ : 0 < γ) (hγ_hi : γ ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n)
    (hw : w ∈ mpSpectralDomain n τ) :
    ((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n)⁻¹ ≤ mpControl 1 γ n w := by
  have hw_unp := (mpSpectralDomain_def n τ w).mp hw
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden_pos : 0 < τ⁻¹ + 1 + Real.sqrt γMax := by
    have : 0 < τ⁻¹ := inv_pos.mpr hτ.1; positivity
  have hge := im_mpStieltjesScaled_ge zero_lt_one hγ hw_unp.1
  have hbase_le : ‖w‖ + 1 ^ 2 * (1 + Real.sqrt γ) ≤ τ⁻¹ + 1 + Real.sqrt γMax := by
    have hsq : Real.sqrt γ ≤ Real.sqrt γMax := Real.sqrt_le_sqrt hγ_hi
    linarith [hw_unp.2.2.1]
  have hbase_pos : 0 < ‖w‖ + 1 ^ 2 * (1 + Real.sqrt γ) := by positivity
  have him_div : ((τ⁻¹ + 1 + Real.sqrt γMax) ^ 2)⁻¹ ≤
      (mpStieltjesScaled 1 γ w).im / w.im := by
    rw [le_div_iff₀ hw_unp.1]
    calc ((τ⁻¹ + 1 + Real.sqrt γMax) ^ 2)⁻¹ * w.im
        = w.im / (τ⁻¹ + 1 + Real.sqrt γMax) ^ 2 := by rw [div_eq_inv_mul]
      _ ≤ w.im / (‖w‖ + 1 ^ 2 * (1 + Real.sqrt γ)) ^ 2 :=
          div_le_div_of_nonneg_left hw_unp.1.le (sq_pos_of_pos hbase_pos)
            (pow_le_pow_left₀ hbase_pos.le hbase_le 2)
      _ ≤ (mpStieltjesScaled 1 γ w).im := hge
  have hdiv : (((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n) ^ 2)⁻¹ ≤
      (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) := by
    have hrew1 : (((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n) ^ 2)⁻¹ =
        (n : ℝ)⁻¹ * ((τ⁻¹ + 1 + Real.sqrt γMax) ^ 2)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le, mul_inv, mul_comm]
    have hrew2 : (mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im) =
        (n : ℝ)⁻¹ * ((mpStieltjesScaled 1 γ w).im / w.im) := by
      field_simp [hn_pos.ne', hw_unp.1.ne']
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left him_div (inv_nonneg.mpr hn_pos.le)
  have hsqrt : ((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n)⁻¹ ≤
      Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) := by
    calc ((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n)⁻¹
        = Real.sqrt ((((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n)⁻¹) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt ((((τ⁻¹ + 1 + Real.sqrt γMax) * Real.sqrt n) ^ 2)⁻¹) := by rw [inv_pow]
      _ ≤ Real.sqrt ((mpStieltjesScaled 1 γ w).im / ((n : ℝ) * w.im)) := Real.sqrt_le_sqrt hdiv
  rw [mpControl_def]
  have hpos2 : 0 ≤ ((n : ℝ) * w.im)⁻¹ := by have := hw_unp.1; positivity
  linarith

/-- Product moment bound on `Measure.pi ν_sel` from uniform rescaled moment bounds `μ`. -/
theorem integral_prod_norm_pow_le {p n : ℕ} (hn : 1 ≤ n)
    (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')]
    {μ : ℕ → ℝ} {r : ℕ}
    (hmom : ∀ i μ',
      Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
      ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) :
    ∀ {ℓ : ℕ} (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n),
      Integrable (fun z : Fin ℓ → ℂ ↦ ∏ s : Fin ℓ, ‖z s‖ ^ r)
        (Measure.pi fun s ↦ ν (rows s) (cols s)) ∧
      ∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ r)
          ∂(Measure.pi fun s ↦ ν (rows s) (cols s)) ≤
        (max (μ r) 0 * (Real.sqrt n)⁻¹ ^ r) ^ ℓ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h1 (i : Fin p) (μ' : Fin n) :
      Integrable (fun z : ℂ ↦ ‖z‖ ^ r) (ν i μ') ∧
      ∫ z : ℂ, ‖z‖ ^ r ∂(ν i μ') ≤ max (μ r) 0 * (Real.sqrt n)⁻¹ ^ r := by
    have hmul : (fun z : ℂ ↦ ‖z‖ ^ r) =
        fun z : ℂ ↦ (Real.sqrt n)⁻¹ ^ r * ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r := funext fun z ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le, mul_pow, ← mul_assoc,
        ← mul_pow, inv_mul_cancel₀ hsq_pos.ne', one_pow, one_mul]
    rw [hmul]
    refine ⟨(hmom i μ').1.const_mul _, ?_⟩
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hmom i μ').2.trans (le_max_left _ _)) (by positivity)
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, integrable_const, integral_const,
      probReal_univ, smul_eq_mul, mul_one, le_refl, and_self]
  | succ m ih =>
    intro rows cols
    let ν_s : Fin (m + 1) → Measure ℂ := fun s ↦ ν (rows s) (cols s)
    let ν' : Fin m → Measure ℂ := fun s ↦ ν (rows s.castSucc) (cols s.castSucc)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℂ) (Fin.last m)
    have hmp : MeasurePreserving e (Measure.pi ν_s) ((ν_s (Fin.last m)).prod (Measure.pi ν')) := by
      simpa only [Fin.succAbove_last] using measurePreserving_piFinSuccAbove ν_s (Fin.last m)
    obtain ⟨hint', hle'⟩ := ih (rows ∘ Fin.castSucc) (cols ∘ Fin.castSucc)
    obtain ⟨hint1, hle1⟩ := h1 (rows (Fin.last m)) (cols (Fin.last m))
    have hprod_int : Integrable (fun q : ℂ × (Fin m → ℂ) ↦
        ‖q.1‖ ^ r * ∏ s : Fin m, ‖q.2 s‖ ^ r) ((ν_s (Fin.last m)).prod (Measure.pi ν')) :=
      hint1.mul_prod hint'
    have hcomp_eq : (fun z : Fin (m + 1) → ℂ ↦ ∏ s : Fin (m + 1), ‖z s‖ ^ r) =
        (fun q : ℂ × (Fin m → ℂ) ↦ ‖q.1‖ ^ r * ∏ s : Fin m, ‖q.2 s‖ ^ r) ∘ e := by
      funext z
      change (∏ s : Fin (m + 1), ‖z s‖ ^ r) =
        ‖z (Fin.last m)‖ ^ r * ∏ s : Fin m, ‖z ((Fin.last m).succAbove s)‖ ^ r
      rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun s _ ↦ by simp [Fin.succAbove_last]
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]
      exact (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod_int
    · rw [hcomp_eq]
      change ∫ x : Fin (m + 1) → ℂ, (fun q : ℂ × (Fin m → ℂ) ↦
          ‖q.1‖ ^ r * ∏ s : Fin m, ‖q.2 s‖ ^ r) (e x) ∂Measure.pi ν_s ≤ _
      rw [hmp.integral_comp' (fun q : ℂ × (Fin m → ℂ) ↦
        ‖q.1‖ ^ r * ∏ s : Fin m, ‖q.2 s‖ ^ r),
        integral_prod_mul (f := fun x : ℂ ↦ ‖x‖ ^ r)
          (g := fun y : Fin m → ℂ ↦ ∏ s : Fin m, ‖y s‖ ^ r), pow_succ']
      exact mul_le_mul hle1 hle'
        (integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) r)
        (by positivity)

/-- Markov entry-norm tail bound from a uniform `r`-th rescaled moment bound `μ r`. -/
theorem entry_norm_tail_le {n : ℕ} (hn : 1 ≤ n) {ν : Measure ℂ} [IsProbabilityMeasure ν]
    {μr δ : ℝ} (hδ : 0 < δ) {r : ℕ}
    (hint : Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) ν)
    (hmom : ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂ν ≤ μr) :
    ν.real {z : ℂ | δ < ‖z‖} ≤ max μr 0 / (Real.sqrt n * δ) ^ r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hthr_pos : 0 < (Real.sqrt n * δ) ^ r := pow_pos (mul_pos hsq_pos hδ) r
  have hsub : {z : ℂ | δ < ‖z‖} ⊆ {z : ℂ | (Real.sqrt n * δ) ^ r ≤
      ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsq_pos.le]
    exact pow_le_pow_left₀ (mul_pos hsq_pos hδ).le
      (mul_le_mul_of_nonneg_left hz.le hsq_pos.le) r
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun z ↦ pow_nonneg (norm_nonneg _) r) hint ((Real.sqrt n * δ) ^ r)
  have hmeas_le : ν.real {z : ℂ | δ < ‖z‖} ≤
      ν.real {z : ℂ | (Real.sqrt n * δ) ^ r ≤ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r} :=
    measureReal_mono hsub
  rw [le_div_iff₀' hthr_pos]
  calc (Real.sqrt n * δ) ^ r * ν.real {z : ℂ | δ < ‖z‖}
      ≤ (Real.sqrt n * δ) ^ r *
          ν.real {z : ℂ | (Real.sqrt n * δ) ^ r ≤ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r} :=
        mul_le_mul_of_nonneg_left hmeas_le hthr_pos.le
    _ ≤ ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂ν := hmarkov
    _ ≤ max μr 0 := hmom.trans (le_max_left _ _)

/-- Young-inequality bound for `∫ 1_E(z) * (∏ s, ‖z s‖^3) ∂μZ`: for any `α > 0`,
`∫ 1_E(z) * (∏ s, ‖z s‖^3) ≤ α * μZ.real E + (4 * α)⁻¹ * ∫ (∏ s, ‖z s‖^6)`. -/
theorem integral_indicator_mul_prod_cube_le {ℓ : ℕ} {μZ : Measure (Fin ℓ → ℂ)}
    [IsProbabilityMeasure μZ] {E : Set (Fin ℓ → ℂ)} (hE : MeasurableSet E)
    {α : ℝ} (hα : 0 < α)
    (hZ3 : Integrable (fun z : Fin ℓ → ℂ ↦ ∏ s : Fin ℓ, ‖z s‖ ^ 3) μZ)
    (hZ6 : Integrable (fun z : Fin ℓ → ℂ ↦ ∏ s : Fin ℓ, ‖z s‖ ^ 6) μZ) :
    Integrable (fun z : Fin ℓ → ℂ ↦
      E.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3) μZ ∧
    ∫ z : Fin ℓ → ℂ, (E.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3) ∂μZ ≤
      α * μZ.real E + (4 * α)⁻¹ * ∫ z : Fin ℓ → ℂ, (∏ s : Fin ℓ, ‖z s‖ ^ 6) ∂μZ := by
  have hbad_int : Integrable (fun z : Fin ℓ → ℂ ↦
      E.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3) μZ :=
    hZ3.mono'
      (((integrable_const (1 : ℝ)).indicator hE).aestronglyMeasurable.mul
        hZ3.aestronglyMeasurable)
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z),
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)]
        by_cases hz : z ∈ E
        · simp only [Set.indicator_of_mem hz, one_mul, le_refl]
        · simp only [Set.indicator_of_notMem hz, zero_mul]
          exact Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)
  refine ⟨hbad_int, ?_⟩
  have hpt (z : Fin ℓ → ℂ) :
      E.indicator (fun _ ↦ (1 : ℝ)) z * ∏ s : Fin ℓ, ‖z s‖ ^ 3 ≤
        α * E.indicator (fun _ ↦ (1 : ℝ)) z + (4 * α)⁻¹ * ∏ s : Fin ℓ, ‖z s‖ ^ 6 := by
    set a := E.indicator (fun _ ↦ (1 : ℝ)) z
    set b := ∏ s : Fin ℓ, ‖z s‖ ^ 3
    have hb_sq : ∏ s : Fin ℓ, ‖z s‖ ^ 6 = b ^ 2 := by
      dsimp only [b]; rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun s _ ↦ by ring
    rw [hb_sq]
    have ha_sq : a ^ 2 = a := by dsimp only [a]; by_cases hz : z ∈ E <;> simp [hz]
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have h1 : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt hα.le
    have h2 : ((2 * Real.sqrt α)⁻¹) ^ 2 = (4 * α)⁻¹ := by
      rw [inv_pow, mul_pow, h1]; ring_nf
    have hcross : 2 * (Real.sqrt α * a) * ((2 * Real.sqrt α)⁻¹ * b) = a * b := by
      field_simp [hsqrt_pos.ne']
    have hsq : 0 ≤ (Real.sqrt α * a - (2 * Real.sqrt α)⁻¹ * b) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt α * a - (2 * Real.sqrt α)⁻¹ * b) ^ 2 =
        α * a + (4 * α)⁻¹ * b ^ 2 - a * b := by
      calc (Real.sqrt α * a - (2 * Real.sqrt α)⁻¹ * b) ^ 2
          = (Real.sqrt α) ^ 2 * a ^ 2 -
              2 * (Real.sqrt α * a) * ((2 * Real.sqrt α)⁻¹ * b) +
              ((2 * Real.sqrt α)⁻¹) ^ 2 * b ^ 2 := by ring
        _ = α * a - a * b + (4 * α)⁻¹ * b ^ 2 := by rw [h1, ha_sq, hcross, h2]
        _ = α * a + (4 * α)⁻¹ * b ^ 2 - a * b := by ring
    linarith
  have hint_rhs : Integrable (fun z : Fin ℓ → ℂ ↦
      α * E.indicator (fun _ ↦ (1 : ℝ)) z + (4 * α)⁻¹ * ∏ s : Fin ℓ, ‖z s‖ ^ 6) μZ :=
    (((integrable_const (1 : ℝ)).indicator hE).const_mul α).add (hZ6.const_mul (4 * α)⁻¹)
  refine (integral_mono hbad_int hint_rhs hpt).trans_eq ?_
  rw [integral_add (((integrable_const (1 : ℝ)).indicator hE).const_mul α)
    (hZ6.const_mul (4 * α)⁻¹), integral_const_mul, integral_const_mul, integral_indicator hE,
    setIntegral_const, smul_eq_mul, mul_one]

/-- Pointwise norm bound for the `ℓ`-fold sign-flip Taylor remainder integrand under simultaneous
all-entry and off-diagonal resolvent bounds. -/
theorem norm_signFlip_iterDeriv3_le {p n k ℓ c₀ : ℕ}
    (X : Matrix (Fin p) (Fin n) ℂ) (rows : Fin ℓ → Fin p) (cols : Fin ℓ → Fin n)
    (rep : Fin p ⊕ Fin n → Fin p ⊕ Fin n)
    (hrep : ∀ s : Fin ℓ, rep (Sum.inl (rows s)) = rep (Sum.inr (cols s)))
    (L : List (ℂ × ResMonomial p n)) {C B_diag B_off : ℝ} (hC : 0 ≤ C)
    (hB_off_nn : 0 ≤ B_off) (hB_off_le : B_off ≤ B_diag) (hB_diag_ge1 : 1 ≤ B_diag)
    (hc₀ : c₀ ≤ k)
    (hL : ∀ t ∈ L, ‖t.1‖ ≤ C ∧ t.2.length = k ∧ c₀ ≤ crossCount rep t.2)
    {w : ℂ} (t : Fin ℓ → ℝ) (z : Fin ℓ → ℂ)
    (hG_all : ∀ S : Finset (Fin ℓ), ∀ a b : Fin p ⊕ Fin n,
      ‖linearizedResolvent (multiEntryUpdate (zeroEntries X rows cols) rows cols
          (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w a b‖ ≤ B_diag)
    (hG_off : ∀ S : Finset (Fin ℓ), ∀ a b : Fin p ⊕ Fin n, a ≠ b →
      ‖linearizedResolvent (multiEntryUpdate (zeroEntries X rows cols) rows cols
          (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w a b‖ ≤ B_off) :
    ‖∑ S : Finset (Fin ℓ), ((-1 : ℂ) ^ S.card) *
        evalLinComb
          (multiEntryUpdate (zeroEntries X rows cols) rows cols
            (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
          (iterDeriv3LinComb rows cols (signFlipVec S z) L)‖ ≤
      ((2 : ℝ) ^ ℓ * ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * (L.length : ℝ)) * C *
        B_diag ^ (k + 3 * ℓ - c₀) * B_off ^ c₀) * ∏ s : Fin ℓ, ‖z s‖ ^ 3 := by
  refine (norm_sum_le _ _).trans ?_
  have hle : ∀ S ∈ (Finset.univ : Finset (Finset (Fin ℓ))),
      ‖((-1 : ℂ) ^ S.card) *
        evalLinComb
          (multiEntryUpdate (zeroEntries X rows cols) rows cols
            (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w
          (iterDeriv3LinComb rows cols (signFlipVec S z) L)‖ ≤
        (((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * (L.length : ℝ)) * C *
          B_diag ^ (k + 3 * ℓ - c₀) * B_off ^ c₀) * ∏ s : Fin ℓ, ‖z s‖ ^ 3 := fun S _ ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    obtain ⟨_, _, hinv⟩ := iterDeriv3LinComb_invariants rep hC rows cols hrep
      (signFlipVec S z) L hL
    have hnb := norm_evalLinComb_le
      (multiEntryUpdate (zeroEntries X rows cols) rows cols
        (fun s ↦ (t s : ℂ) * signFlipVec S z s)) w rep
      (iterDeriv3LinComb rows cols (signFlipVec S z) L)
      (mul_nonneg hC (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3))
      hB_off_nn hB_off_le hB_diag_ge1 (hc₀.trans (Nat.le_add_right k (3 * ℓ)))
      hinv (hG_all S) (hG_off S)
    have hlen_le := iterDeriv3LinComb_length_le rows cols (signFlipVec S z) L
      (fun u hu ↦ (hL u hu).2.1)
    have hprod_sf : (∏ s : Fin ℓ, ‖signFlipVec S z s‖ ^ 3) = ∏ s : Fin ℓ, ‖z s‖ ^ 3 :=
      Finset.prod_congr rfl fun s _ ↦ by simp only [signFlipVec_apply]; split_ifs <;> simp
    rw [hprod_sf] at hnb
    refine hnb.trans ?_
    have hlenR : ((iterDeriv3LinComb rows cols (signFlipVec S z) L).length : ℝ) ≤
        ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * (L.length : ℝ)) := by exact_mod_cast hlen_le
    have hfac_nn : 0 ≤ C * B_diag ^ (k + 3 * ℓ - c₀) * B_off ^ c₀ * ∏ s : Fin ℓ, ‖z s‖ ^ 3 :=
      mul_nonneg
        (mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_one.trans hB_diag_ge1) _))
          (pow_nonneg hB_off_nn _))
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)
    calc ((iterDeriv3LinComb rows cols (signFlipVec S z) L).length : ℝ) *
          (C * ∏ s : Fin ℓ, ‖z s‖ ^ 3) * B_diag ^ (k + 3 * ℓ - c₀) * B_off ^ c₀
        = ((iterDeriv3LinComb rows cols (signFlipVec S z) L).length : ℝ) *
          (C * B_diag ^ (k + 3 * ℓ - c₀) * B_off ^ c₀ * ∏ s : Fin ℓ, ‖z s‖ ^ 3) := by ring
      _ ≤ ((8 * (k + 3 * ℓ) ^ 3) ^ ℓ * (L.length : ℝ)) *
          (C * B_diag ^ (k + 3 * ℓ - c₀) * B_off ^ c₀ * ∏ s : Fin ℓ, ‖z s‖ ^ 3) :=
          mul_le_mul_of_nonneg_right hlenR hfac_nn
      _ = _ := by ring
  refine (Finset.sum_le_sum hle).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end ProbabilityTheory
