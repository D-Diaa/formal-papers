module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.NumberTheory.Diophantine.FixedRankMatrices

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive Congruence-Shell Sieve and Lower Bound for Fixed-Rank Integer Matrices

For `1 ≤ k < n`, we prove `H ^ (k * n) * Real.log H =O[Filter.atTop] Matrix.fixedRankIntCount n k H`
from standard Lean axioms by constructing disjoint dyadic congruence shells of primitive `k × n`
integer matrices modulo `Q = (16 * k)!`, proving `GL (Fin k) ℤ` shell rigidity, and sieving maximal
minors by prefix induction.

## Main results

* `PaperLib.Diophantine.exists_mul_eq_one_of_minorGcd_eq_one`: every `k × n` integer matrix
  (`k ≤ n`) with `V.minorGcd = 1` admits an integer right inverse `S` satisfying `V * S = 1`.
* `PaperLib.Diophantine.shell_and_gl_rigidity_of_diag_dominant_congruent`: shell separation and
  `GL (Fin k) ℤ` rigidity for diagonally dominant congruent `k × k` blocks.
* `PaperLib.Diophantine.card_primitive_congruent_shell_ge`: inductive cofactor sieve lower bound
  `(1 / 2) * k ^ k * L ^ (k * n)` for primitive matrices in the congruence shell at scale `L`.
* `PaperLib.Diophantine.mul_log_isBigO_fixedRankIntCount`: for `1 ≤ k < n`,
  `(fun H : ℝ ↦ H ^ (k * n) * Real.log H) =O[Filter.atTop] fun H ↦ Matrix.fixedRankIntCount n k H`.

## References

* Y. R. Katznelson, *Integral matrices of fixed rank*, Proc. Amer. Math. Soc. **120** (1994),
  667–675.
* M. Newman, *Integral Matrices*, Academic Press, 1972.
-/

public section

namespace PaperLib.Diophantine

open Asymptotics Filter

/-! ### Integer right inverse of a primitive row matrix -/

/-- Every `k × n` integer matrix (`k ≤ n`) whose maximal-minor greatest common divisor equals `1`
admits an integer right inverse `S : Matrix (Fin n) (Fin k) ℤ` with `V * S = 1`. -/
theorem exists_mul_eq_one_of_minorGcd_eq_one {k n : ℕ} (hkn : k ≤ n)
    {V : Matrix (Fin k) (Fin n) ℤ} (hV : V.minorGcd = 1) :
    ∃ S : Matrix (Fin n) (Fin k) ℤ, V * S = 1 := by
  obtain ⟨r, hrk, _, P, Q, d, hd_pos, _, hSNF⟩ := Matrix.exists_rect_smith_normal_form V
  have hr_eq : r = k := by
    by_contra hne
    have h0 : V.minorGcd = 0 := by
      rw [← Matrix.minorGcd_unit_mul_unit P V Q, hSNF,
        Matrix.minorGcd_rectDiagonal_of_lt (lt_of_le_of_ne hrk hne) d]
    omega
  subst hr_eq
  have hprod : ∏ i : Fin r, d i = 1 := by
    rw [← Matrix.minorGcd_eq_prod_of_rect_smith_normal_form hkn (fun i ↦ (hd_pos i).le) hSNF, hV]
  rw [show d = fun _ ↦ 1 from funext fun i ↦
    Int.eq_one_of_dvd_one (hd_pos i).le (hprod ▸ Finset.dvd_prod_of_mem d (Finset.mem_univ i))]
    at hSNF
  let DT := (Matrix.rectDiagonal r n (fun _ : Fin r ↦ (1 : ℤ))).transpose
  have hDDT : Matrix.rectDiagonal r n (fun _ : Fin r ↦ (1 : ℤ)) * DT = 1 := by
    ext i j; dsimp only [DT]; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hkn i)]
    · rw [Matrix.transpose_apply,
        Matrix.rectDiagonal_apply_same r n _ i (Fin.castLE hkn i) rfl i.isLt, one_mul]
      by_cases hij : i = j
      · subst hij; rw [Matrix.rectDiagonal_apply_same r n _ i (Fin.castLE hkn i) rfl i.isLt,
          Matrix.one_apply_eq]
      · rw [Matrix.rectDiagonal_apply_ne r n _ (Fin.val_ne_of_ne (Ne.symm hij)),
          Matrix.one_apply_ne hij]
    · exact fun t _ ht ↦ by
        rw [Matrix.rectDiagonal_apply_ne r n _ (fun heq ↦ ht (Fin.ext heq.symm)), zero_mul]
    · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
  let S : Matrix (Fin n) (Fin r) ℤ := (Q : Matrix (Fin n) (Fin n) ℤ) * DT * (P : Matrix _ _ ℤ)
  have hPVS : (P : Matrix (Fin r) (Fin r) ℤ) * (V * S) = (P : Matrix (Fin r) (Fin r) ℤ) := by
    calc (P : Matrix (Fin r) (Fin r) ℤ) * (V * S)
        = ((P : Matrix (Fin r) (Fin r) ℤ) * V * (Q : Matrix (Fin n) (Fin n) ℤ)) *
            DT * (P : Matrix (Fin r) (Fin r) ℤ) := by simp only [S, Matrix.mul_assoc]
      _ = (P : Matrix (Fin r) (Fin r) ℤ) := by rw [hSNF, hDDT, Matrix.one_mul]
  exact ⟨S, by rw [← Matrix.one_mul (V * S), ← Units.inv_mul P, Matrix.mul_assoc, hPVS,
    Units.inv_mul]⟩

/-! ### Shell separation and unimodular rigidity -/

private def IsDiagDomShell (k Q L : ℕ) (W : Matrix (Fin k) (Fin k) ℤ) : Prop :=
  (∀ i : Fin k, 4 * (k : ℤ) * Q * L < W i i ∧ W i i ≤ 5 * (k : ℤ) * Q * L + 1) ∧
    (∀ i j : Fin k, i ≠ j → 0 < W i j ∧ W i j ≤ (Q : ℤ) * L)

private lemma exists_row_max_pos_and_bound {k Q L L' : ℕ} (hk : 1 ≤ k) (hQ : 2 ≤ Q) (hL : 1 ≤ L)
    {W W' : Matrix (Fin k) (Fin k) ℤ} (hW : IsDiagDomShell k Q L W)
    (hW' : IsDiagDomShell k Q L' W') {H : GL (Fin k) ℤ}
    (hHW : W' = (H : Matrix (Fin k) (Fin k) ℤ) * W) (i : Fin k) :
    ∃ j₀ : Fin k, 1 ≤ (H : Matrix (Fin k) (Fin k) ℤ) i j₀ ∧
      (∀ j : Fin k, |(H : Matrix (Fin k) (Fin k) ℤ) i j| ≤ (H : Matrix (Fin k) (Fin k) ℤ) i j₀) ∧
      (3 * (k : ℤ) * Q * L) * (H : Matrix (Fin k) (Fin k) ℤ) i j₀ < 5 * (k : ℤ) * Q * L' + 1 := by
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun j ↦ |(H : Matrix (Fin k) (Fin k) ℤ) i j|) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let M : ℤ := |(H : Matrix (Fin k) (Fin k) ℤ) i j₀|
  have hM_ge_one : 1 ≤ M := by
    by_contra hlt
    have hall0 : ∀ j : Fin k, (H : Matrix (Fin k) (Fin k) ℤ) i j = 0 := fun j ↦
      abs_nonpos_iff.mp ((hj₀_max j (Finset.mem_univ j)).trans (by omega))
    have hmul1 : ((H : Matrix (Fin k) (Fin k) ℤ) * (↑H⁻¹ : Matrix (Fin k) (Fin k) ℤ)) i i = 1 := by
      simp only [Units.mul_inv, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun j _ ↦ by rw [hall0 j, zero_mul]] at hmul1; omega
  let Soff : ℤ := ∑ r ∈ Finset.univ.erase j₀, (H : Matrix (Fin k) (Fin k) ℤ) i r * W r j₀
  have hexp : W' i j₀ = (H : Matrix (Fin k) (Fin k) ℤ) i j₀ * W j₀ j₀ + Soff := by
    rw [hHW, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have hMQL_pos : 0 < M * ((Q : ℤ) * L) := mul_pos (by omega) (mul_pos (by omega) (by omega))
  have hSoff_abs : |Soff| < (k : ℤ) * M * Q * L := by
    have hsum_le : |Soff| ≤ ∑ _r ∈ Finset.univ.erase j₀, M * ((Q : ℤ) * L) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun r hr ↦ by
        have hr_ne : r ≠ j₀ := Finset.ne_of_mem_erase hr
        rw [abs_mul, abs_of_nonneg (hW.2 r j₀ hr_ne).1.le]
        exact mul_le_mul (hj₀_max r (Finset.mem_univ r)) (hW.2 r j₀ hr_ne).2
          (hW.2 r j₀ hr_ne).1.le (by positivity)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one] at hsum_le
    linarith [show ((k : ℤ) - 1) * (M * (Q * L)) = k * M * Q * L - M * (Q * L) by ring]
  have hSoff_bd := abs_lt.mp hSoff_abs; have hW_diag := (hW.1 j₀).1
  have hW'_pos : 0 < W' i j₀ := by
    by_cases h : i = j₀
    · subst h; linarith [(hW'.1 i).1, show (0 : ℤ) ≤ 4 * (k : ℤ) * Q * L' by positivity]
    · exact (hW'.2 i j₀ h).1
  have hW'_le : W' i j₀ ≤ 5 * (k : ℤ) * Q * L' + 1 := by
    by_cases h : i = j₀
    · subst h; exact (hW'.1 i).2
    · have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
      linarith [(hW'.2 i j₀ h).2, mul_le_mul_of_nonneg_right (by linarith : (1 : ℤ) ≤ 5 * k)
        (by positivity : (0 : ℤ) ≤ Q * L')]
  have hHM_pos : 0 ≤ (H : Matrix (Fin k) (Fin k) ℤ) i j₀ := by
    by_contra hneg; push Not at hneg
    have hHM_eq : (H : Matrix (Fin k) (Fin k) ℤ) i j₀ = -M := by
      dsimp only [M]; rw [abs_of_neg hneg]; ring
    linarith [hSoff_bd.2, show (H : Matrix (Fin k) (Fin k) ℤ) i j₀ * W j₀ j₀ <
      -(4 * (k : ℤ) * M * Q * L) by rw [hHM_eq]; nlinarith]
  have hHM_eq : (H : Matrix (Fin k) (Fin k) ℤ) i j₀ = M := (abs_of_nonneg hHM_pos).symm
  have hdiag_gt : 4 * (k : ℤ) * M * Q * L < (H : Matrix (Fin k) (Fin k) ℤ) i j₀ * W j₀ j₀ := by
    rw [hHM_eq]; nlinarith
  have hW'_gt : (3 * (k : ℤ) * Q * L) * (H : Matrix (Fin k) (Fin k) ℤ) i j₀ < W' i j₀ := by
    rw [hHM_eq]; linarith [hSoff_bd.1]
  exact ⟨j₀, hHM_eq ▸ hM_ge_one, fun j ↦ hHM_eq ▸ hj₀_max j (Finset.mem_univ j),
    hW'_gt.trans_le hW'_le⟩

private lemma map_zmod_eq_one_of_modEq {k Q : ℕ} {M : Matrix (Fin k) (Fin k) ℤ}
    (hM : ∀ i j : Fin k, M i j ≡ (1 : Matrix (Fin k) (Fin k) ℤ) i j [ZMOD (Q : ℤ)]) :
    M.map (Int.castRingHom (ZMod Q)) = 1 := by
  ext a b; simp only [Matrix.map_apply, Int.coe_castRingHom]
  have h := (ZMod.intCast_eq_intCast_iff (M a b)
    ((1 : Matrix (Fin k) (Fin k) ℤ) a b) Q).mpr (hM a b)
  by_cases hab : a = b
  · subst hab; simpa only [Matrix.one_apply_eq, Int.cast_one] using h
  · simpa only [Matrix.one_apply_ne hab, Int.cast_zero] using h

/-- **Shell separation and unimodular rigidity for diagonally dominant congruent matrices.**
Let `1 ≤ k`, `2 ≤ Q`, and `B₀ = 5 * k * Q + 2`. If `W, W' : Matrix (Fin k) (Fin k) ℤ` are
congruent to `1` modulo `Q` and satisfy the diagonally dominant shell bounds at scales
`L = B₀ ^ ℓ` and `L' = B₀ ^ ℓ'` (`1 ≤ ℓ`, `1 ≤ ℓ'`), and `G : GL (Fin k) ℤ` satisfies
`W' = (G : Matrix (Fin k) (Fin k) ℤ) * W`, then `ℓ = ℓ'` and `G = 1`. -/
theorem shell_and_gl_rigidity_of_diag_dominant_congruent {k Q ℓ ℓ' : ℕ}
    (hk : 1 ≤ k) (hQ : 2 ≤ Q) (hℓ : 1 ≤ ℓ) (hℓ' : 1 ≤ ℓ')
    {W W' : Matrix (Fin k) (Fin k) ℤ} {G : GL (Fin k) ℤ}
    (hW_mod : ∀ i j : Fin k, W i j ≡ (1 : Matrix (Fin k) (Fin k) ℤ) i j [ZMOD (Q : ℤ)])
    (hW_diag : ∀ i : Fin k, (4 * k * Q * (5 * k * Q + 2) ^ ℓ : ℤ) < W i i ∧
      W i i ≤ (5 * k * Q * (5 * k * Q + 2) ^ ℓ + 1 : ℤ))
    (hW_off : ∀ i j : Fin k, i ≠ j → 0 < W i j ∧ W i j ≤ (Q * (5 * k * Q + 2) ^ ℓ : ℤ))
    (hW'_mod : ∀ i j : Fin k, W' i j ≡ (1 : Matrix (Fin k) (Fin k) ℤ) i j [ZMOD (Q : ℤ)])
    (hW'_diag : ∀ i : Fin k, (4 * k * Q * (5 * k * Q + 2) ^ ℓ' : ℤ) < W' i i ∧
      W' i i ≤ (5 * k * Q * (5 * k * Q + 2) ^ ℓ' + 1 : ℤ))
    (hW'_off : ∀ i j : Fin k, i ≠ j → 0 < W' i j ∧ W' i j ≤ (Q * (5 * k * Q + 2) ^ ℓ' : ℤ))
    (hGW : W' = (G : Matrix (Fin k) (Fin k) ℤ) * W) :
    ℓ = ℓ' ∧ G = 1 := by
  let B₀ : ℕ := 5 * k * Q + 2
  have hB₀_pos : 1 ≤ B₀ := by dsimp only [B₀]; omega
  have hW_shell : IsDiagDomShell k Q (B₀ ^ ℓ) W :=
    ⟨fun i ↦ by dsimp only [B₀]; push_cast; exact hW_diag i,
    fun i j hij ↦ by dsimp only [B₀]; push_cast; exact hW_off i j hij⟩
  have hW'_shell : IsDiagDomShell k Q (B₀ ^ ℓ') W' :=
    ⟨fun i ↦ by dsimp only [B₀]; push_cast; exact hW'_diag i,
    fun i j hij ↦ by dsimp only [B₀]; push_cast; exact hW'_off i j hij⟩
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hQZ : (2 : ℤ) ≤ Q := by exact_mod_cast hQ
  have hkQ : 2 ≤ (k : ℤ) * Q := by nlinarith
  have h_le_of_mul : ∀ {a b : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℤ} {H : GL (Fin k) ℤ},
      1 ≤ b → IsDiagDomShell k Q (B₀ ^ a) M₁ → IsDiagDomShell k Q (B₀ ^ b) M₂ →
      M₂ = (H : Matrix (Fin k) (Fin k) ℤ) * M₁ → a ≤ b := by
    intro a b M₁ M₂ H _ hM₁ hM₂ hHM; by_contra hgt
    have ha_pos : 1 ≤ B₀ ^ a := Nat.one_le_pow a B₀ hB₀_pos
    have hbZ : (1 : ℤ) ≤ ((B₀ ^ b : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow b B₀ hB₀_pos
    obtain ⟨j₀, hj₀_ge, _, hj₀_lt⟩ := exists_row_max_pos_and_bound hk hQ ha_pos hM₁ hM₂ hHM ⟨0, hk⟩
    have hpow : B₀ ^ b * B₀ ≤ B₀ ^ a := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hB₀_pos (by omega)
    have hpowZ : ((B₀ ^ b : ℕ) : ℤ) * (5 * (k : ℤ) * Q + 2) ≤ ((B₀ ^ a : ℕ) : ℤ) := by
      exact_mod_cast hpow
    have hpos3 : 0 < 3 * (k : ℤ) * Q * ((B₀ ^ a : ℕ) : ℤ) := by positivity
    have h3 : 3 * (k : ℤ) * Q * ((B₀ ^ a : ℕ) : ℤ) < 5 * (k : ℤ) * Q * ((B₀ ^ b : ℕ) : ℤ) + 1 := by
      nlinarith
    have h6 : 6 * (((B₀ ^ b : ℕ) : ℤ) * (5 * (k : ℤ) * Q + 2)) ≤
      3 * (k : ℤ) * Q * ((B₀ ^ a : ℕ) : ℤ) :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpowZ (by positivity))
    nlinarith
  have hℓ_eq : ℓ = ℓ' := le_antisymm (h_le_of_mul hℓ' hW_shell hW'_shell hGW)
    (h_le_of_mul hℓ hW'_shell hW_shell (by rw [hGW, ← Matrix.mul_assoc, Units.inv_mul,
      Matrix.one_mul]))
  subst hℓ_eq; refine ⟨rfl, Units.ext ?_⟩; rw [Units.val_one]
  let φ := Int.castRingHom (ZMod Q)
  have hG_zmod : (G : Matrix (Fin k) (Fin k) ℤ).map φ = 1 := by
    have hmul : W'.map φ = (G : Matrix (Fin k) (Fin k) ℤ).map φ * W.map φ := by
      rw [hGW]; ext a b; simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
    rw [map_zmod_eq_one_of_modEq hW'_mod, map_zmod_eq_one_of_modEq hW_mod, Matrix.mul_one] at hmul
    exact hmul.symm
  have hL_pos : 1 ≤ B₀ ^ ℓ := Nat.one_le_pow ℓ B₀ hB₀_pos
  ext i j
  obtain ⟨j₀, hj₀_ge, hj₀_abs, hj₀_lt⟩ :=
    exists_row_max_pos_and_bound hk hQ hL_pos hW_shell hW'_shell hGW i
  have hj₀_eq_one : (G : Matrix (Fin k) (Fin k) ℤ) i j₀ = 1 := by
    have hLZ : (1 : ℤ) ≤ ((B₀ ^ ℓ : ℕ) : ℤ) := by exact_mod_cast hL_pos
    have : 2 ≤ (k : ℤ) * Q * ((B₀ ^ ℓ : ℕ) : ℤ) := by nlinarith
    have : (G : Matrix (Fin k) (Fin k) ℤ) i j₀ < 2 := by nlinarith
    omega
  have hoff_zero : ∀ c : Fin k, c ≠ i → (G : Matrix (Fin k) (Fin k) ℤ) i c = 0 := fun c hci ↦ by
    have hz : (((G : Matrix (Fin k) (Fin k) ℤ) i c : ℤ) : ZMod Q) = ((0 : ℤ) : ZMod Q) := by
      simpa only [φ, Matrix.map_apply, Int.coe_castRingHom, Matrix.one_apply_ne hci.symm,
        Int.cast_zero] using congr_fun (congr_fun hG_zmod i) c
    have hdvd : (Q : ℤ) ∣ (G : Matrix (Fin k) (Fin k) ℤ) i c :=
      Int.modEq_zero_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ Q).mp hz)
    have habs : |(G : Matrix (Fin k) (Fin k) ℤ) i c| ≤ 1 := (hj₀_abs c).trans_eq hj₀_eq_one
    exact Int.eq_zero_of_abs_lt_dvd hdvd (by linarith)
  by_cases hij : i = j
  · subst hij; have hj₀_i : j₀ = i := by by_contra hne; have := hoff_zero j₀ hne; omega
    subst hj₀_i; rw [hj₀_eq_one, Matrix.one_apply_eq]
  · rw [hoff_zero j (Ne.symm hij), Matrix.one_apply_ne hij]

/-! ### Inductive cofactor sieve for primitive congruence shells -/

private lemma int_prime_dvd_mul {p : ℕ} (hp : Nat.Prime p) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  exact (hp.dvd_mul.mp h).imp Int.natCast_dvd.mpr Int.natCast_dvd.mpr

private lemma card_pi_fin_Icc_one (m L : ℕ) :
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (1 : ℤ) L).card = L ^ m := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1; omega

private lemma card_filter_dvd_linear_le {p W : ℕ} (hp : Nat.Prime p) (hW : 1 ≤ W)
    (a b lo hi : ℤ) (hwidth : hi - lo + 1 = (W : ℤ)) (ha : ¬ (p : ℤ) ∣ a) :
    ((Finset.Icc lo hi).filter fun x ↦ (p : ℤ) ∣ a * x + b).card ≤ (W - 1) / p + 1 := by
  let S := (Finset.Icc lo hi).filter fun x ↦ (p : ℤ) ∣ a * x + b
  change S.card ≤ (W - 1) / p + 1
  by_cases hS : S.Nonempty
  · let x₀ : ℤ := S.min' hS
    rcases Finset.mem_filter.mp (Finset.min'_mem S hS) with ⟨hx₀_Icc, hx₀_dvd⟩
    have hx₀_lo : lo ≤ x₀ := (Finset.mem_Icc.mp hx₀_Icc).1
    let f : ℤ → ℕ := fun x ↦ (x - x₀).toNat / p
    have hf_step : ∀ x ∈ S, x = x₀ + (p : ℤ) * (f x : ℤ) ∧ f x ≤ (W - 1) / p := fun x hx ↦ by
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1 with ⟨_, hx_hi⟩
      have hdiff : (p : ℤ) ∣ a * (x - x₀) := by
        rw [show a * (x - x₀) = (a * x + b) - (a * x₀ + b) by ring]
        exact dvd_sub (Finset.mem_filter.mp hx).2 hx₀_dvd
      have htoNat : ((x - x₀).toNat : ℤ) = x - x₀ :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.min'_le S x hx))
      have hp_nat : p ∣ (x - x₀).toNat := by
        rw [← Int.natCast_dvd_natCast, htoNat]; exact (int_prime_dvd_mul hp hdiff).resolve_left ha
      have hle_W : (x - x₀).toNat ≤ W - 1 :=
        Int.toNat_le.mpr (by rw [Nat.cast_sub hW, Nat.cast_one]; linarith)
      have hmulZ : (p : ℤ) * (f x : ℤ) = x - x₀ := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hp_nat, htoNat]
      exact ⟨by linarith, Nat.div_le_div_right hle_W⟩
    have hf_inj : Set.InjOn f (S : Set ℤ) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
      have h1 := (hf_step x₁ (Finset.mem_coe.mp hx₁)).1
      have h2 := (hf_step x₂ (Finset.mem_coe.mp hx₂)).1
      rw [heq] at h1; linarith
    have hf_sub : S.image f ⊆ Finset.range ((W - 1) / p + 1) := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      rw [Finset.mem_range]; have := (hf_step x hx).2; omega
    rw [← Finset.card_image_of_injOn hf_inj]
    exact (Finset.card_le_card hf_sub).trans_eq (Finset.card_range _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _

private lemma nat_div_add_one_le_two_mul_div {p W : ℕ} (hp : Nat.Prime p) (hpW : p ≤ W) :
    (((W - 1) / p + 1 : ℕ) : ℝ) ≤ 2 * (W : ℝ) / (p : ℝ) := by
  have h1_le : (1 : ℝ) ≤ (W : ℝ) / (p : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hpW)
  have hle1 : (((W - 1) / p + 1 : ℕ) : ℝ) ≤ ((W / p : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le W 1)) 1
  linarith [Nat.cast_div_le (m := W) (n := p) (α := ℝ),
    show (W : ℝ) / p + (W : ℝ) / p = 2 * (W : ℝ) / p by ring]

private lemma card_piFinset_filter_coord_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lo hi : ι → ℤ) (j₀ : ι) {p : ℕ} (hp : Nat.Prime p) (hlo_le : lo j₀ ≤ hi j₀)
    (hp_card : p ≤ (Finset.Icc (lo j₀) (hi j₀)).card) {a : ℤ} (ha : ¬ (p : ℤ) ∣ a)
    (b : (ι → ℤ) → ℤ) (hb : ∀ (u : ι → ℤ) (x : ℤ), b (Function.update u j₀ x) = b u) :
    ((((Fintype.piFinset fun j ↦ Finset.Icc (lo j) (hi j)).filter
        fun u ↦ (p : ℤ) ∣ a * u j₀ + b u).card : ℕ) : ℝ) ≤
      (2 / (p : ℝ)) * (((Fintype.piFinset fun j ↦ Finset.Icc (lo j) (hi j)).card : ℕ) : ℝ) := by
  classical
  let box : ι → Finset ℤ := fun j ↦ Finset.Icc (lo j) (hi j); let Rest := {j : ι // j ≠ j₀}
  let restBox : Finset (Rest → ℤ) := Fintype.piFinset fun j : Rest ↦ box j.1
  let liftRest : (Rest → ℤ) → (ι → ℤ) := fun u' j ↦ if h : j = j₀ then 0 else u' ⟨j, h⟩
  let fiber : (Rest → ℤ) → Finset ℤ :=
    fun u' ↦ (box j₀).filter fun x ↦ (p : ℤ) ∣ a * x + b (liftRest u')
  let target := (Fintype.piFinset box).filter fun u ↦ (p : ℤ) ∣ a * u j₀ + b u
  have hsub : target ⊆ restBox.biUnion fun u' ↦
      (fiber u').image fun x ↦ Function.update (liftRest u') j₀ x := fun u hu ↦ by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hu
    have hupd : Function.update (liftRest fun j ↦ u j.1) j₀ (u j₀) = u := by
      ext j; by_cases hj : j = j₀
      · subst hj; simp only [Function.update_self]
      · simp only [Function.update_of_ne hj, liftRest, hj, dite_false]
    refine Finset.mem_biUnion.mpr ⟨fun j ↦ u j.1, Fintype.mem_piFinset.mpr fun j ↦ hu.1 j.1,
      Finset.mem_image.mpr ⟨u j₀, Finset.mem_filter.mpr ⟨hu.1 j₀, ?_⟩, hupd⟩⟩
    rw [← hb (liftRest fun j ↦ u j.1) (u j₀), hupd]; exact hu.2
  let W : ℕ := (box j₀).card
  have hW_width : hi j₀ - lo j₀ + 1 = (W : ℤ) := by dsimp only [W, box]; rw [Int.card_Icc]; omega
  have hcard_nat : target.card ≤ restBox.card * ((W - 1) / p + 1) :=
    calc target.card ≤ ∑ u' ∈ restBox, (fiber u').card := ((Finset.card_le_card hsub).trans
          Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
      _ ≤ ∑ _u' ∈ restBox, ((W - 1) / p + 1) := Finset.sum_le_sum fun u' _ ↦
          card_filter_dvd_linear_le hp (le_trans hp.pos hp_card) a (b (liftRest u')) _ _ hW_width ha
      _ = restBox.card * ((W - 1) / p + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hprod_split : (Fintype.piFinset box).card = W * restBox.card := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ (box j).card) (Finset.mem_univ j₀)]
    exact congr_arg (W * ·) (Finset.prod_bij (fun j hj ↦ ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.mk.inj h)
      (fun c _ ↦ ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ c.1⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl))
  calc (target.card : ℝ) ≤ (restBox.card : ℝ) * (((W - 1) / p + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ (restBox.card : ℝ) * (2 * (W : ℝ) / (p : ℝ)) :=
        mul_le_mul_of_nonneg_left (nat_div_add_one_le_two_mul_div hp hp_card) (Nat.cast_nonneg _)
    _ = (2 / (p : ℝ)) * ((Fintype.piFinset box).card : ℝ) := by rw [hprod_split, Nat.cast_mul]; ring

private lemma sum_inv_sq_Ioc_le {m L : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ Finset.Ioc m L, (1 / (d : ℝ) ^ 2) ≤ 1 / (m : ℝ) := by
  by_cases hLm : L ≤ m
  · rw [Finset.Ioc_eq_empty_of_le hLm, Finset.sum_empty]; positivity
  have hmL : m ≤ L := by omega
  have htele : ∀ N : ℕ, m ≤ N →
      ∑ d ∈ Finset.Ioc m N, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) = 1 / (m : ℝ) - 1 / (N : ℝ) := by
    intro N hN; induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih => rw [Finset.sum_Ioc_succ_top hn, ih]; push_cast; ring
  calc ∑ d ∈ Finset.Ioc m L, (1 / (d : ℝ) ^ 2)
      ≤ ∑ d ∈ Finset.Ioc m L, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := Finset.sum_le_sum fun d hd ↦ by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hd).1; omega)
        have hd0 : (0 : ℝ) < d := by linarith
        have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
        refine (show (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / (((d : ℝ) - 1) * (d : ℝ)) from ?_).trans_eq
          (by field_simp [hd0.ne', hd1.ne']; ring)
        rw [one_div, one_div]; exact inv_anti₀ (mul_pos hd1 hd0) (by nlinarith)
    _ ≤ 1 / (m : ℝ) := by
        rw [htele L hmL]; linarith [show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity]

private lemma det_abs_le_factorial_mul_pow {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) {M : ℤ}
    (hA : ∀ i j : Fin r, |A i j| ≤ M) : |A.det| ≤ (r.factorial : ℤ) * M ^ r := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i : Fin r, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin r), ∏ i : Fin r, |A (σ i) i| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun σ _ ↦ by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
          · rw [hs, one_smul, Finset.abs_prod]
          · rw [hs, Units.neg_smul, one_smul, abs_neg, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ _i : Fin r, M := by gcongr with σ _ i _; exact hA (σ i) i
    _ = (r.factorial : ℤ) * M ^ r := by
        rw [Finset.prod_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private lemma card_large_prime_divisors_le {r L : ℕ} {Δ : ℤ} (hΔ_ne : Δ ≠ 0)
    (hΔ_lt : Δ.natAbs < L ^ (r + 1)) :
    (Δ.natAbs.primeFactors.filter fun p ↦ L < p).card ≤ r := by
  let P := Δ.natAbs.primeFactors.filter fun p ↦ L < p
  change P.card ≤ r; by_contra hgt
  have hdvd : (∏ p ∈ P, p) ∣ Δ.natAbs :=
    (Finset.prod_dvd_prod_of_subset P Δ.natAbs.primeFactors id
      (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd Δ.natAbs)
  have hle : L ^ (r + 1) ≤ Δ.natAbs :=
    calc L ^ (r + 1) ≤ (L + 1) ^ P.card :=
          (Nat.pow_le_pow_left (Nat.le_succ L) (r + 1)).trans
            (Nat.pow_le_pow_right (Nat.succ_pos L) (by omega))
      _ = ∏ _p ∈ P, (L + 1) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ P, p := by gcongr with p hp; exact (Finset.mem_filter.mp hp).2
      _ ≤ Δ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hΔ_ne) hdvd
  exact absurd hle (not_le_of_gt hΔ_lt)

private def shellBox (k r c L : ℕ) : Finset (Matrix (Fin r) (Fin c) ℤ) :=
  (Fintype.piFinset fun i : Fin r ↦ Fintype.piFinset fun j : Fin c ↦
    if (i : ℕ) = (j : ℕ) then Finset.Icc (4 * (k : ℤ) * L + 1) (5 * (k : ℤ) * L)
    else Finset.Icc (1 : ℤ) L).map Matrix.of.toEmbedding

private lemma mem_shellBox_iff {k r c L : ℕ} {T : Matrix (Fin r) (Fin c) ℤ} :
    T ∈ shellBox k r c L ↔ ∀ (i : Fin r) (j : Fin c),
      T i j ∈ (if (i : ℕ) = (j : ℕ) then Finset.Icc (4 * (k : ℤ) * L + 1) (5 * (k : ℤ) * L)
        else Finset.Icc (1 : ℤ) L) := by
  simp only [shellBox, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset]
  exact ⟨fun ⟨B, hB, hBT⟩ ↦ hBT ▸ hB, fun hT ↦ ⟨T, hT, rfl⟩⟩

private def shiftMat (r c Q : ℕ) (T : Matrix (Fin r) (Fin c) ℤ) : Matrix (Fin r) (Fin c) ℤ :=
  Matrix.rectDiagonal r c (fun _ : Fin r ↦ (1 : ℤ)) + (Q : ℤ) • T

private noncomputable def primPrefix (k r Q L : ℕ) : Finset (Matrix (Fin r) (Fin (r + 1)) ℤ) :=
  (shellBox k r (r + 1) L).filter fun T ↦ (shiftMat r (r + 1) Q T).minorGcd = 1

private lemma abs_shiftMat_le_of_mem_shellBox {k r c Q L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L)
    {T : Matrix (Fin r) (Fin c) ℤ} (hT : T ∈ shellBox k r c L) (i : Fin r) (j : Fin c) :
    |shiftMat r c Q T i j| ≤ (5 * (k : ℤ) * Q + 1) * L := by
  have hTij := (mem_shellBox_iff.mp hT) i j
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hLZ : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hQZ : (0 : ℤ) ≤ Q := by positivity
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij] at hTij; rcases Finset.mem_Icc.mp hTij with ⟨hlo, hhi⟩
    simp only [shiftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.rectDiagonal_apply_same r c _ i j hij i.isLt]
    rw [abs_of_nonneg (by linarith [mul_nonneg hQZ (by nlinarith : (0 : ℤ) ≤ T i j)])]
    linarith [mul_le_mul_of_nonneg_left hhi hQZ]
  · rw [ite_eq_right hij] at hTij; rcases Finset.mem_Icc.mp hTij with ⟨hlo, hhi⟩
    simp only [shiftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.rectDiagonal_apply_ne r c _ hij, zero_add,
        abs_of_nonneg (mul_nonneg hQZ (by linarith))]
    linarith [mul_le_mul_of_nonneg_left hhi hQZ,
      mul_le_mul_of_nonneg_right (by linarith : (1 : ℤ) ≤ 5 * k) (by positivity : (0 : ℤ) ≤ Q * L)]

private lemma det_leading_modEq_one {r c Q : ℕ} (hrc : r ≤ c) (T : Matrix (Fin r) (Fin c) ℤ) :
    ((shiftMat r c Q T).submatrix id (Fin.castLE hrc)).det ≡ 1 [ZMOD (Q : ℤ)] := by
  let B := (shiftMat r c Q T).submatrix id (Fin.castLE hrc); rw [← ZMod.intCast_eq_intCast_iff]
  have hmap : B.map (Int.castRingHom (ZMod Q)) = 1 := by
    ext i j; simp only [B, shiftMat, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
    by_cases hij : i = j
    · subst hij; rw [Matrix.rectDiagonal_apply_same r c _ i (Fin.castLE hrc i) rfl i.isLt,
        Int.cast_one, Matrix.one_apply_eq]
    · rw [Matrix.rectDiagonal_apply_ne r c _ (Fin.val_ne_of_ne hij), Int.cast_zero,
        Matrix.one_apply_ne hij]
  calc ((B.det : ℤ) : ZMod Q)
      = ((Int.castRingHom (ZMod Q)).mapMatrix B).det := RingHom.map_det (Int.castRingHom (ZMod Q)) B
    _ = ((1 : ℤ) : ZMod Q) := by rw [RingHom.mapMatrix_apply, hmap, Matrix.det_one, Int.cast_one]

private lemma ne_zero_and_not_dvd_of_modEq_one {Q : ℕ} (hQ : 2 ≤ Q) {Δ : ℤ}
    (hmod : Δ ≡ 1 [ZMOD (Q : ℤ)]) :
    Δ ≠ 0 ∧ ∀ {p : ℕ}, Nat.Prime p → (p : ℤ) ∣ Δ → ¬ (p : ℤ) ∣ (Q : ℤ) := by
  have hdvd_sub : (Q : ℤ) ∣ Δ - 1 := hmod.symm.dvd
  refine ⟨fun h0 ↦ ?_, fun {p} hp hpΔ hpQ ↦ ?_⟩
  · rw [h0, zero_sub, dvd_neg] at hdvd_sub
    have := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hdvd_sub); omega
  · have hp1 : (p : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) = Δ - (Δ - 1) by ring]; exact dvd_sub hpΔ (dvd_trans hpQ hdvd_sub)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)

private lemma exists_not_dvd_minor_of_minorGcd_eq_one {r' : ℕ}
    {M' : Matrix (Fin r') (Fin (r' + 1)) ℤ} (hM' : M'.minorGcd = 1) {p : ℕ} (hp : Nat.Prime p) :
    ∃ j : Fin (r' + 1), ¬ (p : ℤ) ∣ (M'.submatrix id j.succAboveEmb).det := by
  by_contra hall; push Not at hall
  have hdvd : (p : ℤ) ∣ M'.minorGcd := Matrix.dvd_minorGcd_iff.mpr fun e ↦ by
    have hcard_lt : (Finset.univ.image e).card < (Finset.univ : Finset (Fin (r' + 1))).card := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]; omega
    obtain ⟨j, _, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hne : ∀ i : Fin r', e i ≠ j :=
      fun i heq ↦ hj_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    let f : Fin r' → Fin r' := fun i ↦ Classical.choose (Fin.exists_succAbove_eq (hne i))
    have hf_eq : ∀ i : Fin r', j.succAbove (f i) = e i := fun i ↦
      Classical.choose_spec (Fin.exists_succAbove_eq (hne i))
    let σ : Equiv.Perm (Fin r') := Equiv.ofBijective f (Finite.injective_iff_bijective.mp
      fun i₁ i₂ h ↦ e.injective (by rw [← hf_eq i₁, ← hf_eq i₂, h]))
    rw [show M'.submatrix id e = (M'.submatrix id j.succAboveEmb).submatrix id σ by
      ext i s; simp only [Matrix.submatrix_apply, id_eq, Fin.succAboveEmb_apply, σ,
        Equiv.ofBijective_apply, hf_eq],
      ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simp only [hs, Units.val_one, Int.cast_one, one_mul]; exact hall j
    · simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact (hall j).neg_right
  rw [hM'] at hdvd; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)

private def mkExt {r' : ℕ} (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ) (u : Fin (r' + 1) → ℤ)
    (v : Fin r' → ℤ) (t : ℤ) : Matrix (Fin (r' + 1)) (Fin (r' + 2)) ℤ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases t u j)
    (fun i' ↦ Fin.lastCases (v i') (T' i') j) i

private lemma mkExt_inj {r' : ℕ} : Function.Injective
    (fun q : Matrix (Fin r') (Fin (r' + 1)) ℤ × (Fin (r' + 1) → ℤ) × (Fin r' → ℤ) × ℤ ↦
      mkExt q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  rintro ⟨T₁, u₁, v₁, t₁⟩ ⟨T₂, u₂, v₂, t₂⟩ h
  have ht : t₁ = t₂ := by
    simpa only [mkExt, Matrix.of_apply, Fin.lastCases_last] using
      congr_fun (congr_fun h (Fin.last r')) (Fin.last (r' + 1))
  have hu : u₁ = u₂ := funext fun j ↦ by
    simpa only [mkExt, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc] using
      congr_fun (congr_fun h (Fin.last r')) j.castSucc
  have hv : v₁ = v₂ := funext fun i' ↦ by
    simpa only [mkExt, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last] using
      congr_fun (congr_fun h i'.castSucc) (Fin.last (r' + 1))
  have hT : T₁ = T₂ := by
    ext i' j; simpa only [mkExt, Matrix.of_apply, Fin.lastCases_castSucc] using
      congr_fun (congr_fun h i'.castSucc) j.castSucc
  simp only [hT, hu, hv, ht]

private def uLo (k r' L : ℕ) (j : Fin (r' + 1)) : ℤ :=
  if j = Fin.last r' then 4 * (k : ℤ) * L + 1 else 1

private def uHi (k r' L : ℕ) (j : Fin (r' + 1)) : ℤ :=
  if j = Fin.last r' then 5 * (k : ℤ) * L else L

private def extBox (k r' L : ℕ) : Finset ((Fin (r' + 1) → ℤ) × (Fin r' → ℤ) × ℤ) :=
  (Fintype.piFinset fun j ↦ Finset.Icc (uLo k r' L j) (uHi k r' L j)) ×ˢ
    (Fintype.piFinset fun _ : Fin r' ↦ Finset.Icc (1 : ℤ) L) ×ˢ Finset.Icc (1 : ℤ) L

private lemma mkExt_mem_shellBox {k r' L : ℕ} {T' : Matrix (Fin r') (Fin (r' + 1)) ℤ}
    (hT' : T' ∈ shellBox k r' (r' + 1) L) {q : (Fin (r' + 1) → ℤ) × (Fin r' → ℤ) × ℤ}
    (hq : q ∈ extBox k r' L) : mkExt T' q.1 q.2.1 q.2.2 ∈ shellBox k (r' + 1) (r' + 2) L := by
  rcases q with ⟨u, v, t⟩; rw [mem_shellBox_iff] at hT' ⊢
  rcases Finset.mem_product.mp hq with ⟨hu, hvt⟩; rcases Finset.mem_product.mp hvt with ⟨hv, ht⟩
  intro i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · have hne : (Fin.last r' : ℕ) ≠ (Fin.last (r' + 1) : ℕ) := by simp only [Fin.val_last]; omega
    simp only [mkExt, Matrix.of_apply, Fin.lastCases_last, hne, ite_false]; exact ht
  · simp only [mkExt, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
    have huj := Fintype.mem_piFinset.mp hu j'; dsimp only [uLo, uHi] at huj
    by_cases hj : j' = Fin.last r'
    · subst hj; simp only [Fin.val_last, Fin.val_castSucc, ite_true] at huj ⊢; exact huj
    · have hne : (Fin.last r' : ℕ) ≠ (j'.castSucc : ℕ) := fun heq ↦ hj (Fin.ext heq.symm)
      simp only [hj, hne, ite_false] at huj ⊢; exact huj
  · have hne : (i'.castSucc : ℕ) ≠ (Fin.last (r' + 1) : ℕ) := by
      simp only [Fin.val_castSucc, Fin.val_last]; omega
    simp only [mkExt, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, hne, ite_false]
    exact Fintype.mem_piFinset.mp hv i'
  · simp only [mkExt, Matrix.of_apply, Fin.lastCases_castSucc, Fin.val_castSucc]; exact hT' i' j'

private lemma rectDiagonal_ones_castSucc {r c : ℕ} (i : Fin r) (j : Fin c) :
    Matrix.rectDiagonal (r + 1) (c + 1) (fun _ : Fin (r + 1) ↦ (1 : ℤ)) i.castSucc j.castSucc =
      Matrix.rectDiagonal r c (fun _ : Fin r ↦ (1 : ℤ)) i j := by
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [Matrix.rectDiagonal_apply_same (r + 1) (c + 1) _ i.castSucc j.castSucc hij i.castSucc.isLt,
      Matrix.rectDiagonal_apply_same r c _ i j hij i.isLt]
  · rw [Matrix.rectDiagonal_apply_ne (r + 1) (c + 1) _ hij, Matrix.rectDiagonal_apply_ne r c _ hij]

private def leadBlock {r' : ℕ} (Q : ℕ) (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ)
    (u : Fin (r' + 1) → ℤ) : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℤ :=
  (shiftMat (r' + 1) (r' + 2) Q (mkExt T' u 0 1)).submatrix id Fin.castSuccEmb

private lemma shiftMat_mkExt_castSucc {r' : ℕ} (Q : ℕ) (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ)
    (u : Fin (r' + 1) → ℤ) (v : Fin r' → ℤ) (t : ℤ) :
    (shiftMat (r' + 1) (r' + 2) Q (mkExt T' u v t)).submatrix id Fin.castSuccEmb =
      leadBlock Q T' u := by
  ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
    simp only [leadBlock, Matrix.submatrix_apply, id_eq, Fin.castSuccEmb_apply, shiftMat,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mkExt, Matrix.of_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc]

private lemma det_leadBlock_modEq_one {r' Q : ℕ} (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ)
    (u : Fin (r' + 1) → ℤ) : (leadBlock Q T' u).det ≡ 1 [ZMOD (Q : ℤ)] := by
  rw [show leadBlock Q T' u = (shiftMat (r' + 1) (r' + 2) Q (mkExt T' u 0 1)).submatrix id
    (Fin.castLE (Nat.le_succ (r' + 1))) by ext i j; rfl]
  exact det_leading_modEq_one (Nat.le_succ (r' + 1)) (mkExt T' u 0 1)

private lemma det_leadBlock_linear {r' : ℕ} (Q : ℕ) (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ)
    (j₀ : Fin (r' + 1)) : ∃ R : (Fin (r' + 1) → ℤ) → ℤ,
      (∀ (u : Fin (r' + 1) → ℤ) (x : ℤ), R (Function.update u j₀ x) = R u) ∧
      ∀ u : Fin (r' + 1) → ℤ, (leadBlock Q T' u).det =
        ((-1 : ℤ) ^ (r' + (j₀ : ℕ)) * (Q : ℤ) *
          ((shiftMat r' (r' + 1) Q T').submatrix id j₀.succAboveEmb).det) * u j₀ + R u := by
  let c : Fin (r' + 1) → ℤ := fun j ↦ ((shiftMat r' (r' + 1) Q T').submatrix id j.succAboveEmb).det
  let diagInd : Fin (r' + 1) → ℤ := fun j ↦
    Matrix.rectDiagonal (r' + 1) (r' + 2) (fun _ : Fin (r' + 1) ↦ (1 : ℤ)) (Fin.last r') j.castSucc
  let R : (Fin (r' + 1) → ℤ) → ℤ := fun u ↦ (-1 : ℤ) ^ (r' + (j₀ : ℕ)) * diagInd j₀ * c j₀ +
    ∑ j ∈ Finset.univ.erase j₀, (-1 : ℤ) ^ (r' + (j : ℕ)) * (diagInd j + (Q : ℤ) * u j) * c j
  refine ⟨R, fun u x ↦ ?_, fun u ↦ ?_⟩
  · dsimp only [R]; congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [Matrix.det_succ_row (leadBlock Q T' u) (Fin.last r')]
    have hterm : ∀ j : Fin (r' + 1),
        (-1 : ℤ) ^ ((Fin.last r' : ℕ) + (j : ℕ)) * leadBlock Q T' u (Fin.last r') j *
          ((leadBlock Q T' u).submatrix (Fin.last r').succAbove j.succAbove).det =
        (-1 : ℤ) ^ (r' + (j : ℕ)) * (diagInd j + (Q : ℤ) * u j) * c j := fun j ↦ by
      rw [show (leadBlock Q T' u).submatrix (Fin.last r').succAbove j.succAbove =
        (shiftMat r' (r' + 1) Q T').submatrix id j.succAboveEmb by
          ext i' s; simp only [leadBlock, Matrix.submatrix_apply, Fin.succAbove_last_apply, id_eq,
            Fin.succAboveEmb_apply, Fin.castSuccEmb_apply, shiftMat, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, mkExt, Matrix.of_apply, Fin.lastCases_castSucc,
            rectDiagonal_ones_castSucc], Fin.val_last]
      simp only [leadBlock, Matrix.submatrix_apply, id_eq, Fin.castSuccEmb_apply, shiftMat,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mkExt, Matrix.of_apply,
        Fin.lastCases_last, Fin.lastCases_castSucc, diagInd, c]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    dsimp only [R]; ring

private lemma castSucc_succAbove_last {r' : ℕ} (j : Fin (r' + 1)) :
    (Fin.castSucc j).succAbove (Fin.last r') = Fin.last (r' + 1) := by
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  split_ifs with h
  · omega
  · rfl

private lemma castSucc_succAbove_castSucc {r' : ℕ} (j : Fin (r' + 1)) (s : Fin r') :
    (Fin.castSucc j).succAbove s.castSucc = (j.succAbove s).castSucc := by
  ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl

private lemma det_dropCol_linear {r' : ℕ} (Q : ℕ) (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ)
    (j₀ : Fin (r' + 1)) (u : Fin (r' + 1) → ℤ) (v : Fin r' → ℤ) :
    ∃ R : ℤ, ∀ t : ℤ,
      ((shiftMat (r' + 1) (r' + 2) Q (mkExt T' u v t)).submatrix id
        (Fin.castSucc j₀).succAboveEmb).det =
      ((Q : ℤ) * ((shiftMat r' (r' + 1) Q T').submatrix id j₀.succAboveEmb).det) * t + R := by
  let R : ℤ := ∑ i' : Fin r', (-1 : ℤ) ^ ((i' : ℕ) + r') * ((Q : ℤ) * v i') *
    ((leadBlock Q T' u).submatrix i'.castSucc.succAbove j₀.succAbove).det
  refine ⟨R, fun t ↦ ?_⟩
  let M := shiftMat (r' + 1) (r' + 2) Q (mkExt T' u v t)
  let C := M.submatrix id (Fin.castSucc j₀).succAboveEmb
  change C.det = _; rw [Matrix.det_succ_column C (Fin.last r'), Fin.sum_univ_castSucc]
  have hsum_eq : (∑ i' : Fin r',
      (-1 : ℤ) ^ ((i'.castSucc : ℕ) + (Fin.last r' : ℕ)) * C i'.castSucc (Fin.last r') *
        (C.submatrix i'.castSucc.succAbove (Fin.last r').succAbove).det) = R := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have hne : (i'.castSucc : ℕ) ≠ (Fin.last (r' + 1) : ℕ) := by
      simp only [Fin.val_castSucc, Fin.val_last]; omega
    have hentry : C i'.castSucc (Fin.last r') = (Q : ℤ) * v i' := by
      simp only [C, M, Matrix.submatrix_apply, id_eq, Fin.succAboveEmb_apply,
        castSucc_succAbove_last, shiftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.rectDiagonal_apply_ne (r' + 1) (r' + 2) _ hne, zero_add, mkExt, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last]
    have hsub : C.submatrix i'.castSucc.succAbove (Fin.last r').succAbove =
        (leadBlock Q T' u).submatrix i'.castSucc.succAbove j₀.succAbove := by
      ext a s
      simpa only [C, Matrix.submatrix_apply, id_eq, Fin.succAboveEmb_apply,
        Fin.succAbove_last_apply, castSucc_succAbove_castSucc, Fin.castSuccEmb_apply] using
        congr_fun (congr_fun (shiftMat_mkExt_castSucc Q T' u v t) (i'.castSucc.succAbove a))
          (j₀.succAbove s)
    rw [hentry, hsub, Fin.val_castSucc, Fin.val_last]
  have hlast_eq : (-1 : ℤ) ^ ((Fin.last r' : ℕ) + (Fin.last r' : ℕ)) *
      C (Fin.last r') (Fin.last r') *
      (C.submatrix (Fin.last r').succAbove (Fin.last r').succAbove).det =
      ((Q : ℤ) * ((shiftMat r' (r' + 1) Q T').submatrix id j₀.succAboveEmb).det) * t := by
    have hsign : (-1 : ℤ) ^ ((Fin.last r' : ℕ) + (Fin.last r' : ℕ)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]; norm_num
    have hne : (Fin.last r' : ℕ) ≠ (Fin.last (r' + 1) : ℕ) := by simp only [Fin.val_last]; omega
    have hentry : C (Fin.last r') (Fin.last r') = (Q : ℤ) * t := by
      simp only [C, M, Matrix.submatrix_apply, id_eq, Fin.succAboveEmb_apply,
        castSucc_succAbove_last, shiftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.rectDiagonal_apply_ne (r' + 1) (r' + 2) _ hne, zero_add, mkExt, Matrix.of_apply,
        Fin.lastCases_last]
    have hsub : C.submatrix (Fin.last r').succAbove (Fin.last r').succAbove =
        (shiftMat r' (r' + 1) Q T').submatrix id j₀.succAboveEmb := by
      ext i' s
      simp only [C, M, Matrix.submatrix_apply, id_eq, Fin.succAboveEmb_apply,
        Fin.succAbove_last_apply, castSucc_succAbove_castSucc, shiftMat, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, mkExt, Matrix.of_apply, Fin.lastCases_castSucc,
        rectDiagonal_ones_castSucc]
    rw [hsign, one_mul, hentry, hsub]; ring
  rw [hsum_eq, hlast_eq]; ring

private lemma card_uBox_eq (k r' L : ℕ) :
    (Fintype.piFinset fun j : Fin (r' + 1) ↦
      Finset.Icc (uLo k r' L j) (uHi k r' L j)).card = k * L ^ (r' + 1) := by
  have hdiag : (Finset.Icc (4 * (k : ℤ) * L + 1) (5 * (k : ℤ) * L)).card = k * L := by
    rw [Int.card_Icc, show 5 * (k : ℤ) * L + 1 - (4 * (k : ℤ) * L + 1) = ((k * L : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  have hoff : (Finset.Icc (1 : ℤ) L).card = L := by rw [Int.card_Icc]; omega
  rw [Fintype.card_piFinset, Fin.prod_univ_castSucc]
  have hcongr : ∀ i : Fin r',
      (Finset.Icc (uLo k r' L i.castSucc) (uHi k r' L i.castSucc)).card = L := fun i ↦ by
    dsimp only [uLo, uHi]
    rw [ite_eq_right (Fin.castSucc_ne_last i), ite_eq_right (Fin.castSucc_ne_last i), hoff]
  rw [Finset.prod_congr rfl fun i _ ↦ hcongr i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  dsimp only [uLo, uHi]; rw [ite_eq_left rfl, ite_eq_left rfl, hdiag]; ring

private lemma card_extBox_eq (k r' L : ℕ) : (extBox k r' L).card = k * L ^ (2 * (r' + 1)) := by
  have hoff : (Finset.Icc (1 : ℤ) L).card = L := by rw [Int.card_Icc]; omega
  rw [extBox, Finset.card_product, Finset.card_product, card_uBox_eq, card_pi_fin_Icc_one, hoff,
    show k * L ^ (r' + 1) * (L ^ r' * L) = k * (L ^ (r' + 1) * L ^ r' * L ^ 1) by ring,
    ← pow_add, ← pow_add]; congr 2; omega

private noncomputable def smallBadSet (k r' L p : ℕ) (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ)
    (j₀ : Fin (r' + 1)) : Finset ((Fin (r' + 1) → ℤ) × (Fin r' → ℤ) × ℤ) := by
  classical
  exact (extBox k r' L).filter fun q ↦ (p : ℤ) ∣ (leadBlock (16 * k).factorial T' q.1).det ∧
    (p : ℤ) ∣ ((shiftMat (r' + 1) (r' + 2) (16 * k).factorial
      (mkExt T' q.1 q.2.1 q.2.2)).submatrix id (Fin.castSucc j₀).succAboveEmb).det

private noncomputable def largeBadUVSet {r' : ℕ} (L Q : ℕ)
    (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ) (jp : (p : ℕ) → Nat.Prime p → Fin (r' + 1))
    (u : Fin (r' + 1) → ℤ) (v : Fin r' → ℤ) : Finset ℤ := by
  classical
  exact ((leadBlock Q T' u).det.natAbs.primeFactors.filter fun p ↦ L < p).biUnion fun p ↦
    if hp : Nat.Prime p then (Finset.Icc (1 : ℤ) L).filter fun t ↦
      (p : ℤ) ∣ ((shiftMat (r' + 1) (r' + 2) Q
        (mkExt T' u v t)).submatrix id (Fin.castSucc (jp p hp)).succAboveEmb).det else ∅

private lemma card_smallBadP_le {k r' L p : ℕ} (hk : 1 ≤ k) (hL1 : 1 ≤ L) (hp : Nat.Prime p)
    (hm_lt_p : 16 * k < p) (hp_le_L : p ≤ L) (T' : Matrix (Fin r') (Fin (r' + 1)) ℤ)
    (j₀ : Fin (r' + 1))
    (hj₀ : ¬ (p : ℤ) ∣ ((shiftMat r' (r' + 1) (16 * k).factorial T').submatrix id
      j₀.succAboveEmb).det) :
    ((smallBadSet k r' L p T' j₀).card : ℝ) ≤
      (4 / (p : ℝ) ^ 2) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) := by
  classical
  let Q : ℕ := (16 * k).factorial
  let c₀ : ℤ := ((shiftMat r' (r' + 1) Q T').submatrix id j₀.succAboveEmb).det
  have hp_not_Q : ¬ (p : ℤ) ∣ (Q : ℤ) := by rw [Int.natCast_dvd_natCast, hp.dvd_factorial]; omega
  have ha_Δ : ¬ (p : ℤ) ∣ (-1 : ℤ) ^ (r' + (j₀ : ℕ)) * (Q : ℤ) * c₀ := fun hd ↦ by
    rcases int_prime_dvd_mul hp hd with h1 | h2
    · rcases int_prime_dvd_mul hp h1 with hsign | hQ_dvd
      · rcases neg_one_pow_eq_or ℤ (r' + (j₀ : ℕ)) with hs | hs
        · rw [hs] at hsign; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hsign)
        · rw [hs, dvd_neg] at hsign; exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hsign)
      · exact hp_not_Q hQ_dvd
    · exact hj₀ h2
  have ha_D : ¬ (p : ℤ) ∣ (Q : ℤ) * c₀ := fun hd ↦ (int_prime_dvd_mul hp hd).elim hp_not_Q hj₀
  obtain ⟨RΔ, hRΔ_upd, hRΔ_eq⟩ := det_leadBlock_linear Q T' j₀
  let uBox := Fintype.piFinset fun j ↦ Finset.Icc (uLo k r' L j) (uHi k r' L j)
  let vBox := Fintype.piFinset fun _ : Fin r' ↦ Finset.Icc (1 : ℤ) L
  let uBad := uBox.filter fun u ↦ (p : ℤ) ∣ ((-1 : ℤ) ^ (r' + (j₀ : ℕ)) * (Q : ℤ) * c₀) * u j₀ +
    RΔ u
  have hlo_le : uLo k r' L j₀ ≤ uHi k r' L j₀ := by
    dsimp only [uLo, uHi]; split_ifs
    · have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have hLZ : (1 : ℤ) ≤ L := by exact_mod_cast hL1
      nlinarith
    · exact_mod_cast hL1
  have hp_card : p ≤ (Finset.Icc (uLo k r' L j₀) (uHi k r' L j₀)).card := by
    dsimp only [uLo, uHi]; split_ifs
    · rw [Int.card_Icc, show 5 * (k : ℤ) * L + 1 - (4 * (k : ℤ) * L + 1) = ((k * L : ℕ) : ℤ) by
        push_cast; ring, Int.toNat_natCast]; exact hp_le_L.trans (Nat.le_mul_of_pos_left L hk)
    · rw [Int.card_Icc, show (L : ℤ) + 1 - 1 = (L : ℤ) by ring, Int.toNat_natCast]; exact hp_le_L
  have huBad_le : (uBad.card : ℝ) ≤ (2 / (p : ℝ)) * (uBox.card : ℝ) :=
    card_piFinset_filter_coord_le (uLo k r' L) (uHi k r' L) j₀ hp hlo_le hp_card ha_Δ RΔ hRΔ_upd
  let tBad : ((Fin (r' + 1) → ℤ) × (Fin r' → ℤ)) → Finset ℤ := fun uv ↦
    (Finset.Icc (1 : ℤ) L).filter fun t ↦
      (p : ℤ) ∣ ((shiftMat (r' + 1) (r' + 2) Q (mkExt T' uv.1 uv.2 t)).submatrix id
        (Fin.castSucc j₀).succAboveEmb).det
  have htBad_le : ∀ uv, ((tBad uv).card : ℝ) ≤ 2 * (L : ℝ) / (p : ℝ) := fun uv ↦ by
    obtain ⟨RD, hRD⟩ := det_dropCol_linear Q T' j₀ uv.1 uv.2
    rw [show tBad uv = (Finset.Icc (1 : ℤ) L).filter fun t ↦ (p : ℤ) ∣ ((Q : ℤ) * c₀) * t + RD from
      Finset.filter_congr fun t _ ↦ by rw [hRD t]]
    exact (Nat.cast_le.mpr (card_filter_dvd_linear_le hp hL1 ((Q : ℤ) * c₀) RD 1 L
      (by ring) ha_D)).trans (nat_div_add_one_le_two_mul_div hp hp_le_L)
  have hsubP : smallBadSet k r' L p T' j₀ ⊆ (uBad ×ˢ vBox).biUnion fun uv ↦
      (tBad uv).image fun t ↦ (uv.1, uv.2, t) := fun q hq ↦ by
    simp only [smallBadSet, Finset.mem_filter] at hq
    rcases Finset.mem_product.mp hq.1 with ⟨hu, hvt⟩; rcases Finset.mem_product.mp hvt with ⟨hv, ht⟩
    exact Finset.mem_biUnion.mpr ⟨(q.1, q.2.1),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hu, hRΔ_eq q.1 ▸ hq.2.1⟩, hv⟩,
      Finset.mem_image.mpr ⟨q.2.2, Finset.mem_filter.mpr ⟨ht, hq.2.2⟩,
        Prod.ext rfl (Prod.ext rfl rfl)⟩⟩
  have hcardP_nat : (smallBadSet k r' L p T' j₀).card ≤ ∑ uv ∈ uBad ×ˢ vBox, (tBad uv).card :=
    ((Finset.card_le_card hsubP).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  calc ((smallBadSet k r' L p T' j₀).card : ℝ)
      ≤ ∑ uv ∈ uBad ×ˢ vBox, ((tBad uv).card : ℝ) := by exact_mod_cast hcardP_nat
    _ ≤ ∑ _uv ∈ uBad ×ˢ vBox, (2 * (L : ℝ) / (p : ℝ)) := Finset.sum_le_sum fun uv _ ↦ htBad_le uv
    _ = ((uBad.card : ℝ) * (vBox.card : ℝ)) * (2 * (L : ℝ) / (p : ℝ)) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
    _ ≤ ((2 / (p : ℝ)) * (uBox.card : ℝ) * (vBox.card : ℝ)) * (2 * (L : ℝ) / (p : ℝ)) := by gcongr
    _ = (4 / (p : ℝ) ^ 2) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) := by
        rw [show uBox.card = k * L ^ (r' + 1) from card_uBox_eq k r' L,
          show vBox.card = L ^ r' from card_pi_fin_Icc_one r' L]; push_cast
        have hexp : (L : ℝ) ^ (r' + 1) * (L : ℝ) ^ r' * (L : ℝ) = (L : ℝ) ^ (2 * (r' + 1)) := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        rw [show (2 / (p : ℝ) * ((k : ℝ) * (L : ℝ) ^ (r' + 1)) * (L : ℝ) ^ r') *
            (2 * (L : ℝ) / (p : ℝ)) =
          (4 / (p : ℝ) ^ 2) * ((k : ℝ) * ((L : ℝ) ^ (r' +
            1) * (L : ℝ) ^ r' * (L : ℝ))) by ring, hexp]

private lemma card_largeBadUV_le {k r' L : ℕ} (hk : 1 ≤ k) (hr' : r' + 1 ≤ k) (hL1 : 1 ≤ L)
    (hfac_lt_L : k.factorial * (5 * k * (16 * k).factorial + 1) ^ k < L)
    {T' : Matrix (Fin r') (Fin (r' + 1)) ℤ} (hT'_box : T' ∈ shellBox k r' (r' + 1) L)
    (jp : (p : ℕ) → Nat.Prime p → Fin (r' + 1))
    (hjp : ∀ (p : ℕ) (hp : Nat.Prime p),
      ¬ (p : ℤ) ∣ ((shiftMat r' (r' +
        1) (16 * k).factorial T').submatrix id (jp p hp).succAboveEmb).det)
    {u : Fin (r' + 1) → ℤ} {v : Fin r' → ℤ}
    (hu : u ∈ Fintype.piFinset fun j ↦ Finset.Icc (uLo k r' L j) (uHi k r' L j))
    (hv : v ∈ Fintype.piFinset fun _ : Fin r' ↦ Finset.Icc (1 : ℤ) L) :
    (largeBadUVSet L (16 * k).factorial T' jp u v).card ≤ k := by
  classical
  let Q : ℕ := (16 * k).factorial
  have hQ2 : 2 ≤ Q := le_trans (by omega : 2 ≤ 16 * k) (Nat.self_le_factorial (16 * k))
  have hΔ_props := ne_zero_and_not_dvd_of_modEq_one hQ2 (det_leadBlock_modEq_one T' u)
  have h1_tBox : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) L :=
    Finset.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hL1⟩
  have hmk_mem : mkExt T' u v 1 ∈ shellBox k (r' + 1) (r' + 2) L :=
    mkExt_mem_shellBox (q :=
      (u, v, 1)) hT'_box (Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, h1_tBox⟩⟩)
  have hentry_le : ∀ a b : Fin (r' + 1), |leadBlock Q T' u a b| ≤ (5 * (k : ℤ) * Q + 1) * L :=
    fun a b ↦ by
    rw [← shiftMat_mkExt_castSucc Q T' u v 1]
    exact abs_shiftMat_le_of_mem_shellBox hk hL1 hmk_mem a b.castSucc
  have hnatAbs_lt : (leadBlock Q T' u).det.natAbs < L ^ (r' + 2) := by
    have hfac_le : (r' + 1).factorial * (5 * k * Q + 1) ^ (r' + 1) ≤
      k.factorial * (5 * k * Q + 1) ^ k :=
      Nat.mul_le_mul (Nat.factorial_le hr') (Nat.pow_le_pow_right (by positivity) hr')
    have hdet_ltZ : |(leadBlock Q T' u).det| < ((L ^ (r' + 2) : ℕ) : ℤ) :=
      calc |(leadBlock Q T' u).det|
          ≤ ((r' + 1).factorial : ℤ) * ((5 * (k : ℤ) * Q + 1) * L) ^ (r' + 1) :=
            det_abs_le_factorial_mul_pow (leadBlock Q T' u) hentry_le
        _ = (((r' + 1).factorial * (5 * k * Q + 1) ^ (r' + 1) : ℕ) : ℤ) * (L : ℤ) ^ (r' + 1) := by
            push_cast; rw [mul_pow, ← mul_assoc]
        _ ≤ ((k.factorial * (5 * k * Q + 1) ^ k : ℕ) : ℤ) * (L : ℤ) ^ (r' + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hfac_le) (by positivity)
        _ < (L : ℤ) * (L : ℤ) ^ (r' + 1) :=
          mul_lt_mul_of_pos_right (by exact_mod_cast hfac_lt_L) (by positivity)
        _ = ((L ^ (r' + 2) : ℕ) : ℤ) := by rw [pow_succ' L (r' + 1), Nat.cast_mul, Nat.cast_pow]
    rw [← Int.natCast_natAbs] at hdet_ltZ; exact_mod_cast hdet_ltZ
  let P_large := (leadBlock Q T' u).det.natAbs.primeFactors.filter fun p ↦ L < p
  have hp_single : ∀ p ∈ P_large, ((if hp : Nat.Prime p then (Finset.Icc (1 : ℤ) L).filter fun t ↦
      (p : ℤ) ∣ ((shiftMat (r' + 1) (r' + 2) Q
        (mkExt T' u v t)).submatrix id (Fin.castSucc (jp p hp)).succAboveEmb).det else ∅).card) ≤
          1 :=
    fun p hp_mem ↦ by
      have hp_fac := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp_mem).1
      have hp : Nat.Prime p := hp_fac.1; have hL_lt_p : L < p := (Finset.mem_filter.mp hp_mem).2
      rw [dite_eq_left hp]
      have hp_not_Q : ¬ (p : ℤ) ∣ (Q : ℤ) := hΔ_props.2 hp (Int.natCast_dvd.mpr hp_fac.2.1)
      let j₀ := jp p hp; let c₀ : ℤ :=
        ((shiftMat r' (r' + 1) Q T').submatrix id j₀.succAboveEmb).det
      have ha_D : ¬ (p : ℤ) ∣ (Q : ℤ) * c₀ :=
        fun hd ↦ (int_prime_dvd_mul hp hd).elim hp_not_Q (hjp p hp)
      obtain ⟨RD, hRD⟩ := det_dropCol_linear Q T' j₀ u v
      rw [show ((Finset.Icc (1 : ℤ) L).filter fun t ↦
          (p : ℤ) ∣ ((shiftMat (r' + 1) (r' + 2) Q (mkExt T' u v t)).submatrix id
            (Fin.castSucc j₀).succAboveEmb).det) =
          (Finset.Icc (1 : ℤ) L).filter fun t ↦ (p : ℤ) ∣ ((Q : ℤ) * c₀) * t + RD from
        Finset.filter_congr fun t _ ↦ by rw [hRD t]]
      have hbd := card_filter_dvd_linear_le hp hL1 ((Q : ℤ) * c₀) RD 1 L (by ring) ha_D
      have hdiv0 : (L - 1) / p = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega))
      omega
  rw [largeBadUVSet]; exact (Finset.card_biUnion_le.trans (Finset.sum_le_sum hp_single)).trans
    (by rw [Finset.sum_const, smul_eq_mul,
      mul_one]; exact (card_large_prime_divisors_le hΔ_props.1 hnatAbs_lt).trans hr')

private lemma card_goodExt_ge {k r' L : ℕ} (hk : 1 ≤ k) (hr' : r' + 1 ≤ k)
    (hL : 4 * k ^ 2 * k.factorial * (5 * k * (16 * k).factorial + 1) ^ k ≤ L)
    {T' : Matrix (Fin r') (Fin (r' + 1)) ℤ}
    (hT'_prim : T' ∈ primPrefix k r' (16 * k).factorial L) :
    (1 - 1 / (2 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) ≤
      (((extBox k r' L).filter fun q ↦
        (shiftMat (r' + 1) (r' + 2) (16 * k).factorial
          (mkExt T' q.1 q.2.1 q.2.2)).minorGcd = 1).card : ℝ) := by
  classical
  let m : ℕ := 16 * k; let Q : ℕ := m.factorial
  let goodExt := (extBox k r' L).filter fun q ↦
    (shiftMat (r' + 1) (r' + 2) Q (mkExt T' q.1 q.2.1 q.2.2)).minorGcd = 1
  change _ ≤ (goodExt.card : ℝ); change 4 * k ^ 2 * k.factorial * (5 * k * Q + 1) ^ k ≤ L at hL
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hQ2 : 2 ≤ Q := le_trans (by dsimp only [m]; omega : 2 ≤ m) (Nat.self_le_factorial m)
  have hfac_pos : 1 ≤ k.factorial * (5 * k * Q + 1) ^ k :=
    Nat.mul_pos (Nat.factorial_pos k) (pow_pos (by positivity) k)
  have h4k2_le_L : 4 * k ^ 2 ≤ L := by
    have h1 := Nat.mul_le_mul_left (4 * k ^ 2) hfac_pos; rw [mul_one,
      ← mul_assoc] at h1; exact h1.trans hL
  have h4_le_4k2 : 4 ≤ 4 * k ^ 2 := by have := Nat.one_le_pow 2 k hk; omega
  have hL1 : 1 ≤ L := by omega
  have hfac_lt_L : k.factorial * (5 * k * Q + 1) ^ k < L := by nlinarith
  have hT'_box : T' ∈ shellBox k r' (r' + 1) L := (Finset.mem_filter.mp hT'_prim).1
  have hj_choice : ∀ p : ℕ, Nat.Prime p →
      ∃ j : Fin (r' + 1), ¬ (p : ℤ) ∣ ((shiftMat r' (r' +
        1) Q T').submatrix id j.succAboveEmb).det :=
    fun p hp ↦ exists_not_dvd_minor_of_minorGcd_eq_one (Finset.mem_filter.mp hT'_prim).2 hp
  let jp : (p : ℕ) → Nat.Prime p → Fin (r' + 1) := fun p hp ↦ Classical.choose (hj_choice p hp)
  have hjp_spec : ∀ (p : ℕ) (hp : Nat.Prime p),
      ¬ (p : ℤ) ∣ ((shiftMat r' (r' + 1) Q T').submatrix id (jp p hp).succAboveEmb).det :=
    fun p hp ↦ Classical.choose_spec (hj_choice p hp)
  let smallPrimes : Finset ℕ := (Finset.Ioc m L).filter Nat.Prime
  let smallBadP : ℕ → Finset ((Fin (r' + 1) → ℤ) × (Fin r' → ℤ) × ℤ) := fun p ↦
    if hp : Nat.Prime p then smallBadSet k r' L p T' (jp p hp) else ∅
  let smallBad := smallPrimes.biUnion smallBadP
  let uBox := Fintype.piFinset fun j ↦ Finset.Icc (uLo k r' L j) (uHi k r' L j)
  let vBox := Fintype.piFinset fun _ : Fin r' ↦ Finset.Icc (1 : ℤ) L
  let largeBad := (uBox ×ˢ vBox).biUnion fun uv ↦
    (largeBadUVSet L Q T' jp uv.1 uv.2).image fun t ↦ (uv.1, uv.2, t)
  have hcover_bad : extBox k r' L \ (smallBad ∪ largeBad) ⊆ goodExt := fun q hq ↦ by
    rw [Finset.mem_sdiff] at hq; refine Finset.mem_filter.mpr ⟨hq.1, ?_⟩; by_contra hne1
    let M := shiftMat (r' + 1) (r' + 2) Q (mkExt T' q.1 q.2.1 q.2.2)
    have hΔ_props := ne_zero_and_not_dvd_of_modEq_one hQ2 (det_leadBlock_modEq_one T' q.1)
    have hgcd_nonneg : 0 ≤ M.minorGcd := Matrix.minorGcd_nonneg M
    have htoNat_ne1 : M.minorGcd.toNat ≠ 1 := fun h1 ↦ hne1 <| by
      have hcast := Int.toNat_of_nonneg hgcd_nonneg; rw [h1,
        Nat.cast_one] at hcast; exact hcast.symm
    obtain ⟨p, hp, hp_dvd_nat⟩ := Nat.exists_prime_and_dvd htoNat_ne1
    have hp_dvd_gcd : (p : ℤ) ∣ M.minorGcd := by
      rw [← Int.toNat_of_nonneg hgcd_nonneg]; exact Int.natCast_dvd_natCast.mpr hp_dvd_nat
    have hp_dvd_Δ : (p : ℤ) ∣ (leadBlock Q T' q.1).det := by
      rw [← shiftMat_mkExt_castSucc Q T' q.1 q.2.1 q.2.2]
      exact dvd_trans hp_dvd_gcd (Matrix.minorGcd_dvd M Fin.castSuccEmb)
    have hm_lt_p : m < p := by
      by_contra hle; push Not at hle
      exact hΔ_props.2 hp hp_dvd_Δ (Int.natCast_dvd_natCast.mpr (hp.dvd_factorial.mpr hle))
    have hp_dvd_D : (p : ℤ) ∣ (M.submatrix id (Fin.castSucc (jp p hp)).succAboveEmb).det :=
      dvd_trans hp_dvd_gcd (Matrix.minorGcd_dvd M (Fin.castSucc (jp p hp)).succAboveEmb)
    rcases le_or_gt p L with hpL | hpL
    · refine hq.2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_lt_p, hpL⟩, hp⟩, ?_⟩))
      dsimp only [smallBadP]; rw [dite_eq_left hp, smallBadSet]; exact Finset.mem_filter.mpr ⟨hq.1,
        hp_dvd_Δ, hp_dvd_D⟩
    · rcases Finset.mem_product.mp hq.1 with ⟨hu, hvt⟩; rcases Finset.mem_product.mp hvt with ⟨hv,
      ht⟩
      refine hq.2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(q.1, q.2.1),
        Finset.mem_product.mpr ⟨hu, hv⟩, Finset.mem_image.mpr ⟨q.2.2, ?_,
          Prod.ext rfl (Prod.ext rfl rfl)⟩⟩))
      rw [largeBadUVSet]; refine Finset.mem_biUnion.mpr ⟨p,
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp, Int.natCast_dvd.mp hp_dvd_Δ, Int.natAbs_ne_zero.mpr hΔ_props.1⟩, hpL⟩, ?_⟩
      rw [dite_eq_left hp]; exact Finset.mem_filter.mpr ⟨ht, hp_dvd_D⟩
  have hkR_ne : (k : ℝ) ≠ 0 := by positivity
  have hsmall_card : (smallBad.card : ℝ) ≤
      (1 / (4 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) := by
    have hsmallP : ∀ p ∈ smallPrimes,
        ((smallBadP p).card : ℝ) ≤ (4 / (p : ℝ) ^ 2) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) :=
      fun p hp_mem ↦ by
        have hp : Nat.Prime p := (Finset.mem_filter.mp hp_mem).2
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp_mem).1 with ⟨hm_lt, hp_le⟩
        dsimp only [smallBadP]; rw [dite_eq_left hp]
        exact card_smallBadP_le hk hL1 hp hm_lt hp_le T' (jp p hp) (hjp_spec p hp)
    have hsum_pr : ∑ p ∈ smallPrimes, (1 / (p : ℝ) ^ 2) ≤ 1 / (m : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)).trans (sum_inv_sq_Ioc_le hm1)
    calc (smallBad.card : ℝ)
        ≤ ∑ p ∈ smallPrimes, ((smallBadP p).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ p ∈ smallPrimes, (4 / (p : ℝ) ^ 2) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) :=
          Finset.sum_le_sum hsmallP
      _ = 4 * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) * ∑ p ∈ smallPrimes, (1 / (p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 4 * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) * (1 / (m : ℝ)) := by gcongr
      _ = (1 / (4 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) := by
          dsimp only [m]; push_cast; field_simp [hkR_ne]; ring
  have hlarge_card : (largeBad.card : ℝ) ≤
      (1 / (4 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) := by
    have hlarge_nat : largeBad.card ≤ k ^ 2 * L ^ (2 * r' + 1) :=
      calc largeBad.card ≤ ∑ uv ∈ uBox ×ˢ vBox, (largeBadUVSet L Q T' jp uv.1 uv.2).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
        _ ≤ ∑ _uv ∈ uBox ×ˢ vBox, k := Finset.sum_le_sum fun uv huv ↦
            card_largeBadUV_le hk hr' hL1 hfac_lt_L hT'_box jp hjp_spec
              (Finset.mem_product.mp huv).1 (Finset.mem_product.mp huv).2
        _ = (uBox.card * vBox.card) * k := by
            rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
        _ = k ^ 2 * L ^ (2 * r' + 1) := by
            rw [card_uBox_eq, show vBox.card = L ^ r' from card_pi_fin_Icc_one r' L,
              show k * L ^ (r' + 1) * L ^ r' * k = k ^ 2 * (L ^ (r' + 1) * L ^ r') by ring,
              ← pow_add]; congr 2; omega
    have h4k2_R : 4 * (k : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast h4k2_le_L
    calc (largeBad.card : ℝ) ≤ ((k ^ 2 * L ^ (2 * r' + 1) : ℕ) : ℝ) := by exact_mod_cast hlarge_nat
      _ = (1 / 4 : ℝ) * (4 * (k : ℝ) ^ 2) * (L : ℝ) ^ (2 * r' + 1) := by push_cast; ring
      _ ≤ (1 / 4 : ℝ) * (L : ℝ) * (L : ℝ) ^ (2 * r' + 1) := by gcongr
      _ = (1 / (4 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) := by
          rw [mul_assoc, ← pow_succ', show 2 * r' + 1 + 1 = 2 * (r' + 1) by omega]
          field_simp [hkR_ne]
  have hsdiff_nat : (extBox k r' L).card ≤ goodExt.card + smallBad.card + largeBad.card := by
    have h1 := Finset.card_sdiff_add_card_inter (extBox k r' L) (smallBad ∪ largeBad)
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := extBox k r' L)
      (s₂ := smallBad ∪ largeBad))
    have h3 := Finset.card_union_le smallBad largeBad; have h4 := Finset.card_le_card hcover_bad
    omega
  have hsdiff_R : ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) ≤
      (goodExt.card : ℝ) + (smallBad.card : ℝ) + (largeBad.card : ℝ) := by
    rw [show (k : ℝ) * (L : ℝ) ^ (2 * (r' + 1)) = ((extBox k r' L).card : ℝ) by
      rw [card_extBox_eq]; push_cast; rfl]; exact_mod_cast hsdiff_nat
  linarith [show (1 - 1 / (2 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) =
    ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) -
      ((1 / (4 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) +
        (1 / (4 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1)))) by ring]

private lemma card_primPrefix_succ_ge {k r' : ℕ} (hk : 1 ≤ k) (hr' : r' + 1 ≤ k) {L : ℕ}
    (hL : 4 * k ^ 2 * k.factorial * (5 * k * (16 * k).factorial + 1) ^ k ≤ L) :
    (1 - 1 / (2 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) *
      ((primPrefix k r' (16 * k).factorial L).card : ℝ) ≤
      ((primPrefix k (r' + 1) (16 * k).factorial L).card : ℝ) := by
  classical
  let Q : ℕ := (16 * k).factorial
  let goodExt : Matrix (Fin r') (Fin (r' + 1)) ℤ →
      Finset ((Fin (r' + 1) → ℤ) × (Fin r' → ℤ) × ℤ) := fun T' ↦
    (extBox k r' L).filter fun q ↦
      (shiftMat (r' + 1) (r' + 2) Q (mkExt T' q.1 q.2.1 q.2.2)).minorGcd = 1
  let sigmaSet :=
    (primPrefix k r' Q L).biUnion fun T' ↦ (goodExt T').image fun q ↦ mkExt T' q.1 q.2.1 q.2.2
  have hsigma_sub : sigmaSet ⊆ primPrefix k (r' + 1) Q L := fun T hT ↦ by
    rcases Finset.mem_biUnion.mp hT with ⟨T', hT', hTq⟩
    rcases Finset.mem_image.mp hTq with ⟨q, hq, rfl⟩
    exact Finset.mem_filter.mpr ⟨mkExt_mem_shellBox (Finset.mem_filter.mp hT').1
      (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  have hdisj : (primPrefix k r' Q L : Set (Matrix (Fin r') (Fin (r' + 1)) ℤ)).PairwiseDisjoint
      (fun T' ↦ (goodExt T').image fun q ↦ mkExt T' q.1 q.2.1 q.2.2) := by
    intro T₁ _ T₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro T h1 h2
    rcases Finset.mem_image.mp h1 with ⟨q₁, _, hq₁⟩; rcases Finset.mem_image.mp h2 with ⟨q₂, _, hq₂⟩
    exact hne (congr_arg Prod.fst (mkExt_inj (r' := r') (a₁ := (T₁, q₁.1, q₁.2.1, q₁.2.2))
      (a₂ := (T₂, q₂.1, q₂.2.1, q₂.2.2)) (hq₁.trans hq₂.symm)))
  have hsigma_card : sigmaSet.card = ∑ T' ∈ primPrefix k r' Q L, (goodExt T').card := by
    rw [Finset.card_biUnion hdisj]; refine Finset.sum_congr rfl fun T' _ ↦ ?_
    refine Finset.card_image_of_injective _ fun q₁ q₂ h ↦ ?_
    have heq := mkExt_inj (r' := r') (a₁ := (T', q₁.1, q₁.2.1, q₁.2.2))
      (a₂ := (T', q₂.1, q₂.2.1, q₂.2.2)) h
    exact Prod.ext (congr_arg (fun x ↦ x.2.1) heq)
      (Prod.ext (congr_arg (fun x ↦ x.2.2.1) heq) (congr_arg (fun x ↦ x.2.2.2) heq))
  calc (1 - 1 / (2 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) *
        ((primPrefix k r' Q L).card : ℝ)
      = ∑ _T' ∈ primPrefix k r' Q L,
          (1 - 1 / (2 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ T' ∈ primPrefix k r' Q L, ((goodExt T').card : ℝ) :=
        Finset.sum_le_sum fun T' hT' ↦ card_goodExt_ge hk hr' hL hT'
    _ ≤ ((primPrefix k (r' + 1) Q L).card : ℝ) := by
        rw [← Nat.cast_sum, ← hsigma_card]; exact_mod_cast Finset.card_le_card hsigma_sub

private lemma card_primPrefix_ge {k L : ℕ} (hk : 1 ≤ k)
    (hL : 4 * k ^ 2 * k.factorial * (5 * k * (16 * k).factorial + 1) ^ k ≤ L) :
    ∀ r : ℕ, r ≤ k →
      (1 - 1 / (2 * (k : ℝ))) ^ r * (k : ℝ) ^ r * (L : ℝ) ^ (r * (r + 1)) ≤
        ((primPrefix k r (16 * k).factorial L).card : ℝ)
  | 0, _ => by
    have h0_mem : (0 : Matrix (Fin 0) (Fin 1) ℤ) ∈ primPrefix k 0 (16 * k).factorial L := by
      refine Finset.mem_filter.mpr ⟨mem_shellBox_iff.mpr fun i ↦ Fin.elim0 i,
        Int.eq_one_of_dvd_one (Matrix.minorGcd_nonneg _) ?_⟩
      have hdvd := Matrix.minorGcd_dvd (shiftMat 0 1 (16 * k).factorial 0)
        (Fin.castLEEmb (Nat.zero_le 1))
      rwa [Matrix.det_isEmpty] at hdvd
    simp only [pow_zero, mul_one, zero_mul]; exact_mod_cast Finset.card_pos.mpr ⟨0, h0_mem⟩
  | r' + 1, hr' => by
    have ih := card_primPrefix_ge hk hL r' (Nat.le_of_succ_le hr')
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc (1 - 1 / (2 * (k : ℝ))) ^ (r' + 1) * (k : ℝ) ^ (r' + 1) * (L : ℝ) ^ ((r' + 1) * (r' + 2))
        = (1 - 1 / (2 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) *
            ((1 - 1 / (2 * (k : ℝ))) ^ r' * (k : ℝ) ^ r' * (L : ℝ) ^ (r' * (r' + 1))) := by
          rw [show (r' + 1) * (r' + 2) = 2 * (r' + 1) + r' * (r' + 1) by ring, pow_add, pow_succ,
            pow_succ]; ring
      _ ≤ (1 - 1 / (2 * (k : ℝ))) * ((k : ℝ) * (L : ℝ) ^ (2 * (r' + 1))) *
            ((primPrefix k r' (16 * k).factorial L).card : ℝ) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (by linarith) (by positivity))
      _ ≤ ((primPrefix k (r' + 1) (16 * k).factorial L).card : ℝ) :=
          card_primPrefix_succ_ge hk hr' hL

private def uBoxMat (r c N : ℕ) : Finset (Matrix (Fin r) (Fin c) ℤ) :=
  (Fintype.piFinset fun _ : Fin r ↦
    Fintype.piFinset fun _ : Fin c ↦ Finset.Icc (1 : ℤ) N).map Matrix.of.toEmbedding

private lemma card_uBoxMat (r c N : ℕ) : (uBoxMat r c N).card = N ^ (r * c) := by
  rw [uBoxMat, Finset.card_map, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_pi_fin_Icc_one, ← pow_mul, Nat.mul_comm c r]

/-- **Inductive cofactor sieve for primitive congruence shells.**
For `1 ≤ k < n`, `Q = (16 * k)!`, and any integer scale
`L ≥ 4 * k ^ 2 * k! * (5 * k * Q + 1) ^ k`, at least `(1 / 2) * k ^ k * L ^ (k * n)` integer
matrices `T` in the congruence shell box at scale `L` yield a shifted matrix
`V(T) = Matrix.rectDiagonal k n 1 + Q • T` whose maximal-minor greatest common divisor equals `1`.
-/
theorem card_primitive_congruent_shell_ge {n k L : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hL : 4 * k ^ 2 * k.factorial * (5 * k * (16 * k).factorial + 1) ^ k ≤ L) :
    ((1 : ℝ) / 2) * (k : ℝ) ^ k * (L : ℝ) ^ (k * n) ≤
      ((((Fintype.piFinset fun i : Fin k ↦
          Fintype.piFinset fun j : Fin n ↦
            if (i : ℕ) = (j : ℕ) then Finset.Icc (4 * (k : ℤ) * L + 1) (5 * (k : ℤ) * L)
            else Finset.Icc (1 : ℤ) L).map
        Matrix.of.toEmbedding).filter fun T ↦
          (Matrix.rectDiagonal k n (fun _ : Fin k ↦ (1 : ℤ)) +
            ((16 * k).factorial : ℤ) • T).minorGcd = 1).card : ℝ) := by
  classical
  let Q : ℕ := (16 * k).factorial; have hk1_le_n : k + 1 ≤ n := hkn
  have hpref := card_primPrefix_ge hk hL k le_rfl
  have hbernoulli : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) ^ k := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hkR_ne : (k : ℝ) ≠ 0 := by positivity
    have hdiv : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (2 * (k : ℝ)))) k
    linarith [show 1 + (k : ℝ) * -(1 / (2 * (k : ℝ))) = 1 / 2 by field_simp [hkR_ne]; ring,
      show (1 + -(1 / (2 * (k : ℝ)))) ^ k = (1 - 1 / (2 * (k : ℝ))) ^ k by ring]
  let tailBox := uBoxMat k (n - (k + 1)) L
  let glue : Matrix (Fin k) (Fin (k + 1)) ℤ × Matrix (Fin k) (Fin (n - (k + 1))) ℤ →
      Matrix (Fin k) (Fin n) ℤ := fun p ↦ Matrix.of fun i j ↦
    if hj : (j : ℕ) < k + 1 then p.1 i ⟨j, hj⟩ else p.2 i ⟨(j : ℕ) - (k + 1), by omega⟩
  have hglue_inj : Function.Injective glue := by
    rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
    have hA : A₁ = A₂ := by
      ext i j; simpa only [glue, Matrix.of_apply, Fin.val_castLE, j.isLt, dite_true] using
        congr_fun (congr_fun h i) (Fin.castLE hk1_le_n j)
    refine Prod.ext hA ?_; ext i j
    let jn : Fin n := ⟨k + 1 + (j : ℕ), by omega⟩
    have hj_ge : ¬ (jn : ℕ) < k + 1 := by dsimp only [jn]; omega
    have h0 := congr_fun (congr_fun h i) jn; simp only [glue, Matrix.of_apply, hj_ge,
      dite_false] at h0
    rwa [show (⟨(jn : ℕ) - (k + 1), by omega⟩ : Fin (n - (k + 1))) =
      j by ext; dsimp only [jn]; omega] at h0
  let targetSet := (shellBox k k n L).filter fun T ↦ (shiftMat k n Q T).minorGcd = 1
  change _ ≤ (targetSet.card : ℝ)
  have hglue_sub : (primPrefix k k Q L ×ˢ tailBox).image glue ⊆ targetSet := fun T hT ↦ by
    rcases Finset.mem_image.mp hT with ⟨⟨A, B⟩, hAB, rfl⟩
    rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
    rw [primPrefix, Finset.mem_filter, mem_shellBox_iff] at hA
    simp only [tailBox, uBoxMat, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset] at hB
    rcases hB with ⟨B', hB', rfl⟩
    refine Finset.mem_filter.mpr ⟨mem_shellBox_iff.mpr fun i j ↦ ?_,
      Int.eq_one_of_dvd_one (Matrix.minorGcd_nonneg _) ?_⟩
    · simp only [glue, Matrix.of_apply]; by_cases hj : (j : ℕ) < k + 1
      · rw [dite_eq_left hj]; exact hA.1 i ⟨j, hj⟩
      · rw [dite_eq_right hj, ite_eq_right (by omega : (i : ℕ) ≠ (j : ℕ))]
        exact hB' i ⟨(j : ℕ) - (k + 1), by omega⟩
    · rw [← hA.2, Matrix.dvd_minorGcd_iff]; intro e
      rw [show (shiftMat k (k + 1) Q A).submatrix id e =
        (shiftMat k n Q (glue (A, Matrix.of B'))).submatrix id (e.trans (Fin.castLEEmb hk1_le_n)) by
          ext i s; simp only [Matrix.submatrix_apply, id_eq, Function.Embedding.trans_apply,
            Fin.castLEEmb_apply, Fin.val_castLE, shiftMat, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, glue, Matrix.of_apply, (e s).isLt, dite_true]; rfl]
      exact Matrix.minorGcd_dvd _ (e.trans (Fin.castLEEmb hk1_le_n))
  have hnat : (primPrefix k k Q L).card * tailBox.card ≤ targetSet.card := by
    rw [← Finset.card_product, ← Finset.card_image_of_injective _ hglue_inj]
    exact Finset.card_le_card hglue_sub
  calc ((1 : ℝ) / 2) * (k : ℝ) ^ k * (L : ℝ) ^ (k * n)
      = (((1 : ℝ) / 2) * (k : ℝ) ^ k * (L : ℝ) ^ (k * (k + 1))) *
          (L : ℝ) ^ (k * (n - (k + 1))) := by
        rw [mul_assoc ((1 : ℝ) / 2 * (k : ℝ) ^ k), ← pow_add]; congr 2; rw [← mul_add]; congr 1
        omega
    _ ≤ ((1 - 1 / (2 * (k : ℝ))) ^ k * (k : ℝ) ^ k * (L : ℝ) ^ (k * (k + 1))) *
          (L : ℝ) ^ (k * (n - (k + 1))) := by gcongr
    _ ≤ ((primPrefix k k Q L).card : ℝ) * (tailBox.card : ℝ) := by
        rw [show tailBox.card = L ^ (k * (n - (k + 1))) from card_uBoxMat _ _ _]; push_cast
        exact mul_le_mul_of_nonneg_right hpref (by positivity)
    _ ≤ (targetSet.card : ℝ) := by exact_mod_cast hnat

/-! ### Lower bound for fixed-rank integer matrices -/

private def uShift (n k : ℕ) (R : Matrix (Fin n) (Fin k) ℤ) : Matrix (Fin n) (Fin k) ℤ :=
  (shiftMat k n 2 R.transpose).transpose

private lemma det_uShift_top_ne_zero {n k : ℕ} (hkn : k ≤ n) (R : Matrix (Fin n) (Fin k) ℤ) :
    ((uShift n k R).submatrix (Fin.castLE hkn) id).det ≠ 0 := by
  have htr : ((uShift n k R).submatrix (Fin.castLE hkn) id).transpose =
      (shiftMat k n 2 R.transpose).submatrix id (Fin.castLE hkn) := rfl
  rw [← Matrix.det_transpose, htr]
  exact (ne_zero_and_not_dvd_of_modEq_one (by decide : 2 ≤ 2)
    (det_leading_modEq_one hkn R.transpose)).1

private lemma abs_uShift_le {n k N : ℕ} (hN : 1 ≤ N) {R : Matrix (Fin n) (Fin k) ℤ}
    (hR : R ∈ uBoxMat n k N) (i : Fin n) (r : Fin k) : |uShift n k R i r| ≤ (3 * N : ℤ) := by
  simp only [uBoxMat, Finset.mem_map, Equiv.coe_toEmbedding, Fintype.mem_piFinset] at hR
  rcases hR with ⟨B, hB, rfl⟩; rcases Finset.mem_Icc.mp (hB i r) with ⟨hlo, hhi⟩
  have hNZ : (1 : ℤ) ≤ N := by exact_mod_cast hN
  simp only [uShift, shiftMat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, Nat.cast_ofNat]
  by_cases hri : (r : ℕ) = (i : ℕ)
  · rw [Matrix.rectDiagonal_apply_same k n _ r i hri r.isLt, abs_of_nonneg (by omega)]; omega
  · rw [Matrix.rectDiagonal_apply_ne k n _ hri, zero_add, abs_of_nonneg (by omega)]; omega

private lemma cancel_left_of_det_ne_zero {k m : ℕ} {M : Matrix (Fin k) (Fin k) ℤ}
    (hM : M.det ≠ 0) {X Y : Matrix (Fin k) (Fin m) ℤ} (h : M * X = M * Y) : X = Y := by
  have hadj : M.adjugate * (M * X) = M.adjugate * (M * Y) := congr_arg (M.adjugate * ·) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at hadj
  ext i j; exact mul_left_cancel₀ hM (congr_fun (congr_fun hadj i) j)

private lemma cancel_right_of_det_ne_zero {m k : ℕ} {M : Matrix (Fin k) (Fin k) ℤ}
    (hM : M.det ≠ 0) {X Y : Matrix (Fin m) (Fin k) ℤ} (h : X * M = Y * M) : X = Y :=
  Matrix.transpose_inj.mp <| cancel_left_of_det_ne_zero (by rwa [Matrix.det_transpose])
    (by rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, h])

private lemma sum_fin_eq_sum_castLE_rat {k n : ℕ} (hkn : k ≤ n) (f : Fin n → ℚ)
    (hf : ∀ t : Fin n, ¬ (t : ℕ) < k → f t = 0) :
    ∑ t : Fin n, f t = ∑ j : Fin k, f (Fin.castLE hkn j) :=
  Finset.sum_bij_ne_zero (fun t _ ht ↦ ⟨t, by_contra fun hge ↦ ht (hf t hge)⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ _ _ heq ↦ Fin.ext (by simpa only [Fin.ext_iff] using heq))
    (fun j _ hj ↦ ⟨Fin.castLE hkn j, Finset.mem_univ _, hj, by ext; rfl⟩) (fun _ _ _ ↦ rfl)

private lemma rank_mul_eq_of_topLeft_det_ne_zero {k n : ℕ} (hkn : k ≤ n)
    (U : Matrix (Fin n) (Fin k) ℤ) (V : Matrix (Fin k) (Fin n) ℤ)
    (hU : (U.submatrix (Fin.castLE hkn) id).det ≠ 0)
    (hV : (V.submatrix id (Fin.castLE hkn)).det ≠ 0) :
    ((U * V).map (Int.castRingHom ℚ)).rank = k := by
  let UQ : Matrix (Fin n) (Fin k) ℚ := U.map (Int.castRingHom ℚ)
  let VQ : Matrix (Fin k) (Fin n) ℚ := V.map (Int.castRingHom ℚ)
  rw [show (U * V).map (Int.castRingHom ℚ) = UQ * VQ by
    ext i j; simp only [UQ, VQ, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]]
  refine le_antisymm ((Matrix.rank_mul_le_left UQ VQ).trans (Matrix.rank_le_width UQ)) ?_
  let M₀ : Matrix (Fin k) (Fin k) ℚ := (UQ * VQ).submatrix (Fin.castLE hkn) (Fin.castLE hkn)
  have hM₀_eq : M₀ = UQ.submatrix (Fin.castLE hkn) id * VQ.submatrix id (Fin.castLE hkn) := by
    ext i j; simp only [M₀, Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
  have hdetQ : ∀ {B : Matrix (Fin k) (Fin k) ℤ}, B.det ≠ 0 → (B.map (Int.castRingHom ℚ)).det ≠ 0 :=
    fun hB ↦ by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
      exact Int.cast_ne_zero.mpr hB
  have hM₀_det : M₀.det ≠ 0 := by
    rw [hM₀_eq, Matrix.det_mul]; exact mul_ne_zero (hdetQ hU) (hdetQ hV)
  let incl : (Fin k → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x j ↦ if h : (j : ℕ) < k then x ⟨j, h⟩ else 0
      map_add' := fun x y ↦ by
        ext j; simp only [Pi.add_apply]; split_ifs <;> simp only [add_zero]
      map_smul' := fun c x ↦ by
        ext j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp only [smul_zero] }
  let proj : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun y i ↦ y (Fin.castLE hkn i), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : proj.comp ((UQ * VQ).mulVecLin.comp incl) = M₀.mulVecLin :=
    LinearMap.ext fun x ↦ funext fun i ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply, proj, incl,
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct, M₀, Matrix.submatrix_apply]
      rw [sum_fin_eq_sum_castLE_rat hkn _ fun t ht ↦ by rw [dite_eq_right ht, mul_zero]]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castLE, j.isLt, dite_true]
  have hM₀_rk : k = M₀.rank := by
    symm; simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hM₀_det
  calc k = M₀.rank := hM₀_rk
    _ = Module.finrank ℚ ((LinearMap.range ((UQ * VQ).mulVecLin.comp incl)).map proj) := by
        rw [Matrix.rank, ← hcomp, LinearMap.range_comp]
    _ ≤ Module.finrank ℚ (LinearMap.range ((UQ * VQ).mulVecLin.comp incl)) :=
        Submodule.finrank_map_le _ _
    _ ≤ Module.finrank ℚ (LinearMap.range (UQ * VQ).mulVecLin) :=
        Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

private lemma shiftMat_topLeft_shell_props {n k Q ℓ : ℕ} (hQ : 2 ≤ Q) (hkn : k ≤ n)
    {T : Matrix (Fin k) (Fin n) ℤ} (hT : T ∈ shellBox k k n ((5 * k * Q + 2) ^ ℓ)) :
    let V₀ := (shiftMat k n Q T).submatrix id (Fin.castLE hkn)
    (∀ i j : Fin k, V₀ i j ≡ (1 : Matrix (Fin k) (Fin k) ℤ) i j [ZMOD (Q : ℤ)]) ∧
    (∀ i : Fin k, (4 * k * Q * (5 * k * Q + 2) ^ ℓ : ℤ) < V₀ i i ∧
      V₀ i i ≤ (5 * k * Q * (5 * k * Q + 2) ^ ℓ + 1 : ℤ)) ∧
    (∀ i j : Fin k, i ≠ j → 0 < V₀ i j ∧ V₀ i j ≤ (Q * (5 * k * Q + 2) ^ ℓ : ℤ)) := by
  intro V₀; rw [mem_shellBox_iff] at hT; have hQ_pos : (0 : ℤ) < Q := Nat.cast_pos.mpr (by omega)
  let L : ℕ := (5 * k * Q + 2) ^ ℓ
  have hL_cast : ((L : ℕ) : ℤ) = (5 * (k : ℤ) * Q + 2) ^ ℓ := by dsimp only [L]; push_cast; rfl
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [V₀, shiftMat, Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
    have hdvd : (Q : ℤ) ∣ (Matrix.rectDiagonal k n (fun _ : Fin k ↦ (1 : ℤ)) i (Fin.castLE hkn j) +
        (Q : ℤ) * T i (Fin.castLE hkn j)) - (1 : Matrix (Fin k) (Fin k) ℤ) i j := by
      by_cases hij : i = j
      · subst hij; rw [Matrix.rectDiagonal_apply_same k n _ i (Fin.castLE hkn i) rfl i.isLt,
        Matrix.one_apply_eq]
        exact ⟨T i (Fin.castLE hkn i), by ring⟩
      · rw [Matrix.rectDiagonal_apply_ne k n _ (Fin.val_ne_of_ne hij), Matrix.one_apply_ne hij]
        exact ⟨T i (Fin.castLE hkn j), by ring⟩
    exact Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using hdvd.neg_right)
  · have hTi := hT i (Fin.castLE hkn i); simp only [Fin.val_castLE, ite_true, Finset.mem_Icc] at hTi
    simp only [V₀, shiftMat, Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.rectDiagonal_apply_same k n _ i (Fin.castLE hkn i) rfl i.isLt, ← hL_cast]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hTi.1 hQ_pos.le],
      by linarith [mul_le_mul_of_nonneg_left hTi.2 hQ_pos.le]⟩
  · have hval : (i : ℕ) ≠ (Fin.castLE hkn j : ℕ) := Fin.val_ne_of_ne hij
    have hTij := hT i (Fin.castLE hkn j); simp only [hval, ite_false, Finset.mem_Icc] at hTij
    simp only [V₀, shiftMat, Matrix.submatrix_apply, id_eq, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.rectDiagonal_apply_ne k n _ hval, zero_add, ← hL_cast]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hTij.1 hQ_pos.le],
      by linarith [mul_le_mul_of_nonneg_left hTij.2 hQ_pos.le]⟩

private lemma shell_mul_injective {n k Q ℓ₁ ℓ₂ : ℕ} (hk : 1 ≤ k) (hQ : 2 ≤ Q) (hkn : k ≤ n)
    (hℓ₁ : 1 ≤ ℓ₁) (hℓ₂ : 1 ≤ ℓ₂) {U₁ U₂ : Matrix (Fin n) (Fin k) ℤ}
    {T₁ T₂ : Matrix (Fin k) (Fin n) ℤ}
    (hU₁ : (U₁.submatrix (Fin.castLE hkn) id).det ≠
      0) (hU₂ : (U₂.submatrix (Fin.castLE hkn) id).det ≠ 0)
    (hT₁_box : T₁ ∈ shellBox k k n ((5 * k * Q + 2) ^ ℓ₁))
    (hT₂_box : T₂ ∈ shellBox k k n ((5 * k * Q + 2) ^ ℓ₂))
    (hT₁_gcd : (shiftMat k n Q T₁).minorGcd = 1) (hT₂_gcd : (shiftMat k n Q T₂).minorGcd = 1)
    (heq : U₁ * shiftMat k n Q T₁ = U₂ * shiftMat k n Q T₂) : ℓ₁ = ℓ₂ ∧ U₁ = U₂ ∧ T₁ = T₂ := by
  let V₁ := shiftMat k n Q T₁; let V₂ := shiftMat k n Q T₂
  let U₁₀ := U₁.submatrix (Fin.castLE hkn) id; let U₂₀ := U₂.submatrix (Fin.castLE hkn) id
  have htop_eq : U₁₀ * V₁ = U₂₀ * V₂ := by
    ext i j; simpa only [U₁₀, U₂₀, Matrix.submatrix_apply, Matrix.mul_apply, id_eq] using
      congr_fun (congr_fun heq (Fin.castLE hkn i)) j
  obtain ⟨S₁, hS₁⟩ := exists_mul_eq_one_of_minorGcd_eq_one hkn hT₁_gcd
  obtain ⟨S₂, hS₂⟩ := exists_mul_eq_one_of_minorGcd_eq_one hkn hT₂_gcd
  let G₁ : Matrix (Fin k) (Fin k) ℤ := V₂ * S₁; let G₂ : Matrix (Fin k) (Fin k) ℤ := V₁ * S₂
  have hU₁₀_fac : U₁₀ = U₂₀ * G₁ := by
    rw [show U₁₀ =
      (U₁₀ * V₁) * S₁ by rw [Matrix.mul_assoc, hS₁, Matrix.mul_one], htop_eq, Matrix.mul_assoc]
  have hU₂₀_fac : U₂₀ = U₁₀ * G₂ := by
    rw [show U₂₀ =
      (U₂₀ * V₂) * S₂ by rw [Matrix.mul_assoc, hS₂, Matrix.mul_one], ← htop_eq, Matrix.mul_assoc]
  have hG₂G₁ : G₂ * G₁ = 1 := cancel_left_of_det_ne_zero hU₁
    (by rw [← Matrix.mul_assoc, ← hU₂₀_fac, ← hU₁₀_fac, Matrix.mul_one])
  have hG₁G₂ : G₁ * G₂ = 1 := cancel_left_of_det_ne_zero hU₂
    (by rw [← Matrix.mul_assoc, ← hU₁₀_fac, ← hU₂₀_fac, Matrix.mul_one])
  let G : GL (Fin k) ℤ := ⟨G₁, G₂, hG₁G₂, hG₂G₁⟩
  have hGV : G₁ * V₁ = V₂ :=
    cancel_left_of_det_ne_zero hU₂ (by rw [← Matrix.mul_assoc, ← hU₁₀_fac, htop_eq])
  let V₁₀ := V₁.submatrix id (Fin.castLE hkn); let V₂₀ := V₂.submatrix id (Fin.castLE hkn)
  have hGV₀ : V₂₀ = (G : Matrix (Fin k) (Fin k) ℤ) * V₁₀ := by
    ext i j; simpa only [V₁₀, V₂₀, G, Matrix.submatrix_apply, Matrix.mul_apply, id_eq] using
      (congr_fun (congr_fun hGV i) (Fin.castLE hkn j)).symm
  have hp₁ := shiftMat_topLeft_shell_props hQ hkn hT₁_box
  have hp₂ := shiftMat_topLeft_shell_props hQ hkn hT₂_box
  obtain ⟨hℓ_eq, hG_one⟩ := shell_and_gl_rigidity_of_diag_dominant_congruent hk hQ hℓ₁ hℓ₂
    hp₁.1 hp₁.2.1 hp₁.2.2 hp₂.1 hp₂.2.1 hp₂.2.2 hGV₀
  have hV_eq : V₁ = V₂ := by
    rw [← hGV, show G₁ =
      1 by simpa only [G, Units.val_one] using congr_arg Units.val hG_one, Matrix.one_mul]
  have hT_eq : T₁ = T₂ := by
    ext i j; have h0 := congr_fun (congr_fun hV_eq i) j
    simp only [V₁, V₂, shiftMat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (by omega) : (Q : ℤ) ≠ 0) (by linarith)
  have hV₁₀_det_ne : V₁₀.det ≠ 0 :=
    (ne_zero_and_not_dvd_of_modEq_one hQ (det_leading_modEq_one hkn T₁)).1
  have hU_eq : U₁ = U₂ := cancel_right_of_det_ne_zero hV₁₀_det_ne <| by
    change U₁ * V₁ = U₂ * V₂ at heq; rw [← hV_eq] at heq; ext i j
    simpa only [V₁₀, Matrix.submatrix_apply, Matrix.mul_apply, id_eq] using
      congr_fun (congr_fun heq i) (Fin.castLE hkn j)
  exact ⟨hℓ_eq, hU_eq, hT_eq⟩

private lemma uShift_mul_mem_fixedRankIntMatrices {n k Q ℓ : ℕ} {H : ℝ} (hk : 1 ≤ k)
    (hQ : 2 ≤ Q) (hkn : k ≤ n) (hH_pos : 0 < H)
    (hN_pos : 1 ≤ ⌊H / ((3 * k * (5 * k * Q + 2) * (5 * k * Q + 2) ^ ℓ : ℕ) : ℝ)⌋₊)
    {R : Matrix (Fin n) (Fin k) ℤ} {T : Matrix (Fin k) (Fin n) ℤ}
    (hR : R ∈ uBoxMat n k ⌊H / ((3 * k * (5 * k * Q + 2) * (5 * k * Q + 2) ^ ℓ : ℕ) : ℝ)⌋₊)
    (hT : T ∈ shellBox k k n ((5 * k * Q + 2) ^ ℓ)) :
    uShift n k R * shiftMat k n Q T ∈ Matrix.fixedRankIntMatrices n k H := by
  let B₀ : ℕ := 5 * k * Q + 2; let L : ℕ := B₀ ^ ℓ
  let N_U : ℕ := ⌊H / ((3 * k * B₀ * L : ℕ) : ℝ)⌋₊
  rw [Matrix.mem_fixedRankIntMatrices_iff]
  have hL_pos : 1 ≤ L := Nat.one_le_pow ℓ B₀ (by dsimp only [B₀]; omega)
  refine ⟨fun i j ↦ ?_, rank_mul_eq_of_topLeft_det_ne_zero hkn (uShift n k R) (shiftMat k n Q T)
    (det_uShift_top_ne_zero hkn R)
    (ne_zero_and_not_dvd_of_modEq_one hQ (det_leading_modEq_one hkn T)).1⟩
  have hV_le : ∀ r : Fin k, |shiftMat k n Q T r j| ≤ ((B₀ * L : ℕ) : ℤ) := fun r ↦ by
    refine (abs_shiftMat_le_of_mem_shellBox (Q := Q) hk hL_pos hT r j).trans ?_
    dsimp only [B₀]; push_cast
    exact mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have hA_abs : |(uShift n k R * shiftMat k n Q T) i j| ≤ ((N_U * (3 * k * B₀ * L) : ℕ) : ℤ) := by
    rw [Matrix.mul_apply]
    calc |∑ r : Fin k, uShift n k R i r * shiftMat k n Q T r j|
        ≤ ∑ _r : Fin k, (3 * N_U : ℤ) * ((B₀ * L : ℕ) : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (abs_uShift_le hN_pos hR i r) (hV_le r) (abs_nonneg _) (by positivity)
      _ = ((N_U * (3 * k * B₀ * L) : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hdenom_pos : (0 : ℝ) < ((3 * k * B₀ * L : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by dsimp only [B₀]; omega)) hL_pos)
  calc (|(uShift n k R * shiftMat k n Q T) i j| : ℝ)
      ≤ ((N_U * (3 * k * B₀ * L) : ℕ) : ℝ) := by exact_mod_cast hA_abs
    _ = (N_U : ℝ) * ((3 * k * B₀ * L : ℕ) : ℝ) := by push_cast; ring
    _ ≤ (H / ((3 * k * B₀ * L : ℕ) : ℝ)) * ((3 * k * B₀ * L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hH_pos.le hdenom_pos.le)) hdenom_pos.le
    _ = H := div_mul_cancel₀ H hdenom_pos.ne'

/-- For integers `1 ≤ k < n`, the function `H ^ (k * n) * Real.log H` is bounded above by a
constant multiple of `Matrix.fixedRankIntCount n k H` as `H → ∞`. -/
theorem mul_log_isBigO_fixedRankIntCount {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (fun H : ℝ ↦ H ^ (k * n) * Real.log H) =O[Filter.atTop]
      fun H ↦ (Matrix.fixedRankIntCount n k H : ℝ) := by
  classical
  let Q : ℕ := (16 * k).factorial; let B₀ : ℕ := 5 * k * Q + 2
  have hQ2 : 2 ≤ Q := le_trans (by omega : 2 ≤ 16 * k) (Nat.self_le_factorial (16 * k))
  have hB₀_12 : 12 ≤ B₀ := by dsimp only [B₀]; nlinarith
  let thresh : ℕ := 4 * k ^ 2 * k.factorial * (5 * k * Q + 1) ^ k; let ℓ₀ : ℕ := thresh + 1
  have hℓ₀_1 : 1 ≤ ℓ₀ := Nat.succ_pos thresh
  have hthresh_le : thresh ≤ B₀ ^ ℓ₀ :=
    (Nat.le_succ thresh).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) ℓ₀))
  let shellContrib : ℝ := (k : ℝ) ^ k / (2 * (6 * (k : ℝ) * (B₀ : ℝ)) ^ (k * n))
  have hshellContrib_pos : 0 < shellContrib := by positivity
  have hlogB₀_pos : 0 < Real.log B₀ := Real.log_pos (by exact_mod_cast (by omega : 1 < B₀))
  let c₀ : ℝ := shellContrib / (2 * Real.log B₀); have hc₀_pos : 0 < c₀ := by positivity
  let cR : ℝ := ((3 * k * B₀ : ℕ) : ℝ); let aR : ℝ := ((B₀ ^ ℓ₀ : ℕ) : ℝ)
  let H₀ : ℝ := (cR * aR) ^ 2
  refine IsBigO.of_bound c₀⁻¹ ?_; filter_upwards [eventually_ge_atTop H₀] with H hH
  have hcR_ge : (12 : ℝ) ≤ cR := by dsimp only [cR]; exact_mod_cast (by nlinarith : 12 ≤ 3 * k * B₀)
  have haR_ge : (12 : ℝ) ≤ aR := by
    dsimp only [aR]; exact_mod_cast le_trans hB₀_12 (Nat.le_self_pow (by omega) B₀)
  have hH_ge_144 : 144 ≤ H := by
    have : (12 : ℝ) ≤ cR * aR := by nlinarith
    dsimp only [H₀] at hH; nlinarith
  have hH_pos : 0 < H := (by linarith); have hcR_pos : 0 < cR := by linarith
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hH_pos.le _) (Real.log_nonneg (by linarith))),
    Real.norm_of_nonneg (Nat.cast_nonneg _), le_inv_mul_iff₀ hc₀_pos]
  let X : ℕ := ⌊H / cR⌋₊
  have hB₀_ℓ₀1_le_X : B₀ ^ (ℓ₀ + 1) ≤ X := by
    apply Nat.le_floor; rw [le_div_iff₀ hcR_pos]; have hk_R : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hB₀_le_ca : (B₀ : ℝ) ≤ cR * aR := by
      have h1 : (B₀ : ℝ) * 1 ≤ (3 * (k : ℝ) * (B₀ : ℝ)) * aR :=
        mul_le_mul (by nlinarith) (by linarith) zero_le_one (by positivity)
      dsimp only [cR]; push_cast at h1 ⊢; linarith
    calc ((B₀ ^ (ℓ₀ + 1) : ℕ) : ℝ) * cR
        = (cR * aR) * (B₀ : ℝ) := by rw [pow_succ]; dsimp only [aR]; push_cast; ring
      _ ≤ (cR * aR) * (cR * aR) := mul_le_mul_of_nonneg_left hB₀_le_ca (by positivity)
      _ ≤ H := (sq _).symm.trans_le hH
  let m_max : ℕ := Nat.log B₀ X; let K : ℕ := m_max - ℓ₀ + 1
  have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos (by omega) _) hB₀_ℓ₀1_le_X
  have hℓ₀1_le_m : ℓ₀ + 1 ≤ m_max := (Nat.le_log_iff_pow_le (by omega) hX_pos.ne').mpr hB₀_ℓ₀1_le_X
  have hm_pow : B₀ ^ m_max ≤ X := Nat.pow_log_le_self B₀ hX_pos.ne'
  have hX_lt_pow : X < B₀ ^ (ℓ₀ + K) := by
    rw [show ℓ₀ + K = m_max + 1 by omega]; exact Nat.lt_pow_succ_log_self (by omega) X
  have hK_log : Real.log H / (2 * Real.log B₀) ≤ (K : ℝ) := by
    have hdiv_lt : H / cR < ((B₀ ^ (ℓ₀ + K) : ℕ) : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hX_lt_pow)
    have hH_lt_prod : H < (cR * aR) * (B₀ : ℝ) ^ K :=
      calc H < ((B₀ ^ (ℓ₀ + K) : ℕ) : ℝ) * cR := (div_lt_iff₀ hcR_pos).mp hdiv_lt
        _ = (cR * aR) * (B₀ : ℝ) ^ K := by dsimp only [aR]; rw [pow_add]; push_cast; ring
    have hH_lt_pow2K : H < (B₀ : ℝ) ^ (2 * K) := by
      have hsq1 : H ^ 2 < ((cR * aR) * (B₀ : ℝ) ^ K) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hH_pos, abs_of_pos (by positivity)]; exact hH_lt_prod)
      have hsq : H ^ 2 < H * (B₀ : ℝ) ^ (2 * K) :=
        calc H ^ 2 < H₀ * ((B₀ : ℝ) ^ K) ^ 2 := by dsimp only [H₀]; linarith
          _ ≤ H * (B₀ : ℝ) ^ (2 * K) := by
              rw [mul_comm 2 K, pow_mul]; exact mul_le_mul_of_nonneg_right hH (by positivity)
      nlinarith
    have hlog_lt : Real.log H < (2 * (K : ℝ)) * Real.log B₀ := by
      simpa only [Real.log_pow, Nat.cast_mul,
        Nat.cast_ofNat] using Real.log_lt_log hH_pos hH_lt_pow2K
    rw [div_le_iff₀ (by positivity)]; linarith
  let N_U : ℕ → ℕ := fun ℓ ↦ ⌊H / ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ)⌋₊
  let primShell : ℕ → Finset (Matrix (Fin k) (Fin n) ℤ) := fun ℓ ↦
    (shellBox k k n (B₀ ^ ℓ)).filter fun T ↦ (shiftMat k n Q T).minorGcd = 1
  let shellMatSet : ℕ → Finset (Matrix (Fin n) (Fin n) ℤ) := fun ℓ ↦
    (uBoxMat n k (N_U ℓ) ×ˢ primShell ℓ).image fun p ↦ uShift n k p.1 * shiftMat k n Q p.2
  have hshell_scale : ∀ ℓ ∈ Finset.Ico ℓ₀ (ℓ₀ + K),
      1 ≤ ℓ ∧ thresh ≤ B₀ ^ ℓ ∧ 1 ≤ N_U ℓ := fun ℓ hℓ ↦ by
    rcases Finset.mem_Ico.mp hℓ with ⟨hℓ_ge, hℓ_lt⟩
    have hpow_le_X : B₀ ^ ℓ ≤ X := (Nat.pow_le_pow_right (by omega) (by omega)).trans hm_pow
    have hscale_H : ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ) ≤ H := by
      have hmul := (le_div_iff₀ hcR_pos).mp
        ((by exact_mod_cast hpow_le_X : ((B₀ ^ ℓ : ℕ) : ℝ) ≤ X).trans
          (Nat.floor_le (div_nonneg hH_pos.le hcR_pos.le)))
      dsimp only [cR] at hmul
      exact (by push_cast; ring : ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ) = _).trans_le hmul
    have hdenom_pos : (0 : ℝ) < ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) ℓ))
    exact ⟨le_trans hℓ₀_1 hℓ_ge, hthresh_le.trans (Nat.pow_le_pow_right (by omega) hℓ_ge),
      Nat.le_floor (by rwa [Nat.cast_one, one_le_div hdenom_pos])⟩
  have hall_sub : (Finset.Ico ℓ₀ (ℓ₀ + K)).biUnion shellMatSet ⊆
      Matrix.fixedRankIntMatrices n k H := fun A hA ↦ by
    rcases Finset.mem_biUnion.mp hA with ⟨ℓ, hℓ, hAℓ⟩
    rcases Finset.mem_image.mp hAℓ with ⟨⟨R, T⟩, hRT, rfl⟩
    exact uShift_mul_mem_fixedRankIntMatrices hk hQ2 hkn.le hH_pos (hshell_scale ℓ hℓ).2.2
      (Finset.mem_product.mp hRT).1 (Finset.mem_filter.mp (Finset.mem_product.mp hRT).2).1
  have hdisj : (Finset.Ico ℓ₀ (ℓ₀ + K) : Set ℕ).PairwiseDisjoint shellMatSet := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro A hA₁ hA₂
    rcases Finset.mem_image.mp hA₁ with ⟨⟨R₁, T₁⟩, hRT₁, rfl⟩
    rcases Finset.mem_image.mp hA₂ with ⟨⟨R₂, T₂⟩, hRT₂, heq⟩
    have hT₁ := Finset.mem_filter.mp (Finset.mem_product.mp hRT₁).2
    have hT₂ := Finset.mem_filter.mp (Finset.mem_product.mp hRT₂).2
    exact hne (shell_mul_injective hk hQ2 hkn.le (hshell_scale ℓ₁ hℓ₁).1 (hshell_scale ℓ₂ hℓ₂).1
      (det_uShift_top_ne_zero hkn.le R₁) (det_uShift_top_ne_zero hkn.le R₂)
      hT₁.1 hT₂.1 hT₁.2 hT₂.2 heq.symm).1
  have hshell_card : ∀ ℓ ∈ Finset.Ico ℓ₀ (ℓ₀ + K),
      shellContrib * H ^ (k * n) ≤ ((shellMatSet ℓ).card : ℝ) := fun ℓ hℓ ↦ by
    obtain ⟨hℓ1, hthresh_ℓ, h1_NU⟩ := hshell_scale ℓ hℓ
    have hinj_ℓ : Set.InjOn (fun p : Matrix (Fin n) (Fin k) ℤ × Matrix (Fin k) (Fin n) ℤ ↦
        uShift n k p.1 * shiftMat k n Q p.2)
        ((uBoxMat n k (N_U ℓ) ×ˢ primShell ℓ : Finset _) : Set _) := by
      intro ⟨R₁, T₁⟩ h₁ ⟨R₂, T₂⟩ h₂ heq
      have hT₁ := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).2
      have hT₂ := Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).2
      obtain ⟨_, hU_eq, hT_eq⟩ := shell_mul_injective hk hQ2 hkn.le hℓ1 hℓ1
        (det_uShift_top_ne_zero hkn.le R₁) (det_uShift_top_ne_zero hkn.le R₂)
        hT₁.1 hT₂.1 hT₁.2 hT₂.2 heq
      have hR_eq : R₁ = R₂ := by
        ext i r; have h0 := congr_fun (congr_fun hU_eq i) r
        simp only [uShift, shiftMat, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Nat.cast_ofNat] at h0; omega
      exact Prod.ext hR_eq hT_eq
    have hcard_eq : (shellMatSet ℓ).card = (uBoxMat n k (N_U ℓ)).card * (primShell ℓ).card := by
      dsimp only [shellMatSet]; rw [Finset.card_image_of_injOn hinj_ℓ, Finset.card_product]
    have hU_ge : (H / (2 * ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ))) ^ (n * k) ≤
        ((uBoxMat n k (N_U ℓ)).card : ℝ) := by
      have hNU_1 : (1 : ℝ) ≤ N_U ℓ := (by exact_mod_cast h1_NU)
      have hdiv_le : H / (2 * ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ)) ≤ (N_U ℓ : ℝ) := by
        linarith [Nat.lt_floor_add_one (H / ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ)),
          show H / (2 * ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ)) =
            (H / ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ)) / 2 by ring]
      rw [card_uBoxMat, Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hdiv_le _
    have hT_ge : ((1 : ℝ) / 2) * (k : ℝ) ^ k * ((B₀ ^ ℓ : ℕ) : ℝ) ^ (k * n) ≤
        ((primShell ℓ).card : ℝ) := card_primitive_congruent_shell_ge hk hkn hthresh_ℓ
    have hB_ne : ((B₀ ^ ℓ : ℕ) : ℝ) ^ (k * n) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (pow_pos (by omega) ℓ).ne')
    rw [hcard_eq, Nat.cast_mul]
    calc shellContrib * H ^ (k * n)
        = ((k : ℝ) ^ k * ((2 : ℝ)⁻¹ * ((6 * (k : ℝ) * (B₀ : ℝ)) ^ (k * n))⁻¹) * H ^ (k * n)) *
            ((((B₀ ^ ℓ : ℕ) : ℝ) ^ (k * n))⁻¹ * ((B₀ ^ ℓ : ℕ) : ℝ) ^ (k * n)) := by
          dsimp only [shellContrib]; rw [inv_mul_cancel₀ hB_ne, mul_one, div_eq_mul_inv, mul_inv]
      _ = H ^ (k * n) / ((6 * (k : ℝ) * (B₀ : ℝ)) ^ (k * n) * ((B₀ ^ ℓ : ℕ) : ℝ) ^ (k * n)) *
            (((1 : ℝ) / 2) * (k : ℝ) ^ k * ((B₀ ^ ℓ : ℕ) : ℝ) ^ (k * n)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (H / (2 * ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ))) ^ (n * k) *
            (((1 : ℝ) / 2) * (k : ℝ) ^ k * ((B₀ ^ ℓ : ℕ) : ℝ) ^ (k * n)) := by
          rw [Nat.mul_comm n k, show 2 * ((3 * k * B₀ * B₀ ^ ℓ : ℕ) : ℝ) =
            (6 * (k : ℝ) * (B₀ : ℝ)) * ((B₀ ^ ℓ : ℕ) : ℝ) by push_cast; ring,
            div_pow, mul_pow (6 * (k : ℝ) * (B₀ : ℝ)) ((B₀ ^ ℓ : ℕ) : ℝ) (k * n)]
      _ ≤ ((uBoxMat n k (N_U ℓ)).card : ℝ) * ((primShell ℓ).card : ℝ) :=
          mul_le_mul hU_ge hT_ge (by positivity) (by positivity)
  calc c₀ * (H ^ (k * n) * Real.log H)
      = (Real.log H / (2 * Real.log B₀)) * (shellContrib * H ^ (k * n)) := by dsimp only [c₀]; ring
    _ ≤ (K : ℝ) * (shellContrib * H ^ (k * n)) :=
        mul_le_mul_of_nonneg_right hK_log (by positivity)
    _ = ∑ _ℓ ∈ Finset.Ico ℓ₀ (ℓ₀ + K), shellContrib * H ^ (k * n) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
    _ ≤ ∑ ℓ ∈ Finset.Ico ℓ₀ (ℓ₀ + K), ((shellMatSet ℓ).card : ℝ) := Finset.sum_le_sum hshell_card
    _ ≤ (Matrix.fixedRankIntCount n k H : ℝ) := by
        rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj, Matrix.fixedRankIntCount_def]
        exact_mod_cast Finset.card_le_card hall_sub

end PaperLib.Diophantine
