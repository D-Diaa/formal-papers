module

public import PaperLib.GroupTheory.Automorphism.QuasiHom.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Algebra.Order.Archimedean.Hom
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# The Eudoxus Reals as Quasi-Endomorphisms of `ℤ`

Complete Archimedean ordered field structure constructed intrinsically on `PaperLib.QuasiEnd ℤ`
(without presupposing `ℝ`), and unique ordered ring isomorphism `PaperLib.QuasiEnd ℤ ≃+*o ℝ` via
asymptotic slope.

## Main definitions

- `PaperLib.AlmostHom.ofOddNat`, `PaperLib.AlmostHom.oddRep`,
  `PaperLib.AlmostHom.IsPositiveInt`, `PaperLib.AlmostHom.posInv`,
  `PaperLib.AlmostHom.floorMul`, `PaperLib.AlmostHom.slopeLimit`
- `PaperLib.QuasiEnd.instCommRingInt`, `PaperLib.QuasiEnd.IsPositiveInt`,
  `PaperLib.QuasiEnd.instLinearOrderInt`, `PaperLib.QuasiEnd.instFieldInt`,
  `PaperLib.QuasiEnd.intFloor`, `PaperLib.QuasiEnd.arthanSup`,
  `PaperLib.QuasiEnd.instConditionallyCompleteLinearOrderInt`,
  `PaperLib.QuasiEnd.slopeOrderRingIso`

## Main results

- `PaperLib.AlmostHom.abs_zero_le`, `PaperLib.AlmostHom.abs_add_neg_le`,
  `PaperLib.AlmostHom.abs_nsmul_sub_le`, `PaperLib.AlmostHom.abs_zsmul_sub_le`,
  `PaperLib.AlmostHom.abs_cross_mul_sub_le`, `PaperLib.AlmostHom.abs_apply_le`,
  `PaperLib.AlmostHom.abs_defect_le_of_odd`
- `PaperLib.QuasiEnd.mul_comm_int`, `PaperLib.AlmostHom.isPositiveInt_iff_exists_gt_bound`,
  `PaperLib.AlmostHom.isPositiveInt_iff_infinite_pos_values`,
  `PaperLib.AlmostHom.isPositiveInt_iff_infinite_nat_pos`
- `PaperLib.QuasiEnd.trichotomy_int`, `PaperLib.QuasiEnd.instIsStrictOrderedRingInt`,
  `PaperLib.QuasiEnd.le_iff_bddAbove_sub_nat`, `PaperLib.QuasiEnd.instArchimedeanInt`,
  `PaperLib.QuasiEnd.isLUB_arthanSup`, `PaperLib.QuasiEnd.sSup_eq_mk_arthanSup`
- `PaperLib.AlmostHom.tendsto_div_slopeLimit`,
  `PaperLib.AlmostHom.abs_sub_mul_slopeLimit_le`,
  `PaperLib.AlmostHom.slopeLimit_eq_zero_iff`, `PaperLib.AlmostHom.slopeLimit_floorMul`,
  `PaperLib.QuasiEnd.unique_orderRingHom_real`, `PaperLib.QuasiEnd.unique_orderRingIso_real`

-
  (`\label{sec:gt-quasihom-eudoxus}`):
  - `\label{def:gt-quasihom-eudoxus-positive}`: `PaperLib.AlmostHom.IsPositiveInt`,
    `PaperLib.QuasiEnd.IsPositiveInt`, `PaperLib.QuasiEnd.instLinearOrderInt`
  - `\label{lem:gt-quasihom-eudoxus-trichotomy}`: `PaperLib.QuasiEnd.mul_comm_int`,
    `PaperLib.QuasiEnd.instCommRingInt`,
    `PaperLib.AlmostHom.isPositiveInt_iff_exists_gt_bound`, `PaperLib.QuasiEnd.trichotomy_int`,
    `PaperLib.QuasiEnd.instIsStrictOrderedRingInt`,
    `PaperLib.AlmostHom.not_neg_isPositiveInt_iff_forall_ge`,
    `PaperLib.AlmostHom.not_neg_isPositiveInt_iff_bddBelow_nat`
  - `\label{thm:gt-quasihom-eudoxus-complete-field}`: `PaperLib.AlmostHom.abs_zero_le`,
    `PaperLib.AlmostHom.abs_add_neg_le`, `PaperLib.AlmostHom.abs_nsmul_sub_le`,
    `PaperLib.AlmostHom.abs_zsmul_sub_le`, `PaperLib.AlmostHom.abs_cross_mul_sub_le`,
    `PaperLib.AlmostHom.abs_cross_mul_sub_le_int`, `PaperLib.AlmostHom.abs_apply_le`,
    `PaperLib.AlmostHom.abs_defect_le_of_odd`, `PaperLib.AlmostHom.ofOddNat`,
    `PaperLib.AlmostHom.oddRep`, `PaperLib.AlmostHom.floorMul`, `PaperLib.AlmostHom.posInv`,
    `PaperLib.QuasiEnd.instFieldInt`, `PaperLib.QuasiEnd.instArchimedeanInt`,
    `PaperLib.QuasiEnd.intFloor`, `PaperLib.QuasiEnd.arthanSup`,
    `PaperLib.QuasiEnd.instConditionallyCompleteLinearOrderInt`,
    `PaperLib.AlmostHom.slopeLimit`, `PaperLib.AlmostHom.tendsto_div_slopeLimit`,
    `PaperLib.AlmostHom.abs_sub_mul_slopeLimit_le`,
    `PaperLib.AlmostHom.slopeLimit_eq_zero_iff`, `PaperLib.AlmostHom.slopeLimit_floorMul`,
    `PaperLib.QuasiEnd.slopeOrderRingIso`, `PaperLib.QuasiEnd.unique_orderRingHom_real`

## References

- L. Fuchs, *Infinite Abelian Groups*, Academic Press, New York, 1970.
- S. Lang, *Algebra*, 3rd ed., Springer-Verlag, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
- N. A'Campo, *A natural construction for the real numbers*, Elemente der Mathematik, 2021,
  `doi:10.4171/em/455` (preprint `arXiv:math/0301015`, 2003).
- R. D. Arthan, *The Eudoxus real numbers*, `arXiv:math/0405454`, 2004.
-/

public section

namespace PaperLib

open scoped Pointwise

namespace AlmostHom

/-- For `f : AlmostHom ℤ ℤ` with defect bound `C`, `|f 0| ≤ C`. -/
theorem abs_zero_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) : |f 0| ≤ C := by simpa using hC 0 0

private lemma defect_bound_nonneg (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) : 0 ≤ C :=
  (abs_nonneg _).trans (abs_zero_le f hC)

/-- For `f : AlmostHom ℤ ℤ` with defect bound `C`, `|f x + f (-x)| ≤ 2 * C`. -/
theorem abs_add_neg_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) (x : ℤ) : |f x + f (-x)| ≤ 2 * C := by
  have h0 := abs_le.mp (abs_zero_le f hC); have hx := hC x (-x); rw [add_neg_cancel] at hx
  have h1 := abs_le.mp hx; exact abs_le.mpr ⟨by omega, by omega⟩

/-- For `f` with defect bound `C` and `k ≥ 1`, `|f (k * a) - k * f a| ≤ (k - 1) * C`. -/
theorem abs_nsmul_sub_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) {k : ℤ} (hk : 1 ≤ k) (a : ℤ) :
    |f (k * a) - k * f a| ≤ (k - 1) * C := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
  have hkey (m : ℕ) : |f (((m : ℤ) + 1) * a) - ((m : ℤ) + 1) * f a| ≤ (m : ℤ) * C := by
    induction m with
    | zero => simp
    | succ m ihm =>
      push_cast; rw [show (((m : ℤ) + 1 + 1) * a) = ((m : ℤ) + 1) * a + a by ring,
        show f (((m : ℤ) + 1) * a + a) - ((m : ℤ) + 1 + 1) * f a =
          (f (((m : ℤ) + 1) * a + a) - f (((m : ℤ) + 1) * a) - f a) +
            (f (((m : ℤ) + 1) * a) - ((m : ℤ) + 1) * f a) by ring]
      exact ((abs_add_le _ _).trans (add_le_add (hC _ a) ihm)).trans_eq (by ring)
  simpa [show k = (n : ℤ) + 1 by omega] using hkey n

/-- For `f` with defect bound `C`, `|f (n * a) - n * f a| ≤ (|n| + 1) * C` for all `n, a : ℤ`. -/
theorem abs_zsmul_sub_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) (n a : ℤ) :
    |f (n * a) - n * f a| ≤ (|n| + 1) * C := by
  have hC0 := defect_bound_nonneg f hC; rcases lt_trichotomy n 0 with hn | rfl | hn
  · have h1 := abs_nsmul_sub_le f hC (by omega : 1 ≤ -n) a
    have h2 := abs_add_neg_le f hC (-n * a); rw [add_comm] at h2
    rw [show f (n * a) - n * f a =
        (f (-(-n * a)) + f (-n * a)) - (f (-n * a) - -n * f a) by ring_nf, abs_of_neg hn]
    exact (abs_sub _ _).trans ((add_le_add h2 h1).trans_eq (by ring))
  · simpa using abs_zero_le f hC
  · rw [abs_of_pos hn]; exact (abs_nsmul_sub_le f hC (by omega) a).trans (by nlinarith)

/-- Cross-difference bound for `1 ≤ m, n`: `|m * f n - n * f m| ≤ (m + n - 2) * C`. -/
theorem abs_cross_mul_sub_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) {m n : ℤ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |m * f n - n * f m| ≤ (m + n - 2) * C := by
  rw [show m * f n - n * f m = (f (n * m) - n * f m) - (f (m * n) - m * f n) by
    rw [mul_comm m n]; ring]
  exact (abs_sub _ _).trans ((add_le_add (abs_nsmul_sub_le f hC hn m)
    (abs_nsmul_sub_le f hC hm n)).trans_eq (by ring))

/-- Cross-difference bound for `m, n : ℤ`: `|m * f n - n * f m| ≤ (|m| + |n| + 2) * C`. -/
theorem abs_cross_mul_sub_le_int (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) (m n : ℤ) :
    |m * f n - n * f m| ≤ (|m| + |n| + 2) * C := by
  rw [show m * f n - n * f m = (f (n * m) - n * f m) - (f (m * n) - m * f n) by
    rw [mul_comm m n]; ring]
  exact (abs_sub _ _).trans ((add_le_add (abs_zsmul_sub_le f hC n m)
    (abs_zsmul_sub_le f hC m n)).trans_eq (by ring))

/-- Linear growth bound: `|f n| ≤ |n| * (|f 1| + C) + C` for all `n : ℤ`. -/
theorem abs_apply_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) (n : ℤ) :
    |f n| ≤ |n| * (|f 1| + C) + C := by
  have h1 := abs_zsmul_sub_le f hC n 1; rw [mul_one] at h1
  rw [show f n = (f n - n * f 1) + n * f 1 by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul]; linarith)

/-- An odd map `g : ℤ → ℤ` with defect bound `C` on `ℕ × ℕ` has defect bound `C` on `ℤ × ℤ`. -/
theorem abs_defect_le_of_odd {g : ℤ → ℤ} (hodd : ∀ x : ℤ, g (-x) = -g x) {C : ℤ}
    (hC : ∀ a b : ℕ, |g (a + b) - g a - g b| ≤ C) (a b : ℤ) :
    |g (a + b) - g a - g b| ≤ C := by
  have h_nn {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |g (x + y) - g x - g y| ≤ C := by
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hx; obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le hy
    exact_mod_cast hC u v
  have h_opp {x y : ℤ} (hx : 0 ≤ x) (hy : y < 0) : |g (x + y) - g x - g y| ≤ C := by
    by_cases hsum : 0 ≤ x + y
    · rw [show g (x + y) - g x - g y = -(g (x + y + -y) - g (x + y) - g (-y)) by
        rw [hodd y, show x + y + -y = x by ring]; ring, abs_neg]; exact h_nn hsum (by omega)
    · rw [show g (x + y) - g x - g y = g (-(x + y) + x) - g (-(x + y)) - g x by
        rw [hodd (x + y), show -(x + y) + x = -y by ring, hodd y]; ring]
      exact h_nn (by omega) hx
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · exact h_nn ha hb
  · exact h_opp ha hb
  · rw [add_comm a b, sub_sub, add_comm (g a) (g b), ← sub_sub]; exact h_opp hb ha
  · rw [show g (a + b) - g a - g b = -(g (-a + -b) - g (-a) - g (-b)) by
      rw [show -a + -b = -(a + b) by ring, hodd (a + b), hodd a, hodd b]; ring, abs_neg]
    exact h_nn (by omega) (by omega)

/-- Odd extension of `g : ℕ → ℤ` (`g 0 = 0`) with bounded defect on `ℕ × ℕ` to `AlmostHom ℤ ℤ`. -/
def ofOddNat (g : ℕ → ℤ) (hg0 : g 0 = 0)
    (hC : ∃ C : ℤ, ∀ a b : ℕ, |g (a + b) - g a - g b| ≤ C) : AlmostHom ℤ ℤ :=
  let fn : ℤ → ℤ := fun z ↦ if 0 ≤ z then g z.natAbs else -g z.natAbs
  have hodd (z : ℤ) : fn (-z) = -fn z := by
    dsimp only [fn]; split_ifs with h1 h2
    · simp [show z = 0 by omega, hg0]
    · simp [Int.natAbs_neg]
    · simp [Int.natAbs_neg]
    · omega
  ofNearEndomorphism fn <| by
    obtain ⟨C, hC⟩ := hC
    refine ⟨C + 1, fun a b ↦ Int.lt_add_one_of_le (abs_defect_le_of_odd hodd (fun u v ↦ ?_) a b)⟩
    have huv : 0 ≤ (u : ℤ) + v := by positivity
    simpa [fn, huv, show ((u : ℤ) + v).natAbs = u + v by omega] using hC u v

@[simp] theorem ofOddNat_natCast (g : ℕ → ℤ) (hg0 : g 0 = 0)
    (hC : ∃ C : ℤ, ∀ a b : ℕ, |g (a + b) - g a - g b| ≤ C) (n : ℕ) :
    ofOddNat g hg0 hC n = g n := by
  change (if 0 ≤ (n : ℤ) then g (n : ℤ).natAbs else -g (n : ℤ).natAbs) = g n; simp

/-- Negation symmetry of `AlmostHom.ofOddNat`. -/
theorem ofOddNat_neg (g : ℕ → ℤ) (hg0 : g 0 = 0)
    (hC : ∃ C : ℤ, ∀ a b : ℕ, |g (a + b) - g a - g b| ≤ C) (z : ℤ) :
    ofOddNat g hg0 hC (-z) = -ofOddNat g hg0 hC z := by
  change (if 0 ≤ -z then g (-z).natAbs else -g (-z).natAbs) =
    -(if 0 ≤ z then g z.natAbs else -g z.natAbs)
  split_ifs with h1 h2
  · simp [show z = 0 by omega, hg0]
  · simp [Int.natAbs_neg]
  · simp [Int.natAbs_neg]
  · omega

/-- Canonical odd representative `oddRep f`, equal to `f n` (`n > 0`), `0`, or `-f (-n)`. -/
def oddRep (f : AlmostHom ℤ ℤ) : AlmostHom ℤ ℤ :=
  ofOddNat (fun n : ℕ ↦ if n = 0 then 0 else f n) rfl <| by
    obtain ⟨C, hC⟩ := f.exists_abs_defect_le; have hC0 := defect_bound_nonneg f hC
    refine ⟨C + 3 * C, fun a b ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
    · simp; omega
    · simp [hb]; omega
    · simp [ha]; omega
    · simp only [show a + b ≠ 0 by omega, ↓reduceIte, ha, hb, Nat.cast_add]
      exact (hC a b).trans (by omega)

@[simp] theorem oddRep_zero (f : AlmostHom ℤ ℤ) : f.oddRep 0 = 0 := by
  change (if (0 : ℤ) ≤ 0 then (if (0 : ℤ).natAbs = 0 then 0 else f (0 : ℤ).natAbs)
    else -(if (0 : ℤ).natAbs = 0 then 0 else f (0 : ℤ).natAbs)) = 0; simp

/-- On positive integers, `f.oddRep n` agrees with `f n`. -/
theorem oddRep_of_pos (f : AlmostHom ℤ ℤ) {n : ℤ} (hn : 0 < n) : f.oddRep n = f n := by
  change (if 0 ≤ n then (if n.natAbs = 0 then 0 else f n.natAbs) else _) = f n
  simp [hn.le, show n.natAbs ≠ 0 by omega, show ((n.natAbs : ℤ)) = n by omega]

/-- On negative integers, `f.oddRep n` equals `-f (-n)`. -/
theorem oddRep_of_neg (f : AlmostHom ℤ ℤ) {n : ℤ} (hn : n < 0) : f.oddRep n = -f (-n) := by
  change (if 0 ≤ n then _ else -(if n.natAbs = 0 then 0 else f n.natAbs)) = -f (-n)
  simp [hn.not_ge, show n.natAbs ≠ 0 by omega, show ((n.natAbs : ℤ)) = -n by omega]

@[simp] theorem oddRep_neg (f : AlmostHom ℤ ℤ) (n : ℤ) : f.oddRep (-n) = -f.oddRep n := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [oddRep_of_pos f (by omega), oddRep_of_neg f hn, neg_neg]
  · simp
  · rw [oddRep_of_neg f (by omega), oddRep_of_pos f hn, neg_neg]

/-- `f.oddRep` is boundedly equivalent to `f`. -/
theorem oddRep_sub_mem_almostZero (f : AlmostHom ℤ ℤ) : f.oddRep - f ∈ AlmostZero ℤ ℤ := by
  obtain ⟨C, hC⟩ := f.exists_abs_defect_le; have hC0 := defect_bound_nonneg f hC
  rw [AlmostZero.mem_int_iff_bounded_le]; refine ⟨2 * C, fun n ↦ ?_⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [sub_apply, oddRep_of_neg f hn, show -f (-n) - f n = -(f n + f (-n)) by ring, abs_neg]
    exact abs_add_neg_le f hC n
  · rw [sub_apply, oddRep_zero, zero_sub, abs_neg]; exact (abs_zero_le f hC).trans (by omega)
  · rw [sub_apply, oddRep_of_pos f hn, sub_self, abs_zero]; omega

/-! ### Positive rays and multiplicative inverse on `AlmostHom ℤ ℤ` (without `ℝ`) -/

/-- An almost-endomorphism `f : AlmostHom ℤ ℤ` is positive if `f n → +∞` as `n → +∞`. -/
@[expose] def IsPositiveInt (f : AlmostHom ℤ ℤ) : Prop :=
  ∀ B : ℤ, 0 < B → ∃ N : ℤ, ∀ n : ℤ, N < n → B < f n

/-- Definitional unfolding of `AlmostHom.IsPositiveInt`. -/
theorem isPositiveInt_def (f : AlmostHom ℤ ℤ) :
    f.IsPositiveInt = ∀ B : ℤ, 0 < B → ∃ N : ℤ, ∀ n : ℤ, N < n → B < f n := rfl

/-- `IsPositiveInt` is invariant under bounded difference (`AlmostZero`). -/
theorem IsPositiveInt.congr {f g : AlmostHom ℤ ℤ} (hfg : f - g ∈ AlmostZero ℤ ℤ)
    (hf : f.IsPositiveInt) : g.IsPositiveInt := by
  rw [AlmostZero.mem_int_iff_bounded_le] at hfg; obtain ⟨M, hM⟩ := hfg
  intro B _; obtain ⟨N, hN⟩ := hf (max (B + M) 1) (by omega); refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn; have h2 := (abs_le.mp (hM n)).2; rw [sub_apply] at h2; omega

/-- Boundedly equivalent almost-endomorphisms of `ℤ` agree on `IsPositiveInt`. -/
theorem IsPositiveInt.congr_iff {f g : AlmostHom ℤ ℤ} (hfg : f - g ∈ AlmostZero ℤ ℤ) :
    f.IsPositiveInt ↔ g.IsPositiveInt :=
  ⟨fun hf ↦ hf.congr hfg,
    fun hg ↦ hg.congr (by simpa [neg_sub] using (AlmostZero ℤ ℤ).neg_mem hfg)⟩

/-- `f` with defect bound `C` is positive iff there exists `n₀ > 0` with `f n₀ > C`. -/
theorem isPositiveInt_iff_exists_gt_bound {f : AlmostHom ℤ ℤ} {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) :
    f.IsPositiveInt ↔ ∃ n₀ : ℤ, 0 < n₀ ∧ C < f n₀ := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hf (max C 1) (by omega)
    exact ⟨max (N + 1) 1, by omega, lt_of_le_of_lt (le_max_left C 1) (hN _ (by omega))⟩
  · rintro ⟨n₀, hn₀, hfn₀⟩ B hB
    have hC0 := defect_bound_nonneg f hC; have hd : 1 ≤ f n₀ - C := by omega
    let M₀ : ℤ := n₀ * (|f 1| + C) + C
    have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; nlinarith [abs_nonneg (f 1)]
    refine ⟨(B + M₀ + 1) * n₀, fun n hn ↦ ?_⟩; set k := n / n₀; set r := n % n₀
    have hr0 := Int.emod_nonneg n hn₀.ne'; have hr1 := Int.emod_lt_of_pos n hn₀
    have hdiv := Int.mul_ediv_add_emod n n₀
    have hk : 1 ≤ k := by nlinarith
    have hk_bd : B + M₀ + 1 ≤ k := by nlinarith
    have hfk := (abs_le.mp (abs_nsmul_sub_le f hC hk n₀)).1
    have hfr := (abs_le.mp (abs_apply_le f hC r)).1
    have hfr_bd : -M₀ ≤ f r := by
      have hmr : |r| * (|f 1| + C) + C ≤ M₀ := by
        dsimp only [M₀]; rw [abs_of_nonneg hr0]; gcongr
      omega
    have hdef := (abs_le.mp (hC (k * n₀) r)).1; rw [show k * n₀ + r = n by linarith] at hdef
    have hkf : k * (f n₀ - C) + C ≤ f (k * n₀) := by linarith
    have hk_le := le_mul_of_one_le_right (by omega : 0 ≤ k) hd; omega

private lemma neg_defect_bound {f : AlmostHom ℤ ℤ} {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) (x y : ℤ) :
    |(-f) (x + y) - (-f) x - (-f) y| ≤ C := by
  rw [neg_apply, neg_apply, neg_apply,
    show -f (x + y) - -f x - -f y = -(f (x + y) - f x - f y) by ring, abs_neg]; exact hC x y

/-- Non-negativity (`¬ (-f).IsPositiveInt`) holds iff `f n ≥ -C` for all `n ≥ 1`. -/
theorem not_neg_isPositiveInt_iff_forall_ge {f : AlmostHom ℤ ℤ} {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) :
    ¬ (-f).IsPositiveInt ↔ ∀ n : ℤ, 0 < n → -C ≤ f n := by
  rw [isPositiveInt_iff_exists_gt_bound (neg_defect_bound hC)]; push Not
  exact ⟨fun h n hn ↦ by have := h n hn; rw [neg_apply] at this; omega,
    fun h n hn ↦ by rw [neg_apply]; have := h n hn; omega⟩

private lemma mem_almostZero_of_not_pos_not_neg {f : AlmostHom ℤ ℤ}
    (h1 : ¬ f.IsPositiveInt) (h2 : ¬ (-f).IsPositiveInt) : f ∈ AlmostZero ℤ ℤ := by
  obtain ⟨C, hC⟩ := f.exists_abs_defect_le; have hC0 := defect_bound_nonneg f hC
  have hup (n : ℤ) (hn : 0 < n) : f n ≤ C := by
    by_contra hgt; exact h1 ((isPositiveInt_iff_exists_gt_bound hC).mpr ⟨n, hn, by omega⟩)
  have hlo := (not_neg_isPositiveInt_iff_forall_ge hC).mp h2
  rw [AlmostZero.mem_int_iff_bounded_le]; refine ⟨3 * C, fun n ↦ ?_⟩
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hadd := abs_add_neg_le f hC (-n); rw [neg_neg, add_comm] at hadd
    have hbd : |f (-n)| ≤ C := abs_le.mpr ⟨hlo (-n) (by omega), hup (-n) (by omega)⟩
    rw [show f n = (f n + f (-n)) - f (-n) by ring]
    exact (abs_sub _ _).trans ((add_le_add hadd hbd).trans (by omega))
  · exact (abs_zero_le f hC).trans (by omega)
  · exact (abs_le.mpr ⟨hlo n hn, hup n hn⟩).trans (by omega)

/-- `f` is positive iff `{f n | n : ℕ}` contains infinitely many positive integers. -/
theorem isPositiveInt_iff_infinite_pos_values (f : AlmostHom ℤ ℤ) :
    f.IsPositiveInt ↔ {y : ℤ | 0 < y ∧ ∃ n : ℕ, f n = y}.Infinite := by
  refine ⟨fun hf hfin ↦ ?_, fun hinf ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hf (((hfin.toFinset.sup Int.natAbs : ℕ) : ℤ) + 1) (by positivity)
    let n : ℕ := (max N 0).natAbs + 1; have hfn := hN n (by omega)
    have hle := Finset.le_sup (hfin.mem_toFinset.mpr ⟨by omega, n, rfl⟩) (f := Int.natAbs)
    have hle2 : f n ≤ ((f n).natAbs : ℤ) := Int.le_natAbs; omega
  · obtain ⟨C, hC⟩ := f.exists_abs_defect_le; rw [isPositiveInt_iff_exists_gt_bound hC]
    have hfin : {y : ℤ | 0 < y ∧ y ≤ C}.Finite := (Set.finite_Icc 1 C).subset fun _ hy ↦ hy
    obtain ⟨y, ⟨hy0, n, rfl⟩, hy_not⟩ := (hinf.sdiff hfin).nonempty
    simp only [Set.mem_ofPred_eq, not_and, not_le] at hy_not
    rcases eq_or_ne n 0 with rfl | hn
    · exact absurd (le_trans (le_abs_self _) (abs_zero_le f hC)) (not_le_of_gt (hy_not hy0))
    · exact ⟨n, by omega, hy_not hy0⟩

/-- Outside `AlmostZero ℤ ℤ`, `f.IsPositiveInt` is equivalent to `{n : ℕ | 0 < f n}.Infinite`. -/
theorem isPositiveInt_iff_infinite_nat_pos {f : AlmostHom ℤ ℤ} (hf0 : f ∉ AlmostZero ℤ ℤ) :
    f.IsPositiveInt ↔ {n : ℕ | 0 < f n}.Infinite := by
  refine ⟨fun hf ↦ ?_, fun hinf ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hf 1 zero_lt_one
    refine ((Set.finite_lt_nat ((max N 0).natAbs + 1)).infinite_compl).mono fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hn
    exact lt_trans zero_lt_one (hN n (by omega))
  · by_contra hnot; refine hf0 (mem_almostZero_of_not_pos_not_neg hnot fun hneg ↦ ?_)
    obtain ⟨N, hN⟩ := hneg 1 zero_lt_one
    refine hinf ((Finset.finite_toSet (Finset.range ((max N 0).natAbs + 1))).subset fun n hn ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hn; simp only [Finset.mem_coe, Finset.mem_range]
    by_contra hge; have h1 := hN n (by omega); rw [neg_apply] at h1; omega

/-- Trichotomy on `AlmostHom ℤ ℤ`: almost-zero, positive, or negation positive. -/
theorem trichotomy_int (f : AlmostHom ℤ ℤ) :
    f ∈ AlmostZero ℤ ℤ ∨ f.IsPositiveInt ∨ (-f).IsPositiveInt := by
  by_cases hf : f ∈ AlmostZero ℤ ℤ; · exact Or.inl hf
  by_cases hpos : f.IsPositiveInt; · exact Or.inr (Or.inl hpos)
  by_cases hneg : (-f).IsPositiveInt; · exact Or.inr (Or.inr hneg)
  exact absurd (mem_almostZero_of_not_pos_not_neg hpos hneg) hf

/-- A positive almost-endomorphism is not almost-zero. -/
theorem IsPositiveInt.not_almostZero {f : AlmostHom ℤ ℤ} (hf : f.IsPositiveInt) :
    f ∉ AlmostZero ℤ ℤ := by
  rw [AlmostZero.mem_int_iff_bounded_le]; rintro ⟨B, hB⟩
  obtain ⟨N, hN⟩ := hf (max B 1) (by omega)
  have h1 := hN (N + 1) (by omega); have h2 := (abs_le.mp (hB (N + 1))).2; omega

/-- An almost-endomorphism and its negation cannot both be positive. -/
theorem IsPositiveInt.not_neg {f : AlmostHom ℤ ℤ} (hf : f.IsPositiveInt) :
    ¬ (-f).IsPositiveInt := fun hneg ↦ by
  obtain ⟨N₁, hN₁⟩ := hf 1 zero_lt_one; obtain ⟨N₂, hN₂⟩ := hneg 1 zero_lt_one
  have h1 := hN₁ (max N₁ N₂ + 1) (by omega); have h2 := hN₂ (max N₁ N₂ + 1) (by omega)
  rw [neg_apply] at h2; omega

/-- The identity map on `ℤ` is positive. -/
theorem IsPositiveInt.id : (AlmostHom.id ℤ).IsPositiveInt :=
  fun B _ ↦ ⟨B, fun n hn ↦ by simpa using hn⟩

/-- The sum of two positive almost-endomorphisms of `ℤ` is positive. -/
theorem IsPositiveInt.add {f g : AlmostHom ℤ ℤ} (hf : f.IsPositiveInt)
    (hg : g.IsPositiveInt) : (f + g).IsPositiveInt := by
  intro B hB; obtain ⟨N₁, hN₁⟩ := hf B hB; obtain ⟨N₂, hN₂⟩ := hg 1 zero_lt_one
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (lt_of_le_of_lt (le_max_left _ _) hn)
  have h2 := hN₂ n (lt_of_le_of_lt (le_max_right _ _) hn); rw [add_apply]; omega

/-- The composition of two positive almost-endomorphisms of `ℤ` is positive. -/
theorem IsPositiveInt.comp {f g : AlmostHom ℤ ℤ} (hf : f.IsPositiveInt)
    (hg : g.IsPositiveInt) : (f.comp g).IsPositiveInt := by
  intro B hB; obtain ⟨N₁, hN₁⟩ := hf B hB; obtain ⟨N₂, hN₂⟩ := hg (max N₁ 1) (by omega)
  exact ⟨N₂, fun n hn ↦ hN₁ (g n) (lt_of_le_of_lt (le_max_left _ _) (hN₂ n hn))⟩

/-- Non-negativity of `f` (`¬ (-f).IsPositiveInt`) holds iff `f(ℕ)` is bounded below. -/
theorem not_neg_isPositiveInt_iff_bddBelow_nat (f : AlmostHom ℤ ℤ) :
    ¬ (-f).IsPositiveInt ↔ BddBelow (Set.range fun n : ℕ ↦ f n) := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := f.exists_abs_defect_le
    have hge := (not_neg_isPositiveInt_iff_forall_ge hC).mp hnot; refine ⟨-C, ?_⟩
    rintro _ ⟨n, rfl⟩; rcases eq_or_ne n 0 with rfl | hn
    · simpa using (abs_le.mp (abs_zero_le f hC)).1
    · exact hge n (by omega)
  · rintro ⟨m, hm⟩ hneg; obtain ⟨N, hN⟩ := hneg (max (-m) 1) (by omega)
    let n : ℕ := (max N 0).natAbs + 1; have hfn := hN n (by omega)
    have hmn : m ≤ f n := hm ⟨n, rfl⟩; rw [neg_apply] at hfn; omega

/-- For a positive `f : AlmostHom ℤ ℤ` and any `B : ℤ`, there exists `k ≥ 1` with `B ≤ f k`. -/
theorem IsPositiveInt.exists_nat_le {f : AlmostHom ℤ ℤ} (hf : f.IsPositiveInt) (B : ℤ) :
    ∃ k : ℕ, 1 ≤ k ∧ B ≤ f k := by
  obtain ⟨N, hN⟩ := hf (max B 1) (by omega); refine ⟨(max N 0).natAbs + 1, by omega, ?_⟩
  have h1 := hN ((max N 0).natAbs + 1 : ℕ) (by omega); omega

/-- Error bound for the minimal preimage `n ↦ min {k ≥ 1 | f k ≥ n}` used in `posInv`. -/
theorem abs_find_posInv_sub_le (f : AlmostHom ℤ ℤ) (hf : f.IsPositiveInt) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) (n : ℕ) :
    |f (if n = 0 then 0 else ((Nat.find (hf.exists_nat_le n) : ℕ) : ℤ)) - (n : ℤ)| ≤
      |f 1| + C := by
  have hC0 := defect_bound_nonneg f hC; have hf1 : 0 ≤ |f 1| := abs_nonneg (f 1)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [↓reduceIte, Nat.cast_zero, sub_zero]; exact (abs_zero_le f hC).trans (by omega)
  · simp only [hn, ↓reduceIte]; set k := Nat.find (hf.exists_nat_le n)
    have hspec := Nat.find_spec (hf.exists_nat_le n)
    have hk1 : 1 ≤ k := hspec.1; have hfk : (n : ℤ) ≤ f k := hspec.2
    by_cases hk2 : k = 1
    · rw [hk2, Nat.cast_one]; rw [hk2] at hfk; simp only [Nat.cast_one] at hfk
      exact abs_le.mpr ⟨by omega, by have := le_abs_self (f 1); omega⟩
    · have hmin := Nat.find_min (hf.exists_nat_le n) (Nat.sub_lt hk1 zero_lt_one)
      have hf_prev : f ((k - 1 : ℕ) : ℤ) < n := not_le.mp fun hge ↦ hmin ⟨by omega, hge⟩
      have hdef := (abs_le.mp (hC ((k - 1 : ℕ) : ℤ) 1)).2
      rw [show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega] at hdef
      exact abs_le.mpr ⟨by omega, by have := le_abs_self (f 1); omega⟩

/-- Constructive inverse of positive `f`, sending `n ≥ 1` to `min {k ≥ 1 | f k ≥ n}` oddly. -/
noncomputable def posInv (f : AlmostHom ℤ ℤ) (hf : f.IsPositiveInt) : AlmostHom ℤ ℤ :=
  let gNat : ℕ → ℤ := fun n ↦ if n = 0 then 0 else ((Nat.find (hf.exists_nat_le n) : ℕ) : ℤ)
  ofOddNat gNat (by simp [gNat]) <| by
    obtain ⟨C, hC⟩ := f.exists_abs_defect_le; have hC0 := defect_bound_nonneg f hC
    let K : ℤ := |f 1| + C; have hK0 : 0 ≤ K := by dsimp only [K]; linarith [abs_nonneg (f 1)]
    obtain ⟨N₁, hN₁⟩ := hf (3 * K + 2 * C + 1) (by omega)
    obtain ⟨N₂, hN₂⟩ := hf (3 * K + 4 * C + 1) (by omega)
    refine ⟨max N₁ N₂, fun a b ↦ ?_⟩; set d : ℤ := gNat (a + b) - gNat a - gNat b
    have hgab : gNat (a + b) = gNat a + gNat b + d := by ring
    have hfd_eq : f d = (f (gNat (a + b)) - ((a : ℤ) + b)) - (f (gNat a) - a) -
        (f (gNat b) - b) - (f (gNat a + gNat b) - f (gNat a) - f (gNat b)) -
        (f (gNat a + gNat b + d) - f (gNat a + gNat b) - f d) := by rw [← hgab]; ring
    have hfd : |f d| ≤ 3 * K + 2 * C := by
      have h1 : |f (gNat (a + b)) - ((a : ℤ) + b)| ≤ K := by
        simpa [gNat] using abs_find_posInv_sub_le f hf hC (a + b)
      have h2 : |f (gNat a) - a| ≤ K := by simpa [gNat] using abs_find_posInv_sub_le f hf hC a
      have h3 : |f (gNat b) - b| ≤ K := by simpa [gNat] using abs_find_posInv_sub_le f hf hC b
      have h4 := abs_le.mp (hC (gNat a) (gNat b)); have h5 := abs_le.mp (hC (gNat a + gNat b) d)
      have h1' := abs_le.mp h1; have h2' := abs_le.mp h2; have h3' := abs_le.mp h3
      rw [hfd_eq]; exact abs_le.mpr ⟨by omega, by omega⟩
    have hd_upper : d ≤ N₁ := by
      by_contra hgt; have := hN₁ d (by omega); have := (abs_le.mp hfd).2; omega
    have hd_lower : -N₂ ≤ d := by
      by_contra hlt; have h1 := hN₂ (-d) (by omega)
      have h2 := (abs_le.mp (abs_add_neg_le f hC (-d))).2; rw [neg_neg] at h2
      have h3 := (abs_le.mp hfd).1; omega
    exact abs_le.mpr ⟨by omega, by omega⟩

/-- `f.comp (f.posInv hf) - AlmostHom.id ℤ ∈ AlmostZero ℤ ℤ`. -/
theorem posInv_comp_sub_mem (f : AlmostHom ℤ ℤ) (hf : f.IsPositiveInt) :
    f.comp (f.posInv hf) - AlmostHom.id ℤ ∈ AlmostZero ℤ ℤ := by
  obtain ⟨C, hC⟩ := f.exists_abs_defect_le; have hC0 := defect_bound_nonneg f hC
  let K : ℤ := |f 1| + C
  have hK_nat (n : ℕ) : |f (f.posInv hf n) - (n : ℤ)| ≤ K := by
    have hnat : f.posInv hf (n : ℤ) =
        if n = 0 then 0 else ((Nat.find (hf.exists_nat_le n) : ℕ) : ℤ) := by
      dsimp only [posInv]; exact ofOddNat_natCast _ _ _ n
    rw [hnat]; exact abs_find_posInv_sub_le f hf hC n
  rw [AlmostZero.mem_int_iff_bounded_le]; refine ⟨K + 2 * C, fun n ↦ ?_⟩
  rw [sub_apply, comp_apply, id_apply]
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact (hK_nat m).trans (by omega)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n)
    rw [show n = -(m : ℤ) by omega, show f.posInv hf (-(m : ℤ)) = -f.posInv hf (m : ℤ) by
      dsimp only [posInv]; exact ofOddNat_neg _ _ _ _]
    have h1 := abs_add_neg_le f hC (f.posInv hf (m : ℤ)); have h2 := hK_nat m
    rw [show f (-f.posInv hf (m : ℤ)) - -(m : ℤ) =
        (f (f.posInv hf (m : ℤ)) + f (-f.posInv hf (m : ℤ))) -
          (f (f.posInv hf (m : ℤ)) - (m : ℤ)) by ring]
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! ### Slope limit on `AlmostHom ℤ ℤ` -/

/-- The floor-slope almost-endomorphism `n ↦ ⌊α * n⌋` of `ℤ` associated to `α : ℝ`. -/
@[expose] noncomputable def floorMul (α : ℝ) : AlmostHom ℤ ℤ :=
  ofNearEndomorphism (fun n : ℤ ↦ ⌊α * n⌋) <| by
    refine ⟨2, fun x y ↦ ?_⟩
    have hlo : (-1 : ℝ) < (⌊α * ((x + y : ℤ) : ℝ)⌋ : ℝ) - ⌊α * x⌋ - ⌊α * y⌋ := by
      push_cast; linarith [Int.lt_floor_add_one (α * ((x : ℝ) + y)), Int.floor_le (α * x),
        Int.floor_le (α * y)]
    have hhi : (⌊α * ((x + y : ℤ) : ℝ)⌋ : ℝ) - ⌊α * x⌋ - ⌊α * y⌋ < 2 := by
      push_cast; linarith [Int.floor_le (α * ((x : ℝ) + y)), Int.lt_floor_add_one (α * (x : ℝ)),
        Int.lt_floor_add_one (α * (y : ℝ))]
    have hlo' : (-1 : ℤ) < ⌊α * ((x + y : ℤ) : ℝ)⌋ - ⌊α * x⌋ - ⌊α * y⌋ := by exact_mod_cast hlo
    have hhi' : ⌊α * ((x + y : ℤ) : ℝ)⌋ - ⌊α * x⌋ - ⌊α * y⌋ < 2 := by exact_mod_cast hhi
    exact abs_lt.mpr ⟨by omega, hhi'⟩

@[simp] theorem floorMul_apply (α : ℝ) (n : ℤ) : floorMul α n = ⌊α * n⌋ := rfl

private lemma abs_div_sub_div_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |(f m : ℝ) / m - (f n : ℝ) / n| ≤ (C : ℝ) / m + C / n := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC0 := defect_bound_nonneg f hC
  have hcross : |(n : ℤ) * f m - m * f n| ≤ ((n : ℤ) + m) * C :=
    (abs_cross_mul_sub_le f hC (by omega : 1 ≤ (n : ℤ)) (by omega : 1 ≤ (m : ℤ))).trans
      (by nlinarith)
  have hcross_r : |(n : ℝ) * f m - m * f n| ≤ ((n : ℝ) + m) * C := by exact_mod_cast hcross
  rw [div_sub_div _ _ hm_r.ne' hn_r.ne', abs_div, abs_of_pos (mul_pos hm_r hn_r),
    div_le_iff₀ (mul_pos hm_r hn_r),
    show (f m : ℝ) * n - m * f n = (n : ℝ) * f m - m * f n by ring]
  exact hcross_r.trans_eq (by field_simp)

/-- Convergence of the slope sequence `(f n : ℝ) / n` for every `f : AlmostHom ℤ ℤ`. -/
theorem exists_tendsto_div (f : AlmostHom ℤ ℤ) :
    ∃ l : ℝ, Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / n) Filter.atTop (nhds l) := by
  refine cauchySeq_tendsto_of_complete ?_; obtain ⟨C, hC⟩ := f.exists_abs_defect_le
  have hC0 : (0 : ℝ) ≤ C := by exact_mod_cast defect_bound_nonneg f hC
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < 2 * C + 2))
  refine ⟨K + 1, fun m hm n hn ↦ ?_⟩
  have hdiv := abs_div_sub_div_le f hC
    (le_trans (Nat.succ_pos K) hm) (le_trans (Nat.succ_pos K) hn)
  have hK_r : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hCm := div_le_div_of_nonneg_left hC0 hK_r (by exact_mod_cast hm : ((K + 1 : ℕ) : ℝ) ≤ m)
  have hCn := div_le_div_of_nonneg_left hC0 hK_r (by exact_mod_cast hn : ((K + 1 : ℕ) : ℝ) ≤ n)
  have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C + 2)).mp hK
  push_cast at hlt hCm hCn; have : 0 ≤ 2 / ((K : ℝ) + 1) := by positivity
  rw [Real.dist_eq]
  linarith [show (C : ℝ) / ((K : ℝ) + 1) + C / ((K : ℝ) + 1) = 2 * C / ((K : ℝ) + 1) by ring,
    show (2 * C + 2) * (1 / ((K : ℝ) + 1)) = 2 * C / ((K : ℝ) + 1) + 2 / ((K : ℝ) + 1) by ring]

/-- The asymptotic slope `lim_{n → ∞} f n / n` of `f : AlmostHom ℤ ℤ`. -/
noncomputable def slopeLimit (f : AlmostHom ℤ ℤ) : ℝ := Classical.choose f.exists_tendsto_div

/-- The sequence `n ↦ f n / n` converges to `f.slopeLimit` as `n → ∞`. -/
theorem tendsto_div_slopeLimit (f : AlmostHom ℤ ℤ) :
    Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / n) Filter.atTop (nhds f.slopeLimit) :=
  Classical.choose_spec f.exists_tendsto_div

/-- Any limit of `n ↦ f n / n` equals `f.slopeLimit`. -/
theorem slopeLimit_eq_of_tendsto {f : AlmostHom ℤ ℤ} {l : ℝ}
    (hl : Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ) / n) Filter.atTop (nhds l)) :
    f.slopeLimit = l := tendsto_nhds_unique f.tendsto_div_slopeLimit hl

@[simp] theorem slopeLimit_zero : (0 : AlmostHom ℤ ℤ).slopeLimit = 0 :=
  slopeLimit_eq_of_tendsto (by simp)

@[simp] theorem slopeLimit_id : (AlmostHom.id ℤ).slopeLimit = 1 :=
  slopeLimit_eq_of_tendsto <| Filter.Tendsto.congr' ((Filter.eventually_ge_atTop 1).mono
    fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [AlmostHom.id_apply, hn0]) tendsto_const_nhds

@[simp] theorem slopeLimit_add (f g : AlmostHom ℤ ℤ) :
    (f + g).slopeLimit = f.slopeLimit + g.slopeLimit :=
  slopeLimit_eq_of_tendsto <| by
    simpa only [add_apply, Int.cast_add, add_div] using
      f.tendsto_div_slopeLimit.add g.tendsto_div_slopeLimit

@[simp] theorem slopeLimit_neg (f : AlmostHom ℤ ℤ) : (-f).slopeLimit = -f.slopeLimit :=
  slopeLimit_eq_of_tendsto <| by
    simpa only [neg_apply, Int.cast_neg, neg_div] using f.tendsto_div_slopeLimit.neg

@[simp] theorem slopeLimit_sub (f g : AlmostHom ℤ ℤ) :
    (f - g).slopeLimit = f.slopeLimit - g.slopeLimit := by simp [sub_eq_add_neg]

/-- For `f` with defect bound `C`, `|f n - n * f.slopeLimit| ≤ C` for all `n ≥ 1`. -/
theorem abs_sub_mul_slopeLimit_le (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) {n : ℤ} (hn : 1 ≤ n) :
    |(f n : ℝ) - n * f.slopeLimit| ≤ C := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hn
  have hle : |(f k : ℝ) / k - f.slopeLimit| ≤ (C : ℝ) / k := by
    simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.sub f.tendsto_div_slopeLimit).abs
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)))
      ((Filter.eventually_ge_atTop 1).mono fun m hm ↦ abs_div_sub_div_le f hC (by omega) hm)
  rw [show (f (k : ℤ) : ℝ) - ((k : ℤ) : ℝ) * f.slopeLimit =
      (k : ℝ) * ((f k : ℝ) / k - f.slopeLimit) by push_cast; field_simp,
    abs_mul, abs_of_pos hk_pos]
  exact (le_div_iff₀' hk_pos).mp hle

/-- Global slope bound: for `f` with defect bound `C`, `|f n - n * f.slopeLimit| ≤ 3 * C`. -/
theorem abs_sub_mul_slopeLimit_le_int (f : AlmostHom ℤ ℤ) {C : ℤ}
    (hC : ∀ x y : ℤ, |f (x + y) - f x - f y| ≤ C) (n : ℤ) :
    |(f n : ℝ) - n * f.slopeLimit| ≤ 3 * C := by
  have hC0 : (0 : ℝ) ≤ C := by exact_mod_cast defect_bound_nonneg f hC
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hpos := abs_sub_mul_slopeLimit_le f hC (by omega : 1 ≤ -n)
    have hneg : |(f n : ℝ) + f (-n)| ≤ 2 * C := by exact_mod_cast abs_add_neg_le f hC n
    rw [show (f n : ℝ) - n * f.slopeLimit =
        ((f n : ℝ) + f (-n)) - ((f (-n) : ℝ) - (-n : ℤ) * f.slopeLimit) by push_cast; ring]
    exact (abs_sub _ _).trans (by linarith)
  · have h0 : |(f 0 : ℝ)| ≤ C := by exact_mod_cast abs_zero_le f hC
    simpa using h0.trans (by linarith)
  · exact (abs_sub_mul_slopeLimit_le f hC (by omega)).trans (by linarith)

/-- `f.slopeLimit = 0` if and only if `f ∈ AlmostZero ℤ ℤ`. -/
theorem slopeLimit_eq_zero_iff (f : AlmostHom ℤ ℤ) :
    f.slopeLimit = 0 ↔ f ∈ AlmostZero ℤ ℤ := by
  rw [AlmostZero.mem_int_iff_bounded_le]; refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := f.exists_abs_defect_le; refine ⟨3 * C, fun n ↦ ?_⟩
    have hbd := abs_sub_mul_slopeLimit_le_int f hC n; rw [h0, mul_zero, sub_zero] at hbd
    exact_mod_cast hbd
  · rintro ⟨B, hB⟩; refine slopeLimit_eq_of_tendsto ?_
    have hlim := tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim.neg) hlim ?_ ?_ <;>
      refine (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_
    · have hbn : |(f n : ℝ)| ≤ B := by exact_mod_cast hB n
      rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hbn).1 (Nat.cast_pos.mpr hn).le
    · have hbn : |(f n : ℝ)| ≤ B := by exact_mod_cast hB n
      exact div_le_div_of_nonneg_right (abs_le.mp hbn).2 (Nat.cast_pos.mpr hn).le

/-- `slopeLimit` respects composition: `(g.comp f).slopeLimit = g.slopeLimit * f.slopeLimit`. -/
theorem slopeLimit_comp (g f : AlmostHom ℤ ℤ) :
    (g.comp f).slopeLimit = g.slopeLimit * f.slopeLimit := by
  obtain ⟨Cg, hCg⟩ := g.exists_abs_defect_le; obtain ⟨Cf, hCf⟩ := f.exists_abs_defect_le
  have hCg0 : (0 : ℝ) ≤ Cg := by exact_mod_cast defect_bound_nonneg g hCg
  have hCf0 : (0 : ℝ) ≤ Cf := by exact_mod_cast defect_bound_nonneg f hCf
  let M : ℝ := 3 * Cg + |g.slopeLimit| * Cf; have hM0 : 0 ≤ M := by positivity
  refine slopeLimit_eq_of_tendsto ?_; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : (0 : ℝ) < M + 1))
  refine ⟨K + 1, fun n hn ↦ ?_⟩
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (le_trans (Nat.succ_pos K) hn)
  have h1 := abs_sub_mul_slopeLimit_le_int g hCg (f n)
  have h2 := abs_sub_mul_slopeLimit_le f hCf (by omega : 1 ≤ (n : ℤ))
  have hbound : |(g.comp f n : ℝ) - n * (g.slopeLimit * f.slopeLimit)| ≤ M := by
    rw [show (g.comp f n : ℝ) - n * (g.slopeLimit * f.slopeLimit) =
        ((g (f n) : ℝ) - f n * g.slopeLimit) +
          g.slopeLimit * ((f (n : ℤ) : ℝ) - (n : ℤ) * f.slopeLimit) by
      rw [comp_apply]; push_cast; ring]
    have hmul := mul_le_mul_of_nonneg_left h2 (abs_nonneg g.slopeLimit)
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]; dsimp only [M]; linarith
  rw [Real.dist_eq, show (g.comp f n : ℝ) / n - g.slopeLimit * f.slopeLimit =
      ((g.comp f n : ℝ) - n * (g.slopeLimit * f.slopeLimit)) / n by field_simp,
    abs_div, abs_of_pos hn_r]
  have hdiv_le := div_le_div₀ hM0 hbound (by positivity) (by exact_mod_cast hn : (K : ℝ) + 1 ≤ n)
  have hlt0 := (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp hK
  have : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
  linarith [show (1 / ((K : ℝ) + 1)) * (M + 1) = M / ((K : ℝ) + 1) + 1 / ((K : ℝ) + 1) by ring]

@[simp] theorem slopeLimit_floorMul (α : ℝ) : (floorMul α).slopeLimit = α := by
  refine slopeLimit_eq_of_tendsto ?_; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε; refine ⟨K + 1, fun n hn ↦ ?_⟩
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos K) hn)
  rw [Real.dist_eq, floorMul_apply]
  have habs : |(⌊α * (n : ℤ)⌋ : ℝ) / n - α| ≤ 1 / n := by
    rw [show (⌊α * (n : ℤ)⌋ : ℝ) / n - α = ((⌊α * n⌋ : ℝ) - α * n) / n by
      push_cast; field_simp, abs_div, abs_of_pos hn_r]
    exact div_le_div_of_nonneg_right (abs_le.mpr
      ⟨by linarith [Int.lt_floor_add_one (α * n)], by linarith [Int.floor_le (α * n)]⟩) hn_r.le
  have hle : (1 : ℝ) / n ≤ 1 / ((K : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn : (K : ℝ) + 1 ≤ n)
  linarith

/-- Positivity on `AlmostHom ℤ ℤ` corresponds strictly to `0 < f.slopeLimit`. -/
theorem zero_lt_slopeLimit_iff (f : AlmostHom ℤ ℤ) : 0 < f.slopeLimit ↔ f.IsPositiveInt := by
  have hpos_imp (g : AlmostHom ℤ ℤ) (hg : g.IsPositiveInt) : 0 < g.slopeLimit := by
    obtain ⟨C, hC⟩ := g.exists_abs_defect_le
    obtain ⟨n₀, hn₀, hgn₀⟩ := (isPositiveInt_iff_exists_gt_bound hC).mp hg
    have hbd := (abs_le.mp (abs_sub_mul_slopeLimit_le g hC (by omega : 1 ≤ n₀))).2
    have hn₀_r : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
    have hC_lt : (C : ℝ) < g n₀ := by exact_mod_cast hgn₀
    exact (mul_pos_iff_of_pos_left hn₀_r).mp (by linarith)
  refine ⟨fun hf ↦ ?_, hpos_imp f⟩; rcases f.trichotomy_int with h0 | hpos | hneg
  · exfalso; rw [← slopeLimit_eq_zero_iff] at h0; linarith
  · exact hpos
  · exfalso; have := hpos_imp (-f) hneg; rw [slopeLimit_neg] at this; linarith

end AlmostHom

namespace QuasiHom

@[simp] theorem mk_oddRep (f : AlmostHom ℤ ℤ) : QuasiHom.mk f.oddRep = QuasiHom.mk f :=
  mk_eq_iff.mpr f.oddRep_sub_mem_almostZero

end QuasiHom

namespace QuasiEnd

/-! ### Complete Archimedean ordered field `QuasiEnd ℤ` and isomorphism `QuasiEnd ℤ ≃+*o ℝ` -/

/-- Composition in `QuasiEnd ℤ` is commutative. -/
theorem mul_comm_int (x y : QuasiEnd ℤ) : x * y = y * x := by
  induction x using QuasiHom.induction_on with | _ f
  induction y using QuasiHom.induction_on with | _ g
  rw [QuasiEnd.mk_mul, QuasiEnd.mk_mul, QuasiHom.mk_eq_iff, AlmostZero.mem_int_iff_bounded_le]
  obtain ⟨Cf, hCf⟩ := f.exists_abs_defect_le; obtain ⟨Cg, hCg⟩ := g.exists_abs_defect_le
  let C : ℤ := max Cf Cg
  have hCf' (x y : ℤ) : |f (x + y) - f x - f y| ≤ C := (hCf x y).trans (le_max_left _ _)
  have hCg' (x y : ℤ) : |g (x + y) - g x - g y| ≤ C := (hCg x y).trans (le_max_right _ _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (AlmostHom.abs_zero_le f hCf')
  let B : ℤ := (6 + |f 1| + |g 1| + 4 * C) * C
  refine ⟨max |f (g 0) - g (f 0)| B, fun n ↦ ?_⟩
  rw [AlmostHom.sub_apply, AlmostHom.comp_apply, AlmostHom.comp_apply]
  rcases eq_or_ne n 0 with rfl | hn; · exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  have hfn := AlmostHom.abs_apply_le f hCf' n; have hgn := AlmostHom.abs_apply_le g hCg' n
  have hmul_sub : |n * (f (g n) - g (f n))| ≤ (2 * |n| + |f n| + |g n| + 4) * C := by
    rw [show n * (f (g n) - g (f n)) =
        (n * f (g n) - g n * f n) - (n * g (f n) - f n * g n) by ring]
    exact (abs_sub _ _).trans ((add_le_add (f.abs_cross_mul_sub_le_int hCf' n (g n))
      (g.abs_cross_mul_sub_le_int hCg' n (f n))).trans_eq (by ring))
  have hsum : 2 * |n| + |f n| + |g n| + 4 ≤ |n| * (6 + |f 1| + |g 1| + 4 * C) := by
    have h2C := le_mul_of_one_le_left (by omega : 0 ≤ 2 * C + 4) (Int.one_le_abs hn)
    nlinarith [abs_nonneg n, abs_nonneg (f 1), abs_nonneg (g 1)]
  have hlin : |n| * |f (g n) - g (f n)| ≤ |n| * B := by
    rw [← abs_mul]
    exact hmul_sub.trans ((mul_le_mul_of_nonneg_right hsum hC0).trans_eq (by ring))
  exact le_of_mul_le_mul_left hlin (abs_pos.mpr hn)

/-- Commutative ring structure on `QuasiEnd ℤ`, extending `QuasiEnd.instRing`. -/
instance instCommRingInt : CommRing (QuasiEnd ℤ) where
  toRing := QuasiEnd.instRing
  mul_comm := mul_comm_int

/-- A quasi-endomorphism `x : QuasiEnd ℤ` is positive if its representatives tend to `+∞`. -/
@[expose] def IsPositiveInt (x : QuasiEnd ℤ) : Prop :=
  Quotient.liftOn x AlmostHom.IsPositiveInt fun f g h ↦ by
    have hmk : QuasiHom.mk f = QuasiHom.mk g := Quotient.sound h
    rw [QuasiHom.mk_eq_iff] at hmk; exact propext (AlmostHom.IsPositiveInt.congr_iff hmk)

/-- Definitional unfolding of `QuasiEnd.IsPositiveInt`. -/
theorem isPositiveInt_def (x : QuasiEnd ℤ) :
    x.IsPositiveInt = Quotient.liftOn x AlmostHom.IsPositiveInt (fun f g h ↦ by
      have hmk : QuasiHom.mk f = QuasiHom.mk g := Quotient.sound h
      rw [QuasiHom.mk_eq_iff] at hmk
      exact propext (AlmostHom.IsPositiveInt.congr_iff hmk)) := rfl

@[simp] theorem isPositiveInt_mk (f : AlmostHom ℤ ℤ) :
    IsPositiveInt (QuasiHom.mk f) ↔ f.IsPositiveInt := Iff.rfl

/-- Trichotomy on `QuasiEnd ℤ`: every element is zero, positive, or has positive negation. -/
theorem trichotomy_int (x : QuasiEnd ℤ) : x = 0 ∨ x.IsPositiveInt ∨ (-x).IsPositiveInt := by
  induction x using QuasiHom.induction_on with | _ f
  rcases f.trichotomy_int with hf0 | hf | hnf
  · exact Or.inl (QuasiHom.mk_eq_zero_iff.mpr hf0)
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr hnf)

/-- A positive quasi-endomorphism of `ℤ` is nonzero. -/
theorem IsPositiveInt.ne_zero {x : QuasiEnd ℤ} (hx : x.IsPositiveInt) : x ≠ 0 := by
  induction x using QuasiHom.induction_on with | _ f
  rw [ne_eq, QuasiHom.mk_eq_zero_iff]; exact AlmostHom.IsPositiveInt.not_almostZero hx

/-- A quasi-endomorphism of `ℤ` and its negation cannot both be positive. -/
theorem IsPositiveInt.not_neg {x : QuasiEnd ℤ} (hx : x.IsPositiveInt) :
    ¬ (-x).IsPositiveInt := by
  induction x using QuasiHom.induction_on with | _ f; exact AlmostHom.IsPositiveInt.not_neg hx

/-- Sum of two positive quasi-endomorphisms of `ℤ` is positive. -/
theorem IsPositiveInt.add {x y : QuasiEnd ℤ} (hx : x.IsPositiveInt) (hy : y.IsPositiveInt) :
    (x + y).IsPositiveInt := by
  induction x using QuasiHom.induction_on with | _ f
  induction y using QuasiHom.induction_on with | _ g; exact AlmostHom.IsPositiveInt.add hx hy

/-- Product of two positive quasi-endomorphisms of `ℤ` is positive. -/
theorem IsPositiveInt.mul {x y : QuasiEnd ℤ} (hx : x.IsPositiveInt) (hy : y.IsPositiveInt) :
    (x * y).IsPositiveInt := by
  induction x using QuasiHom.induction_on with | _ f
  induction y using QuasiHom.induction_on with | _ g; exact AlmostHom.IsPositiveInt.comp hx hy

/-- `1 : QuasiEnd ℤ` is positive. -/
theorem isPositiveInt_one : IsPositiveInt 1 :=
  (isPositiveInt_mk (AlmostHom.id ℤ)).mpr AlmostHom.IsPositiveInt.id

/-- Total linear order on `QuasiEnd ℤ` defined by `x < y ↔ (y - x).IsPositiveInt`. -/
noncomputable instance instLinearOrderInt : LinearOrder (QuasiEnd ℤ) where
  le x y := ¬ (x - y).IsPositiveInt
  lt x y := (y - x).IsPositiveInt
  le_refl x := by rw [sub_self]; exact fun h ↦ h.ne_zero rfl
  le_trans x y z hxy hyz hxz := by
    rcases trichotomy_int (x - y) with hxy0 | hxypos | hyxpos
    · rw [show x - z = (x - y) + (y - z) by abel, hxy0, zero_add] at hxz; exact hyz hxz
    · exact hxy hxypos
    · rcases trichotomy_int (y - z) with hyz0 | hyzpos | hzypos
      · rw [show x - z = (x - y) + (y - z) by abel, hyz0, add_zero] at hxz; exact hxy hxz
      · exact hyz hyzpos
      · rw [neg_sub] at hyxpos hzypos
        have hzx : (z - x).IsPositiveInt := by
          rw [show z - x = (z - y) + (y - x) by abel]; exact hzypos.add hyxpos
        exact hzx.not_neg (by simpa [neg_sub] using hxz)
  le_antisymm x y hxy hyx := by
    rcases trichotomy_int (x - y) with h | h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hxy
    · rw [neg_sub] at h; exact absurd h hyx
  lt_iff_le_not_ge x y :=
    ⟨fun h ↦ ⟨fun h' ↦ h.not_neg (by simpa [neg_sub] using h'), fun h' ↦ h' h⟩,
      fun ⟨_, h⟩ ↦ not_not.mp h⟩
  le_total x y := by
    by_cases h : (x - y).IsPositiveInt
    · right; intro h'; exact h.not_neg (by simpa [neg_sub] using h')
    · exact Or.inl h
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

/-- Order characterization: `x ≤ y ↔ ¬ (x - y).IsPositiveInt`. -/
theorem le_def (x y : QuasiEnd ℤ) : x ≤ y ↔ ¬ (x - y).IsPositiveInt := Iff.rfl

/-- Strict order characterization: `x < y ↔ (y - x).IsPositiveInt`. -/
theorem lt_def (x y : QuasiEnd ℤ) : x < y ↔ (y - x).IsPositiveInt := Iff.rfl

/-- Positive cone equivalence: `0 < x ↔ x.IsPositiveInt`. -/
theorem zero_lt_iff_isPositiveInt (x : QuasiEnd ℤ) : 0 < x ↔ x.IsPositiveInt := by
  rw [lt_def, sub_zero]

/-- `[f] ≤ [g]` iff `{f n - g n | n : ℕ}` is bounded above. -/
theorem le_iff_bddAbove_sub_nat (f g : AlmostHom ℤ ℤ) :
    (QuasiHom.mk f : QuasiEnd ℤ) ≤ QuasiHom.mk g ↔
      BddAbove (Set.range fun n : ℕ ↦ f n - g n) := by
  rw [le_def, ← map_sub QuasiHom.mk, isPositiveInt_mk]
  have hiff := AlmostHom.not_neg_isPositiveInt_iff_bddBelow_nat (g - f)
  rw [show -(g - f) = f - g by abel] at hiff; rw [hiff]; refine ⟨?_, ?_⟩
  · rintro ⟨m, hm⟩; refine ⟨-m, ?_⟩; rintro _ ⟨n, rfl⟩
    have := hm ⟨n, rfl⟩; dsimp only at this ⊢; rw [AlmostHom.sub_apply] at this; omega
  · rintro ⟨M, hM⟩; refine ⟨-M, ?_⟩; rintro _ ⟨n, rfl⟩
    have := hM ⟨n, rfl⟩; dsimp only at this ⊢; rw [AlmostHom.sub_apply]; omega

/-- Strict ordered ring structure on `QuasiEnd ℤ`, proved without `ℝ`. -/
instance instIsStrictOrderedRingInt : IsStrictOrderedRing (QuasiEnd ℤ) :=
  have _ : IsOrderedAddMonoid (QuasiEnd ℤ) :=
    { add_le_add_left := fun a b hab c ↦ by
        rw [le_def] at hab ⊢; simpa [add_sub_add_left_eq_sub] using hab }
  have _ : ZeroLEOneClass (QuasiEnd ℤ) :=
    ⟨(zero_lt_iff_isPositiveInt 1 |>.mpr isPositiveInt_one).le⟩
  have _ : Nontrivial (QuasiEnd ℤ) := QuasiEnd.nontrivial_int
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    rw [zero_lt_iff_isPositiveInt] at ha hb ⊢; exact ha.mul hb

private lemma inv_pos_mul (x : QuasiEnd ℤ) (hx : x.IsPositiveInt) :
    x * QuasiHom.mk (AlmostHom.posInv (Classical.choose (QuasiHom.mk_surjective x))
      (by rwa [← isPositiveInt_mk, Classical.choose_spec (QuasiHom.mk_surjective x)])) = 1 := by
  set f := Classical.choose (QuasiHom.mk_surjective x)
  have hf_eq : QuasiHom.mk f = x := Classical.choose_spec (QuasiHom.mk_surjective x)
  have hf_pos : f.IsPositiveInt := by rwa [← isPositiveInt_mk, hf_eq]
  have hL : x * QuasiHom.mk (f.posInv _) = QuasiHom.mk f * QuasiHom.mk (f.posInv hf_pos) :=
    congrArg (· * _) hf_eq.symm
  rw [hL, QuasiEnd.mk_mul, QuasiEnd.one_def, QuasiHom.id_def, QuasiHom.mk_eq_iff]
  exact AlmostHom.posInv_comp_sub_mem f hf_pos

/-- Complete field structure on `QuasiEnd ℤ` (without `ℝ`), extending `instCommRingInt`. -/
noncomputable instance instFieldInt : Field (QuasiEnd ℤ) where
  toCommRing := instCommRingInt
  inv x :=
    let posInvQ (y : QuasiEnd ℤ) (hy : y.IsPositiveInt) : QuasiEnd ℤ :=
      QuasiHom.mk (AlmostHom.posInv (Classical.choose (QuasiHom.mk_surjective y))
        (by rwa [← isPositiveInt_mk, Classical.choose_spec (QuasiHom.mk_surjective y)]))
    @dite _ x.IsPositiveInt (Classical.propDecidable _) (posInvQ x)
      (fun _ ↦ @dite _ (-x).IsPositiveInt (Classical.propDecidable _)
        (fun h ↦ -posInvQ (-x) h) (fun _ ↦ 0))
  exists_pair_ne := QuasiEnd.nontrivial_int.exists_pair_ne
  mul_inv_cancel x hx := by
    rcases trichotomy_int x with rfl | hxpos | hnxpos
    · exact (hx rfl).elim
    · change x * (@dite _ x.IsPositiveInt (Classical.propDecidable _) _ _) = 1
      rw [dite_eq_left hxpos]; exact inv_pos_mul x hxpos
    · have hnot : ¬ x.IsPositiveInt := fun h ↦ hnxpos.not_neg (by simpa using h)
      change x * (@dite _ x.IsPositiveInt (Classical.propDecidable _) _ _) = 1
      rw [dite_eq_right hnot, dite_eq_left hnxpos, mul_neg, ← neg_mul]
      exact inv_pos_mul (-x) hnxpos
  inv_zero := by
    have h0 : ¬ IsPositiveInt (0 : QuasiEnd ℤ) := fun h ↦ h.ne_zero rfl
    have hneg0 : ¬ IsPositiveInt (-0 : QuasiEnd ℤ) := by rw [neg_zero]; exact h0
    change (@dite _ (IsPositiveInt (0 : QuasiEnd ℤ)) (Classical.propDecidable _) _ _) = 0
    rw [dite_eq_right h0, dite_eq_right hneg0]
  nnqsmul := _
  nnqsmul_def := fun _ _ ↦ rfl
  qsmul := _
  qsmul_def := fun _ _ ↦ rfl

/-- `QuasiEnd ℤ` is Archimedean, proved directly from linear growth bounds without `ℝ`. -/
instance instArchimedeanInt : Archimedean (QuasiEnd ℤ) := by
  rw [archimedean_iff_nat_lt]; intro x; induction x using QuasiHom.induction_on with | _ f
  obtain ⟨C, hC⟩ := f.exists_abs_defect_le; have hC0 := AlmostHom.defect_bound_nonneg f hC
  let m : ℕ := (|f 1| + C + 1).natAbs
  have hm : (m : ℤ) = |f 1| + C + 1 := Int.natAbs_of_nonneg (by have := abs_nonneg (f 1); omega)
  refine ⟨m, ?_⟩
  have hnat : (m : QuasiEnd ℤ) = QuasiHom.mk (m • AlmostHom.id ℤ) := by
    change m • (1 : QuasiEnd ℤ) = _; rw [QuasiEnd.one_def, QuasiHom.id_def, map_nsmul]
  change QuasiHom.mk f < (m : QuasiEnd ℤ)
  rw [hnat, lt_def, ← map_sub QuasiHom.mk, isPositiveInt_mk]
  intro B _; refine ⟨B + C, fun n hn ↦ ?_⟩
  have hfn := (abs_le.mp (AlmostHom.abs_apply_le f hC n)).2; rw [abs_of_pos (by omega)] at hfn
  rw [AlmostHom.sub_apply, AlmostHom.nsmul_apply, AlmostHom.id_apply, nsmul_eq_mul]
  have hlin : (m : ℤ) * n = n * (|f 1| + C) + n := by rw [hm]; ring
  omega

/-- The intrinsic integer floor `⌊x⌋` in the Archimedean ordered ring `QuasiEnd ℤ`. -/
noncomputable def intFloor (x : QuasiEnd ℤ) : ℤ := Classical.choose (exists_floor x)

private lemma le_intFloor_iff {x : QuasiEnd ℤ} {z : ℤ} :
    z ≤ intFloor x ↔ (z : QuasiEnd ℤ) ≤ x := (Classical.choose_spec (exists_floor x)) z

private lemma intFloor_le (x : QuasiEnd ℤ) : (intFloor x : QuasiEnd ℤ) ≤ x :=
  le_intFloor_iff.mp le_rfl

private lemma lt_intFloor_add_one (x : QuasiEnd ℤ) : x < ((intFloor x + 1 : ℤ) : QuasiEnd ℤ) := by
  by_contra hle; have h1 := le_intFloor_iff.mpr (not_lt.mp hle); omega

private lemma intFloor_mono {x y : QuasiEnd ℤ} (h : x ≤ y) : intFloor x ≤ intFloor y :=
  le_intFloor_iff.mpr ((intFloor_le x).trans h)

private lemma intFloor_zero : intFloor 0 = 0 := by
  have h1 : 0 ≤ intFloor 0 := le_intFloor_iff.mpr (by rw [Int.cast_zero])
  have hlt : (intFloor 0 : QuasiEnd ℤ) < ((1 : ℤ) : QuasiEnd ℤ) := by
    rw [Int.cast_one]; exact (intFloor_le 0).trans_lt zero_lt_one
  have h2 := Int.cast_lt.mp hlt; omega

private lemma intFloor_add_nat (x : QuasiEnd ℤ) (m n : ℕ) :
    intFloor (m • x) + intFloor (n • x) ≤ intFloor ((m + n) • x) ∧
      intFloor ((m + n) • x) ≤ intFloor (m • x) + intFloor (n • x) + 1 := by
  have hlo : ((intFloor (m • x) + intFloor (n • x) : ℤ) : QuasiEnd ℤ) ≤ (m + n) • x := by
    push_cast; rw [add_nsmul]; exact add_le_add (intFloor_le _) (intFloor_le _)
  have hhi : (m + n) • x < ((intFloor (m • x) + intFloor (n • x) + 2 : ℤ) : QuasiEnd ℤ) := by
    have hm := lt_intFloor_add_one (m • x); have hn := lt_intFloor_add_one (n • x)
    push_cast at hm hn ⊢; rw [add_nsmul]; linarith
  exact ⟨le_intFloor_iff.mpr hlo, by have := Int.cast_lt.mp ((intFloor_le _).trans_lt hhi); omega⟩

private noncomputable def intFloorRep (y : QuasiEnd ℤ) : AlmostHom ℤ ℤ :=
  AlmostHom.ofOddNat (fun n : ℕ ↦ intFloor (n • y)) (by rw [zero_nsmul, intFloor_zero]) <| by
    refine ⟨1, fun a b ↦ ?_⟩; obtain ⟨h1, h2⟩ := intFloor_add_nat y a b
    exact abs_le.mpr ⟨by omega, by omega⟩

private lemma intFloorRep_natCast (y : QuasiEnd ℤ) (n : ℕ) :
    intFloorRep y n = intFloor (n • y) := by
  dsimp only [intFloorRep]; exact AlmostHom.ofOddNat_natCast _ _ _ n

private lemma mk_intFloorRep (y : QuasiEnd ℤ) : QuasiHom.mk (intFloorRep y) = y := by
  induction y using QuasiHom.induction_on with | _ g
  obtain ⟨C, hC⟩ := g.exists_abs_defect_le; have hC0 := AlmostHom.defect_bound_nonneg g hC
  have h_nat (n : ℕ) : |intFloor (n • QuasiHom.mk g) - g n| ≤ C := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [zero_nsmul, intFloor_zero] using AlmostHom.abs_zero_le g hC
    · have hcast_eq (c : ℤ) : (c : QuasiEnd ℤ) = QuasiHom.mk (c • AlmostHom.id ℤ) := by
        change c • (1 : QuasiEnd ℤ) = _; rw [QuasiEnd.one_def, QuasiHom.id_def, map_zsmul]
      have hmul : n • QuasiHom.mk g = QuasiHom.mk (n • g) := by rw [map_nsmul]
      have hlow : ((g n - C : ℤ) : QuasiEnd ℤ) ≤ n • QuasiHom.mk g := by
        rw [hcast_eq, hmul, le_def, ← map_sub QuasiHom.mk, isPositiveInt_mk]; intro hneg
        obtain ⟨N, hN⟩ := hneg (max ((n : ℤ) * C) 1) (by omega); let k : ℤ := max N 1 + 1
        have hcross := (abs_le.mp (g.abs_cross_mul_sub_le hC (by omega : 1 ≤ (n : ℤ))
          (by omega : 1 ≤ k))).1
        have hNk := hN k (by omega)
        rw [AlmostHom.sub_apply, AlmostHom.zsmul_apply, AlmostHom.nsmul_apply,
          AlmostHom.id_apply, smul_eq_mul, nsmul_eq_mul] at hNk
        nlinarith [le_max_left ((n : ℤ) * C) 1]
      have hhigh : n • QuasiHom.mk g < ((g n + C + 1 : ℤ) : QuasiEnd ℤ) := by
        rw [hcast_eq, hmul, lt_def, ← map_sub QuasiHom.mk, isPositiveInt_mk]
        intro B hB; refine ⟨B + (n : ℤ) * C, fun k hk ↦ ?_⟩
        rw [AlmostHom.sub_apply, AlmostHom.zsmul_apply, AlmostHom.nsmul_apply,
          AlmostHom.id_apply, smul_eq_mul, nsmul_eq_mul]
        have hk1 : 1 ≤ k := by nlinarith
        have hcross := (abs_le.mp (g.abs_cross_mul_sub_le hC (by omega : 1 ≤ (n : ℤ)) hk1)).2
        rw [sub_mul, add_mul] at hcross
        rw [add_mul, add_mul, one_mul, mul_comm (g n) k, mul_comm C k]; linarith
      have hq_lo := le_intFloor_iff.mpr hlow
      have hq_lt := Int.cast_lt.mp ((intFloor_le _).trans_lt hhigh)
      exact abs_le.mpr ⟨by omega, by omega⟩
  rw [QuasiHom.mk_eq_iff, AlmostZero.mem_int_iff_bounded_le]; refine ⟨3 * C, fun z ↦ ?_⟩
  rw [AlmostHom.sub_apply]; rcases le_or_gt 0 z with hz | hz
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [intFloorRep_natCast]; exact (h_nat m).trans (by omega)
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -z)
    rw [show z = -(m : ℤ) by omega, show intFloorRep (QuasiHom.mk g) (-(m : ℤ)) =
        -intFloorRep (QuasiHom.mk g) (m : ℤ) by
      dsimp only [intFloorRep]; exact AlmostHom.ofOddNat_neg _ _ _ _, intFloorRep_natCast]
    have h1 := AlmostHom.abs_add_neg_le g hC (m : ℤ); have h2 := h_nat m
    rw [show -intFloor (m • QuasiHom.mk g) - g (-(m : ℤ)) =
        -(intFloor (m • QuasiHom.mk g) - g m) - (g m + g (-(m : ℤ))) by ring]
    exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)

private lemma le_of_forall_nat_le {f g : AlmostHom ℤ ℤ} (h : ∀ n : ℕ, f n ≤ g n) :
    (QuasiHom.mk f : QuasiEnd ℤ) ≤ QuasiHom.mk g := by
  rw [le_iff_bddAbove_sub_nat]; refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩; exact sub_nonpos.mpr (h n)

/-- Existence of `max_{x ∈ S} ⌊n • x⌋` for nonempty bounded-above `S ⊆ QuasiEnd ℤ`. -/
theorem exists_greatest_intFloor (S : Set (QuasiEnd ℤ)) (hne : S.Nonempty) (hbdd : BddAbove S)
    (n : ℕ) :
    ∃ ub : ℤ, (∃ x ∈ S, intFloor (n • x) = ub) ∧
      ∀ z : ℤ, (∃ x ∈ S, intFloor (n • x) = z) → z ≤ ub := by
  obtain ⟨u, hu⟩ := hbdd; obtain ⟨x₀, hx₀⟩ := hne
  refine Int.exists_greatest_of_bdd ⟨intFloor (n • u), ?_⟩ ⟨intFloor (n • x₀), x₀, hx₀, rfl⟩
  rintro z ⟨x, hx, rfl⟩; exact intFloor_mono (nsmul_le_nsmul_right (hu hx) n)

/-- Arthan's supremum map `s n = max_{x ∈ S} ⌊n • x⌋` (`n : ℕ`), extended oddly to `ℤ`. -/
noncomputable def arthanSup (S : Set (QuasiEnd ℤ)) (hne : S.Nonempty) (hbdd : BddAbove S) :
    AlmostHom ℤ ℤ :=
  let s : ℕ → ℤ := fun n ↦ Classical.choose (exists_greatest_intFloor S hne hbdd n)
  AlmostHom.ofOddNat s (by
    obtain ⟨x, _, h0⟩ := (Classical.choose_spec (exists_greatest_intFloor S hne hbdd 0)).1
    rw [zero_nsmul, intFloor_zero] at h0; exact h0.symm) <| by
    refine ⟨1, fun a b ↦ ?_⟩
    let spec (m : ℕ) := Classical.choose_spec (exists_greatest_intFloor S hne hbdd m)
    obtain ⟨x_ab, hx_ab, _⟩ := (spec (a + b)).1
    obtain ⟨x_a, hx_a, _⟩ := (spec a).1; obtain ⟨x_b, hx_b, _⟩ := (spec b).1
    have le_s (m : ℕ) {x : QuasiEnd ℤ} (hx : x ∈ S) : intFloor (m • x) ≤ s m :=
      (spec m).2 _ ⟨x, hx, rfl⟩
    have hupper : s (a + b) ≤ s a + s b + 1 := by
      have h1 := (intFloor_add_nat x_ab a b).2
      have := le_s a hx_ab; have := le_s b hx_ab; dsimp only [s] at *; omega
    have hlower : s a + s b ≤ s (a + b) := by
      let xstar : QuasiEnd ℤ := max x_a x_b
      have hxstar : xstar ∈ S := by
        rcases le_total x_a x_b with hle | hle
        · simpa [xstar, max_eq_right hle] using hx_b
        · simpa [xstar, max_eq_left hle] using hx_a
      have ha_le : intFloor (a • x_a) ≤ intFloor (a • xstar) :=
        intFloor_mono (nsmul_le_nsmul_right (le_max_left x_a x_b) a)
      have hb_le : intFloor (b • x_b) ≤ intFloor (b • xstar) :=
        intFloor_mono (nsmul_le_nsmul_right (le_max_right x_a x_b) b)
      have := (intFloor_add_nat xstar a b).1; have := le_s (a + b) hxstar
      dsimp only [s] at *; omega
    exact abs_le.mpr ⟨by omega, by omega⟩

private lemma arthanSup_natCast (S : Set (QuasiEnd ℤ)) (hne : S.Nonempty) (hbdd : BddAbove S)
    (n : ℕ) :
    arthanSup S hne hbdd n = Classical.choose (exists_greatest_intFloor S hne hbdd n) := by
  dsimp only [arthanSup]; exact AlmostHom.ofOddNat_natCast _ _ _ n

/-- `QuasiHom.mk (arthanSup S hne hbdd)` is the least upper bound of `S` in `QuasiEnd ℤ`. -/
theorem isLUB_arthanSup (S : Set (QuasiEnd ℤ)) (hne : S.Nonempty) (hbdd : BddAbove S) :
    IsLUB S (QuasiHom.mk (arthanSup S hne hbdd)) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← mk_intFloorRep x]; refine le_of_forall_nat_le fun n ↦ ?_
    rw [intFloorRep_natCast, arthanSup_natCast]
    exact (Classical.choose_spec (exists_greatest_intFloor S hne hbdd n)).2 _ ⟨x, hx, rfl⟩
  · rw [← mk_intFloorRep y]; refine le_of_forall_nat_le fun n ↦ ?_
    rw [intFloorRep_natCast, arthanSup_natCast]
    obtain ⟨_, hx, hxn⟩ := (Classical.choose_spec (exists_greatest_intFloor S hne hbdd n)).1
    rw [← hxn]; exact intFloor_mono (nsmul_le_nsmul_right (hy hx) n)

private lemma isGLB_neg_of_isLUB {S : Set (QuasiEnd ℤ)} {a : QuasiEnd ℤ} (h : IsLUB (-S) a) :
    IsGLB S (-a) :=
  ⟨fun _ hx ↦ neg_le.mp (h.1 (Set.neg_mem_neg.mpr hx)),
    fun _ hy ↦ le_neg.mp (h.2 fun _ hz ↦ le_neg.mp (hy (by simpa using Set.mem_neg.mp hz)))⟩

private lemma bddAbove_neg_iff (S : Set (QuasiEnd ℤ)) : BddAbove (-S) ↔ BddBelow S :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨-u, fun _ hx ↦ neg_le.mp (hu (Set.neg_mem_neg.mpr hx))⟩,
    fun ⟨l, hl⟩ ↦ ⟨-l, fun _ hx ↦ le_neg.mp (hl (Set.mem_neg.mp hx))⟩⟩

/-- Dedekind completeness on `QuasiEnd ℤ` proved directly via `arthanSup` without `ℝ`. -/
noncomputable instance instConditionallyCompleteLinearOrderInt :
    ConditionallyCompleteLinearOrder (QuasiEnd ℤ) where
  __ := instLinearOrderInt
  __ := LinearOrder.toLattice
  sSup S := @dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _)
    (fun h ↦ QuasiHom.mk (arthanSup S h.1 h.2)) (fun _ ↦ 0)
  sInf S := -@dite _ ((-S).Nonempty ∧ BddAbove (-S)) (Classical.propDecidable _)
    (fun h ↦ QuasiHom.mk (arthanSup (-S) h.1 h.2)) (fun _ ↦ 0)
  isLUB_csSup S hne hbdd := by
    change IsLUB S (@dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _) _ _)
    rw [dite_eq_left ⟨hne, hbdd⟩]; exact isLUB_arthanSup S hne hbdd
  isGLB_csInf S hne hbdd := by
    change IsGLB S (-@dite _ ((-S).Nonempty ∧ BddAbove (-S)) (Classical.propDecidable _) _ _)
    have hnb : (-S).Nonempty ∧ BddAbove (-S) := ⟨hne.neg, (bddAbove_neg_iff S).mpr hbdd⟩
    rw [dite_eq_left hnb]; exact isGLB_neg_of_isLUB (isLUB_arthanSup (-S) hnb.1 hnb.2)
  csSup_of_not_bddAbove S h := by
    change @dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _) _ _ =
      @dite _ ((∅ : Set _).Nonempty ∧ BddAbove (∅ : Set _)) (Classical.propDecidable _) _ _
    rw [dite_eq_right (fun hc ↦ (h hc.2).elim), dite_eq_right (fun hc ↦ by simp at hc)]
  csInf_of_not_bddBelow S h := by
    change -@dite _ ((-S).Nonempty ∧ BddAbove (-S)) (Classical.propDecidable _) _ _ =
      -@dite _ ((-(∅ : Set _)).Nonempty ∧ BddAbove (-(∅ : Set _))) (Classical.propDecidable _) _ _
    have hb : ¬ BddAbove (-S) := fun h' ↦ h ((bddAbove_neg_iff S).mp h')
    rw [dite_eq_right (fun hc ↦ (hb hc.2).elim), dite_eq_right (fun hc ↦ by simp at hc)]

/-- For nonempty bounded-above `S ⊆ QuasiEnd ℤ`, `sSup S = QuasiHom.mk (arthanSup S hne hbdd)`. -/
theorem sSup_eq_mk_arthanSup {S : Set (QuasiEnd ℤ)} (hne : S.Nonempty) (hbdd : BddAbove S) :
    sSup S = QuasiHom.mk (arthanSup S hne hbdd) := by
  change @dite _ (S.Nonempty ∧ BddAbove S) (Classical.propDecidable _) _ _ = _
  rw [dite_eq_left ⟨hne, hbdd⟩]

/-- Canonical ordered ring isomorphism `QuasiEnd ℤ ≃+*o ℝ` sending `[f]` to `lim f n / n`. -/
@[expose] noncomputable def slopeOrderRingIso : QuasiEnd ℤ ≃+*o ℝ where
  toFun x := Quotient.liftOn x AlmostHom.slopeLimit fun f g h ↦ by
    have hmk : QuasiHom.mk f = QuasiHom.mk g := Quotient.sound h
    rw [QuasiHom.mk_eq_iff, ← AlmostHom.slopeLimit_eq_zero_iff, AlmostHom.slopeLimit_sub] at hmk
    linarith
  invFun α := QuasiHom.mk (AlmostHom.floorMul α)
  left_inv x := by
    induction x using QuasiHom.induction_on with | _ f
    change QuasiHom.mk (AlmostHom.floorMul f.slopeLimit) = QuasiHom.mk f
    rw [QuasiHom.mk_eq_iff, ← AlmostHom.slopeLimit_eq_zero_iff, AlmostHom.slopeLimit_sub,
      AlmostHom.slopeLimit_floorMul, sub_self]
  right_inv α := AlmostHom.slopeLimit_floorMul α
  map_mul' x y := by
    induction x using QuasiHom.induction_on with | _ f
    induction y using QuasiHom.induction_on with | _ g
    rw [QuasiEnd.mk_mul]; exact AlmostHom.slopeLimit_comp f g
  map_add' x y := by
    induction x using QuasiHom.induction_on with | _ f
    induction y using QuasiHom.induction_on with | _ g
    rw [← map_add QuasiHom.mk]; exact AlmostHom.slopeLimit_add f g
  map_le_map_iff' {x y} := by
    induction x using QuasiHom.induction_on with | _ f
    induction y using QuasiHom.induction_on with | _ g
    change f.slopeLimit ≤ g.slopeLimit ↔ QuasiHom.mk f ≤ QuasiHom.mk g
    rw [le_def, ← map_sub QuasiHom.mk, isPositiveInt_mk, ← AlmostHom.zero_lt_slopeLimit_iff,
      AlmostHom.slopeLimit_sub]
    constructor <;> intro h <;> linarith

@[simp] theorem slopeOrderRingIso_mk (f : AlmostHom ℤ ℤ) :
    slopeOrderRingIso (QuasiHom.mk f) = f.slopeLimit := rfl

@[simp] theorem slopeOrderRingIso_symm_apply (α : ℝ) :
    slopeOrderRingIso.symm α = QuasiHom.mk (AlmostHom.floorMul α) := rfl

/-- Uniqueness of ordered ring homomorphisms `QuasiEnd ℤ →+*o ℝ`. -/
theorem unique_orderRingHom_real (ψ : QuasiEnd ℤ →+*o ℝ) :
    ψ = slopeOrderRingIso.toOrderRingHom := Subsingleton.elim _ _

/-- Uniqueness of ordered ring isomorphisms `QuasiEnd ℤ ≃+*o ℝ`. -/
theorem unique_orderRingIso_real (e : QuasiEnd ℤ ≃+*o ℝ) :
    e = slopeOrderRingIso := Subsingleton.elim _ _

end QuasiEnd

section Witnesses

/-- Non-vacuity witness: `QuasiEnd.slopeOrderRingIso` maps `1` to `1`. -/
theorem QuasiEnd.slopeOrderRingIso_one : QuasiEnd.slopeOrderRingIso (1 : QuasiEnd ℤ) = 1 :=
  map_one QuasiEnd.slopeOrderRingIso

/-- Non-vacuity witness: `0 < (1 : QuasiEnd ℤ)` in the intrinsic order. -/
theorem QuasiEnd.zero_lt_one_int : (0 : QuasiEnd ℤ) < 1 :=
  (QuasiEnd.zero_lt_iff_isPositiveInt 1).mpr QuasiEnd.isPositiveInt_one

end Witnesses

end PaperLib
