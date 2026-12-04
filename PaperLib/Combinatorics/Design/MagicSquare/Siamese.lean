module

public import PaperLib.Combinatorics.Design.MagicSquare.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Siamese (De La Loubère) Construction of Odd-Order Magic Squares

Closed-form modular construction and exact procedural De La Loubère walk for odd-order shifted and
normal magic squares on `Matrix (Fin p) (Fin p) ℕ`:

- **Closed-form modular Siamese matrix (`PaperLib.Matrix.siameseMatrix`,
  `PaperLib.Matrix.siameseShiftedMatrix`)**: For every `p : ℕ` and `r c : Fin p`,
  `siameseMatrix p r c = p * ((r.val + c.val + p / 2 + 1) % p) + ((r.val + 2 * c.val + 1) % p) + 1`,
  together with `siameseShiftedMatrix p aMin = (siameseMatrix p).map (· + (aMin - 1))`.
- **Two-digit modular bijection (`PaperLib.Matrix.siameseCoordsEquiv`,
  `PaperLib.Matrix.siameseIndex`)**: Explicit equivalence `(Fin p × Fin p) ≃ (Fin p × Fin p)` for
  odd `p`, proving injectivity, entry bounds in `Set.Icc 1 (p ^ 2)`, and entry bijectivity
  (`PaperLib.Matrix.bijOn_siameseMatrix`).
- **Normal and shifted magic-square correctness**: Modular bijection and pairing proofs showing
  that all row sums, column sums, main diagonal trace, and antidiagonal trace equal
  `PaperLib.Matrix.magicConstant p 1` for every odd `p` (including multiples of `3`), yielding
  `PaperLib.Matrix.isNormalMagicSquare_siameseMatrix` and
  `PaperLib.Matrix.isShiftedMagicSquare_siameseShiftedMatrix`.
- **Procedural De La Loubère algorithm (`PaperLib.Matrix.SiameseState`,
  `PaperLib.Matrix.siameseNextPos`, `PaperLib.Matrix.siameseStep`,
  `PaperLib.Matrix.siameseProcState`, `PaperLib.Matrix.siameseProc`)**: Exact four-branch
  procedural transition rule starting at `(0, p / 2)` with `aMin`, equivalence with the modular
  transition on reachable states, inductive characterization for all `k < p ^ 2`, and equality
  `PaperLib.Matrix.siameseProc p aMin = PaperLib.Matrix.siameseShiftedMatrix p aMin` for odd `p`
  and `1 ≤ aMin`.
- **Small-order witnesses**: Explicit formulas for `p = 1, 3, 5` (relating `siameseMatrix 3` to
  `PaperLib.Matrix.loShuMatrix`) and normal magic-square verification at `p = 5` and `p = 9`
  (divisible by `3`).

## Main definitions

- `PaperLib.Matrix.siameseIndex`, `PaperLib.Matrix.siameseMatrix`,
  `PaperLib.Matrix.siameseShiftedMatrix`
- `PaperLib.Matrix.siameseCoordsEquiv`
- `PaperLib.Matrix.SiameseState`, `PaperLib.Matrix.siameseNextPos`, `PaperLib.Matrix.siameseStep`,
  `PaperLib.Matrix.siameseProcState`, `PaperLib.Matrix.siameseProc`

## Main results

- `PaperLib.Matrix.siameseMatrix_injective`, `PaperLib.Matrix.bijOn_siameseMatrix`
- `PaperLib.Matrix.siameseMatrix_row_sum`, `PaperLib.Matrix.siameseMatrix_col_sum`,
  `PaperLib.Matrix.siameseMatrix_trace`, `PaperLib.Matrix.siameseMatrix_antiDiagTrace`
- `PaperLib.Matrix.isNormalMagicSquare_siameseMatrix`,
  `PaperLib.Matrix.isShiftedMagicSquare_siameseShiftedMatrix`
- `PaperLib.Matrix.siameseProcState_spec`, `PaperLib.Matrix.siameseProc_eq_siameseShiftedMatrix`,
  `PaperLib.Matrix.isShiftedMagicSquare_siameseProc`,
  `PaperLib.Matrix.isNormalMagicSquare_siameseProc`

## References

- R. P. Stanley, *Linear homogeneous Diophantine equations and magic labelings of graphs*,
  Duke Math. J. 40 (1973), 607–632, `doi:10.1215/s0012-7094-73-04054-4`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- P. Diaconis and A. Gamburd, *Random matrices, magic squares and matching polynomials*,
  Electron. J. Combin. 11 (2004), no. 2, #R2, `doi:10.37236/1859`.
- M. Beck and S. Robins, *Computing the Continuous Discretely*, 2nd ed., Springer, 2015,
  `doi:10.1007/978-1-4939-2969-6`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Closed-form modular Siamese matrix and index -/

section ModularDefinition

/-- Zero-based visit index (`0 ≤ idx < p ^ 2` for `0 < p`) of cell `(r, c)` in the Siamese
construction of order `p`. -/
def siameseIndex (p : ℕ) (r c : Fin p) : ℕ :=
  p * ((r.val + c.val + p / 2 + 1) % p) + ((r.val + 2 * c.val + 1) % p)

/-- Definitional unfolding of `PaperLib.Matrix.siameseIndex`. -/
theorem siameseIndex_def (p : ℕ) (r c : Fin p) :
    siameseIndex p r c = p * ((r.val + c.val + p / 2 + 1) % p) + ((r.val + 2 * c.val + 1) % p) := by
  rfl

/-- Closed-form modular Siamese (De La Loubère) matrix of order `p`. For odd `p`, this is a normal
magic square of order `p` matching the procedural De La Loubère construction starting at
`(0, p / 2)`. -/
def siameseMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℕ :=
  of fun r c ↦ siameseIndex p r c + 1

/-- Definitional unfolding of `PaperLib.Matrix.siameseMatrix`. -/
theorem siameseMatrix_def (p : ℕ) :
    siameseMatrix p =
      of fun r c ↦ p * ((r.val + c.val + p / 2 + 1) % p) + ((r.val + 2 * c.val + 1) % p) + 1 := by
  rfl

/-- Entry formula for `PaperLib.Matrix.siameseMatrix`. -/
theorem siameseMatrix_apply (p : ℕ) (r c : Fin p) :
    siameseMatrix p r c =
      p * ((r.val + c.val + p / 2 + 1) % p) + ((r.val + 2 * c.val + 1) % p) + 1 := by
  rfl

/-- Entry relation between `PaperLib.Matrix.siameseMatrix` and `PaperLib.Matrix.siameseIndex`. -/
theorem siameseMatrix_eq_siameseIndex_add_one (p : ℕ) (r c : Fin p) :
    siameseMatrix p r c = siameseIndex p r c + 1 := by
  rfl

/-- Shifted modular Siamese matrix of order `p` with minimum entry `aMin` (for `1 ≤ aMin`),
obtained by translating every entry of `PaperLib.Matrix.siameseMatrix p` by `aMin - 1`. -/
def siameseShiftedMatrix (p aMin : ℕ) : Matrix (Fin p) (Fin p) ℕ :=
  (siameseMatrix p).map (· + (aMin - 1))

/-- Definitional unfolding of `PaperLib.Matrix.siameseShiftedMatrix`. -/
theorem siameseShiftedMatrix_def (p aMin : ℕ) :
    siameseShiftedMatrix p aMin = (siameseMatrix p).map (· + (aMin - 1)) := by
  rfl

/-- Expressing `PaperLib.Matrix.siameseShiftedMatrix` as `Matrix.map` of
`PaperLib.Matrix.siameseMatrix`. -/
theorem siameseShiftedMatrix_eq_map (p aMin : ℕ) :
    siameseShiftedMatrix p aMin = (siameseMatrix p).map (· + (aMin - 1)) := by
  rfl

/-- Entry formula for `PaperLib.Matrix.siameseShiftedMatrix`. -/
@[simp, grind =]
theorem siameseShiftedMatrix_apply (p aMin : ℕ) (r c : Fin p) :
    siameseShiftedMatrix p aMin r c = siameseMatrix p r c + (aMin - 1) := by
  rfl

/-- At minimum entry `1`, `PaperLib.Matrix.siameseShiftedMatrix p 1` equals
`PaperLib.Matrix.siameseMatrix p`. -/
@[simp, grind =]
theorem siameseShiftedMatrix_one (p : ℕ) :
    siameseShiftedMatrix p 1 = siameseMatrix p := by
  ext r c; simp

end ModularDefinition

/-! ### Modular coordinate bijection and entry bijectivity -/

section CoordinateEquiv

private theorem odd_two_mul_div_two_add_one {p : ℕ} (hp : Odd p) : 2 * (p / 2) + 1 = p := by
  rcases hp with ⟨k, rfl⟩
  omega

private theorem zmod_two_mul_div_two_add_one {p : ℕ} (hp : Odd p) :
    (2 * ((p / 2 : ℕ) : ZMod p) + 1 : ZMod p) = 0 := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have h : 2 * (p / 2) + 1 = p := odd_two_mul_div_two_add_one hp
  exact_mod_cast (congrArg (Nat.cast (R := ZMod p)) h).trans (ZMod.natCast_self p)

private theorem mod_eq_of_zmod_eq {p a b : ℕ} (hp : 0 < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a % p = b := by
  have : NeZero p := ⟨hp.ne'⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hb] at hval

private theorem mod_eq_mod_of_zmod_eq {p a b : ℕ} (hp : 0 < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a % p = b % p := by
  have : NeZero p := ⟨hp.ne'⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast] at hval

/-- For odd `p`, the two-digit Siamese coordinate map sending `(r, c) : Fin p × Fin p` to
`((r + c + p / 2 + 1) mod p, (r + 2 * c + 1) mod p)` is an equivalence of `Fin p × Fin p`, with
explicit modular inverse `(q, s) ↦ ((2 * q - s) mod p, (s - q + p / 2) mod p)`. -/
def siameseCoordsEquiv (p : ℕ) (hp : Odd p) : (Fin p × Fin p) ≃ (Fin p × Fin p) where
  toFun rc :=
    (⟨(rc.1.val + rc.2.val + p / 2 + 1) % p, Nat.mod_lt _ hp.pos⟩,
     ⟨(rc.1.val + 2 * rc.2.val + 1) % p, Nat.mod_lt _ hp.pos⟩)
  invFun qs :=
    (⟨(2 * qs.1.val + p - qs.2.val) % p, Nat.mod_lt _ hp.pos⟩,
     ⟨(qs.2.val + p - qs.1.val + p / 2) % p, Nat.mod_lt _ hp.pos⟩)
  left_inv rc := by
    rcases rc with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
    have : NeZero p := ⟨hp.pos.ne'⟩
    have hp0 := zmod_two_mul_div_two_add_one hp
    ext <;> dsimp only
    · have hle : (r + 2 * c + 1) % p ≤ 2 * ((r + c + p / 2 + 1) % p) + p := by
        have := Nat.mod_lt (r + 2 * c + 1) hp.pos; omega
      apply mod_eq_of_zmod_eq hp.pos hr
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod,
        ZMod.natCast_self]
      push_cast
      calc
        (2 * ((r : ZMod p) + c + ↑(p / 2) + 1) + 0 - (r + 2 * c + 1) : ZMod p)
          = r + (2 * ↑(p / 2) + 1) := by ring
        _ = r := by rw [hp0, add_zero]
    · have hle : (r + c + p / 2 + 1) % p ≤ (r + 2 * c + 1) % p + p := by
        have := Nat.mod_lt (r + c + p / 2 + 1) hp.pos; omega
      apply mod_eq_of_zmod_eq hp.pos hc
      rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod,
        ZMod.natCast_self]
      push_cast
      ring
  right_inv qs := by
    rcases qs with ⟨⟨q, hq⟩, ⟨s, hs⟩⟩
    have : NeZero p := ⟨hp.pos.ne'⟩
    have hp0 := zmod_two_mul_div_two_add_one hp
    have hr_le : s ≤ 2 * q + p := by omega
    have hc_le : q ≤ s + p := by omega
    ext <;> dsimp only
    · apply mod_eq_of_zmod_eq hp.pos hq
      push_cast
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hr_le, Nat.cast_add,
        Nat.cast_sub hc_le]
      push_cast
      rw [ZMod.natCast_self]
      calc
        ((2 * (q : ZMod p) + 0 - s) + (s + 0 - q + ↑(p / 2)) + ↑(p / 2) + 1 : ZMod p)
          = q + (2 * ↑(p / 2) + 1) := by ring
        _ = q := by rw [hp0, add_zero]
    · apply mod_eq_of_zmod_eq hp.pos hs
      push_cast
      rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hr_le, Nat.cast_add,
        Nat.cast_sub hc_le]
      push_cast
      rw [ZMod.natCast_self]
      calc
        ((2 * (q : ZMod p) + 0 - s) + 2 * (s + 0 - q + ↑(p / 2)) + 1 : ZMod p)
          = s + (2 * ↑(p / 2) + 1) := by ring
        _ = s := by rw [hp0, add_zero]

theorem siameseCoordsEquiv_apply_fst_val (p : ℕ) (hp : Odd p) (r c : Fin p) :
    (siameseCoordsEquiv p hp (r, c)).1.val = (r.val + c.val + p / 2 + 1) % p := by
  rfl

theorem siameseCoordsEquiv_apply_snd_val (p : ℕ) (hp : Odd p) (r c : Fin p) :
    (siameseCoordsEquiv p hp (r, c)).2.val = (r.val + 2 * c.val + 1) % p := by
  rfl

theorem siameseCoordsEquiv_symm_apply_fst_val (p : ℕ) (hp : Odd p) (q s : Fin p) :
    ((siameseCoordsEquiv p hp).symm (q, s)).1.val = (2 * q.val + p - s.val) % p := by
  rfl

theorem siameseCoordsEquiv_symm_apply_snd_val (p : ℕ) (hp : Odd p) (q s : Fin p) :
    ((siameseCoordsEquiv p hp).symm (q, s)).2.val = (s.val + p - q.val + p / 2) % p := by
  rfl

/-- Expressing `PaperLib.Matrix.siameseIndex` in terms of `PaperLib.Matrix.siameseCoordsEquiv`. -/
theorem siameseIndex_eq_siameseCoordsEquiv {p : ℕ} (hp : Odd p) (r c : Fin p) :
    siameseIndex p r c =
      p * (siameseCoordsEquiv p hp (r, c)).1.val + (siameseCoordsEquiv p hp (r, c)).2.val := by
  rfl

/-- Evaluating `PaperLib.Matrix.siameseIndex` at `(siameseCoordsEquiv p hp).symm (q, s)`
recovers `p * q + s`. -/
theorem siameseIndex_symm {p : ℕ} (hp : Odd p) (q s : Fin p) :
    siameseIndex p ((siameseCoordsEquiv p hp).symm (q, s)).1
        ((siameseCoordsEquiv p hp).symm (q, s)).2 =
      p * q.val + s.val := by
  rw [siameseIndex_eq_siameseCoordsEquiv hp, Prod.mk.eta,
    (siameseCoordsEquiv p hp).apply_symm_apply]

/-- For `0 < p`, every `PaperLib.Matrix.siameseIndex p r c` is strictly less than `p ^ 2`. -/
theorem siameseIndex_lt_sq {p : ℕ} (hp : 0 < p) (r c : Fin p) :
    siameseIndex p r c < p ^ 2 := by
  have hq : (r.val + c.val + p / 2 + 1) % p ≤ p - 1 :=
    Nat.le_pred_of_lt (Nat.mod_lt _ hp)
  have hs : (r.val + 2 * c.val + 1) % p < p := Nat.mod_lt _ hp
  rw [siameseIndex_def, sq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hsub : 1 + k - 1 = k := by omega
  calc
    (1 + k) * ((r.val + c.val + (1 + k) / 2 + 1) % (1 + k)) +
        ((r.val + 2 * c.val + 1) % (1 + k))
      < (1 + k) * (1 + k - 1) + (1 + k) := by nlinarith
    _ = (1 + k) * k + (1 + k) := by rw [hsub]
    _ = (1 + k) * (1 + k) := by ring

/-- For odd `p`, `PaperLib.Matrix.siameseIndex p` is injective on `Fin p × Fin p`. -/
theorem siameseIndex_injective {p : ℕ} (hp : Odd p) :
    Function.Injective (fun rc : Fin p × Fin p ↦ siameseIndex p rc.1 rc.2) := by
  intro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  dsimp only at h
  rw [siameseIndex_eq_siameseCoordsEquiv hp, siameseIndex_eq_siameseCoordsEquiv hp] at h
  have hs₁ : (siameseCoordsEquiv p hp (r₁, c₁)).2.val < p :=
    (siameseCoordsEquiv p hp (r₁, c₁)).2.isLt
  have hs₂ : (siameseCoordsEquiv p hp (r₂, c₂)).2.val < p :=
    (siameseCoordsEquiv p hp (r₂, c₂)).2.isLt
  have hq : (siameseCoordsEquiv p hp (r₁, c₁)).1.val =
      (siameseCoordsEquiv p hp (r₂, c₂)).1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : p * (siameseCoordsEquiv p hp (r₁, c₁)).1.val + p ≤
          p * (siameseCoordsEquiv p hp (r₂, c₂)).1.val := by nlinarith
      omega
    · have : p * (siameseCoordsEquiv p hp (r₂, c₂)).1.val + p ≤
          p * (siameseCoordsEquiv p hp (r₁, c₁)).1.val := by nlinarith
      omega
  have hs : (siameseCoordsEquiv p hp (r₁, c₁)).2.val =
      (siameseCoordsEquiv p hp (r₂, c₂)).2.val := by nlinarith
  exact (siameseCoordsEquiv p hp).injective (Prod.ext (Fin.ext hq) (Fin.ext hs))

/-- For odd `p`, the entry map of `PaperLib.Matrix.siameseMatrix p` is injective on
`Fin p × Fin p`. -/
theorem siameseMatrix_injective {p : ℕ} (hp : Odd p) :
    Function.Injective (fun rc : Fin p × Fin p ↦ siameseMatrix p rc.1 rc.2) := by
  intro rc₁ rc₂ h
  apply siameseIndex_injective hp
  simpa [siameseMatrix_eq_siameseIndex_add_one] using h

/-- For odd `p`, every entry of `PaperLib.Matrix.siameseMatrix p` lies in `Set.Icc 1 (p ^ 2)`. -/
theorem siameseMatrix_mem_Icc {p : ℕ} (hp : Odd p) (r c : Fin p) :
    siameseMatrix p r c ∈ Set.Icc 1 (p ^ 2) := by
  have hlt := siameseIndex_lt_sq hp.pos r c
  rw [Set.mem_Icc, siameseMatrix_eq_siameseIndex_add_one]
  exact ⟨Nat.le_add_left 1 _, hlt⟩

/-- For odd `p`, the entry map of `PaperLib.Matrix.siameseMatrix p` bijects onto
`Set.Icc 1 (p ^ 2)`. -/
theorem bijOn_siameseMatrix {p : ℕ} (hp : Odd p) :
    Set.BijOn (fun rc : Fin p × Fin p ↦ siameseMatrix p rc.1 rc.2) Set.univ
      (Set.Icc 1 (p ^ 2)) := by
  refine ⟨fun rc _ ↦ siameseMatrix_mem_Icc hp rc.1 rc.2,
    Set.injOn_univ.mpr (siameseMatrix_injective hp), fun x hx ↦ ?_⟩
  rcases Set.mem_Icc.mp hx with ⟨hx1, hxp⟩
  have hx_lt : x - 1 < p ^ 2 := by omega
  have hdiv_lt : (x - 1) / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hx_lt)
  let q : Fin p := ⟨(x - 1) / p, hdiv_lt⟩
  let s : Fin p := ⟨(x - 1) % p, Nat.mod_lt _ hp.pos⟩
  refine ⟨(siameseCoordsEquiv p hp).symm (q, s), Set.mem_univ _, ?_⟩
  dsimp only
  rw [siameseMatrix_eq_siameseIndex_add_one, siameseIndex_symm hp q s]
  dsimp only [q, s]
  rw [Nat.div_add_mod]
  omega

end CoordinateEquiv

/-! ### Row, column, diagonal, and antidiagonal sums of `siameseMatrix` -/

section MagicSums

private def modAddEquiv (p : ℕ) (hp : 0 < p) (b : ℕ) : Fin p ≃ Fin p where
  toFun x := ⟨(x.val + b) % p, Nat.mod_lt _ hp⟩
  invFun y := ⟨(y.val + p - b % p) % p, Nat.mod_lt _ hp⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    have : NeZero p := ⟨hp.ne'⟩
    have hb : b % p ≤ (x + b) % p + p := by have := Nat.mod_lt b hp; omega
    ext; dsimp only
    apply mod_eq_of_zmod_eq hp hx
    rw [Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_self]
    push_cast
    ring
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    have : NeZero p := ⟨hp.ne'⟩
    have hb : b % p ≤ y + p := by have := Nat.mod_lt b hp; omega
    ext; dsimp only
    apply mod_eq_of_zmod_eq hp hy
    rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub hb, Nat.cast_add, ZMod.natCast_mod,
      ZMod.natCast_self]
    ring

private theorem modAddEquiv_apply_val (p : ℕ) (hp : 0 < p) (b : ℕ) (x : Fin p) :
    (modAddEquiv p hp b x).val = (x.val + b) % p := by
  rfl

private def modDoubleEquiv (p : ℕ) (hp : Odd p) : Fin p ≃ Fin p where
  toFun x := ⟨(2 * x.val) % p, Nat.mod_lt _ hp.pos⟩
  invFun y := ⟨((p / 2 + 1) * y.val) % p, Nat.mod_lt _ hp.pos⟩
  left_inv x := by
    obtain ⟨x, hx⟩ := x
    have : NeZero p := ⟨hp.pos.ne'⟩
    have hp0 := zmod_two_mul_div_two_add_one hp
    ext; dsimp only
    apply mod_eq_of_zmod_eq hp.pos hx
    rw [Nat.cast_mul, ZMod.natCast_mod]
    push_cast
    calc
      ((↑(p / 2) + 1) * (2 * (x : ZMod p)) : ZMod p)
        = (2 * ↑(p / 2) + 1) * x + x := by ring
      _ = x := by rw [hp0, zero_mul, zero_add]
  right_inv y := by
    obtain ⟨y, hy⟩ := y
    have : NeZero p := ⟨hp.pos.ne'⟩
    have hp0 := zmod_two_mul_div_two_add_one hp
    ext; dsimp only
    apply mod_eq_of_zmod_eq hp.pos hy
    rw [Nat.cast_mul, ZMod.natCast_mod]
    push_cast
    calc
      (2 * ((↑(p / 2) + 1) * (y : ZMod p)) : ZMod p)
        = (2 * ↑(p / 2) + 1) * y + y := by ring
      _ = y := by rw [hp0, zero_mul, zero_add]

private theorem modDoubleEquiv_apply_val (p : ℕ) (hp : Odd p) (x : Fin p) :
    (modDoubleEquiv p hp x).val = (2 * x.val) % p := by
  rfl

private theorem sum_fin_val_mul_two (p : ℕ) :
    2 * (∑ i : Fin p, i.val) = p * (p - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) p, Nat.mul_comm, Finset.sum_range_id_mul_two]

private theorem magicConstant_one_of_digit_sums {p qSum sSum : ℕ} (hp : 1 ≤ p)
    (hq : qSum = ∑ i : Fin p, i.val) (hs : sSum = ∑ i : Fin p, i.val) :
    p * qSum + sSum + p = magicConstant p 1 := by
  apply Nat.eq_of_mul_eq_mul_left zero_lt_two
  have hT := sum_fin_val_mul_two p
  have h2m : 2 * magicConstant p 1 = p * (p ^ 2 + 1) := by simpa using two_mul_magicConstant p 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hsub : 1 + k - 1 = k := by omega
  rw [hq, hs, h2m]
  calc
    2 * ((1 + k) * (∑ i : Fin (1 + k), i.val) + (∑ i : Fin (1 + k), i.val) + (1 + k))
      = (1 + k) * (2 * ∑ i : Fin (1 + k), i.val) + (2 * ∑ i : Fin (1 + k), i.val) +
          2 * (1 + k) := by ring
    _ = (1 + k) * ((1 + k) * (1 + k - 1)) + (1 + k) * (1 + k - 1) + 2 * (1 + k) := by rw [hT]
    _ = (1 + k) * ((1 + k) * k) + (1 + k) * k + 2 * (1 + k) := by rw [hsub]
    _ = (1 + k) * ((1 + k) ^ 2 + 1) := by ring

private theorem sum_siamese_split {p : ℕ} (f g : Fin p → ℕ) :
    ∑ i : Fin p, (p * f i + g i + 1) = p * (∑ i : Fin p, f i) + (∑ i : Fin p, g i) + p := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    smul_eq_mul, mul_one]

/-- Every row sum of `PaperLib.Matrix.siameseMatrix p` for odd `p` equals
`PaperLib.Matrix.magicConstant p 1`. -/
theorem siameseMatrix_row_sum {p : ℕ} (hp : Odd p) (r : Fin p) :
    ∑ c : Fin p, siameseMatrix p r c = magicConstant p 1 := by
  simp only [siameseMatrix_apply]
  rw [sum_siamese_split]
  refine magicConstant_one_of_digit_sums hp.pos ?_ ?_
  · have hcomp : ∀ c : Fin p,
        (r.val + c.val + p / 2 + 1) % p = (modAddEquiv p hp.pos (r.val + p / 2 + 1) c).val := by
      intro c; simp only [modAddEquiv_apply_val]; exact congrArg (· % p) (by omega)
    simp_rw [hcomp]
    exact Equiv.sum_comp (modAddEquiv p hp.pos (r.val + p / 2 + 1)) (fun x : Fin p ↦ x.val)
  · let e : Fin p ≃ Fin p := (modDoubleEquiv p hp).trans (modAddEquiv p hp.pos (r.val + 1))
    have hcomp : ∀ c : Fin p, (r.val + 2 * c.val + 1) % p = (e c).val := by
      intro c
      simp only [e, Equiv.trans_apply, modAddEquiv_apply_val, modDoubleEquiv_apply_val]
      rw [Nat.mod_add_mod]
      exact congrArg (· % p) (by omega)
    simp_rw [hcomp]
    exact Equiv.sum_comp e (fun x : Fin p ↦ x.val)

/-- Every column sum of `PaperLib.Matrix.siameseMatrix p` for odd `p` equals
`PaperLib.Matrix.magicConstant p 1`. -/
theorem siameseMatrix_col_sum {p : ℕ} (hp : Odd p) (c : Fin p) :
    ∑ r : Fin p, siameseMatrix p r c = magicConstant p 1 := by
  simp only [siameseMatrix_apply]
  rw [sum_siamese_split]
  refine magicConstant_one_of_digit_sums hp.pos ?_ ?_
  · have hcomp : ∀ r : Fin p,
        (r.val + c.val + p / 2 + 1) % p = (modAddEquiv p hp.pos (c.val + p / 2 + 1) r).val := by
      intro r; simp only [modAddEquiv_apply_val]; exact congrArg (· % p) (by omega)
    simp_rw [hcomp]
    exact Equiv.sum_comp (modAddEquiv p hp.pos (c.val + p / 2 + 1)) (fun x : Fin p ↦ x.val)
  · have hcomp : ∀ r : Fin p,
        (r.val + 2 * c.val + 1) % p = (modAddEquiv p hp.pos (2 * c.val + 1) r).val := by
      intro r; simp only [modAddEquiv_apply_val]; exact congrArg (· % p) (by omega)
    simp_rw [hcomp]
    exact Equiv.sum_comp (modAddEquiv p hp.pos (2 * c.val + 1)) (fun x : Fin p ↦ x.val)

private theorem siamese_diag_snd_pair_sum {p : ℕ} (hp : 0 < p) (i : Fin p) :
    (i.val + 2 * i.val + 1) % p + (i.rev.val + 2 * i.rev.val + 1) % p = p - 1 := by
  obtain ⟨k, hk⟩ := i
  have hrev : (⟨k, hk⟩ : Fin p).rev.val = p - (k + 1) := by
    simp only [Fin.val_rev]
  dsimp only
  rw [hrev]
  let a := (k + 2 * k + 1) % p
  let b := (p - (k + 1) + 2 * (p - (k + 1)) + 1) % p
  have ha_lt : a < p := Nat.mod_lt _ hp
  have hb_lt : b < p := Nat.mod_lt _ hp
  have hmod : (a + b) % p = p - 1 := by
    have : NeZero p := ⟨hp.ne'⟩
    apply mod_eq_of_zmod_eq hp (Nat.sub_lt hp Nat.one_pos)
    dsimp only [a, b]
    rw [Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add,
      Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : k + 1 ≤ p), Nat.cast_sub hp]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hdiv : (a + b) / p = 0 := by
    by_contra hne
    have h1 : 1 ≤ (a + b) / p := Nat.pos_of_ne_zero hne
    have hdm := Nat.div_add_mod (a + b) p
    rw [hmod] at hdm
    have hge : p + (p - 1) ≤ p * ((a + b) / p) + (p - 1) := by nlinarith
    omega
  have hdm := Nat.div_add_mod (a + b) p
  rw [hdiv, hmod, mul_zero, zero_add] at hdm
  exact hdm.symm

/-- The main diagonal trace of `PaperLib.Matrix.siameseMatrix p` for odd `p` equals
`PaperLib.Matrix.magicConstant p 1`. -/
theorem siameseMatrix_trace {p : ℕ} (hp : Odd p) :
    (siameseMatrix p).trace = magicConstant p 1 := by
  simp only [trace, diag_apply, siameseMatrix_apply]
  rw [sum_siamese_split]
  refine magicConstant_one_of_digit_sums hp.pos ?_ ?_
  · let e : Fin p ≃ Fin p := (modDoubleEquiv p hp).trans (modAddEquiv p hp.pos (p / 2 + 1))
    have hcomp : ∀ i : Fin p, (i.val + i.val + p / 2 + 1) % p = (e i).val := by
      intro i
      simp only [e, Equiv.trans_apply, modAddEquiv_apply_val, modDoubleEquiv_apply_val]
      rw [Nat.mod_add_mod]
      exact congrArg (· % p) (by omega)
    simp_rw [hcomp]
    exact Equiv.sum_comp e (fun x : Fin p ↦ x.val)
  · apply Nat.eq_of_mul_eq_mul_left zero_lt_two
    let f : Fin p → ℕ := fun i ↦ (i.val + 2 * i.val + 1) % p
    have hrev : ∑ i : Fin p, f i.rev = ∑ i : Fin p, f i :=
      Equiv.sum_comp Fin.revPerm f
    calc
      2 * (∑ i : Fin p, f i)
        = (∑ i : Fin p, f i) + (∑ i : Fin p, f i.rev) := by rw [hrev, two_mul]
      _ = ∑ i : Fin p, (f i + f i.rev) := Finset.sum_add_distrib.symm
      _ = ∑ _i : Fin p, (p - 1) :=
        Finset.sum_congr rfl fun i _ ↦ siamese_diag_snd_pair_sum hp.pos i
      _ = p * (p - 1) := by simp [Finset.sum_const, smul_eq_mul]
      _ = 2 * (∑ i : Fin p, i.val) := (sum_fin_val_mul_two p).symm

/-- The antidiagonal trace of `PaperLib.Matrix.siameseMatrix p` for odd `p` equals
`PaperLib.Matrix.magicConstant p 1`. -/
theorem siameseMatrix_antiDiagTrace {p : ℕ} (hp : Odd p) :
    antiDiagTrace (siameseMatrix p) = magicConstant p 1 := by
  rw [antiDiagTrace_def]
  simp only [siameseMatrix_apply]
  rw [sum_siamese_split]
  refine magicConstant_one_of_digit_sums hp.pos ?_ ?_
  · have hq : ∀ i : Fin p, (i.val + i.rev.val + p / 2 + 1) % p = p / 2 := by
      intro i
      have hsum : i.val + i.rev.val + p / 2 + 1 = p + p / 2 := by
        simp only [Fin.val_rev]; have := i.isLt; omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (Nat.div_lt_self hp.pos one_lt_two)
    simp_rw [hq, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    apply Nat.eq_of_mul_eq_mul_left zero_lt_two
    have hodd : 2 * (p / 2) = p - 1 := by
      have := odd_two_mul_div_two_add_one hp; omega
    calc
      2 * (p * (p / 2)) = p * (2 * (p / 2)) := by ring
      _ = p * (p - 1) := by rw [hodd]
      _ = 2 * (∑ i : Fin p, i.val) := (sum_fin_val_mul_two p).symm
  · have hs : ∀ i : Fin p, (i.val + 2 * i.rev.val + 1) % p = i.rev.val := by
      intro i
      have hsum : i.val + 2 * i.rev.val + 1 = p + i.rev.val := by
        simp only [Fin.val_rev]; have := i.isLt; omega
      rw [hsum, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt i.rev.isLt
    simp_rw [hs]
    exact Equiv.sum_comp Fin.revPerm (fun x : Fin p ↦ x.val)

/-- For every odd `p`, `PaperLib.Matrix.siameseMatrix p` is a magic square with constant
`PaperLib.Matrix.magicConstant p 1`. -/
theorem isMagicSquareWith_siameseMatrix {p : ℕ} (hp : Odd p) :
    IsMagicSquareWith (siameseMatrix p) (magicConstant p 1) :=
  (isMagicSquareWith_iff _ _).mpr
    ⟨(isSemimagicSquareWith_iff _ _).mpr
      ⟨siameseMatrix_row_sum hp, siameseMatrix_col_sum hp⟩,
     siameseMatrix_trace hp, siameseMatrix_antiDiagTrace hp⟩

/-- For every odd `p`, `PaperLib.Matrix.siameseMatrix p` is a normal magic square of order `p`. -/
theorem isNormalMagicSquare_siameseMatrix {p : ℕ} (hp : Odd p) :
    IsNormalMagicSquare (siameseMatrix p) := by
  have hIcc : 1 + p ^ 2 - 1 = p ^ 2 := by
    have hsq : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    omega
  rw [isNormalMagicSquare_def, isShiftedMagicSquare_iff, hIcc]
  exact ⟨isMagicSquareWith_siameseMatrix hp, bijOn_siameseMatrix hp⟩

/-- For every odd `p` and `1 ≤ aMin`, `PaperLib.Matrix.siameseShiftedMatrix p aMin` is a shifted
normal magic square of order `p` with minimum entry `aMin`. -/
theorem isShiftedMagicSquare_siameseShiftedMatrix {p aMin : ℕ} (hp : Odd p) (ha : 1 ≤ aMin) :
    IsShiftedMagicSquare (siameseShiftedMatrix p aMin) aMin := by
  rw [siameseShiftedMatrix_eq_map]
  exact (isNormalMagicSquare_siameseMatrix hp).shift ha

end MagicSums

/-! ### Procedural De La Loubère (Siamese) algorithm and equivalence -/

section Procedural

/-- State of the procedural De La Loubère (Siamese) walk on an order-`p` grid, storing the
partially filled matrix `grid` together with the current cursor coordinates `(row, col)`. -/
@[ext]
structure SiameseState (p : ℕ) where
  /-- The partially filled `p × p` matrix (`0` denotes an unfilled entry). -/
  grid : Matrix (Fin p) (Fin p) ℕ
  /-- Current row index of the cursor. -/
  row : Fin p
  /-- Current column index of the cursor. -/
  col : Fin p

/-- Next cursor position `(r', c')` in the procedural De La Loubère (Siamese) method from `(r, c)`
on a partially filled matrix `M`:
1. If `(r, c)` is the top-right cell `(0, p - 1)`, or if `r ≠ 0`, `c + 1 < p`, and the upper-right
   cell `(r - 1, c + 1)` is already occupied (`≠ 0`), move one step down modulo `p` to `(r + 1, c)`.
2. Else if `r ≠ 0` and `c + 1 < p`, move diagonally upper-right to `(r - 1, c + 1)`.
3. Else if `r = 0` and `c + 1 < p`, wrap from the top row to the bottom row of the next column
   `(p - 1, c + 1)`.
4. Else (`r ≠ 0` and `c + 1 = p`), wrap from the rightmost column to the leftmost column of the row
   above `(r - 1, 0)`. -/
def siameseNextPos {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ) (r c : Fin p) :
    Fin p × Fin p :=
  if (r.val = 0 ∧ c.val + 1 = p) ∨
      (r.val ≠ 0 ∧ c.val + 1 < p ∧
        M ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
          ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ ≠ 0) then
    (⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩, c)
  else if hr : r.val ≠ 0 ∧ c.val + 1 < p then
    (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, ⟨c.val + 1, hr.2⟩)
  else if h0 : r.val = 0 ∧ c.val + 1 < p then
    (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩, ⟨c.val + 1, h0.2⟩)
  else
    (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, ⟨0, hp⟩)

theorem siameseNextPos_def {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ) (r c : Fin p) :
    siameseNextPos hp M r c =
      if (r.val = 0 ∧ c.val + 1 = p) ∨
          (r.val ≠ 0 ∧ c.val + 1 < p ∧
            M ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
              ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ ≠ 0) then
        (⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩, c)
      else if hr : r.val ≠ 0 ∧ c.val + 1 < p then
        (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, ⟨c.val + 1, hr.2⟩)
      else if h0 : r.val = 0 ∧ c.val + 1 < p then
        (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩, ⟨c.val + 1, h0.2⟩)
      else
        (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, ⟨0, hp⟩) := by
  rfl

/-- Case when the cursor is at the top-right cell `(0, p - 1)`: move down to `(1 mod p, c)`. -/
theorem siameseNextPos_topRight {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ)
    {r c : Fin p} (hr : r.val = 0) (hc : c.val + 1 = p) :
    siameseNextPos hp M r c = (⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩, c) := by
  rw [siameseNextPos_def]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · exact absurd (Or.inl ⟨hr, hc⟩) h1

/-- Case when the interior upper-right cell `(r - 1, c + 1)` is already occupied: move down. -/
theorem siameseNextPos_occupied {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ)
    {r c : Fin p} (hr : r.val ≠ 0) (hc : c.val + 1 < p)
    (hocc : M ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ ⟨c.val + 1, hc⟩ ≠ 0) :
    siameseNextPos hp M r c = (⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩, c) := by
  have hmod : (⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨c.val + 1, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [siameseNextPos_def]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (Or.inr ⟨hr, hc, by simpa [hmod] using hocc⟩) h1
  · exact absurd (Or.inr ⟨hr, hc, by simpa [hmod] using hocc⟩) h1
  · exact absurd (Or.inr ⟨hr, hc, by simpa [hmod] using hocc⟩) h1

/-- Case when `r ≠ 0`, `c + 1 < p`, and `(r - 1, c + 1)` is unoccupied: move upper-right. -/
theorem siameseNextPos_upperRight {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ)
    {r c : Fin p} (hr : r.val ≠ 0) (hc : c.val + 1 < p)
    (hemp : M ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ ⟨c.val + 1, hc⟩ = 0) :
    siameseNextPos hp M r c =
      (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, ⟨c.val + 1, hc⟩) := by
  have hmod : (⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨c.val + 1, hc⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hc)
  rw [siameseNextPos_def]
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨h0, _⟩ | ⟨_, _, hne⟩
    · exact absurd h0 hr
    · exact absurd (by simpa [hmod] using hemp) hne
  · rfl
  · exact absurd ⟨hr, hc⟩ h2
  · exact absurd ⟨hr, hc⟩ h2

/-- Case when `r = 0` and `c + 1 < p`: wrap to the bottom row `(p - 1, c + 1)`. -/
theorem siameseNextPos_topRow {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ)
    {r c : Fin p} (hr : r.val = 0) (hc : c.val + 1 < p) :
    siameseNextPos hp M r c = (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩, ⟨c.val + 1, hc⟩) := by
  rw [siameseNextPos_def]
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨_, hcp⟩ | ⟨hne, _⟩
    · omega
    · exact absurd hr hne
  · exact absurd hr h2.1
  · rfl
  · exact absurd ⟨hr, hc⟩ h3

/-- Case when `r ≠ 0` and `c + 1 = p`: wrap to the leftmost column `(r - 1, 0)`. -/
theorem siameseNextPos_rightCol {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ)
    {r c : Fin p} (hr : r.val ≠ 0) (hc : c.val + 1 = p) :
    siameseNextPos hp M r c =
      (⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩, ⟨0, hp⟩) := by
  rw [siameseNextPos_def]
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨h0, _⟩ | ⟨_, hlt, _⟩
    · exact absurd h0 hr
    · omega
  · omega
  · exact absurd h3.1 hr
  · rfl

/-- Whenever the upper-right wrapped neighbor `((r - 1) mod p, (c + 1) mod p)` is unoccupied on
the boundary cases (`r = 0, c + 1 < p` or `r ≠ 0, c + 1 = p`), `PaperLib.Matrix.siameseNextPos`
coincides with the uniform modular rule from `def:ms_siamese`. -/
theorem siameseNextPos_eq_modular {p : ℕ} (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℕ)
    (r c : Fin p)
    (hmod : M ⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩
        ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ ≠ 0 →
      (r.val = 0 ∧ c.val + 1 = p) ∨ (r.val ≠ 0 ∧ c.val + 1 < p)) :
    siameseNextPos hp M r c =
      if (r.val = 0 ∧ c.val + 1 = p) ∨
          M ⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩
            ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ ≠ 0 then
        (⟨(r.val + 1) % p, Nat.mod_lt _ hp⟩, c)
      else
        (⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩, ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩) := by
  have hr_cases : r.val = 0 ∨ r.val ≠ 0 := eq_or_ne r.val 0
  have hc_cases : c.val + 1 < p ∨ c.val + 1 = p := lt_or_eq_of_le c.isLt
  rcases hr_cases with hr0 | hrne <;> rcases hc_cases with hclt | hceq
  · have hemp : M ⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩
        ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ = 0 := by
      by_contra hne
      rcases hmod hne with ⟨_, hbad⟩ | ⟨hbad, _⟩ <;> omega
    have hr_mod : (⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
        ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
      ext; dsimp only; rw [hr0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hp Nat.one_pos)]
    have hc_mod : (⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨c.val + 1, hclt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hclt)
    rw [siameseNextPos_topRow hp M hr0 hclt]
    split_ifs with h
    · rcases h with ⟨_, hbad⟩ | hbad
      · omega
      · exact absurd hemp hbad
    · rw [hr_mod, hc_mod]
  · rw [siameseNextPos_topRight hp M hr0 hceq]
    split_ifs with h
    · rfl
    · exact absurd (Or.inl ⟨hr0, hceq⟩) h
  · have hr_mod : (⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
        ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ := by
      ext; dsimp only
      have h1 : r.val + p - 1 = p + (r.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hc_mod : (⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨c.val + 1, hclt⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hclt)
    by_cases hocc : M ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
        ⟨c.val + 1, hclt⟩ = 0
    · have hocc' : M ⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩
          ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ = 0 := by
        simpa [hr_mod, hc_mod] using hocc
      rw [siameseNextPos_upperRight hp M hrne hclt hocc]
      split_ifs with h
      · rcases h with ⟨hbad, _⟩ | hbad
        · exact absurd hbad hrne
        · exact absurd hocc' hbad
      · rw [hr_mod, hc_mod]
    · have hocc' : M ⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩
          ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ ≠ 0 := by
        simpa [hr_mod, hc_mod] using hocc
      rw [siameseNextPos_occupied hp M hrne hclt hocc]
      split_ifs with h
      · rfl
      · exact absurd (Or.inr hocc') h
  · have hemp : M ⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩
        ⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ = 0 := by
      by_contra hne
      rcases hmod hne with ⟨hbad, _⟩ | ⟨_, hbad⟩ <;> omega
    have hr_mod : (⟨(r.val + p - 1) % p, Nat.mod_lt _ hp⟩ : Fin p) =
        ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩ := by
      ext; dsimp only
      have h1 : r.val + p - 1 = p + (r.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hc_mod : (⟨(c.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = ⟨0, hp⟩ := by
      ext; dsimp only; rw [hceq, Nat.mod_self]
    rw [siameseNextPos_rightCol hp M hrne hceq]
    split_ifs with h
    · rcases h with ⟨hbad, _⟩ | hbad
      · exact absurd hbad hrne
      · exact absurd hemp hbad
    · rw [hr_mod, hc_mod]

/-- Single procedural step of the De La Loubère construction: computes the next cursor position
`rc' = siameseNextPos hp s.grid s.row s.col` and writes `nextVal` at `rc'`. -/
def siameseStep {p : ℕ} (hp : 0 < p) (s : SiameseState p) (nextVal : ℕ) : SiameseState p :=
  let rc' := siameseNextPos hp s.grid s.row s.col
  { grid := of fun r c ↦ if r = rc'.1 ∧ c = rc'.2 then nextVal else s.grid r c
    row := rc'.1
    col := rc'.2 }

theorem siameseStep_def {p : ℕ} (hp : 0 < p) (s : SiameseState p) (nextVal : ℕ) :
    siameseStep hp s nextVal =
      { grid := of fun r c ↦
          if r = (siameseNextPos hp s.grid s.row s.col).1 ∧
              c = (siameseNextPos hp s.grid s.row s.col).2 then
            nextVal
          else
            s.grid r c
        row := (siameseNextPos hp s.grid s.row s.col).1
        col := (siameseNextPos hp s.grid s.row s.col).2 } := by
  rfl

/-- State of the procedural De La Loubère construction after `k` transitions (`0 ≤ k < p ^ 2`),
initialized at `k = 0` with `aMin` placed at `(0, p / 2)` and `0` elsewhere. -/
def siameseProcState (p aMin : ℕ) (hp : 0 < p) : ℕ → SiameseState p
  | 0 =>
    let r0 : Fin p := ⟨0, hp⟩
    let c0 : Fin p := ⟨p / 2, Nat.div_lt_self hp one_lt_two⟩
    { grid := of fun r c ↦ if r = r0 ∧ c = c0 then aMin else 0
      row := r0
      col := c0 }
  | k + 1 => siameseStep hp (siameseProcState p aMin hp k) (aMin + (k + 1))

/-- Terminal `p × p` matrix produced by the procedural De La Loubère (Siamese) algorithm
starting with `aMin` at `(0, p / 2)` and running `p ^ 2 - 1` steps. -/
def siameseProc (p aMin : ℕ) : Matrix (Fin p) (Fin p) ℕ :=
  if hp : 0 < p then (siameseProcState p aMin hp (p ^ 2 - 1)).grid else 0

@[simp]
theorem siameseProc_zero_left (aMin : ℕ) : siameseProc 0 aMin = 0 := by
  simp [siameseProc]

private theorem siameseCoordsEquiv_symm_zero_zero {p : ℕ} (hp : Odd p) :
    (siameseCoordsEquiv p hp).symm (⟨0, hp.pos⟩, ⟨0, hp.pos⟩) =
      (⟨0, hp.pos⟩, ⟨p / 2, Nat.div_lt_self hp.pos one_lt_two⟩) := by
  ext
  · rw [siameseCoordsEquiv_symm_apply_fst_val]
    simp [Nat.mod_self]
  · rw [siameseCoordsEquiv_symm_apply_snd_val]
    dsimp only
    have hsum : 0 + p - 0 + p / 2 = p + p / 2 := by omega
    rw [hsum, Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (Nat.div_lt_self hp.pos one_lt_two)

private theorem siameseCoordsEquiv_upperRight {p : ℕ} (hp : Odd p) (r c : Fin p) :
    siameseCoordsEquiv p hp
        (⟨(r.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩,
          ⟨(c.val + 1) % p, Nat.mod_lt _ hp.pos⟩) =
      ((siameseCoordsEquiv p hp (r, c)).1,
        ⟨((siameseCoordsEquiv p hp (r, c)).2.val + 1) % p, Nat.mod_lt _ hp.pos⟩) := by
  obtain ⟨r, hr⟩ := r
  obtain ⟨c, hc⟩ := c
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hle : 1 ≤ r + p := by omega
  ext
  · simp only [siameseCoordsEquiv_apply_fst_val]
    apply mod_eq_mod_of_zmod_eq hp.pos
    push_cast
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hle]
    push_cast
    rw [ZMod.natCast_self]
    ring
  · simp only [siameseCoordsEquiv_apply_snd_val]
    apply mod_eq_mod_of_zmod_eq hp.pos
    push_cast
    rw [ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hle]
    push_cast
    rw [ZMod.natCast_self]
    ring

private theorem siameseCoordsEquiv_down {p : ℕ} (hp : Odd p) (r c : Fin p) :
    siameseCoordsEquiv p hp (⟨(r.val + 1) % p, Nat.mod_lt _ hp.pos⟩, c) =
      (⟨((siameseCoordsEquiv p hp (r, c)).1.val + 1) % p, Nat.mod_lt _ hp.pos⟩,
        ⟨((siameseCoordsEquiv p hp (r, c)).2.val + 1) % p, Nat.mod_lt _ hp.pos⟩) := by
  obtain ⟨r, hr⟩ := r
  obtain ⟨c, hc⟩ := c
  have : NeZero p := ⟨hp.pos.ne'⟩
  ext
  · simp only [siameseCoordsEquiv_apply_fst_val]
    apply mod_eq_mod_of_zmod_eq hp.pos
    push_cast
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    push_cast
    ring
  · simp only [siameseCoordsEquiv_apply_snd_val]
    apply mod_eq_mod_of_zmod_eq hp.pos
    push_cast
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    push_cast
    ring

private theorem siameseCoordsEquiv_topRight_iff {p : ℕ} (hp : Odd p) (q : Fin p) :
    let rc := (siameseCoordsEquiv p hp).symm (q, ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩)
    rc.1.val = 0 ↔ rc.2.val + 1 = p := by
  obtain ⟨q, hq⟩ := q
  intro rc
  have hodd := odd_two_mul_div_two_add_one hp
  have hr_eq : rc.1.val = 0 ↔ q = p / 2 := by
    have hval : rc.1.val = (2 * q + p - (p - 1)) % p :=
      siameseCoordsEquiv_symm_apply_fst_val p hp ⟨q, hq⟩ ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
    have hsub : 2 * q + p - (p - 1) = 2 * q + 1 := by omega
    rw [hval, hsub]
    constructor
    · intro h0
      have hdvd : p ∣ 2 * q + 1 := Nat.dvd_of_mod_eq_zero h0
      rcases hdvd with ⟨m, hm⟩
      have hpos : 0 < m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp at hm
        · exact Nat.pos_of_ne_zero hm0
      have hm_lt : m < 2 := by nlinarith
      have hm1 : m = 1 := by omega
      rw [hm1, mul_one] at hm
      omega
    · intro hqp
      rw [hqp, hodd, Nat.mod_self]
  have hc_eq : rc.2.val + 1 = p ↔ q = p / 2 := by
    have hval : rc.2.val = (p - 1 + p - q + p / 2) % p :=
      siameseCoordsEquiv_symm_apply_snd_val p hp ⟨q, hq⟩ ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩
    constructor
    · intro hcp
      let S := p - 1 + p - q + p / 2
      have hmod : S % p = p - 1 := by dsimp only [S]; omega
      have hdm := Nat.div_add_mod S p
      rw [hmod] at hdm
      have hS_ge : p ≤ S := by dsimp only [S]; omega
      have hS_lt : S < 2 * p + (p - 1) := by dsimp only [S]; omega
      have hdiv1 : S / p = 1 := by
        rcases Nat.lt_trichotomy (S / p) 1 with h0 | h1 | h2
        · rw [Nat.lt_one_iff.mp h0, mul_zero, zero_add] at hdm
          omega
        · exact h1
        · have hmul : 2 * p ≤ p * (S / p) := by nlinarith
          omega
      rw [hdiv1, mul_one] at hdm
      dsimp only [S] at hdm
      omega
    · intro hqp
      rw [hval, hqp]
      have h1 : p - 1 + p - p / 2 + p / 2 = p + (p - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]
      omega
  exact hr_eq.trans hc_eq.symm

/-- Inductive characterization of `PaperLib.Matrix.siameseProcState`: for every odd `p`,
`1 ≤ aMin`, and step `k < p ^ 2`, the cursor sits at `(siameseCoordsEquiv p hp).symm (k / p, k % p)`
and the grid
contains `aMin + siameseIndex p r c` at all cells with `siameseIndex p r c ≤ k` and `0`
elsewhere. -/
theorem siameseProcState_spec {p aMin : ℕ} (hp : Odd p) (ha : 1 ≤ aMin) :
    ∀ k (hk : k < p ^ 2),
      let st := siameseProcState p aMin hp.pos k
      (st.row, st.col) =
          (siameseCoordsEquiv p hp).symm
            (⟨k / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hk)⟩,
             ⟨k % p, Nat.mod_lt _ hp.pos⟩) ∧
        ∀ r c : Fin p, st.grid r c = if siameseIndex p r c ≤ k then aMin + siameseIndex p r c else 0
  | 0, hk => by
    have h0 : ((⟨0 / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hk)⟩ : Fin p),
        (⟨0 % p, Nat.mod_lt _ hp.pos⟩ : Fin p)) = (⟨0, hp.pos⟩, ⟨0, hp.pos⟩) := by
      ext <;> simp
    have h00 := siameseCoordsEquiv_symm_zero_zero hp
    have hr0 : (⟨0, hp.pos⟩ : Fin p) =
        ((siameseCoordsEquiv p hp).symm (⟨0, hp.pos⟩, ⟨0, hp.pos⟩)).1 :=
      (congrArg Prod.fst h00).symm
    have hc0 : (⟨p / 2, Nat.div_lt_self hp.pos one_lt_two⟩ : Fin p) =
        ((siameseCoordsEquiv p hp).symm (⟨0, hp.pos⟩, ⟨0, hp.pos⟩)).2 :=
      (congrArg Prod.snd h00).symm
    refine ⟨?_, fun r c ↦ ?_⟩
    · dsimp only [siameseProcState]
      rw [h0, h00]
    · dsimp only [siameseProcState, of_apply]
      have hidx0 : (r = ⟨0, hp.pos⟩ ∧ c = ⟨p / 2, Nat.div_lt_self hp.pos one_lt_two⟩) ↔
          siameseIndex p r c ≤ 0 := by
        constructor
        · rintro ⟨rfl, rfl⟩
          rw [hr0, hc0, siameseIndex_symm hp ⟨0, hp.pos⟩ ⟨0, hp.pos⟩]
          simp
        · intro hle
          have heq0 : siameseIndex p r c = 0 := Nat.eq_zero_of_le_zero hle
          have hinj : (r, c) = (siameseCoordsEquiv p hp).symm (⟨0, hp.pos⟩, ⟨0, hp.pos⟩) := by
            apply siameseIndex_injective hp
            dsimp only
            rw [siameseIndex_symm hp ⟨0, hp.pos⟩ ⟨0, hp.pos⟩, heq0]
            simp
          rw [h00] at hinj
          exact Prod.mk.inj hinj
      split_ifs with h1 h2 h2
      · have h0' : siameseIndex p r c = 0 := Nat.eq_zero_of_le_zero (hidx0.mp h1)
        rw [h0', add_zero]
      · exact False.elim (h2 (hidx0.mp h1))
      · exact False.elim (h1 (hidx0.mpr h2))
      · rfl
  | k + 1, hk => by
    have hk_lt : k < p ^ 2 := Nat.lt_of_succ_lt hk
    obtain ⟨hpos, hgrid⟩ := siameseProcState_spec hp ha k hk_lt
    let qk : Fin p := ⟨k / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hk_lt)⟩
    let sk : Fin p := ⟨k % p, Nat.mod_lt _ hp.pos⟩
    let qk1 : Fin p := ⟨(k + 1) / p, (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hk)⟩
    let sk1 : Fin p := ⟨(k + 1) % p, Nat.mod_lt _ hp.pos⟩
    let st := siameseProcState p aMin hp.pos k
    have hpos' : (st.row, st.col) = (siameseCoordsEquiv p hp).symm (qk, sk) := hpos
    have hcoords : siameseCoordsEquiv p hp (st.row, st.col) = (qk, sk) := by
      rw [hpos', (siameseCoordsEquiv p hp).apply_symm_apply]
    let ur_r : Fin p := ⟨(st.row.val + p - 1) % p, Nat.mod_lt _ hp.pos⟩
    let ur_c : Fin p := ⟨(st.col.val + 1) % p, Nat.mod_lt _ hp.pos⟩
    have hur_coords : siameseCoordsEquiv p hp (ur_r, ur_c) =
        (qk, ⟨(sk.val + 1) % p, Nat.mod_lt _ hp.pos⟩) := by
      have h := siameseCoordsEquiv_upperRight hp st.row st.col
      simpa [ur_r, ur_c, hcoords] using h
    have hur_idx : siameseIndex p ur_r ur_c = p * qk.val + (sk.val + 1) % p := by
      rw [siameseIndex_eq_siameseCoordsEquiv hp, hur_coords]
    have hstep_pos : siameseNextPos hp.pos st.grid st.row st.col =
        (siameseCoordsEquiv p hp).symm (qk1, sk1) := by
      have hsk_cases : k % p + 1 < p ∨ k % p + 1 = p := by
        have := Nat.mod_lt k hp.pos; omega
      rcases hsk_cases with hsk_lt | hsk_eq
      · have hmod_sk : (sk.val + 1) % p = k % p + 1 := Nat.mod_eq_of_lt hsk_lt
        have hur_k1 : siameseIndex p ur_r ur_c = k + 1 := by
          rw [hur_idx, hmod_sk]
          dsimp only [qk]
          have hdm := Nat.div_add_mod k p
          omega
        have hur_empty : st.grid ur_r ur_c = 0 := by
          rw [hgrid ur_r ur_c, hur_k1]
          split_ifs with h
          · omega
          · rfl
        have hnot_tr : ¬ (st.row.val = 0 ∧ st.col.val + 1 = p) := by
          rintro ⟨h0, hcp⟩
          have hlast_r : st.row = ⟨0, hp.pos⟩ := Fin.ext h0
          have hlast_c : st.col = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ :=
            Fin.ext (by dsimp only; omega)
          have h2 : (siameseCoordsEquiv p hp (st.row, st.col)).2.val = p - 1 := by
            rw [hlast_r, hlast_c, siameseCoordsEquiv_apply_snd_val]
            have : 0 + 2 * (p - 1) + 1 = p + (p - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos Nat.one_pos)]
          rw [hcoords] at h2
          change k % p = p - 1 at h2
          omega
        have hmod_eq : siameseNextPos hp.pos st.grid st.row st.col = (ur_r, ur_c) := by
          rw [siameseNextPos_eq_modular hp.pos st.grid st.row st.col
            (fun h ↦ False.elim (h hur_empty))]
          split_ifs with h
          · rcases h with h | h
            · exact absurd h hnot_tr
            · exact absurd hur_empty h
          · rfl
        have hdiv1 : (k + 1) / p = k / p := by
          conv_lhs => rw [← Nat.div_add_mod k p, add_assoc]
          rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hsk_lt, add_zero]
        have hmod1 : (k + 1) % p = k % p + 1 := by
          conv_lhs => rw [← Nat.div_add_mod k p, add_assoc]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsk_lt]
        have hqsk1 : (qk1, sk1) = (qk, ⟨(sk.val + 1) % p, Nat.mod_lt _ hp.pos⟩) := by
          ext <;> dsimp only [qk1, sk1, qk, sk]
          · exact hdiv1
          · rw [hmod1, hmod_sk]
        rw [hmod_eq, ← (siameseCoordsEquiv p hp).symm_apply_apply (ur_r, ur_c), hur_coords,
          ← hqsk1]
      · have hsk_val : k % p = p - 1 := by omega
        have hmod_sk : (sk.val + 1) % p = 0 := by
          change (k % p + 1) % p = 0
          rw [hsk_eq, Nat.mod_self]
        have hur_le : siameseIndex p ur_r ur_c ≤ k := by
          rw [hur_idx, hmod_sk, add_zero]
          dsimp only [qk]
          have hdm := Nat.div_add_mod k p
          omega
        have hur_occ : st.grid ur_r ur_c ≠ 0 := by
          rw [hgrid ur_r ur_c]
          split_ifs; omega
        have htr_iff : st.row.val = 0 ↔ st.col.val + 1 = p := by
          have hsk_fin : sk = ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := Fin.ext hsk_val
          have hrc_eq : (st.row, st.col) =
              (siameseCoordsEquiv p hp).symm (qk, ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩) := by
            rw [hpos', hsk_fin]
          have hiff := siameseCoordsEquiv_topRight_iff hp qk
          simpa [← hrc_eq] using hiff
        have hmod_cond : st.grid ur_r ur_c ≠ 0 →
            (st.row.val = 0 ∧ st.col.val + 1 = p) ∨ (st.row.val ≠ 0 ∧ st.col.val + 1 < p) := by
          intro _
          by_cases h0 : st.row.val = 0
          · exact Or.inl ⟨h0, htr_iff.mp h0⟩
          · refine Or.inr ⟨h0, ?_⟩
            have hle := st.col.isLt
            by_contra hge
            have hcp : st.col.val + 1 = p := by omega
            exact h0 (htr_iff.mpr hcp)
        have hmod_eq : siameseNextPos hp.pos st.grid st.row st.col =
            (⟨(st.row.val + 1) % p, Nat.mod_lt _ hp.pos⟩, st.col) := by
          rw [siameseNextPos_eq_modular hp.pos st.grid st.row st.col hmod_cond]
          split_ifs with h
          · rfl
          · exact absurd (Or.inr hur_occ) h
        have hk1_eq : k + 1 = p * (k / p + 1) := by
          have hdm := Nat.div_add_mod k p
          rw [hsk_val] at hdm
          have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
          calc
            k + 1 = p * (k / p) + (p - 1) + 1 := by rw [hdm]
            _ = p * (k / p) + (p - 1 + 1) := by ring
            _ = p * (k / p) + p := by rw [hp1]
            _ = p * (k / p + 1) := by ring
        have hqk_lt : qk.val + 1 < p := by
          change k / p + 1 < p
          have hlt_mul : p * (k / p + 1) < p * p := by
            rw [← hk1_eq, ← sq]; exact hk
          exact Nat.lt_of_mul_lt_mul_left hlt_mul
        have hdiv1 : (k + 1) / p = qk.val + 1 := by
          change (k + 1) / p = k / p + 1
          rw [hk1_eq, Nat.mul_div_right _ hp.pos]
        have hmod1 : (k + 1) % p = 0 := by
          rw [hk1_eq, Nat.mul_mod_right]
        have hdown := siameseCoordsEquiv_down hp st.row st.col
        have hdown' : siameseCoordsEquiv p hp
              (⟨(st.row.val + 1) % p, Nat.mod_lt _ hp.pos⟩, st.col) = (qk1, sk1) := by
          rw [hdown, hcoords]
          ext <;> dsimp only [qk1, sk1]
          · rw [Nat.mod_eq_of_lt hqk_lt, hdiv1]
          · rw [hmod_sk, hmod1]
        rw [hmod_eq, ← hdown', (siameseCoordsEquiv p hp).symm_apply_apply]
    refine ⟨?_, fun r c ↦ ?_⟩
    · dsimp only [siameseProcState, siameseStep]
      exact hstep_pos
    · dsimp only [siameseProcState, siameseStep, of_apply]
      rw [hstep_pos]
      have hid_k1 : (r = ((siameseCoordsEquiv p hp).symm (qk1, sk1)).1 ∧
            c = ((siameseCoordsEquiv p hp).symm (qk1, sk1)).2) ↔
          siameseIndex p r c = k + 1 := by
        have hidx_eq : siameseIndex p ((siameseCoordsEquiv p hp).symm (qk1, sk1)).1
            ((siameseCoordsEquiv p hp).symm (qk1, sk1)).2 = k + 1 := by
          rw [siameseIndex_symm hp qk1 sk1]
          exact Nat.div_add_mod (k + 1) p
        constructor
        · rintro ⟨rfl, rfl⟩; exact hidx_eq
        · intro heq
          have hinj : (r, c) = (siameseCoordsEquiv p hp).symm (qk1, sk1) :=
            siameseIndex_injective hp (heq.trans hidx_eq.symm)
          exact Prod.mk.inj hinj
      split_ifs with h1 h2 h2
      · rw [hid_k1.mp h1]
      · have heq := hid_k1.mp h1
        omega
      · rw [hgrid r c]
        have hne : siameseIndex p r c ≠ k + 1 := fun heq ↦ h1 (hid_k1.mpr heq)
        have hle_k : siameseIndex p r c ≤ k := by omega
        split_ifs
        · rfl
      · rw [hgrid r c]
        split_ifs with h3
        · omega
        · rfl

/-- For every odd `p` and `1 ≤ aMin`, the procedural De La Loubère matrix equals the shifted
closed-form modular Siamese matrix `PaperLib.Matrix.siameseShiftedMatrix p aMin`. -/
theorem siameseProc_eq_siameseShiftedMatrix {p aMin : ℕ} (hp : Odd p) (ha : 1 ≤ aMin) :
    siameseProc p aMin = siameseShiftedMatrix p aMin := by
  have hsq : p ^ 2 - 1 < p ^ 2 := Nat.sub_lt (pow_pos hp.pos 2) Nat.one_pos
  have hgrid := (siameseProcState_spec hp ha (p ^ 2 - 1) hsq).2
  ext r c
  rw [siameseProc]
  split_ifs with hpos
  · rw [hgrid r c, siameseShiftedMatrix_apply, siameseMatrix_eq_siameseIndex_add_one]
    have hle : siameseIndex p r c ≤ p ^ 2 - 1 := Nat.le_pred_of_lt (siameseIndex_lt_sq hp.pos r c)
    split_ifs
    omega
  · exact absurd hp.pos hpos

/-- For every odd `p` and `1 ≤ aMin`, the procedural De La Loubère matrix
`PaperLib.Matrix.siameseProc p aMin` is a shifted normal magic square of order `p` with minimum
entry `aMin`. -/
theorem isShiftedMagicSquare_siameseProc {p aMin : ℕ} (hp : Odd p) (ha : 1 ≤ aMin) :
    IsShiftedMagicSquare (siameseProc p aMin) aMin := by
  rw [siameseProc_eq_siameseShiftedMatrix hp ha]
  exact isShiftedMagicSquare_siameseShiftedMatrix hp ha

/-- For every odd `p`, `PaperLib.Matrix.siameseProc p 1` is a normal magic square of order `p`. -/
theorem isNormalMagicSquare_siameseProc {p : ℕ} (hp : Odd p) :
    IsNormalMagicSquare (siameseProc p 1) :=
  isShiftedMagicSquare_siameseProc hp le_rfl

end Procedural

/-! ### Small-order evaluations and sanity checks -/

section Examples

/-- At order `1`, `PaperLib.Matrix.siameseMatrix 1` is the unique `1 × 1` normal magic square
`![![1]]`. -/
theorem siameseMatrix_one_eq : siameseMatrix 1 = of ![![1]] := by
  ext i j
  fin_cases i; fin_cases j; decide

/-- At order `3`, `PaperLib.Matrix.siameseMatrix 3` is `![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]]`. -/
theorem siameseMatrix_three_eq :
    siameseMatrix 3 = of ![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `PaperLib.Matrix.siameseMatrix 3` equals `PaperLib.Matrix.loShuMatrix` with rows reversed. -/
theorem siameseMatrix_three_eq_loShu_rev :
    siameseMatrix 3 = loShuMatrix.submatrix Fin.revPerm id := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- At order `3` with `aMin = 1`, `PaperLib.Matrix.siameseProc 3 1` produces
`![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]]`. -/
theorem siameseProc_three_one_eq :
    siameseProc 3 1 = of ![![8, 1, 6], ![3, 5, 7], ![4, 9, 2]] := by
  rw [siameseProc_eq_siameseShiftedMatrix (by decide) le_rfl, siameseShiftedMatrix_one,
    siameseMatrix_three_eq]

/-- At order `5`, `PaperLib.Matrix.siameseMatrix 5` reproduces De La Loubère's classical `5 × 5`
normal magic square with magic constant `65`. -/
theorem siameseMatrix_five_eq :
    siameseMatrix 5 =
      of ![![17, 24, 1, 8, 15], ![23, 5, 7, 14, 16], ![4, 6, 13, 20, 22],
        ![10, 12, 19, 21, 3], ![11, 18, 25, 2, 9]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Order-`5` sanity theorem: `PaperLib.Matrix.siameseMatrix 5` is a normal magic square. -/
theorem isNormalMagicSquare_siameseMatrix_five : IsNormalMagicSquare (siameseMatrix 5) :=
  isNormalMagicSquare_siameseMatrix (by decide)

/-- Order-`9` sanity theorem (demonstrating `3 ∣ p`): `PaperLib.Matrix.siameseMatrix 9` is a normal
magic square. -/
theorem isNormalMagicSquare_siameseMatrix_nine : IsNormalMagicSquare (siameseMatrix 9) :=
  isNormalMagicSquare_siameseMatrix (by decide)

end Examples

end PaperLib.Matrix
