module

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirror-Symmetric Signals and Real/Imaginary Phase Factorization under Unitary DFT

This module develops 1D and 2D mirror-symmetry decompositions for real discrete signals under
the unitary discrete Fourier transform (`Matrix.unitaryDFT1D` and `Matrix.unitaryDFT2D`) on
`Fin (2 * M)` and `Fin (2 * M₁) × Fin (2 * M₂)`:

1. **Even/odd mirror symmetry (`PaperLib.SymmetricDFT.MirrorParity`,
   `PaperLib.SymmetricDFT.IsMirrorSymmetric1D`)**:
   a signal `f : Fin N → ℝ` has `MirrorParity.even` symmetry if `f j = f (Fin.rev j)` for all
   `j`, and `MirrorParity.odd` symmetry if `f j = -f (Fin.rev j)` for all `j`. Mirror extension
   (`mirrorExtend1D`) extends any half-domain vector `g : Fin M → ℝ` to a full-domain vector
   on `Fin (2 * M)` of prescribed parity.
2. **1D symmetric DFT phase-factorization (`PaperLib.SymmetricDFT.unitaryDFT1D_mirrorSymmetric`)**:
   for `N = 2 * M` (`M ≥ 1`), an even-symmetric signal has unitary DFT
   `f̂ k = e^{i π k / N} · (2 / √N) ∑_{j=0}^{M-1} f j cos(π (2j + 1) k / N)`,
   while an odd-symmetric signal has unitary DFT
   `f̂ k = e^{i (π k / N - π / 2)} · (2 / √N) ∑_{j=0}^{M-1} f j sin(π (2j + 1) k / N)`
   (note: `e^{i (π k / N - π / 2)} = -i e^{i π k / N}`). In particular, defining the exact
   characteristic phase `mirrorPhaseAngle parity N k`:
   - `MirrorParity.even`: `π * k / N`,
   - `MirrorParity.odd`: `π * k / N - π / 2`,
   the rotated coefficient `f̂ k / exp(I * mirrorPhaseAngle parity N k)` is real for every `k`.
3. **2D tensor-product mirror symmetry (`PaperLib.SymmetricDFT.IsMirrorSymmetric2D`)**:
   mirror parity `(p₁, p₂) : MirrorParity × MirrorParity` along the two grid axes (modeling the
   `EE` and `OO` strain-component symmetries in mixed uniform boundary condition homogenization),
   2D mirror extension `mirrorExtend2D`, and the exact 2D separable phase factorization
   `unitaryDFT2D_mirrorSymmetric` showing that `f̂ (k₁, k₂) / exp(I * (β₁(k₁) + β₂(k₂)))` is real.
4. **Non-degenerate witnesses**: explicit calculations on `Fin 4` and `Fin 4 × Fin 4` confirming
   both even and odd 1D/2D real-line factorizations, and a counterexample demonstrating that
   the naive odd phase `-π k / N` fails to produce a real ratio for generic odd vectors.

## Main definitions

- `PaperLib.SymmetricDFT.MirrorParity`, `PaperLib.SymmetricDFT.mirrorPhaseAngle`,
  `PaperLib.SymmetricDFT.mirrorPhaseFactor`, `PaperLib.SymmetricDFT.mirrorPhaseFactor2D`
- `PaperLib.SymmetricDFT.IsMirrorSymmetric1D`, `PaperLib.SymmetricDFT.mirrorExtend1D`,
  `PaperLib.SymmetricDFT.mirrorTrig`, `PaperLib.SymmetricDFT.mirrorReducedCoeff1D`
- `PaperLib.SymmetricDFT.IsMirrorSymmetric2D`, `PaperLib.SymmetricDFT.mirrorExtend2D`,
  `PaperLib.SymmetricDFT.mirrorReducedCoeff2D`

## Main results

- `PaperLib.SymmetricDFT.isMirrorSymmetric1D_mirrorExtend1D`,
  `PaperLib.SymmetricDFT.isMirrorSymmetric1D_iff_eq_mirrorExtend1D`,
  `PaperLib.SymmetricDFT.isMirrorSymmetric2D_mirrorExtend2D`
- `PaperLib.SymmetricDFT.unitaryDFT1D_evenSymmetric`,
  `PaperLib.SymmetricDFT.unitaryDFT1D_oddSymmetric`,
  `PaperLib.SymmetricDFT.unitaryDFT1D_mirrorSymmetric`,
  `PaperLib.SymmetricDFT.im_unitaryDFT1D_div_phase_eq_zero`,
  `PaperLib.SymmetricDFT.norm_unitaryDFT1D_mirrorSymmetric`
- `PaperLib.SymmetricDFT.unitaryDFT2D_mirrorSymmetric`,
  `PaperLib.SymmetricDFT.im_unitaryDFT2D_div_phase_eq_zero`

## References

- N. Ahmed, T. Natarajan, and K. R. Rao, *Discrete Cosine Transform*, IEEE Trans. Comput.
  **C-23** (1974), no. 1, 90–93, DOI `10.1109/t-c.1974.223784`.
- G. Strang, *The Discrete Cosine Transform*, SIAM Rev. **41** (1999), no. 1, 135–147,
  DOI `10.1137/s0036144598336745`.
- D. W. Kammler, *A First Course in Fourier Analysis*, Cambridge University Press, 2008,
  DOI `10.1017/cbo9780511619700`.
-/

public section

open scoped BigOperators Matrix Real

namespace PaperLib.SymmetricDFT

/-! ### 1. Mirror Parity and Characteristic Phase Angles -/

section ParityAndPhase

/-- Mirror symmetry parity along a discrete axis: `even` ($f_j = f_{N-1-j}$) or `odd`
($f_j = -f_{N-1-j}$). -/
inductive MirrorParity : Type
  | even
  | odd
  deriving DecidableEq, Repr

/-- Sign multiplier associated with `MirrorParity`: $+1$ for `even`, $-1$ for `odd`. -/
def MirrorParity.sign : MirrorParity → ℝ
  | .even => 1
  | .odd => -1

@[simp]
lemma MirrorParity.sign_even : MirrorParity.even.sign = 1 := by rfl

@[simp]
lemma MirrorParity.sign_odd : MirrorParity.odd.sign = -1 := by rfl

@[simp]
lemma MirrorParity.sign_sq (p : MirrorParity) : p.sign ^ 2 = 1 := by
  cases p <;> norm_num [MirrorParity.sign]

/-- Exact characteristic phase angle $\beta_k$ for a mirror-symmetric $N$-point signal under
`Matrix.unitaryDFT1D N`: $\pi k / N$ for `even` parity, and $\pi k / N - \pi / 2$ for `odd`
parity. -/
noncomputable def mirrorPhaseAngle (p : MirrorParity) (N : ℕ) (k : ℕ) : ℝ :=
  match p with
  | .even => Real.pi * (k : ℝ) / (N : ℝ)
  | .odd => Real.pi * (k : ℝ) / (N : ℝ) - Real.pi / 2

lemma mirrorPhaseAngle_def (p : MirrorParity) (N k : ℕ) :
    mirrorPhaseAngle p N k = match p with
      | .even => Real.pi * (k : ℝ) / (N : ℝ)
      | .odd => Real.pi * (k : ℝ) / (N : ℝ) - Real.pi / 2 := by
  rfl

@[simp, grind =]
lemma mirrorPhaseAngle_even (N k : ℕ) :
    mirrorPhaseAngle .even N k = Real.pi * (k : ℝ) / (N : ℝ) := by
  rfl

@[simp, grind =]
lemma mirrorPhaseAngle_odd (N k : ℕ) :
    mirrorPhaseAngle .odd N k = Real.pi * (k : ℝ) / (N : ℝ) - Real.pi / 2 := by
  rfl

/-- Unitary characteristic phase factor $\exp(i \beta_k) \in S^1 \subset \mathbb{C}$. -/
noncomputable def mirrorPhaseFactor (p : MirrorParity) (N k : ℕ) : ℂ :=
  Complex.exp (Complex.I * (mirrorPhaseAngle p N k : ℂ))

lemma mirrorPhaseFactor_def (p : MirrorParity) (N k : ℕ) :
    mirrorPhaseFactor p N k = Complex.exp (Complex.I * (mirrorPhaseAngle p N k : ℂ)) := by
  rfl

@[grind =]
lemma mirrorPhaseFactor_apply (p : MirrorParity) (N k : ℕ) :
    mirrorPhaseFactor p N k = Complex.exp (Complex.I * (mirrorPhaseAngle p N k : ℂ)) := by
  rfl

/-- Every `mirrorPhaseFactor` is nonzero. -/
lemma mirrorPhaseFactor_ne_zero (p : MirrorParity) (N k : ℕ) :
    mirrorPhaseFactor p N k ≠ 0 :=
  Complex.exp_ne_zero _

/-- Every `mirrorPhaseFactor` has unit modulus. -/
lemma norm_mirrorPhaseFactor (p : MirrorParity) (N k : ℕ) :
    ‖mirrorPhaseFactor p N k‖ = 1 := by
  rw [mirrorPhaseFactor_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The odd phase factor satisfies $\exp(i(\pi k / N - \pi / 2)) = -i \exp(i \pi k / N)$. -/
lemma mirrorPhaseFactor_odd_eq (N k : ℕ) :
    mirrorPhaseFactor .odd N k = (-Complex.I) * mirrorPhaseFactor .even N k := by
  rw [mirrorPhaseFactor_def, mirrorPhaseFactor_def, mirrorPhaseAngle_odd, mirrorPhaseAngle_even,
    Complex.ofReal_sub, mul_sub, Complex.exp_sub]
  have hpi : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi : ℂ) / 2) * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
  ring

end ParityAndPhase

/-! ### 2. 1D Mirror Symmetry and Mirror Extension -/

section Mirror1D

/-- A real signal `f : Fin N → ℝ` has 1D mirror symmetry of parity `p` when
`f j = p.sign * f (Fin.rev j)` for all `j : Fin N`. -/
def IsMirrorSymmetric1D (p : MirrorParity) {N : ℕ} (f : Fin N → ℝ) : Prop :=
  ∀ j : Fin N, f j = p.sign * f (Fin.rev j)

lemma isMirrorSymmetric1D_def (p : MirrorParity) {N : ℕ} (f : Fin N → ℝ) :
    IsMirrorSymmetric1D p f = ∀ j : Fin N, f j = p.sign * f (Fin.rev j) := by
  rfl

@[grind =]
lemma isMirrorSymmetric1D_iff (p : MirrorParity) {N : ℕ} (f : Fin N → ℝ) :
    IsMirrorSymmetric1D p f ↔ ∀ j : Fin N, f j = p.sign * f (Fin.rev j) :=
  Iff.rfl

lemma isMirrorSymmetric1D_even_iff {N : ℕ} (f : Fin N → ℝ) :
    IsMirrorSymmetric1D .even f ↔ ∀ j : Fin N, f j = f (Fin.rev j) := by
  simp [isMirrorSymmetric1D_iff]

lemma isMirrorSymmetric1D_odd_iff {N : ℕ} (f : Fin N → ℝ) :
    IsMirrorSymmetric1D .odd f ↔ ∀ j : Fin N, f j = -f (Fin.rev j) := by
  simp [isMirrorSymmetric1D_iff]

lemma isMirrorSymmetric1D_zero (p : MirrorParity) (N : ℕ) :
    IsMirrorSymmetric1D p (0 : Fin N → ℝ) := fun _ ↦ by simp

lemma IsMirrorSymmetric1D.add {p : MirrorParity} {N : ℕ} {f g : Fin N → ℝ}
    (hf : IsMirrorSymmetric1D p f) (hg : IsMirrorSymmetric1D p g) :
    IsMirrorSymmetric1D p (f + g) := fun j ↦ by
  simp only [Pi.add_apply]
  rw [hf j, hg j]
  ring

lemma IsMirrorSymmetric1D.smul {p : MirrorParity} {N : ℕ} (c : ℝ) {f : Fin N → ℝ}
    (hf : IsMirrorSymmetric1D p f) : IsMirrorSymmetric1D p (c • f) := fun j ↦ by
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf j]
  ring

/-- Mirror-extend a half-domain signal `g : Fin M → ℝ` to a full-domain signal on `Fin (2 * M)`
with prescribed parity `p`: `g j` for `j < M`, and `p.sign * g (Fin.rev j)` on the second half. -/
def mirrorExtend1D (p : MirrorParity) {M : ℕ} (g : Fin M → ℝ) : Fin (2 * M) → ℝ :=
  fun j ↦
    if h : j.val < M then g ⟨j.val, h⟩
    else p.sign * g ⟨2 * M - 1 - j.val, by omega⟩

lemma mirrorExtend1D_def (p : MirrorParity) {M : ℕ} (g : Fin M → ℝ) :
    mirrorExtend1D p g =
      fun j ↦
        if h : j.val < M then g ⟨j.val, h⟩
        else p.sign * g ⟨2 * M - 1 - j.val, by omega⟩ := by
  rfl

@[simp, grind =]
lemma mirrorExtend1D_apply_lt (p : MirrorParity) {M : ℕ} (g : Fin M → ℝ) (j : Fin (2 * M))
    (hj : j.val < M) :
    mirrorExtend1D p g j = g ⟨j.val, hj⟩ := by
  dsimp only [mirrorExtend1D]
  split_ifs
  rfl

lemma mirrorExtend1D_apply_ge (p : MirrorParity) {M : ℕ} (g : Fin M → ℝ) (j : Fin (2 * M))
    (hj : M ≤ j.val) :
    mirrorExtend1D p g j = p.sign * g ⟨2 * M - 1 - j.val, by omega⟩ := by
  dsimp only [mirrorExtend1D]
  split_ifs with h
  · exact absurd h (not_lt.mpr hj)
  · rfl

/-- Every mirror extension `mirrorExtend1D p g` satisfies `IsMirrorSymmetric1D p`. -/
theorem isMirrorSymmetric1D_mirrorExtend1D (p : MirrorParity) {M : ℕ} (g : Fin M → ℝ) :
    IsMirrorSymmetric1D p (mirrorExtend1D p g) := by
  intro j
  have hrev : (Fin.rev j).val = 2 * M - 1 - j.val := by
    rw [Fin.val_rev]; omega
  by_cases hj : j.val < M
  · have hrev_ge : M ≤ (Fin.rev j).val := by omega
    rw [mirrorExtend1D_apply_lt p g j hj, mirrorExtend1D_apply_ge p g (Fin.rev j) hrev_ge]
    have hidx : (⟨2 * M - 1 - (Fin.rev j).val, by omega⟩ : Fin M) = ⟨j.val, hj⟩ := by
      ext; dsimp only; omega
    rw [hidx, ← mul_assoc, ← sq, p.sign_sq, one_mul]
  · have hj_ge : M ≤ j.val := not_lt.mp hj
    have hrev_lt : (Fin.rev j).val < M := by omega
    rw [mirrorExtend1D_apply_ge p g j hj_ge, mirrorExtend1D_apply_lt p g (Fin.rev j) hrev_lt]
    have hidx : (⟨(Fin.rev j).val, hrev_lt⟩ : Fin M) = ⟨2 * M - 1 - j.val, by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx]

/-- On `Fin (2 * M)`, a signal `f` satisfies `IsMirrorSymmetric1D p f` iff it equals the mirror
extension of its first-half restriction. -/
theorem isMirrorSymmetric1D_iff_eq_mirrorExtend1D (p : MirrorParity) {M : ℕ}
    (f : Fin (2 * M) → ℝ) :
    IsMirrorSymmetric1D p f ↔
      f = mirrorExtend1D p (fun j : Fin M ↦ f ⟨j.val, by omega⟩) := by
  constructor
  · intro hf
    ext j
    by_cases hj : j.val < M
    · rw [mirrorExtend1D_apply_lt p _ j hj]
    · have hj_ge : M ≤ j.val := not_lt.mp hj
      rw [mirrorExtend1D_apply_ge p _ j hj_ge, hf j]
      have hrev : Fin.rev j = ⟨2 * M - 1 - j.val, by omega⟩ := by
        ext; rw [Fin.val_rev]; dsimp only; omega
      rw [hrev]
  · intro h
    rw [h]
    exact isMirrorSymmetric1D_mirrorExtend1D p _

end Mirror1D

/-! ### 3. 1D Symmetric DFT Phase Factorization -/

section SymmetricDFT1D

private lemma fin_two_mul_sum_halves {M : ℕ} {α : Type*} [AddCommMonoid α]
    (h : Fin (2 * M) → α) :
    (∑ j : Fin (2 * M), h j) =
      ∑ j : Fin M, (h ⟨j.val, by omega⟩ + h (Fin.rev ⟨j.val, by omega⟩)) := by
  let fIn : Fin M ⊕ Fin M → Fin (2 * M) :=
    Sum.elim (fun j : Fin M ↦ ⟨j.val, by omega⟩) (fun j : Fin M ↦ Fin.rev ⟨j.val, by omega⟩)
  let fOut : Fin (2 * M) → Fin M ⊕ Fin M := fun i ↦
    if hi : i.val < M then Sum.inl ⟨i.val, hi⟩
    else Sum.inr ⟨2 * M - 1 - i.val, by omega⟩
  let e : Fin M ⊕ Fin M ≃ Fin (2 * M) :=
    { toFun := fIn
      invFun := fOut
      left_inv := by
        rintro (j | j)
        · dsimp only [fIn, Sum.elim_inl, fOut]
          split_ifs with hlt
          · rfl
          · exact absurd j.isLt hlt
        · have hnot : ¬ (Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val < M := by
            rw [Fin.val_rev]; dsimp only; omega
          dsimp only [fIn, Sum.elim_inr, fOut]
          split_ifs
          congr 1; ext
          have hrev : (Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val = 2 * M - (j.val + 1) :=
            Fin.val_rev _
          dsimp only
          omega
      right_inv := by
        intro i
        dsimp only [fOut]
        split_ifs with hi
        · rfl
        · dsimp only [fIn, Sum.elim_inr]
          ext; rw [Fin.val_rev]; dsimp only; omega }
  rw [← Fintype.sum_equiv e (fun x ↦ h (e x)) h (fun _ ↦ rfl), Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  rfl

private lemma cos_sin_half_angle_add_exp_even (M : ℕ) [NeZero M] (j : Fin M) (k : Fin (2 * M)) :
    let N : ℕ := 2 * M
    let β : ℝ := Real.pi * (k.val : ℝ) / (N : ℝ)
    let θ : ℝ := Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) / (N : ℝ)
    Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ))) +
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
        (((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℕ) : ℂ) / (N : ℂ))) =
      (2 : ℂ) * Complex.exp (Complex.I * (β : ℂ)) * (Real.cos θ : ℂ) := by
  intro N β θ
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by dsimp [N]; have := NeZero.pos M; omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hrev_val : ((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℝ) = (N : ℝ) - 1 - (j.val : ℝ) := by
    rw [Fin.val_rev]
    have hlt : j.val + 1 ≤ N := by dsimp [N]; omega
    calc ((N - (j.val + 1) : ℕ) : ℝ)
        = (N : ℝ) - ((j.val + 1 : ℕ) : ℝ) := Nat.cast_sub hlt
      _ = (N : ℝ) - 1 - (j.val : ℝ) := by push_cast; ring
  have harg1 : -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) =
      Complex.I * (β : ℂ) - Complex.I * (θ : ℂ) := by
    dsimp [β, θ]
    push_cast
    field_simp [hN0C]
    ring
  have harg2 : -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
      (((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℕ) : ℂ) / (N : ℂ)) =
      -(2 * ↑Real.pi * Complex.I * (k.val : ℂ)) +
        (Complex.I * (β : ℂ) + Complex.I * (θ : ℂ)) := by
    have hrevC : (((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℕ) : ℂ) =
        (N : ℂ) - 1 - (j.val : ℂ) := by exact_mod_cast hrev_val
    rw [hrevC]
    dsimp [β, θ]
    push_cast
    field_simp [hN0C]
    ring
  have hper : Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ))) = 1 := by
    rw [show -(2 * ↑Real.pi * Complex.I * (k.val : ℂ)) =
      ((- (k.val : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [harg1, harg2, Complex.exp_add, hper, one_mul, Complex.exp_sub, Complex.exp_add]
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      (2 : ℂ) * (Real.cos θ : ℂ) := by
    rw [← Complex.exp_neg, show -(Complex.I * (θ : ℂ)) = (-θ : ℝ) * Complex.I by push_cast; ring,
      show Complex.I * (θ : ℂ) = (θ : ℝ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  calc Complex.exp (Complex.I * (β : ℂ)) / Complex.exp (Complex.I * (θ : ℂ)) +
        Complex.exp (Complex.I * (β : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))
      = Complex.exp (Complex.I * (β : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ)) + (Complex.exp (Complex.I * (θ : ℂ)))⁻¹) := by
          rw [div_eq_mul_inv]; ring
    _ = (2 : ℂ) * Complex.exp (Complex.I * (β : ℂ)) * (Real.cos θ : ℂ) := by
          rw [hcos]; ring

private lemma cos_sin_half_angle_sub_exp_odd (M : ℕ) [NeZero M] (j : Fin M) (k : Fin (2 * M)) :
    let N : ℕ := 2 * M
    let β : ℝ := Real.pi * (k.val : ℝ) / (N : ℝ) - Real.pi / 2
    let θ : ℝ := Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) / (N : ℝ)
    Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ))) -
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
        (((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℕ) : ℂ) / (N : ℂ))) =
      (2 : ℂ) * Complex.exp (Complex.I * (β : ℂ)) * (Real.sin θ : ℂ) := by
  intro N β θ
  have hN0 : (N : ℝ) ≠ 0 := by
    have : 0 < N := by dsimp [N]; have := NeZero.pos M; omega
    exact Nat.cast_ne_zero.mpr this.ne'
  have hN0C : (N : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hrev_val : ((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℝ) = (N : ℝ) - 1 - (j.val : ℝ) := by
    rw [Fin.val_rev]
    have hlt : j.val + 1 ≤ N := by dsimp [N]; omega
    calc ((N - (j.val + 1) : ℕ) : ℝ)
        = (N : ℝ) - ((j.val + 1 : ℕ) : ℝ) := Nat.cast_sub hlt
      _ = (N : ℝ) - 1 - (j.val : ℝ) := by push_cast; ring
  let β0 : ℝ := Real.pi * (k.val : ℝ) / (N : ℝ)
  have harg1 : -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) / (N : ℂ)) =
      Complex.I * (β0 : ℂ) - Complex.I * (θ : ℂ) := by
    dsimp [β0, θ]
    push_cast
    field_simp [hN0C]
    ring
  have harg2 : -(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
      (((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℕ) : ℂ) / (N : ℂ)) =
      -(2 * ↑Real.pi * Complex.I * (k.val : ℂ)) +
        (Complex.I * (β0 : ℂ) + Complex.I * (θ : ℂ)) := by
    have hrevC : (((Fin.rev ⟨j.val, by omega⟩ : Fin N).val : ℕ) : ℂ) =
        (N : ℂ) - 1 - (j.val : ℂ) := by exact_mod_cast hrev_val
    rw [hrevC]
    dsimp [β0, θ]
    push_cast
    field_simp [hN0C]
    ring
  have hper : Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ))) = 1 := by
    rw [show -(2 * ↑Real.pi * Complex.I * (k.val : ℂ)) =
      ((- (k.val : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hphase_odd : Complex.exp (Complex.I * (β : ℂ)) =
      (-Complex.I) * Complex.exp (Complex.I * (β0 : ℂ)) := by
    simpa [β, β0, mirrorPhaseFactor_apply] using mirrorPhaseFactor_odd_eq N k.val
  rw [harg1, harg2, Complex.exp_add, hper, one_mul, Complex.exp_sub, Complex.exp_add, hphase_odd]
  have hsin : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ - Complex.exp (Complex.I * (θ : ℂ)) =
      (-2 * Complex.I) * (Real.sin θ : ℂ) := by
    rw [← Complex.exp_neg, show -(Complex.I * (θ : ℂ)) = (-θ : ℝ) * Complex.I by push_cast; ring,
      show Complex.I * (θ : ℂ) = (θ : ℝ) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  calc Complex.exp (Complex.I * (β0 : ℂ)) / Complex.exp (Complex.I * (θ : ℂ)) -
        Complex.exp (Complex.I * (β0 : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))
      = Complex.exp (Complex.I * (β0 : ℂ)) *
          ((Complex.exp (Complex.I * (θ : ℂ)))⁻¹ - Complex.exp (Complex.I * (θ : ℂ))) := by
          rw [div_eq_mul_inv]; ring
    _ = Complex.exp (Complex.I * (β0 : ℂ)) * ((-2 * Complex.I) * (Real.sin θ : ℂ)) := by
          rw [hsin]
    _ = (2 : ℂ) * ((-Complex.I) * Complex.exp (Complex.I * (β0 : ℂ))) * (Real.sin θ : ℂ) := by
          ring

/-- Trigonometric kernel `cos` (for `even`) or `sin` (for `odd`). -/
noncomputable def mirrorTrig (p : MirrorParity) (θ : ℝ) : ℝ :=
  match p with
  | .even => Real.cos θ
  | .odd => Real.sin θ

@[simp, grind =]
lemma mirrorTrig_even (θ : ℝ) : mirrorTrig .even θ = Real.cos θ := by rfl

@[simp, grind =]
lemma mirrorTrig_odd (θ : ℝ) : mirrorTrig .odd θ = Real.sin θ := by rfl

/-- Real reduced trigonometric coefficient on the half-domain `Fin M`:
$r_k = \frac{2}{\sqrt{2M}} \sum_{j=0}^{M-1} f_j\,\mathrm{trig}(\pi(2j+1)k/(2M))$. -/
noncomputable def mirrorReducedCoeff1D (p : MirrorParity) {M : ℕ} (f : Fin (2 * M) → ℝ)
    (k : Fin (2 * M)) : ℝ :=
  (2 / Real.sqrt ((2 * M : ℕ) : ℝ)) *
    ∑ j : Fin M, f ⟨j.val, by omega⟩ *
      mirrorTrig p (Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) / ((2 * M : ℕ) : ℝ))

lemma mirrorReducedCoeff1D_def (p : MirrorParity) {M : ℕ} (f : Fin (2 * M) → ℝ)
    (k : Fin (2 * M)) :
    mirrorReducedCoeff1D p f k =
      (2 / Real.sqrt ((2 * M : ℕ) : ℝ)) *
        ∑ j : Fin M, f ⟨j.val, by omega⟩ *
          mirrorTrig p (Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) / ((2 * M : ℕ) : ℝ)) := by
  rfl

/-- Even-symmetric 1D unitary DFT factorization: if $f \in \mathbb{R}^{2M}$ satisfies
$f_j = f_{2M - 1 - j}$, then
$(F_{2M} f)_k = e^{i \pi k / (2M)} \frac{2}{\sqrt{2M}}
\sum_{j=0}^{M-1} f_j \cos\!\left(\frac{\pi (2j + 1) k}{2M}\right)$. -/
theorem unitaryDFT1D_evenSymmetric {M : ℕ} [NeZero M] {f : Fin (2 * M) → ℝ}
    (hf : IsMirrorSymmetric1D .even f) (k : Fin (2 * M)) :
    (Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k =
      mirrorPhaseFactor .even (2 * M) k.val * (mirrorReducedCoeff1D .even f k : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT1D_apply]
  rw [fin_two_mul_sum_halves]
  have hpair (j : Fin M) :
      (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
            ((⟨j.val, by omega⟩ : Fin (2 * M)).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
          (f ⟨j.val, by omega⟩ : ℂ) +
        (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
            ((Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
          (f (Fin.rev ⟨j.val, by omega⟩) : ℂ) =
      (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ * (2 : ℂ) * mirrorPhaseFactor .even (2 * M) k.val *
        ((f ⟨j.val, by omega⟩ *
          Real.cos (Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) :
          ℂ) := by
    have hf_eq : f (Fin.rev ⟨j.val, by omega⟩) = f ⟨j.val, by omega⟩ := by
      simpa using (hf ⟨j.val, by omega⟩).symm
    rw [hf_eq]
    have htrig := cos_sin_half_angle_add_exp_even M j k
    dsimp only at htrig
    calc (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
            ((⟨j.val, by omega⟩ : Fin (2 * M)).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
          (f ⟨j.val, by omega⟩ : ℂ) +
          (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
              ((Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
            (f ⟨j.val, by omega⟩ : ℂ)
        = (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
            (Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) /
                ((2 * M : ℕ) : ℂ))) +
              Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
                ((Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val : ℂ) / ((2 * M : ℕ) : ℂ)))) *
            (f ⟨j.val, by omega⟩ : ℂ) := by ring
      _ = (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
            ((2 : ℂ) * Complex.exp (Complex.I * ((Real.pi * (k.val : ℝ) /
              ((2 * M : ℕ) : ℝ) : ℝ) : ℂ)) *
              (Real.cos (Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) /
                ((2 * M : ℕ) : ℝ)) : ℂ)) * (f ⟨j.val, by omega⟩ : ℂ) := by
          rw [htrig]
      _ = _ := by
          simp only [mirrorPhaseFactor_apply, mirrorPhaseAngle_even, Complex.ofReal_mul]
          ring
  simp_rw [hpair, ← Finset.mul_sum, mirrorReducedCoeff1D_def, mirrorTrig_even]
  push_cast
  ring

/-- Odd-symmetric 1D unitary DFT factorization: if $f \in \mathbb{R}^{2M}$ satisfies
$f_j = -f_{2M - 1 - j}$, then
$(F_{2M} f)_k = e^{i (\pi k / (2M) - \pi / 2)} \frac{2}{\sqrt{2M}}
\sum_{j=0}^{M-1} f_j \sin\!\left(\frac{\pi (2j + 1) k}{2M}\right)$. -/
theorem unitaryDFT1D_oddSymmetric {M : ℕ} [NeZero M] {f : Fin (2 * M) → ℝ}
    (hf : IsMirrorSymmetric1D .odd f) (k : Fin (2 * M)) :
    (Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k =
      mirrorPhaseFactor .odd (2 * M) k.val * (mirrorReducedCoeff1D .odd f k : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT1D_apply]
  rw [fin_two_mul_sum_halves]
  have hpair (j : Fin M) :
      (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
            ((⟨j.val, by omega⟩ : Fin (2 * M)).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
          (f ⟨j.val, by omega⟩ : ℂ) +
        (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
            ((Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
          (f (Fin.rev ⟨j.val, by omega⟩) : ℂ) =
      (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ * (2 : ℂ) * mirrorPhaseFactor .odd (2 * M) k.val *
        ((f ⟨j.val, by omega⟩ *
          Real.sin (Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) :
          ℂ) := by
    have hf_eq : f (Fin.rev ⟨j.val, by omega⟩) = -f ⟨j.val, by omega⟩ := by
      have h := hf ⟨j.val, by omega⟩
      simp only [MirrorParity.sign_odd, neg_one_mul] at h
      linarith
    rw [hf_eq, Complex.ofReal_neg]
    have htrig := cos_sin_half_angle_sub_exp_odd M j k
    dsimp only at htrig
    calc (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
            ((⟨j.val, by omega⟩ : Fin (2 * M)).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
          (f ⟨j.val, by omega⟩ : ℂ) +
          (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
            Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
              ((Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val : ℂ) / ((2 * M : ℕ) : ℂ))) *
            -(f ⟨j.val, by omega⟩ : ℂ)
        = (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
            (Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (j.val : ℂ) /
                ((2 * M : ℕ) : ℂ))) -
              Complex.exp (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) *
                ((Fin.rev (⟨j.val, by omega⟩ : Fin (2 * M))).val : ℂ) / ((2 * M : ℕ) : ℂ)))) *
            (f ⟨j.val, by omega⟩ : ℂ) := by ring
      _ = (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ *
            ((2 : ℂ) * Complex.exp (Complex.I * ((Real.pi * (k.val : ℝ) /
              ((2 * M : ℕ) : ℝ) - Real.pi / 2 : ℝ) : ℂ)) *
              (Real.sin (Real.pi * (2 * (j.val : ℝ) + 1) * (k.val : ℝ) /
                ((2 * M : ℕ) : ℝ)) : ℂ)) * (f ⟨j.val, by omega⟩ : ℂ) := by
          rw [htrig]
      _ = _ := by
          simp only [mirrorPhaseFactor_apply, mirrorPhaseAngle_odd, Complex.ofReal_mul]
          ring
  simp_rw [hpair, ← Finset.mul_sum, mirrorReducedCoeff1D_def, mirrorTrig_odd]
  push_cast
  ring

/-- Unified 1D mirror-symmetric unitary DFT factorization for both `even` and `odd` parities. -/
theorem unitaryDFT1D_mirrorSymmetric {p : MirrorParity} {M : ℕ} [NeZero M] {f : Fin (2 * M) → ℝ}
    (hf : IsMirrorSymmetric1D p f) (k : Fin (2 * M)) :
    (Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k =
      mirrorPhaseFactor p (2 * M) k.val * (mirrorReducedCoeff1D p f k : ℂ) := by
  cases p
  · exact unitaryDFT1D_evenSymmetric hf k
  · exact unitaryDFT1D_oddSymmetric hf k

/-- Dividing the 1D unitary DFT of a mirror-symmetric real signal by `mirrorPhaseFactor p (2 * M) k`
yields a purely real scalar equal to `mirrorReducedCoeff1D p f k`. -/
theorem unitaryDFT1D_div_mirrorPhaseFactor {p : MirrorParity} {M : ℕ} [NeZero M]
    {f : Fin (2 * M) → ℝ} (hf : IsMirrorSymmetric1D p f) (k : Fin (2 * M)) :
    (Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k / mirrorPhaseFactor p (2 * M) k.val =
      (mirrorReducedCoeff1D p f k : ℂ) := by
  rw [unitaryDFT1D_mirrorSymmetric hf k, mul_div_cancel_left₀ _ (mirrorPhaseFactor_ne_zero p _ _)]

/-- The imaginary part of `(F_{2M} f)_k / exp(i β_k)` vanishes for every mirror-symmetric signal. -/
theorem im_unitaryDFT1D_div_phase_eq_zero {p : MirrorParity} {M : ℕ} [NeZero M]
    {f : Fin (2 * M) → ℝ} (hf : IsMirrorSymmetric1D p f) (k : Fin (2 * M)) :
    ((Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k /
      mirrorPhaseFactor p (2 * M) k.val).im = 0 := by
  rw [unitaryDFT1D_div_mirrorPhaseFactor hf k, Complex.ofReal_im]

/-- Real part and amplitude relation for a mirror-symmetric 1D unitary DFT coefficient. -/
theorem norm_unitaryDFT1D_mirrorSymmetric {p : MirrorParity} {M : ℕ} [NeZero M]
    {f : Fin (2 * M) → ℝ} (hf : IsMirrorSymmetric1D p f) (k : Fin (2 * M)) :
    ‖(Matrix.unitaryDFT1D (2 * M) *ᵥ (fun j ↦ (f j : ℂ))) k‖ = |mirrorReducedCoeff1D p f k| := by
  rw [unitaryDFT1D_mirrorSymmetric hf k, norm_mul, norm_mirrorPhaseFactor, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

end SymmetricDFT1D

/-! ### 4. 2D Mirror Symmetry and Separable Phase Factorization -/

section Mirror2D

/-- A 2D real grid signal `f : Fin N₁ × Fin N₂ → ℝ` has 2D mirror symmetry of parity `(p₁, p₂)`
when flipping axis 1 multiplies by `p₁.sign` and flipping axis 2 multiplies by `p₂.sign`. -/
def IsMirrorSymmetric2D (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ} (f : Fin N₁ × Fin N₂ → ℝ) : Prop :=
  (∀ j₁ j₂, f (j₁, j₂) = p₁.sign * f (Fin.rev j₁, j₂)) ∧
  (∀ j₁ j₂, f (j₁, j₂) = p₂.sign * f (j₁, Fin.rev j₂))

lemma isMirrorSymmetric2D_def (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ} (f : Fin N₁ × Fin N₂ → ℝ) :
    IsMirrorSymmetric2D p₁ p₂ f =
      ((∀ j₁ j₂, f (j₁, j₂) = p₁.sign * f (Fin.rev j₁, j₂)) ∧
       (∀ j₁ j₂, f (j₁, j₂) = p₂.sign * f (j₁, Fin.rev j₂))) := by
  rfl

@[grind =]
lemma isMirrorSymmetric2D_iff (p₁ p₂ : MirrorParity) {N₁ N₂ : ℕ} (f : Fin N₁ × Fin N₂ → ℝ) :
    IsMirrorSymmetric2D p₁ p₂ f ↔
      (∀ j₁ j₂, f (j₁, j₂) = p₁.sign * f (Fin.rev j₁, j₂)) ∧
      (∀ j₁ j₂, f (j₁, j₂) = p₂.sign * f (j₁, Fin.rev j₂)) :=
  Iff.rfl

lemma IsMirrorSymmetric2D.row {p₁ p₂ : MirrorParity} {N₁ N₂ : ℕ} {f : Fin N₁ × Fin N₂ → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (j₁ : Fin N₁) :
    IsMirrorSymmetric1D p₂ (fun j₂ ↦ f (j₁, j₂)) := fun j₂ ↦ hf.2 j₁ j₂

lemma IsMirrorSymmetric2D.col {p₁ p₂ : MirrorParity} {N₁ N₂ : ℕ} {f : Fin N₁ × Fin N₂ → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (j₂ : Fin N₂) :
    IsMirrorSymmetric1D p₁ (fun j₁ ↦ f (j₁, j₂)) := fun j₁ ↦ hf.1 j₁ j₂

/-- 2D mirror extension of a quarter-domain signal `g : Fin M₁ × Fin M₂ → ℝ` to
`Fin (2 * M₁) × Fin (2 * M₂)` with axis parities `(p₁, p₂)`. -/
def mirrorExtend2D (p₁ p₂ : MirrorParity) {M₁ M₂ : ℕ} (g : Fin M₁ × Fin M₂ → ℝ) :
    Fin (2 * M₁) × Fin (2 * M₂) → ℝ :=
  fun (j₁, j₂) ↦
    mirrorExtend1D p₁ (fun a ↦ mirrorExtend1D p₂ (fun b ↦ g (a, b)) j₂) j₁

lemma mirrorExtend2D_def (p₁ p₂ : MirrorParity) {M₁ M₂ : ℕ} (g : Fin M₁ × Fin M₂ → ℝ) :
    mirrorExtend2D p₁ p₂ g = fun (j₁, j₂) ↦
      mirrorExtend1D p₁ (fun a ↦ mirrorExtend1D p₂ (fun b ↦ g (a, b)) j₂) j₁ := by
  rfl

/-- Every 2D mirror extension `mirrorExtend2D p₁ p₂ g` satisfies `IsMirrorSymmetric2D p₁ p₂`. -/
theorem isMirrorSymmetric2D_mirrorExtend2D (p₁ p₂ : MirrorParity) {M₁ M₂ : ℕ}
    (g : Fin M₁ × Fin M₂ → ℝ) :
    IsMirrorSymmetric2D p₁ p₂ (mirrorExtend2D p₁ p₂ g) := by
  refine ⟨fun j₁ j₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
  · exact isMirrorSymmetric1D_mirrorExtend1D p₁
      (fun a ↦ mirrorExtend1D p₂ (fun b ↦ g (a, b)) j₂) j₁
  · dsimp only [mirrorExtend2D]
    by_cases hj₁ : j₁.val < M₁
    · rw [mirrorExtend1D_apply_lt p₁ _ j₁ hj₁, mirrorExtend1D_apply_lt p₁ _ j₁ hj₁]
      exact isMirrorSymmetric1D_mirrorExtend1D p₂ (fun b ↦ g (⟨j₁.val, hj₁⟩, b)) j₂
    · have hj₁_ge : M₁ ≤ j₁.val := not_lt.mp hj₁
      rw [mirrorExtend1D_apply_ge p₁ _ j₁ hj₁_ge, mirrorExtend1D_apply_ge p₁ _ j₁ hj₁_ge]
      have h2 := isMirrorSymmetric1D_mirrorExtend1D p₂
        (fun b ↦ g (⟨2 * M₁ - 1 - j₁.val, by omega⟩, b)) j₂
      rw [h2]; ring

/-- Total 2D phase factor `mirrorPhaseFactor p₁ N₁ k₁ * mirrorPhaseFactor p₂ N₂ k₂`. -/
noncomputable def mirrorPhaseFactor2D (p₁ p₂ : MirrorParity) (N₁ N₂ k₁ k₂ : ℕ) : ℂ :=
  mirrorPhaseFactor p₁ N₁ k₁ * mirrorPhaseFactor p₂ N₂ k₂

lemma mirrorPhaseFactor2D_def (p₁ p₂ : MirrorParity) (N₁ N₂ k₁ k₂ : ℕ) :
    mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k₁ k₂ =
      mirrorPhaseFactor p₁ N₁ k₁ * mirrorPhaseFactor p₂ N₂ k₂ := by
  rfl

lemma mirrorPhaseFactor2D_ne_zero (p₁ p₂ : MirrorParity) (N₁ N₂ k₁ k₂ : ℕ) :
    mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k₁ k₂ ≠ 0 :=
  mul_ne_zero (mirrorPhaseFactor_ne_zero p₁ N₁ k₁) (mirrorPhaseFactor_ne_zero p₂ N₂ k₂)

@[simp]
lemma norm_mirrorPhaseFactor2D (p₁ p₂ : MirrorParity) (N₁ N₂ k₁ k₂ : ℕ) :
    ‖mirrorPhaseFactor2D p₁ p₂ N₁ N₂ k₁ k₂‖ = 1 := by
  rw [mirrorPhaseFactor2D_def, norm_mul, norm_mirrorPhaseFactor, norm_mirrorPhaseFactor, one_mul]

/-- Real reduced 2D trigonometric coefficient on `Fin M₁ × Fin M₂`:
$r_{k_1, k_2} = \frac{4}{\sqrt{4 M_1 M_2}} \sum_{j_1=0}^{M_1-1} \sum_{j_2=0}^{M_2-1}
f_{j_1, j_2}\,\mathrm{trig}_{p_1}\!\left(\frac{\pi (2j_1 + 1) k_1}{2 M_1}\right)
\mathrm{trig}_{p_2}\!\left(\frac{\pi (2j_2 + 1) k_2}{2 M_2}\right)$. -/
noncomputable def mirrorReducedCoeff2D (p₁ p₂ : MirrorParity) {M₁ M₂ : ℕ}
    (f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ) (k : Fin (2 * M₁) × Fin (2 * M₂)) : ℝ :=
  mirrorReducedCoeff1D p₁
    (fun j₁ ↦ mirrorReducedCoeff1D p₂ (fun j₂ ↦ f (j₁, j₂)) k.2) k.1

lemma mirrorReducedCoeff2D_def (p₁ p₂ : MirrorParity) {M₁ M₂ : ℕ}
    (f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ) (k : Fin (2 * M₁) × Fin (2 * M₂)) :
    mirrorReducedCoeff2D p₁ p₂ f k =
      mirrorReducedCoeff1D p₁
        (fun j₁ ↦ mirrorReducedCoeff1D p₂ (fun j₂ ↦ f (j₁, j₂)) k.2) k.1 := by
  rfl

/-- Explicit double-sum expansion of `mirrorReducedCoeff2D`. -/
theorem mirrorReducedCoeff2D_eq_sum (p₁ p₂ : MirrorParity) {M₁ M₂ : ℕ}
    (f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ) (k : Fin (2 * M₁) × Fin (2 * M₂)) :
    mirrorReducedCoeff2D p₁ p₂ f k =
      (4 / Real.sqrt (((2 * M₁) * (2 * M₂) : ℕ) : ℝ)) *
        ∑ j₁ : Fin M₁, ∑ j₂ : Fin M₂,
          f (⟨j₁.val, by omega⟩, ⟨j₂.val, by omega⟩) *
            mirrorTrig p₁ (Real.pi * (2 * (j₁.val : ℝ) + 1) * (k.1.val : ℝ) /
              ((2 * M₁ : ℕ) : ℝ)) *
            mirrorTrig p₂ (Real.pi * (2 * (j₂.val : ℝ) + 1) * (k.2.val : ℝ) /
              ((2 * M₂ : ℕ) : ℝ)) := by
  rw [mirrorReducedCoeff2D_def, mirrorReducedCoeff1D_def]
  simp only [mirrorReducedCoeff1D_def]
  have hsqrt : Real.sqrt ((2 * M₁ : ℕ) : ℝ) * Real.sqrt ((2 * M₂ : ℕ) : ℝ) =
      Real.sqrt (((2 * M₁) * (2 * M₂) : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul]
  have hinner (j₁ : Fin M₁) :
      ((2 / Real.sqrt ((2 * M₂ : ℕ) : ℝ)) *
          ∑ j₂ : Fin M₂, f (⟨j₁.val, by omega⟩, ⟨j₂.val, by omega⟩) *
            mirrorTrig p₂ (Real.pi * (2 * (j₂.val : ℝ) + 1) * (k.2.val : ℝ) /
              ((2 * M₂ : ℕ) : ℝ))) *
          mirrorTrig p₁ (Real.pi * (2 * (j₁.val : ℝ) + 1) * (k.1.val : ℝ) /
            ((2 * M₁ : ℕ) : ℝ)) =
        (2 / Real.sqrt ((2 * M₂ : ℕ) : ℝ)) *
          ∑ j₂ : Fin M₂,
            f (⟨j₁.val, by omega⟩, ⟨j₂.val, by omega⟩) *
              mirrorTrig p₁ (Real.pi * (2 * (j₁.val : ℝ) + 1) * (k.1.val : ℝ) /
                ((2 * M₁ : ℕ) : ℝ)) *
              mirrorTrig p₂ (Real.pi * (2 * (j₂.val : ℝ) + 1) * (k.2.val : ℝ) /
                ((2 * M₂ : ℕ) : ℝ)) := by
    rw [mul_assoc, Finset.sum_mul]
    rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc, div_mul_div_comm, hsqrt]
  norm_num

private lemma unitaryDFT2D_mulVec_eq_iterated (nr nc : ℕ) (x : Fin nr × Fin nc → ℂ)
    (k : Fin nr × Fin nc) :
    (Matrix.unitaryDFT2D nr nc *ᵥ x) k =
      (Matrix.unitaryDFT1D nr *ᵥ
        (fun j₁ ↦ (Matrix.unitaryDFT1D nc *ᵥ (fun j₂ ↦ x (j₁, j₂))) k.2)) k.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT2D_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-- 2D mirror-symmetric unitary DFT factorization: if $f \in \mathbb{R}^{2M_1 \times 2M_2}$ has
mirror parity $(p_1, p_2)$, then $(F_{2M_1, 2M_2} f)_{k_1, k_2}$ factors as the unit phase
`mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k₁ k₂` times the real scalar
`mirrorReducedCoeff2D p₁ p₂ f (k₁, k₂)`. -/
theorem unitaryDFT2D_mirrorSymmetric {p₁ p₂ : MirrorParity} {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] {f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (k : Fin (2 * M₁) × Fin (2 * M₂)) :
    (Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k =
      mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val *
        (mirrorReducedCoeff2D p₁ p₂ f k : ℂ) := by
  rw [unitaryDFT2D_mulVec_eq_iterated]
  have hinner (j₁ : Fin (2 * M₁)) :
      (Matrix.unitaryDFT1D (2 * M₂) *ᵥ (fun j₂ ↦ (f (j₁, j₂) : ℂ))) k.2 =
        mirrorPhaseFactor p₂ (2 * M₂) k.2.val *
          (mirrorReducedCoeff1D p₂ (fun j₂ ↦ f (j₁, j₂)) k.2 : ℂ) :=
    unitaryDFT1D_mirrorSymmetric (hf.row j₁) k.2
  simp_rw [hinner]
  have hcol_sym :
      IsMirrorSymmetric1D p₁ (fun j₁ ↦ mirrorReducedCoeff1D p₂ (fun j₂ ↦ f (j₁, j₂)) k.2) := by
    intro j₁
    simp only [mirrorReducedCoeff1D_def]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have h1 := hf.1 j₁ ⟨j₂.val, by omega⟩
    rw [h1]; ring
  have hpull : (Matrix.unitaryDFT1D (2 * M₁) *ᵥ
      (fun j₁ ↦ mirrorPhaseFactor p₂ (2 * M₂) k.2.val *
        (mirrorReducedCoeff1D p₂ (fun j₂ ↦ f (j₁, j₂)) k.2 : ℂ))) k.1 =
      mirrorPhaseFactor p₂ (2 * M₂) k.2.val *
        (Matrix.unitaryDFT1D (2 * M₁) *ᵥ
          (fun j₁ ↦ (mirrorReducedCoeff1D p₂ (fun j₂ ↦ f (j₁, j₂)) k.2 : ℂ))) k.1 := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ by ring
  rw [hpull, unitaryDFT1D_mirrorSymmetric hcol_sym k.1, mirrorPhaseFactor2D_def,
    mirrorReducedCoeff2D_def]
  ring

/-- Dividing the 2D unitary DFT of a mirror-symmetric real signal by `mirrorPhaseFactor2D` yields a
real scalar equal to `mirrorReducedCoeff2D`. -/
theorem unitaryDFT2D_div_mirrorPhaseFactor2D {p₁ p₂ : MirrorParity} {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] {f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (k : Fin (2 * M₁) × Fin (2 * M₂)) :
    (Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k /
        mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val =
      (mirrorReducedCoeff2D p₁ p₂ f k : ℂ) := by
  rw [unitaryDFT2D_mirrorSymmetric hf k,
    mul_div_cancel_left₀ _ (mirrorPhaseFactor2D_ne_zero p₁ p₂ _ _ _ _)]

/-- Vanishing imaginary part of `(F_{2M₁, 2M₂} f)_{k₁, k₂} / exp(i (β₁(k₁) + β₂(k₂)))`. -/
theorem im_unitaryDFT2D_div_phase_eq_zero {p₁ p₂ : MirrorParity} {M₁ M₂ : ℕ}
    [NeZero M₁] [NeZero M₂] {f : Fin (2 * M₁) × Fin (2 * M₂) → ℝ}
    (hf : IsMirrorSymmetric2D p₁ p₂ f) (k : Fin (2 * M₁) × Fin (2 * M₂)) :
    ((Matrix.unitaryDFT2D (2 * M₁) (2 * M₂) *ᵥ (fun p ↦ (f p : ℂ))) k /
        mirrorPhaseFactor2D p₁ p₂ (2 * M₁) (2 * M₂) k.1.val k.2.val).im = 0 := by
  rw [unitaryDFT2D_div_mirrorPhaseFactor2D hf k, Complex.ofReal_im]

end Mirror2D

/-! ### 5. Concrete `[Nontrivial]` Witnesses and Odd-Phase Counterexample -/

section SignWitnesses

/-- Nonzero even-symmetric 4-point signal `![1, 2, 2, 1]`. -/
def witnessEven4 : Fin 4 → ℝ := mirrorExtend1D .even ![1, 2]

lemma witnessEven4_def : witnessEven4 = mirrorExtend1D .even ![1, 2] := by rfl

/-- Nonzero odd-symmetric 4-point signal `![1, 2, -2, -1]`. -/
def witnessOdd4 : Fin 4 → ℝ := mirrorExtend1D .odd ![1, 2]

lemma witnessOdd4_def : witnessOdd4 = mirrorExtend1D .odd ![1, 2] := by rfl

@[simp, grind =]
lemma witnessOdd4_zero : witnessOdd4 0 = 1 := by
  rw [witnessOdd4_def, mirrorExtend1D_apply_lt _ _ 0 (by decide)]
  rfl

@[simp, grind =]
lemma witnessOdd4_one : witnessOdd4 1 = 2 := by
  rw [witnessOdd4_def, mirrorExtend1D_apply_lt _ _ 1 (by decide)]
  rfl

theorem isMirrorSymmetric1D_witnessEven4 : IsMirrorSymmetric1D .even witnessEven4 :=
  isMirrorSymmetric1D_mirrorExtend1D .even _

theorem isMirrorSymmetric1D_witnessOdd4 : IsMirrorSymmetric1D .odd witnessOdd4 :=
  isMirrorSymmetric1D_mirrorExtend1D .odd _

theorem im_unitaryDFT1D_div_phase_witnessEven4 (k : Fin 4) :
    ((Matrix.unitaryDFT1D 4 *ᵥ (fun j ↦ (witnessEven4 j : ℂ))) k /
      mirrorPhaseFactor .even 4 k.val).im = 0 :=
  im_unitaryDFT1D_div_phase_eq_zero isMirrorSymmetric1D_witnessEven4 k

theorem im_unitaryDFT1D_div_phase_witnessOdd4 (k : Fin 4) :
    ((Matrix.unitaryDFT1D 4 *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) k /
      mirrorPhaseFactor .odd 4 k.val).im = 0 :=
  im_unitaryDFT1D_div_phase_eq_zero isMirrorSymmetric1D_witnessOdd4 k

/-- Explicit evaluation at `k = 2` showing why the naive phase `e^{-i π k / N}` fails to put the
odd-symmetric unitary DFT onto the real line: for `witnessOdd4 = ![1, 2, -2, -1]` on `Fin 4`,
`(F₄ witnessOdd4)₂ = -1` (real, since true odd phase is `β₂ = π/2 - π/2 = 0`), whereas dividing
by `e^{-i π 2 / 4} = -i` produces `-i`, which has nonzero imaginary part `-1`. -/
theorem witnessOdd4_naive_neg_phase_not_real :
    ((Matrix.unitaryDFT1D 4 *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 2 /
      Complex.exp (-(Complex.I * ((Real.pi * 2 / 4 : ℝ) : ℂ)))).im ≠ 0 := by
  have h2 : (Matrix.unitaryDFT1D 4 *ᵥ (fun j ↦ (witnessOdd4 j : ℂ))) 2 = -1 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT1D_apply, Fin.sum_univ_four]
    have hsqrt : (Real.sqrt (4 : ℕ) : ℂ) = 2 := by
      have : Real.sqrt (4 : ℕ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) * 2 by norm_num]
        exact Real.sqrt_mul_self (by norm_num)
      rw [this]; norm_num
    have h0 : witnessOdd4 0 = 1 := by simp [witnessOdd4, mirrorExtend1D]
    have h1v : witnessOdd4 1 = 2 := by simp [witnessOdd4, mirrorExtend1D]
    have h2v : witnessOdd4 2 = -2 := by simp [witnessOdd4, mirrorExtend1D]
    have h3v : witnessOdd4 3 = -1 := by simp [witnessOdd4, mirrorExtend1D]
    rw [h0, h1v, h2v, h3v, hsqrt]
    have hexp1 : Complex.exp (-(2 * ↑Real.pi * Complex.I * 2 / ↑(4 : ℕ))) = -1 := by
      rw [show -(2 * ↑Real.pi * Complex.I * 2 / ↑(4 : ℕ)) =
        -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hexp2 : Complex.exp (-(2 * ↑Real.pi * Complex.I * 2 * 2 / ↑(4 : ℕ))) = 1 := by
      rw [show -(2 * ↑Real.pi * Complex.I * 2 * 2 / ↑(4 : ℕ)) =
        ((-1 : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hexp3 : Complex.exp (-(2 * ↑Real.pi * Complex.I * 2 * 3 / ↑(4 : ℕ))) = -1 := by
      rw [show -(2 * ↑Real.pi * Complex.I * 2 * 3 / ↑(4 : ℕ)) =
        -((Real.pi : ℂ) * Complex.I) - 2 * ↑Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_neg, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
      norm_num
    have hfin1 : ((1 : Fin 4).val : ℂ) = 1 := by norm_num
    have hfin2 : ((2 : Fin 4).val : ℂ) = 2 := by norm_num
    have hfin3 : ((3 : Fin 4).val : ℂ) = 3 := by norm_num
    rw [Fin.val_zero, hfin1, hfin2, hfin3]
    simp only [Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_neg, mul_one]
    rw [hexp1, hexp2, hexp3]
    ring
  rw [h2]
  have hexp_neg : Complex.exp (-(Complex.I * ((Real.pi * 2 / 4 : ℝ) : ℂ))) = -Complex.I := by
    rw [show -(Complex.I * ((Real.pi * 2 / 4 : ℝ) : ℂ)) =
      -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [hexp_neg, div_neg, neg_div, neg_neg, div_eq_mul_inv, Complex.inv_I]
  norm_num

end SignWitnesses

end PaperLib.SymmetricDFT
