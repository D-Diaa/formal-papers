module

public import PaperLib.Geometry.Euclidean.EquilateralSet.Basic

/-!
# Paley Skew-Conference Frames and Swanepoel's Counterexample to Kusner's Bound for $1 < p < 2$

This module constructs the $8 \times 8$ Paley skew-conference matrix $S_8$ over $\mathbb{Z}$ and
$\mathbb{R}$ by bordering the $7 \times 7$ Legendre circulant on `ZMod 7`, establishes the exact
$\ell_p^p$-norm identities for its sign-blind $8$-point frame, and combines that frame with
Walsh–Hadamard character blocks over `Fin k → ZMod 2` to formalize Swanepoel's construction of
$16m$ equilateral points in $\ell_p^{16m - 8}$ ($m = 2^k$), disproving the exponent-wise Kusner
property for every real exponent $1 < p < 2$:

- **Legendre character mod `7` and the $8 \times 8$ Paley skew-conference matrix**:
  `PaperLib.ZMod.legendreSeven`, `PaperLib.Matrix.paleySkewEightInt`, and
  `PaperLib.Matrix.paleySkewEight`, with zero diagonal, off-diagonal entries in `{1, -1}`,
  skew-symmetry $S_8^\top = -S_8$, and conference orthogonality $S_8 S_8^\top = 7 I_8$.
- **Sign-blind $8$-point Paley frame**: the explicit binary bijection
  `PaperLib.Matrix.f2TripleEquivFin8 : (Fin 3 → ZMod 2) ≃ Fin 8`, the frame coordinates
  `PaperLib.Matrix.paleyFrameCoord a i c`, and the $\ell_p^8$ frame vectors
  `PaperLib.Matrix.paleyFrameVec p a i`, satisfying `‖paleyFrameVec p a i‖ ^ p = a ^ p + 7`
  (`PaperLib.Matrix.norm_paleyFrameVec_rpow`, `PaperLib.Matrix.sum_abs_paleyFrameCoord_rpow`) and
  the sign-blind pairwise identities
  `‖paleyFrameVec p a i ± paleyFrameVec p a i'‖ ^ p = (a + 1) ^ p + (a - 1) ^ p + 3 * 2 ^ p`
  (`PaperLib.Matrix.norm_sub_paleyFrameVec_rpow`, `PaperLib.Matrix.norm_add_paleyFrameVec_rpow`,
  `PaperLib.Matrix.sum_abs_mul_paleyFrameCoord_sub_rpow`).
- **Swanepoel's $16m$-point construction in $\ell_p^{16m - 8}$ for $1 < p < 2$**: the structured
  coordinate index `PaperLib.Metric.LowExpCoord k` of cardinality `16 * 2 ^ k - 8`, the point family
  `PaperLib.Metric.swanepoelPoint p a k` indexed by
  `ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)`, pairwise $\ell_p$-equilaterality under the balance
  equation (`PaperLib.Metric.isEquilateralWith_range_swanepoelPoint`,
  `PaperLib.Metric.ncard_range_swanepoelPoint`), existence of the balancing parameter $a > 1$ via
  convexity of $x \mapsto x^p$ and the intermediate value theorem
  (`PaperLib.Metric.exists_isEquilateralWith_sixteen_mul_two_pow_piLp`), and the failure of Kusner's
  bound across $(1, 2)$ (`PaperLib.Metric.exists_isEquilateral_sixteen_mul_piLp_of_mem_Ioo`,
  `PaperLib.Metric.exists_gt_add_one_equilateralDim_piLp_of_mem_Ioo`,
  `PaperLib.Metric.not_kusnerProperty_of_mem_Ioo`, `PaperLib.Metric.not_kusnerFullConjecture`).

## Main definitions

- `PaperLib.ZMod.legendreSeven`
- `PaperLib.Matrix.paleySkewEightInt`, `PaperLib.Matrix.paleySkewEight`
- `PaperLib.Matrix.f2TripleEquivFin8`, `PaperLib.Matrix.paleyFrameCoord`,
  `PaperLib.Matrix.paleyFrameVec`
- `PaperLib.Metric.LowExpCoord`, `PaperLib.Metric.lowExpCoordEquivFin`,
  `PaperLib.Metric.swanepoelRawCoord`, `PaperLib.Metric.swanepoelPoint`

## Main results

- `PaperLib.ZMod.legendreSeven_eq_one_iff_isSquare`, `PaperLib.ZMod.legendreSeven_neg`,
  `PaperLib.ZMod.sum_legendreSeven`
- `PaperLib.Matrix.paleySkewEightInt_diag`, `PaperLib.Matrix.paleySkewEightInt_eq_one_or_neg_one`,
  `PaperLib.Matrix.paleySkewEightInt_symm`, `PaperLib.Matrix.transpose_paleySkewEightInt`,
  `PaperLib.Matrix.sum_paleySkewEightInt_mul_paleySkewEightInt`,
  `PaperLib.Matrix.paleySkewEightInt_mul_transpose`, `PaperLib.Matrix.paleySkewEightInt_mul_self`
- `PaperLib.Matrix.paleySkewEight_diag`, `PaperLib.Matrix.paleySkewEight_eq_one_or_neg_one`,
  `PaperLib.Matrix.abs_paleySkewEight_of_ne`, `PaperLib.Matrix.paleySkewEight_symm`,
  `PaperLib.Matrix.transpose_paleySkewEight`,
  `PaperLib.Matrix.sum_paleySkewEight_mul_paleySkewEight`,
  `PaperLib.Matrix.paleySkewEight_mul_transpose`, `PaperLib.Matrix.paleySkewEight_mul_self`
- `PaperLib.Matrix.sum_abs_paleyFrameCoord_rpow`, `PaperLib.Matrix.norm_paleyFrameVec_rpow`,
  `PaperLib.Matrix.sum_abs_mul_paleyFrameCoord_sub_rpow`,
  `PaperLib.Matrix.norm_sub_paleyFrameVec_rpow`, `PaperLib.Matrix.norm_add_paleyFrameVec_rpow`
- `PaperLib.Metric.card_lowExpCoord`, `PaperLib.Metric.dist_swanepoelPoint_rpow_of_ne`,
  `PaperLib.Metric.isEquilateralWith_range_swanepoelPoint`,
  `PaperLib.Metric.ncard_range_swanepoelPoint`,
  `PaperLib.Metric.exists_isEquilateralWith_sixteen_mul_two_pow_piLp`,
  `PaperLib.Metric.exists_isEquilateral_sixteen_mul_piLp_of_mem_Ioo`,
  `PaperLib.Metric.exists_gt_add_one_equilateralDim_piLp_of_mem_Ioo`,
  `PaperLib.Metric.not_kusnerProperty_of_mem_Ioo`, `PaperLib.Metric.not_kusnerFullConjecture`

## References

- R. E. A. C. Paley, *On orthogonal matrices*, J. Math. Phys. **12** (1933), 311–320,
  DOI `10.1002/sapm1933121311`.
- M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer-Verlag, Berlin, 1997,
  DOI `10.1007/978-3-642-04295-9`.
- J. Matoušek, *Lectures on Discrete Geometry*, Grad. Texts in Math. **212**, Springer, New York,
  2002, DOI `10.1007/978-1-4613-0039-7`.
- N. Alon and P. Pudlák, *Equilateral sets in $\ell_p^n$*, Geom. Funct. Anal. **13** (2003),
  467–482, DOI `10.1007/s00039-003-0418-7`.
- K. J. Swanepoel, *A problem of Kusner on equilateral sets*, Arch. Math. (Basel) **83** (2004),
  164–170, DOI `10.1007/s00013-003-4840-8`.
-/

public section

open scoped ENNReal Matrix

/-! ### 1. Legendre Character mod `7` and the $8 \times 8$ Paley Skew-Conference Matrix -/

namespace PaperLib.ZMod

/-- The quadratic residue (Legendre) character `ZMod 7 → ℤ`, taking value `0` at `0`, `1` on the
nonzero squares `{1, 2, 4}`, and `-1` on the nonsquares `{3, 5, 6}` (agreeing with Mathlib's
`legendreSym 7` via `ZMod.val`). -/
def legendreSeven (x : ZMod 7) : ℤ :=
  if x = 0 then 0 else if x = 1 ∨ x = 2 ∨ x = 4 then 1 else -1

theorem legendreSeven_def (x : ZMod 7) :
    legendreSeven x = if x = 0 then 0 else if x = 1 ∨ x = 2 ∨ x = 4 then 1 else -1 := by
  rfl

@[simp, grind =]
theorem legendreSeven_zero : legendreSeven 0 = 0 := by
  rfl

/-- Every nonzero residue modulo `7` maps under `PaperLib.ZMod.legendreSeven` to `1` or `-1`. -/
theorem legendreSeven_eq_one_or_neg_one {x : ZMod 7} (hx : x ≠ 0) :
    legendreSeven x = 1 ∨ legendreSeven x = -1 := by
  revert x hx
  decide

/-- A nonzero residue modulo `7` maps to `1` under `PaperLib.ZMod.legendreSeven` iff it is a
square in `ZMod 7`. -/
theorem legendreSeven_eq_one_iff_isSquare {x : ZMod 7} (hx : x ≠ 0) :
    legendreSeven x = 1 ↔ IsSquare x := by
  constructor
  · intro h
    have hcases : x = 1 ∨ x = 2 ∨ x = 4 := by
      revert x hx h
      decide
    rcases hcases with rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨2, by decide⟩
  · rintro ⟨r, rfl⟩
    revert r hx
    decide

/-- Because `-1 ≡ 6 (mod 7)` is a quadratic nonresidue, `PaperLib.ZMod.legendreSeven` is odd. -/
theorem legendreSeven_neg (x : ZMod 7) : legendreSeven (-x) = -legendreSeven x := by
  revert x
  decide

/-- The Legendre character modulo `7` is balanced (`∑ x, legendreSeven x = 0`). -/
theorem sum_legendreSeven : (∑ x : ZMod 7, legendreSeven x) = 0 := by
  decide

end PaperLib.ZMod

namespace PaperLib.Matrix

/-- The integer $8 \times 8$ Paley skew-conference matrix $S_8 \in \mathbb{Z}^{8 \times 8}$,
obtained by bordering the $7 \times 7$ Legendre circulant `(u, v) ↦ legendreSeven (v - u)` on
`ZMod 7` with `(0, 1, …, 1)` along the top row and `(0, -1, …, -1)ᵀ` along the first column. -/
def paleySkewEightInt : _root_.Matrix (Fin 8) (Fin 8) ℤ :=
  _root_.Matrix.of fun a b ↦
    if a = b then 0
    else if a = 0 then 1
    else if b = 0 then -1
    else PaperLib.ZMod.legendreSeven ((b.val : ZMod 7) - (a.val : ZMod 7))

theorem paleySkewEightInt_def :
    paleySkewEightInt =
      _root_.Matrix.of fun a b ↦
        if a = b then 0
        else if a = 0 then 1
        else if b = 0 then -1
        else PaperLib.ZMod.legendreSeven ((b.val : ZMod 7) - (a.val : ZMod 7)) := by
  rfl

/-- All diagonal entries of `PaperLib.Matrix.paleySkewEightInt` vanish. -/
@[simp, grind =]
theorem paleySkewEightInt_diag (a : Fin 8) : paleySkewEightInt a a = 0 := by
  simp [paleySkewEightInt]

/-- Every off-diagonal entry of `PaperLib.Matrix.paleySkewEightInt` equals `1` or `-1`. -/
theorem paleySkewEightInt_eq_one_or_neg_one {a b : Fin 8} (hab : a ≠ b) :
    paleySkewEightInt a b = 1 ∨ paleySkewEightInt a b = -1 := by
  have hsq : ∀ u v : Fin 8, u ≠ v → paleySkewEightInt u v ^ 2 = 1 := by
    decide
  exact sq_eq_one_iff.mp (hsq a b hab)

/-- Entrywise skew-symmetry of `PaperLib.Matrix.paleySkewEightInt`. -/
theorem paleySkewEightInt_symm (a b : Fin 8) :
    paleySkewEightInt b a = -paleySkewEightInt a b := by
  revert a b
  decide

/-- Matrix skew-symmetry $S_8^\top = -S_8$ over `ℤ`. -/
@[simp]
theorem transpose_paleySkewEightInt : paleySkewEightIntᵀ = -paleySkewEightInt := by
  ext a b
  exact paleySkewEightInt_symm a b

/-- Row inner products of `PaperLib.Matrix.paleySkewEightInt`: each row has squared Euclidean norm
`7`, and distinct rows are orthogonal. -/
theorem sum_paleySkewEightInt_mul_paleySkewEightInt (a b : Fin 8) :
    (∑ c : Fin 8, paleySkewEightInt a c * paleySkewEightInt b c) = if a = b then 7 else 0 := by
  revert a b
  decide

/-- Conference orthogonality $S_8 S_8^\top = 7 I_8$ over `ℤ`. -/
theorem paleySkewEightInt_mul_transpose :
    paleySkewEightInt * paleySkewEightIntᵀ =
      (7 : ℤ) • (1 : _root_.Matrix (Fin 8) (Fin 8) ℤ) := by
  ext a b
  rw [_root_.Matrix.mul_apply]
  simp only [_root_.Matrix.transpose_apply, sum_paleySkewEightInt_mul_paleySkewEightInt,
    _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Skew-conference square identity $S_8^2 = -7 I_8$ over `ℤ`. -/
@[simp]
theorem paleySkewEightInt_mul_self :
    paleySkewEightInt * paleySkewEightInt =
      -(7 : ℤ) • (1 : _root_.Matrix (Fin 8) (Fin 8) ℤ) := by
  have h := paleySkewEightInt_mul_transpose
  rw [transpose_paleySkewEightInt, mul_neg] at h
  simpa [neg_smul] using neg_eq_iff_eq_neg.mp h

/-- The real $8 \times 8$ Paley skew-conference matrix $S_8 \in \mathbb{R}^{8 \times 8}$, obtained
by casting `PaperLib.Matrix.paleySkewEightInt` entrywise to `ℝ`. -/
def paleySkewEight : _root_.Matrix (Fin 8) (Fin 8) ℝ :=
  paleySkewEightInt.map Int.cast

theorem paleySkewEight_def : paleySkewEight = paleySkewEightInt.map Int.cast := by
  rfl

theorem paleySkewEight_apply (a b : Fin 8) :
    paleySkewEight a b = (paleySkewEightInt a b : ℝ) := by
  rfl

/-- All diagonal entries of `PaperLib.Matrix.paleySkewEight` vanish. -/
@[simp, grind =]
theorem paleySkewEight_diag (a : Fin 8) : paleySkewEight a a = 0 := by
  simp [paleySkewEight]

/-- Every off-diagonal entry of `PaperLib.Matrix.paleySkewEight` equals `1` or `-1`. -/
theorem paleySkewEight_eq_one_or_neg_one {a b : Fin 8} (hab : a ≠ b) :
    paleySkewEight a b = 1 ∨ paleySkewEight a b = -1 := by
  rw [paleySkewEight_apply]
  rcases paleySkewEightInt_eq_one_or_neg_one hab with h | h <;> simp [h]

/-- Every off-diagonal entry of `PaperLib.Matrix.paleySkewEight` has absolute value `1`. -/
theorem abs_paleySkewEight_of_ne {a b : Fin 8} (hab : a ≠ b) :
    |paleySkewEight a b| = 1 := by
  rcases paleySkewEight_eq_one_or_neg_one hab with h | h <;> simp [h]

/-- Entrywise skew-symmetry of `PaperLib.Matrix.paleySkewEight`. -/
theorem paleySkewEight_symm (a b : Fin 8) :
    paleySkewEight b a = -paleySkewEight a b := by
  rw [paleySkewEight_apply, paleySkewEight_apply, paleySkewEightInt_symm, Int.cast_neg]

/-- Matrix skew-symmetry $S_8^\top = -S_8$ over `ℝ`. -/
@[simp]
theorem transpose_paleySkewEight : paleySkewEightᵀ = -paleySkewEight := by
  ext a b
  exact paleySkewEight_symm a b

/-- Row inner products of `PaperLib.Matrix.paleySkewEight`: each row has squared Euclidean norm `7`,
and distinct rows are orthogonal. -/
theorem sum_paleySkewEight_mul_paleySkewEight (a b : Fin 8) :
    (∑ c : Fin 8, paleySkewEight a c * paleySkewEight b c) = if a = b then 7 else 0 := by
  have hint := congr_arg (Int.cast (R := ℝ)) (sum_paleySkewEightInt_mul_paleySkewEightInt a b)
  push_cast at hint
  simpa only [paleySkewEight_apply] using hint

/-- Conference orthogonality $S_8 S_8^\top = 7 I_8$ over `ℝ`. -/
theorem paleySkewEight_mul_transpose :
    paleySkewEight * paleySkewEightᵀ = (7 : ℝ) • (1 : _root_.Matrix (Fin 8) (Fin 8) ℝ) := by
  ext a b
  rw [_root_.Matrix.mul_apply]
  simp only [_root_.Matrix.transpose_apply, sum_paleySkewEight_mul_paleySkewEight,
    _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Skew-conference square identity $S_8^2 = -7 I_8$ over `ℝ`. -/
@[simp]
theorem paleySkewEight_mul_self :
    paleySkewEight * paleySkewEight = -(7 : ℝ) • (1 : _root_.Matrix (Fin 8) (Fin 8) ℝ) := by
  have h := paleySkewEight_mul_transpose
  rw [transpose_paleySkewEight, mul_neg] at h
  simpa [neg_smul] using neg_eq_iff_eq_neg.mp h

/-! ### 2. Binary Indexing of `Fin 8` and the Sign-Blind $8$-Point Paley Frame -/

/-- Explicit binary equivalence `(Fin 3 → ZMod 2) ≃ Fin 8` sending `i` to
`(i 0).val + 2 * (i 1).val + 4 * (i 2).val`. -/
def f2TripleEquivFin8 : (Fin 3 → ZMod 2) ≃ Fin 8 where
  toFun i :=
    ⟨(i 0).val + 2 * (i 1).val + 4 * (i 2).val, by
      have h0 : (i 0).val < 2 := (i 0).val_lt
      have h1 : (i 1).val < 2 := (i 1).val_lt
      have h2 : (i 2).val < 2 := (i 2).val_lt
      omega⟩
  invFun c j := ((c.val / 2 ^ j.val : ℕ) : ZMod 2)
  left_inv := by
    intro i
    revert i
    decide
  right_inv := by
    intro c
    revert c
    decide

@[simp, grind =]
theorem val_f2TripleEquivFin8 (i : Fin 3 → ZMod 2) :
    (f2TripleEquivFin8 i).val = (i 0).val + 2 * (i 1).val + 4 * (i 2).val := by
  rfl

@[simp, grind =]
theorem f2TripleEquivFin8_symm_apply (c : Fin 8) (j : Fin 3) :
    f2TripleEquivFin8.symm c j = ((c.val / 2 ^ j.val : ℕ) : ZMod 2) := by
  rfl

/-- Sign-blind $8$-point Paley frame coordinate $q_i(a)_c \in \mathbb{R}$ for $a \in \mathbb{R}$,
$i \in \mathbb{F}_2^3$, and $c \in \{0, \dots, 7\}$, equal to $a$ on the diagonal slot
`c = f2TripleEquivFin8 i` and to `paleySkewEight (f2TripleEquivFin8 i) c` off the diagonal. -/
def paleyFrameCoord (a : ℝ) (i : Fin 3 → ZMod 2) (c : Fin 8) : ℝ :=
  if c = f2TripleEquivFin8 i then a else paleySkewEight (f2TripleEquivFin8 i) c

theorem paleyFrameCoord_def (a : ℝ) (i : Fin 3 → ZMod 2) (c : Fin 8) :
    paleyFrameCoord a i c =
      if c = f2TripleEquivFin8 i then a else paleySkewEight (f2TripleEquivFin8 i) c := by
  rfl

@[simp, grind =]
theorem paleyFrameCoord_same (a : ℝ) (i : Fin 3 → ZMod 2) :
    paleyFrameCoord a i (f2TripleEquivFin8 i) = a := by
  simp [paleyFrameCoord]

theorem paleyFrameCoord_of_ne (a : ℝ) {i : Fin 3 → ZMod 2} {c : Fin 8}
    (hc : c ≠ f2TripleEquivFin8 i) :
    paleyFrameCoord a i c = paleySkewEight (f2TripleEquivFin8 i) c := by
  exact ite_eq_right hc

/-- For `1 ≤ a`, every vector `paleyFrameCoord a i` of the Paley frame has $\ell_p^p$-norm
`a ^ p + 7`. -/
theorem sum_abs_paleyFrameCoord_rpow {p a : ℝ} (ha : 1 ≤ a) (i : Fin 3 → ZMod 2) :
    (∑ c : Fin 8, |paleyFrameCoord a i c| ^ p) = a ^ p + 7 := by
  let c₀ : Fin 8 := f2TripleEquivFin8 i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₀)]
  have hhead : |paleyFrameCoord a i c₀| ^ p = a ^ p := by
    rw [paleyFrameCoord_same, abs_of_nonneg (by linarith : 0 ≤ a)]
  have htail : (∑ c ∈ Finset.univ.erase c₀, |paleyFrameCoord a i c| ^ p) = 7 := by
    have hcongr : ∀ c ∈ Finset.univ.erase c₀, |paleyFrameCoord a i c| ^ p = (1 : ℝ) := by
      intro c hc
      have hne : c ≠ c₀ := Finset.ne_of_mem_erase hc
      rw [paleyFrameCoord_of_ne a hne, abs_paleySkewEight_of_ne hne.symm, Real.one_rpow]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_fin]
    norm_num
  rw [hhead, htail]

private lemma card_erase_two_paleySkewEightInt_ne_mul {u v : Fin 8} (huv : u ≠ v) (b : Bool) :
    (((Finset.univ.erase u).erase v).filter fun c ↦
      ¬ paleySkewEightInt u c = (if b then 1 else -1) * paleySkewEightInt v c).card = 3 := by
  suffices ∀ x y : Fin 8, x ≠ y → ∀ d : Bool,
      (((Finset.univ.erase x).erase y).filter fun c ↦
        ¬ paleySkewEightInt x c = (if d then 1 else -1) * paleySkewEightInt y c).card = 3 from
    this u v huv b
  decide

private lemma sum_erase_two_paleySkewEight_sub_rpow {p ε : ℝ} (hp : 0 < p)
    (hε : ε = 1 ∨ ε = -1) {u v : Fin 8} (huv : u ≠ v) :
    (∑ c ∈ (Finset.univ.erase u).erase v,
      |paleySkewEight u c - ε * paleySkewEight v c| ^ p) = 3 * (2 : ℝ) ^ p := by
  let rest : Finset (Fin 8) := (Finset.univ.erase u).erase v
  let b : Bool := decide (ε = 1)
  let δ : ℤ := if b then 1 else -1
  have hε_eq : ε = (δ : ℝ) := by
    rcases hε with rfl | rfl <;> simp [δ, b]
  have hδ : δ = 1 ∨ δ = -1 := by
    cases b <;> simp [δ]
  have hcongr : ∀ c ∈ rest,
      |paleySkewEight u c - ε * paleySkewEight v c| ^ p =
        if paleySkewEightInt u c = δ * paleySkewEightInt v c then 0 else (2 : ℝ) ^ p := by
    intro c hc
    have hcu : u ≠ c := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)).symm
    have hcv : v ≠ c := (Finset.ne_of_mem_erase hc).symm
    rw [hε_eq, paleySkewEight_apply, paleySkewEight_apply]
    by_cases heq : paleySkewEightInt u c = δ * paleySkewEightInt v c
    · rw [ite_eq_left heq, ← Int.cast_mul, ← Int.cast_sub, heq, sub_self, Int.cast_zero,
        abs_zero, Real.zero_rpow hp.ne']
    · rw [ite_eq_right heq]
      have habs :
          |(paleySkewEightInt u c : ℝ) - (δ : ℝ) * (paleySkewEightInt v c : ℝ)| = 2 := by
        rcases paleySkewEightInt_eq_one_or_neg_one hcu with h1 | h1 <;>
          rcases paleySkewEightInt_eq_one_or_neg_one hcv with h2 | h2 <;>
          rcases hδ with h3 | h3 <;> simp [h1, h2, h3] at heq ⊢ <;> norm_num
      rw [habs]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, card_erase_two_paleySkewEightInt_ne_mul huv b, nsmul_eq_mul]
  norm_num

/-- **Sign-blind pairwise $\ell_p^p$-distance identity for the $8$-point Paley frame**: for `0 < p`,
`1 ≤ a`, signs `σ₁, σ₂ ∈ {1, -1}`, and distinct indices `i ≠ i'` in `Fin 3 → ZMod 2`,
`∑ c, |σ₁ * paleyFrameCoord a i c - σ₂ * paleyFrameCoord a i' c| ^ p =
(a + 1) ^ p + (a - 1) ^ p + 3 * 2 ^ p`. -/
theorem sum_abs_mul_paleyFrameCoord_sub_rpow {p a σ₁ σ₂ : ℝ} (hp : 0 < p) (ha : 1 ≤ a)
    (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) {i i' : Fin 3 → ZMod 2} (hi : i ≠ i') :
    (∑ c : Fin 8, |σ₁ * paleyFrameCoord a i c - σ₂ * paleyFrameCoord a i' c| ^ p) =
      (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p := by
  let ε : ℝ := σ₁ * σ₂
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp [ε]
  have hfactor : ∀ c : Fin 8,
      |σ₁ * paleyFrameCoord a i c - σ₂ * paleyFrameCoord a i' c| =
        |paleyFrameCoord a i c - ε * paleyFrameCoord a i' c| := by
    intro c
    rcases hσ₁ with rfl | rfl
    · simp [ε]
    · rw [show (-1 : ℝ) * paleyFrameCoord a i c - σ₂ * paleyFrameCoord a i' c =
          -(paleyFrameCoord a i c - (-1 * σ₂) * paleyFrameCoord a i' c) by ring, abs_neg]
  simp_rw [hfactor]
  let u : Fin 8 := f2TripleEquivFin8 i
  let v : Fin 8 := f2TripleEquivFin8 i'
  have huv : u ≠ v := f2TripleEquivFin8.injective.ne hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  have hpair : |paleyFrameCoord a i u - ε * paleyFrameCoord a i' u| ^ p +
      |paleyFrameCoord a i v - ε * paleyFrameCoord a i' v| ^ p =
        (a + 1) ^ p + (a - 1) ^ p := by
    have hu : paleyFrameCoord a i u - ε * paleyFrameCoord a i' u =
        a + ε * paleySkewEight u v := by
      rw [paleyFrameCoord_same, paleyFrameCoord_of_ne a huv, paleySkewEight_symm]
      ring
    have hv : |paleyFrameCoord a i v - ε * paleyFrameCoord a i' v| =
        |a - ε * paleySkewEight u v| := by
      rw [paleyFrameCoord_of_ne a huv.symm, paleyFrameCoord_same]
      rcases hε with hε1 | hε1 <;> rw [hε1]
      · simpa using abs_sub_comm (paleySkewEight u v) a
      · rw [show paleySkewEight u v - -1 * a = a + paleySkewEight u v by ring,
          show a - -1 * paleySkewEight u v = a + paleySkewEight u v by ring]
    rw [hu, hv]
    have hs : ε * paleySkewEight u v = 1 ∨ ε * paleySkewEight u v = -1 := by
      rcases hε with hε1 | hε1 <;>
        rcases paleySkewEight_eq_one_or_neg_one huv with h | h <;> simp [hε1, h]
    rcases hs with hs | hs <;> rw [hs]
    · rw [abs_of_nonneg (by linarith : 0 ≤ a + 1), abs_of_nonneg (by linarith : 0 ≤ a - 1)]
    · rw [show a + -1 = a - 1 by ring, show a - -1 = a + 1 by ring,
        abs_of_nonneg (by linarith : 0 ≤ a - 1), abs_of_nonneg (by linarith : 0 ≤ a + 1),
        add_comm]
  have hrest_congr : ∀ c ∈ (Finset.univ.erase u).erase v,
      |paleyFrameCoord a i c - ε * paleyFrameCoord a i' c| ^ p =
        |paleySkewEight u c - ε * paleySkewEight v c| ^ p := by
    intro c hc
    have hcv : c ≠ v := Finset.ne_of_mem_erase hc
    have hcu : c ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
    rw [paleyFrameCoord_of_ne a hcu, paleyFrameCoord_of_ne a hcv]
  rw [Finset.sum_congr rfl hrest_congr, sum_erase_two_paleySkewEight_sub_rpow hp hε huv,
    ← add_assoc, hpair]

/-- The $8$-dimensional Paley frame vector `q_i(a)` in
`PiLp (ENNReal.ofReal p) (fun _ : Fin 8 ↦ ℝ)`, defined as
`WithLp.toLp (ENNReal.ofReal p) (paleyFrameCoord a i)`. -/
noncomputable def paleyFrameVec (p a : ℝ) (i : Fin 3 → ZMod 2) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin 8 ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) (paleyFrameCoord a i)

theorem paleyFrameVec_def (p a : ℝ) (i : Fin 3 → ZMod 2) :
    paleyFrameVec p a i = WithLp.toLp (ENNReal.ofReal p) (paleyFrameCoord a i) := by
  rfl

@[simp, grind =]
theorem ofLp_paleyFrameVec (p a : ℝ) (i : Fin 3 → ZMod 2) :
    WithLp.ofLp (paleyFrameVec p a i) = paleyFrameCoord a i := by
  rfl

private lemma norm_rpow_ofReal_fin8 {p : ℝ} (hp : 0 < p)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin 8 ↦ ℝ)) :
    ‖v‖ ^ p = ∑ c : Fin 8, |v c| ^ p := by
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [hto]; exact hp), hto]
  have hsum_nonneg : 0 ≤ ∑ c : Fin 8, ‖v c‖ ^ p :=
    Finset.sum_nonneg fun c _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]
  simp_rw [Real.norm_eq_abs]

/-- For `1 ≤ p`, `1 ≤ a`, and every `i : Fin 3 → ZMod 2`,
`‖paleyFrameVec p a i‖ ^ p = a ^ p + 7`. -/
theorem norm_paleyFrameVec_rpow {p a : ℝ} (hp : 1 ≤ p) (ha : 1 ≤ a) (i : Fin 3 → ZMod 2) :
    ‖paleyFrameVec p a i‖ ^ p = a ^ p + 7 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [norm_rpow_ofReal_fin8 hp0]
  exact sum_abs_paleyFrameCoord_rpow ha i

/-- For `1 ≤ p`, `1 ≤ a`, and distinct `i ≠ i'` in `Fin 3 → ZMod 2`,
`‖paleyFrameVec p a i - paleyFrameVec p a i'‖ ^ p = (a + 1) ^ p + (a - 1) ^ p + 3 * 2 ^ p`. -/
theorem norm_sub_paleyFrameVec_rpow {p a : ℝ} (hp : 1 ≤ p) (ha : 1 ≤ a)
    {i i' : Fin 3 → ZMod 2} (hi : i ≠ i') :
    ‖paleyFrameVec p a i - paleyFrameVec p a i'‖ ^ p =
      (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [norm_rpow_ofReal_fin8 hp0]
  simpa only [PiLp.sub_apply, ofLp_paleyFrameVec, one_mul] using
    sum_abs_mul_paleyFrameCoord_sub_rpow hp0 ha (Or.inl rfl) (Or.inl rfl) hi

/-- For `1 ≤ p`, `1 ≤ a`, and distinct `i ≠ i'` in `Fin 3 → ZMod 2`,
`‖paleyFrameVec p a i + paleyFrameVec p a i'‖ ^ p = (a + 1) ^ p + (a - 1) ^ p + 3 * 2 ^ p`. -/
theorem norm_add_paleyFrameVec_rpow {p a : ℝ} (hp : 1 ≤ p) (ha : 1 ≤ a)
    {i i' : Fin 3 → ZMod 2} (hi : i ≠ i') :
    ‖paleyFrameVec p a i + paleyFrameVec p a i'‖ ^ p =
      (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [norm_rpow_ofReal_fin8 hp0]
  have hEq : ∀ c : Fin 8,
      |paleyFrameCoord a i c + paleyFrameCoord a i' c| =
        |1 * paleyFrameCoord a i c - -1 * paleyFrameCoord a i' c| :=
    fun c ↦ by ring_nf
  simpa only [PiLp.add_apply, ofLp_paleyFrameVec, hEq] using
    sum_abs_mul_paleyFrameCoord_sub_rpow hp0 ha (Or.inl rfl) (Or.inr rfl) hi

end PaperLib.Matrix

/-! ### 3. Swanepoel's $16m$-Point Equilateral Construction in $\ell_p^{16m - 8}$ ($1 < p < 2$) -/

namespace PaperLib.Metric

/-- Structured coordinate index for Swanepoel's construction at dyadic scale $m = 2^k$: the
disjoint union of `(Fin k → ZMod 2) × Fin 8` (`8 * 2 ^ k` front coordinates) and
`(Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0}` (`8 * (2 ^ k - 1)` back coordinates). -/
abbrev LowExpCoord (k : ℕ) : Type :=
  ((Fin k → ZMod 2) × Fin 8) ⊕ ((Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0})

/-- The structured coordinate type `PaperLib.Metric.LowExpCoord k` has cardinality
`16 * 2 ^ k - 8`. -/
theorem card_lowExpCoord (k : ℕ) : Fintype.card (LowExpCoord k) = 16 * 2 ^ k - 8 := by
  have hk_card : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
    rw [Fintype.card_fun, _root_.ZMod.card, Fintype.card_fin]
  have h3_card : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    decide
  have hsub_card : Fintype.card {t : Fin k → ZMod 2 // t ≠ 0} = 2 ^ k - 1 := by
    rw [Fintype.card_subtype_compl, hk_card, Fintype.card_subtype_eq]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  dsimp only [LowExpCoord]
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hk_card,
    Fintype.card_fin, h3_card, hsub_card]
  omega

/-- Canonical equivalence `LowExpCoord k ≃ Fin (16 * 2 ^ k - 8)`. -/
noncomputable def lowExpCoordEquivFin (k : ℕ) : LowExpCoord k ≃ Fin (16 * 2 ^ k - 8) :=
  Fintype.equivFinOfCardEq (card_lowExpCoord k)

/-- Explicit coordinate vector on `PaperLib.Metric.LowExpCoord k` for Swanepoel's
`(16 * 2 ^ k)`-point family: front `(r, c)` coordinates carry signed Walsh–Hadamard blocks of
`PaperLib.Matrix.paleyFrameCoord`, and back `(j, t)` coordinates (`t ≠ 0`) carry Walsh–Hadamard
signs of amplitude `((2 ^ (p - 3) * (a ^ p + 7)) ^ (1 / p)) / 2`. -/
noncomputable def swanepoelRawCoord (p a : ℝ) {k : ℕ}
    (u : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)) : LowExpCoord k → ℝ
  | Sum.inl (r, c) =>
      ((u.1 : ℤ) : ℝ) * PaperLib.ZMod.twoSign (r ⬝ᵥ u.2.2) *
        PaperLib.Matrix.paleyFrameCoord a u.2.1 c
  | Sum.inr (j, t) =>
      ((2 : ℝ) ^ (p - 3) * (a ^ p + 7)) ^ (1 / p) / 2 *
        PaperLib.ZMod.twoSign (u.2.1 ⬝ᵥ j + u.2.2 ⬝ᵥ t.1)

@[simp, grind =]
theorem swanepoelRawCoord_inl (p a : ℝ) {k : ℕ}
    (u : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)) (r : Fin k → ZMod 2) (c : Fin 8) :
    swanepoelRawCoord p a u (Sum.inl (r, c)) =
      ((u.1 : ℤ) : ℝ) * PaperLib.ZMod.twoSign (r ⬝ᵥ u.2.2) *
        PaperLib.Matrix.paleyFrameCoord a u.2.1 c := by
  rfl

@[simp, grind =]
theorem swanepoelRawCoord_inr (p a : ℝ) {k : ℕ}
    (u : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)) (j : Fin 3 → ZMod 2)
    (t : {t : Fin k → ZMod 2 // t ≠ 0}) :
    swanepoelRawCoord p a u (Sum.inr (j, t)) =
      ((2 : ℝ) ^ (p - 3) * (a ^ p + 7)) ^ (1 / p) / 2 *
        PaperLib.ZMod.twoSign (u.2.1 ⬝ᵥ j + u.2.2 ⬝ᵥ t.1) := by
  rfl

/-- Point in `PiLp (ENNReal.ofReal p) (fun _ : Fin (16 * 2 ^ k - 8) ↦ ℝ)` indexed by
`(σ, i, s) : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)`, transporting
`PaperLib.Metric.swanepoelRawCoord` along `PaperLib.Metric.lowExpCoordEquivFin k`. -/
noncomputable def swanepoelPoint (p a : ℝ) (k : ℕ)
    (u : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin (16 * 2 ^ k - 8) ↦ ℝ) :=
  WithLp.toLp (ENNReal.ofReal p) fun idx ↦
    swanepoelRawCoord p a u ((lowExpCoordEquivFin k).symm idx)

theorem swanepoelPoint_def (p a : ℝ) (k : ℕ)
    (u : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)) :
    swanepoelPoint p a k u =
      WithLp.toLp (ENNReal.ofReal p) fun idx ↦
        swanepoelRawCoord p a u ((lowExpCoordEquivFin k).symm idx) := by
  rfl

@[simp, grind =]
theorem swanepoelPoint_apply (p a : ℝ) (k : ℕ)
    (u : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)) (idx : Fin (16 * 2 ^ k - 8)) :
    swanepoelPoint p a k u idx =
      swanepoelRawCoord p a u ((lowExpCoordEquivFin k).symm idx) := by
  rfl

private def unitToZMod2 (σ : ℤˣ) : ZMod 2 :=
  if σ = 1 then 0 else 1

private lemma twoSign_unitToZMod2 (σ : ℤˣ) :
    PaperLib.ZMod.twoSign (unitToZMod2 σ) = ((σ : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [unitToZMod2]

private lemma unit_mul_twoSign_eq_one_or_neg_one (σ : ℤˣ) (x : ZMod 2) :
    ((σ : ℤ) : ℝ) * PaperLib.ZMod.twoSign x = 1 ∨
      ((σ : ℤ) : ℝ) * PaperLib.ZMod.twoSign x = -1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    rcases PaperLib.ZMod.twoSign_eq_one_or_neg_one x with h | h <;> simp [h]

private lemma zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z
  decide

private lemma zmod2_vec_add_self {n : ℕ} (v : Fin n → ZMod 2) : v + v = 0 := by
  ext x
  exact zmod2_add_self (v x)

private lemma zmod2_eq_of_add_eq_zero (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b h
  decide

private lemma zmod2_add_eq_iff_not_eq (a₁ b₁ a₂ b₂ : ZMod 2) :
    a₁ + b₁ = a₂ + b₂ ↔ ¬ b₁ + b₂ = a₁ + a₂ + 1 := by
  revert a₁ b₁ a₂ b₂
  decide

private lemma zmod2_add_ne_iff (a₁ b₁ a₂ b₂ : ZMod 2) :
    a₁ + b₁ ≠ a₂ + b₂ ↔ (a₁ + a₂) + (b₁ + b₂) = 1 := by
  revert a₁ b₁ a₂ b₂
  decide

private lemma zmod2_vec_add_ne_zero {n : ℕ} {x y : Fin n → ZMod 2} (hxy : x ≠ y) :
    x + y ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
  intro hsum
  exact hj (zmod2_eq_of_add_eq_zero (x j) (y j) (congr_fun hsum j))

private lemma card_filter_dotProduct_eq_of_pos {k : ℕ} (hk : 1 ≤ k) {v : Fin k → ZMod 2}
    (hv : v ≠ 0) (b : ZMod 2) :
    (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = b).card = 2 ^ (k - 1) := by
  match b with
  | 0 => exact PaperLib.ZMod.card_filter_dotProduct_eq_zero_of_pos hk hv
  | 1 => exact PaperLib.ZMod.card_filter_dotProduct_eq_one_of_pos hk hv

private lemma front_sum_same_paley_same_vec {p a : ℝ} {k : ℕ} (ha : 1 ≤ a)
    {σ σ' : ℤˣ} (hσ : σ ≠ σ') (i : Fin 3 → ZMod 2) (s : Fin k → ZMod 2) :
    (∑ rc : (Fin k → ZMod 2) × Fin 8,
      |swanepoelRawCoord p a (σ, i, s) (Sum.inl rc) -
        swanepoelRawCoord p a (σ', i, s) (Sum.inl rc)| ^ p) =
      (2 : ℝ) ^ p * (2 ^ k : ℝ) * (a ^ p + 7) := by
  have hdiff : |((σ : ℤ) : ℝ) - ((σ' : ℤ) : ℝ)| = 2 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or σ' with rfl | rfl
    · exact (hσ rfl).elim
    · norm_num
    · norm_num
    · exact (hσ rfl).elim
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r : Fin k → ZMod 2,
      (∑ c : Fin 8,
        |swanepoelRawCoord p a (σ, i, s) (Sum.inl (r, c)) -
          swanepoelRawCoord p a (σ', i, s) (Sum.inl (r, c))| ^ p) =
        (2 : ℝ) ^ p * (a ^ p + 7) := by
    intro r
    have hterm : ∀ c : Fin 8,
        |swanepoelRawCoord p a (σ, i, s) (Sum.inl (r, c)) -
          swanepoelRawCoord p a (σ', i, s) (Sum.inl (r, c))| ^ p =
          (2 : ℝ) ^ p * |PaperLib.Matrix.paleyFrameCoord a i c| ^ p := by
      intro c
      simp only [swanepoelRawCoord_inl]
      rw [show ((σ : ℤ) : ℝ) * PaperLib.ZMod.twoSign (r ⬝ᵥ s) *
            PaperLib.Matrix.paleyFrameCoord a i c -
          ((σ' : ℤ) : ℝ) * PaperLib.ZMod.twoSign (r ⬝ᵥ s) *
            PaperLib.Matrix.paleyFrameCoord a i c =
          (((σ : ℤ) : ℝ) - ((σ' : ℤ) : ℝ)) * PaperLib.ZMod.twoSign (r ⬝ᵥ s) *
            PaperLib.Matrix.paleyFrameCoord a i c by ring,
        abs_mul, abs_mul, hdiff, PaperLib.ZMod.abs_twoSign, mul_one,
        Real.mul_rpow (by positivity) (abs_nonneg _)]
    simp_rw [hterm, ← Finset.mul_sum, PaperLib.Matrix.sum_abs_paleyFrameCoord_rpow ha i]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, _root_.ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private lemma front_sum_same_paley_ne_vec {p a : ℝ} {k : ℕ} (hp : 0 < p) (ha : 1 ≤ a)
    (hk : 1 ≤ k) (σ σ' : ℤˣ) (i : Fin 3 → ZMod 2) {s s' : Fin k → ZMod 2} (hs : s ≠ s') :
    (∑ rc : (Fin k → ZMod 2) × Fin 8,
      |swanepoelRawCoord p a (σ, i, s) (Sum.inl rc) -
        swanepoelRawCoord p a (σ', i, s') (Sum.inl rc)| ^ p) =
      (2 : ℝ) ^ (p - 1) * (2 ^ k : ℝ) * (a ^ p + 7) := by
  rw [Fintype.sum_prod_type]
  let c₀ : ZMod 2 := unitToZMod2 σ + unitToZMod2 σ' + 1
  have hinner : ∀ r : Fin k → ZMod 2,
      (∑ c : Fin 8,
        |swanepoelRawCoord p a (σ, i, s) (Sum.inl (r, c)) -
          swanepoelRawCoord p a (σ', i, s') (Sum.inl (r, c))| ^ p) =
        if r ⬝ᵥ (s + s') = c₀ then (2 : ℝ) ^ p * (a ^ p + 7) else 0 := by
    intro r
    have hcoef : ∀ c : Fin 8,
        |swanepoelRawCoord p a (σ, i, s) (Sum.inl (r, c)) -
          swanepoelRawCoord p a (σ', i, s') (Sum.inl (r, c))| ^ p =
          |PaperLib.ZMod.twoSign (unitToZMod2 σ + r ⬝ᵥ s) -
            PaperLib.ZMod.twoSign (unitToZMod2 σ' + r ⬝ᵥ s')| ^ p *
            |PaperLib.Matrix.paleyFrameCoord a i c| ^ p := by
      intro c
      simp only [swanepoelRawCoord_inl, ← twoSign_unitToZMod2, ← PaperLib.ZMod.twoSign_add]
      rw [← sub_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    simp_rw [hcoef, ← Finset.mul_sum, PaperLib.Matrix.sum_abs_paleyFrameCoord_rpow ha i,
      PaperLib.ZMod.abs_twoSign_sub_twoSign]
    have heq_iff : unitToZMod2 σ + r ⬝ᵥ s = unitToZMod2 σ' + r ⬝ᵥ s' ↔
        ¬ r ⬝ᵥ (s + s') = c₀ := by
      rw [zmod2_add_eq_iff_not_eq, ← dotProduct_add]
    by_cases hr : r ⬝ᵥ (s + s') = c₀
    · simp [heq_iff, hr]
    · simp [heq_iff, Real.zero_rpow hp.ne']
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_filter_dotProduct_eq_of_pos hk (zmod2_vec_add_ne_zero hs) c₀, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) by simp,
      ← Real.rpow_add two_pos]
    ring_nf
  simp only [Nat.succ_sub_one, pow_succ, Nat.cast_pow, Nat.cast_ofNat, h2p]
  ring

private lemma front_sum_ne_paley {p a : ℝ} {k : ℕ} (hp : 0 < p) (ha : 1 ≤ a)
    (σ σ' : ℤˣ) {i i' : Fin 3 → ZMod 2} (hi : i ≠ i') (s s' : Fin k → ZMod 2) :
    (∑ rc : (Fin k → ZMod 2) × Fin 8,
      |swanepoelRawCoord p a (σ, i, s) (Sum.inl rc) -
        swanepoelRawCoord p a (σ', i', s') (Sum.inl rc)| ^ p) =
      (2 ^ k : ℝ) * ((a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p) := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ r : Fin k → ZMod 2,
      (∑ c : Fin 8,
        |swanepoelRawCoord p a (σ, i, s) (Sum.inl (r, c)) -
          swanepoelRawCoord p a (σ', i', s') (Sum.inl (r, c))| ^ p) =
        (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p := by
    intro r
    simp only [swanepoelRawCoord_inl]
    exact PaperLib.Matrix.sum_abs_mul_paleyFrameCoord_sub_rpow hp ha
      (unit_mul_twoSign_eq_one_or_neg_one σ (r ⬝ᵥ s))
      (unit_mul_twoSign_eq_one_or_neg_one σ' (r ⬝ᵥ s')) hi
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, _root_.ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma card_prod_dotProduct_add_eq_one {k : ℕ} {u : Fin 3 → ZMod 2}
    {v : Fin k → ZMod 2} (huv : u ≠ 0 ∨ v ≠ 0) :
    (Finset.univ.filter fun jt : (Fin 3 → ZMod 2) × (Fin k → ZMod 2) ↦
      u ⬝ᵥ jt.1 + v ⬝ᵥ jt.2 = 1).card = 4 * 2 ^ k := by
  let w₀ : Fin (3 + k) → ZMod 2 := Fin.append u v
  have hw₀ : w₀ ≠ 0 := by
    rcases huv with hu | hv
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
      intro h0
      exact hj (by simpa [w₀, Fin.append_left] using congr_fun h0 (Fin.castAdd k j))
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp hv
      intro h0
      exact ht (by simpa [w₀, Fin.append_right] using congr_fun h0 (Fin.natAdd 3 t))
  have hbij : (Finset.univ.filter fun jt : (Fin 3 → ZMod 2) × (Fin k → ZMod 2) ↦
      u ⬝ᵥ jt.1 + v ⬝ᵥ jt.2 = 1).card =
      (Finset.univ.filter fun w : Fin (3 + k) → ZMod 2 ↦ w ⬝ᵥ w₀ = 1).card := by
    refine Finset.card_bij (fun jt _ ↦ Fin.append jt.1 jt.2) ?_ ?_ ?_
    · intro jt hjt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjt ⊢
      rw [dotProduct, Fin.sum_univ_add]
      simp only [w₀, Fin.append_left, Fin.append_right, mul_comm]
      exact hjt
    · rintro ⟨j₁, t₁⟩ _ ⟨j₂, t₂⟩ _ heq
      ext x
      · simpa [Fin.append_left] using congr_fun heq (Fin.castAdd k x)
      · simpa [Fin.append_right] using congr_fun heq (Fin.natAdd 3 x)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨(fun j ↦ w (Fin.castAdd k j), fun t ↦ w (Fin.natAdd 3 t)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [dotProduct]
        rw [dotProduct, Fin.sum_univ_add] at hw
        simpa only [w₀, Fin.append_left, Fin.append_right, mul_comm] using hw
      · ext idx
        refine Fin.addCases (fun j ↦ ?_) (fun t ↦ ?_) idx
        · simp [Fin.append_left]
        · simp [Fin.append_right]
  rw [hbij, PaperLib.ZMod.card_filter_dotProduct_eq_one hw₀, pow_add]
  omega

private lemma card_back_diff_split {k : ℕ} (u : Fin 3 → ZMod 2) (v : Fin k → ZMod 2) :
    (Finset.univ.filter fun jt : (Fin 3 → ZMod 2) × (Fin k → ZMod 2) ↦
      u ⬝ᵥ jt.1 + v ⬝ᵥ jt.2 = 1).card =
      (Finset.univ.filter fun j : Fin 3 → ZMod 2 ↦ u ⬝ᵥ j = 1).card +
      (Finset.univ.filter fun jt : (Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0} ↦
        u ⬝ᵥ jt.1 + v ⬝ᵥ jt.2.1 = 1).card := by
  let F := Finset.univ.filter fun jt : (Fin 3 → ZMod 2) × (Fin k → ZMod 2) ↦
    u ⬝ᵥ jt.1 + v ⬝ᵥ jt.2 = 1
  rw [← Finset.card_filter_add_card_filter_not (s := F) (fun jt ↦ jt.2 = 0)]
  congr 1
  · refine Finset.card_bij (fun jt _ ↦ jt.1) ?_ ?_ ?_
    · rintro ⟨j, t⟩ hjt
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hjt ⊢
      rcases hjt with ⟨h1, rfl⟩
      simpa using h1
    · rintro ⟨j₁, t₁⟩ h₁ ⟨j₂, t₂⟩ h₂ hj
      simp only [F, Finset.mem_filter] at h₁ h₂
      exact Prod.ext hj (h₁.2.trans h₂.2.symm)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨(j, 0), ?_, rfl⟩
      simp [F, hj]
  · refine Finset.card_bij (fun jt hjt ↦ (jt.1, ⟨jt.2, (Finset.mem_filter.mp hjt).2⟩)) ?_ ?_ ?_
    · rintro ⟨j, t⟩ hjt
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hjt ⊢
      exact hjt.1
    · rintro ⟨j₁, t₁⟩ _ ⟨j₂, t₂⟩ _ heq
      injection heq with hj ht
      exact Prod.ext hj (congr_arg Subtype.val ht)
    · rintro ⟨j, ⟨t, ht⟩⟩ hjt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjt
      refine ⟨(j, t), ?_, rfl⟩
      simp [F, hjt, ht]

private lemma back_sum_eq_card_mul {p a : ℝ} {k : ℕ} (hp : 0 < p) (ha : 1 ≤ a)
    (σ σ' : ℤˣ) (i i' : Fin 3 → ZMod 2) (s s' : Fin k → ZMod 2) :
    (∑ jt : (Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0},
      |swanepoelRawCoord p a (σ, i, s) (Sum.inr jt) -
        swanepoelRawCoord p a (σ', i', s') (Sum.inr jt)| ^ p) =
      ((Finset.univ.filter fun jt : (Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0} ↦
        (i + i') ⬝ᵥ jt.1 + (s + s') ⬝ᵥ jt.2.1 = 1).card : ℝ) *
        ((2 : ℝ) ^ (p - 3) * (a ^ p + 7)) := by
  let R : ℝ := a ^ p + 7
  let α : ℝ := ((2 : ℝ) ^ (p - 3) * R) ^ (1 / p) / 2
  have hα_pos : 0 < α := by positivity
  have h2α : (2 * α) ^ p = (2 : ℝ) ^ (p - 3) * R := by
    have hmul : 2 * α = ((2 : ℝ) ^ (p - 3) * R) ^ (1 / p) := by ring
    rw [hmul, one_div, Real.rpow_inv_rpow (by positivity) hp.ne']
  have hterm : ∀ jt : (Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0},
      |swanepoelRawCoord p a (σ, i, s) (Sum.inr jt) -
        swanepoelRawCoord p a (σ', i', s') (Sum.inr jt)| ^ p =
        if (i + i') ⬝ᵥ jt.1 + (s + s') ⬝ᵥ jt.2.1 = 1 then
          (2 : ℝ) ^ (p - 3) * R
        else 0 := by
    rintro ⟨j, t⟩
    simp only [swanepoelRawCoord_inr]
    change |α * PaperLib.ZMod.twoSign (i ⬝ᵥ j + s ⬝ᵥ t.1) -
      α * PaperLib.ZMod.twoSign (i' ⬝ᵥ j + s' ⬝ᵥ t.1)| ^ p = _
    rw [← mul_sub, abs_mul, abs_of_pos hα_pos, PaperLib.ZMod.abs_twoSign_sub_twoSign]
    have hne_iff : i ⬝ᵥ j + s ⬝ᵥ t.1 ≠ i' ⬝ᵥ j + s' ⬝ᵥ t.1 ↔
        (i + i') ⬝ᵥ j + (s + s') ⬝ᵥ t.1 = 1 := by
      rw [zmod2_add_ne_iff, ← add_dotProduct, ← add_dotProduct]
    by_cases h1 : (i + i') ⬝ᵥ j + (s + s') ⬝ᵥ t.1 = 1
    · have hne : i ⬝ᵥ j + s ⬝ᵥ t.1 ≠ i' ⬝ᵥ j + s' ⬝ᵥ t.1 := hne_iff.mpr h1
      rw [ite_eq_right hne, ite_eq_left h1, mul_comm α 2, h2α]
    · have heq : i ⬝ᵥ j + s ⬝ᵥ t.1 = i' ⬝ᵥ j + s' ⬝ᵥ t.1 :=
        not_ne_iff.mp (mt hne_iff.mp h1)
      rw [ite_eq_left heq, ite_eq_right h1, mul_zero, Real.zero_rpow hp.ne']
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Pairwise $\ell_p^p$-distance identity for `PaperLib.Metric.swanepoelPoint`**: when `1 < p`,
`1 < a`, `1 ≤ k`, and
`(a + 1) ^ p + (a - 1) ^ p + 3 * 2 ^ p = 2 ^ (p - 1) * (a ^ p + 7) * (1 + 1 / 2 ^ k)`,
every pair of distinct parameter triples `u ≠ v` satisfies
`dist (swanepoelPoint p a k u) (swanepoelPoint p a k v) ^ p = 2 ^ p * 2 ^ k * (a ^ p + 7)`. -/
theorem dist_swanepoelPoint_rpow_of_ne {p a : ℝ} {k : ℕ} (hp : 1 < p) (ha : 1 < a) (hk : 1 ≤ k)
    (hbal : (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p =
      (2 : ℝ) ^ (p - 1) * (a ^ p + 7) * (1 + 1 / (2 ^ k : ℝ)))
    {u v : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)} (huv : u ≠ v) :
    dist (swanepoelPoint p a k u) (swanepoelPoint p a k v) ^ p =
      (2 : ℝ) ^ p * (2 ^ k : ℝ) * (a ^ p + 7) := by
  have hp_pos : 0 < p := by linarith
  have ha_le : 1 ≤ a := ha.le
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hq_pos : 0 < q.toReal := hq_toReal ▸ hp_pos
  have hsum_nonneg : 0 ≤ ∑ idx : Fin (16 * 2 ^ k - 8),
      dist (swanepoelPoint p a k u idx) (swanepoelPoint p a k v idx) ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p
  rw [PiLp.dist_eq_sum hq_pos, hq_toReal, one_div,
    Real.rpow_inv_rpow hsum_nonneg hp_pos.ne']
  simp only [swanepoelPoint_apply, Real.dist_eq]
  rw [Equiv.sum_comp (lowExpCoordEquivFin k).symm
      (fun z ↦ |swanepoelRawCoord p a u z - swanepoelRawCoord p a v z| ^ p),
    Fintype.sum_sum_type]
  rcases u with ⟨σ, i, s⟩
  rcases v with ⟨σ', i', s'⟩
  have h2p : 2 * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ p := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) by simp,
      ← Real.rpow_add two_pos]
    ring_nf
  have h4p : 4 * (2 : ℝ) ^ (p - 3) = (2 : ℝ) ^ (p - 1) := by
    rw [show (4 : ℝ) * (2 : ℝ) ^ (p - 3) = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (p - 3) by norm_num,
      ← Real.rpow_add two_pos]
    ring_nf
  rcases eq_or_ne i i' with rfl | hi
  · rcases eq_or_ne s s' with rfl | hs
    · have hσ : σ ≠ σ' := fun h ↦ huv (by simp [h])
      rw [front_sum_same_paley_same_vec ha_le hσ i s,
        back_sum_eq_card_mul hp_pos ha_le σ σ' i i s s]
      have hempty : (Finset.univ.filter
          fun jt : (Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0} ↦
            (i + i) ⬝ᵥ jt.1 + (s + s) ⬝ᵥ jt.2.1 = 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro jt _
        rw [zmod2_vec_add_self i, zmod2_vec_add_self s, zero_dotProduct, zero_dotProduct, add_zero]
        decide
      rw [hempty, Nat.cast_zero, zero_mul, add_zero]
    · rw [front_sum_same_paley_ne_vec hp_pos ha_le hk σ σ' i hs,
        back_sum_eq_card_mul hp_pos ha_le σ σ' i i s s']
      have hsplit := card_back_diff_split (i + i) (s + s')
      rw [card_prod_dotProduct_add_eq_one (Or.inr (zmod2_vec_add_ne_zero hs))] at hsplit
      have hi0 : (Finset.univ.filter fun j : Fin 3 → ZMod 2 ↦ (i + i) ⬝ᵥ j = 1).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        rw [zmod2_vec_add_self i, zero_dotProduct]
        decide
      rw [hi0, zero_add] at hsplit
      rw [← hsplit]
      push_cast
      calc
        (2 : ℝ) ^ (p - 1) * (2 ^ k : ℝ) * (a ^ p + 7) +
            4 * (2 : ℝ) ^ k * ((2 : ℝ) ^ (p - 3) * (a ^ p + 7))
          = (2 : ℝ) ^ (p - 1) * (2 ^ k : ℝ) * (a ^ p + 7) +
              (4 * (2 : ℝ) ^ (p - 3)) * (2 ^ k : ℝ) * (a ^ p + 7) := by ring
        _ = (2 * (2 : ℝ) ^ (p - 1)) * (2 ^ k : ℝ) * (a ^ p + 7) := by rw [h4p]; ring
        _ = (2 : ℝ) ^ p * (2 ^ k : ℝ) * (a ^ p + 7) := by rw [h2p]
  · rw [front_sum_ne_paley hp_pos ha_le σ σ' hi s s',
      back_sum_eq_card_mul hp_pos ha_le σ σ' i i' s s']
    have hu_ne : i + i' ≠ 0 := zmod2_vec_add_ne_zero hi
    have hsplit := card_back_diff_split (i + i') (s + s')
    rw [card_prod_dotProduct_add_eq_one (Or.inl hu_ne)] at hsplit
    have hj_card : (Finset.univ.filter fun j : Fin 3 → ZMod 2 ↦ (i + i') ⬝ᵥ j = 1).card = 4 := by
      have hcomm : (Finset.univ.filter fun j : Fin 3 → ZMod 2 ↦ (i + i') ⬝ᵥ j = 1) =
          (Finset.univ.filter fun j : Fin 3 → ZMod 2 ↦ j ⬝ᵥ (i + i') = 1) := by
        ext j
        simp [dotProduct_comm]
      rw [hcomm, PaperLib.ZMod.card_filter_dotProduct_eq_one hu_ne]
      norm_num
    rw [hj_card] at hsplit
    have hpow2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    have hcard_eq : (Finset.univ.filter
        fun jt : (Fin 3 → ZMod 2) × {t : Fin k → ZMod 2 // t ≠ 0} ↦
          (i + i') ⬝ᵥ jt.1 + (s + s') ⬝ᵥ jt.2.1 = 1).card = 4 * 2 ^ k - 4 := by
      omega
    have hcast_sub : ((4 * 2 ^ k - 4 : ℕ) : ℝ) = 4 * ((2 ^ k : ℝ) - 1) := by
      rw [Nat.cast_sub (by omega : 4 ≤ 4 * 2 ^ k)]
      push_cast
      ring
    have hm_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    have hm_bal : (2 ^ k : ℝ) * ((a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p) =
        ((2 ^ k : ℝ) + 1) * (2 : ℝ) ^ (p - 1) * (a ^ p + 7) := by
      rw [hbal]
      field_simp [hm_pos.ne']
    rw [hcard_eq, hcast_sub, hm_bal]
    calc
      ((2 ^ k : ℝ) + 1) * (2 : ℝ) ^ (p - 1) * (a ^ p + 7) +
          4 * ((2 ^ k : ℝ) - 1) * ((2 : ℝ) ^ (p - 3) * (a ^ p + 7))
        = ((2 ^ k : ℝ) + 1) * (2 : ℝ) ^ (p - 1) * (a ^ p + 7) +
            ((2 ^ k : ℝ) - 1) * (4 * (2 : ℝ) ^ (p - 3)) * (a ^ p + 7) := by ring
      _ = (2 * (2 : ℝ) ^ (p - 1)) * (2 ^ k : ℝ) * (a ^ p + 7) := by rw [h4p]; ring
      _ = (2 : ℝ) ^ p * (2 ^ k : ℝ) * (a ^ p + 7) := by rw [h2p]

private lemma dist_swanepoelPoint_of_ne {p a : ℝ} {k : ℕ} (hp : 1 < p) (ha : 1 < a) (hk : 1 ≤ k)
    (hbal : (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p =
      (2 : ℝ) ^ (p - 1) * (a ^ p + 7) * (1 + 1 / (2 ^ k : ℝ)))
    {u v : ℤˣ × (Fin 3 → ZMod 2) × (Fin k → ZMod 2)} (huv : u ≠ v) :
    dist (swanepoelPoint p a k u) (swanepoelPoint p a k v) =
      2 * ((2 ^ k : ℝ) * (a ^ p + 7)) ^ (1 / p) := by
  have hp_pos : 0 < p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ q) := ⟨by simpa [q] using hp.le⟩
  have hpow := congr_arg (fun z : ℝ ↦ z ^ (1 / p))
    (dist_swanepoelPoint_rpow_of_ne hp ha hk hbal huv)
  have hlhs : (dist (swanepoelPoint p a k u) (swanepoelPoint p a k v) ^ p) ^ (1 / p) =
      dist (swanepoelPoint p a k u) (swanepoelPoint p a k v) := by
    rw [one_div, Real.rpow_rpow_inv dist_nonneg hp_pos.ne']
  have hrhs : ((2 : ℝ) ^ p * (2 ^ k : ℝ) * (a ^ p + 7)) ^ (1 / p) =
      2 * ((2 ^ k : ℝ) * (a ^ p + 7)) ^ (1 / p) := by
    rw [mul_assoc, Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv zero_le_two hp_pos.ne']
  rwa [hlhs, hrhs] at hpow

/-- Under the Swanepoel balance equation, `Set.range (swanepoelPoint p a k)` is equilateral with
common distance `2 * (2 ^ k * (a ^ p + 7)) ^ (1 / p)`. -/
theorem isEquilateralWith_range_swanepoelPoint {p a : ℝ} {k : ℕ} (hp : 1 < p) (ha : 1 < a)
    (hk : 1 ≤ k)
    (hbal : (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p =
      (2 : ℝ) ^ (p - 1) * (a ^ p + 7) * (1 + 1 / (2 ^ k : ℝ))) :
    IsEquilateralWith (2 * ((2 ^ k : ℝ) * (a ^ p + 7)) ^ (1 / p))
      (Set.range (swanepoelPoint p a k)) := by
  rw [isEquilateralWith_iff]
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne
  exact dist_swanepoelPoint_of_ne hp ha hk hbal (ne_of_apply_ne (swanepoelPoint p a k) hne)

/-- Under the Swanepoel balance equation, `Set.range (swanepoelPoint p a k)` has exact cardinality
`16 * 2 ^ k`. -/
theorem ncard_range_swanepoelPoint {p a : ℝ} {k : ℕ} (hp : 1 < p) (ha : 1 < a) (hk : 1 ≤ k)
    (hbal : (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p =
      (2 : ℝ) ^ (p - 1) * (a ^ p + 7) * (1 + 1 / (2 ^ k : ℝ))) :
    (Set.range (swanepoelPoint p a k)).ncard = 16 * 2 ^ k := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have : Fact (1 ≤ q) := ⟨by simpa [q] using hp.le⟩
  have hinj : Function.Injective (swanepoelPoint p a k) := by
    intro u v heq
    by_contra huv
    have hd := dist_swanepoelPoint_of_ne hp ha hk hbal huv
    rw [heq, dist_self] at hd
    have hr_pos : 0 < 2 * ((2 ^ k : ℝ) * (a ^ p + 7)) ^ (1 / p) := by positivity
    linarith
  have hencard : (Set.range (swanepoelPoint p a k)).encard = ((16 * 2 ^ k : ℕ) : ℕ∞) := by
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card]
    congr 1
    have hcard_units : Fintype.card ℤˣ = 2 := by decide
    have hcard_3 : Fintype.card (Fin 3 → ZMod 2) = 8 := by decide
    have hcard_k : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
      rw [Fintype.card_fun, _root_.ZMod.card, Fintype.card_fin]
    rw [Fintype.card_prod, Fintype.card_prod, hcard_units, hcard_3, hcard_k]
    ring
  exact Nat.cast_injective ((Set.finite_range _).cast_ncard_eq.trans hencard)

/-- **Swanepoel's quantitative low-exponent construction**: for every `1 < p < 2` and every `1 ≤ k`
with `2 ^ (p - 1) / (2 - 2 ^ (p - 1)) < 2 ^ k`, there exist a parameter `a > 1` solving
`(a + 1) ^ p + (a - 1) ^ p + 3 * 2 ^ p = 2 ^ (p - 1) * (a ^ p + 7) * (1 + 1 / 2 ^ k)` and an
equilateral subset `S` of `PiLp (ENNReal.ofReal p) (fun _ : Fin (16 * 2 ^ k - 8) ↦ ℝ)` with common
distance `2 * (2 ^ k * (a ^ p + 7)) ^ (1 / p)` and cardinality `16 * 2 ^ k`. -/
theorem exists_isEquilateralWith_sixteen_mul_two_pow_piLp {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2)
    {k : ℕ} (hk : 1 ≤ k)
    (hm : (2 : ℝ) ^ (p - 1) / (2 - (2 : ℝ) ^ (p - 1)) < (2 ^ k : ℝ)) :
    ∃ a : ℝ, 1 < a ∧
      (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p =
        (2 : ℝ) ^ (p - 1) * (a ^ p + 7) * (1 + 1 / (2 ^ k : ℝ)) ∧
      ∃ S : Set (PiLp (ENNReal.ofReal p) (fun _ : Fin (16 * 2 ^ k - 8) ↦ ℝ)),
        IsEquilateralWith (2 * ((2 ^ k : ℝ) * (a ^ p + 7)) ^ (1 / p)) S ∧
        S.ncard = 16 * 2 ^ k := by
  have hp_pos : 0 < p := by linarith
  have h2pm1_lt : (2 : ℝ) ^ (p - 1) < 2 := by
    calc
      (2 : ℝ) ^ (p - 1) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (p - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) by simp,
      ← Real.rpow_add two_pos]
    ring_nf
  let m : ℝ := (2 ^ k : ℝ)
  have hm_pos : 0 < m := by positivity
  have hdenom_pos : 0 < 2 - (2 : ℝ) ^ (p - 1) := by linarith
  have hm_mul : (2 : ℝ) ^ (p - 1) < (2 - (2 : ℝ) ^ (p - 1)) * m := by
    simpa [mul_comm] using (div_lt_iff₀ hdenom_pos).mp hm
  let δ : ℝ := 2 - (2 : ℝ) ^ (p - 1) * (1 + 1 / m)
  have hδ_pos : 0 < δ := by
    have hrew : δ * m = (2 - (2 : ℝ) ^ (p - 1)) * m - (2 : ℝ) ^ (p - 1) := by
      dsimp [δ]
      field_simp [hm_pos.ne']
      ring
    nlinarith
  let Ψ : ℝ → ℝ := fun a ↦
    ((a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p) / ((2 : ℝ) ^ (p - 1) * (a ^ p + 7))
  let C : ℝ := (2 : ℝ) ^ (p - 1) * (1 + 7 / m)
  let a₀ : ℝ := max 2 ((C + 1) / δ)
  have ha₀_ge2 : 2 ≤ a₀ := le_max_left _ _
  have ha₀_ge_div : (C + 1) / δ ≤ a₀ := le_max_right _ _
  have hΨ_cont : ContinuousOn Ψ (Set.Icc 1 a₀) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.add ?_ ?_) continuousOn_const
      · exact (continuousOn_id.add continuousOn_const).rpow_const fun _ _ ↦ Or.inr hp_pos.le
      · exact (continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hp_pos.le
    · refine continuousOn_const.mul (ContinuousOn.add ?_ continuousOn_const)
      exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le
    · intro x hx
      have hx_nn : 0 ≤ x ^ p := Real.rpow_nonneg (by linarith [hx.1]) p
      exact mul_ne_zero (by positivity) (by linarith)
  have hΨ1 : Ψ 1 = 1 := by
    dsimp [Ψ]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, sub_self, Real.zero_rpow hp_pos.ne', Real.one_rpow, h2p]
    have hne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hΨa₀ : 1 + 1 / m < Ψ a₀ := by
    have hconv := (convexOn_rpow hp₁.le).2 (show a₀ + 1 ∈ Set.Ici (0 : ℝ) by simp; linarith)
      (show a₀ - 1 ∈ Set.Ici (0 : ℝ) by simp; linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hconv
    have hmid : (1 / 2 : ℝ) * (a₀ + 1) + (1 / 2) * (a₀ - 1) = a₀ := by ring
    rw [hmid] at hconv
    have ha₀_le_pow : a₀ ≤ a₀ ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ a₀) hp₁.le
    have hC_lt : C + 1 ≤ δ * a₀ ^ p := by
      simpa [mul_comm] using (div_le_iff₀ hδ_pos).mp (ha₀_ge_div.trans ha₀_le_pow)
    have hden_pos : 0 < (2 : ℝ) ^ (p - 1) * (a₀ ^ p + 7) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have hdiff_id : 2 * a₀ ^ p + 6 * (2 : ℝ) ^ (p - 1) -
        (1 + 1 / m) * ((2 : ℝ) ^ (p - 1) * (a₀ ^ p + 7)) = δ * a₀ ^ p - C := by
      dsimp [δ, C]
      ring
    linarith [h2p]
  have htarget_mem : 1 + 1 / m ∈ Set.Ioo (Ψ 1) (Ψ a₀) := by
    rw [hΨ1]
    exact ⟨by linarith [div_pos one_pos hm_pos], hΨa₀⟩
  obtain ⟨a, ha_mem, hΨa⟩ :=
    intermediate_value_Ioo (by linarith : (1 : ℝ) ≤ a₀) hΨ_cont htarget_mem
  have ha_gt : 1 < a := ha_mem.1
  have ha_pow_nn : 0 ≤ a ^ p := Real.rpow_nonneg (by linarith) p
  have hden_ne : (2 : ℝ) ^ (p - 1) * (a ^ p + 7) ≠ 0 :=
    mul_ne_zero (by positivity) (by linarith)
  have hbal : (a + 1) ^ p + (a - 1) ^ p + 3 * (2 : ℝ) ^ p =
      (2 : ℝ) ^ (p - 1) * (a ^ p + 7) * (1 + 1 / m) := by
    have hdiv := (div_eq_iff hden_ne).mp hΨa
    linarith
  exact ⟨a, ha_gt, hbal, Set.range (swanepoelPoint p a k),
    isEquilateralWith_range_swanepoelPoint hp₁ ha_gt hk hbal,
    ncard_range_swanepoelPoint hp₁ ha_gt hk hbal⟩

/-- **Swanepoel's $16m$-point theorem for $1 < p < 2$**: for every real exponent `1 < p < 2`, there
exists an integer `m ≥ 2` such that $\ell_p^{16m - 8}$ contains an equilateral subset `S` of
cardinality `16 * m`. -/
theorem exists_isEquilateral_sixteen_mul_piLp_of_mem_Ioo {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) :
    ∃ m : ℕ, 2 ≤ m ∧
      ∃ S : Set (PiLp (ENNReal.ofReal p) (fun _ : Fin (16 * m - 8) ↦ ℝ)),
        IsEquilateral S ∧ S.ncard = 16 * m := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ (p - 1) / (2 - (2 : ℝ) ^ (p - 1)))
  let k : ℕ := max N 1
  have hk : 1 ≤ k := le_max_right N 1
  have hk_gt : (2 : ℝ) ^ (p - 1) / (2 - (2 : ℝ) ^ (p - 1)) < (2 ^ k : ℝ) := by
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left N 1
    have hpow : (k : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast k.lt_two_pow_self
    linarith
  obtain ⟨a, _, _, S, hS, hcard⟩ :=
    exists_isEquilateralWith_sixteen_mul_two_pow_piLp hp₁ hp₂ hk hk_gt
  have hm2 : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact ⟨2 ^ k, hm2, S, isEquilateral_iff_exists.mpr ⟨_, hS⟩, hcard⟩

/-- For every real exponent `1 < p < 2`, there exists a dimension `n ≥ 1` such that the equilateral
dimension of $\ell_p^n$ strictly exceeds the simplex bound `n + 1`. -/
theorem exists_gt_add_one_equilateralDim_piLp_of_mem_Ioo {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) :
    ∃ n : ℕ, 1 ≤ n ∧
      (n : ℕ∞) + 1 < equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) := by
  obtain ⟨m, hm, S, hS, hcard⟩ := exists_isEquilateral_sixteen_mul_piLp_of_mem_Ioo hp₁ hp₂
  refine ⟨16 * m - 8, by omega, ?_⟩
  have hfin : S.Finite := Set.finite_of_ncard_pos (by omega)
  have hle := natCast_ncard_le_equilateralDim_of_isEquilateral hS hfin
  have hlt : ((16 * m - 8 : ℕ) : ℕ∞) + 1 < (S.ncard : ℕ∞) := by
    rw [hcard, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_lt]
    omega
  exact hlt.trans_le hle

/-- **Failure of the exponent-wise Kusner property for $1 < p < 2$** (Swanepoel, 2004): no real
exponent `p ∈ (1, 2)` satisfies `PaperLib.Metric.KusnerProperty p`. -/
theorem not_kusnerProperty_of_mem_Ioo {p : ℝ} (hp₁ : 1 < p) (hp₂ : p < 2) :
    ¬ KusnerProperty p := by
  intro hK
  obtain ⟨n, hn, hlt⟩ := exists_gt_add_one_equilateralDim_piLp_of_mem_Ioo hp₁ hp₂
  rw [kusnerProperty_iff.mp hK n hn] at hlt
  exact lt_irrefl _ hlt

/-- Kusner's full conjecture (`PaperLib.Metric.KusnerFullConjecture`, asserting the $\ell_1$
conjecture together with `PaperLib.Metric.KusnerProperty p` for every `p > 1`) is false, refuted
e.g. at `p = 3 / 2`. -/
theorem not_kusnerFullConjecture : ¬ KusnerFullConjecture := by
  intro hfull
  exact not_kusnerProperty_of_mem_Ioo (by norm_num : (1 : ℝ) < 3 / 2)
    (by norm_num : (3 / 2 : ℝ) < 2) ((kusnerFullConjecture_iff.mp hfull).2 (3 / 2) (by norm_num))

end PaperLib.Metric
