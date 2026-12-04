/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Loewner Matrices, McMillan Degree, and Interpolatory Descriptor Realizations

Algebraic and interpolatory theory of scalar rational functions, Loewner and shifted Loewner
matrices, the Antoulas–Anderson rank theorem, and uncompressed as well as Mayo–Antoulas compressed
descriptor state-space realizations over arbitrary fields.

## Main definitions

* `PaperLib.RatFunc.mcmillanDegree`: McMillan degree `max g.num.natDegree g.denom.natDegree` of
  `g : RatFunc K`.
* `PaperLib.Matrix.loewnerMatrix`: divided-difference Loewner matrix
  `(v i - w j) / (μ i - lam j)`.
* `PaperLib.Matrix.shiftedLoewnerMatrix`: shifted Loewner matrix
  `(μ i * v i - lam j * w j) / (μ i - lam j)`.

## Main results

* `PaperLib.RatFunc.mcmillanDegree_div_eq_max_natDegree`, `PaperLib.RatFunc.eval_div_eq_div`:
  McMillan degree of coprime polynomial fractions and point evaluation away from denominator roots.
* `PaperLib.Matrix.diagonal_mul_loewnerMatrix_sub`,
  `PaperLib.Matrix.diagonal_mul_shiftedLoewnerMatrix_sub`,
  `PaperLib.Matrix.shiftedLoewnerMatrix_sub_smul_row`,
  `PaperLib.Matrix.shiftedLoewnerMatrix_sub_smul_col`: Sylvester displacement equations and
  row/column Loewner pencil identities.
* `PaperLib.Matrix.rank_loewnerMatrix_le_mcmillanDegree`,
  `PaperLib.Matrix.rank_loewnerMatrix_eq_mcmillanDegree`,
  `PaperLib.Matrix.rank_loewnerMatrix_div_eq_max_natDegree`: Antoulas–Anderson rank theorem
  equating Loewner matrix rank and McMillan degree.
* `PaperLib.Matrix.loewner_pencilTransfer_interp_left`,
  `PaperLib.Matrix.loewner_pencilTransfer_interp_right`: exact interpolation of uncompressed
  Loewner descriptor realizations.
* `PaperLib.Matrix.loewner_compressed_pencil_factorization`,
  `PaperLib.Matrix.isUnit_loewner_compressed_pencil_of_rank`,
  `PaperLib.Matrix.loewner_compressed_pencilTransfer_interp_left`,
  `PaperLib.Matrix.loewner_compressed_pencilTransfer_interp_right`,
  `PaperLib.Matrix.loewner_compressed_pencilTransfer_interp_left_of_rank`,
  `PaperLib.Matrix.loewner_compressed_pencilTransfer_interp_right_of_rank`: Mayo–Antoulas
  compressed pencil factorization, rank-to-invertibility criterion, and compressed interpolation.

## References

* A. C. Antoulas and B. D. O. Anderson, *On the Scalar Rational Interpolation Problem*, IMA J.
  Math. Control Inform. **3** (1986), 61–88, `doi:10.1093/imamci/3.2-3.61`.
* A. J. Mayo and A. C. Antoulas, *A framework for the solution of the generalized realization
  problem*, Linear Algebra Appl. **425** (2007), 634–662, `doi:10.1016/j.laa.2007.03.008`.
* M. Fiedler, *Hankel and Loewner matrices*, Linear Algebra Appl. **58** (1984), 75–95,
  `doi:10.1016/0024-3795(84)90205-2`.

## Tags

Loewner matrix, shifted Loewner matrix, McMillan degree, rational interpolation, model order
reduction, descriptor realization
-/

public section

open scoped Polynomial Matrix

namespace PaperLib.RatFunc

section McMillanDegree

variable {K : Type*} [Field K]

/-- The **McMillan degree** `max g.num.natDegree g.denom.natDegree` of `g : RatFunc K`. -/
@[expose] noncomputable def mcmillanDegree (g : _root_.RatFunc K) : ℕ :=
  max g.num.natDegree g.denom.natDegree

/-- Definitional equation for `PaperLib.RatFunc.mcmillanDegree`. -/
theorem mcmillanDegree_def (g : _root_.RatFunc K) :
    mcmillanDegree g = max g.num.natDegree g.denom.natDegree := rfl

@[simp, grind =] theorem mcmillanDegree_zero : mcmillanDegree (0 : _root_.RatFunc K) = 0 := by
  simp [mcmillanDegree]

@[simp, grind =] theorem mcmillanDegree_one : mcmillanDegree (1 : _root_.RatFunc K) = 0 := by
  simp [mcmillanDegree]

@[simp, grind =] theorem mcmillanDegree_C (c : K) :
    mcmillanDegree (_root_.RatFunc.C c) = 0 := by
  simp [mcmillanDegree]

@[simp, grind =] theorem mcmillanDegree_X :
    mcmillanDegree (_root_.RatFunc.X : _root_.RatFunc K) = 1 := by
  simp [mcmillanDegree]

@[simp, grind =] theorem mcmillanDegree_algebraMap (p : K[X]) :
    mcmillanDegree (algebraMap K[X] (_root_.RatFunc K) p) = p.natDegree := by
  simp [mcmillanDegree]

private lemma natDegree_eq_of_associated {p q : K[X]} (h : Associated p q) :
    p.natDegree = q.natDegree := by
  by_cases hq : q = 0
  · rw [hq, h.eq_zero_iff.2 hq]
  · exact le_antisymm (Polynomial.natDegree_le_of_dvd h.dvd hq)
      (Polynomial.natDegree_le_of_dvd h.symm.dvd (mt h.eq_zero_iff.1 hq))

@[simp, grind =] theorem mcmillanDegree_neg (g : _root_.RatFunc K) :
    mcmillanDegree (-g) = mcmillanDegree g := by
  have hrel : (-g).num * g.denom = -g.num * (-g).denom := _root_.RatFunc.num_denom_neg g
  have hdvd₁ : (-g).denom ∣ g.denom :=
    ((-g).isCoprime_num_denom.symm).dvd_of_dvd_mul_left ⟨-g.num, hrel.trans (mul_comm _ _)⟩
  have hrel₂ : g.num * (-g).denom = (-(-g).num) * g.denom := by
    calc g.num * (-g).denom = -((-g).num * g.denom) := by rw [hrel]; ring
      _ = (-(-g).num) * g.denom := by ring
  have hdvd₂ : g.denom ∣ (-g).denom :=
    (g.isCoprime_num_denom.symm).dvd_of_dvd_mul_left ⟨-(-g).num, hrel₂.trans (mul_comm _ _)⟩
  have hden : (-g).denom = g.denom := Polynomial.eq_of_monic_of_associated (-g).monic_denom
    g.monic_denom (associated_of_dvd_dvd hdvd₁ hdvd₂)
  have hnum : (-g).num = -g.num := mul_right_cancel₀ g.denom_ne_zero (hden ▸ hrel)
  simp [mcmillanDegree, hnum, hden]

/-- Inversion of a rational function preserves the McMillan degree. -/
@[simp, grind =] theorem mcmillanDegree_inv (g : _root_.RatFunc K) :
    mcmillanDegree g⁻¹ = mcmillanDegree g := by
  by_cases hg : g = 0
  · rw [hg, inv_zero]
  · rw [mcmillanDegree, mcmillanDegree,
      natDegree_eq_of_associated (_root_.RatFunc.associated_num_inv hg),
      natDegree_eq_of_associated (_root_.RatFunc.associated_denom_inv hg), max_comm]

/-- For coprime polynomials `p` and `q ≠ 0`, the reduced denominator of `p / q` in `RatFunc K`
is associated to `q`. -/
theorem associated_denom_div_of_isCoprime {p q : K[X]} (hcop : IsCoprime p q) (hq : q ≠ 0) :
    Associated (algebraMap K[X] (_root_.RatFunc K) p /
      algebraMap K[X] (_root_.RatFunc K) q).denom q := by
  set g : _root_.RatFunc K :=
    algebraMap K[X] (_root_.RatFunc K) p / algebraMap K[X] (_root_.RatFunc K) q
  have hmul : g.num * q = p * g.denom := (_root_.RatFunc.num_mul_eq_mul_denom_iff hq).2 rfl
  exact associated_of_dvd_dvd (_root_.RatFunc.denom_div_dvd p q)
    (hcop.symm.dvd_of_dvd_mul_left ⟨g.num, hmul.symm.trans (mul_comm _ _)⟩)

/-- **McMillan degree of a coprime polynomial fraction**: for `IsCoprime p q` and `q ≠ 0`, the
McMillan degree of `p / q` equals `max p.natDegree q.natDegree`. -/
theorem mcmillanDegree_div_eq_max_natDegree {p q : K[X]} (hcop : IsCoprime p q) (hq : q ≠ 0) :
    mcmillanDegree (algebraMap K[X] (_root_.RatFunc K) p /
      algebraMap K[X] (_root_.RatFunc K) q) = max p.natDegree q.natDegree := by
  set g : _root_.RatFunc K :=
    algebraMap K[X] (_root_.RatFunc K) p / algebraMap K[X] (_root_.RatFunc K) q
  have hden : Associated g.denom q := associated_denom_div_of_isCoprime hcop hq
  obtain ⟨u, hu⟩ := hden
  have hmul : g.num * q = p * g.denom := (_root_.RatFunc.num_mul_eq_mul_denom_iff hq).2 rfl
  have hnum : Associated g.num p := ⟨u, mul_right_cancel₀ g.denom_ne_zero <| by
    calc g.num * ↑u * g.denom = g.num * (g.denom * ↑u) := by ring
      _ = p * g.denom := by rw [hu, hmul]⟩
  rw [mcmillanDegree_def, natDegree_eq_of_associated hnum, natDegree_eq_of_associated ⟨u, hu⟩]

/-- Evaluating `p / q` at any `s : K` with `q.eval s ≠ 0` gives `p.eval s / q.eval s`. -/
theorem eval_div_eq_div (s : K) (p : K[X]) {q : K[X]} (hq : q.eval s ≠ 0) :
    _root_.RatFunc.eval (RingHom.id K) s
      (algebraMap K[X] (_root_.RatFunc K) p / algebraMap K[X] (_root_.RatFunc K) q) =
      p.eval s / q.eval s := by
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  set g : _root_.RatFunc K :=
    algebraMap K[X] (_root_.RatFunc K) p / algebraMap K[X] (_root_.RatFunc K) q
  obtain ⟨r, hr⟩ := _root_.RatFunc.denom_div_dvd p q
  have hg_den : g.denom.eval s ≠ 0 := fun h0 ↦ hq (by rw [hr, Polynomial.eval_mul, h0, zero_mul])
  have heval :=
    congrArg (Polynomial.eval s) ((_root_.RatFunc.num_mul_eq_mul_denom_iff hq0).2 (rfl : g = _))
  simp only [Polynomial.eval_mul] at heval
  rwa [_root_.RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id, div_eq_div_iff hg_den hq]

end McMillanDegree

end PaperLib.RatFunc

namespace PaperLib.Matrix

open _root_.Matrix

section LoewnerDefs

variable {ι κ ι' κ' K L : Type*} [Field K] [Field L]

/-- The **Loewner matrix** with `(i, j)`-entry `(v i - w j) / (μ i - lam j)`. -/
@[expose] def loewnerMatrix (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    _root_.Matrix ι κ K :=
  _root_.Matrix.of fun i j ↦ (v i - w j) / (μ i - lam j)

/-- Definitional equation for `PaperLib.Matrix.loewnerMatrix`. -/
theorem loewnerMatrix_def (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    loewnerMatrix μ lam v w = _root_.Matrix.of fun i j ↦ (v i - w j) / (μ i - lam j) := rfl

/-- Entrywise formula for `PaperLib.Matrix.loewnerMatrix`. -/
@[grind =] theorem loewnerMatrix_apply (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K)
    (i : ι) (j : κ) : loewnerMatrix μ lam v w i j = (v i - w j) / (μ i - lam j) := rfl

/-- The **shifted Loewner matrix** with `(i, j)`-entry
`(μ i * v i - lam j * w j) / (μ i - lam j)`. -/
@[expose] def shiftedLoewnerMatrix (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    _root_.Matrix ι κ K :=
  _root_.Matrix.of fun i j ↦ (μ i * v i - lam j * w j) / (μ i - lam j)

/-- Definitional equation for `PaperLib.Matrix.shiftedLoewnerMatrix`. -/
theorem shiftedLoewnerMatrix_def (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    shiftedLoewnerMatrix μ lam v w =
      _root_.Matrix.of fun i j ↦ (μ i * v i - lam j * w j) / (μ i - lam j) := rfl

/-- Entrywise formula for `PaperLib.Matrix.shiftedLoewnerMatrix`. -/
@[grind =] theorem shiftedLoewnerMatrix_apply (μ : ι → K) (lam : κ → K) (v : ι → K)
    (w : κ → K) (i : ι) (j : κ) :
    shiftedLoewnerMatrix μ lam v w i j = (μ i * v i - lam j * w j) / (μ i - lam j) := rfl

/-- The Loewner matrix of identically zero left and right sample vectors is zero. -/
@[simp, grind =] theorem loewnerMatrix_zero (μ : ι → K) (lam : κ → K) :
    loewnerMatrix μ lam 0 0 = 0 := by ext i j; simp [loewnerMatrix_apply]

/-- The shifted Loewner matrix of identically zero left and right sample vectors is zero. -/
@[simp, grind =] theorem shiftedLoewnerMatrix_zero (μ : ι → K) (lam : κ → K) :
    shiftedLoewnerMatrix μ lam 0 0 = 0 := by ext i j; simp [shiftedLoewnerMatrix_apply]

/-- Transposing `loewnerMatrix μ lam v w` swaps the left and right partitions. -/
theorem transpose_loewnerMatrix (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    (loewnerMatrix μ lam v w)ᵀ = loewnerMatrix lam μ w v := by
  ext j i; simp only [transpose_apply, loewnerMatrix_apply]
  rw [← neg_sub (w j) (v i), ← neg_sub (lam j) (μ i), neg_div_neg_eq]

/-- Transposing `shiftedLoewnerMatrix μ lam v w` swaps the left and right partitions. -/
theorem transpose_shiftedLoewnerMatrix (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    (shiftedLoewnerMatrix μ lam v w)ᵀ = shiftedLoewnerMatrix lam μ w v := by
  ext j i; simp only [transpose_apply, shiftedLoewnerMatrix_apply]
  rw [← neg_sub (lam j * w j) (μ i * v i), ← neg_sub (lam j) (μ i), neg_div_neg_eq]

/-- Conjugate transpose of `loewnerMatrix` over a field with a ring involution. -/
theorem conjTranspose_loewnerMatrix [StarRing K] (μ : ι → K) (lam : κ → K) (v : ι → K)
    (w : κ → K) : (loewnerMatrix μ lam v w)ᴴ =
      loewnerMatrix (fun j ↦ star (lam j)) (fun i ↦ star (μ i))
        (fun j ↦ star (w j)) (fun i ↦ star (v i)) := by
  ext j i; simp only [conjTranspose_apply, loewnerMatrix_apply, star_div₀, star_sub]
  rw [← neg_sub (star (w j)) (star (v i)), ← neg_sub (star (lam j)) (star (μ i)), neg_div_neg_eq]

/-- Conjugate transpose of `shiftedLoewnerMatrix` over a field with a ring involution. -/
theorem conjTranspose_shiftedLoewnerMatrix [StarRing K] (μ : ι → K) (lam : κ → K) (v : ι → K)
    (w : κ → K) : (shiftedLoewnerMatrix μ lam v w)ᴴ =
      shiftedLoewnerMatrix (fun j ↦ star (lam j)) (fun i ↦ star (μ i))
        (fun j ↦ star (w j)) (fun i ↦ star (v i)) := by
  ext j i
  simp only [conjTranspose_apply, shiftedLoewnerMatrix_apply, star_div₀, star_sub, star_mul]
  rw [mul_comm (star (v i)) (star (μ i)), mul_comm (star (w j)) (star (lam j)),
    ← neg_sub (star (lam j) * star (w j)) (star (μ i) * star (v i)),
    ← neg_sub (star (lam j)) (star (μ i)), neg_div_neg_eq]

@[simp, grind =] theorem submatrix_loewnerMatrix (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K)
    (e₁ : ι' → ι) (e₂ : κ' → κ) : (loewnerMatrix μ lam v w).submatrix e₁ e₂ =
      loewnerMatrix (μ ∘ e₁) (lam ∘ e₂) (v ∘ e₁) (w ∘ e₂) := by
  ext i j; simp [loewnerMatrix_apply]

@[simp, grind =] theorem submatrix_shiftedLoewnerMatrix (μ : ι → K) (lam : κ → K) (v : ι → K)
    (w : κ → K) (e₁ : ι' → ι) (e₂ : κ' → κ) : (shiftedLoewnerMatrix μ lam v w).submatrix e₁ e₂ =
      shiftedLoewnerMatrix (μ ∘ e₁) (lam ∘ e₂) (v ∘ e₁) (w ∘ e₂) := by
  ext i j; simp [shiftedLoewnerMatrix_apply]

/-- Field homomorphisms commute entrywise with `loewnerMatrix`. -/
theorem map_loewnerMatrix (f : K →+* L) (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    (loewnerMatrix μ lam v w).map f = loewnerMatrix (f ∘ μ) (f ∘ lam) (f ∘ v) (f ∘ w) := by
  ext i j; simp [loewnerMatrix_apply]

/-- Field homomorphisms commute entrywise with `shiftedLoewnerMatrix`. -/
theorem map_shiftedLoewnerMatrix (f : K →+* L) (μ : ι → K) (lam : κ → K) (v : ι → K) (w : κ → K) :
    (shiftedLoewnerMatrix μ lam v w).map f =
      shiftedLoewnerMatrix (f ∘ μ) (f ∘ lam) (f ∘ v) (f ∘ w) := by
  ext i j; simp [shiftedLoewnerMatrix_apply]

/-- **Sylvester displacement identity for the Loewner matrix**: `M L - L Λ = v 1ᵀ - 1 wᵀ`. -/
theorem diagonal_mul_loewnerMatrix_sub [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {μ : ι → K} {lam : κ → K} (v : ι → K) (w : κ → K) (hdisj : ∀ i j, μ i ≠ lam j) :
    diagonal μ * loewnerMatrix μ lam v w - loewnerMatrix μ lam v w * diagonal lam =
      vecMulVec v 1 - vecMulVec 1 w := by
  ext i j
  rw [_root_.Matrix.sub_apply, _root_.Matrix.sub_apply, diagonal_mul, mul_diagonal,
    loewnerMatrix_apply, vecMulVec_apply, vecMulVec_apply, Pi.one_apply, Pi.one_apply, mul_one,
    one_mul,
    show μ i * ((v i - w j) / (μ i - lam j)) - (v i - w j) / (μ i - lam j) * lam j =
      (μ i - lam j) * ((v i - w j) / (μ i - lam j)) by ring,
    mul_div_cancel₀ _ (sub_ne_zero.2 (hdisj i j))]

/-- **Sylvester displacement identity for the shifted Loewner matrix**. -/
theorem diagonal_mul_shiftedLoewnerMatrix_sub [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {μ : ι → K} {lam : κ → K} (v : ι → K) (w : κ → K)
    (hdisj : ∀ i j, μ i ≠ lam j) :
    diagonal μ * shiftedLoewnerMatrix μ lam v w - shiftedLoewnerMatrix μ lam v w * diagonal lam =
      vecMulVec (fun i ↦ μ i * v i) 1 - vecMulVec 1 (fun j ↦ lam j * w j) := by
  ext i j
  rw [_root_.Matrix.sub_apply, _root_.Matrix.sub_apply, diagonal_mul, mul_diagonal,
    shiftedLoewnerMatrix_apply, vecMulVec_apply, vecMulVec_apply, Pi.one_apply, Pi.one_apply,
    mul_one, one_mul,
    show μ i * ((μ i * v i - lam j * w j) / (μ i - lam j)) -
      (μ i * v i - lam j * w j) / (μ i - lam j) * lam j =
        (μ i - lam j) * ((μ i * v i - lam j * w j) / (μ i - lam j)) by ring,
    mul_div_cancel₀ _ (sub_ne_zero.2 (hdisj i j))]

/-- **Row pencil identity**: row `i` of `L_s - μ i • L` equals `w` when `∀ j, μ i ≠ lam j`. -/
theorem shiftedLoewnerMatrix_sub_smul_row {μ : ι → K} {lam : κ → K} (v : ι → K) (w : κ → K)
    {i : ι} (hi : ∀ j, μ i ≠ lam j) :
    (shiftedLoewnerMatrix μ lam v w - μ i • loewnerMatrix μ lam v w) i = w := by
  ext j; have hne : μ i - lam j ≠ 0 := sub_ne_zero.2 (hi j)
  change (shiftedLoewnerMatrix μ lam v w - μ i • loewnerMatrix μ lam v w) i j = w j
  rw [_root_.Matrix.sub_apply, _root_.Matrix.smul_apply, shiftedLoewnerMatrix_apply,
    loewnerMatrix_apply, smul_eq_mul]
  field_simp [hne]; ring

/-- **Column pencil identity**: column `j` of `L_s - lam j • L` equals `v` when
`∀ i, μ i ≠ lam j`. -/
theorem shiftedLoewnerMatrix_sub_smul_col {μ : ι → K} {lam : κ → K} (v : ι → K) (w : κ → K)
    {j : κ} (hj : ∀ i, μ i ≠ lam j) :
    (fun i ↦ (shiftedLoewnerMatrix μ lam v w - lam j • loewnerMatrix μ lam v w) i j) = v := by
  funext i; have hne : μ i - lam j ≠ 0 := sub_ne_zero.2 (hj i)
  rw [_root_.Matrix.sub_apply, _root_.Matrix.smul_apply, shiftedLoewnerMatrix_apply,
    loewnerMatrix_apply, smul_eq_mul]
  field_simp [hne]; ring

end LoewnerDefs

section AntoulasAnderson

variable {ι κ K : Type*} [Field K]

private noncomputable def polyDivDiffCoeff (P : K[X]) (d : ℕ) (r : Fin d) (b : K) : K :=
  ∑ k ∈ Finset.range (d + 1), if (r : ℕ) < k then P.coeff k * b ^ (k - 1 - (r : ℕ)) else 0

private lemma poly_eval_sub_div_eq_sum_fin {P : K[X]} {d : ℕ} (hP : P.natDegree ≤ d)
    {a b : K} (hab : a ≠ b) :
    (P.eval a - P.eval b) / (a - b) = ∑ r : Fin d, a ^ (r : ℕ) * polyDivDiffCoeff P d r b := by
  have hdiff : (P.eval a - P.eval b) / (a - b) =
      ∑ k ∈ Finset.range (d + 1), P.coeff k * (∑ r ∈ Finset.range k, a ^ r * b ^ (k - 1 - r)) := by
    rw [div_eq_iff (sub_ne_zero.2 hab), Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) a,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) b, ← Finset.sum_sub_distrib,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show P.coeff k * a ^ k - P.coeff k * b ^ k = P.coeff k * (a ^ k - b ^ k) by ring,
      ← geom_sum₂_mul a b k]; ring
  rw [hdiff]; simp only [polyDivDiffCoeff, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Fin.sum_univ_eq_sum_range
    (fun r : ℕ ↦ a ^ r * if r < k then P.coeff k * b ^ (k - 1 - r) else 0),
    ← Finset.sum_subset (Finset.range_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hlt : r < k := Finset.mem_range.1 hr; simp only [hlt, ↓reduceIte]; ring
  · intro r _ hrk; have hnot : ¬ r < k := Finset.mem_range.not.1 hrk; simp [hnot]

/-- **Universal Loewner rank upper bound**: `L.rank ≤ mcmillanDegree g` for disjoint non-pole
sample sets. -/
theorem rank_loewnerMatrix_le_mcmillanDegree [Fintype κ] (g : _root_.RatFunc K)
    {μ : ι → K} {lam : κ → K} (hdisj : ∀ i j, μ i ≠ lam j)
    (hpole_μ : ∀ i, g.denom.eval (μ i) ≠ 0) (hpole_lam : ∀ j, g.denom.eval (lam j) ≠ 0) :
    (loewnerMatrix μ lam (fun i ↦ _root_.RatFunc.eval (RingHom.id K) (μ i) g)
      (fun j ↦ _root_.RatFunc.eval (RingHom.id K) (lam j) g)).rank ≤
      PaperLib.RatFunc.mcmillanDegree g := by
  set p := g.num; set q := g.denom; set d := PaperLib.RatFunc.mcmillanDegree g
  have hp : p.natDegree ≤ d := le_max_left _ _; have hq : q.natDegree ≤ d := le_max_right _ _
  let M : _root_.Matrix ι (Fin d) K :=
    _root_.Matrix.of fun i r ↦ (q.eval (μ i))⁻¹ * (μ i) ^ (r : ℕ)
  let N : _root_.Matrix (Fin d) κ K := _root_.Matrix.of fun r j ↦ (q.eval (lam j))⁻¹ *
    (polyDivDiffCoeff p d r (lam j) * q.eval (lam j) -
      polyDivDiffCoeff q d r (lam j) * p.eval (lam j))
  have hfac : loewnerMatrix μ lam (fun i ↦ _root_.RatFunc.eval (RingHom.id K) (μ i) g)
      (fun j ↦ _root_.RatFunc.eval (RingHom.id K) (lam j) g) = M * N := by
    ext i j
    have hqi := hpole_μ i; have hqj := hpole_lam j; have hij := sub_ne_zero.2 (hdisj i j)
    have hgi : _root_.RatFunc.eval (RingHom.id K) (μ i) g = p.eval (μ i) / q.eval (μ i) := by
      simp [_root_.RatFunc.eval, p, q]
    have hgj : _root_.RatFunc.eval (RingHom.id K) (lam j) g = p.eval (lam j) / q.eval (lam j) := by
      simp [_root_.RatFunc.eval, p, q]
    have hdiv : (p.eval (μ i) / q.eval (μ i) - p.eval (lam j) / q.eval (lam j)) / (μ i - lam j) =
        (q.eval (μ i))⁻¹ * (q.eval (lam j))⁻¹ *
          ((p.eval (μ i) - p.eval (lam j)) / (μ i - lam j) * q.eval (lam j) -
            (q.eval (μ i) - q.eval (lam j)) / (μ i - lam j) * p.eval (lam j)) := by
      field_simp [hqi, hqj, hij]; ring
    rw [loewnerMatrix_apply, hgi, hgj, hdiv, poly_eval_sub_div_eq_sum_fin hp (hdisj i j),
      poly_eval_sub_div_eq_sum_fin hq (hdisj i j), _root_.Matrix.mul_apply, Finset.sum_mul,
      Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change _ = ((q.eval (μ i))⁻¹ * μ i ^ (r : ℕ)) * ((q.eval (lam j))⁻¹ *
      (polyDivDiffCoeff p d r (lam j) * q.eval (lam j) -
        polyDivDiffCoeff q d r (lam j) * p.eval (lam j))); ring
  rw [hfac]
  exact (_root_.Matrix.rank_mul_le_left M N).trans
    ((_root_.Matrix.rank_le_card_width M).trans_eq (Fintype.card_fin d))

private noncomputable def lagrangeNodeBasis {d : ℕ} (lam : Fin d → K) (j : Fin d) : K[X] :=
  ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (lam k))

private lemma lagrangeNodeBasis_natDegree_le {d : ℕ} (lam : Fin d → K) (j : Fin d) :
    (lagrangeNodeBasis lam j).natDegree ≤ d - 1 := by
  classical
  rw [lagrangeNodeBasis, Polynomial.natDegree_prod_of_monic _ _
    (fun k _ ↦ Polynomial.monic_X_sub_C (lam k))]
  have hsum : ∑ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (lam k)).natDegree =
      (Finset.univ.erase j).card := by simp
  rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]

private lemma lagrangeNodeBasis_eval_self_ne_zero {d : ℕ} {lam : Fin d → K}
    (hlam : Function.Injective lam) (j : Fin d) :
    (lagrangeNodeBasis lam j).eval (lam j) ≠ 0 := by
  classical
  rw [lagrangeNodeBasis, Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro k hk
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun hEq ↦ (Finset.mem_erase.1 hk).1 (hlam hEq.symm)

private lemma lagrangeNodeBasis_eval_of_ne {d : ℕ} (lam : Fin d → K) {j k : Fin d} (hjk : j ≠ k) :
    (lagrangeNodeBasis lam j).eval (lam k) = 0 := by
  classical
  rw [lagrangeNodeBasis, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩) (by simp)

private lemma eval_sum_lagrangeNodeBasis {d : ℕ} (lam : Fin d → K) (f : Fin d → K) (x : K) :
    (∑ j : Fin d, Polynomial.C (f j) * lagrangeNodeBasis lam j).eval x =
      ∑ j : Fin d, f j * (lagrangeNodeBasis lam j).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma eval_sum_lagrangeNodeBasis_at {d : ℕ} (lam : Fin d → K) (f : Fin d → K) (k : Fin d) :
    (∑ j : Fin d, Polynomial.C (f j) * lagrangeNodeBasis lam j).eval (lam k) =
      f k * (lagrangeNodeBasis lam k).eval (lam k) := by
  rw [eval_sum_lagrangeNodeBasis, Finset.sum_eq_single k]
  · intro j _ hjk; simp [lagrangeNodeBasis_eval_of_ne lam hjk]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma denom_eval_mul_ratFunc_eval (g : _root_.RatFunc K) {x : K}
    (hx : g.denom.eval x ≠ 0) :
    g.denom.eval x * _root_.RatFunc.eval (RingHom.id K) x g = g.num.eval x := by
  have hev : _root_.RatFunc.eval (RingHom.id K) x g = g.num.eval x / g.denom.eval x := by
    simp [_root_.RatFunc.eval]
  rw [hev, mul_div_cancel₀ _ hx]

/-- **Antoulas–Anderson Rank Theorem** (1986): for any `g : RatFunc K` sampled at injective,
mutually disjoint, non-pole left nodes `μ : ι → K` and right nodes `lam : κ → K` with
`mcmillanDegree g ≤ Fintype.card ι` and `mcmillanDegree g ≤ Fintype.card κ`, the Loewner
matrix has rank `mcmillanDegree g`. -/
theorem rank_loewnerMatrix_eq_mcmillanDegree [Fintype ι] [Fintype κ] (g : _root_.RatFunc K)
    {μ : ι → K} {lam : κ → K} (hμ : Function.Injective μ) (hlam : Function.Injective lam)
    (hdisj : ∀ i j, μ i ≠ lam j)
    (hpole_μ : ∀ i, g.denom.eval (μ i) ≠ 0) (hpole_lam : ∀ j, g.denom.eval (lam j) ≠ 0)
    (hι : PaperLib.RatFunc.mcmillanDegree g ≤ Fintype.card ι)
    (hκ : PaperLib.RatFunc.mcmillanDegree g ≤ Fintype.card κ) :
    (loewnerMatrix μ lam (fun i ↦ _root_.RatFunc.eval (RingHom.id K) (μ i) g)
      (fun j ↦ _root_.RatFunc.eval (RingHom.id K) (lam j) g)).rank =
      PaperLib.RatFunc.mcmillanDegree g := by
  classical
  set L := loewnerMatrix μ lam (fun i ↦ _root_.RatFunc.eval (RingHom.id K) (μ i) g)
    (fun j ↦ _root_.RatFunc.eval (RingHom.id K) (lam j) g)
  refine le_antisymm (rank_loewnerMatrix_le_mcmillanDegree g hdisj hpole_μ hpole_lam) ?_
  set d := PaperLib.RatFunc.mcmillanDegree g
  by_cases hd0 : d = 0
  · rw [hd0]; exact Nat.zero_le _
  -- Step 1: Extract a `d × d` submatrix `L₀` and reduce to showing `L₀.mulVecLin` is injective.
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  let eι : Fin d ↪ ι :=
    (Fin.castLEOrderEmb hι).toEmbedding.trans (Fintype.equivFin ι).symm.toEmbedding
  let eκ : Fin d ↪ κ :=
    (Fin.castLEOrderEmb hκ).toEmbedding.trans (Fintype.equivFin κ).symm.toEmbedding
  set μ' : Fin d → K := μ ∘ eι; set lam' : Fin d → K := lam ∘ eκ
  have hμ' : Function.Injective μ' := hμ.comp eι.injective
  have hlam' : Function.Injective lam' := hlam.comp eκ.injective
  have hdisj' : ∀ i j : Fin d, μ' i ≠ lam' j := fun i j ↦ hdisj (eι i) (eκ j)
  set L₀ : _root_.Matrix (Fin d) (Fin d) K := L.submatrix eι eκ
  suffices hinj : Function.Injective L₀.mulVecLin by
    have hL₀ : L₀.rank = d := by
      rw [_root_.Matrix.rank, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hL₀ ▸ _root_.Matrix.rank_submatrix_le L eι eκ
  -- Step 2: From `L₀ *ᵥ c = 0`, build the nodal interpolants `A, B` and remainder `R = p A - q B`.
  rw [injective_iff_map_eq_zero]; intro c hc
  set p := g.num; set q := g.denom
  set g_μ : Fin d → K := fun i ↦ _root_.RatFunc.eval (RingHom.id K) (μ' i) g
  set g_lam : Fin d → K := fun j ↦ _root_.RatFunc.eval (RingHom.id K) (lam' j) g
  have hq_μ : ∀ i : Fin d, q.eval (μ' i) * g_μ i = p.eval (μ' i) := fun i ↦
    denom_eval_mul_ratFunc_eval g (hpole_μ (eι i))
  have hq_lam : ∀ j : Fin d, q.eval (lam' j) * g_lam j = p.eval (lam' j) := fun j ↦
    denom_eval_mul_ratFunc_eval g (hpole_lam (eκ j))
  let A : K[X] := ∑ j : Fin d, Polynomial.C (c j) * lagrangeNodeBasis lam' j
  let B : K[X] := ∑ j : Fin d, Polynomial.C (c j * g_lam j) * lagrangeNodeBasis lam' j
  let R : K[X] := p * A - q * B
  have hdegA : A.natDegree ≤ d - 1 := (Polynomial.natDegree_sum_le _ _).trans <|
    Finset.sup_le fun j _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      (lagrangeNodeBasis_natDegree_le lam' j)
  have hdegB : B.natDegree ≤ d - 1 := (Polynomial.natDegree_sum_le _ _).trans <|
    Finset.sup_le fun j _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
      (lagrangeNodeBasis_natDegree_le lam' j)
  have hdegR : R.natDegree ≤ d + (d - 1) := (Polynomial.natDegree_sub_le _ _).trans <|
    max_le (Polynomial.natDegree_mul_le.trans (add_le_add (le_max_left _ _) hdegA))
      (Polynomial.natDegree_mul_le.trans (add_le_add (le_max_right _ _) hdegB))
  -- Step 3: Show `R` vanishes at all `2d` distinct nodes `μ'` and `lam'`,
  -- forcing `R = 0` and `c = 0`.
  have hR_lam : ∀ k : Fin d, R.eval (lam' k) = 0 := fun k ↦ by
    simp only [R, A, B, Polynomial.eval_sub, Polynomial.eval_mul, eval_sum_lagrangeNodeBasis_at]
    linear_combination (c k * (lagrangeNodeBasis lam' k).eval (lam' k)) * (hq_lam k).symm
  have hR_μ : ∀ i : Fin d, R.eval (μ' i) = 0 := by
    intro i; let P_i : K := ∏ k : Fin d, (μ' i - lam' k)
    have hΛ_μ : ∀ j : Fin d, (lagrangeNodeBasis lam' j).eval (μ' i) = P_i / (μ' i - lam' j) :=
      fun j ↦ by
        rw [eq_div_iff (sub_ne_zero.2 (hdisj' i j)), lagrangeNodeBasis, Polynomial.eval_prod]
        simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_comm] using
          Finset.mul_prod_erase Finset.univ (fun k ↦ μ' i - lam' k) (Finset.mem_univ j)
    have hci : (L₀ *ᵥ c) i = 0 := congrFun hc i
    rw [show R.eval (μ' i) = p.eval (μ' i) * A.eval (μ' i) - q.eval (μ' i) * B.eval (μ' i) by
      simp [R], eval_sum_lagrangeNodeBasis, eval_sum_lagrangeNodeBasis, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsum : ∑ j : Fin d,
        (p.eval (μ' i) * (c j * (lagrangeNodeBasis lam' j).eval (μ' i)) -
          q.eval (μ' i) * (c j * g_lam j * (lagrangeNodeBasis lam' j).eval (μ' i))) =
        q.eval (μ' i) * P_i * ∑ j : Fin d, L₀ i j * c j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hne : μ' i - lam' j ≠ 0 := sub_ne_zero.2 (hdisj' i j)
      have hL₀ : L₀ i j = (g_μ i - g_lam j) / (μ' i - lam' j) := rfl
      rw [hΛ_μ j, ← hq_μ i, hL₀]; field_simp [hne]
    rw [hsum, show ∑ j : Fin d, L₀ i j * c j = (L₀ *ᵥ c) i from rfl, hci, mul_zero]
  have hR_zero : R = 0 := by
    by_contra hR_ne
    let S : Finset K := Finset.univ.image μ' ∪ Finset.univ.image lam'
    have hdisj_S : Disjoint (Finset.univ.image μ') (Finset.univ.image lam') :=
      Finset.disjoint_left.2 fun _ hx₁ hx₂ ↦ by
        rcases Finset.mem_image.1 hx₁ with ⟨i, _, rfl⟩
        rcases Finset.mem_image.1 hx₂ with ⟨j, _, hEq⟩
        exact hdisj' i j hEq.symm
    have hcard_S : S.card = 2 * d := by
      rw [Finset.card_union_of_disjoint hdisj_S, Finset.card_image_of_injective _ hμ',
        Finset.card_image_of_injective _ hlam', Finset.card_fin]; omega
    have hsub : S.val ≤ R.roots := (Multiset.le_iff_subset S.nodup).2 fun x hx ↦ by
      rw [Finset.mem_val, Finset.mem_union] at hx
      rw [Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
      rcases hx with hx | hx
      · rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hR_μ i
      · rcases Finset.mem_image.1 hx with ⟨j, _, rfl⟩; exact hR_lam j
    have hle : S.card ≤ R.natDegree :=
      (Multiset.card_le_card hsub).trans (Polynomial.card_roots' R)
    omega
  have hpA : p * A = q * B := sub_eq_zero.1 hR_zero
  have hq_dvd_A : q ∣ A := g.isCoprime_num_denom.symm.dvd_of_dvd_mul_left ⟨B, hpA⟩
  have hp_dvd_B : p ∣ B := g.isCoprime_num_denom.dvd_of_dvd_mul_left ⟨A, hpA.symm⟩
  have hA_zero : A = 0 := by
    rcases max_choice p.natDegree q.natDegree with hd_eq | hd_eq
    · have hp_deg : p.natDegree = d := hd_eq.symm
      have hp_ne : p ≠ 0 := fun hp0 ↦ by rw [hp0, Polynomial.natDegree_zero] at hp_deg; omega
      have hB_zero : B = 0 := by
        by_contra hB_ne; have := Polynomial.natDegree_le_of_dvd hp_dvd_B hB_ne; omega
      rw [hB_zero, mul_zero] at hpA; exact (mul_eq_zero.1 hpA).resolve_left hp_ne
    · have hq_deg : q.natDegree = d := hd_eq.symm
      by_contra hA_ne; have := Polynomial.natDegree_le_of_dvd hq_dvd_A hA_ne; omega
  ext k
  have hAk : A.eval (lam' k) = 0 := by rw [hA_zero, Polynomial.eval_zero]
  rw [eval_sum_lagrangeNodeBasis_at] at hAk
  exact (mul_eq_zero.1 hAk).resolve_right (lagrangeNodeBasis_eval_self_ne_zero hlam' k)

/-- **Antoulas–Anderson Rank Theorem for Coprime Polynomial Fractions**. -/
theorem rank_loewnerMatrix_div_eq_max_natDegree [Fintype ι] [Fintype κ]
    {p q : K[X]} (hcop : IsCoprime p q) (hq : q ≠ 0) {μ : ι → K} {lam : κ → K}
    (hμ : Function.Injective μ) (hlam : Function.Injective lam) (hdisj : ∀ i j, μ i ≠ lam j)
    (hpole_μ : ∀ i, q.eval (μ i) ≠ 0) (hpole_lam : ∀ j, q.eval (lam j) ≠ 0)
    (hι : max p.natDegree q.natDegree ≤ Fintype.card ι)
    (hκ : max p.natDegree q.natDegree ≤ Fintype.card κ) :
    (loewnerMatrix μ lam (fun i ↦ p.eval (μ i) / q.eval (μ i))
      (fun j ↦ p.eval (lam j) / q.eval (lam j))).rank = max p.natDegree q.natDegree := by
  set g : _root_.RatFunc K :=
    algebraMap K[X] (_root_.RatFunc K) p / algebraMap K[X] (_root_.RatFunc K) q
  have hdeg := PaperLib.RatFunc.mcmillanDegree_div_eq_max_natDegree hcop hq
  obtain ⟨r, hr⟩ := _root_.RatFunc.denom_div_dvd p q
  have hg_μ : ∀ i, g.denom.eval (μ i) ≠ 0 := fun i h0 ↦
    hpole_μ i (by rw [hr, Polynomial.eval_mul, h0, zero_mul])
  have hg_lam : ∀ j, g.denom.eval (lam j) ≠ 0 := fun j h0 ↦
    hpole_lam j (by rw [hr, Polynomial.eval_mul, h0, zero_mul])
  have hv : (fun i ↦ p.eval (μ i) / q.eval (μ i)) =
      fun i ↦ _root_.RatFunc.eval (RingHom.id K) (μ i) g :=
    funext fun i ↦ (PaperLib.RatFunc.eval_div_eq_div (μ i) p (hpole_μ i)).symm
  have hw : (fun j ↦ p.eval (lam j) / q.eval (lam j)) =
      fun j ↦ _root_.RatFunc.eval (RingHom.id K) (lam j) g :=
    funext fun j ↦ (PaperLib.RatFunc.eval_div_eq_div (lam j) p (hpole_lam j)).symm
  rw [hv, hw, rank_loewnerMatrix_eq_mcmillanDegree g hμ hlam hdisj hg_μ hg_lam
    (hdeg.le.trans hι) (hdeg.le.trans hκ), hdeg]

end AntoulasAnderson

section UncompressedInterpolation

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **Uncompressed left Loewner interpolation**: whenever `L_s - μ i • L` is invertible and `μ i`
avoids all right nodes `lam j`, `pencilTransfer (-L) (-L_s) v wᵀ (μ i)` evaluates to `v i`. -/
theorem loewner_pencilTransfer_interp_left {μ lam v w : n → K} {i : n} (hi : ∀ j, μ i ≠ lam j)
    (hunit : IsUnit (shiftedLoewnerMatrix μ lam v w - μ i • loewnerMatrix μ lam v w)) :
    pencilTransfer (-loewnerMatrix μ lam v w) (-shiftedLoewnerMatrix μ lam v w)
        (replicateCol Unit v) (replicateRow Unit w) (μ i) () () = v i := by
  set M := shiftedLoewnerMatrix μ lam v w - μ i • loewnerMatrix μ lam v w
  have hpencil : μ i • (-loewnerMatrix μ lam v w) - (-shiftedLoewnerMatrix μ lam v w) = M := by
    rw [smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have hrow : vecMul (Pi.single i (1 : K)) M = w := by
    rw [single_vecMul, one_smul]; exact shiftedLoewnerMatrix_sub_smul_row v w hi
  have hinv_row : vecMul w M⁻¹ = Pi.single i (1 : K) := by
    rw [← hrow, vecMul_vecMul, _root_.Matrix.mul_nonsing_inv M ((isUnit_iff_isUnit_det M).1 hunit),
      vecMul_one]
  have hC : replicateRow Unit w * M⁻¹ = replicateRow Unit (Pi.single i (1 : K)) := by
    ext ⟨⟩ k; change (vecMul w M⁻¹) k = _; rw [hinv_row, replicateRow_apply]
  rw [pencilTransfer_def, hpencil, hC]; simp [_root_.Matrix.mul_apply, Pi.single_apply]

/-- **Uncompressed right Loewner interpolation**: whenever `L_s - lam j • L` is invertible and
`lam j` avoids all left nodes `μ i`, `pencilTransfer (-L) (-L_s) v wᵀ (lam j)` equals `w j`. -/
theorem loewner_pencilTransfer_interp_right {μ lam v w : n → K} {j : n} (hj : ∀ i, μ i ≠ lam j)
    (hunit : IsUnit (shiftedLoewnerMatrix μ lam v w - lam j • loewnerMatrix μ lam v w)) :
    pencilTransfer (-loewnerMatrix μ lam v w) (-shiftedLoewnerMatrix μ lam v w)
        (replicateCol Unit v) (replicateRow Unit w) (lam j) () () = w j := by
  set M := shiftedLoewnerMatrix μ lam v w - lam j • loewnerMatrix μ lam v w
  have hpencil : lam j • (-loewnerMatrix μ lam v w) - (-shiftedLoewnerMatrix μ lam v w) = M := by
    rw [smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have hcol : M *ᵥ Pi.single j (1 : K) = v := by
    rw [mulVec_single, MulOpposite.op_one, one_smul]
    exact shiftedLoewnerMatrix_sub_smul_col v w hj
  have hinv_col : M⁻¹ *ᵥ v = Pi.single j (1 : K) := by
    rw [← hcol, mulVec_mulVec, _root_.Matrix.nonsing_inv_mul M ((isUnit_iff_isUnit_det M).1 hunit),
      one_mulVec]
  rw [pencilTransfer_def, hpencil, _root_.Matrix.mul_assoc, ← replicateCol_mulVec, hinv_col]
  simp [_root_.Matrix.mul_apply, Pi.single_apply]

end UncompressedInterpolation

section MayoAntoulasCompression

/-- If a left projection matrix `Y` spans the column spaces of `loewnerMatrix μ lam v w` and
`shiftedLoewnerMatrix μ lam v w` for disjoint nonempty right nodes, then `v` lies in the column
space of `Y`. -/
theorem loewner_left_values_mem_range {ι κ ρ K : Type*} [Fintype κ] [Fintype ρ] [Field K]
    [Nonempty κ] {μ : ι → K} {lam : κ → K} (v : ι → K) (w : κ → K) {Y : _root_.Matrix ι ρ K}
    (hdisj : ∀ i j, μ i ≠ lam j)
    (hcol : LinearMap.range (loewnerMatrix μ lam v w).mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w).mulVecLin ≤ LinearMap.range Y.mulVecLin) :
    v ∈ LinearMap.range Y.mulVecLin := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hv_eq : (shiftedLoewnerMatrix μ lam v w -
      lam j₀ • loewnerMatrix μ lam v w) *ᵥ Pi.single j₀ (1 : K) = v := by
    rw [mulVec_single, MulOpposite.op_one, one_smul]
    exact shiftedLoewnerMatrix_sub_smul_col v w fun i ↦ hdisj i j₀
  rw [← hv_eq, sub_mulVec, smul_mulVec]
  exact Submodule.sub_mem _ (hcol (Submodule.mem_sup_right ⟨Pi.single j₀ 1, rfl⟩))
    (Submodule.smul_mem _ (lam j₀) (hcol (Submodule.mem_sup_left ⟨Pi.single j₀ 1, rfl⟩)))

/-- If a right projection matrix `X` spans the column spaces of `(loewnerMatrix μ lam v w)ᴴ` and
`(shiftedLoewnerMatrix μ lam v w)ᴴ` for disjoint nonempty left nodes, then `star w` lies in the
column space of `X`. -/
theorem loewner_right_values_star_mem_range {ι κ ρ K : Type*} [Fintype ι] [Fintype ρ]
    [Field K] [StarRing K] [Nonempty ι] {μ : ι → K} {lam : κ → K} (v : ι → K) (w : κ → K)
    {X : _root_.Matrix κ ρ K} (hdisj : ∀ i j, μ i ≠ lam j)
    (hrow : LinearMap.range (loewnerMatrix μ lam v w)ᴴ.mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w)ᴴ.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    star w ∈ LinearMap.range X.mulVecLin := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrow_eq := shiftedLoewnerMatrix_sub_smul_row v w (fun j ↦ hdisj i₀ j)
  have hw_eq : (shiftedLoewnerMatrix μ lam v w -
      μ i₀ • loewnerMatrix μ lam v w)ᴴ *ᵥ Pi.single i₀ (1 : K) = star w := by
    rw [mulVec_single, MulOpposite.op_one, one_smul]; ext j
    simpa only [col_apply, conjTranspose_apply, Pi.star_apply] using
      congrArg star (congrFun hrow_eq j)
  rw [← hw_eq, conjTranspose_sub, conjTranspose_smul, sub_mulVec, smul_mulVec]
  exact Submodule.sub_mem _ (hrow (Submodule.mem_sup_right ⟨Pi.single i₀ 1, rfl⟩))
    (Submodule.smul_mem _ (star (μ i₀)) (hrow (Submodule.mem_sup_left ⟨Pi.single i₀ 1, rfl⟩)))

variable {ι κ ρ K : Type*} [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ρ]
  [Field K] [StarRing K]

private lemma mulVec_conjTranspose_mulVec_of_mem_range {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {U : _root_.Matrix m r K} (hU : Uᴴ * U = 1) {u : m → K}
    (hu : u ∈ LinearMap.range U.mulVecLin) : U *ᵥ (Uᴴ *ᵥ u) = u := by
  rcases hu with ⟨z, rfl⟩; rw [mulVecLin_apply, mulVec_mulVec z Uᴴ U, hU, one_mulVec]

private lemma mul_conjTranspose_mul_eq_self_of_range_le {m p r : Type*} [Fintype m] [Fintype p]
    [Fintype r] [DecidableEq r] {U : _root_.Matrix m r K} (hU : Uᴴ * U = 1)
    {M : _root_.Matrix m p K}
    (hM : LinearMap.range M.mulVecLin ≤ LinearMap.range U.mulVecLin) : U * Uᴴ * M = M := by
  classical
  ext i j
  have hcol : M *ᵥ Pi.single j (1 : K) ∈ LinearMap.range U.mulVecLin := hM ⟨Pi.single j 1, rfl⟩
  have heq : ((U * Uᴴ * M) *ᵥ Pi.single j (1 : K)) i = (M *ᵥ Pi.single j (1 : K)) i := by
    rw [_root_.Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrFun (mulVec_conjTranspose_mulVec_of_mem_range hU hcol) i
  simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using heq

private lemma mul_mul_conjTranspose_eq_self_of_range_conjTranspose_le {m p r : Type*} [Fintype m]
    [Fintype p] [Fintype r] [DecidableEq r] {V : _root_.Matrix p r K} (hV : Vᴴ * V = 1)
    {M : _root_.Matrix m p K}
    (hM : LinearMap.range Mᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    M * V * Vᴴ = M := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, _root_.Matrix.mul_assoc] using
    congrArg conjTranspose (mul_conjTranspose_mul_eq_self_of_range_le hV hM)

private lemma vecMul_vecMul_conjTranspose_of_star_mem_range {p r : Type*} [Fintype p] [Fintype r]
    [DecidableEq r] {V : _root_.Matrix p r K} (hV : Vᴴ * V = 1) {w : p → K}
    (hw : star w ∈ LinearMap.range V.mulVecLin) : vecMul (vecMul w V) Vᴴ = w := by
  have h1 := mulVec_conjTranspose_mulVec_of_mem_range hV hw
  ext j; have hj := congrArg star (congrFun h1 j)
  simp only [Pi.star_apply, star_star, mulVec, vecMul, dotProduct, conjTranspose_apply,
    star_sum, star_mul] at hj ⊢
  rw [← hj]

/-- **Mayo–Antoulas pencil factorization**: under isometric column/row range containment,
`L_s - s • L = Y * (s • (-Yᴴ * L * X) - (-Yᴴ * L_s * X)) * Xᴴ` for every `s : K`. -/
theorem loewner_compressed_pencil_factorization {L L_s : _root_.Matrix ι κ K}
    {Y : _root_.Matrix ι ρ K} {X : _root_.Matrix κ ρ K} (hY : Yᴴ * Y = 1) (hX : Xᴴ * X = 1)
    (hcol : LinearMap.range L.mulVecLin ⊔ LinearMap.range L_s.mulVecLin ≤
      LinearMap.range Y.mulVecLin)
    (hrow : LinearMap.range Lᴴ.mulVecLin ⊔ LinearMap.range L_sᴴ.mulVecLin ≤
      LinearMap.range X.mulVecLin) (s : K) :
    L_s - s • L = Y * (s • (-Yᴴ * L * X) - (-Yᴴ * L_s * X)) * Xᴴ := by
  have hcol_p : LinearMap.range (L_s - s • L).mulVecLin ≤ LinearMap.range Y.mulVecLin := by
    rintro _ ⟨x, rfl⟩; rw [mulVecLin_apply, sub_mulVec, smul_mulVec]
    exact Submodule.sub_mem _ (hcol (Submodule.mem_sup_right ⟨x, rfl⟩))
      (Submodule.smul_mem _ s (hcol (Submodule.mem_sup_left ⟨x, rfl⟩)))
  have hrow_p : LinearMap.range (L_s - s • L)ᴴ.mulVecLin ≤ LinearMap.range X.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    rw [mulVecLin_apply, conjTranspose_sub, conjTranspose_smul, sub_mulVec, smul_mulVec]
    exact Submodule.sub_mem _ (hrow (Submodule.mem_sup_right ⟨x, rfl⟩))
      (Submodule.smul_mem _ (star s) (hrow (Submodule.mem_sup_left ⟨x, rfl⟩)))
  have hmid : s • (-Yᴴ * L * X) - (-Yᴴ * L_s * X) = Yᴴ * (L_s - s • L) * X := by
    simp only [_root_.Matrix.neg_mul, smul_neg, sub_neg_eq_add, _root_.Matrix.mul_sub,
      _root_.Matrix.sub_mul, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul]
    abel
  rw [hmid]
  calc L_s - s • L = (Y * Yᴴ * (L_s - s • L)) * X * Xᴴ := by
          rw [mul_conjTranspose_mul_eq_self_of_range_le hY hcol_p,
            mul_mul_conjTranspose_eq_self_of_range_conjTranspose_le hX hrow_p]
    _ = Y * (Yᴴ * (L_s - s • L) * X) * Xᴴ := by simp only [_root_.Matrix.mul_assoc]

/-- **Mayo–Antoulas rank-to-invertibility criterion**: under isometric column/row range
containment, `(s • L - L_s).rank = Fintype.card ρ` implies `IsUnit (s • E_hat - A_hat)`. -/
theorem isUnit_loewner_compressed_pencil_of_rank {L L_s : _root_.Matrix ι κ K}
    {Y : _root_.Matrix ι ρ K} {X : _root_.Matrix κ ρ K} (hY : Yᴴ * Y = 1) (hX : Xᴴ * X = 1)
    (hcol : LinearMap.range L.mulVecLin ⊔ LinearMap.range L_s.mulVecLin ≤
      LinearMap.range Y.mulVecLin)
    (hrow : LinearMap.range Lᴴ.mulVecLin ⊔ LinearMap.range L_sᴴ.mulVecLin ≤
      LinearMap.range X.mulVecLin) {s : K} (hrank : (s • L - L_s).rank = Fintype.card ρ) :
    IsUnit (s • (-Yᴴ * L * X) - (-Yᴴ * L_s * X)) := by
  set P_hat := s • (-Yᴴ * L * X) - (-Yᴴ * L_s * X)
  have hneg : L_s - s • L = (-1 : K) • (s • L - L_s) := by rw [neg_one_smul, neg_sub]
  have hrank' : (L_s - s • L).rank = Fintype.card ρ := by
    rw [hneg, _root_.Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.2 one_ne_zero)), hrank]
  have hle : Fintype.card ρ ≤ P_hat.rank := by
    calc Fintype.card ρ = (Y * P_hat * Xᴴ).rank := by
            rw [← loewner_compressed_pencil_factorization hY hX hcol hrow s, hrank']
      _ ≤ (Y * P_hat).rank := _root_.Matrix.rank_mul_le_left _ _
      _ ≤ P_hat.rank := _root_.Matrix.rank_mul_le_right _ _
  have hEq : P_hat.rank = Fintype.card ρ :=
    le_antisymm (_root_.Matrix.rank_le_card_width P_hat) hle
  have htop : LinearMap.range P_hat.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hEq.trans (Module.finrank_fintype_fun_eq_card K).symm)
  exact _root_.Matrix.mulVec_injective_iff_isUnit.1
    (LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 htop))

/-- **Mayo–Antoulas compressed left interpolation** at `s = μ i`. -/
theorem loewner_compressed_pencilTransfer_interp_left {μ : ι → K} {lam : κ → K} {v : ι → K}
    {w : κ → K} {Y : _root_.Matrix ι ρ K} {X : _root_.Matrix κ ρ K}
    (hY : Yᴴ * Y = 1) (hX : Xᴴ * X = 1)
    (hcol : LinearMap.range (loewnerMatrix μ lam v w).mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w).mulVecLin ≤ LinearMap.range Y.mulVecLin)
    (hrow : LinearMap.range (loewnerMatrix μ lam v w)ᴴ.mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w)ᴴ.mulVecLin ≤ LinearMap.range X.mulVecLin)
    (hv : v ∈ LinearMap.range Y.mulVecLin) {i : ι} (hi : ∀ j, μ i ≠ lam j)
    (hunit : IsUnit (μ i • (-Yᴴ * loewnerMatrix μ lam v w * X) -
      (-Yᴴ * shiftedLoewnerMatrix μ lam v w * X))) :
    pencilTransfer (-Yᴴ * loewnerMatrix μ lam v w * X) (-Yᴴ * shiftedLoewnerMatrix μ lam v w * X)
      (replicateCol Unit (Yᴴ *ᵥ v)) (replicateRow Unit (vecMul w X)) (μ i) () () = v i := by
  classical
  set L := loewnerMatrix μ lam v w; set L_s := shiftedLoewnerMatrix μ lam v w
  set P_hat := μ i • (-Yᴴ * L * X) - (-Yᴴ * L_s * X)
  have hw_eq : vecMul (Pi.single i (1 : K)) (L_s - μ i • L) = w := by
    rw [single_vecMul, one_smul]; exact shiftedLoewnerMatrix_sub_smul_row v w hi
  have hwX : vecMul w X = vecMul (vecMul (Pi.single i (1 : K)) Y) P_hat := by
    calc vecMul w X = vecMul (vecMul (Pi.single i (1 : K)) (Y * P_hat * Xᴴ)) X := by
            rw [← hw_eq, loewner_compressed_pencil_factorization hY hX hcol hrow (μ i)]
      _ = vecMul (Pi.single i (1 : K)) (Y * P_hat * (Xᴴ * X)) := by
            rw [vecMul_vecMul, _root_.Matrix.mul_assoc]
      _ = vecMul (vecMul (Pi.single i (1 : K)) Y) P_hat := by
            rw [hX, _root_.Matrix.mul_one, ← vecMul_vecMul]
  have hinv_row : vecMul (vecMul w X) P_hat⁻¹ = vecMul (Pi.single i (1 : K)) Y := by
    rw [hwX, vecMul_vecMul,
      _root_.Matrix.mul_nonsing_inv P_hat ((isUnit_iff_isUnit_det P_hat).1 hunit), vecMul_one]
  have hC : replicateRow Unit (vecMul w X) * P_hat⁻¹ =
      replicateRow Unit (vecMul (Pi.single i (1 : K)) Y) := by
    ext ⟨⟩ r; change (vecMul (vecMul w X) P_hat⁻¹) r = _; rw [hinv_row, replicateRow_apply]
  rw [pencilTransfer_def, hC]
  have hdot : (replicateRow Unit (vecMul (Pi.single i (1 : K)) Y) *
      replicateCol Unit (Yᴴ *ᵥ v)) () () = (Y *ᵥ (Yᴴ *ᵥ v)) i := by
    simp [_root_.Matrix.mul_apply, single_vecMul, mulVec, dotProduct]
  rw [hdot, mulVec_conjTranspose_mulVec_of_mem_range hY hv]

/-- **Mayo–Antoulas compressed right interpolation** at `s = lam j`. -/
theorem loewner_compressed_pencilTransfer_interp_right {μ : ι → K} {lam : κ → K} {v : ι → K}
    {w : κ → K} {Y : _root_.Matrix ι ρ K} {X : _root_.Matrix κ ρ K}
    (hY : Yᴴ * Y = 1) (hX : Xᴴ * X = 1)
    (hcol : LinearMap.range (loewnerMatrix μ lam v w).mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w).mulVecLin ≤ LinearMap.range Y.mulVecLin)
    (hrow : LinearMap.range (loewnerMatrix μ lam v w)ᴴ.mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w)ᴴ.mulVecLin ≤ LinearMap.range X.mulVecLin)
    (hw : star w ∈ LinearMap.range X.mulVecLin) {j : κ} (hj : ∀ i, μ i ≠ lam j)
    (hunit : IsUnit (lam j • (-Yᴴ * loewnerMatrix μ lam v w * X) -
      (-Yᴴ * shiftedLoewnerMatrix μ lam v w * X))) :
    pencilTransfer (-Yᴴ * loewnerMatrix μ lam v w * X) (-Yᴴ * shiftedLoewnerMatrix μ lam v w * X)
      (replicateCol Unit (Yᴴ *ᵥ v)) (replicateRow Unit (vecMul w X)) (lam j) () () = w j := by
  classical
  set L := loewnerMatrix μ lam v w; set L_s := shiftedLoewnerMatrix μ lam v w
  set Q_hat := lam j • (-Yᴴ * L * X) - (-Yᴴ * L_s * X)
  have hv_eq : (L_s - lam j • L) *ᵥ Pi.single j (1 : K) = v := by
    rw [mulVec_single, MulOpposite.op_one, one_smul]
    exact shiftedLoewnerMatrix_sub_smul_col v w hj
  have hYv : Yᴴ *ᵥ v = Q_hat *ᵥ (Xᴴ *ᵥ Pi.single j (1 : K)) := by
    calc Yᴴ *ᵥ v = Yᴴ *ᵥ ((Y * Q_hat * Xᴴ) *ᵥ Pi.single j (1 : K)) := by
            rw [← hv_eq, loewner_compressed_pencil_factorization hY hX hcol hrow (lam j)]
      _ = (Yᴴ * Y) *ᵥ (Q_hat *ᵥ (Xᴴ *ᵥ Pi.single j (1 : K))) := by
            simp only [mulVec_mulVec, _root_.Matrix.mul_assoc]
      _ = Q_hat *ᵥ (Xᴴ *ᵥ Pi.single j (1 : K)) := by rw [hY, one_mulVec]
  have hinv_col : Q_hat⁻¹ *ᵥ (Yᴴ *ᵥ v) = Xᴴ *ᵥ Pi.single j (1 : K) := by
    rw [hYv, mulVec_mulVec,
      _root_.Matrix.nonsing_inv_mul Q_hat ((isUnit_iff_isUnit_det Q_hat).1 hunit), one_mulVec]
  rw [pencilTransfer_def, _root_.Matrix.mul_assoc, ← replicateCol_mulVec, hinv_col]
  have hdot : (replicateRow Unit (vecMul w X) *
      replicateCol Unit (Xᴴ *ᵥ Pi.single j (1 : K))) () () = (vecMul (vecMul w X) Xᴴ) j := by
    simp [_root_.Matrix.mul_apply, mulVec_single, MulOpposite.op_one, one_smul, vecMul, dotProduct]
  rw [hdot, vecMul_vecMul_conjTranspose_of_star_mem_range hX hw]

/-- **Mayo–Antoulas left interpolation from pencil rank** when `κ` is nonempty. -/
theorem loewner_compressed_pencilTransfer_interp_left_of_rank [Nonempty κ]
    {μ : ι → K} {lam : κ → K} {v : ι → K} {w : κ → K}
    {Y : _root_.Matrix ι ρ K} {X : _root_.Matrix κ ρ K}
    (hY : Yᴴ * Y = 1) (hX : Xᴴ * X = 1) (hdisj : ∀ i' j, μ i' ≠ lam j)
    (hcol : LinearMap.range (loewnerMatrix μ lam v w).mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w).mulVecLin ≤ LinearMap.range Y.mulVecLin)
    (hrow : LinearMap.range (loewnerMatrix μ lam v w)ᴴ.mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w)ᴴ.mulVecLin ≤ LinearMap.range X.mulVecLin)
    {i : ι} (hrank : (μ i • loewnerMatrix μ lam v w -
      shiftedLoewnerMatrix μ lam v w).rank = Fintype.card ρ) :
    pencilTransfer (-Yᴴ * loewnerMatrix μ lam v w * X) (-Yᴴ * shiftedLoewnerMatrix μ lam v w * X)
      (replicateCol Unit (Yᴴ *ᵥ v)) (replicateRow Unit (vecMul w X)) (μ i) () () = v i :=
  loewner_compressed_pencilTransfer_interp_left hY hX hcol hrow
    (loewner_left_values_mem_range v w hdisj hcol) (fun j ↦ hdisj i j)
    (isUnit_loewner_compressed_pencil_of_rank hY hX hcol hrow hrank)

/-- **Mayo–Antoulas right interpolation from pencil rank** when `ι` is nonempty. -/
theorem loewner_compressed_pencilTransfer_interp_right_of_rank [Nonempty ι]
    {μ : ι → K} {lam : κ → K} {v : ι → K} {w : κ → K}
    {Y : _root_.Matrix ι ρ K} {X : _root_.Matrix κ ρ K}
    (hY : Yᴴ * Y = 1) (hX : Xᴴ * X = 1) (hdisj : ∀ i j', μ i ≠ lam j')
    (hcol : LinearMap.range (loewnerMatrix μ lam v w).mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w).mulVecLin ≤ LinearMap.range Y.mulVecLin)
    (hrow : LinearMap.range (loewnerMatrix μ lam v w)ᴴ.mulVecLin ⊔
        LinearMap.range (shiftedLoewnerMatrix μ lam v w)ᴴ.mulVecLin ≤ LinearMap.range X.mulVecLin)
    {j : κ} (hrank : (lam j • loewnerMatrix μ lam v w -
      shiftedLoewnerMatrix μ lam v w).rank = Fintype.card ρ) :
    pencilTransfer (-Yᴴ * loewnerMatrix μ lam v w * X) (-Yᴴ * shiftedLoewnerMatrix μ lam v w * X)
      (replicateCol Unit (Yᴴ *ᵥ v)) (replicateRow Unit (vecMul w X)) (lam j) () () = w j :=
  loewner_compressed_pencilTransfer_interp_right hY hX hcol hrow
    (loewner_right_values_star_mem_range v w hdisj hrow) (fun i ↦ hdisj i j)
    (isUnit_loewner_compressed_pencil_of_rank hY hX hcol hrow hrank)

end MayoAntoulasCompression

section Witnesses

private theorem loewner_witness_rat_inv_add_one :
    let g : _root_.RatFunc ℚ := (_root_.RatFunc.X + 1)⁻¹
    let μ : Fin 2 → ℚ := ![0, 1]; let lam : Fin 2 → ℚ := ![2, 3]
    let v : Fin 2 → ℚ := fun i ↦ _root_.RatFunc.eval (RingHom.id ℚ) (μ i) g
    let w : Fin 2 → ℚ := fun j ↦ _root_.RatFunc.eval (RingHom.id ℚ) (lam j) g
    let L := loewnerMatrix μ lam v w; let L_s := shiftedLoewnerMatrix μ lam v w
    let Y : _root_.Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) ![2, 1]
    let X : _root_.Matrix (Fin 2) (Fin 1) ℚ := replicateCol (Fin 1) ![4 / 5, 3 / 5]
    PaperLib.RatFunc.mcmillanDegree g = 1 ∧ L.rank = 1 ∧
      (∀ i : Fin 2, pencilTransfer (-Yᵀ * L * X) (-Yᵀ * L_s * X)
        (replicateCol Unit (Yᵀ *ᵥ v)) (replicateRow Unit (vecMul w X)) (μ i) () () = v i) ∧
      (∀ j : Fin 2, pencilTransfer (-Yᵀ * L * X) (-Yᵀ * L_s * X)
        (replicateCol Unit (Yᵀ *ᵥ v)) (replicateRow Unit (vecMul w X)) (lam j) () () = w j) := by
  intro g μ lam v w L L_s Y X
  have hp_deg : (Polynomial.X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  have hp_ne : (Polynomial.X + 1 : ℚ[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hg_div : g = algebraMap ℚ[X] (_root_.RatFunc ℚ) 1 /
      algebraMap ℚ[X] (_root_.RatFunc ℚ) (Polynomial.X + 1) := by simp [g, one_div, map_add]
  have hdeg : PaperLib.RatFunc.mcmillanDegree g = 1 := by
    rw [hg_div, PaperLib.RatFunc.mcmillanDegree_div_eq_max_natDegree isCoprime_one_left hp_ne,
      Polynomial.natDegree_one, hp_deg, max_eq_right (Nat.zero_le 1)]
  have hμ : Function.Injective μ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
  have hlam : Function.Injective lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have hdisj : ∀ i j : Fin 2, μ i ≠ lam j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [μ, lam]
  have hden : g.denom = Polynomial.X + 1 := by
    have hassoc :=
      PaperLib.RatFunc.associated_denom_div_of_isCoprime isCoprime_one_left hp_ne
    rw [← hg_div] at hassoc
    exact Polynomial.eq_of_monic_of_associated g.monic_denom
      (by simpa using Polynomial.monic_X_add_C (1 : ℚ)) hassoc
  have hpole_μ : ∀ i : Fin 2, g.denom.eval (μ i) ≠ 0 := fun i ↦ by
    rw [hden]; fin_cases i <;> norm_num [μ]
  have hpole_lam : ∀ j : Fin 2, g.denom.eval (lam j) ≠ 0 := fun j ↦ by
    rw [hden]; fin_cases j <;> norm_num [lam]
  have hrank : L.rank = 1 := (rank_loewnerMatrix_eq_mcmillanDegree g hμ hlam hdisj hpole_μ hpole_lam
    (by simp [hdeg]) (by simp [hdeg])).trans hdeg
  have hv_val : v = ![1, 1 / 2] := by
    ext i; have hne : (Polynomial.X + 1 : ℚ[X]).eval (μ i) ≠ 0 := hden ▸ hpole_μ i
    change _root_.RatFunc.eval (RingHom.id ℚ) (μ i) g = _
    rw [hg_div, PaperLib.RatFunc.eval_div_eq_div (μ i) 1 hne]; fin_cases i <;> norm_num [μ]
  have hw_val : w = ![1 / 3, 1 / 4] := by
    ext j; have hne : (Polynomial.X + 1 : ℚ[X]).eval (lam j) ≠ 0 := hden ▸ hpole_lam j
    change _root_.RatFunc.eval (RingHom.id ℚ) (lam j) g = _
    rw [hg_div, PaperLib.RatFunc.eval_div_eq_div (lam j) 1 hne]; fin_cases j <;> norm_num [lam]
  have hinterp : ∀ s : ℚ, s + 1 ≠ 0 → pencilTransfer (-Yᵀ * L * X) (-Yᵀ * L_s * X)
      (replicateCol Unit (Yᵀ *ᵥ v)) (replicateRow Unit (vecMul w X)) s () () = (s + 1)⁻¹ := by
    intro s hs
    have hdet : ((s • (-Yᵀ * L * X) - (-Yᵀ * L_s * X)).det) = (25 / 24 : ℚ) * (s + 1) := by
      rw [det_unique]
      simp only [_root_.Matrix.sub_apply, _root_.Matrix.smul_apply, _root_.Matrix.neg_mul,
        _root_.Matrix.neg_apply, _root_.Matrix.mul_apply, transpose_apply, Y, X, L, L_s,
        loewnerMatrix_apply, shiftedLoewnerMatrix_apply, replicateCol_apply, μ, lam, hv_val,
        hw_val, Fin.sum_univ_two, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
        smul_eq_mul]
      ring
    rw [pencilTransfer_def, _root_.Matrix.inv_def, adjugate_fin_one, hdet, Ring.inverse_eq_inv']
    simp only [_root_.Matrix.mul_smul, _root_.Matrix.mul_one, _root_.Matrix.smul_apply,
      _root_.Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      replicateRow_apply, replicateCol_apply, Y, X, hv_val, hw_val, vecMul, mulVec, dotProduct,
      transpose_apply, Fin.sum_univ_two, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      smul_eq_mul]
    field_simp [hs]; ring
  refine ⟨hdeg, hrank, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hinterp (μ i) (by fin_cases i <;> norm_num [μ]), hv_val]; fin_cases i <;> norm_num [μ]
  · rw [hinterp (lam j) (by fin_cases j <;> norm_num [lam]), hw_val]; fin_cases j <;> norm_num [lam]

private theorem loewner_rank_lt_mcmillanDegree_witness :
    let g : _root_.RatFunc ℚ := (_root_.RatFunc.X ^ 2 + 1)⁻¹
    let μ : Fin 1 → ℚ := ![0]; let lam : Fin 1 → ℚ := ![1]
    let L := loewnerMatrix μ lam (fun i ↦ _root_.RatFunc.eval (RingHom.id ℚ) (μ i) g)
      (fun j ↦ _root_.RatFunc.eval (RingHom.id ℚ) (lam j) g)
    PaperLib.RatFunc.mcmillanDegree g = 2 ∧ L.rank = 1 ∧
      L.rank < PaperLib.RatFunc.mcmillanDegree g := by
  intro g μ lam L
  have hq_deg : (Polynomial.X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hq_ne : (Polynomial.X ^ 2 + 1 : ℚ[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hq_deg; omega
  have hg_div : g = algebraMap ℚ[X] (_root_.RatFunc ℚ) 1 /
      algebraMap ℚ[X] (_root_.RatFunc ℚ) (Polynomial.X ^ 2 + 1) := by
    simp [g, one_div, map_add, map_pow]
  have hdeg : PaperLib.RatFunc.mcmillanDegree g = 2 := by
    rw [hg_div, PaperLib.RatFunc.mcmillanDegree_div_eq_max_natDegree isCoprime_one_left hq_ne,
      Polynomial.natDegree_one, hq_deg, max_eq_right (Nat.zero_le 2)]
  have hL : L = _root_.Matrix.of fun _ _ ↦ (-1 / 2 : ℚ) := by
    ext i j; fin_cases i; fin_cases j
    have hev0 : _root_.RatFunc.eval (RingHom.id ℚ) 0 g = 1 := by
      rw [hg_div, PaperLib.RatFunc.eval_div_eq_div 0 1 (by norm_num)]; norm_num
    have hev1 : _root_.RatFunc.eval (RingHom.id ℚ) 1 g = 1 / 2 := by
      rw [hg_div, PaperLib.RatFunc.eval_div_eq_div 1 1 (by norm_num)]; norm_num
    simp only [L, loewnerMatrix_apply, μ, lam, hev0, hev1,
      _root_.Matrix.cons_val_fin_one]; norm_num
  have hunit : IsUnit L := by
    rw [isUnit_iff_isUnit_det, hL, det_unique]; exact isUnit_iff_ne_zero.2 (by norm_num)
  have hrank : L.rank = 1 := (_root_.Matrix.rank_of_isUnit L hunit).trans (Fintype.card_fin 1)
  exact ⟨hdeg, hrank, by omega⟩

private theorem loewner_transpose_compression_fails_complex_witness :
    let v : Fin 2 → ℂ := ![(Complex.I + 1)⁻¹, (-Complex.I + 1)⁻¹]
    let w : Fin 2 → ℂ := ![(2 * Complex.I + 1)⁻¹, (-2 * Complex.I + 1)⁻¹]
    let μ : Fin 2 → ℂ := ![Complex.I, -Complex.I]
    let lam : Fin 2 → ℂ := ![2 * Complex.I, -2 * Complex.I]
    let L := loewnerMatrix μ lam v w; let L_s := shiftedLoewnerMatrix μ lam v w
    let Y : _root_.Matrix (Fin 2) (Fin 1) ℂ := replicateCol (Fin 1) v
    Yᴴ * Y = 1 ∧ Yᵀ * Y = 0 ∧ Yᵀ * L = 0 ∧ Yᵀ * L_s = 0 ∧ ∀ X : _root_.Matrix (Fin 2) (Fin 1) ℂ,
      pencilTransfer (-Yᵀ * L * X) (-Yᵀ * L_s * X)
        (replicateCol Unit (Yᵀ *ᵥ v)) (replicateRow Unit (vecMul w X)) Complex.I () () ≠ v 0 := by
  intro v w μ lam L L_s Y
  have hne_one : ∀ c : ℂ, c.re = 1 → c ≠ 0 := fun c hc h0 ↦ by rw [h0] at hc; norm_num at hc
  have hI1 : Complex.I + 1 ≠ 0 := hne_one _ (by norm_num)
  have hmi : ∀ i : Fin 2, μ i + 1 ≠ 0 := fun i ↦ by
    fin_cases i <;> exact hne_one _ (by norm_num [μ])
  have hlj : ∀ j : Fin 2, lam j + 1 ≠ 0 := fun j ↦ by
    fin_cases j <;> exact hne_one _ (by norm_num [lam])
  have hij : ∀ i j : Fin 2, μ i - lam j ≠ 0 := fun i j h ↦ by
    have := congrArg Complex.im h; fin_cases i <;> fin_cases j <;> norm_num [μ, lam] at this
  have hv0 : (Complex.I + 1)⁻¹ = (1 - Complex.I) / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_sq / 2)
  have hv1 : (-Complex.I + 1)⁻¹ = (1 + Complex.I) / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -Complex.I_sq / 2)
  have hYHY : Yᴴ * Y = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Y, v, _root_.Matrix.mul_apply, conjTranspose_apply, replicateCol_apply,
      Fin.sum_univ_two, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, hv0, hv1,
      one_apply_eq, Complex.star_def, map_div₀, map_sub, map_add, map_one, Complex.conj_I,
      map_ofNat]
    linear_combination -Complex.I_sq / 2
  have hYTY : Yᵀ * Y = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [Y, v, _root_.Matrix.mul_apply, transpose_apply, replicateCol_apply,
      Fin.sum_univ_two, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, hv0, hv1,
      _root_.Matrix.zero_apply]
    linear_combination Complex.I_sq / 2
  have hL_fac : L = -vecMulVec v w := by
    ext i j; have hvi : v i = (μ i + 1)⁻¹ := by fin_cases i <;> rfl
    have hwj : w j = (lam j + 1)⁻¹ := by fin_cases j <;> rfl
    change loewnerMatrix μ lam v w i j = (-vecMulVec v w) i j
    rw [loewnerMatrix_apply, _root_.Matrix.neg_apply, vecMulVec_apply, hvi, hwj]
    field_simp [hij i j, hmi i, hlj j]; ring
  have hLs_fac : L_s = vecMulVec v w := by
    ext i j; have hvi : v i = (μ i + 1)⁻¹ := by fin_cases i <;> rfl
    have hwj : w j = (lam j + 1)⁻¹ := by fin_cases j <;> rfl
    change shiftedLoewnerMatrix μ lam v w i j = vecMulVec v w i j
    rw [shiftedLoewnerMatrix_apply, vecMulVec_apply, hvi, hwj]
    field_simp [hij i j, hmi i, hlj j]; ring
  have hYTv : Yᵀ *ᵥ v = 0 := by
    ext i; fin_cases i
    simpa [Y, _root_.Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (congrFun hYTY 0) 0
  have hYTL : Yᵀ * L = 0 := by
    rw [hL_fac, _root_.Matrix.mul_neg, neg_eq_zero]; ext i j; rw [Fin.eq_zero i]
    have h0 := congrFun hYTv 0
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_two, Pi.zero_apply] at h0
    rw [_root_.Matrix.mul_apply, _root_.Matrix.zero_apply, Fin.sum_univ_two, transpose_apply,
      transpose_apply, vecMulVec_apply, vecMulVec_apply, ← mul_assoc, ← mul_assoc, ← add_mul, h0,
      zero_mul]
  have hYTLs : Yᵀ * L_s = 0 := by
    rw [hLs_fac, ← neg_neg (vecMulVec v w), ← hL_fac, _root_.Matrix.mul_neg, hYTL, neg_zero]
  refine ⟨hYHY, hYTY, hYTL, hYTLs, fun X ↦ ?_⟩
  have hzero : pencilTransfer (-Yᵀ * L * X) (-Yᵀ * L_s * X)
      (replicateCol Unit (Yᵀ *ᵥ v)) (replicateRow Unit (vecMul w X)) Complex.I () () = 0 := by
    rw [hYTv, replicateCol_zero, pencilTransfer_zero_B, _root_.Matrix.zero_apply]
  rw [hzero]; exact (inv_ne_zero hI1).symm

end Witnesses

end PaperLib.Matrix
