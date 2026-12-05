module

public import PaperLib.Combinatorics.Permutation.SchubertPolynomial.DividedDiff
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

/-!
# Enriched Schubert Polynomials: Kempf–Laksov Formula, Specializations, and Automorphisms

This module builds on `PaperLib.Combinatorics.Permutation.SchubertPolynomial.DividedDiff` to
formalize explicit enriched Schubert polynomials and ring automorphisms in $\Lambda_R[x; y]$ over
an arbitrary commutative ring $R$:

- Elementary and complete homogeneous symmetric polynomials `elemSymmFin` and `completeSymmFin`
  with their formal convolution inverse identity.
- The Kempf–Laksov determinantal formula (`kempfLaksovMatrix`, `kempfLaksovDet`) and Grassmannian
  enriched Schubert polynomials (`grassmannianEnrichedSchubertGr`, `grassmannianEnrichedSchubert`)
  defined directly on Mathlib's `YoungDiagram`, with trailing-zero invariance and explicit
  evaluations at $\emptyset$ and $(1)$.
- The truncated Chern specialization $c \mapsto c^{(m)} = \prod_{i=-m+1}^0 \frac{1+y_i}{1-x_i}$
  (`evalChernTrunc`) and simple-reflection enriched Schubert polynomials
  (`simpleEnrichedSchubert`), proving divided-difference recursion and specialization to shifted
  double Schubert polynomials.
- The duality involution $\omega$ (`omegaAlgEquiv`: $c \mapsto \omega(c)$, $x_i \mapsto -x_{1-i}$,
  $y_i \mapsto -y_{1-i}$) and the invertible translation automorphism $\gamma$ and its integer
  powers $\gamma^m$ (`gammaAlgEquiv`, `gammaPowAlgEquiv`: $c \mapsto c \cdot \frac{1+y_1}{1-x_1}$,
  $x_i \mapsto x_{i+1}$, $y_i \mapsto y_{i+1}$), together with their action on simple reflections.

## Main definitions

- `PaperLib.Combinatorics.SchubertPolynomial.elemSymmFin`,
  `PaperLib.Combinatorics.SchubertPolynomial.completeSymmFin`,
  `PaperLib.Combinatorics.SchubertPolynomial.relTorusChernPiece`,
  `PaperLib.Combinatorics.SchubertPolynomial.twistedChernEntry`,
  `PaperLib.Combinatorics.SchubertPolynomial.kempfLaksovMatrix`,
  `PaperLib.Combinatorics.SchubertPolynomial.kempfLaksovDet`,
  `PaperLib.Combinatorics.SchubertPolynomial.grassmannianEnrichedSchubertGr`,
  `PaperLib.Combinatorics.SchubertPolynomial.grassmannianEnrichedSchubert`,
  `PaperLib.Combinatorics.SchubertPolynomial.singleBoxDiagram`:
  the Kempf–Laksov determinantal formula over `YoungDiagram`.
- `PaperLib.Combinatorics.SchubertPolynomial.chernTruncPiece`,
  `PaperLib.Combinatorics.SchubertPolynomial.evalChernTrunc`,
  `PaperLib.Combinatorics.SchubertPolynomial.simpleEnrichedSchubert`:
  truncated Chern specialization $c \mapsto c^{(m)}$ and simple-reflection Schubert polynomials.
- `PaperLib.Combinatorics.SchubertPolynomial.omegaChernPiece`,
  `PaperLib.Combinatorics.SchubertPolynomial.omegaAlgEquiv`,
  `PaperLib.Combinatorics.SchubertPolynomial.gammaChernPiece`,
  `PaperLib.Combinatorics.SchubertPolynomial.gammaInvChernPiece`,
  `PaperLib.Combinatorics.SchubertPolynomial.gammaAlgEquiv`,
  `PaperLib.Combinatorics.SchubertPolynomial.gammaPowAlgEquiv`:
  the duality involution $\omega$ and translation automorphisms $\gamma, \gamma^m$.

## Main results

- `PaperLib.Combinatorics.SchubertPolynomial.sum_elemSymmFin_mul_neg_one_pow_completeSymmFin`,
  `PaperLib.Combinatorics.SchubertPolynomial.kempfLaksovDet_snoc_zero`,
  `PaperLib.Combinatorics.SchubertPolynomial.grassmannianEnrichedSchubert_eq_kempfLaksovDet`,
  `PaperLib.Combinatorics.SchubertPolynomial.grassmannianEnrichedSchubert_bot`,
  `PaperLib.Combinatorics.SchubertPolynomial.grassmannianEnrichedSchubert_singleBox`:
  convolution inverse identity, trailing-zero invariance, and base evaluations.
- `PaperLib.Combinatorics.SchubertPolynomial.divDiffX_simpleEnrichedSchubert_of_ne_zero`,
  `PaperLib.Combinatorics.SchubertPolynomial.evalChernTrunc_simpleEnrichedSchubert_of_nonneg`:
  divided-difference recursion and truncated Chern specialization on simple reflections.
- `PaperLib.Combinatorics.SchubertPolynomial.sum_neg_one_pow_cVarFl_mul_omegaChernPiece`,
  `PaperLib.Combinatorics.SchubertPolynomial.omegaAlgEquiv_omegaAlgEquiv`,
  `PaperLib.Combinatorics.SchubertPolynomial.omegaAlgEquiv_simpleEnrichedSchubert`,
  `PaperLib.Combinatorics.SchubertPolynomial.gammaPowAlgEquiv_xVar`,
  `PaperLib.Combinatorics.SchubertPolynomial.gammaPowAlgEquiv_yVarFl`,
  `PaperLib.Combinatorics.SchubertPolynomial.gammaAlgEquiv_simpleEnrichedSchubert`:
  algebraic properties of $\omega$ and $\gamma^m$ and their actions on simple reflections.

## References

- G. Kempf and D. Laksov, *The determinantal formula of Schubert calculus*,
  Acta Mathematica, 1974. DOI: 10.1007/bf02392111
- W. Fulton, *Flags, Schubert polynomials, degeneracy loci, and determinantal formulas*,
  Duke Mathematical Journal, 1992. DOI: 10.1215/s0012-7094-92-06516-1
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*,
  Oxford University Press, 1995. DOI: 10.1093/oso/9780198534891.001.0001
- W. Fulton, *Young Tableaux*,
  Cambridge University Press, 1996. DOI: 10.1017/cbo9780511626241
- T. Ikeda, L. C. Mihalcea, and H. Naruse, *Double Schubert polynomials for the classical groups*,
  Advances in Mathematics, 2010. DOI: 10.1016/j.aim.2010.07.008
-/

public section

namespace PaperLib.Combinatorics.SchubertPolynomial

section KempfLaksovFormula

section SymmPieces

variable {S : Type*} [CommSemiring S]

/-- Degree-$d$ elementary symmetric polynomial $e_d(v_0, \ldots, v_{n-1})$ in $n$ variables. -/
@[expose] def elemSymmFin : ∀ (n : ℕ), (Fin n → S) → ℕ → S
  | 0, _, d => if d = 0 then 1 else 0
  | _ + 1, _, 0 => 1
  | n + 1, v, d + 1 =>
    elemSymmFin n (v ∘ Fin.castSucc) (d + 1) +
      v (Fin.last n) * elemSymmFin n (v ∘ Fin.castSucc) d

@[simp] lemma elemSymmFin_zero_left (v : Fin 0 → S) (d : ℕ) :
    elemSymmFin 0 v d = if d = 0 then 1 else 0 := rfl

@[simp] lemma elemSymmFin_zero_right (n : ℕ) (v : Fin n → S) : elemSymmFin n v 0 = 1 := by
  cases n <;> rfl

@[simp] lemma elemSymmFin_succ_succ (n : ℕ) (v : Fin (n + 1) → S) (d : ℕ) :
    elemSymmFin (n + 1) v (d + 1) = elemSymmFin n (v ∘ Fin.castSucc) (d + 1) +
      v (Fin.last n) * elemSymmFin n (v ∘ Fin.castSucc) d := rfl

lemma elemSymmFin_one (n : ℕ) (v : Fin n → S) : elemSymmFin n v 1 = ∑ i : Fin n, v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [elemSymmFin_succ_succ, ih, elemSymmFin_zero_right, mul_one, Fin.sum_univ_castSucc]; rfl

/-- Degree-$d$ complete homogeneous symmetric polynomial $h_d(v_0, \ldots, v_{n-1})$. -/
@[expose] def completeSymmFin : ∀ (n : ℕ), (Fin n → S) → ℕ → S
  | 0, _, d => if d = 0 then 1 else 0
  | n + 1, v, d =>
    ∑ k ∈ Finset.range (d + 1), v (Fin.last n) ^ (d - k) * completeSymmFin n (v ∘ Fin.castSucc) k

@[simp] lemma completeSymmFin_zero_left (v : Fin 0 → S) (d : ℕ) :
    completeSymmFin 0 v d = if d = 0 then 1 else 0 := rfl

@[simp] lemma completeSymmFin_zero_right (n : ℕ) (v : Fin n → S) : completeSymmFin n v 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [completeSymmFin, ih]

lemma completeSymmFin_succ_succ (n : ℕ) (v : Fin (n + 1) → S) (d : ℕ) :
    completeSymmFin (n + 1) v (d + 1) =
      completeSymmFin n (v ∘ Fin.castSucc) (d + 1) +
        v (Fin.last n) * completeSymmFin (n + 1) v d := by
  change ∑ k ∈ Finset.range (d + 1 + 1),
      v (Fin.last n) ^ (d + 1 - k) * completeSymmFin n (v ∘ Fin.castSucc) k =
    completeSymmFin n (v ∘ Fin.castSucc) (d + 1) +
      v (Fin.last n) * ∑ k ∈ Finset.range (d + 1),
        v (Fin.last n) ^ (d - k) * completeSymmFin n (v ∘ Fin.castSucc) k
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, add_comm, Finset.mul_sum]
  refine congrArg (completeSymmFin n (v ∘ Fin.castSucc) (d + 1) + ·)
    (Finset.sum_congr rfl fun k hk ↦ ?_)
  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : d + 1 - k = d - k + 1 := by omega
  rw [hsub, pow_succ', mul_assoc]

lemma completeSymmFin_one (n : ℕ) (v : Fin n → S) : completeSymmFin n v 1 = ∑ i : Fin n, v i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [completeSymmFin_succ_succ, ih, completeSymmFin_zero_right, mul_one, Fin.sum_univ_castSucc]
    rfl

end SymmPieces

variable {R : Type*} [CommRing R]

/-- Convolution inverse identity $\sum_{p=0}^d e_p(v) (-1)^{d-p} h_{d-p}(v) = \delta_{d, 0}$. -/
theorem sum_elemSymmFin_mul_neg_one_pow_completeSymmFin {S : Type*} [CommRing S] (n : ℕ)
    (v : Fin n → S) (d : ℕ) :
    (∑ p ∈ Finset.range (d + 1),
      elemSymmFin n v p * ((-1 : S) ^ (d - p) * completeSymmFin n v (d - p))) =
      if d = 0 then 1 else 0 := by
  induction n generalizing d with
  | zero =>
    rcases d with _ | d
    · simp
    · simp only [Nat.succ_ne_zero, ↓reduceIte]; refine Finset.sum_eq_zero fun p _ ↦ ?_
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · simp [hp0]
  | succ n ih =>
    rcases d with _ | d
    · simp
    · let v' := v ∘ Fin.castSucc
      let z := v (Fin.last n)
      have hterm : ∀ {p : ℕ}, p ∈ Finset.range (d + 1) →
          elemSymmFin n v' p * ((-1 : S) ^ (d + 1 - p) * completeSymmFin (n + 1) v (d + 1 - p)) +
            z * elemSymmFin n v' p * ((-1 : S) ^ (d - p) * completeSymmFin (n + 1) v (d - p)) =
          elemSymmFin n v' p * ((-1 : S) ^ (d + 1 - p) * completeSymmFin n v' (d + 1 - p)) := by
        intro p hp; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hsub : d + 1 - p = d - p + 1 := by omega
        rw [hsub, completeSymmFin_succ_succ n v (d - p), pow_succ]
        change elemSymmFin n v' p * (((-1 : S) ^ (d - p) * -1) *
              (completeSymmFin n v' (d - p + 1) + z * completeSymmFin (n + 1) v (d - p))) +
            z * elemSymmFin n v' p * ((-1 : S) ^ (d - p) * completeSymmFin (n + 1) v (d - p)) =
          elemSymmFin n v' p * (((-1 : S) ^ (d - p) * -1) * completeSymmFin n v' (d - p + 1))
        ring
      have hsplit1 : (∑ p ∈ Finset.range (d + 1 + 1),
            elemSymmFin (n + 1) v p *
              ((-1 : S) ^ (d + 1 - p) * completeSymmFin (n + 1) v (d + 1 - p))) =
          elemSymmFin n v' 0 * ((-1 : S) ^ (d + 1) * completeSymmFin (n + 1) v (d + 1)) +
            ∑ p ∈ Finset.range (d + 1), (elemSymmFin n v' (p + 1) + z * elemSymmFin n v' p) *
              ((-1 : S) ^ (d - p) * completeSymmFin (n + 1) v (d - p)) := by
        rw [Finset.sum_range_succ']; simp [v', z, add_comm]
      have hsplit2 : (∑ p ∈ Finset.range (d + 1 + 1),
            elemSymmFin n v' p *
              ((-1 : S) ^ (d + 1 - p) * completeSymmFin (n + 1) v (d + 1 - p))) =
          elemSymmFin n v' 0 * ((-1 : S) ^ (d + 1) * completeSymmFin (n + 1) v (d + 1)) +
            ∑ p ∈ Finset.range (d + 1), elemSymmFin n v' (p + 1) *
              ((-1 : S) ^ (d - p) * completeSymmFin (n + 1) v (d - p)) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      have hsplit3 : (∑ p ∈ Finset.range (d + 1 + 1),
            elemSymmFin n v' p *
              ((-1 : S) ^ (d + 1 - p) * completeSymmFin (n + 1) v (d + 1 - p))) =
          (∑ p ∈ Finset.range (d + 1), elemSymmFin n v' p *
              ((-1 : S) ^ (d + 1 - p) * completeSymmFin (n + 1) v (d + 1 - p))) +
            elemSymmFin n v' (d + 1) *
              ((-1 : S) ^ (d + 1 - (d + 1)) * completeSymmFin n v' (d + 1 - (d + 1))) := by
        rw [Finset.sum_range_succ, Nat.sub_self, completeSymmFin_zero_right,
          completeSymmFin_zero_right]
      rw [hsplit1]; simp_rw [add_mul]
      rw [Finset.sum_add_distrib, ← add_assoc, ← hsplit2, hsplit3, add_right_comm,
        ← Finset.sum_add_distrib, Finset.sum_congr rfl fun p hp ↦ hterm hp,
        ← Finset.sum_range_succ, ih]

/-- Degree-$d$ piece of $\frac{\prod_{j \le m}(1 + y_j)}{\prod_{j \le 0}(1 + y_j)}$ in $R[y]$. -/
noncomputable def relTorusChernPiece (m d : ℤ) : BaseWeightRing R :=
  if d < 0 then 0
  else if 0 ≤ m then elemSymmFin m.toNat (fun i : Fin m.toNat ↦ yVar ((i.1 : ℤ) + 1)) d.toNat
  else (-1) ^ d.toNat *
    completeSymmFin (-m).toNat (fun i : Fin (-m).toNat ↦ yVar (m + 1 + (i.1 : ℤ))) d.toNat

lemma relTorusChernPiece_def (m d : ℤ) :
    (relTorusChernPiece m d : BaseWeightRing R) =
      if d < 0 then 0
      else if 0 ≤ m then elemSymmFin m.toNat (fun i : Fin m.toNat ↦ yVar ((i.1 : ℤ) + 1)) d.toNat
      else (-1) ^ d.toNat *
        completeSymmFin (-m).toNat (fun i : Fin (-m).toNat ↦ yVar (m + 1 + (i.1 : ℤ))) d.toNat := by
  rfl

@[simp] lemma relTorusChernPiece_zero_right (m : ℤ) :
    (relTorusChernPiece m 0 : BaseWeightRing R) = 1 := by
  by_cases hm : 0 ≤ m <;> simp [relTorusChernPiece, hm]

lemma relTorusChernPiece_zero_left_of_pos {d : ℤ} (hd : 0 < d) :
    (relTorusChernPiece 0 d : BaseWeightRing R) = 0 := by
  have hdnot : ¬ d < 0 := not_lt.mpr hd.le
  have hdtoNat : d.toNat ≠ 0 := by omega
  simp [relTorusChernPiece, hdnot, hdtoNat]

/-- Degree-$d$ piece $c(i)_d \in \Lambda_R[y]$ of $c \cdot \frac{\prod_{j \le m}(1 + y_j)}
{\prod_{j \le 0}(1 + y_j)}$. -/
noncomputable def twistedChernEntry (m d : ℤ) : ChernWeightRing R :=
  if d < 0 then 0
  else ∑ p ∈ Finset.range (d.toNat + 1),
    cVar p * MvPolynomial.C (relTorusChernPiece m (d - (p : ℤ)))

lemma twistedChernEntry_def (m d : ℤ) :
    (twistedChernEntry m d : ChernWeightRing R) =
      if d < 0 then 0
      else ∑ p ∈ Finset.range (d.toNat + 1),
        cVar p * MvPolynomial.C (relTorusChernPiece m (d - (p : ℤ))) := by
  rfl

lemma twistedChernEntry_of_neg {m d : ℤ} (hd : d < 0) :
    (twistedChernEntry m d : ChernWeightRing R) = 0 := by simp [twistedChernEntry, hd]

@[simp] lemma twistedChernEntry_zero_right (m : ℤ) :
    (twistedChernEntry m 0 : ChernWeightRing R) = 1 := by simp [twistedChernEntry]

@[simp] lemma twistedChernEntry_zero_natCast (d : ℕ) :
    (twistedChernEntry 0 (d : ℤ) : ChernWeightRing R) = cVar d := by
  have hdnot : ¬ (d : ℤ) < 0 := by omega
  simp only [twistedChernEntry, hdnot, ↓reduceIte, Int.toNat_natCast]
  rw [Finset.sum_eq_single d]
  · simp
  · intro p hp hne
    have hlt : p < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)) hne
    rw [relTorusChernPiece_zero_left_of_pos (by omega), map_zero, mul_zero]
  · intro hdmem; exact False.elim (hdmem (Finset.mem_range.mpr (Nat.lt_succ_self d)))

/-- The $s \times s$ Kempf–Laksov matrix $(c(i)_{\mu_i - i + j})_{1 \le i, j \le s}$ in
$\Lambda_R[y]$. -/
noncomputable def kempfLaksovMatrix (s : ℕ) (μ : Fin s → ℕ) :
    Matrix (Fin s) (Fin s) (ChernWeightRing R) :=
  fun i j ↦ twistedChernEntry ((μ i : ℤ) - (i.1 + 1 : ℤ)) ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ))

@[simp] lemma kempfLaksovMatrix_apply (s : ℕ) (μ : Fin s → ℕ) (i j : Fin s) :
    (kempfLaksovMatrix s μ i j : ChernWeightRing R) =
      twistedChernEntry ((μ i : ℤ) - (i.1 + 1 : ℤ)) ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) := by
  rfl

/-- The Kempf–Laksov determinant $\det(c(i)_{\mu_i - i + j})_{1 \le i, j \le s} \in
\Lambda_R[y]$. -/
noncomputable def kempfLaksovDet (s : ℕ) (μ : Fin s → ℕ) : ChernWeightRing R :=
  (kempfLaksovMatrix (R := R) s μ).det

lemma kempfLaksovDet_def (s : ℕ) (μ : Fin s → ℕ) :
    (kempfLaksovDet s μ : ChernWeightRing R) = (kempfLaksovMatrix (R := R) s μ).det := by
  rfl

@[simp] lemma kempfLaksovDet_zero (μ : Fin 0 → ℕ) :
    (kempfLaksovDet 0 μ : ChernWeightRing R) = 1 := by
  unfold kempfLaksovDet; exact Matrix.det_fin_zero

lemma kempfLaksovDet_one (μ : Fin 1 → ℕ) :
    (kempfLaksovDet 1 μ : ChernWeightRing R) = twistedChernEntry ((μ 0 : ℤ) - 1) (μ 0 : ℤ) := by
  rw [kempfLaksovDet, Matrix.det_fin_one, kempfLaksovMatrix_apply]; simp

/-- Appending a trailing zero preserves the Kempf–Laksov determinant. -/
theorem kempfLaksovDet_snoc_zero (s : ℕ) (μ : Fin s → ℕ) :
    (kempfLaksovDet (s + 1) (Fin.snoc μ 0) : ChernWeightRing R) = kempfLaksovDet s μ := by
  rw [kempfLaksovDet, Matrix.det_succ_row _ (Fin.last s), Fin.sum_univ_castSucc]
  have hoff : (∑ j : Fin s, (-1 : ChernWeightRing R) ^ ((Fin.last s : ℕ) + (Fin.castSucc j : ℕ)) *
        kempfLaksovMatrix (R := R) (s + 1) (Fin.snoc μ 0) (Fin.last s) (Fin.castSucc j) *
        ((kempfLaksovMatrix (R := R) (s + 1) (Fin.snoc μ 0)).submatrix
          (Fin.last s).succAbove (Fin.castSucc j).succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hentry :
        (kempfLaksovMatrix (s + 1) (Fin.snoc μ 0) (Fin.last s) (Fin.castSucc j) :
          ChernWeightRing R) = 0 := by
      rw [kempfLaksovMatrix_apply]; exact twistedChernEntry_of_neg (by simp)
    rw [hentry, mul_zero, zero_mul]
  have hdiag :
      (kempfLaksovMatrix (s + 1) (Fin.snoc μ 0) (Fin.last s) (Fin.last s) :
        ChernWeightRing R) = 1 := by
    simp [kempfLaksovMatrix_apply]
  have hsign : (-1 : ChernWeightRing R) ^ ((Fin.last s : ℕ) + (Fin.last s : ℕ)) = 1 := by
    change (-1 : ChernWeightRing R) ^ (s + s) = 1
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsub : (kempfLaksovMatrix (R := R) (s + 1) (Fin.snoc μ 0)).submatrix
      (Fin.last s).succAbove (Fin.last s).succAbove = kempfLaksovMatrix (R := R) s μ := by
    ext i j; simp [kempfLaksovMatrix_apply, Fin.succAbove_last]
  rw [hoff, zero_add, hdiag, hsign, mul_one, one_mul, hsub, kempfLaksovDet]

/-- The Grassmannian enriched Schubert polynomial $\mathbf{S}_{w_\lambda}(c; y) \in \Lambda_R[y]$
associated directly to a `YoungDiagram` $\lambda$, via the Kempf–Laksov determinant of size
`lam.colLen 0`. -/
noncomputable def grassmannianEnrichedSchubertGr (lam : YoungDiagram) : ChernWeightRing R :=
  kempfLaksovDet (lam.colLen 0) (fun i ↦ lam.rowLen i.1)

lemma grassmannianEnrichedSchubertGr_def (lam : YoungDiagram) :
    (grassmannianEnrichedSchubertGr lam : ChernWeightRing R) =
      kempfLaksovDet (lam.colLen 0) (fun i ↦ lam.rowLen i.1) := by
  rfl

/-- The Grassmannian enriched Schubert polynomial $\mathbf{S}_{w_\lambda}(c; x; y) \in
\Lambda_R[x; y]$ associated directly to a `YoungDiagram` $\lambda$. -/
noncomputable def grassmannianEnrichedSchubert (lam : YoungDiagram) : EnrichedSchubertRing R :=
  MvPolynomial.C (grassmannianEnrichedSchubertGr lam)

lemma grassmannianEnrichedSchubert_def (lam : YoungDiagram) :
    (grassmannianEnrichedSchubert lam : EnrichedSchubertRing R) =
      MvPolynomial.C (grassmannianEnrichedSchubertGr lam) := by
  rfl

private lemma kempfLaksovDet_youngDiagram_add (lam : YoungDiagram) (s k : ℕ)
    (hs : ∀ r : ℕ, s ≤ r → lam.rowLen r = 0) :
    (kempfLaksovDet (s + k) (fun i ↦ lam.rowLen i.1) : ChernWeightRing R) =
      kempfLaksovDet s (fun i ↦ lam.rowLen i.1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsnoc : (fun i : Fin (s + k + 1) ↦ lam.rowLen i.1) =
        Fin.snoc (fun i : Fin (s + k) ↦ lam.rowLen i.1) 0 := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hs (s + k) (by omega)]
      · simp
    rw [Nat.add_succ, hsnoc, kempfLaksovDet_snoc_zero, ih]

/-- For any bound $s \in \mathbb{N}$ such that $\lambda$ has at most $s$ non-empty rows,
`grassmannianEnrichedSchubert lam` equals the $s \times s$ Kempf–Laksov determinant. -/
theorem grassmannianEnrichedSchubert_eq_kempfLaksovDet (lam : YoungDiagram) (s : ℕ)
    (hs : ∀ r : ℕ, s ≤ r → lam.rowLen r = 0) :
    (grassmannianEnrichedSchubert lam : EnrichedSchubertRing R) =
      MvPolynomial.C (kempfLaksovDet s (fun i ↦ lam.rowLen i.1)) := by
  unfold grassmannianEnrichedSchubert grassmannianEnrichedSchubertGr; congr 1
  have hcol : ∀ r : ℕ, lam.colLen 0 ≤ r → lam.rowLen r = 0 := fun r hr ↦ by
    by_contra hne
    exact not_lt.mpr hr (YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)))
  rcases le_total (lam.colLen 0) s with hle | hle
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (kempfLaksovDet_youngDiagram_add lam (lam.colLen 0) k hcol).symm
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk]; exact kempfLaksovDet_youngDiagram_add lam s k hs

@[simp] theorem grassmannianEnrichedSchubert_bot :
    (grassmannianEnrichedSchubert ⊥ : EnrichedSchubertRing R) = 1 := by
  have hs : ∀ r : ℕ, 0 ≤ r → (⊥ : YoungDiagram).rowLen r = 0 := fun r _ ↦
    Nat.eq_zero_of_not_pos (mt YoungDiagram.mem_iff_lt_rowLen.mpr (YoungDiagram.notMem_bot _))
  rw [grassmannianEnrichedSchubert_eq_kempfLaksovDet (R := R) ⊥ 0 hs, kempfLaksovDet_zero, map_one]

/-- The single-box Young diagram $(1)$. -/
def singleBoxDiagram : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

@[simp] theorem grassmannianEnrichedSchubert_singleBox :
    (grassmannianEnrichedSchubert singleBoxDiagram : EnrichedSchubertRing R) = cVarFl 1 := by
  have hs : ∀ r : ℕ, 1 ≤ r → singleBoxDiagram.rowLen r = 0 := fun r hr ↦ by
    by_contra hne
    have hmem : (r, 0) ∈ singleBoxDiagram :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    rw [singleBoxDiagram, YoungDiagram.mem_ofRowLens] at hmem
    have hlt : r < ([1] : List ℕ).length := hmem.1
    simp only [List.length_singleton] at hlt; omega
  have hrow0 : singleBoxDiagram.rowLen 0 = 1 := by
    simpa [singleBoxDiagram] using YoungDiagram.rowLen_ofRowLens (w := [1]) ⟨0, by decide⟩
      (hw := by decide)
  rw [grassmannianEnrichedSchubert_eq_kempfLaksovDet (R := R) singleBoxDiagram 1 hs,
    kempfLaksovDet_one, cVarFl_def]
  congr 1
  simpa [hrow0] using twistedChernEntry_zero_natCast (R := R) 1

end KempfLaksovFormula

section ChernSpecializationAndSimpleSchubert

variable {R : Type*} [CommRing R]

/-- Degree-$d$ piece $c_d^{(m)} \in R[y][x]$ of $c^{(m)} = \prod_{i=-m+1}^0 \frac{1+y_i}{1-x_i}$. -/
noncomputable def chernTruncPiece (m d : ℕ) : MvPolynomial ℤ (BaseWeightRing R) :=
  ∑ p ∈ Finset.range (d + 1),
    MvPolynomial.C (elemSymmFin m (fun j : Fin m ↦ yVar (1 - (m : ℤ) + (j.1 : ℤ))) p) *
      completeSymmFin m
        (fun j : Fin m ↦ (MvPolynomial.X (1 - (m : ℤ) + (j.1 : ℤ)) :
          MvPolynomial ℤ (BaseWeightRing R))) (d - p)

lemma chernTruncPiece_def (m d : ℕ) :
    (chernTruncPiece m d : MvPolynomial ℤ (BaseWeightRing R)) =
      ∑ p ∈ Finset.range (d + 1),
        MvPolynomial.C (elemSymmFin m (fun j : Fin m ↦ yVar (1 - (m : ℤ) + (j.1 : ℤ))) p) *
          completeSymmFin m
            (fun j : Fin m ↦ (MvPolynomial.X (1 - (m : ℤ) + (j.1 : ℤ)) :
              MvPolynomial ℤ (BaseWeightRing R))) (d - p) := by
  rfl

@[simp] lemma chernTruncPiece_zero_right (m : ℕ) :
    (chernTruncPiece m 0 : MvPolynomial ℤ (BaseWeightRing R)) = 1 := by simp [chernTruncPiece]

theorem chernTruncPiece_one (m : ℕ) :
    (chernTruncPiece m 1 : MvPolynomial ℤ (BaseWeightRing R)) =
      ∑ i ∈ Finset.Icc (1 - (m : ℤ)) 0, (MvPolynomial.X i + MvPolynomial.C (yVar i)) := by
  unfold chernTruncPiece; rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, elemSymmFin_zero_right, map_one, one_mul, Nat.sub_self,
    completeSymmFin_zero_right, mul_one, completeSymmFin_one, elemSymmFin_one, map_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ 1 - (m : ℤ) + (j.1 : ℤ))
    (fun j _ ↦ by rw [Finset.mem_Icc]; omega) (fun _ _ _ _ h ↦ by ext; omega)
    (fun i hi ↦ ⟨⟨(i - (1 - (m : ℤ))).toNat, by rw [Finset.mem_Icc] at hi; omega⟩,
      Finset.mem_univ _, by rw [Finset.mem_Icc] at hi; dsimp; omega⟩)
    (fun _ _ ↦ rfl)

/-- The $R[y]$-algebra homomorphism $\Lambda_R[x; y] \to R[y][x]$ specializing
$c \mapsto c^{(m)} = \prod_{i=-m+1}^0 \frac{1 + y_i}{1 - x_i}$ and fixing all $x_i, y_i$. -/
noncomputable def evalChernTrunc (m : ℕ) :
    EnrichedSchubertRing R →ₐ[BaseWeightRing R] MvPolynomial ℤ (BaseWeightRing R) where
  toRingHom := MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom MvPolynomial.C (fun n ↦ chernTruncPiece m (n + 1))) MvPolynomial.X
  commutes' p := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C (MvPolynomial.C p)) = MvPolynomial.C p; simp

@[simp] lemma evalChernTrunc_xVar (m : ℕ) (i : ℤ) :
    evalChernTrunc m (xVar i : EnrichedSchubertRing R) = MvPolynomial.X i :=
  MvPolynomial.eval₂Hom_X' _ _ i

@[simp] lemma evalChernTrunc_yVarFl (m : ℕ) (i : ℤ) :
    evalChernTrunc m (yVarFl i : EnrichedSchubertRing R) = MvPolynomial.C (yVar i) := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.C (MvPolynomial.C (yVar i))) = _; simp

@[simp] lemma evalChernTrunc_cVarFl (m d : ℕ) :
    evalChernTrunc m (cVarFl d : EnrichedSchubertRing R) = chernTruncPiece m d := by
  rcases d with _ | d <;> · change MvPolynomial.eval₂ _ _ (MvPolynomial.C (cVar _)) = _; simp

/-- The enriched Schubert polynomial $\mathbf{S}_{s_k}(c; x; y) \in \Lambda_R[x; y]$ of a simple
reflection $s_k$ ($k \in \mathbb{Z}$). -/
noncomputable def simpleEnrichedSchubert (k : ℤ) : EnrichedSchubertRing R :=
  if 0 ≤ k then cVarFl 1 + ∑ i ∈ Finset.Icc 1 k, (xVar i + yVarFl i)
  else cVarFl 1 - ∑ i ∈ Finset.Icc (k + 1) 0, (xVar i + yVarFl i)

@[simp] lemma simpleEnrichedSchubert_zero :
    (simpleEnrichedSchubert 0 : EnrichedSchubertRing R) = cVarFl 1 := by
  simp [simpleEnrichedSchubert]

lemma simpleEnrichedSchubert_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    (simpleEnrichedSchubert k : EnrichedSchubertRing R) =
      cVarFl 1 + ∑ i ∈ Finset.Icc 1 k, (xVar i + yVarFl i) := by simp [simpleEnrichedSchubert, hk]

lemma simpleEnrichedSchubert_of_neg {k : ℤ} (hk : k < 0) :
    (simpleEnrichedSchubert k : EnrichedSchubertRing R) =
      cVarFl 1 - ∑ i ∈ Finset.Icc (k + 1) 0, (xVar i + yVarFl i) := by
  simp [simpleEnrichedSchubert, not_le.mpr hk]

/-- Divided difference recursion on simple reflections: for $k \neq 0$,
$\partial_k^x(\mathbf{S}_{s_k}) = 1$. -/
theorem divDiffX_simpleEnrichedSchubert_of_ne_zero {k : ℤ} (hk0 : k ≠ 0) :
    divDiffX k (simpleEnrichedSchubert k : EnrichedSchubertRing R) = 1 := by
  by_cases hk : 0 ≤ k
  · rw [simpleEnrichedSchubert_of_nonneg hk, map_add, divDiffX_cVarFl, zero_add, map_sum,
      Finset.sum_eq_single k]
    · simp
    · intro i hi hik; rw [Finset.mem_Icc] at hi
      rw [map_add, divDiffX_xVar_of_ne k i hik (by omega), divDiffX_yVarFl, add_zero]
    · intro hkmem; rw [Finset.mem_Icc] at hkmem; omega
  · rw [simpleEnrichedSchubert_of_neg (not_le.mp hk), map_sub, divDiffX_cVarFl, zero_sub, map_sum,
      Finset.sum_eq_single (k + 1)]
    · simp
    · intro i hi hik1; rw [Finset.mem_Icc] at hi
      rw [map_add, divDiffX_xVar_of_ne k i (by omega) hik1, divDiffX_yVarFl, add_zero]
    · intro hk1mem; rw [Finset.mem_Icc] at hk1mem; omega

/-- Under $c \mapsto c^{(m)}$ ($k \ge 0$), $\mathbf{S}_{s_k}(c^{(m)}; x; y) =
\sum_{i=-m+1}^k (x_i + y_i)$. -/
theorem evalChernTrunc_simpleEnrichedSchubert_of_nonneg {k : ℤ} (hk : 0 ≤ k) (m : ℕ) :
    evalChernTrunc m (simpleEnrichedSchubert k : EnrichedSchubertRing R) =
      ∑ i ∈ Finset.Icc (1 - (m : ℤ)) k, (MvPolynomial.X i + MvPolynomial.C (yVar i)) := by
  rw [simpleEnrichedSchubert_of_nonneg hk, map_add, evalChernTrunc_cVarFl, chernTruncPiece_one,
    map_sum]
  simp only [map_add, evalChernTrunc_xVar, evalChernTrunc_yVarFl]
  have hdisj : Disjoint (Finset.Icc (1 - (m : ℤ)) 0) (Finset.Icc 1 k) := by
    rw [Finset.disjoint_left]; intro i h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc (1 - (m : ℤ)) 0 ∪ Finset.Icc 1 k = Finset.Icc (1 - (m : ℤ)) k := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [← Finset.sum_union hdisj, hunion]

end ChernSpecializationAndSimpleSchubert

section DualityAndTranslationAutomorphisms

variable {R : Type*} [CommRing R]

/-- Degree-$d$ piece $\omega(c)_d \in \Lambda_R[x; y]$ of the formal inverse Chern series
$\omega(c) = 1 / (1 - c_1 + c_2 - c_3 + \cdots)$. -/
noncomputable def omegaChernPiece : ℕ → EnrichedSchubertRing R
  | 0 => 1
  | d + 1 =>
    ∑ i ∈ (Finset.range (d + 1)).attach,
      (-1 : EnrichedSchubertRing R) ^ (d - i.1) * cVarFl (d + 1 - i.1) *
        have : i.1 < d + 1 := Finset.mem_range.mp i.2
        omegaChernPiece i.1

@[simp] lemma omegaChernPiece_zero : (omegaChernPiece 0 : EnrichedSchubertRing R) = 1 := by
  unfold omegaChernPiece; rfl

lemma omegaChernPiece_succ (d : ℕ) :
    (omegaChernPiece (d + 1) : EnrichedSchubertRing R) =
      ∑ i ∈ Finset.range (d + 1),
        (-1 : EnrichedSchubertRing R) ^ (d - i) * cVarFl (d + 1 - i) * omegaChernPiece i := by
  conv_lhs => unfold omegaChernPiece
  exact Finset.sum_attach (Finset.range (d + 1))
    (fun i ↦ (-1 : EnrichedSchubertRing R) ^ (d - i) * cVarFl (d + 1 - i) * omegaChernPiece i)

@[simp] lemma omegaChernPiece_one : (omegaChernPiece 1 : EnrichedSchubertRing R) = cVarFl 1 := by
  rw [omegaChernPiece_succ]; simp

/-- Formal inverse identity $\sum_{p=0}^d (-1)^p c_p \omega(c)_{d-p} = \delta_{d,0}$. -/
theorem sum_neg_one_pow_cVarFl_mul_omegaChernPiece (d : ℕ) :
    (∑ p ∈ Finset.range (d + 1),
      (-1 : EnrichedSchubertRing R) ^ p * cVarFl p * omegaChernPiece (d - p)) =
      if d = 0 then 1 else 0 := by
  rcases d with _ | d
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]; rw [Finset.sum_range_succ']
    simp only [pow_zero, cVarFl_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    rw [← Finset.sum_range_reflect
      (fun p ↦
        (-1 : EnrichedSchubertRing R) ^ (p + 1) * cVarFl (p + 1) * omegaChernPiece (d - p))
      (d + 1)]
    have hsum : (∑ i ∈ Finset.range (d + 1), (-1 : EnrichedSchubertRing R) ^ (d + 1 - 1 - i + 1) *
          cVarFl (d + 1 - 1 - i + 1) * omegaChernPiece (d - (d + 1 - 1 - i))) =
        -(omegaChernPiece (d + 1) : EnrichedSchubertRing R) := by
      rw [omegaChernPiece_succ, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : d + 1 - 1 - i + 1 = d - i + 1 := by omega
      have h2 : d - i + 1 = d + 1 - i := by omega
      have h3 : d - (d + 1 - 1 - i) = i := by omega
      rw [h1, pow_succ, h2, h3]; ring
    rw [hsum, neg_add_cancel]

private noncomputable def liftEnrichedAlgHom (fy : ℤ → EnrichedSchubertRing R)
    (fc : ℕ → EnrichedSchubertRing R) (fx : ℤ → EnrichedSchubertRing R) :
    EnrichedSchubertRing R →ₐ[R] EnrichedSchubertRing R where
  toRingHom := MvPolynomial.eval₂Hom
    (MvPolynomial.eval₂Hom
      (MvPolynomial.eval₂Hom (algebraMap R (EnrichedSchubertRing R)) fy) fc) fx
  commutes' r := by
    change MvPolynomial.eval₂ _ _ (MvPolynomial.C (MvPolynomial.C (MvPolynomial.C r))) =
      algebraMap R (EnrichedSchubertRing R) r
    simp

private lemma liftEnrichedAlgHom_xVar (fy : ℤ → EnrichedSchubertRing R)
    (fc : ℕ → EnrichedSchubertRing R) (fx : ℤ → EnrichedSchubertRing R) (i : ℤ) :
    liftEnrichedAlgHom fy fc fx (xVar i) = fx i := MvPolynomial.eval₂Hom_X' _ _ i

private lemma liftEnrichedAlgHom_yVarFl (fy : ℤ → EnrichedSchubertRing R)
    (fc : ℕ → EnrichedSchubertRing R) (fx : ℤ → EnrichedSchubertRing R) (i : ℤ) :
    liftEnrichedAlgHom fy fc fx (yVarFl i) = fy i := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.C (MvPolynomial.C (MvPolynomial.X i))) = fy i
  simp

private lemma liftEnrichedAlgHom_cVarFl_succ (fy : ℤ → EnrichedSchubertRing R)
    (fc : ℕ → EnrichedSchubertRing R) (fx : ℤ → EnrichedSchubertRing R) (n : ℕ) :
    liftEnrichedAlgHom fy fc fx (cVarFl (n + 1)) = fc n := by
  change MvPolynomial.eval₂ _ _ (MvPolynomial.C (MvPolynomial.X n)) = fc n
  simp

private lemma enriched_algHom_ext {φ ψ : EnrichedSchubertRing R →ₐ[R] EnrichedSchubertRing R}
    (hx : ∀ i : ℤ, φ (xVar i) = ψ (xVar i)) (hy : ∀ i : ℤ, φ (yVarFl i) = ψ (yVarFl i))
    (hc : ∀ n : ℕ, φ (cVarFl (n + 1)) = ψ (cVarFl (n + 1))) : φ = ψ := by
  apply AlgHom.toRingHom_injective
  refine MvPolynomial.ringHom_ext (fun f ↦ ?_) hx
  change (φ.toRingHom.comp MvPolynomial.C) f = (ψ.toRingHom.comp MvPolynomial.C) f
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun p ↦ ?_) hc) f
  change ((φ.toRingHom.comp MvPolynomial.C).comp MvPolynomial.C) p =
    ((ψ.toRingHom.comp MvPolynomial.C).comp MvPolynomial.C) p
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun r ↦ ?_) hy) p
  exact (φ.commutes r).trans (ψ.commutes r).symm

private noncomputable def omegaEndHom :
    EnrichedSchubertRing R →ₐ[R] EnrichedSchubertRing R :=
  liftEnrichedAlgHom (fun i ↦ -(yVarFl (1 - i) : EnrichedSchubertRing R))
    (fun n ↦ omegaChernPiece (n + 1)) (fun i ↦ -(xVar (1 - i) : EnrichedSchubertRing R))

private lemma omegaEndHom_cVarFl (d : ℕ) :
    (omegaEndHom (R := R)) (cVarFl d) = omegaChernPiece d := by
  rcases d with _ | d
  · simp
  · exact liftEnrichedAlgHom_cVarFl_succ _ _ _ d

private lemma omegaEndHom_omegaChernPiece (d : ℕ) :
    (omegaEndHom (R := R)) (omegaChernPiece d) = cVarFl d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | d
    · simp
    · have hconv := congrArg (omegaEndHom (R := R))
        (sum_neg_one_pow_cVarFl_mul_omegaChernPiece (R := R) (d + 1))
      simp only [Nat.succ_ne_zero, ↓reduceIte, map_zero, map_sum, map_mul, map_pow, map_neg,
        map_one, omegaEndHom_cVarFl] at hconv
      rw [Finset.sum_range_succ'] at hconv
      simp only [pow_zero, omegaChernPiece_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
        at hconv
      have htail : (∑ k ∈ Finset.range (d + 1),
            (-1 : EnrichedSchubertRing R) ^ (k + 1) * omegaChernPiece (k + 1) *
              (omegaEndHom (R := R)) (omegaChernPiece (d - k))) =
          ∑ k ∈ Finset.range (d + 1),
            (-1 : EnrichedSchubertRing R) ^ (k + 1) * omegaChernPiece (k + 1) * cVarFl (d - k) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have := Finset.mem_range.mp hk; rw [ih (d - k) (by omega)]
      rw [htail] at hconv
      have hrefl : (∑ k ∈ Finset.range (d + 1),
            (-1 : EnrichedSchubertRing R) ^ (k + 1) * omegaChernPiece (k + 1) * cVarFl (d - k)) =
          -(cVarFl (d + 1) : EnrichedSchubertRing R) := by
        have h2 := sum_neg_one_pow_cVarFl_mul_omegaChernPiece (R := R) (d + 1)
        simp only [Nat.succ_ne_zero, ↓reduceIte] at h2; rw [Finset.sum_range_succ] at h2
        simp only [Nat.sub_self, omegaChernPiece_zero, mul_one] at h2
        rw [← Finset.sum_range_reflect
          (fun p ↦ (-1 : EnrichedSchubertRing R) ^ p * cVarFl p * omegaChernPiece (d + 1 - p))
          (d + 1)] at h2
        have hsign1 : ((-1 : EnrichedSchubertRing R) ^ (d + 1)) * (-1) ^ (d + 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        have h3 : (∑ k ∈ Finset.range (d + 1),
              (-1 : EnrichedSchubertRing R) ^ (d + 1 - 1 - k) * cVarFl (d + 1 - 1 - k) *
                omegaChernPiece (d + 1 - (d + 1 - 1 - k))) =
            (-1 : EnrichedSchubertRing R) ^ (d + 1) *
              ∑ k ∈ Finset.range (d + 1),
                (-1 : EnrichedSchubertRing R) ^ (k + 1) * omegaChernPiece (k + 1) *
                  cVarFl (d - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have ha : d + 1 - 1 - k = d - k := by omega
          have hb : d + 1 - (d - k) = k + 1 := by omega
          have hsign : (-1 : EnrichedSchubertRing R) ^ (d + 1) *
              (-1 : EnrichedSchubertRing R) ^ (k + 1) =
              (-1 : EnrichedSchubertRing R) ^ (d - k) := by
            have heq : (-1 : EnrichedSchubertRing R) ^ (d - k) =
                (-1 : EnrichedSchubertRing R) ^ (d - k) *
                  ((-1 : EnrichedSchubertRing R) ^ (k + 1) *
                    (-1 : EnrichedSchubertRing R) ^ (k + 1)) := by
              rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
            have hsum_exp : d - k + (k + 1) = d + 1 := by omega
            rw [heq, ← hsum_exp, pow_add]; ring
          rw [ha, hb, ← hsign]; ring
        rw [h3] at h2
        have hmul := congrArg ((-1 : EnrichedSchubertRing R) ^ (d + 1) * ·) h2
        rw [mul_add, ← mul_assoc, ← mul_assoc, hsign1, one_mul, one_mul, mul_zero] at hmul
        exact eq_neg_of_add_eq_zero_left hmul
      rw [hrefl, add_comm] at hconv
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hconv)

/-- The duality involution $\omega : \Lambda_R[x; y] \simeq_{\mathrm{Alg}} \Lambda_R[x; y]$ sending
$c_d \mapsto \omega(c)_d$, $x_i \mapsto -x_{1-i}$, and $y_i \mapsto -y_{1-i}$. -/
noncomputable def omegaAlgEquiv : EnrichedSchubertRing R ≃ₐ[R] EnrichedSchubertRing R :=
  have hcomp : (omegaEndHom (R := R)).comp (omegaEndHom (R := R)) = AlgHom.id R _ :=
    enriched_algHom_ext
      (fun i ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, omegaEndHom, liftEnrichedAlgHom_xVar, map_neg,
          liftEnrichedAlgHom_xVar, neg_neg]
        congr 1; omega)
      (fun i ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply, omegaEndHom, liftEnrichedAlgHom_yVarFl, map_neg,
          liftEnrichedAlgHom_yVarFl, neg_neg]
        congr 1; omega)
      (fun n ↦ by simp [AlgHom.comp_apply, omegaEndHom_cVarFl, omegaEndHom_omegaChernPiece])
  AlgEquiv.ofAlgHom (omegaEndHom (R := R)) (omegaEndHom (R := R)) hcomp hcomp

@[simp, grind =] lemma omegaAlgEquiv_xVar (i : ℤ) :
    omegaAlgEquiv (xVar i : EnrichedSchubertRing R) = -(xVar (1 - i) : EnrichedSchubertRing R) :=
  liftEnrichedAlgHom_xVar _ _ _ i

@[simp, grind =] lemma omegaAlgEquiv_yVarFl (i : ℤ) :
    omegaAlgEquiv (yVarFl i : EnrichedSchubertRing R) =
      -(yVarFl (1 - i) : EnrichedSchubertRing R) :=
  liftEnrichedAlgHom_yVarFl _ _ _ i

@[simp, grind =] lemma omegaAlgEquiv_cVarFl (d : ℕ) :
    omegaAlgEquiv (cVarFl d : EnrichedSchubertRing R) = omegaChernPiece d :=
  omegaEndHom_cVarFl d

@[simp] lemma omegaAlgEquiv_omegaAlgEquiv (P : EnrichedSchubertRing R) :
    omegaAlgEquiv (omegaAlgEquiv P) = P := omegaAlgEquiv.left_inv P

/-- The duality involution $\omega$ sends $\mathbf{S}_{s_k}$ to $\mathbf{S}_{s_{-k}}$. -/
@[simp] theorem omegaAlgEquiv_simpleEnrichedSchubert (k : ℤ) :
    omegaAlgEquiv (simpleEnrichedSchubert k : EnrichedSchubertRing R) =
      simpleEnrichedSchubert (-k) := by
  have hsum : ∀ a b : ℤ,
      (∑ i ∈ Finset.Icc a b,
        (-(xVar (1 - i) : EnrichedSchubertRing R) + -(yVarFl (1 - i) : EnrichedSchubertRing R))) =
        -∑ j ∈ Finset.Icc (1 - b) (1 - a),
          ((xVar j : EnrichedSchubertRing R) + yVarFl j) := fun a b ↦ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_bij (fun i _ ↦ 1 - i)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨1 - j, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩) (fun _ _ ↦ by ring)
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [simpleEnrichedSchubert_of_neg hk, simpleEnrichedSchubert_of_nonneg (by omega), map_sub,
      omegaAlgEquiv_cVarFl, omegaChernPiece_one, map_sum]
    simp only [map_add, omegaAlgEquiv_xVar, omegaAlgEquiv_yVarFl]; rw [hsum (k + 1) 0]
    have hab : 1 - (0 : ℤ) = 1 ∧ 1 - (k + 1) = -k := ⟨by omega, by omega⟩
    rw [hab.1, hab.2, sub_neg_eq_add]
  · simp
  · rw [simpleEnrichedSchubert_of_nonneg hk.le, simpleEnrichedSchubert_of_neg (by omega), map_add,
      omegaAlgEquiv_cVarFl, omegaChernPiece_one, map_sum]
    simp only [map_add, omegaAlgEquiv_xVar, omegaAlgEquiv_yVarFl]; rw [hsum 1 k]
    have hab : 1 - k = -k + 1 ∧ (1 - (1 : ℤ)) = 0 := ⟨by omega, by omega⟩
    rw [hab.1, hab.2, sub_eq_add_neg]

/-- Degree-$d$ piece $\gamma(c)_d$ of $c \cdot \frac{1 + y_1}{1 - x_1}$ in $\Lambda_R[x; y]$. -/
noncomputable def gammaChernPiece : ℕ → EnrichedSchubertRing R
  | 0 => 1
  | d + 1 =>
    (∑ p ∈ Finset.range (d + 2), cVarFl p * (xVar 1 : EnrichedSchubertRing R) ^ (d + 1 - p)) +
      yVarFl 1 * ∑ p ∈ Finset.range (d + 1), cVarFl p * (xVar 1 : EnrichedSchubertRing R) ^ (d - p)

@[simp] lemma gammaChernPiece_zero : (gammaChernPiece 0 : EnrichedSchubertRing R) = 1 := by rfl

lemma gammaChernPiece_succ (d : ℕ) :
    (gammaChernPiece (d + 1) : EnrichedSchubertRing R) =
      (∑ p ∈ Finset.range (d + 2), cVarFl p * (xVar 1 : EnrichedSchubertRing R) ^ (d + 1 - p)) +
        yVarFl 1 *
          ∑ p ∈ Finset.range (d + 1), cVarFl p * (xVar 1 : EnrichedSchubertRing R) ^ (d - p) := by
  rfl

/-- Degree-$d$ piece $\gamma^{-1}(c)_d$ of $c \cdot \frac{1 - x_0}{1 + y_0}$ in
$\Lambda_R[x; y]$. -/
noncomputable def gammaInvChernPiece : ℕ → EnrichedSchubertRing R
  | 0 => 1
  | d + 1 =>
    (∑ p ∈ Finset.range (d + 2),
      cVarFl p * (-(yVarFl 0 : EnrichedSchubertRing R)) ^ (d + 1 - p)) -
      xVar 0 * ∑ p ∈ Finset.range (d + 1),
        cVarFl p * (-(yVarFl 0 : EnrichedSchubertRing R)) ^ (d - p)

@[simp] lemma gammaInvChernPiece_zero :
    (gammaInvChernPiece 0 : EnrichedSchubertRing R) = 1 := by rfl

lemma gammaInvChernPiece_succ (d : ℕ) :
    (gammaInvChernPiece (d + 1) : EnrichedSchubertRing R) =
      (∑ p ∈ Finset.range (d + 2),
        cVarFl p * (-(yVarFl 0 : EnrichedSchubertRing R)) ^ (d + 1 - p)) -
        xVar 0 * ∑ p ∈ Finset.range (d + 1),
          cVarFl p * (-(yVarFl 0 : EnrichedSchubertRing R)) ^ (d - p) := by
  rfl

private lemma sum_cVarFl_mul_pow_succ (u : EnrichedSchubertRing R) (n : ℕ) :
    (∑ p ∈ Finset.range (n + 2), cVarFl p * u ^ (n + 1 - p)) =
      (∑ p ∈ Finset.range (n + 1), cVarFl p * u ^ (n - p)) * u + cVarFl (n + 1) := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.sum_mul]
  refine congrArg (· + cVarFl (n + 1)) (Finset.sum_congr rfl fun p hp ↦ ?_)
  have := Finset.mem_range.mp hp
  have hsub : n + 1 - p = n - p + 1 := by omega
  rw [hsub, pow_succ, mul_assoc]

lemma gammaChernPiece_rec (d : ℕ) :
    (gammaChernPiece (d + 1) : EnrichedSchubertRing R) - xVar 1 * gammaChernPiece d =
      cVarFl (d + 1) + yVarFl 1 * cVarFl d := by
  rcases d with _ | d
  · simp only [gammaChernPiece, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_zero, pow_one, cVarFl_zero, one_mul, Nat.sub_self, pow_zero, mul_one]; ring
  · simp only [gammaChernPiece, sum_cVarFl_mul_pow_succ (xVar 1 : EnrichedSchubertRing R) (d + 1),
      sum_cVarFl_mul_pow_succ (xVar 1 : EnrichedSchubertRing R) d]; ring

lemma gammaInvChernPiece_rec (d : ℕ) :
    (gammaInvChernPiece (d + 1) : EnrichedSchubertRing R) + yVarFl 0 * gammaInvChernPiece d =
      cVarFl (d + 1) - xVar 0 * cVarFl d := by
  rcases d with _ | d
  · simp only [gammaInvChernPiece, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.sub_zero, pow_one, cVarFl_zero, one_mul, Nat.sub_self, pow_zero, mul_one]; ring
  · simp only [gammaInvChernPiece,
      sum_cVarFl_mul_pow_succ (-(yVarFl 0 : EnrichedSchubertRing R)) (d + 1),
      sum_cVarFl_mul_pow_succ (-(yVarFl 0 : EnrichedSchubertRing R)) d]; ring

private noncomputable def gammaEndHom :
    EnrichedSchubertRing R →ₐ[R] EnrichedSchubertRing R :=
  liftEnrichedAlgHom (fun i ↦ yVarFl (i + 1)) (fun n ↦ gammaChernPiece (n + 1))
    (fun i ↦ xVar (i + 1))

private noncomputable def gammaInvEndHom :
    EnrichedSchubertRing R →ₐ[R] EnrichedSchubertRing R :=
  liftEnrichedAlgHom (fun i ↦ yVarFl (i - 1)) (fun n ↦ gammaInvChernPiece (n + 1))
    (fun i ↦ xVar (i - 1))

private lemma gammaEndHom_xVar (i : ℤ) : (gammaEndHom (R := R)) (xVar i) = xVar (i + 1) :=
  liftEnrichedAlgHom_xVar _ _ _ i

private lemma gammaEndHom_yVarFl (i : ℤ) : (gammaEndHom (R := R)) (yVarFl i) = yVarFl (i + 1) :=
  liftEnrichedAlgHom_yVarFl _ _ _ i

private lemma gammaEndHom_cVarFl (d : ℕ) :
    (gammaEndHom (R := R)) (cVarFl d) = gammaChernPiece d := by
  rcases d with _ | d
  · simp [gammaChernPiece]
  · exact liftEnrichedAlgHom_cVarFl_succ _ _ _ d

private lemma gammaInvEndHom_xVar (i : ℤ) : (gammaInvEndHom (R := R)) (xVar i) = xVar (i - 1) :=
  liftEnrichedAlgHom_xVar _ _ _ i

private lemma gammaInvEndHom_yVarFl (i : ℤ) :
    (gammaInvEndHom (R := R)) (yVarFl i) = yVarFl (i - 1) :=
  liftEnrichedAlgHom_yVarFl _ _ _ i

private lemma gammaInvEndHom_cVarFl (d : ℕ) :
    (gammaInvEndHom (R := R)) (cVarFl d) = gammaInvChernPiece d := by
  rcases d with _ | d
  · simp [gammaInvChernPiece]
  · exact liftEnrichedAlgHom_cVarFl_succ _ _ _ d

private lemma gammaInvEndHom_gammaChernPiece (d : ℕ) :
    (gammaInvEndHom (R := R)) (gammaChernPiece d) = cVarFl d := by
  induction d with
  | zero => simp [gammaChernPiece]
  | succ d ih =>
    have h := congrArg (gammaInvEndHom (R := R)) (gammaChernPiece_rec (R := R) d)
    rw [map_sub, map_add, map_mul, map_mul, gammaInvEndHom_xVar, gammaInvEndHom_yVarFl,
      gammaInvEndHom_cVarFl, gammaInvEndHom_cVarFl, ih, sub_self] at h
    calc (gammaInvEndHom (R := R)) (gammaChernPiece (d + 1))
        = ((gammaInvEndHom (R := R)) (gammaChernPiece (d + 1)) - xVar 0 * cVarFl d) +
            xVar 0 * cVarFl d := by ring
      _ = (gammaInvChernPiece (d + 1) + yVarFl 0 * gammaInvChernPiece d) +
            xVar 0 * cVarFl d := by rw [h]
      _ = cVarFl (d + 1) := by rw [gammaInvChernPiece_rec]; ring

private lemma gammaEndHom_gammaInvChernPiece (d : ℕ) :
    (gammaEndHom (R := R)) (gammaInvChernPiece d) = cVarFl d := by
  induction d with
  | zero => simp [gammaInvChernPiece]
  | succ d ih =>
    have h := congrArg (gammaEndHom (R := R)) (gammaInvChernPiece_rec (R := R) d)
    rw [map_add, map_sub, map_mul, map_mul, gammaEndHom_yVarFl, gammaEndHom_xVar,
      gammaEndHom_cVarFl, gammaEndHom_cVarFl, ih, zero_add] at h
    calc (gammaEndHom (R := R)) (gammaInvChernPiece (d + 1))
        = ((gammaEndHom (R := R)) (gammaInvChernPiece (d + 1)) + yVarFl 1 * cVarFl d) -
            yVarFl 1 * cVarFl d := by ring
      _ = (gammaChernPiece (d + 1) - xVar 1 * gammaChernPiece d) - yVarFl 1 * cVarFl d := by
            rw [h]
      _ = cVarFl (d + 1) := by rw [gammaChernPiece_rec]; ring

/-- The invertible translation automorphism $\gamma : \Lambda_R[x; y] \simeq_{\mathrm{Alg}}
\Lambda_R[x; y]$ sending $x_i \mapsto x_{i+1}$, $y_i \mapsto y_{i+1}$, and
$c \mapsto c \cdot \frac{1 + y_1}{1 - x_1}$. -/
noncomputable def gammaAlgEquiv : EnrichedSchubertRing R ≃ₐ[R] EnrichedSchubertRing R :=
  AlgEquiv.ofAlgHom (gammaEndHom (R := R)) (gammaInvEndHom (R := R))
    (enriched_algHom_ext
      (fun i ↦ by simp [gammaEndHom_xVar, gammaInvEndHom_xVar])
      (fun i ↦ by simp [gammaEndHom_yVarFl, gammaInvEndHom_yVarFl])
      (fun n ↦ by simp [gammaInvEndHom_cVarFl, gammaEndHom_gammaInvChernPiece]))
    (enriched_algHom_ext
      (fun i ↦ by simp [gammaEndHom_xVar, gammaInvEndHom_xVar])
      (fun i ↦ by simp [gammaEndHom_yVarFl, gammaInvEndHom_yVarFl])
      (fun n ↦ by simp [gammaEndHom_cVarFl, gammaInvEndHom_gammaChernPiece]))

@[simp, grind =] lemma gammaAlgEquiv_xVar (i : ℤ) :
    gammaAlgEquiv (xVar i : EnrichedSchubertRing R) = xVar (i + 1) := gammaEndHom_xVar i

@[simp, grind =] lemma gammaAlgEquiv_yVarFl (i : ℤ) :
    gammaAlgEquiv (yVarFl i : EnrichedSchubertRing R) = yVarFl (i + 1) := gammaEndHom_yVarFl i

@[simp, grind =] lemma gammaAlgEquiv_cVarFl (d : ℕ) :
    gammaAlgEquiv (cVarFl d : EnrichedSchubertRing R) = gammaChernPiece d :=
  gammaEndHom_cVarFl d

@[simp] lemma gammaChernPiece_one :
    gammaChernPiece (R := R) 1 = cVarFl 1 + (xVar 1 + yVarFl 1) := by
  simp only [gammaChernPiece, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, pow_one, cVarFl_zero, one_mul, Nat.sub_self, pow_zero, mul_one]; ring

lemma gammaAlgEquiv_cVarFl_one :
    gammaAlgEquiv (cVarFl 1 : EnrichedSchubertRing R) = cVarFl 1 + (xVar 1 + yVarFl 1) := by
  rw [gammaAlgEquiv_cVarFl, gammaChernPiece_one]

/-- Integer powers $\gamma^m : \Lambda_R[x; y] \simeq_{\mathrm{Alg}} \Lambda_R[x; y]$ ($m \in
\mathbb{Z}$) of the translation automorphism $\gamma$. -/
noncomputable def gammaPowAlgEquiv (m : ℤ) : EnrichedSchubertRing R ≃ₐ[R] EnrichedSchubertRing R :=
  gammaAlgEquiv ^ m

@[simp] lemma gammaPowAlgEquiv_zero :
    (gammaPowAlgEquiv 0 : EnrichedSchubertRing R ≃ₐ[R] EnrichedSchubertRing R) = AlgEquiv.refl :=
  zpow_zero _

@[simp] lemma gammaPowAlgEquiv_one :
    (gammaPowAlgEquiv 1 : EnrichedSchubertRing R ≃ₐ[R] EnrichedSchubertRing R) = gammaAlgEquiv :=
  zpow_one _

lemma gammaPowAlgEquiv_add (m n : ℤ) :
    (gammaPowAlgEquiv (m + n) : EnrichedSchubertRing R ≃ₐ[R] EnrichedSchubertRing R) =
      gammaPowAlgEquiv m * gammaPowAlgEquiv n := zpow_add _ m n

@[simp, grind =] theorem gammaPowAlgEquiv_xVar (m i : ℤ) :
    gammaPowAlgEquiv m (xVar i : EnrichedSchubertRing R) = xVar (i + m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hadd : (k : ℤ) + 1 = 1 + (k : ℤ) := by omega
    rw [hadd, gammaPowAlgEquiv_add, AlgEquiv.mul_apply, ih, gammaPowAlgEquiv_one,
      gammaAlgEquiv_xVar]
    congr 1; omega
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by omega
    rw [hsub, gammaPowAlgEquiv_add, AlgEquiv.mul_apply, ih]
    change (gammaInvEndHom (R := R)) (xVar (i + -(k : ℤ))) = _
    rw [gammaInvEndHom_xVar]; congr 1; omega

@[simp, grind =] theorem gammaPowAlgEquiv_yVarFl (m i : ℤ) :
    gammaPowAlgEquiv m (yVarFl i : EnrichedSchubertRing R) = yVarFl (i + m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hadd : (k : ℤ) + 1 = 1 + (k : ℤ) := by omega
    rw [hadd, gammaPowAlgEquiv_add, AlgEquiv.mul_apply, ih, gammaPowAlgEquiv_one,
      gammaAlgEquiv_yVarFl]
    congr 1; omega
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 = -1 + -(k : ℤ) := by omega
    rw [hsub, gammaPowAlgEquiv_add, AlgEquiv.mul_apply, ih]
    change (gammaInvEndHom (R := R)) (yVarFl (i + -(k : ℤ))) = _
    rw [gammaInvEndHom_yVarFl]; congr 1; omega

/-- The translation automorphism $\gamma$ sends $\mathbf{S}_{s_k}$ to $\mathbf{S}_{s_{k+1}}$. -/
@[simp] theorem gammaAlgEquiv_simpleEnrichedSchubert (k : ℤ) :
    gammaAlgEquiv (simpleEnrichedSchubert k : EnrichedSchubertRing R) =
      simpleEnrichedSchubert (k + 1) := by
  have hshift : ∀ a b : ℤ,
      (∑ i ∈ Finset.Icc a b, (xVar (i + 1) + yVarFl (i + 1) : EnrichedSchubertRing R)) =
        ∑ j ∈ Finset.Icc (a + 1) (b + 1), (xVar j + yVarFl j) := fun a b ↦
    Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩) (fun _ _ ↦ rfl)
  by_cases hk : 0 ≤ k
  · rw [simpleEnrichedSchubert_of_nonneg hk, simpleEnrichedSchubert_of_nonneg (by omega),
      map_add, gammaAlgEquiv_cVarFl_one, map_sum]
    simp only [map_add, gammaAlgEquiv_xVar, gammaAlgEquiv_yVarFl]; rw [hshift 1 k]
    have hunion : Finset.Icc 1 (k + 1) = insert (1 : ℤ) (Finset.Icc (1 + 1) (k + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hunion, Finset.sum_insert (by simp)]; ring
  · rw [simpleEnrichedSchubert_of_neg (not_le.mp hk), map_sub, gammaAlgEquiv_cVarFl_one, map_sum]
    simp only [map_add, gammaAlgEquiv_xVar, gammaAlgEquiv_yVarFl]; rw [hshift (k + 1) 0]
    by_cases hk1 : k = -1
    · subst hk1; simp
    · rw [simpleEnrichedSchubert_of_neg (by omega)]
      have hunion : Finset.Icc (k + 1 + 1) (0 + 1) =
          insert (1 : ℤ) (Finset.Icc (k + 1 + 1) 0) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp)]; ring

end DualityAndTranslationAutomorphisms

end PaperLib.Combinatorics.SchubertPolynomial

end
