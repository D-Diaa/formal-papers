module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight

/-!
# Iwasawa Torus Modular Characters, Mirabolic Shifts, and Non-Archimedean Haar Scaling

Root-theoretic coweight pairings, Borel modular characters $\delta_B$ and half-moduli
$\delta_B^{1/2}$, equal-rank $\mathrm{GL}_n \times \mathrm{GL}_n$ and mirabolic
$\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ Rankin-Selberg torus-quotient Jacobian cancellations,
uniqueness of the Jacquet-Piatetski-Shapiro-Shalika $s - 1/2$ exponent shift, and genuine
non-archimedean local-field Haar box volume scaling:
* **Borel half-sum coweight pairing and positive-root differences**:
  `Automorphic.IwasawaTorus.twoRhoPairing`, `Automorphic.IwasawaTorus.posRootDiffSum`, exact
  combinatorial identity `Automorphic.IwasawaTorus.posRootDiffSum_eq_twoRhoPairing`,
  $\mathbb{Z}$-linearity, vanishing on constant coweights and determinant-twist invariance under
  `TauCeti.DominantWeight.shift` and `TauCeti.DominantWeight.detShift`, and strict positivity on
  non-constant dominant coweights (`Automorphic.IwasawaTorus.twoRhoPairing_pos_of_antitone`);
* **Modular character $\delta_B$, half-modulus $\delta_B^{1/2}$, and equal-rank cancellation**:
  `Automorphic.IwasawaTorus.borelModulusReal`, `Automorphic.IwasawaTorus.borelHalfModulusReal`,
  `Automorphic.IwasawaTorus.coweightDetNorm`, square identity
  `Automorphic.IwasawaTorus.borelHalfModulusReal_sq`, and equal-rank
  $\mathrm{GL}_n \times \mathrm{GL}_n$ torus-quotient cancellation
  `Automorphic.IwasawaTorus.equalRank_torus_cancellation`;
* **Mirabolic $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ coweight shift and $s - 1/2$ cancellation**:
  `Automorphic.IwasawaTorus.mirabolicCoweight`, coweight shift formula
  `Automorphic.IwasawaTorus.twoRhoPairing_mirabolicCoweight`, half-determinant ratio
  `Automorphic.IwasawaTorus.borelHalfModulusReal_mirabolic_div`, mirabolic Jacobian cancellation
  `Automorphic.IwasawaTorus.mirabolic_torus_cancellation`, and sharpness witness
  `Automorphic.IwasawaTorus.mirabolic_torus_weight_ne_of_ne_half`;
* **Non-archimedean local-field Haar volume scaling and $p$-adic witnesses**:
  `Automorphic.IwasawaTorus.diagTorusMatrix`, `Automorphic.IwasawaTorus.PosRootIndex`,
  `Automorphic.IwasawaTorus.unipotentAdjointMatrix`, local-field Haar scaling laws
  `Automorphic.IwasawaTorus.addHaar_image_diagTorusMatrix` and
  `Automorphic.IwasawaTorus.addHaar_image_unipotentAdjointMatrix`, and explicit unconditional
  $\mathbb{Q}_2$ and $\mathbb{Q}_3$ witnesses.

## Main declarations

- `Automorphic.IwasawaTorus.twoRhoPairing`, `Automorphic.IwasawaTorus.posRootDiffSum`,
  `Automorphic.IwasawaTorus.posRootDiffSum_eq_twoRhoPairing`,
  `Automorphic.IwasawaTorus.twoRhoPairing_pos_of_antitone`
- `Automorphic.IwasawaTorus.borelModulusReal`, `Automorphic.IwasawaTorus.borelHalfModulusReal`,
  `Automorphic.IwasawaTorus.coweightDetNorm`, `Automorphic.IwasawaTorus.borelHalfModulusReal_sq`,
  `Automorphic.IwasawaTorus.equalRank_torus_cancellation`
- `Automorphic.IwasawaTorus.mirabolicCoweight`,
  `Automorphic.IwasawaTorus.twoRhoPairing_mirabolicCoweight`,
  `Automorphic.IwasawaTorus.borelHalfModulusReal_mirabolic_div`,
  `Automorphic.IwasawaTorus.mirabolic_torus_cancellation`
- `Automorphic.IwasawaTorus.diagTorusMatrix`, `Automorphic.IwasawaTorus.unipotentAdjointMatrix`,
  `Automorphic.IwasawaTorus.addHaar_image_diagTorusMatrix`,
  `Automorphic.IwasawaTorus.addHaar_image_unipotentAdjointMatrix`,
  `Automorphic.IwasawaTorus.padic_rankTwo_haar_witness`,
  `Automorphic.IwasawaTorus.padic_rankThree_mirabolic_haar_witness`
- `Automorphic.IwasawaTorus.mirabolic_torus_discrepancy`,
  `Automorphic.IwasawaTorus.mirabolic_torus_weight_ne_of_ne_half`
-/

@[expose] public section

open Finset MeasureTheory ValuativeRel
open scoped ENNReal NNRat

namespace Automorphic.IwasawaTorus

/-! ### 1. Borel half-sum coweight pairing and positive-root difference identity -/

/-- Pairing $\langle 2\rho, \lambda \rangle = \sum_{i=0}^{n-1} (n - 1 - 2i)\,\lambda_i$ of the
sum $2\rho$ of positive roots of $\mathrm{GL}_n$ with a diagonal coweight
$\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
def twoRhoPairing (n : ℕ) (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i

/-- Unfolding formula for `Automorphic.IwasawaTorus.twoRhoPairing`. -/
lemma twoRhoPairing_def (n : ℕ) (lam : Fin n → ℤ) :
    twoRhoPairing n lam = ∑ i : Fin n, ((n : ℤ) - 1 - 2 * (i : ℤ)) * lam i := rfl

/-- Sum $\sum_{0 \le i < j < n} (\lambda_i - \lambda_j)$ of positive-root evaluations on a
diagonal coweight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
def posRootDiffSum (n : ℕ) (lam : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then lam i - lam j else 0

/-- Unfolding formula for `Automorphic.IwasawaTorus.posRootDiffSum`. -/
lemma posRootDiffSum_def (n : ℕ) (lam : Fin n → ℤ) :
    posRootDiffSum n lam = ∑ i : Fin n, ∑ j : Fin n, if i < j then lam i - lam j else 0 := rfl

/-- Exact combinatorial identity identifying the sum of positive-root coweight differences
$\sum_{i < j} (\lambda_i - \lambda_j)$ with $\langle 2\rho, \lambda \rangle$. -/
theorem posRootDiffSum_eq_twoRhoPairing (n : ℕ) (lam : Fin n → ℤ) :
    posRootDiffSum n lam = twoRhoPairing n lam := by
  induction n with
  | zero =>
    simp [posRootDiffSum, twoRhoPairing]
  | succ m ih =>
    rw [posRootDiffSum, Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (m + 1),
        if Fin.last m < j then lam (Fin.last m) - lam j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [not_lt_of_ge (Fin.le_last j)]
    have hinit : ∀ i : Fin m,
        (∑ j : Fin (m + 1), if i.castSucc < j then lam i.castSucc - lam j else 0) =
          (∑ j : Fin m, if i < j then lam i.castSucc - lam j.castSucc else 0) +
            (lam i.castSucc - lam (Fin.last m)) := by
      intro i
      rw [Fin.sum_univ_castSucc]
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last]
    simp_rw [hlast, add_zero, hinit]
    rw [Finset.sum_add_distrib]
    have hrec : (∑ x : Fin m, ∑ j : Fin m,
        if x < j then lam x.castSucc - lam j.castSucc else 0) =
        twoRhoPairing m (fun i => lam i.castSucc) := ih (fun i => lam i.castSucc)
    rw [hrec, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [twoRhoPairing, twoRhoPairing, Fin.sum_univ_castSucc, nsmul_eq_mul]
    have hcomb :
        (∑ i : Fin m, ((m : ℤ) - 1 - 2 * (i : ℤ)) * lam i.castSucc) +
          ∑ x : Fin m, lam x.castSucc =
          ∑ i : Fin m, (((m + 1 : ℕ) : ℤ) - 1 - 2 * ((i.castSucc : ℕ) : ℤ)) * lam i.castSucc := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    have hlast_term :
        -(m : ℤ) * lam (Fin.last m) =
          (((m + 1 : ℕ) : ℤ) - 1 - 2 * ((Fin.last m : ℕ) : ℤ)) * lam (Fin.last m) := by
      simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
      ring
    linarith [hcomb, hlast_term]

/-- The Borel half-sum pairing vanishes at the zero coweight. -/
@[simp]
theorem twoRhoPairing_zero (n : ℕ) : twoRhoPairing n 0 = 0 := by
  simp [twoRhoPairing]

/-- Additivity of `twoRhoPairing` in the coweight argument. -/
theorem twoRhoPairing_add (n : ℕ) (lam mu : Fin n → ℤ) :
    twoRhoPairing n (lam + mu) = twoRhoPairing n lam + twoRhoPairing n mu := by
  simp only [twoRhoPairing, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

/-- Negation equivariance of `twoRhoPairing`. -/
theorem twoRhoPairing_neg (n : ℕ) (lam : Fin n → ℤ) :
    twoRhoPairing n (-lam) = -twoRhoPairing n lam := by
  simp [twoRhoPairing, mul_neg, Finset.sum_neg_distrib]

/-- Subtraction linearity of `twoRhoPairing`. -/
theorem twoRhoPairing_sub (n : ℕ) (lam mu : Fin n → ℤ) :
    twoRhoPairing n (lam - mu) = twoRhoPairing n lam - twoRhoPairing n mu := by
  rw [sub_eq_add_neg, twoRhoPairing_add, twoRhoPairing_neg, ← sub_eq_add_neg]

/-- $\mathbb{Z}$-scalar linearity of `twoRhoPairing`. -/
theorem twoRhoPairing_smul (n : ℕ) (c : ℤ) (lam : Fin n → ℤ) :
    twoRhoPairing n (c • lam) = c * twoRhoPairing n lam := by
  rw [twoRhoPairing, twoRhoPairing, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `twoRhoPairing` packaged as a $\mathbb{Z}$-linear functional
$(\mathrm{Fin}\,n \to \mathbb{Z}) \to \mathbb{Z}$. -/
def twoRhoPairingLinear (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun := twoRhoPairing n
  map_add' := twoRhoPairing_add n
  map_smul' c lam := by
    rw [RingHom.id_apply, twoRhoPairing_smul]
    rfl

/-- Evaluation of `twoRhoPairingLinear` recovers `twoRhoPairing`. -/
@[scoped simp]
theorem twoRhoPairingLinear_apply (n : ℕ) (lam : Fin n → ℤ) :
    twoRhoPairingLinear n lam = twoRhoPairing n lam := rfl

/-- Constant coweights (central cocharacters of $\mathrm{GL}_n$) pair trivially with $2\rho$. -/
@[simp]
theorem twoRhoPairing_const (n : ℕ) (c : ℤ) :
    twoRhoPairing n (fun _ => c) = 0 := by
  rw [← posRootDiffSum_eq_twoRhoPairing]
  simp [posRootDiffSum]

/-- Translating a `TauCeti.DominantWeight` by a central determinant shift leaves
`twoRhoPairing` invariant. -/
@[simp]
theorem twoRhoPairing_dominantWeight_shift {n : ℕ} (l : TauCeti.DominantWeight n) (m : ℤ) :
    twoRhoPairing n (l.shift m).1 = twoRhoPairing n l.1 := by
  have heq : (l.shift m).1 = l.1 + fun _ => m := by
    ext i
    exact TauCeti.DominantWeight.shift_apply l m i
  rw [heq, twoRhoPairing_add, twoRhoPairing_const, add_zero]

/-- Subtracting `TauCeti.DominantWeight.detShift` preserves `twoRhoPairing`. -/
theorem twoRhoPairing_shift_neg_detShift {n : ℕ} (l : TauCeti.DominantWeight n) :
    twoRhoPairing n (l.shift (-l.detShift)).1 = twoRhoPairing n l.1 :=
  twoRhoPairing_dominantWeight_shift l (-l.detShift)

/-- The polynomial Young-diagram reduction `TauCeti.DominantWeight.detShiftShape` has the exact
same $2\rho$-pairing as the original dominant weight. -/
theorem twoRhoPairing_weightOfShape_detShiftShape {n : ℕ} (l : TauCeti.DominantWeight n) :
    twoRhoPairing n (TauCeti.weightOfShape n l.detShiftShape).1 = twoRhoPairing n l.1 := by
  rw [TauCeti.DominantWeight.weightOfShape_detShiftShape]
  exact twoRhoPairing_shift_neg_detShift l

/-- On any antitone (dominant) coweight $\lambda_0 \ge \dots \ge \lambda_{n-1}$, the pairing
$\langle 2\rho, \lambda \rangle$ is nonnegative. -/
theorem twoRhoPairing_nonneg_of_antitone {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    0 ≤ twoRhoPairing n lam := by
  rw [← posRootDiffSum_eq_twoRhoPairing, posRootDiffSum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with hij
  · exact sub_nonneg.mpr (hlam (le_of_lt hij))
  · exact le_rfl

/-- Strict positivity of $\langle 2\rho, \lambda \rangle$ for every non-constant antitone
(dominant) coweight $\lambda$. -/
theorem twoRhoPairing_pos_of_antitone {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam)
    (hne : ∃ i j : Fin n, i < j ∧ lam j < lam i) :
    0 < twoRhoPairing n lam := by
  rcases hne with ⟨i₀, j₀, hij₀, hlt₀⟩
  rw [← posRootDiffSum_eq_twoRhoPairing, posRootDiffSum]
  refine Finset.sum_pos' ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · intro i _
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with hij
    · exact sub_nonneg.mpr (hlam (le_of_lt hij))
    · exact le_rfl
  · refine Finset.sum_pos' ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · intro j _
      split_ifs with hij
      · exact sub_nonneg.mpr (hlam (le_of_lt hij))
      · exact le_rfl
    · simpa [hij₀] using hlt₀

/-! ### 2. Modular character $\delta_B$, half-modulus $\delta_B^{1/2}$, and equal rank -/

/-- Borel modular character $\delta_B(\varpi^\lambda) = q^{-\langle 2\rho, \lambda \rangle}$ on the
split diagonal torus of $\mathrm{GL}_n(F)$ with residue cardinality $q$. -/
noncomputable def borelModulusReal {n : ℕ} (q : ℝ) (lam : Fin n → ℤ) : ℝ :=
  q ^ (-(twoRhoPairing n lam : ℝ))

/-- Unfolding formula for `Automorphic.IwasawaTorus.borelModulusReal`. -/
lemma borelModulusReal_def {n : ℕ} (q : ℝ) (lam : Fin n → ℤ) :
    borelModulusReal q lam = q ^ (-(twoRhoPairing n lam : ℝ)) := rfl

/-- Borel half-modulus $\delta_B^{1/2}(\varpi^\lambda) = q^{-\langle 2\rho, \lambda \rangle / 2}$
governing normalized parabolic induction and the Shintani-Casselman-Shalika Whittaker formula. -/
noncomputable def borelHalfModulusReal {n : ℕ} (q : ℝ) (lam : Fin n → ℤ) : ℝ :=
  q ^ (-(twoRhoPairing n lam : ℝ) / 2)

/-- Unfolding formula for `Automorphic.IwasawaTorus.borelHalfModulusReal`. -/
lemma borelHalfModulusReal_def {n : ℕ} (q : ℝ) (lam : Fin n → ℤ) :
    borelHalfModulusReal q lam = q ^ (-(twoRhoPairing n lam : ℝ) / 2) := rfl

/-- Non-archimedean determinant norm $|\det(\varpi^\lambda)|_F = q^{-\sum_i \lambda_i}$ of a
diagonal torus coweight element. -/
noncomputable def coweightDetNorm {n : ℕ} (q : ℝ) (lam : Fin n → ℤ) : ℝ :=
  q ^ (-(∑ i : Fin n, lam i : ℤ) : ℝ)

/-- Unfolding formula for `Automorphic.IwasawaTorus.coweightDetNorm`. -/
lemma coweightDetNorm_def {n : ℕ} (q : ℝ) (lam : Fin n → ℤ) :
    coweightDetNorm q lam = q ^ (-(∑ i : Fin n, lam i : ℤ) : ℝ) := rfl

/-- At the trivial coweight, `borelModulusReal` equals $1$. -/
@[simp]
theorem borelModulusReal_zero {n : ℕ} (q : ℝ) :
    borelModulusReal q (0 : Fin n → ℤ) = 1 := by
  simp [borelModulusReal]

/-- At the trivial coweight, `borelHalfModulusReal` equals $1$. -/
@[simp]
theorem borelHalfModulusReal_zero {n : ℕ} (q : ℝ) :
    borelHalfModulusReal q (0 : Fin n → ℤ) = 1 := by
  simp [borelHalfModulusReal]

/-- At the trivial coweight, `coweightDetNorm` equals $1$. -/
@[simp]
theorem coweightDetNorm_zero {n : ℕ} (q : ℝ) :
    coweightDetNorm q (0 : Fin n → ℤ) = 1 := by
  simp [coweightDetNorm]

/-- Central coweights belong to the kernel of `borelModulusReal`. -/
@[simp]
theorem borelModulusReal_const {n : ℕ} (q : ℝ) (c : ℤ) :
    borelModulusReal q (fun _ : Fin n => c) = 1 := by
  simp [borelModulusReal]

/-- Central coweights belong to the kernel of `borelHalfModulusReal`. -/
@[simp]
theorem borelHalfModulusReal_const {n : ℕ} (q : ℝ) (c : ℤ) :
    borelHalfModulusReal q (fun _ : Fin n => c) = 1 := by
  simp [borelHalfModulusReal]

/-- Strict positivity of `borelModulusReal` for $q > 0$. -/
theorem borelModulusReal_pos {n : ℕ} {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ) :
    0 < borelModulusReal q lam :=
  Real.rpow_pos_of_pos hq _

/-- Strict positivity of `borelHalfModulusReal` for $q > 0$. -/
theorem borelHalfModulusReal_pos {n : ℕ} {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ) :
    0 < borelHalfModulusReal q lam :=
  Real.rpow_pos_of_pos hq _

/-- Strict positivity of `coweightDetNorm` for $q > 0$. -/
theorem coweightDetNorm_pos {n : ℕ} {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ) :
    0 < coweightDetNorm q lam :=
  Real.rpow_pos_of_pos hq _

/-- Multiplicativity of `borelModulusReal` in the coweight lattice. -/
theorem borelModulusReal_add {n : ℕ} {q : ℝ} (hq : 0 < q) (lam mu : Fin n → ℤ) :
    borelModulusReal q (lam + mu) = borelModulusReal q lam * borelModulusReal q mu := by
  rw [borelModulusReal, borelModulusReal, borelModulusReal, twoRhoPairing_add]
  push_cast
  rw [neg_add, Real.rpow_add hq]

/-- Multiplicativity of `borelHalfModulusReal` in the coweight lattice. -/
theorem borelHalfModulusReal_add {n : ℕ} {q : ℝ} (hq : 0 < q) (lam mu : Fin n → ℤ) :
    borelHalfModulusReal q (lam + mu) =
      borelHalfModulusReal q lam * borelHalfModulusReal q mu := by
  rw [borelHalfModulusReal, borelHalfModulusReal, borelHalfModulusReal, twoRhoPairing_add]
  push_cast
  have hexp : -((twoRhoPairing n lam : ℝ) + (twoRhoPairing n mu : ℝ)) / 2 =
      -(twoRhoPairing n lam : ℝ) / 2 + -(twoRhoPairing n mu : ℝ) / 2 := by ring
  rw [hexp, Real.rpow_add hq]

/-- Multiplicativity of `coweightDetNorm` in the coweight lattice. -/
theorem coweightDetNorm_add {n : ℕ} {q : ℝ} (hq : 0 < q) (lam mu : Fin n → ℤ) :
    coweightDetNorm q (lam + mu) = coweightDetNorm q lam * coweightDetNorm q mu := by
  rw [coweightDetNorm, coweightDetNorm, coweightDetNorm]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Int.cast_add, neg_add]
  exact Real.rpow_add hq _ _

/-- The square of the Borel half-modulus $\delta_B^{1/2}$ equals the Borel modulus $\delta_B$. -/
theorem borelHalfModulusReal_sq {n : ℕ} {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ) :
    borelHalfModulusReal q lam * borelHalfModulusReal q lam = borelModulusReal q lam := by
  rw [borelHalfModulusReal, borelModulusReal, ← Real.rpow_add hq]
  congr 1
  ring

/-- Complex power evaluation $|\det(\varpi^\lambda)|_F^s = q^{-s \sum_i \lambda_i}$ for $q > 0$
and $s \in \mathbb{C}$, free of branch-cut ambiguity along $(0, \infty)$. -/
theorem coweightDetNorm_cpow {n : ℕ} {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ) (s : ℂ) :
    (coweightDetNorm q lam : ℂ) ^ s = (q : ℂ) ^ (-s * (∑ i : Fin n, lam i : ℤ)) := by
  rw [coweightDetNorm, ← Complex.cpow_mul_ofReal_nonneg hq.le _ s]
  congr 1
  push_cast
  ring

/-- Real-exponent equal-rank $\mathrm{GL}_n \times \mathrm{GL}_n$ torus-quotient Jacobian
cancellation: the two Whittaker half-moduli $\delta_B^{1/2}$ multiply to cancel the Iwasawa
torus quotient factor $\delta_B^{-1}$. -/
theorem equalRank_torus_cancellation_real {n : ℕ} {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ)
    (chi1 chi2 s : ℝ) :
    (borelHalfModulusReal q lam * chi1) * (borelHalfModulusReal q lam * chi2) *
        (borelModulusReal q lam)⁻¹ * (coweightDetNorm q lam) ^ s =
      chi1 * chi2 * q ^ (-s * (∑ i : Fin n, lam i : ℤ)) := by
  have hsq : borelHalfModulusReal q lam * borelHalfModulusReal q lam = borelModulusReal q lam :=
    borelHalfModulusReal_sq hq lam
  have hne : borelModulusReal q lam ≠ 0 := (borelModulusReal_pos hq lam).ne'
  have hprod : (borelHalfModulusReal q lam * chi1) * (borelHalfModulusReal q lam * chi2) *
      (borelModulusReal q lam)⁻¹ = chi1 * chi2 := by
    calc
      (borelHalfModulusReal q lam * chi1) * (borelHalfModulusReal q lam * chi2) *
          (borelModulusReal q lam)⁻¹
        = (borelHalfModulusReal q lam * borelHalfModulusReal q lam) *
            (borelModulusReal q lam)⁻¹ * (chi1 * chi2) := by ring
      _ = borelModulusReal q lam * (borelModulusReal q lam)⁻¹ * (chi1 * chi2) := by rw [hsq]
      _ = 1 * (chi1 * chi2) := by rw [mul_inv_cancel₀ hne]
      _ = chi1 * chi2 := one_mul _
  rw [hprod, coweightDetNorm, ← Real.rpow_mul hq.le]
  congr 2
  push_cast
  ring

/-- **Equal-Rank JPSS Torus-Quotient Cancellation Theorem** ($\mathrm{GL}_n \times \mathrm{GL}_n$,
Jacquet-Piatetski-Shapiro-Shalika 1983, \S 9): for $q > 0$ and complex parameters
$\chi_1, \chi_2, s \in \mathbb{C}$, the product of the two Whittaker half-moduli $\delta_B^{1/2}$
cancels the Iwasawa quotient measure factor $\delta_B^{-1}$, eliminating all half-integral
$\rho$-shifts and leaving pure degree weight $q^{-s \sum_i \lambda_i}$. -/
theorem equalRank_torus_cancellation {n : ℕ} {q : ℝ} (hq : 0 < q) (lam : Fin n → ℤ)
    (chi1 chi2 s : ℂ) :
    ((borelHalfModulusReal q lam : ℂ) * chi1) * ((borelHalfModulusReal q lam : ℂ) * chi2) *
        (borelModulusReal q lam : ℂ)⁻¹ * (coweightDetNorm q lam : ℂ) ^ s =
      chi1 * chi2 * (q : ℂ) ^ (-s * (∑ i : Fin n, lam i : ℤ)) := by
  have hsq : (borelHalfModulusReal q lam : ℂ) * (borelHalfModulusReal q lam : ℂ) =
      (borelModulusReal q lam : ℂ) := by
    exact_mod_cast borelHalfModulusReal_sq hq lam
  have hne : (borelModulusReal q lam : ℂ) ≠ 0 := by
    exact_mod_cast (borelModulusReal_pos hq lam).ne'
  have hprod : ((borelHalfModulusReal q lam : ℂ) * chi1) *
      ((borelHalfModulusReal q lam : ℂ) * chi2) * (borelModulusReal q lam : ℂ)⁻¹ =
      chi1 * chi2 := by
    calc
      ((borelHalfModulusReal q lam : ℂ) * chi1) *
          ((borelHalfModulusReal q lam : ℂ) * chi2) * (borelModulusReal q lam : ℂ)⁻¹
        = ((borelHalfModulusReal q lam : ℂ) * (borelHalfModulusReal q lam : ℂ)) *
            (borelModulusReal q lam : ℂ)⁻¹ * (chi1 * chi2) := by ring
      _ = (borelModulusReal q lam : ℂ) * (borelModulusReal q lam : ℂ)⁻¹ * (chi1 * chi2) := by
            rw [hsq]
      _ = 1 * (chi1 * chi2) := by rw [mul_inv_cancel₀ hne]
      _ = chi1 * chi2 := one_mul _
  rw [hprod, coweightDetNorm_cpow hq lam s]

/-! ### 3. Mirabolic codimension-one $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ shift (`s - 1/2`) -/

/-- Mirabolic coweight embedding $\mu \mapsto (\mu_0, \dots, \mu_{n-1}, 0)$ corresponding to the
codimension-one block-diagonal embedding $h \mapsto \mathrm{diag}(h, 1)$ of $\mathrm{GL}_n$ into
$\mathrm{GL}_{n+1}$. -/
def mirabolicCoweight {n : ℕ} (mu : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc mu 0

/-- Unfolding formula for `Automorphic.IwasawaTorus.mirabolicCoweight`. -/
lemma mirabolicCoweight_def {n : ℕ} (mu : Fin n → ℤ) :
    mirabolicCoweight mu = Fin.snoc mu 0 := rfl

/-- On the initial `Fin n` coordinates, `mirabolicCoweight` agrees with `mu`. -/
@[simp]
theorem mirabolicCoweight_castSucc {n : ℕ} (mu : Fin n → ℤ) (i : Fin n) :
    mirabolicCoweight mu i.castSucc = mu i := by
  simp [mirabolicCoweight]

/-- At the final coordinate `Fin.last n`, `mirabolicCoweight` vanishes. -/
@[simp]
theorem mirabolicCoweight_last {n : ℕ} (mu : Fin n → ℤ) :
    mirabolicCoweight mu (Fin.last n) = 0 := by
  simp [mirabolicCoweight]

/-- `mirabolicCoweight` preserves the total coweight degree $\sum_i \mu_i$. -/
@[scoped simp]
theorem sum_mirabolicCoweight {n : ℕ} (mu : Fin n → ℤ) :
    ∑ i : Fin (n + 1), mirabolicCoweight mu i = ∑ i : Fin n, mu i := by
  rw [Fin.sum_univ_castSucc, mirabolicCoweight_last, add_zero]
  exact Finset.sum_congr rfl fun i _ => mirabolicCoweight_castSucc mu i

/-- Embedding a polynomial dominant weight (`TauCeti.DominantWeight.IsPolynomial`) via
`mirabolicCoweight` preserves dominance (`Antitone`). -/
theorem antitone_mirabolicCoweight {n : ℕ} {l : TauCeti.DominantWeight n} (hl : l.IsPolynomial) :
    Antitone (mirabolicCoweight l.1) := by
  have hpoly : ∀ k : Fin n, 0 ≤ l.1 k := (TauCeti.DominantWeight.isPolynomial_def l).mp hl
  intro i j
  refine Fin.lastCases ?_ (fun j' => ?_) j
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro _
      rw [mirabolicCoweight_last]
    · intro _
      rw [mirabolicCoweight_last, mirabolicCoweight_castSucc]
      exact hpoly i'
  · refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro hij
      exfalso
      exact not_lt_of_ge hij (Fin.castSucc_lt_last j')
    · intro hij
      rw [mirabolicCoweight_castSucc, mirabolicCoweight_castSucc]
      exact l.antitone (Fin.castSucc_le_castSucc_iff.mp hij)

/-- **Mirabolic $2\rho$-Shift Identity**: under $h \mapsto \mathrm{diag}(h, 1)$, the
$\mathrm{GL}_{n+1}$ pairing $\langle 2\rho_{n+1}, (\mu, 0) \rangle$ exceeds
$\langle 2\rho_n, \mu \rangle$ by exactly the determinant degree $\sum_{i=0}^{n-1} \mu_i$. -/
theorem twoRhoPairing_mirabolicCoweight {n : ℕ} (mu : Fin n → ℤ) :
    twoRhoPairing (n + 1) (mirabolicCoweight mu) = twoRhoPairing n mu + ∑ i : Fin n, mu i := by
  rw [twoRhoPairing, Fin.sum_univ_castSucc, mirabolicCoweight_last, mul_zero, add_zero]
  rw [twoRhoPairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mirabolicCoweight_castSucc, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- Exact half-determinant ratio for the mirabolic $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$
torus measure: $\delta_{B_{n+1}}^{1/2}(\mu, 0)\,\delta_{B_n}^{1/2}(\mu)\,\delta_{B_n}(\mu)^{-1}
= |\det(\varpi^\mu)|_F^{1/2}$. -/
theorem borelHalfModulusReal_mirabolic_div {n : ℕ} {q : ℝ} (hq : 0 < q) (mu : Fin n → ℤ) :
    borelHalfModulusReal q (mirabolicCoweight mu) * borelHalfModulusReal q mu *
        (borelModulusReal q mu)⁻¹ =
      (coweightDetNorm q mu) ^ ((1 : ℝ) / 2) := by
  rw [borelHalfModulusReal, borelHalfModulusReal, borelModulusReal, coweightDetNorm]
  rw [twoRhoPairing_mirabolicCoweight, ← Real.rpow_neg hq.le, ← Real.rpow_add hq,
    ← Real.rpow_add hq, ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring

/-- Real-exponent mirabolic $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ Jacobian cancellation with
the normalized $|\det h|^{s - 1/2}$ factor. -/
theorem mirabolic_torus_cancellation_real {n : ℕ} {q : ℝ} (hq : 0 < q) (mu : Fin n → ℤ)
    (s : ℝ) :
    borelHalfModulusReal q (mirabolicCoweight mu) * borelHalfModulusReal q mu *
        (borelModulusReal q mu)⁻¹ * (coweightDetNorm q mu) ^ (s - 1 / 2) =
      q ^ (-s * (∑ i : Fin n, mu i : ℤ)) := by
  rw [borelHalfModulusReal_mirabolic_div hq mu, ← Real.rpow_add (coweightDetNorm_pos hq mu)]
  have hexp : (1 : ℝ) / 2 + (s - 1 / 2) = s := by ring
  rw [hexp, coweightDetNorm, ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring

/-- **Mirabolic JPSS $\mathrm{GL}_{n+1} \times \mathrm{GL}_n$ Jacobian Cancellation Theorem**
(Jacquet-Piatetski-Shapiro-Shalika 1983, \S 2.7): multiplying the mirabolic torus integrand by
$|\det(\varpi^\mu)|_F^{s - 1/2}$ identically cancels the half-determinant modular discrepancy
between $\delta_{B_{n+1}}^{1/2}$ and $\delta_{B_n}^{-1/2}$, leaving pure complex degree weight
$q^{-s \sum_i \mu_i}$. -/
theorem mirabolic_torus_cancellation {n : ℕ} {q : ℝ} (hq : 0 < q) (mu : Fin n → ℤ)
    (chi1 chi2 s : ℂ) :
    ((borelHalfModulusReal q (mirabolicCoweight mu) : ℂ) * chi1) *
        ((borelHalfModulusReal q mu : ℂ) * chi2) *
        (borelModulusReal q mu : ℂ)⁻¹ * (coweightDetNorm q mu : ℂ) ^ (s - 1 / 2) =
      chi1 * chi2 * (q : ℂ) ^ (-s * (∑ i : Fin n, mu i : ℤ)) := by
  have hreal : ((borelHalfModulusReal q (mirabolicCoweight mu) : ℂ) *
      (borelHalfModulusReal q mu : ℂ) * (borelModulusReal q mu : ℂ)⁻¹) =
      (coweightDetNorm q mu : ℂ) ^ ((1 : ℂ) / 2) := by
    have hdiv := congrArg (fun x : ℝ => (x : ℂ)) (borelHalfModulusReal_mirabolic_div hq mu)
    simp only [Complex.ofReal_mul, Complex.ofReal_inv] at hdiv
    rw [hdiv, Complex.ofReal_cpow (coweightDetNorm_pos hq mu).le]
    push_cast
    rfl
  have hdet_ne : (coweightDetNorm q mu : ℂ) ≠ 0 := by
    exact_mod_cast (coweightDetNorm_pos hq mu).ne'
  have hrearr :
      ((borelHalfModulusReal q (mirabolicCoweight mu) : ℂ) * chi1) *
          ((borelHalfModulusReal q mu : ℂ) * chi2) *
          (borelModulusReal q mu : ℂ)⁻¹ * (coweightDetNorm q mu : ℂ) ^ (s - 1 / 2) =
        chi1 * chi2 * (((borelHalfModulusReal q (mirabolicCoweight mu) : ℂ) *
          (borelHalfModulusReal q mu : ℂ) * (borelModulusReal q mu : ℂ)⁻¹) *
          (coweightDetNorm q mu : ℂ) ^ (s - 1 / 2)) := by
    ring
  rw [hrearr, hreal, ← Complex.cpow_add _ _ hdet_ne]
  have hexp : (1 : ℂ) / 2 + (s - 1 / 2) = s := by ring
  rw [hexp, coweightDetNorm_cpow hq mu s]

/-! ### 4. Non-archimedean local-field Haar box volume connection and $\mathbb{Q}_p$ witnesses -/

/-- Diagonal split-torus matrix $\mathrm{diag}(\varpi^{\lambda_0}, \dots, \varpi^{\lambda_{n-1}})$
attached to $\varpi \in F$ and a coweight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
noncomputable def diagTorusMatrix {F : Type*} [Field F] {n : ℕ} (varpi : F)
    (lam : Fin n → ℤ) : Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal (fun i => varpi ^ (lam i))

/-- Unfolding formula for `Automorphic.IwasawaTorus.diagTorusMatrix`. -/
lemma diagTorusMatrix_def {F : Type*} [Field F] {n : ℕ} (varpi : F) (lam : Fin n → ℤ) :
    diagTorusMatrix varpi lam = Matrix.diagonal (fun i => varpi ^ (lam i)) := rfl

/-- Index type $\{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid i < j\}$ of the positive
roots (strictly upper-triangular unipotent coordinates) of $\mathrm{GL}_n$. -/
abbrev PosRootIndex (n : ℕ) : Type :=
  {uv : Fin n × Fin n // uv.1 < uv.2}

/-- Diagonal linear operator representing the adjoint action $\mathrm{Ad}(\varpi^\lambda)$ on the
unipotent Lie algebra $\mathfrak{n}(F) \simeq (\mathrm{PosRootIndex}\,n \to F)$, scaling each
$(i, j)$-root coordinate ($i < j$) by $\varpi^{\lambda_i - \lambda_j}$. -/
noncomputable def unipotentAdjointMatrix {F : Type*} [Field F] {n : ℕ} (varpi : F)
    (lam : Fin n → ℤ) : Matrix (PosRootIndex n) (PosRootIndex n) F :=
  Matrix.diagonal (fun uv => varpi ^ (lam uv.1.1 - lam uv.1.2))

/-- Unfolding formula for `Automorphic.IwasawaTorus.unipotentAdjointMatrix`. -/
lemma unipotentAdjointMatrix_def {F : Type*} [Field F] {n : ℕ} (varpi : F)
    (lam : Fin n → ℤ) :
    unipotentAdjointMatrix varpi lam =
      Matrix.diagonal (fun uv => varpi ^ (lam uv.1.1 - lam uv.1.2)) := rfl

private lemma finset_prod_zpow {F : Type*} [Field F] {ι : Type*} (s : Finset ι)
    {varpi : F} (hvarpi : varpi ≠ 0) (f : ι → ℤ) :
    (∏ i ∈ s, varpi ^ (f i)) = varpi ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hvarpi]

private lemma sum_posRootIndex_eq_posRootDiffSum (n : ℕ) (lam : Fin n → ℤ) :
    (∑ uv : PosRootIndex n, (lam uv.1.1 - lam uv.1.2)) = posRootDiffSum n lam := by
  rw [posRootDiffSum, ← Finset.sum_product']
  have hsub : (∑ uv : PosRootIndex n, (lam uv.1.1 - lam uv.1.2)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), (lam p.1 - lam p.2) := by
    exact (Finset.sum_subtype
      (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
      (fun p => by simp)
      (fun p : Fin n × Fin n => lam p.1 - lam p.2)).symm
  rw [hsub, Finset.sum_filter]
  simp [Finset.univ_product_univ]

/-- Determinant of `diagTorusMatrix`: $\det(\mathrm{diag}(\varpi^{\lambda_i})) =
\varpi^{\sum_i \lambda_i}$. -/
@[scoped simp]
theorem det_diagTorusMatrix {F : Type*} [Field F] {n : ℕ} {varpi : F} (hvarpi : varpi ≠ 0)
    (lam : Fin n → ℤ) :
    (diagTorusMatrix varpi lam).det = varpi ^ (∑ i : Fin n, lam i) := by
  rw [diagTorusMatrix, Matrix.det_diagonal]
  exact finset_prod_zpow Finset.univ hvarpi lam

/-- Determinant of `unipotentAdjointMatrix`: $\det(\mathrm{Ad}_{\mathfrak{n}}(\varpi^\lambda)) =
\varpi^{\langle 2\rho, \lambda \rangle}$. -/
theorem det_unipotentAdjointMatrix {F : Type*} [Field F] {n : ℕ} {varpi : F} (hvarpi : varpi ≠ 0)
    (lam : Fin n → ℤ) :
    (unipotentAdjointMatrix varpi lam).det = varpi ^ (twoRhoPairing n lam) := by
  rw [unipotentAdjointMatrix, Matrix.det_diagonal,
    finset_prod_zpow Finset.univ hvarpi (fun uv : PosRootIndex n => lam uv.1.1 - lam uv.1.2),
    sum_posRootIndex_eq_posRootDiffSum, posRootDiffSum_eq_twoRhoPairing]

/-- Over any non-archimedean local field $K$ with uniformizer $\varpi \in \mathcal{O}_K$, the
normalized absolute value $|\det(\mathrm{diag}(\varpi^{\lambda_i}))|_K$ equals
`coweightDetNorm (Nat.card 𝓀[K]) lam`. -/
theorem normalizedAbsoluteValue_det_diagTorusMatrix {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} {ϖ : 𝒪[K]}
    (hϖ : Irreducible ϖ) (lam : Fin n → ℤ) :
    ((TauCeti.normalizedAbsoluteValue K (diagTorusMatrix (ϖ : K) lam).det : ℚ≥0) : ℝ) =
      coweightDetNorm (Nat.card 𝓀[K] : ℝ) lam := by
  have hϖ_ne : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  rw [det_diagTorusMatrix hϖ_ne, map_zpow₀, TauCeti.normalizedAbsoluteValue_irreducible hϖ]
  rw [inv_zpow, ← zpow_neg, NNRat.cast_zpow, NNRat.cast_natCast, coweightDetNorm]
  rw [← Real.rpow_intCast]
  simp

private lemma one_div_natCard_pow_eq_ofReal_rpow (q k : ℕ) (hq : 0 < q) :
    (1 : ℝ≥0∞) / (q : ℝ≥0∞) ^ k = ENNReal.ofReal ((q : ℝ) ^ (-(k : ℝ))) := by
  have hq_real : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Real.rpow_neg hq_real.le, Real.rpow_natCast, ← one_div]
  rw [ENNReal.ofReal_div_of_pos (pow_pos hq_real k), ENNReal.ofReal_one]
  rw [ENNReal.ofReal_pow hq_real.le, ENNReal.ofReal_natCast]

/-- **Non-Archimedean Haar Scaling Law for Split-Torus Matrices**: on any non-archimedean local
field $K$ with uniformizer $\varpi \in \mathcal{O}_K$, acting on $K^n$ by
`diagTorusMatrix (ϖ : K) (fun i => (e i : ℤ))` scales every additive Haar measure $\mu$ by
`ENNReal.ofReal (coweightDetNorm (Nat.card 𝓀[K]) (fun i => (e i : ℤ)))`. -/
theorem addHaar_image_diagTorusMatrix {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (μ : Measure (Fin n → K)) [μ.IsAddHaarMeasure] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (e : Fin n → ℕ) (S : Set (Fin n → K)) :
    μ ((diagTorusMatrix (ϖ : K) (fun i => (e i : ℤ))).mulVec '' S) =
      ENNReal.ofReal (coweightDetNorm (Nat.card 𝓀[K] : ℝ) (fun i => (e i : ℤ))) * μ S := by
  let A : Matrix (Fin n) (Fin n) 𝒪[K] := Matrix.diagonal (fun i => ϖ ^ e i)
  have hdet : Associated A.det (ϖ ^ (∑ i : Fin n, e i)) := by
    dsimp [A]
    rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hmap : A.map (algebraMap 𝒪[K] K) = diagTorusMatrix (ϖ : K) (fun i => (e i : ℤ)) := by
    dsimp [A, diagTorusMatrix]
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    ext i
    rw [Algebra.algebraMap_ofSubsemiring_apply, SubmonoidClass.coe_pow, zpow_natCast]
  rw [← hmap, Measure.addHaar_image_mulVec μ hϖ hdet S]
  congr 1
  rw [one_div_natCard_pow_eq_ofReal_rpow (Nat.card 𝓀[K]) (∑ i : Fin n, e i) Nat.card_pos]
  simp [coweightDetNorm]

/-- **Non-Archimedean Haar Modular Jacobian on the Unipotent Radical**: for every dominant
coweight `l : TauCeti.DominantWeight n` on a non-archimedean local field $K$, the adjoint scaling
`unipotentAdjointMatrix (ϖ : K) l.1` on $\mathfrak{n}(K) = (\mathrm{PosRootIndex}\,n \to K)$
multiplies additive Haar measure by `ENNReal.ofReal (borelModulusReal (Nat.card 𝓀[K]) l.1)`. -/
theorem addHaar_image_unipotentAdjointMatrix {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ}
    [MeasurableSpace (PosRootIndex n → K)] [BorelSpace (PosRootIndex n → K)]
    (μ : Measure (PosRootIndex n → K)) [μ.IsAddHaarMeasure] {ϖ : 𝒪[K]} (hϖ : Irreducible ϖ)
    (l : TauCeti.DominantWeight n) (S : Set (PosRootIndex n → K)) :
    μ ((unipotentAdjointMatrix (ϖ : K) l.1).mulVec '' S) =
      ENNReal.ofReal (borelModulusReal (Nat.card 𝓀[K] : ℝ) l.1) * μ S := by
  let e : PosRootIndex n → ℕ := fun uv => (l.1 uv.1.1 - l.1 uv.1.2).toNat
  have he : ∀ uv : PosRootIndex n, (e uv : ℤ) = l.1 uv.1.1 - l.1 uv.1.2 := by
    intro uv
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (l.antitone (le_of_lt uv.2)))
  let A : Matrix (PosRootIndex n) (PosRootIndex n) 𝒪[K] := Matrix.diagonal (fun uv => ϖ ^ e uv)
  have hdet : Associated A.det (ϖ ^ (∑ uv : PosRootIndex n, e uv)) := by
    dsimp [A]
    rw [Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum]
  have hmap : A.map (algebraMap 𝒪[K] K) = unipotentAdjointMatrix (ϖ : K) l.1 := by
    dsimp [A, unipotentAdjointMatrix]
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    ext uv
    rw [Algebra.algebraMap_ofSubsemiring_apply, SubmonoidClass.coe_pow, ← zpow_natCast, he uv]
  rw [← hmap, Measure.addHaar_image_mulVec μ hϖ hdet S]
  congr 1
  have hsum : ((∑ uv : PosRootIndex n, e uv : ℕ) : ℝ) = (twoRhoPairing n l.1 : ℝ) := by
    have hsum_int : ((∑ uv : PosRootIndex n, e uv : ℕ) : ℤ) = twoRhoPairing n l.1 := by
      rw [Nat.cast_sum]
      simp_rw [he]
      rw [sum_posRootIndex_eq_posRootDiffSum, posRootDiffSum_eq_twoRhoPairing]
    exact_mod_cast hsum_int
  rw [one_div_natCard_pow_eq_ofReal_rpow (Nat.card 𝓀[K]) (∑ uv : PosRootIndex n, e uv)
    Nat.card_pos, hsum, borelModulusReal]

/-- On $\mathbb{Q}_p$, the $p$-adic norm of $\det(\mathrm{diag}(p^{\lambda_i}))$ equals
`coweightDetNorm p lam` for every coweight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
theorem norm_det_diagTorusMatrix_padic (p : ℕ) [Fact p.Prime] {n : ℕ} (lam : Fin n → ℤ) :
    ‖(diagTorusMatrix (p : ℚ_[p]) lam).det‖ = coweightDetNorm (p : ℝ) lam := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [det_diagTorusMatrix hp_ne, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg]
  rw [coweightDetNorm, ← Real.rpow_intCast]
  simp

/-- On $\mathbb{Q}_p$, the $p$-adic norm of $\det(\mathrm{Ad}_{\mathfrak{n}}(p^\lambda))$ equals
`borelModulusReal p lam` for every coweight $\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
theorem norm_det_unipotentAdjointMatrix_padic (p : ℕ) [Fact p.Prime] {n : ℕ}
    (lam : Fin n → ℤ) :
    ‖(unipotentAdjointMatrix (p : ℚ_[p]) lam).det‖ = borelModulusReal (p : ℝ) lam := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [det_unipotentAdjointMatrix hp_ne, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg]
  rw [borelModulusReal, ← Real.rpow_intCast]
  simp

/-- Concrete rank-$2$ polynomial dominant weight $\lambda = (2, 1)$ for $\mathrm{GL}_2$. -/
def padicRankTwoDominantWeight : TauCeti.DominantWeight 2 :=
  ⟨![2, 1], by
    intro i j hij
    fin_cases i
    · fin_cases j
      · decide
      · decide
    · fin_cases j
      · exfalso
        exact Nat.not_succ_le_zero 0 hij
      · decide⟩

/-- Concrete rank-$3$ mirabolic dominant weight $\widetilde{\mu} = (2, 1, 0)$ for
$\mathrm{GL}_3$, obtained via `mirabolicCoweight` from `padicRankTwoDominantWeight`. -/
def padicRankThreeMirabolicWeight : TauCeti.DominantWeight 3 :=
  ⟨mirabolicCoweight padicRankTwoDominantWeight.1,
    antitone_mirabolicCoweight
      ((TauCeti.DominantWeight.isPolynomial_def padicRankTwoDominantWeight).mpr fun i => by
        fin_cases i
        · decide
        · decide)⟩

/-- First concrete unconditional $p$-adic witness ($\mathbb{Q}_2$, rank $n = 2$,
$\lambda = (2, 1)$): simultaneously inhabits `TauCeti.DominantWeight`, `diagTorusMatrix`,
`unipotentAdjointMatrix`, and normalized additive Haar measure on $\mathbb{Q}_2^2$, scaling
$\mathbb{Z}_2^2$ of volume $1$ to volume $1/8$ with unipotent modular factor $1/2$. -/
theorem padic_rankTwo_haar_witness :
    twoRhoPairing 2 padicRankTwoDominantWeight.1 = 1 ∧
      ‖(diagTorusMatrix (2 : ℚ_[2]) padicRankTwoDominantWeight.1).det‖ = 1 / 8 ∧
      ‖(unipotentAdjointMatrix (2 : ℚ_[2]) padicRankTwoDominantWeight.1).det‖ = 1 / 2 ∧
      ∃ (_ : MeasurableSpace (Fin 2 → ℚ_[2])) (_ : BorelSpace (Fin 2 → ℚ_[2]))
        (μ : Measure (Fin 2 → ℚ_[2])),
        μ.IsAddHaarMeasure ∧
          μ (TauCeti.integerBox ℚ_[2] (Fin 2)) = 1 ∧
          μ ((diagTorusMatrix (2 : ℚ_[2]) padicRankTwoDominantWeight.1).mulVec ''
            TauCeti.integerBox ℚ_[2] (Fin 2)) = 1 / 8 := by
  have hrho : twoRhoPairing 2 padicRankTwoDominantWeight.1 = 1 := by
    decide
  have hsum : (∑ i : Fin 2, padicRankTwoDominantWeight.1 i) = 3 := by
    decide
  have hcast2 : (2 : ℚ_[2]) = ((2 : ℕ) : ℚ_[2]) := by norm_num
  have hdet_norm : ‖(diagTorusMatrix (2 : ℚ_[2]) padicRankTwoDominantWeight.1).det‖ = 1 / 8 := by
    rw [hcast2, norm_det_diagTorusMatrix_padic 2, coweightDetNorm, hsum]
    norm_num
  have hunip_norm :
      ‖(unipotentAdjointMatrix (2 : ℚ_[2]) padicRankTwoDominantWeight.1).det‖ = 1 / 2 := by
    rw [hcast2, norm_det_unipotentAdjointMatrix_padic 2, borelModulusReal, hrho]
    norm_num
  refine ⟨hrho, hdet_norm, hunip_norm, ?_⟩
  let ms : MeasurableSpace (Fin 2 → ℚ_[2]) := borel _
  have bs : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let B : TopologicalSpace.PositiveCompacts (Fin 2 → ℚ_[2]) :=
    ⟨⟨TauCeti.integerBox ℚ_[2] (Fin 2), TauCeti.isCompact_integerBox⟩, by
      rw [TauCeti.isOpen_integerBox.interior_eq]
      exact ⟨0, by simp⟩⟩
  have hB2 : Measure.addHaarMeasure B (TauCeti.integerBox ℚ_[2] (Fin 2)) = 1 :=
    Measure.addHaarMeasure_self
  refine ⟨ms, bs, Measure.addHaarMeasure B, inferInstance, hB2, ?_⟩
  let e : Fin 2 → ℕ := ![2, 1]
  have he : (fun i : Fin 2 => (e i : ℤ)) = padicRankTwoDominantWeight.1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  have hcoe2 : (((2 : 𝒪[ℚ_[2]]) : ℚ_[2])) = (2 : ℚ_[2]) :=
    Padic.coe_two_integerRing 2
  have hsc := addHaar_image_diagTorusMatrix (Measure.addHaarMeasure B)
    (TauCeti.Padic.irreducible_natCast_self 2) e (TauCeti.integerBox ℚ_[2] (Fin 2))
  simp only [Nat.cast_ofNat, hcoe2, Padic.natCard_residueField, he] at hsc
  rw [hsc, hB2, mul_one, coweightDetNorm, hsum]
  norm_num
  simp

/-- Second concrete unconditional $p$-adic witness ($\mathbb{Q}_3$, rank $n = 3$, mirabolic
coweight $\widetilde{\mu} = (2, 1, 0)$): inhabits `PosRootIndex 3`, `mirabolicCoweight`,
`unipotentAdjointMatrix`, and normalized additive Haar measure on $\mathfrak{n}(\mathbb{Q}_3)
\simeq \mathbb{Q}_3^3$, scaling the unipotent integer box $\mathbb{Z}_3^3$ of volume $1$ to
volume $3^{-4} = 1/81$. -/
theorem padic_rankThree_mirabolic_haar_witness :
    twoRhoPairing 3 padicRankThreeMirabolicWeight.1 = 4 ∧
      ‖(diagTorusMatrix (3 : ℚ_[3]) padicRankThreeMirabolicWeight.1).det‖ = 1 / 27 ∧
      ‖(unipotentAdjointMatrix (3 : ℚ_[3]) padicRankThreeMirabolicWeight.1).det‖ = 1 / 81 ∧
      ∃ (_ : MeasurableSpace (PosRootIndex 3 → ℚ_[3])) (_ : BorelSpace (PosRootIndex 3 → ℚ_[3]))
        (μ : Measure (PosRootIndex 3 → ℚ_[3])),
        μ.IsAddHaarMeasure ∧
          μ (TauCeti.integerBox ℚ_[3] (PosRootIndex 3)) = 1 ∧
          μ ((unipotentAdjointMatrix (3 : ℚ_[3]) padicRankThreeMirabolicWeight.1).mulVec ''
            TauCeti.integerBox ℚ_[3] (PosRootIndex 3)) = 1 / 81 := by
  have hrho : twoRhoPairing 3 padicRankThreeMirabolicWeight.1 = 4 := by
    dsimp [padicRankThreeMirabolicWeight]
    rw [twoRhoPairing_mirabolicCoweight]
    decide
  have hsum : (∑ i : Fin 3, padicRankThreeMirabolicWeight.1 i) = 3 := by
    dsimp [padicRankThreeMirabolicWeight]
    rw [sum_mirabolicCoweight]
    decide
  have hcast3 : (3 : ℚ_[3]) = ((3 : ℕ) : ℚ_[3]) := by norm_num
  have hdet_norm :
      ‖(diagTorusMatrix (3 : ℚ_[3]) padicRankThreeMirabolicWeight.1).det‖ = 1 / 27 := by
    rw [hcast3, norm_det_diagTorusMatrix_padic 3, coweightDetNorm, hsum]
    norm_num
  have hunip_norm :
      ‖(unipotentAdjointMatrix (3 : ℚ_[3]) padicRankThreeMirabolicWeight.1).det‖ = 1 / 81 := by
    rw [hcast3, norm_det_unipotentAdjointMatrix_padic 3, borelModulusReal, hrho]
    norm_num
  refine ⟨hrho, hdet_norm, hunip_norm, ?_⟩
  let ms : MeasurableSpace (PosRootIndex 3 → ℚ_[3]) := borel _
  have bs : BorelSpace (PosRootIndex 3 → ℚ_[3]) := ⟨rfl⟩
  let B : TopologicalSpace.PositiveCompacts (PosRootIndex 3 → ℚ_[3]) :=
    ⟨⟨TauCeti.integerBox ℚ_[3] (PosRootIndex 3), TauCeti.isCompact_integerBox⟩, by
      rw [TauCeti.isOpen_integerBox.interior_eq]
      exact ⟨0, by simp⟩⟩
  have hB3 : Measure.addHaarMeasure B (TauCeti.integerBox ℚ_[3] (PosRootIndex 3)) = 1 :=
    Measure.addHaarMeasure_self
  refine ⟨ms, bs, Measure.addHaarMeasure B, inferInstance, hB3, ?_⟩
  have hcoe3 : (((3 : 𝒪[ℚ_[3]]) : ℚ_[3])) = (3 : ℚ_[3]) :=
    map_ofNat (Subring.subtype 𝒪[ℚ_[3]]) 3
  have hsc := addHaar_image_unipotentAdjointMatrix (Measure.addHaarMeasure B)
    (TauCeti.Padic.irreducible_natCast_self 3) padicRankThreeMirabolicWeight
    (TauCeti.integerBox ℚ_[3] (PosRootIndex 3))
  simp only [Nat.cast_ofNat, hcoe3, Padic.natCard_residueField] at hsc
  rw [hsc, hB3, mul_one, borelModulusReal, hrho]
  norm_num
  simp

/-! ### 5. Sharpness and uniqueness of the JPSS `s - 1/2` mirabolic exponent shift -/

/-- Total degree of the fundamental coweight $\mu = (1, 0, \dots, 0)$ for $n \ge 1$. -/
theorem sum_pi_single_zero_one (n : ℕ) [NeZero n] :
    ∑ i : Fin n, (Pi.single 0 1 : Fin n → ℤ) i = 1 := by
  simp

/-- Exact real discrepancy formula on $\mu = (1, 0, \dots, 0)$: replacing $s - 1/2$ by
$s - \sigma$ multiplies the pure degree weight $q^{-s \sum_i \mu_i}$ by $q^{\sigma - 1/2}$. -/
theorem mirabolic_torus_discrepancy_real {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    (s sigma : ℝ) :
    borelHalfModulusReal q (mirabolicCoweight (Pi.single 0 1 : Fin n → ℤ)) *
        borelHalfModulusReal q (Pi.single 0 1 : Fin n → ℤ) *
        (borelModulusReal q (Pi.single 0 1 : Fin n → ℤ))⁻¹ *
        (coweightDetNorm q (Pi.single 0 1 : Fin n → ℤ)) ^ (s - sigma) =
      q ^ (sigma - 1 / 2) *
        q ^ (-s * (∑ i : Fin n, (Pi.single 0 1 : Fin n → ℤ) i : ℤ)) := by
  rw [borelHalfModulusReal_mirabolic_div hq]
  rw [← Real.rpow_add (coweightDetNorm_pos hq _)]
  rw [coweightDetNorm, sum_pi_single_zero_one]
  rw [← Real.rpow_mul hq.le, ← Real.rpow_add hq]
  congr 1
  push_cast
  ring

/-- Real-exponent sharpness of JPSS's $s - 1/2$ shift: for $n \ge 1$, $q > 1$,
$\mu = (1, 0, \dots, 0)$, and any $\sigma \neq 1/2$, the $\sigma$-shifted mirabolic torus weight
differs strictly from $q^{-s \sum_i \mu_i}$. -/
theorem mirabolic_torus_weight_ne_of_ne_half_real {n : ℕ} [NeZero n] {q : ℝ} (hq : 1 < q)
    (s : ℝ) {sigma : ℝ} (hsigma : sigma ≠ 1 / 2) :
    borelHalfModulusReal q (mirabolicCoweight (Pi.single 0 1 : Fin n → ℤ)) *
        borelHalfModulusReal q (Pi.single 0 1 : Fin n → ℤ) *
        (borelModulusReal q (Pi.single 0 1 : Fin n → ℤ))⁻¹ *
        (coweightDetNorm q (Pi.single 0 1 : Fin n → ℤ)) ^ (s - sigma) ≠
      q ^ (-s * (∑ i : Fin n, (Pi.single 0 1 : Fin n → ℤ) i : ℤ)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [mirabolic_torus_discrepancy_real hq_pos s sigma]
  intro heq
  have hbase_ne : q ^ (-s * (∑ i : Fin n, (Pi.single 0 1 : Fin n → ℤ) i : ℤ)) ≠ 0 :=
    (Real.rpow_pos_of_pos hq_pos _).ne'
  have hfac_eq_one : q ^ (sigma - 1 / 2) = 1 := by
    apply mul_right_cancel₀ hbase_ne
    rw [heq, one_mul]
  have hexp_zero : sigma - 1 / 2 = 0 := by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact (Real.rpow_lt_one_of_one_lt_of_neg hq hlt).ne hfac_eq_one
    · exact (Real.one_lt_rpow hq hgt).ne' hfac_eq_one
  exact hsigma (sub_eq_zero.mp hexp_zero)

/-- Exact complex discrepancy formula on $\mu = (1, 0, \dots, 0)$ for $s \in \mathbb{C}$ and
real shift parameter $\sigma \in \mathbb{R}$. -/
theorem mirabolic_torus_discrepancy {n : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q)
    (s : ℂ) (sigma : ℝ) :
    (borelHalfModulusReal q (mirabolicCoweight (Pi.single 0 1 : Fin n → ℤ)) : ℂ) *
        (borelHalfModulusReal q (Pi.single 0 1 : Fin n → ℤ) : ℂ) *
        (borelModulusReal q (Pi.single 0 1 : Fin n → ℤ) : ℂ)⁻¹ *
        (coweightDetNorm q (Pi.single 0 1 : Fin n → ℤ) : ℂ) ^ (s - (sigma : ℂ)) =
      ((q ^ (sigma - 1 / 2) : ℝ) : ℂ) *
        (q : ℂ) ^ (-s * (∑ i : Fin n, (Pi.single 0 1 : Fin n → ℤ) i : ℤ)) := by
  let mu : Fin n → ℤ := Pi.single 0 1
  have hreal : ((borelHalfModulusReal q (mirabolicCoweight mu) : ℂ) *
      (borelHalfModulusReal q mu : ℂ) * (borelModulusReal q mu : ℂ)⁻¹) =
      (coweightDetNorm q mu : ℂ) ^ ((1 : ℂ) / 2) := by
    have hdiv := congrArg (fun x : ℝ => (x : ℂ)) (borelHalfModulusReal_mirabolic_div hq mu)
    simp only [Complex.ofReal_mul, Complex.ofReal_inv] at hdiv
    rw [hdiv, Complex.ofReal_cpow (coweightDetNorm_pos hq mu).le]
    push_cast
    rfl
  have hdet_ne : (coweightDetNorm q mu : ℂ) ≠ 0 := by
    exact_mod_cast (coweightDetNorm_pos hq mu).ne'
  change ((borelHalfModulusReal q (mirabolicCoweight mu) : ℂ) *
      (borelHalfModulusReal q mu : ℂ) * (borelModulusReal q mu : ℂ)⁻¹) *
      (coweightDetNorm q mu : ℂ) ^ (s - (sigma : ℂ)) = _
  rw [hreal, ← Complex.cpow_add _ _ hdet_ne]
  rw [coweightDetNorm, ← Complex.cpow_mul_ofReal_nonneg hq.le]
  rw [Complex.ofReal_cpow hq.le (sigma - 1 / 2)]
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Complex.cpow_add _ _ hq_ne]
  congr 1
  dsimp [mu]
  rw [sum_pi_single_zero_one]
  push_cast
  ring

/-- **Uniqueness and Sharpness of the JPSS $s - 1/2$ Normalization**: for $n \ge 1$, $q > 1$,
$\mu = (1, 0, \dots, 0)$, any $s \in \mathbb{C}$, and any real exponent shift $\sigma \neq 1/2$,
the $\sigma$-shifted mirabolic torus weight is strictly unequal to $q^{-s \sum_i \mu_i}$. -/
theorem mirabolic_torus_weight_ne_of_ne_half {n : ℕ} [NeZero n] {q : ℝ} (hq : 1 < q)
    (s : ℂ) {sigma : ℝ} (hsigma : sigma ≠ 1 / 2) :
    (borelHalfModulusReal q (mirabolicCoweight (Pi.single 0 1 : Fin n → ℤ)) : ℂ) *
        (borelHalfModulusReal q (Pi.single 0 1 : Fin n → ℤ) : ℂ) *
        (borelModulusReal q (Pi.single 0 1 : Fin n → ℤ) : ℂ)⁻¹ *
        (coweightDetNorm q (Pi.single 0 1 : Fin n → ℤ) : ℂ) ^ (s - (sigma : ℂ)) ≠
      (q : ℂ) ^ (-s * (∑ i : Fin n, (Pi.single 0 1 : Fin n → ℤ) i : ℤ)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [mirabolic_torus_discrepancy hq_pos s sigma]
  intro heq
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hbase_ne :
      (q : ℂ) ^ (-s * (∑ i : Fin n, (Pi.single 0 1 : Fin n → ℤ) i : ℤ)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hq_ne]
    exact Complex.exp_ne_zero _
  have hfac_eq_one_c : ((q ^ (sigma - 1 / 2) : ℝ) : ℂ) = 1 := by
    apply mul_right_cancel₀ hbase_ne
    rw [heq, one_mul]
  have hfac_eq_one : q ^ (sigma - 1 / 2) = 1 := by
    exact_mod_cast hfac_eq_one_c
  have hexp_zero : sigma - 1 / 2 = 0 := by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · exact (Real.rpow_lt_one_of_one_lt_of_neg hq hlt).ne hfac_eq_one
    · exact (Real.one_lt_rpow hq hgt).ne' hfac_eq_one
  exact hsigma (sub_eq_zero.mp hexp_zero)

end Automorphic.IwasawaTorus
