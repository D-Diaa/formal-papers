module

public import PaperLib.Analysis.Spectral.DiscreteSchrodinger.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Gordon Potentials, Transfer Matrices, and Gordon's Lemma

Foundations for discrete 1D Gordon potentials on $\mathbb{Z}$, their periodic-difference
characterization, $\mathrm{SL}(2, \mathbb{C})$ Schrödinger transfer matrices and telescopic
product difference bounds, the Cayley–Hamilton four-step lower bound, Gordon's lemma on
recurrence solutions not lying in $\ell^2(\mathbb{Z}; \mathbb{C})$, purely continuous spectrum
consequences for `discreteSchrodingerPMap` and `discreteSchrodinger`, and concrete constant and
single-defect sharpness witnesses.

## Main definitions

- `PaperLib.JacobiOperator.IsGordonPotential`: discrete 1D Gordon potentials on $\mathbb{Z}$.
- `PaperLib.JacobiOperator.schrodingerTransfer`, `PaperLib.JacobiOperator.schrodingerTransferCLM`,
  `PaperLib.JacobiOperator.schrodingerState`, `PaperLib.JacobiOperator.finProd`:
  $\mathrm{SL}(2, \mathbb{C})$ transfer matrices, state vectors, and ordered finite products.

## Main results

- `PaperLib.JacobiOperator.isGordonPotential_iff_periodicDiff`,
  `PaperLib.JacobiOperator.IsGordonPotential.exists_periodicDiff`,
  `PaperLib.JacobiOperator.IsGordonPotential.bddRange`,
  `PaperLib.JacobiOperator.IsGordonPotential.of_periodic`.
- `PaperLib.JacobiOperator.det_schrodingerTransfer`,
  `PaperLib.JacobiOperator.schrodingerRec_iff_schrodingerTransferCLM`,
  `PaperLib.JacobiOperator.norm_finProd_sub_le`,
  `PaperLib.JacobiOperator.exists_zpow_norm_ge_half_of_isUnit`,
  `PaperLib.JacobiOperator.exists_zpow_norm_ge_half_of_cle`,
  `PaperLib.JacobiOperator.exists_zpow_norm_ge_half_periodic`.
- `PaperLib.JacobiOperator.gordon_frequently_norm_sq_ge`,
  `PaperLib.JacobiOperator.gordon_limsup_norm_sq_ge_fourth`,
  `PaperLib.JacobiOperator.gordon_limsup_real_norm_sq_ge_fourth`,
  `PaperLib.JacobiOperator.notMem_lp_of_isGordonPotential`,
  `PaperLib.JacobiOperator.discreteSchrodingerPMap_pointSpectrum_eq_empty_of_isGordonPotential`,
  `PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodingerPMap_of_isGordonPotential`,
  `PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodinger_of_isGordonPotential`.
- Base and sharpness witnesses:
  `PaperLib.JacobiOperator.isGordonPotential_const`,
  `PaperLib.JacobiOperator.isPurelyContinuousSpectrum_discreteSchrodinger_const`,
  `PaperLib.JacobiOperator.not_isPurelyContinuousSpectrum_single_defect`,
  `PaperLib.JacobiOperator.not_isPurelyContinuousSpectrum_discreteSchrodingerPMap_single_defect`,
  `PaperLib.JacobiOperator.not_isGordonPotential_single_defect`.

## References

- David Damanik and Jake Fillman, *One-Dimensional Ergodic Schrödinger Operators*, Graduate
  Studies in Mathematics **221**, Amer. Math. Soc., Providence, RI (2022),
  ISBN `978-1-4704-6540-7`, DOI `10.1090/gsm/221`.
- Joseph Avron and Barry Simon, *Singular continuous spectrum for a class of almost periodic
  Jacobi matrices*, Bull. Amer. Math. Soc. **6** (1982), 81–85,
  DOI `10.1090/s0273-0979-1982-14971-0`.
- David Damanik, *A version of Gordon's theorem for multi-dimensional Schrödinger operators*,
  Trans. Amer. Math. Soc. **356** (2003), 495–507, DOI `10.1090/s0002-9947-03-03442-1`.
-/

public section

noncomputable section

open Filter JacobiOperator MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Topology

namespace PaperLib.JacobiOperator

/-! ### Gordon Potentials and Periodic-Difference Characterization -/

/-- A potential $V : \mathbb{Z} \to \mathbb{R}$ is a *Gordon potential* if it is bounded and
admits uniformly bounded periodic approximations $V_m$ of periods $T_m \to \infty$ satisfying
$|V_m(n) - V(n)| \le C m^{-T_m}$ on $[-2T_m, 2T_m]$ for all $m \ge 1$. -/
def IsGordonPotential (V : ℤ → ℝ) : Prop :=
  (∃ M : ℝ, ∀ n : ℤ, |V n| ≤ M) ∧
    ∃ (V_approx : ℕ → ℤ → ℝ) (T : ℕ → ℕ),
      (∀ m ≥ 1, 0 < T m ∧ ∀ n : ℤ, V_approx m (n + T m) = V_approx m n) ∧
        Tendsto T atTop atTop ∧
        (∃ B : ℝ, ∀ m ≥ 1, ∀ n : ℤ, |V_approx m n| ≤ B) ∧
        ∃ C > 0, ∀ m ≥ 1, ∀ n : ℤ, |n| ≤ 2 * (T m : ℤ) →
          |V_approx m n - V n| ≤ C * (m : ℝ) ^ (-(T m : ℤ))

/-- Definitional characterization of `IsGordonPotential`. -/
theorem isGordonPotential_def (V : ℤ → ℝ) :
    IsGordonPotential V =
      ((∃ M : ℝ, ∀ n : ℤ, |V n| ≤ M) ∧
        ∃ (V_approx : ℕ → ℤ → ℝ) (T : ℕ → ℕ),
          (∀ m ≥ 1, 0 < T m ∧ ∀ n : ℤ, V_approx m (n + T m) = V_approx m n) ∧
            Tendsto T atTop atTop ∧
            (∃ B : ℝ, ∀ m ≥ 1, ∀ n : ℤ, |V_approx m n| ≤ B) ∧
            ∃ C > 0, ∀ m ≥ 1, ∀ n : ℤ, |n| ≤ 2 * (T m : ℤ) →
              |V_approx m n - V n| ≤ C * (m : ℝ) ^ (-(T m : ℤ))) := by rfl

/-- Characterization of `IsGordonPotential`. -/
@[grind =]
theorem isGordonPotential_iff (V : ℤ → ℝ) :
    IsGordonPotential V ↔
      (∃ M : ℝ, ∀ n : ℤ, |V n| ≤ M) ∧
        ∃ (V_approx : ℕ → ℤ → ℝ) (T : ℕ → ℕ),
          (∀ m ≥ 1, 0 < T m ∧ ∀ n : ℤ, V_approx m (n + T m) = V_approx m n) ∧
            Tendsto T atTop atTop ∧
            (∃ B : ℝ, ∀ m ≥ 1, ∀ n : ℤ, |V_approx m n| ≤ B) ∧
            ∃ C > 0, ∀ m ≥ 1, ∀ n : ℤ, |n| ≤ 2 * (T m : ℤ) →
              |V_approx m n - V n| ≤ C * (m : ℝ) ^ (-(T m : ℤ)) := Iff.rfl

/-- Every Gordon potential has bounded range on $\mathbb{Z}$. -/
theorem IsGordonPotential.bddRange {V : ℤ → ℝ} (hV : IsGordonPotential V) :
    ∃ M : ℝ, ∀ n : ℤ, |V n| ≤ M := hV.1

private lemma periodic_add_nat_mul {W : ℤ → ℝ} {p : ℕ} (hper : ∀ n : ℤ, W (n + p) = W n)
    (k : ℕ) (n : ℤ) : W (n + ((k * p : ℕ) : ℤ)) = W n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_mul, Nat.one_mul, Nat.cast_add, ← add_assoc, hper, ih]

private lemma periodic_add_int_mul {W : ℤ → ℝ} {p : ℤ} (hper : ∀ n : ℤ, W (n + p) = W n)
    (k : ℤ) (n : ℤ) : W (n + k * p) = W n := by
  have hsub : ∀ m : ℤ, W (m - p) = W m := fun m ↦ by
    have h := hper (m - p); rw [sub_add_cancel] at h; exact h.symm
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · induction m with | zero => simp | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, hper, ih]
  · induction m with | zero => simp | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, neg_add, add_mul, neg_one_mul, ← add_assoc,
        ← sub_eq_add_neg, hsub, ih]

/-- Every bounded periodic potential on $\mathbb{Z}$ is a Gordon potential. -/
theorem IsGordonPotential.of_periodic {V : ℤ → ℝ} {p : ℕ} (hp : 0 < p)
    (hper : ∀ n : ℤ, V (n + p) = V n) (hbdd : ∃ M : ℝ, ∀ n : ℤ, |V n| ≤ M) :
    IsGordonPotential V := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨⟨M, hM⟩, (fun _ n ↦ V n), (fun m ↦ m * p), fun m hm ↦
    ⟨Nat.mul_pos (by omega) hp, fun n ↦ periodic_add_nat_mul hper m n⟩, ?_,
    ⟨M, fun _ _ n ↦ hM n⟩, 1, one_pos, fun m hm n _ ↦ ?_⟩
  · rw [tendsto_atTop_atTop]; exact fun b ↦ ⟨b, fun a ha ↦ ha.trans (Nat.le_mul_of_pos_right a hp)⟩
  · rw [sub_self, abs_zero, one_mul]; positivity

private lemma emod_sub_one_add_one {Q n : ℤ} (c : ℤ) (hlo : 1 ≤ n - c * Q)
    (hhi : n - c * Q ≤ Q) : ((n - 1) % Q) + 1 = n - c * Q := by
  rw [show n - 1 = (n - c * Q - 1) + Q * c by ring, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Two-way periodic-difference characterization of Gordon potentials: a bounded potential
$V : \mathbb{Z} \to \mathbb{R}$ is a Gordon potential if and only if there exist positive integers
$q_m \to \infty$ and $C > 0$ controlling $|V(n) - V(n + q_m)|$, $|V(n) - V(n - q_m)|$,
$|V(n) - V(n - 2 q_m)|$ for $1 \le n \le q_m$, and $|V(q_m) - V(-2 q_m)|$ by $C m^{-q_m}$. -/
theorem isGordonPotential_iff_periodicDiff (V : ℤ → ℝ) :
    IsGordonPotential V ↔
      (∃ M : ℝ, ∀ n : ℤ, |V n| ≤ M) ∧
        ∃ (q : ℕ → ℕ) (C : ℝ), (∀ m ≥ 1, 0 < q m) ∧ Tendsto q atTop atTop ∧ 0 < C ∧
          ∀ m ≥ 1,
            (∀ n : ℤ, 1 ≤ n → n ≤ (q m : ℤ) →
              |V n - V (n + (q m : ℤ))| ≤ C * (m : ℝ) ^ (-(q m : ℤ)) ∧
                |V n - V (n - (q m : ℤ))| ≤ C * (m : ℝ) ^ (-(q m : ℤ)) ∧
                |V n - V (n - 2 * (q m : ℤ))| ≤ C * (m : ℝ) ^ (-(q m : ℤ))) ∧
            |V (q m : ℤ) - V (-2 * (q m : ℤ))| ≤ C * (m : ℝ) ^ (-(q m : ℤ)) := by
  constructor
  · rintro ⟨hbdd, V_approx, T, hT_per, hT_tend, _, C, hC, happrox⟩
    refine ⟨hbdd, T, 2 * C, fun m hm ↦ (hT_per m hm).1, hT_tend, by positivity, fun m hm ↦ ?_⟩
    have hper := (hT_per m hm).2
    have hTpos : (0 : ℤ) < (T m : ℤ) := Int.natCast_pos.mpr (hT_per m hm).1
    have hdiff_shift : ∀ x y : ℤ, |x| ≤ 2 * (T m : ℤ) → |y| ≤ 2 * (T m : ℤ) →
        V_approx m x = V_approx m y → |V x - V y| ≤ (2 * C) * (m : ℝ) ^ (-(T m : ℤ)) := by
      intro x y hx hy heq
      have h1 : |V x - V y| = |(V x - V_approx m x) + (V_approx m y - V y)| := by rw [heq]; ring_nf
      have h2 := (abs_add_le (V x - V_approx m x) (V_approx m y - V y)).trans_eq
        (by rw [abs_sub_comm (V x)])
      linarith [h1, h2, happrox m hm x hx, happrox m hm y hy]
    refine ⟨fun n hn1 hnQ ↦ ⟨
      hdiff_shift n (n + (T m : ℤ)) (by rw [abs_le]; constructor <;> omega)
        (by rw [abs_le]; constructor <;> omega) (hper n).symm,
      hdiff_shift n (n - (T m : ℤ)) (by rw [abs_le]; constructor <;> omega)
        (by rw [abs_le]; constructor <;> omega)
        (by simpa [sub_eq_add_neg] using (periodic_add_int_mul hper (-1) n).symm),
      hdiff_shift n (n - 2 * (T m : ℤ)) (by rw [abs_le]; constructor <;> omega)
        (by rw [abs_le]; constructor <;> omega) (by
          have h := periodic_add_int_mul hper (-2) n
          rw [show n + (-2 : ℤ) * (T m : ℤ) = n - 2 * (T m : ℤ) by ring] at h; exact h.symm)⟩,
      hdiff_shift (T m : ℤ) (-2 * (T m : ℤ)) (by rw [abs_le]; constructor <;> omega)
        (by rw [abs_le]; constructor <;> omega) (by
          have h := periodic_add_int_mul hper (-3) (T m : ℤ)
          rw [show (T m : ℤ) + (-3 : ℤ) * (T m : ℤ) = -2 * (T m : ℤ) by ring] at h; exact h.symm)⟩
  · rintro ⟨⟨M, hM⟩, q, C, hq_pos, hq_tend, hC, hdiff⟩
    let V_approx : ℕ → ℤ → ℝ := fun m n ↦ if m = 0 then 0 else V (((n - 1) % (q m : ℤ)) + 1)
    refine ⟨⟨M, hM⟩, V_approx, q, fun m hm ↦ ⟨hq_pos m hm, fun n ↦ ?_⟩, hq_tend,
      ⟨M, fun m hm n ↦ ?_⟩, C, hC, fun m hm n hn ↦ ?_⟩
    · simp only [V_approx, show m ≠ 0 by omega, ↓reduceIte]
      rw [show n + (q m : ℤ) - 1 = (n - 1) + (q m : ℤ) by ring, Int.add_emod_right]
    · simp only [V_approx, show m ≠ 0 by omega, ↓reduceIte]; exact hM _
    · have hQ : (0 : ℤ) < (q m : ℤ) := Int.natCast_pos.mpr (hq_pos m hm)
      have hn_le : -(2 * (q m : ℤ)) ≤ n ∧ n ≤ 2 * (q m : ℤ) := abs_le.mp hn
      simp only [V_approx, show m ≠ 0 by omega, ↓reduceIte]
      by_cases h1 : (q m : ℤ) + 1 ≤ n
      · rw [emod_sub_one_add_one 1 (by omega) (by omega), one_mul]
        simpa [show n - (q m : ℤ) + (q m : ℤ) = n by omega] using
          ((hdiff m hm).1 (n - (q m : ℤ)) (by omega) (by omega)).1
      · by_cases h2 : 1 ≤ n
        · rw [emod_sub_one_add_one 0 (by omega) (by omega), zero_mul, sub_zero, sub_self,
            abs_zero]; positivity
        · by_cases h3 : 1 - (q m : ℤ) ≤ n
          · rw [emod_sub_one_add_one (-1) (by omega) (by omega), neg_one_mul, sub_neg_eq_add]
            simpa [show n + (q m : ℤ) - (q m : ℤ) = n by omega] using
              ((hdiff m hm).1 (n + (q m : ℤ)) (by omega) (by omega)).2.1
          · by_cases h4 : 1 - 2 * (q m : ℤ) ≤ n
            · rw [emod_sub_one_add_one (-2) (by omega) (by omega),
                show (-2 : ℤ) * (q m : ℤ) = -(2 * (q m : ℤ)) by ring, sub_neg_eq_add]
              simpa [show n + 2 * (q m : ℤ) - 2 * (q m : ℤ) = n by omega] using
                ((hdiff m hm).1 (n + 2 * (q m : ℤ)) (by omega) (by omega)).2.2
            · obtain rfl : n = -2 * (q m : ℤ) := by omega
              rw [emod_sub_one_add_one (-3) (by omega) (by omega),
                show -2 * (q m : ℤ) - -3 * (q m : ℤ) = (q m : ℤ) by ring]
              exact (hdiff m hm).2

/-- Forward periodic-difference bound for any Gordon potential. -/
theorem IsGordonPotential.exists_periodicDiff {V : ℤ → ℝ} (hV : IsGordonPotential V) :
    ∃ (q : ℕ → ℕ) (C : ℝ), (∀ m ≥ 1, 0 < q m) ∧ Tendsto q atTop atTop ∧ 0 < C ∧
      ∀ m ≥ 1, ∀ n : ℤ, 1 ≤ n → n ≤ (q m : ℤ) →
        |V n - V (n + (q m : ℤ))| ≤ C * (m : ℝ) ^ (-(q m : ℤ)) ∧
          |V n - V (n - (q m : ℤ))| ≤ C * (m : ℝ) ^ (-(q m : ℤ)) := by
  obtain ⟨_, q, C, hq_pos, hq_tend, hC, hdiff⟩ := (isGordonPotential_iff_periodicDiff V).mp hV
  exact ⟨q, C, hq_pos, hq_tend, hC, fun m hm n hn1 hn2 ↦
    ⟨((hdiff m hm).1 n hn1 hn2).1, ((hdiff m hm).1 n hn1 hn2).2.1⟩⟩

/-! ### Transfer Matrices, Telescopic Difference Bounds, and Cayley–Hamilton Bound -/

/-- One-step discrete Schrödinger transfer matrix
$\begin{pmatrix} 0 & 1 \\ -1 & E - V(n) \end{pmatrix}$ advancing $(\psi(n-1), \psi(n))$ to
$(\psi(n), \psi(n+1))$. -/
def schrodingerTransfer (V : ℤ → ℝ) (E : ℂ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![-1, E - (V n : ℂ)]]

/-- Definitional equality for `schrodingerTransfer`. -/
lemma schrodingerTransfer_def (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransfer V E n = Matrix.of ![![0, 1], ![-1, E - (V n : ℂ)]] := by rfl

@[simp, grind =] lemma schrodingerTransfer_apply_zero_zero (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransfer V E n 0 0 = 0 := by rfl

@[simp, grind =] lemma schrodingerTransfer_apply_zero_one (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransfer V E n 0 1 = 1 := by rfl

@[simp, grind =] lemma schrodingerTransfer_apply_one_zero (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransfer V E n 1 0 = -1 := by rfl

@[simp, grind =] lemma schrodingerTransfer_apply_one_one (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransfer V E n 1 1 = E - (V n : ℂ) := by rfl

/-- The determinant of `schrodingerTransfer V E n` is `1`. -/
@[simp] theorem det_schrodingerTransfer (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    (schrodingerTransfer V E n).det = 1 := by rw [Matrix.det_fin_two]; simp

private def schrodingerTransferInv (V : ℤ → ℝ) (E : ℂ) (n : ℤ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![E - (V n : ℂ), -1], ![1, 0]]

private lemma schrodingerTransfer_mul_inv (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransfer V E n * schrodingerTransferInv V E n = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, schrodingerTransferInv]

private lemma inv_mul_schrodingerTransfer (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransferInv V E n * schrodingerTransfer V E n = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, schrodingerTransferInv]

/-- Every one-step discrete Schrödinger transfer matrix `schrodingerTransfer V E n` is a unit. -/
theorem isUnit_schrodingerTransfer (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    IsUnit (schrodingerTransfer V E n) :=
  ⟨⟨schrodingerTransfer V E n, schrodingerTransferInv V E n,
    schrodingerTransfer_mul_inv V E n, inv_mul_schrodingerTransfer V E n⟩, rfl⟩

/-- Continuous linear operator on `EuclideanSpace ℂ (Fin 2)` induced by
`schrodingerTransfer V E n`. -/
def schrodingerTransferCLM (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (schrodingerTransfer V E n)

/-- Definitional equality for `schrodingerTransferCLM`. -/
lemma schrodingerTransferCLM_def (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransferCLM V E n =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (schrodingerTransfer V E n) := by rfl

/-- Coordinate evaluation of `schrodingerTransferCLM V E n`. -/
@[simp, grind =]
theorem schrodingerTransferCLM_apply (V : ℤ → ℝ) (E : ℂ) (n : ℤ)
    (x : EuclideanSpace ℂ (Fin 2)) :
    schrodingerTransferCLM V E n x =
      WithLp.toLp 2 ![x 1, -x 0 + (E - (V n : ℂ)) * x 1] := by
  rw [schrodingerTransferCLM_def]; ext i; rw [Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> simp [Fin.sum_univ_two]

private def schrodingerTransferInvCLM (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (schrodingerTransferInv V E n)

private lemma schrodingerTransferInvCLM_apply (V : ℤ → ℝ) (E : ℂ) (n : ℤ)
    (x : EuclideanSpace ℂ (Fin 2)) :
    schrodingerTransferInvCLM V E n x =
      WithLp.toLp 2 ![(E - (V n : ℂ)) * x 0 - x 1, x 0] := by
  ext i
  change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (schrodingerTransferInv V E n) x) i = _
  rw [Matrix.toEuclideanCLM_apply_apply]
  fin_cases i <;> simp [schrodingerTransferInv, Fin.sum_univ_two, sub_eq_add_neg]

private lemma schrodingerTransferCLM_mul_inv (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransferCLM V E n * schrodingerTransferInvCLM V E n = 1 := by
  rw [schrodingerTransferCLM_def, schrodingerTransferInvCLM, ← map_mul,
    schrodingerTransfer_mul_inv, map_one]

private lemma inv_mul_schrodingerTransferCLM (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    schrodingerTransferInvCLM V E n * schrodingerTransferCLM V E n = 1 := by
  rw [schrodingerTransferCLM_def, schrodingerTransferInvCLM, ← map_mul,
    inv_mul_schrodingerTransfer, map_one]

/-- Every `schrodingerTransferCLM V E n` is a unit in the algebra of continuous linear operators on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isUnit_schrodingerTransferCLM (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    IsUnit (schrodingerTransferCLM V E n) := by
  rw [schrodingerTransferCLM_def]
  exact (isUnit_schrodingerTransfer V E n).map
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toRingHom

/-- Two-component state vector $(\psi(n), \psi(n+1)) \in \mathbb{C}^2$ of a sequence
$\psi : \mathbb{Z} \to \mathbb{C}$. -/
def schrodingerState (ψ : ℤ → ℂ) (n : ℤ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![ψ n, ψ (n + 1)]

/-- Definitional equality for `schrodingerState`. -/
lemma schrodingerState_def (ψ : ℤ → ℂ) (n : ℤ) :
    schrodingerState ψ n = WithLp.toLp 2 ![ψ n, ψ (n + 1)] := by rfl

@[simp, grind =] lemma schrodingerState_apply_zero (ψ : ℤ → ℂ) (n : ℤ) :
    schrodingerState ψ n 0 = ψ n := by rfl

@[simp, grind =] lemma schrodingerState_apply_one (ψ : ℤ → ℂ) (n : ℤ) :
    schrodingerState ψ n 1 = ψ (n + 1) := by rfl

/-- Squared Euclidean norm of `schrodingerState ψ n`. -/
theorem norm_sq_schrodingerState (ψ : ℤ → ℂ) (n : ℤ) :
    ‖schrodingerState ψ n‖ ^ 2 = ‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, schrodingerState_apply_zero, schrodingerState_apply_one]; ring

/-- Exact equivalence between the discrete Schrödinger eigenvalue recurrence
$\psi(n+1) + \psi(n-1) + V(n)\psi(n) = E \psi(n)$ and the one-step transfer propagation
`schrodingerState ψ n = schrodingerTransferCLM V E n (schrodingerState ψ (n - 1))`. -/
theorem schrodingerRec_iff_schrodingerTransferCLM (V : ℤ → ℝ) (E : ℂ) (ψ : ℤ → ℂ) :
    (∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n) ↔
      ∀ n : ℤ, schrodingerState ψ n =
        schrodingerTransferCLM V E n (schrodingerState ψ (n - 1)) := by
  refine forall_congr' fun n ↦ ?_
  rw [PiLp.ext_iff, Fin.forall_fin_two, schrodingerTransferCLM_apply]
  simp only [Fin.isValue, schrodingerState_apply_zero, schrodingerState_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, show n - 1 + 1 = n by omega, true_and]
  constructor <;> intro h <;> linear_combination h

/-- Ordered product `f (n - 1) * ... * f 0` of a `Fin n`-indexed family in a monoid. -/
def finProd {R : Type*} [Monoid R] : ∀ {n : ℕ}, (Fin n → R) → R
  | 0, _ => 1
  | _ + 1, f => f (Fin.last _) * finProd (fun i ↦ f i.castSucc)

@[simp, grind =] lemma finProd_zero {R : Type*} [Monoid R] (f : Fin 0 → R) :
    finProd f = 1 := by rfl

@[simp, grind =] lemma finProd_succ {R : Type*} [Monoid R] {n : ℕ} (f : Fin (n + 1) → R) :
    finProd f = f (Fin.last n) * finProd (fun i ↦ f i.castSucc) := by rfl

/-- Definitional characterization of `finProd`. -/
lemma finProd_def {R : Type*} [Monoid R] {n : ℕ} (f : Fin n → R) :
    finProd f = match n, f with
      | 0, _ => 1
      | _ + 1, g => g (Fin.last _) * finProd (fun i ↦ g i.castSucc) := by cases n <;> rfl

private lemma isUnit_finProd {R : Type*} [Monoid R] :
    ∀ {n : ℕ} (f : Fin n → R), (∀ i, IsUnit (f i)) → IsUnit (finProd f)
  | 0, _, _ => isUnit_one
  | _ + 1, f, hf => (hf (Fin.last _)).mul
      (isUnit_finProd (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc))

private lemma norm_finProd_le {R : Type*} [NormedRing R] {M : ℝ} (hM : 0 ≤ M) :
    ∀ {n : ℕ}, 0 < n → ∀ A : Fin n → R, (∀ i : Fin n, ‖A i‖ ≤ M) → ‖finProd A‖ ≤ M ^ n
  | 0, hn, _, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, A, hA => by simp [finProd, hA 0]
  | n + 2, _, A, hA => by
    rw [finProd_succ A, pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul (hA (Fin.last _))
      (norm_finProd_le hM (Nat.succ_pos n) _ fun i ↦ hA i.castSucc) (norm_nonneg _) hM)

/-- Telescopic operator-product difference bound (`Aux1`): if `‖A i‖ ≤ M`, `‖B i‖ ≤ M`, and
`‖A i - B i‖ ≤ δ` for every `i : Fin n`, then
`‖finProd A - finProd B‖ ≤ (n : ℝ) * M ^ (n - 1) * δ`. -/
theorem norm_finProd_sub_le {R : Type*} [NormedRing R] {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    ∀ {n : ℕ} (A B : Fin n → R),
      (∀ i : Fin n, ‖A i‖ ≤ M) → (∀ i : Fin n, ‖B i‖ ≤ M) →
      (∀ i : Fin n, ‖A i - B i‖ ≤ δ) → ‖finProd A - finProd B‖ ≤ (n : ℝ) * M ^ (n - 1) * δ
  | 0, _, _, _, _, _ => by simp
  | 1, A, B, _, _, hAB => by simpa [finProd] using hAB 0
  | n + 2, A, B, hA, hB, hAB => by
    rw [finProd_succ A, finProd_succ B]
    have hsplit : A (Fin.last (n + 1)) * finProd (fun i ↦ A i.castSucc) -
        B (Fin.last (n + 1)) * finProd (fun i ↦ B i.castSucc) =
        (A (Fin.last (n + 1)) - B (Fin.last (n + 1))) * finProd (fun i ↦ A i.castSucc) +
          B (Fin.last (n + 1)) *
            (finProd (fun i ↦ A i.castSucc) - finProd (fun i ↦ B i.castSucc)) := by
      rw [sub_mul, mul_sub]; abel
    have h1 : ‖(A (Fin.last (n + 1)) - B (Fin.last (n + 1))) *
        finProd (fun i ↦ A i.castSucc)‖ ≤ δ * M ^ (n + 1) :=
      (norm_mul_le _ _).trans (mul_le_mul (hAB (Fin.last _))
        (norm_finProd_le hM (Nat.succ_pos n) _ fun i ↦ hA i.castSucc) (norm_nonneg _) hδ)
    have h2 : ‖B (Fin.last (n + 1)) *
        (finProd (fun i ↦ A i.castSucc) - finProd (fun i ↦ B i.castSucc))‖ ≤
          M * (((n + 1 : ℕ) : ℝ) * M ^ n * δ) :=
      (norm_mul_le _ _).trans (mul_le_mul (hB (Fin.last _))
        (norm_finProd_sub_le hM hδ _ _ (fun i ↦ hA i.castSucc) (fun i ↦ hB i.castSucc)
          (fun i ↦ hAB i.castSucc)) (norm_nonneg _) hM)
    rw [hsplit]; refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    change δ * M ^ (n + 1) + M * (↑(n + 1) * M ^ n * δ) = ↑(n + 2) * M ^ (n + 1) * δ
    push_cast; rw [pow_succ']; ring

private lemma schrodingerState_add_natCast {V : ℤ → ℝ} {E : ℂ} {ψ : ℤ → ℂ}
    (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n) (m : ℤ) :
    ∀ k : ℕ, schrodingerState ψ (m + k) =
      finProd (fun i : Fin k ↦ schrodingerTransferCLM V E (m + (i : ℕ) + 1)) (schrodingerState ψ m)
  | 0 => by simp
  | k + 1 => by
    rw [finProd_succ]
    change _ = schrodingerTransferCLM V E (m + ((Fin.last k : ℕ) : ℤ) + 1)
      (finProd (fun i : Fin k ↦ schrodingerTransferCLM V E (m + (i.castSucc : ℕ) + 1))
        (schrodingerState ψ m))
    simp only [Fin.val_castSucc, Fin.val_last]; rw [← schrodingerState_add_natCast hψ m k]
    have hrec := (schrodingerRec_iff_schrodingerTransferCLM V E ψ).mp hψ (m + (k : ℤ) + 1)
    rw [show m + (k : ℤ) + 1 - 1 = m + (k : ℤ) by omega] at hrec
    rw [show m + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) + 1 by push_cast; ring]; exact hrec

private lemma schrodingerState_sub_natCast {V : ℤ → ℝ} {E : ℂ} {ψ : ℤ → ℂ}
    (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n) (m : ℤ) :
    ∀ k : ℕ, schrodingerState ψ (m - k) =
      finProd (fun i : Fin k ↦ schrodingerTransferInvCLM V E (m - (i : ℕ))) (schrodingerState ψ m)
  | 0 => by simp
  | k + 1 => by
    rw [finProd_succ]
    change _ = schrodingerTransferInvCLM V E (m - ((Fin.last k : ℕ) : ℤ))
      (finProd (fun i : Fin k ↦ schrodingerTransferInvCLM V E (m - (i.castSucc : ℕ)))
        (schrodingerState ψ m))
    simp only [Fin.val_castSucc, Fin.val_last]; rw [← schrodingerState_sub_natCast hψ m k]
    have hrec := (schrodingerRec_iff_schrodingerTransferCLM V E ψ).mp hψ (m - (k : ℤ))
    have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      T (schrodingerState ψ (m - (k : ℤ) - 1))) (inv_mul_schrodingerTransferCLM V E (m - (k : ℤ)))
    rw [mul_apply_eq_comp, one_apply_eq_self, ← hrec] at happ
    rw [show m - ((k + 1 : ℕ) : ℤ) = m - (k : ℤ) - 1 by omega]; exact happ.symm

private lemma exists_half_le_of_smul_eq_add {r c₁ c₂ : ℂ} {x v w : EuclideanSpace ℂ (Fin 2)}
    (hx : ‖x‖ = 1) (hr : 1 ≤ ‖r‖) (hc₁ : ‖c₁‖ ≤ ‖r‖) (hc₂ : ‖c₂‖ ≤ ‖r‖)
    (heq : r • x = c₁ • v + c₂ • w) : 1 / 2 ≤ ‖v‖ ∨ 1 / 2 ≤ ‖w‖ := by
  have hnorm : ‖r‖ ≤ ‖r‖ * ‖v‖ + ‖r‖ * ‖w‖ := by
    calc ‖r‖ = ‖c₁ • v + c₂ • w‖ := by rw [← heq, norm_smul, hx, mul_one]
      _ ≤ ‖c₁‖ * ‖v‖ + ‖c₂‖ * ‖w‖ := (norm_add_le _ _).trans_eq (by simp only [norm_smul])
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hc₂ (norm_nonneg _))
  have h1 : 1 ≤ ‖v‖ + ‖w‖ := by nlinarith
  by_cases hv : 1 / 2 ≤ ‖v‖
  · exact Or.inl hv
  · exact Or.inr (by linarith)

/-- Cayley–Hamilton four-step lower bound (`Aux2`) for any unit continuous linear operator `B` on
`EuclideanSpace ℂ (Fin 2)` and any unit vector `x`:
`max_{a ∈ {1, 2, -1, -2}} ‖(B ^ a) x‖ ≥ 1 / 2`. -/
theorem exists_zpow_norm_ge_half_of_isUnit
    {B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} (hB : IsUnit B)
    {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    ∃ a : ℤ, (a = 1 ∨ a = 2 ∨ a = -1 ∨ a = -2) ∧
      (1 / 2 : ℝ) ≤ ‖((hB.unit ^ a :
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) x‖ := by
  let u := hB.unit
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm B
  have hMB : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M = B :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply B
  have hch := M.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two] at hch
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at hch
  have hchB : B ^ 2 - M.trace • B + M.det •
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 := by
    simpa [map_add, map_sub, map_mul, map_pow, map_smul, map_one, hMB, smul_mul_assoc] using
      congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hch
  let op (k : ℤ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (u ^ k : _ˣ)
  have hB1 : op 1 = B := by simp [op, u]
  have hB2 : op 2 = B ^ 2 := by rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl]; simp [op, u]
  have hmul_eval : ∀ a b : ℤ, op a (op b x) = op (a + b) x := fun a b ↦ by
    change ((u ^ a : _ˣ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
        (((u ^ b : _ˣ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) x) =
      ((u ^ (a + b) : _ˣ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) x
    rw [zpow_add, Units.val_mul, mul_apply_eq_comp]
  have hop0 : op 0 x = x := by
    change ((u ^ (0 : ℤ) : _ˣ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) x = x
    simp
  have hev_at : ∀ z : EuclideanSpace ℂ (Fin 2), (B ^ 2) z - M.trace • B z + M.det • z = 0 :=
    fun z ↦ by
      simpa using congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T z)
        hchB
  by_cases h1 : ‖M.trace‖ ≤ 1 ∧ ‖M.det‖ ≤ 1
  · have hev := hev_at (op (-2) x)
    rw [← hB2, ← hB1, hmul_eval 2 (-2), hmul_eval 1 (-2), show (2 : ℤ) + (-2 : ℤ) = 0 by ring,
      hop0, show (1 : ℤ) + (-2 : ℤ) = -1 by ring] at hev
    have hsm : (1 : ℂ) • x = M.trace • op (-1) x + (-M.det) • op (-2) x := by
      rw [← sub_eq_zero, ← hev]; module
    rcases exists_half_le_of_smul_eq_add hx (by norm_num) (by simpa using h1.1)
      (by simpa using h1.2) hsm with h | h
    · exact ⟨-1, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · exact ⟨-2, Or.inr (Or.inr (Or.inr rfl)), h⟩
  · by_cases h2 : ‖M.det‖ ≤ ‖M.trace‖
    · have ht_gt : 1 < ‖M.trace‖ := by
        by_contra hle; exact h1 ⟨not_lt.mp hle, h2.trans (not_lt.mp hle)⟩
      have hev := hev_at (op (-1) x)
      rw [← hB2, ← hB1, hmul_eval 2 (-1), hmul_eval 1 (-1),
        show (2 : ℤ) + (-1 : ℤ) = 1 by ring, show (1 : ℤ) + (-1 : ℤ) = 0 by ring, hop0] at hev
      have hsm : M.trace • x = (1 : ℂ) • op 1 x + M.det • op (-1) x := by
        refine sub_eq_zero.mp ?_
        calc M.trace • x - ((1 : ℂ) • op 1 x + M.det • op (-1) x)
            = -(op 1 x - M.trace • x + M.det • op (-1) x) := by module
          _ = 0 := by rw [hev, neg_zero]
      rcases exists_half_le_of_smul_eq_add hx ht_gt.le (by simpa using ht_gt.le) h2 hsm with h | h
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨-1, Or.inr (Or.inr (Or.inl rfl)), h⟩
    · have hd_lt : ‖M.trace‖ < ‖M.det‖ := not_le.mp h2
      have hd_gt : 1 < ‖M.det‖ := by
        by_contra hle; exact h1 ⟨(hd_lt.trans_le (not_lt.mp hle)).le, not_lt.mp hle⟩
      have hev := hev_at x; rw [← hB2, ← hB1] at hev
      have hsm : M.det • x = M.trace • op 1 x + (-1 : ℂ) • op 2 x := by
        rw [← sub_eq_zero, ← hev]; module
      rcases exists_half_le_of_smul_eq_add hx hd_gt.le hd_lt.le (by simpa using hd_gt.le) hsm
        with h | h
      · exact ⟨1, Or.inl rfl, h⟩
      · exact ⟨2, Or.inr (Or.inl rfl), h⟩

/-- Cayley–Hamilton four-step lower bound for any continuous linear automorphism `B` of
`EuclideanSpace ℂ (Fin 2)` and any unit vector `x`. -/
theorem exists_zpow_norm_ge_half_of_cle
    (B : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2))
    {x : EuclideanSpace ℂ (Fin 2)} (hx : ‖x‖ = 1) :
    ∃ a : ℤ, (a = 1 ∨ a = 2 ∨ a = -1 ∨ a = -2) ∧ (1 / 2 : ℝ) ≤ ‖(B ^ a) x‖ := by
  let e := ContinuousLinearEquiv.unitsEquiv ℂ (EuclideanSpace ℂ (Fin 2))
  have hB : IsUnit (B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := ⟨e.symm B, rfl⟩
  obtain ⟨a, ha, hnorm⟩ := exists_zpow_norm_ge_half_of_isUnit hB hx
  refine ⟨a, ha, ?_⟩
  have heq : (e.symm B ^ a : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))ˣ) =
      e.symm (B ^ a) := (map_zpow e.symm B a).symm
  have hunit : hB.unit = e.symm B := Units.ext hB.unit_spec
  rwa [hunit, heq] at hnorm

private lemma int_step_induction {P : ℤ → Prop} (h0 : P 0)
    (hsucc : ∀ n : ℤ, P n → P (n + 1)) (hpred : ∀ n : ℤ, P n → P (n - 1)) (n : ℤ) : P n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · induction k with | zero => exact h0 | succ k ih => simpa using hsucc k ih
  · induction k with | zero => simpa using h0 | succ k ih =>
      simpa [Nat.cast_add, Nat.cast_one, sub_eq_add_neg, add_comm, add_left_comm] using
        hpred (-(k : ℤ)) ih

/-- Specialization of the Cayley–Hamilton lower bound (`Aux2`) to any periodic discrete
Schrödinger recurrence solution: if `W` is `q`-periodic and `φ` satisfies the recurrence for `W`
and `E`, then `max_{a = ±1, ±2} ‖Ψ(a q)‖ ≥ (1 / 2) ‖Ψ(0)‖`. -/
theorem exists_zpow_norm_ge_half_periodic {W : ℤ → ℝ} {q : ℕ}
    (hper : ∀ n : ℤ, W (n + q) = W n) (E : ℂ) {φ : ℤ → ℂ}
    (hφ : ∀ n : ℤ, φ (n + 1) + φ (n - 1) + (W n : ℂ) * φ n = E * φ n) :
    ∃ a : ℤ, (a = 1 ∨ a = 2 ∨ a = -1 ∨ a = -2) ∧
      (1 / 2 : ℝ) * ‖schrodingerState φ 0‖ ≤ ‖schrodingerState φ (a * (q : ℤ))‖ := by
  by_cases hx0 : schrodingerState φ 0 = 0
  · refine ⟨1, Or.inl rfl, ?_⟩; rw [hx0, norm_zero, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖schrodingerState φ 0‖ := norm_pos_iff.mpr hx0
    let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      finProd (fun i : Fin q ↦ schrodingerTransferCLM W E ((i : ℕ) + 1))
    have hB : IsUnit B := isUnit_finProd _ fun i ↦ isUnit_schrodingerTransferCLM W E _
    let op (k : ℤ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (hB.unit ^ k : _ˣ)
    have hop_add : ∀ a b : ℤ, ∀ v : EuclideanSpace ℂ (Fin 2), op a (op b v) = op (a + b) v :=
      fun a b v ↦ by
        change ((hB.unit ^ a : _ˣ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
            (((hB.unit ^ b : _ˣ) : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) v) =
          ((hB.unit ^ (a + b) : _ˣ) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) v
        rw [zpow_add, Units.val_mul, mul_apply_eq_comp]
    have hB_apply : ∀ v : EuclideanSpace ℂ (Fin 2), B v = op 1 v := fun v ↦
      congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T v)
        (by simp [op])
    have hstep : ∀ r : ℤ, schrodingerState φ ((r + 1) * (q : ℤ)) =
        B (schrodingerState φ (r * (q : ℤ))) := fun r ↦ by
      rw [show (r + 1) * (q : ℤ) = r * (q : ℤ) + (q : ℤ) by ring,
        schrodingerState_add_natCast hφ (r * (q : ℤ)) q]
      dsimp only [B]; congr 1; congr 1; funext i
      have hW : W (r * (q : ℤ) + ((i : ℕ) : ℤ) + 1) = W (((i : ℕ) : ℤ) + 1) := by
        rw [show r * (q : ℤ) + ((i : ℕ) : ℤ) + 1 = (((i : ℕ) : ℤ) + 1) + r * (q : ℤ) by ring]
        exact periodic_add_int_mul hper r _
      ext v j; simp [schrodingerTransferCLM_apply, hW]
    have hstate_zpow : ∀ a : ℤ, schrodingerState φ (a * (q : ℤ)) = op a (schrodingerState φ 0) :=
      int_step_induction (by simp [op])
        (fun a ha ↦ by rw [hstep a, ha, hB_apply, hop_add, add_comm])
        (fun a ha ↦ by
          have h1 := hstep (a - 1); rw [show a - 1 + 1 = a by ring, ha, hB_apply] at h1
          have h2 := congrArg (op (-1)) h1
          rw [hop_add, hop_add, show (-1 : ℤ) + a = a - 1 by ring,
            show (-1 : ℤ) + 1 = 0 by ring] at h2
          have hop0 : op 0 (schrodingerState φ ((a - 1) * (q : ℤ))) =
              schrodingerState φ ((a - 1) * (q : ℤ)) := by simp [op]
          rw [hop0] at h2; exact h2.symm)
    let x : EuclideanSpace ℂ (Fin 2) := (‖schrodingerState φ 0‖⁻¹ : ℂ) • schrodingerState φ 0
    have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ hpos.ne']
    obtain ⟨a, ha, hge⟩ := exists_zpow_norm_ge_half_of_isUnit hB hx
    refine ⟨a, ha, ?_⟩; rw [hstate_zpow a]
    have hscale : op a x = (‖schrodingerState φ 0‖⁻¹ : ℂ) • op a (schrodingerState φ 0) :=
      (op a).map_smul _ _
    change (1 / 2 : ℝ) ≤ ‖op a x‖ at hge
    rw [hscale, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hpos.le] at hge
    calc (1 / 2 : ℝ) * ‖schrodingerState φ 0‖
        ≤ (‖schrodingerState φ 0‖⁻¹ * ‖op a (schrodingerState φ 0)‖) * ‖schrodingerState φ 0‖ :=
          mul_le_mul_of_nonneg_right hge hpos.le
      _ = ‖op a (schrodingerState φ 0)‖ := by field_simp [hpos.ne']

/-! ### Gordon's Lemma and Spectral Consequences -/

private lemma norm_toLp_two_fst_zero (z : ℂ) : ‖WithLp.toLp 2 ![0, z]‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma norm_toLp_two_snd_zero (z : ℂ) : ‖WithLp.toLp 2 ![z, 0]‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma norm_schrodingerTransferCLM_le (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    ‖schrodingerTransferCLM V E n‖ ≤ 1 + ‖E‖ + |V n| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsplit : schrodingerTransferCLM V E n x =
      WithLp.toLp 2 ![x 1, -x 0] + WithLp.toLp 2 ![0, (E - (V n : ℂ)) * x 1] := by
    ext i; fin_cases i <;> simp
  have h1 : ‖WithLp.toLp 2 ![x 1, -x 0]‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp [add_comm]
  have h2 : ‖WithLp.toLp 2 ![0, (E - (V n : ℂ)) * x 1]‖ ≤ (‖E‖ + |V n|) * ‖x‖ := by
    rw [norm_toLp_two_fst_zero, norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (by simp)) (PiLp.norm_apply_le x 1)
      (norm_nonneg _) (by positivity)
  rw [hsplit]; exact (norm_add_le _ _).trans (by rw [h1]; nlinarith [h2])

private lemma norm_schrodingerTransferInvCLM_le (V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    ‖schrodingerTransferInvCLM V E n‖ ≤ 1 + ‖E‖ + |V n| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hsplit : schrodingerTransferInvCLM V E n x =
      WithLp.toLp 2 ![-x 1, x 0] + WithLp.toLp 2 ![(E - (V n : ℂ)) * x 0, 0] := by
    ext i; rw [schrodingerTransferInvCLM_apply]; fin_cases i <;> simp [sub_eq_add_neg, add_comm]
  have h1 : ‖WithLp.toLp 2 ![-x 1, x 0]‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp [add_comm]
  have h2 : ‖WithLp.toLp 2 ![(E - (V n : ℂ)) * x 0, 0]‖ ≤ (‖E‖ + |V n|) * ‖x‖ := by
    rw [norm_toLp_two_snd_zero, norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (by simp)) (PiLp.norm_apply_le x 0)
      (norm_nonneg _) (by positivity)
  rw [hsplit]; exact (norm_add_le _ _).trans (by rw [h1]; nlinarith [h2])

private lemma norm_schrodingerTransferCLM_sub_le (W V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    ‖schrodingerTransferCLM W E n - schrodingerTransferCLM V E n‖ ≤ |W n - V n| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
  have hvec : (schrodingerTransferCLM W E n - schrodingerTransferCLM V E n) x =
      WithLp.toLp 2 ![0, (((V n - W n : ℝ) : ℂ)) * x 1] := by
    ext i; fin_cases i
    · simp [sub_apply]
    · simp [sub_apply]; ring
  rw [hvec, norm_toLp_two_fst_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 1) (abs_nonneg _)

private lemma norm_schrodingerTransferInvCLM_sub_le (W V : ℤ → ℝ) (E : ℂ) (n : ℤ) :
    ‖schrodingerTransferInvCLM W E n - schrodingerTransferInvCLM V E n‖ ≤ |W n - V n| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun x ↦ ?_
  have hvec : (schrodingerTransferInvCLM W E n - schrodingerTransferInvCLM V E n) x =
      WithLp.toLp 2 ![(((V n - W n : ℝ) : ℂ)) * x 0, 0] := by
    ext i; fin_cases i
    · simp [sub_apply, schrodingerTransferInvCLM_apply]; ring
    · simp [sub_apply, schrodingerTransferInvCLM_apply]
  rw [hvec, norm_toLp_two_snd_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (abs_nonneg _)

private lemma natCast_le_two_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := natCast_le_two_pow n
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_add, Nat.cast_one, pow_succ']; linarith

private lemma exists_schrodinger_solution (W : ℤ → ℝ) (E : ℂ) (c₀ c₁ : ℂ) :
    ∃ φ : ℤ → ℂ, φ 0 = c₀ ∧ φ 1 = c₁ ∧
      ∀ n : ℤ, φ (n + 1) + φ (n - 1) + (W n : ℂ) * φ n = E * φ n := by
  let v₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![c₀, c₁]
  let v : ℤ → EuclideanSpace ℂ (Fin 2) := fun n ↦ match n with
    | Int.ofNat k => finProd (fun i : Fin k ↦ schrodingerTransferCLM W E ((i : ℕ) + 1)) v₀
    | Int.negSucc k => finProd (fun i : Fin (k + 1) ↦ schrodingerTransferInvCLM W E (-(i : ℤ))) v₀
  have hv_pos : ∀ k : ℕ, v (k + 1 : ℤ) = schrodingerTransferCLM W E (k + 1 : ℤ) (v (k : ℤ)) :=
    fun k ↦ by
      change finProd (fun i : Fin (k + 1) ↦ schrodingerTransferCLM W E ((i : ℕ) + 1)) v₀ = _
      rw [finProd_succ, mul_apply_eq_comp]; simp only [Fin.val_last, Fin.val_castSucc]; rfl
  have hv_neg : ∀ k : ℕ, v (-(k + 1 : ℤ)) =
      schrodingerTransferInvCLM W E (-(k : ℤ)) (v (-(k : ℤ))) := fun k ↦ by
    cases k with
    | zero =>
      dsimp only [v]
      change finProd (fun i : Fin 1 ↦ schrodingerTransferInvCLM W E (-(i : ℤ))) v₀ =
        schrodingerTransferInvCLM W E 0
          (finProd (fun i : Fin 0 ↦ schrodingerTransferInvCLM W E (-(i : ℤ))) v₀)
      simp [finProd]
    | succ k =>
      change finProd (fun i : Fin (k + 2) ↦ schrodingerTransferInvCLM W E (-(i : ℤ))) v₀ = _
      rw [finProd_succ, mul_apply_eq_comp]; simp only [Fin.val_last, Fin.val_castSucc]; rfl
  have hv_step : ∀ n : ℤ, v n = schrodingerTransferCLM W E n (v (n - 1)) := fun n ↦ by
    rcases Int.lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
      have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        T (v (-(k : ℤ)))) (schrodingerTransferCLM_mul_inv W E (-(k : ℤ)))
      rw [mul_apply_eq_comp, one_apply_eq_self, ← hv_neg k] at happ
      simpa [show -(k : ℤ) - 1 = -(k + 1 : ℤ) by omega] using happ.symm
    · have h0 := hv_neg 0; simp only [Nat.cast_zero, neg_zero, zero_add] at h0
      have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        T (v 0)) (schrodingerTransferCLM_mul_inv W E 0)
      rw [mul_apply_eq_comp, one_apply_eq_self, ← h0] at happ; simpa using happ.symm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      simpa [add_sub_cancel_right] using hv_pos k
  let φ : ℤ → ℂ := fun n ↦ v n 0
  have hv_state : ∀ n : ℤ, v n = schrodingerState φ n := fun n ↦ by
    ext i; fin_cases i
    · rfl
    · have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) (hv_step (n + 1))
      rw [schrodingerTransferCLM_apply, add_sub_cancel_right] at h0
      change v (n + 1) 0 = v n 1 at h0; exact h0.symm
  refine ⟨φ, rfl, ?_, ?_⟩
  · have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) (hv_state 0)
    change v 0 1 = φ 1 at h1; simpa [v, v₀] using h1.symm
  · rw [schrodingerRec_iff_schrodingerTransferCLM]
    intro n; rw [← hv_state n, ← hv_state (n - 1)]; exact hv_step n

private lemma schrodingerState_sub_norm_le {W V : ℤ → ℝ} {E : ℂ} {φ ψ : ℤ → ℂ}
    (hφ : ∀ n : ℤ, φ (n + 1) + φ (n - 1) + (W n : ℂ) * φ n = E * φ n)
    (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n)
    (h0 : schrodingerState φ 0 = schrodingerState ψ 0)
    {k : ℕ} {K η : ℝ} (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hKW : ∀ j : ℤ, |j| ≤ (k : ℤ) → 1 + ‖E‖ + |W j| ≤ K)
    (hKV : ∀ j : ℤ, |j| ≤ (k : ℤ) → 1 + ‖E‖ + |V j| ≤ K)
    (hdiff : ∀ j : ℤ, |j| ≤ (k : ℤ) → |W j - V j| ≤ η)
    {b : ℤ} (hb : b = (k : ℤ) ∨ b = -(k : ℤ)) :
    ‖schrodingerState φ b - schrodingerState ψ b‖ ≤
      (k : ℝ) * K ^ (k - 1) * η * ‖schrodingerState ψ 0‖ := by
  have hib : ∀ i : Fin k, |(0 : ℤ) + (i : ℕ) + 1| ≤ (k : ℤ) ∧ |((0 : ℤ) - (i : ℕ))| ≤ (k : ℤ) :=
    fun i ↦ ⟨by rw [abs_le]; constructor <;> omega, by rw [abs_le]; constructor <;> omega⟩
  rcases hb with rfl | rfl
  · rw [show (k : ℤ) = 0 + (k : ℤ) by ring, schrodingerState_add_natCast hφ 0 k,
      schrodingerState_add_natCast hψ 0 k, h0, ← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_finProd_sub_le hK hη _ _
        (fun i ↦ (norm_schrodingerTransferCLM_le _ _ _).trans (hKW _ (hib i).1))
        (fun i ↦ (norm_schrodingerTransferCLM_le _ _ _).trans (hKV _ (hib i).1))
        (fun i ↦ (norm_schrodingerTransferCLM_sub_le _ _ _ _).trans (hdiff _ (hib i).1)))
      (norm_nonneg _))
  · rw [show -(k : ℤ) = 0 - (k : ℤ) by ring, schrodingerState_sub_natCast hφ 0 k,
      schrodingerState_sub_natCast hψ 0 k, h0, ← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
      (norm_finProd_sub_le hK hη _ _
        (fun i ↦ (norm_schrodingerTransferInvCLM_le _ _ _).trans (hKW _ (hib i).2))
        (fun i ↦ (norm_schrodingerTransferInvCLM_le _ _ _).trans (hKV _ (hib i).2))
        (fun i ↦ (norm_schrodingerTransferInvCLM_sub_le _ _ _ _).trans (hdiff _ (hib i).2)))
      (norm_nonneg _))

private lemma gordon_decay_factor_le {K C δ : ℝ} {T k m : ℕ} (hK : 1 ≤ K) (hC : 0 ≤ C)
    (hKm : K ^ 2 / (m : ℝ) ≤ 1 / 4) (hk : k ≤ 2 * T) (hsmall : 2 * C * ((1 / 2 : ℝ) ^ T) ≤ δ) :
    (k : ℝ) * K ^ (k - 1) * (C * (m : ℝ) ^ (-(T : ℤ))) ≤ δ := by
  have hzpow : (m : ℝ) ^ (-(T : ℤ)) = ((m : ℝ)⁻¹) ^ T := by rw [zpow_neg, zpow_natCast, inv_pow]
  have hpow_le : K ^ (k - 1) ≤ K ^ (2 * T) := pow_le_pow_right₀ hK (by omega)
  have hsq_pow : K ^ (2 * T) * ((m : ℝ)⁻¹) ^ T = (K ^ 2 / (m : ℝ)) ^ T := by
    rw [pow_mul, div_eq_mul_inv, mul_pow]
  have hquarter : (K ^ 2 / (m : ℝ)) ^ T ≤ (1 / 2 : ℝ) ^ T * (1 / 2 : ℝ) ^ T :=
    (pow_le_pow_left₀ (by positivity) hKm _).trans_eq (by rw [← mul_pow]; norm_num)
  have hTm_half : (T : ℝ) * (1 / 2 : ℝ) ^ T ≤ 1 :=
    (mul_le_mul_of_nonneg_right (natCast_le_two_pow T) (by positivity)).trans_eq
      (by rw [← mul_pow]; norm_num)
  calc (k : ℝ) * K ^ (k - 1) * (C * (m : ℝ) ^ (-(T : ℤ)))
      ≤ (2 * (T : ℝ)) * K ^ (2 * T) * (C * ((m : ℝ)⁻¹) ^ T) := by
        rw [← hzpow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast hk) hpow_le
          (by positivity) (by positivity)) (by positivity)
    _ = 2 * C * ((T : ℝ) * (K ^ 2 / (m : ℝ)) ^ T) := by rw [← hsq_pow]; ring
    _ ≤ 2 * C * ((T : ℝ) * ((1 / 2 : ℝ) ^ T * (1 / 2 : ℝ) ^ T)) := by gcongr
    _ = 2 * C * (((T : ℝ) * (1 / 2 : ℝ) ^ T) * (1 / 2 : ℝ) ^ T) := by ring
    _ ≤ 2 * C * (1 * (1 / 2 : ℝ) ^ T) := by gcongr
    _ ≤ δ := by simpa using hsmall

/-- **Gordon's Lemma** (frequency form): if $V : \mathbb{Z} \to \mathbb{R}$ is a Gordon potential
and $\psi : \mathbb{Z} \to \mathbb{C}$ solves $\psi(n+1) + \psi(n-1) + V(n)\psi(n) = E \psi(n)$,
then for every $\varepsilon > 0$,
`‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2 ≥ (1 / 4 - ε) * (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2)`
for cofinally many $n \in \mathbb{Z}$. -/
theorem gordon_frequently_norm_sq_ge {V : ℤ → ℝ} (hV : IsGordonPotential V) (E : ℂ)
    {ψ : ℤ → ℂ} (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℤ in Filter.cofinite,
      (1 / 4 - ε) * (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2) ≤ ‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2 := by
  by_cases hx0 : schrodingerState ψ 0 = 0
  · have hnorm0 : ‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2 = 0 := by
      have h := norm_sq_schrodingerState ψ 0; rw [hx0, norm_zero, zero_add] at h; simpa using h.symm
    rw [hnorm0, mul_zero]; exact Filter.Frequently.of_forall fun n ↦ by positivity
  · obtain ⟨⟨M, hM⟩, V_approx, T, hT_per, hT_tend, ⟨B, hB⟩, C, hC, happrox⟩ :=
      (isGordonPotential_iff V).mp hV
    let K : ℝ := max 1 (1 + ‖E‖ + max M B)
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKV : ∀ n : ℤ, 1 + ‖E‖ + |V n| ≤ K := fun n ↦
      (by linarith [hM n, le_max_left M B] : 1 + ‖E‖ + |V n| ≤ 1 + ‖E‖ + max M B).trans
        (le_max_right _ _)
    have hKW : ∀ m ≥ 1, ∀ n : ℤ, 1 + ‖E‖ + |V_approx m n| ≤ K := fun m hm n ↦
      (by linarith [hB m hm n, le_max_right M B] :
        1 + ‖E‖ + |V_approx m n| ≤ 1 + ‖E‖ + max M B).trans (le_max_right _ _)
    let δ : ℝ := min (1 / 2) ε
    let m₀ : ℕ := Nat.ceil (4 * K ^ 2) + 2
    have hm₀_ge : 4 * K ^ 2 ≤ (m₀ : ℝ) := by
      have hceil : 4 * K ^ 2 ≤ (Nat.ceil (4 * K ^ 2) : ℝ) := Nat.le_ceil _
      push_cast [m₀]; linarith
    have hgeom : Tendsto (fun t : ℕ ↦ 2 * C * ((1 / 2 : ℝ) ^ t)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Filter.frequently_cofinite_iff_infinite]; intro hfin
    let s : Finset ℤ := hfin.toFinset
    let N : ℕ := s.sup Int.natAbs + 1
    have hδ_pos : 0 < δ := lt_min (by norm_num) hε
    obtain ⟨m, hm_ge, hm_T, hm_small⟩ := (eventually_atTop.mpr ⟨m₀, fun m hm ↦ hm⟩ |>.and
      ((hT_tend.eventually (eventually_ge_atTop N)).and
        ((hgeom.comp hT_tend).eventually (eventually_le_nhds hδ_pos)))).exists
    have hm1 : 1 ≤ m := by omega
    have hKm : K ^ 2 / (m : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have hm_le : (m₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge; nlinarith
    obtain ⟨φ, hφ0, hφ1, hφ_rec⟩ := exists_schrodinger_solution (V_approx m) E (ψ 0) (ψ 1)
    have hstate0 : schrodingerState φ 0 = schrodingerState ψ 0 := by
      ext i; fin_cases i <;> simp [hφ0, hφ1]
    obtain ⟨a, ha, hper_ge⟩ := exists_zpow_norm_ge_half_periodic (hT_per m hm1).2 E hφ_rec
    have hbound_k : ∀ k : ℕ, k ≤ 2 * T m → ∀ b : ℤ, b = (k : ℤ) ∨ b = -(k : ℤ) →
        ‖schrodingerState φ b - schrodingerState ψ b‖ ≤ δ * ‖schrodingerState ψ 0‖ :=
      fun k hk b hb ↦
        (schrodingerState_sub_norm_le hφ_rec hψ hstate0 (by positivity) (by positivity)
          (fun j _ ↦ hKW m hm1 j) (fun j _ ↦ hKV j)
          (fun j hj ↦ happrox m hm1 j (hj.trans (by exact_mod_cast hk))) hb).trans
          (mul_le_mul_of_nonneg_right
            (gordon_decay_factor_le hK1 hC.le hKm hk hm_small) (norm_nonneg _))
    have hsub_a : ‖schrodingerState φ (a * (T m : ℤ)) - schrodingerState ψ (a * (T m : ℤ))‖ ≤
        δ * ‖schrodingerState ψ 0‖ := by
      rcases ha with rfl | rfl | rfl | rfl
      · exact hbound_k (T m) (by omega) (1 * (T m : ℤ)) (Or.inl (by ring))
      · exact hbound_k (2 * T m) (by omega) (2 * (T m : ℤ)) (Or.inl (by push_cast; ring))
      · exact hbound_k (T m) (by omega) (-1 * (T m : ℤ)) (Or.inr (by ring))
      · exact hbound_k (2 * T m) (by omega) (-2 * (T m : ℤ)) (Or.inr (by push_cast; ring))
    have hnot_mem : a * (T m : ℤ) ∉ s := fun hmem ↦ by
      have hle : (a * (T m : ℤ)).natAbs ≤ s.sup Int.natAbs := Finset.le_sup hmem
      have hge_abs : N ≤ (a * (T m : ℤ)).natAbs := by
        rw [Int.natAbs_mul]; rcases ha with rfl | rfl | rfl | rfl <;> simp <;> omega
      omega
    rw [hstate0] at hper_ge
    have htri := norm_add_le (schrodingerState ψ (a * (T m : ℤ)))
      (schrodingerState φ (a * (T m : ℤ)) - schrodingerState ψ (a * (T m : ℤ)))
    rw [add_sub_cancel] at htri
    have hrev : (1 / 2 - δ) * ‖schrodingerState ψ 0‖ ≤ ‖schrodingerState ψ (a * (T m : ℤ))‖ := by
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith [min_le_left (1 / 2 : ℝ) ε])
      (norm_nonneg _)) hrev 2
    have hcoef : (1 / 4 - ε) ≤ (1 / 2 - δ) ^ 2 := by
      nlinarith [sq_nonneg δ, min_le_right (1 / 2 : ℝ) ε]
    have hgoal : (1 / 4 - ε) * ‖schrodingerState ψ 0‖ ^ 2 ≤
        ‖schrodingerState ψ (a * (T m : ℤ))‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans
        ((by ring : (1 / 2 - δ) ^ 2 * ‖schrodingerState ψ 0‖ ^ 2 =
          ((1 / 2 - δ) * ‖schrodingerState ψ 0‖) ^ 2).trans_le hsq)
    rw [norm_sq_schrodingerState ψ 0, zero_add, norm_sq_schrodingerState ψ (a * (T m : ℤ))] at hgoal
    exact hnot_mem (hfin.mem_toFinset.mpr hgoal)

/-- **Gordon's Lemma** (`ℝ≥0∞` `Filter.limsup` form along `Filter.cofinite`): for any Gordon
potential $V$ and nontrivial solution $\psi$ of $\psi(n+1)+\psi(n-1)+V(n)\psi(n) = E \psi(n)$,
the `ℝ≥0∞` `Filter.limsup` of `(‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2) / (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2)`
along `Filter.cofinite` is at least `1 / 4` (yielding `⊤ ≥ 1/4` for unbounded solutions). -/
theorem gordon_limsup_norm_sq_ge_fourth {V : ℤ → ℝ} (hV : IsGordonPotential V) (E : ℂ)
    {ψ : ℤ → ℂ} (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n)
    (h0 : 0 < ‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2) :
    (1 / 4 : ℝ≥0∞) ≤ Filter.limsup
      (fun n : ℤ ↦ ENNReal.ofReal ((‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2) / (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2)))
      Filter.cofinite := by
  by_contra hlt; push Not at hlt
  let L : ℝ≥0∞ := Filter.limsup
    (fun n : ℤ ↦ ENNReal.ofReal ((‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2) / (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2)))
    Filter.cofinite
  have hlt_top : L < ⊤ := hlt.trans_le le_top
  have hL_lt : L.toReal < 1 / 4 := by
    have h4 : ((1 / 4 : ℝ≥0∞) : ℝ≥0∞).toReal = 1 / 4 := by norm_num
    rw [← h4]; exact (ENNReal.toReal_lt_toReal hlt_top.ne (by norm_num)).mpr hlt
  let ε : ℝ := (1 / 4 - L.toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfreq := (gordon_frequently_norm_sq_ge hV E hψ hε).mono fun n hn ↦
    ENNReal.ofReal_le_ofReal ((le_div_iff₀ h0).mpr hn)
  have hreal_le : 1 / 4 - ε ≤ L.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hlt_top.ne).mp (le_limsup_of_frequently_le hfreq)
  dsimp [ε] at hreal_le; linarith

/-- **Gordon's Lemma** (real `Filter.limsup` form for bounded solutions): when
`‖ψ n‖` is bounded above and `0 < ‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2`, the real `Filter.limsup` along
`Filter.cofinite` is at least `1 / 4`. -/
theorem gordon_limsup_real_norm_sq_ge_fourth {V : ℤ → ℝ} (hV : IsGordonPotential V) (E : ℂ)
    {ψ : ℤ → ℂ} (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n)
    (hbdd : BddAbove (Set.range (fun n : ℤ ↦ ‖ψ n‖))) (h0 : 0 < ‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2) :
    (1 / 4 : ℝ) ≤ Filter.limsup
      (fun n : ℤ ↦ (‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2) / (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2))
      Filter.cofinite := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_u : Filter.IsBoundedUnder (· ≤ ·) Filter.cofinite
      (fun n : ℤ ↦ (‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2) / (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2)) :=
    Filter.isBoundedUnder_of ⟨(2 * M ^ 2) / (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2), fun n : ℤ ↦ by
      refine div_le_div_of_nonneg_right ?_ h0.le
      nlinarith [hM ⟨n + 1, rfl⟩, hM ⟨n, rfl⟩, norm_nonneg (ψ (n + 1)), norm_nonneg (ψ n)]⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle := le_limsup_of_frequently_le
    ((gordon_frequently_norm_sq_ge hV E hψ hε).mono fun n hn ↦ (le_div_iff₀ h0).mpr hn) hbdd_u
  linarith

/-- Any nontrivial solution $\psi : \mathbb{Z} \to \mathbb{C}$ of the discrete Schrödinger
eigenvalue equation with a Gordon potential fails to belong to $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem notMem_lp_of_isGordonPotential {V : ℤ → ℝ} (hV : IsGordonPotential V) (E : ℂ)
    {ψ : ℤ → ℂ} (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n)
    (hne : ψ 0 ≠ 0 ∨ ψ 1 ≠ 0) : ¬ Memℓp ψ 2 := by
  intro h2
  have hpos : 0 < ‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2 := by
    rcases hne with h0 | h1
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h0))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h1)) (sq_nonneg _)
  have hfreq := gordon_frequently_norm_sq_ge hV E hψ (by norm_num : (0 : ℝ) < 1 / 8)
  have hsum : Summable (fun n : ℤ ↦ ‖ψ n‖ ^ 2) := by
    simpa using h2.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have htend : Tendsto (fun n : ℤ ↦ ‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2) Filter.cofinite (𝓝 0) := by
    simpa using (hsum.comp_injective fun _ _ h ↦ add_right_cancel h).tendsto_cofinite_zero.add
      hsum.tendsto_cofinite_zero
  have hev : ∀ᶠ n : ℤ in Filter.cofinite,
      ‖ψ (n + 1)‖ ^ 2 + ‖ψ n‖ ^ 2 < (1 / 4 - 1 / 8) * (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2) :=
    htend.eventually (gt_mem_nhds (show (0 : ℝ) < (1 / 4 - 1 / 8) * (‖ψ 1‖ ^ 2 + ‖ψ 0‖ ^ 2) by
      positivity))
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hev).exists
  linarith

private lemma eq_zero_of_schrodingerRec_zero_one {V : ℤ → ℝ} {E : ℂ} {ψ : ℤ → ℂ}
    (hψ : ∀ n : ℤ, ψ (n + 1) + ψ (n - 1) + (V n : ℂ) * ψ n = E * ψ n)
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 0) : ∀ n : ℤ, ψ n = 0 := by
  have hst : ∀ n : ℤ, schrodingerState ψ n = 0 := int_step_induction
    (by ext i; fin_cases i <;> simp [h0, h1])
    (fun n hn ↦ by
      rw [(schrodingerRec_iff_schrodingerTransferCLM V E ψ).mp hψ (n + 1),
        add_sub_cancel_right, hn, map_zero])
    (fun n hn ↦ by
      have hrec := (schrodingerRec_iff_schrodingerTransferCLM V E ψ).mp hψ n
      rw [hn] at hrec
      have happ := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
        T (schrodingerState ψ (n - 1))) (inv_mul_schrodingerTransferCLM V E n)
      rw [mul_apply_eq_comp, one_apply_eq_self, ← hrec, map_zero] at happ; exact happ.symm)
  intro n; exact congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) (hst n)

/-- For any Gordon potential $V : \mathbb{Z} \to \mathbb{R}$, the maximal unbounded discrete
Schrödinger operator `discreteSchrodingerPMap V` has empty point spectrum. -/
theorem discreteSchrodingerPMap_pointSpectrum_eq_empty_of_isGordonPotential
    {V : ℤ → ℝ} (hV : IsGordonPotential V) :
    (discreteSchrodingerPMap V).pointSpectrum = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro E hE
  rw [LinearPMap.mem_pointSpectrum_iff] at hE
  obtain ⟨⟨ψ, hmem⟩, hψ_ne, heig⟩ := hE
  have hrec : ∀ n : ℤ, (ψ : ℤ → ℂ) (n + 1) + (ψ : ℤ → ℂ) (n - 1) +
      (V n : ℂ) * (ψ : ℤ → ℂ) n = E * (ψ : ℤ → ℂ) n := fun n ↦ by
    have hn := congrArg (fun φ : lp (fun _ : ℤ ↦ ℂ) 2 ↦ φ n) heig
    rw [discreteSchrodingerPMap_apply] at hn
    change (ψ : ℤ → ℂ) (n + 1) + (V n : ℂ) * (ψ : ℤ → ℂ) n + (ψ : ℤ → ℂ) (n - 1) =
      E * (ψ : ℤ → ℂ) n at hn; linear_combination hn
  have hne01 : (ψ : ℤ → ℂ) 0 ≠ 0 ∨ (ψ : ℤ → ℂ) 1 ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hψ_ne (lp.ext (funext (eq_zero_of_schrodingerRec_zero_one hrec hnot.1 hnot.2)))
  exact notMem_lp_of_isGordonPotential hV E hrec hne01 ψ.2

/-- For any Gordon potential $V : \mathbb{Z} \to \mathbb{R}$, the maximal unbounded discrete
Schrödinger operator `discreteSchrodingerPMap V` has purely continuous spectrum. -/
theorem isPurelyContinuousSpectrum_discreteSchrodingerPMap_of_isGordonPotential
    {V : ℤ → ℝ} (hV : IsGordonPotential V) :
    PaperLib.LinearPMap.IsPurelyContinuousSpectrum (discreteSchrodingerPMap V) :=
  (PaperLib.LinearPMap.isPurelyContinuousSpectrum_iff _).mpr
    ⟨isSelfAdjoint_discreteSchrodingerPMap V,
      discreteSchrodingerPMap_pointSpectrum_eq_empty_of_isGordonPotential hV⟩

/-- For any bounded Gordon potential $V \in \ell^\infty(\mathbb{Z}; \mathbb{R})$, the bounded
discrete Schrödinger operator `discreteSchrodinger V` has purely continuous spectrum. -/
theorem isPurelyContinuousSpectrum_discreteSchrodinger_of_isGordonPotential
    {V : lp (fun _ : ℤ ↦ ℝ) ⊤} (hV : IsGordonPotential V) :
    PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum (discreteSchrodinger V) := by
  rw [PaperLib.ContinuousLinearMap.isPurelyContinuousSpectrum_iff_toPMap_top,
    ← discreteSchrodingerPMap_eq_toPMap_top V]
  exact isPurelyContinuousSpectrum_discreteSchrodingerPMap_of_isGordonPotential hV

/-! ### Base and Sharpness Witnesses -/

/-- Every constant potential on $\mathbb{Z}$ is a Gordon potential. -/
theorem isGordonPotential_const (c : ℝ) : IsGordonPotential (fun _ : ℤ ↦ c) :=
  IsGordonPotential.of_periodic Nat.one_pos (fun _ ↦ rfl) ⟨|c|, fun _ ↦ le_rfl⟩

/-- Non-vacuity witness: every bounded discrete Schrödinger operator with constant real potential
has purely continuous spectrum. -/
theorem isPurelyContinuousSpectrum_discreteSchrodinger_const (c : ℝ) :
    PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
      (discreteSchrodinger (c • (1 : lp (fun _ : ℤ ↦ ℝ) ⊤))) := by
  refine isPurelyContinuousSpectrum_discreteSchrodinger_of_isGordonPotential ?_
  have hfun : ((c • (1 : lp (fun _ : ℤ ↦ ℝ) ⊤) : lp (fun _ : ℤ ↦ ℝ) ⊤) : ℤ → ℝ) =
      fun _ ↦ c := by ext n; simp
  rw [hfun]; exact isGordonPotential_const c

private lemma single_defect_eigenvalue_aux :
    let r : ℝ := (3 - Real.sqrt 13) / 2
    |r| < 1 / 2 ∧ r ^ 2 + 1 = (-Real.sqrt 13) * r ∧ 2 * r - 3 = -Real.sqrt 13 := by
  intro r
  have h13_gt : (3 : ℝ) < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h13_lt : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  refine ⟨abs_lt.mpr ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩, ?_, ?_⟩
  · dsimp [r]; linear_combination (-(hsq13)) / 4
  · dsimp [r]; ring

/-- Sharpness witness: the bounded discrete Schrödinger operator with single-site potential
`V n = if n = 0 then -3 else 0` does not have purely continuous spectrum, since
`ψ n = ((3 - Real.sqrt 13) / 2) ^ n.natAbs` is an explicit exponentially decaying $\ell^2$
eigenfunction with eigenvalue `-Real.sqrt 13`. -/
theorem not_isPurelyContinuousSpectrum_single_defect :
    ¬ PaperLib.ContinuousLinearMap.IsPurelyContinuousSpectrum
        (discreteSchrodinger (lp.single (E := fun _ : ℤ ↦ ℝ) ⊤ (0 : ℤ) (-3 : ℝ))) := by
  let V₀ : lp (fun _ : ℤ ↦ ℝ) ⊤ := lp.single (E := fun _ : ℤ ↦ ℝ) ⊤ (0 : ℤ) (-3 : ℝ)
  let r : ℝ := (3 - Real.sqrt 13) / 2
  obtain ⟨hr_abs, hr_quad, hr_zero⟩ := single_defect_eigenvalue_aux
  let E : ℂ := ((-Real.sqrt 13 : ℝ) : ℂ)
  let ψ_fun : ℤ → ℂ := fun n ↦ (r : ℂ) ^ n.natAbs
  have hψ2 : Memℓp ψ_fun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      summable_int_iff_summable_nat_and_neg]
    have hgeom : Summable (fun k : ℕ ↦ (|r| ^ 2) ^ k) :=
      summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [abs_nonneg r])
    refine ⟨hgeom.congr fun k ↦ ?_, hgeom.congr fun k ↦ ?_⟩ <;>
      simp only [ψ_fun, Int.natAbs_neg, Int.natAbs_natCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, pow_right_comm]
  let ψ : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨ψ_fun, hψ2⟩
  have hquadC : (r : ℂ) ^ 2 + 1 = E * (r : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, hr_quad,
      Complex.ofReal_mul]
  have h0C : 2 * (r : ℂ) - 3 = E := by
    change ((2 : ℝ) : ℂ) * (r : ℂ) - ((3 : ℝ) : ℂ) = E
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, hr_zero]
  intro hcont
  have hker : ψ ∈ (discreteSchrodinger V₀ -
      E • ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2)).ker := by
    rw [LinearMap.mem_ker]; ext n; change discreteSchrodinger V₀ ψ n - E * ψ n = 0
    rw [discreteSchrodinger_apply, sub_eq_zero]
    change ψ_fun (n + 1) + (V₀ n : ℂ) * ψ_fun n + ψ_fun (n - 1) = E * ψ_fun n
    by_cases hn0 : n = 0
    · subst hn0
      have hV0 : V₀ 0 = -3 := lp.single_apply_self (E := fun _ : ℤ ↦ ℝ) ⊤ (0 : ℤ) (-3 : ℝ)
      simp only [ψ_fun, hV0, zero_add, zero_sub, Int.natAbs_one, pow_one, Int.natAbs_zero,
        pow_zero, mul_one]; push_cast; linear_combination h0C
    · have hV0 : V₀ n = 0 := lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) ⊤ (0 : ℤ) (-3 : ℝ) hn0
      simp only [ψ_fun, hV0, Complex.ofReal_zero, zero_mul, add_zero]
      obtain ⟨k, h1, h3⟩ : ∃ k : ℕ, ((n + 1).natAbs = k + 2 ∧ (n - 1).natAbs = k ∨
          (n + 1).natAbs = k ∧ (n - 1).natAbs = k + 2) ∧ n.natAbs = k + 1 := by
        rcases Int.lt_trichotomy n 0 with hn | rfl | hn
        · exact ⟨(-n - 1).toNat, Or.inr ⟨by omega, by omega⟩, by omega⟩
        · exact absurd rfl hn0
        · exact ⟨(n - 1).toNat, Or.inl ⟨by omega, by omega⟩, by omega⟩
      have hpow : (r : ℂ) ^ (k + 2) + (r : ℂ) ^ k = E * (r : ℂ) ^ (k + 1) := by
        calc (r : ℂ) ^ (k + 2) + (r : ℂ) ^ k = (r : ℂ) ^ k * ((r : ℂ) ^ 2 + 1) := by ring
          _ = E * (r : ℂ) ^ (k + 1) := by rw [hquadC]; ring
      rw [h3]; rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
      · exact hpow
      · rw [add_comm]; exact hpow
  have hbot : ψ = 0 := by
    rw [((PaperLib.ContinuousLinearMap.isPurelyContinuousSpectrum_iff _).mp hcont).2 E] at hker
    exact (Submodule.mem_bot ℂ).mp hker
  have h0 : ψ 0 = 0 := congr($hbot 0); simp [ψ, ψ_fun] at h0

/-- Unbounded sharpness witness: `discreteSchrodingerPMap (fun n : ℤ ↦ if n = 0 then -3 else 0)`
does not have purely continuous spectrum. -/
theorem not_isPurelyContinuousSpectrum_discreteSchrodingerPMap_single_defect :
    ¬ PaperLib.LinearPMap.IsPurelyContinuousSpectrum
        (discreteSchrodingerPMap (fun n : ℤ ↦ if n = 0 then (-3 : ℝ) else 0)) := by
  have hfun : (fun n : ℤ ↦ if n = 0 then (-3 : ℝ) else 0) =
      ((lp.single (E := fun _ : ℤ ↦ ℝ) ⊤ (0 : ℤ) (-3 : ℝ) : lp (fun _ : ℤ ↦ ℝ) ⊤) : ℤ → ℝ) := by
    ext n; by_cases hn : n = 0 <;> simp [hn]
  rw [hfun, discreteSchrodingerPMap_eq_toPMap_top,
    ← PaperLib.ContinuousLinearMap.isPurelyContinuousSpectrum_iff_toPMap_top]
  exact not_isPurelyContinuousSpectrum_single_defect

/-- Sharpness witness for `IsGordonPotential`: the single-site defect potential
`fun n ↦ if n = 0 then -3 else 0` is not a Gordon potential. -/
theorem not_isGordonPotential_single_defect :
    ¬ IsGordonPotential (fun n : ℤ ↦ if n = 0 then (-3 : ℝ) else 0) := fun hV ↦
  not_isPurelyContinuousSpectrum_discreteSchrodingerPMap_single_defect
    (isPurelyContinuousSpectrum_discreteSchrodingerPMap_of_isGordonPotential hV)

end PaperLib.JacobiOperator
