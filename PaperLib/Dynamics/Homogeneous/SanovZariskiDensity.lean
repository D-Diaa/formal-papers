module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Polynomial Zariski Density of Sanov's Thin Subgroup in $\mathrm{SL}_2(\mathbb{R})$

This module defines algebraic-geometric polynomial Zariski density in $\mathrm{SL}_d(\mathbb{R})$
(`IsZariskiDenseSL`) and proves under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that Sanov's thin subgroup
$\Gamma_{\mathrm{Sanov}} = \langle \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix},
\begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix} \rangle < \mathrm{SL}_2(\mathbb{Z})$
has Zariski-dense image in $\mathrm{SL}_2(\mathbb{R})$ via three-step Bruhat factorization and
univariate root cardinality.

## Main definitions

- `PaperLib.Dynamics.BenoistQuint.IsZariskiDenseSL`
- `PaperLib.Dynamics.BenoistQuint.slzToSLR`
- `PaperLib.Dynamics.BenoistQuint.thinGenA`
- `PaperLib.Dynamics.BenoistQuint.thinGenB`
- `PaperLib.Dynamics.BenoistQuint.thinSanovSubgroup`

## Main results

- `PaperLib.Dynamics.BenoistQuint.thinSanovSubgroup_le`
- `PaperLib.Dynamics.BenoistQuint.thinGenA_mul_thinGenB_ne`
- `PaperLib.Dynamics.BenoistQuint.coe_thinGenA_zpow`
- `PaperLib.Dynamics.BenoistQuint.coe_thinGenB_zpow`
- `PaperLib.Dynamics.BenoistQuint.isZariskiDenseSL_thinSanovSubgroup`

## References

* Y. Benoist and J.-F. Quint, *Mesures stationnaires et fermés invariants des espaces homogènes*,
  Ann. of Math. (2) 174 (2011), no. 2, 1111–1162.
* I. N. Sanov, *A property of a representation of a free group*, Dokl. Akad. Nauk SSSR 57 (1947),
  657–659.
-/

public section

open Function Matrix

namespace PaperLib.Dynamics.BenoistQuint

/-- Algebraic-geometric Zariski density of $\Gamma \le \mathrm{SL}_d(\mathbb{R})$: every real
polynomial $P \in \mathbb{R}[X_{i,j}]$ vanishing on $\Gamma$ vanishes identically on
$\mathrm{SL}_d(\mathbb{R})$. -/
def IsZariskiDenseSL {d : ℕ} (Γ : Subgroup (SpecialLinearGroup (Fin d) ℝ)) : Prop :=
  ∀ P : MvPolynomial (Fin d × Fin d) ℝ,
    (∀ γ ∈ Γ, MvPolynomial.eval (fun p : Fin d × Fin d ↦ γ.1 p.1 p.2) P = 0) →
    ∀ g : SpecialLinearGroup (Fin d) ℝ,
      MvPolynomial.eval (fun p : Fin d × Fin d ↦ g.1 p.1 p.2) P = 0

/-- Characterization of algebraic-geometric Zariski density in $\mathrm{SL}_d(\mathbb{R})$. -/
theorem isZariskiDenseSL_iff {d : ℕ} {Γ : Subgroup (SpecialLinearGroup (Fin d) ℝ)} :
    IsZariskiDenseSL Γ ↔
      ∀ P : MvPolynomial (Fin d × Fin d) ℝ,
        (∀ γ ∈ Γ, MvPolynomial.eval (fun p : Fin d × Fin d ↦ γ.1 p.1 p.2) P = 0) →
        ∀ g : SpecialLinearGroup (Fin d) ℝ,
          MvPolynomial.eval (fun p : Fin d × Fin d ↦ g.1 p.1 p.2) P = 0 :=
  Iff.rfl

/-- Canonical ring-cast embedding $\mathrm{SL}_d(\mathbb{Z}) \to* \mathrm{SL}_d(\mathbb{R})$. -/
def slzToSLR (d : ℕ) : SpecialLinearGroup (Fin d) ℤ →* SpecialLinearGroup (Fin d) ℝ :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

/-- Matrix entry evaluation of `slzToSLR d γ`. -/
@[simp]
theorem slzToSLR_apply (d : ℕ) (γ : SpecialLinearGroup (Fin d) ℤ) (i j : Fin d) :
    (slzToSLR d γ : Matrix (Fin d) (Fin d) ℝ) i j =
      (γ : Matrix (Fin d) (Fin d) ℤ) i j := by rfl

/-- Upper unipotent Sanov generator $A = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$. -/
def thinGenA : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 2; 0, 1], by decide⟩

/-- Matrix coercion of `thinGenA`. -/
@[simp]
theorem coe_thinGenA : (thinGenA : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1] := by rfl

/-- Lower unipotent Sanov generator $B = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix}$. -/
def thinGenB : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 2, 1], by decide⟩

/-- Matrix coercion of `thinGenB`. -/
@[simp]
theorem coe_thinGenB : (thinGenB : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by rfl

/-- Sanov's thin subgroup $\Gamma_{\mathrm{Sanov}} = \langle A, B \rangle <
\mathrm{SL}_2(\mathbb{Z})$. -/
def thinSanovSubgroup : Subgroup (SpecialLinearGroup (Fin 2) ℤ) :=
  Subgroup.closure {thinGenA, thinGenB}

/-- Universal characterization of `thinSanovSubgroup`: any subgroup containing `thinGenA` and
`thinGenB` contains $\Gamma_{\mathrm{Sanov}}$. -/
theorem thinSanovSubgroup_le {H : Subgroup (SpecialLinearGroup (Fin 2) ℤ)}
    (hA : thinGenA ∈ H) (hB : thinGenB ∈ H) : thinSanovSubgroup ≤ H := by
  rw [thinSanovSubgroup, Subgroup.closure_le]
  exact Set.insert_subset hA (Set.singleton_subset_iff.mpr hB)

/-- The upper unipotent generator $A$ lies in `thinSanovSubgroup`. -/
@[simp]
theorem thinGenA_mem_thinSanovSubgroup : thinGenA ∈ thinSanovSubgroup :=
  Subgroup.subset_closure (by simp)

/-- The lower unipotent generator $B$ lies in `thinSanovSubgroup`. -/
@[simp]
theorem thinGenB_mem_thinSanovSubgroup : thinGenB ∈ thinSanovSubgroup :=
  Subgroup.subset_closure (by simp)

/-- Non-commutativity $A B \ne B A$ of the opposite unipotent Sanov generators. -/
theorem thinGenA_mul_thinGenB_ne : thinGenA * thinGenB ≠ thinGenB * thinGenA := by
  intro hEq
  have h00 := congrFun (congrFun (congrArg Subtype.val hEq) 0) 0
  revert h00
  decide

/-- Explicit integer power law $A^k = \begin{pmatrix} 1 & 2k \\ 0 & 1 \end{pmatrix}$. -/
theorem coe_thinGenA_zpow (k : ℤ) :
    ((thinGenA ^ k : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 2 * k; 0, 1] := by
  induction k using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [_root_.zpow_add_one, SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [thinGenA, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [thinGenA, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [thinGenA, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [thinGenA, Matrix.mul_apply, Fin.sum_univ_two]
  | pred n ih =>
    let invA : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, -2; 0, 1], by decide⟩
    have hmul : invA * thinGenA = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hinv : ((thinGenA⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, -2; 0, 1] := by rw [inv_eq_of_mul_eq_one_left hmul]
    rw [_root_.zpow_sub_one, SpecialLinearGroup.coe_mul, ih, hinv]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit integer power law $B^k = \begin{pmatrix} 1 & 0 \\ 2k & 1 \end{pmatrix}$. -/
theorem coe_thinGenB_zpow (k : ℤ) :
    ((thinGenB ^ k : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; 2 * k, 1] := by
  induction k using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [_root_.zpow_add_one, SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [thinGenB, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [thinGenB, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [thinGenB, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [thinGenB, Matrix.mul_apply, Fin.sum_univ_two]
  | pred n ih =>
    let invB : SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; -2, 1], by decide⟩
    have hmul : invB * thinGenB = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> decide
    have hinv : ((thinGenB⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -2, 1] := by rw [inv_eq_of_mul_eq_one_left hmul]
    rw [_root_.zpow_sub_one, SpecialLinearGroup.coe_mul, ih, hinv]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma poly_eq_zero_of_eval_two_mul_nat {q : Polynomial ℝ}
    (hq : ∀ n : ℕ, Polynomial.eval (2 * (n : ℝ)) q = 0) : q = 0 := by
  by_contra hne
  let S : Finset ℝ := (Finset.range (q.natDegree + 1)).image (fun n : ℕ ↦ (2 * (n : ℝ) : ℝ))
  have hinj : Function.Injective (fun n : ℕ ↦ (2 * (n : ℝ) : ℝ)) := fun a b hab ↦
    Nat.cast_injective (by linarith : (a : ℝ) = (b : ℝ))
  have hcard_S : S.card = q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub : S ⊆ q.roots.toFinset := fun x hx ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact hq n
  have hle1 : S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : q.roots.toFinset.card ≤ Multiset.card q.roots := Multiset.toFinset_card_le q.roots
  have hle3 : Multiset.card q.roots ≤ q.natDegree := Polynomial.card_roots' q
  omega

private def upperUnipotentSL2R (t : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private def lowerUnipotentSL2R (t : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private lemma coe_bruhat_mul (t₁ t₂ t₃ : ℝ) :
    (upperUnipotentSL2R t₁ * lowerUnipotentSL2R t₂ * upperUnipotentSL2R t₃).1 =
      !![1 + t₁ * t₂, t₁ + t₃ + t₁ * t₂ * t₃; t₂, 1 + t₂ * t₃] := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [upperUnipotentSL2R, lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [upperUnipotentSL2R, lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [upperUnipotentSL2R, lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [upperUnipotentSL2R, lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma coe_mul_lowerUnipotentSL2R (M : SpecialLinearGroup (Fin 2) ℝ) (s : ℝ) :
    (M * lowerUnipotentSL2R s).1 = !![M.1 0 0 + s * M.1 0 1, M.1 0 1;
      M.1 1 0 + s * M.1 1 1, M.1 1 1] := by
  rw [SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [lowerUnipotentSL2R, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mvPoly_eval_affine_eq (M₀ M₁ : Fin 2 × Fin 2 → ℝ)
    (Q : MvPolynomial (Fin 2 × Fin 2) ℝ) (t : ℝ) :
    Polynomial.eval t
        (MvPolynomial.eval₂ Polynomial.C
          (fun p ↦ Polynomial.C (M₀ p) + Polynomial.C (M₁ p) * Polynomial.X) Q) =
      MvPolynomial.eval (fun p ↦ M₀ p + t * M₁ p) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [MvPolynomial.eval₂_add, MvPolynomial.eval_add, Polynomial.eval_add, hp₁, hp₂]
  | mul_X p idx hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, hp]
    ring

private lemma mvPoly_eval_affine_line (P : MvPolynomial (Fin 2 × Fin 2) ℝ)
    (M₀ M₁ : Fin 2 × Fin 2 → ℝ)
    (hvan : ∀ n : ℕ, MvPolynomial.eval (fun p ↦ M₀ p + (2 * (n : ℝ)) * M₁ p) P = 0)
    (t : ℝ) :
    MvPolynomial.eval (fun p ↦ M₀ p + t * M₁ p) P = 0 := by
  let q : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C
    (fun p ↦ Polynomial.C (M₀ p) + Polynomial.C (M₁ p) * Polynomial.X) P
  have hzero : q = 0 := poly_eq_zero_of_eval_two_mul_nat fun n ↦ by
    dsimp [q]
    rw [mvPoly_eval_affine_eq]
    exact hvan n
  rw [← mvPoly_eval_affine_eq M₀ M₁ P t]
  change Polynomial.eval t q = 0
  rw [hzero, Polynomial.eval_zero]

/-- **Polynomial Zariski Density of Sanov's Thin Subgroup**: the real image of
$\Gamma_{\mathrm{Sanov}} = \langle A, B \rangle$ is Zariski-dense in $\mathrm{SL}_2(\mathbb{R})$. -/
theorem isZariskiDenseSL_thinSanovSubgroup :
    IsZariskiDenseSL (thinSanovSubgroup.map (slzToSLR 2)) := by
  intro P hP
  have hA_mem :
      ∀ k : ℤ, upperUnipotentSL2R (2 * (k : ℝ)) ∈ thinSanovSubgroup.map (slzToSLR 2) := by
    intro k
    refine ⟨thinGenA ^ k, Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k, ?_⟩
    ext i j
    change ((thinGenA ^ k : SpecialLinearGroup (Fin 2) ℤ).1.map (Int.castRingHom ℝ)) i j =
      (upperUnipotentSL2R (2 * (k : ℝ))).1 i j
    rw [coe_thinGenA_zpow]
    fin_cases i <;> fin_cases j <;> simp [upperUnipotentSL2R]
  have hB_mem :
      ∀ k : ℤ, lowerUnipotentSL2R (2 * (k : ℝ)) ∈ thinSanovSubgroup.map (slzToSLR 2) := by
    intro k
    refine ⟨thinGenB ^ k, Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k, ?_⟩
    ext i j
    change ((thinGenB ^ k : SpecialLinearGroup (Fin 2) ℤ).1.map (Int.castRingHom ℝ)) i j =
      (lowerUnipotentSL2R (2 * (k : ℝ))).1 i j
    rw [coe_thinGenB_zpow]
    fin_cases i <;> fin_cases j <;> simp [lowerUnipotentSL2R]
  have hstep1 : ∀ (k₁ m₁ : ℤ) (t₃ : ℝ),
      MvPolynomial.eval (fun p : Fin 2 × Fin 2 ↦
        (!![1 + 2 * (k₁ : ℝ) * (2 * (m₁ : ℝ)),
            2 * (k₁ : ℝ) + t₃ + 2 * (k₁ : ℝ) * (2 * (m₁ : ℝ)) * t₃;
            2 * (m₁ : ℝ), 1 + 2 * (m₁ : ℝ) * t₃] p.1 p.2)) P = 0 := by
    intro k₁ m₁ t₃
    set a₁ : ℝ := 2 * (k₁ : ℝ)
    set b₁ : ℝ := 2 * (m₁ : ℝ)
    have hlin (t : ℝ) : (fun p : Fin 2 × Fin 2 ↦
        !![1 + a₁ * b₁, a₁ + t + a₁ * b₁ * t; b₁, 1 + b₁ * t] p.1 p.2) =
        (fun p ↦ !![1 + a₁ * b₁, a₁; b₁, 1] p.1 p.2 +
          t * (!![0, 1 + a₁ * b₁; 0, b₁] p.1 p.2)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
      · ring
      · ring
    rw [hlin t₃]
    exact mvPoly_eval_affine_line P (fun p ↦ !![1 + a₁ * b₁, a₁; b₁, 1] p.1 p.2)
      (fun p ↦ !![0, 1 + a₁ * b₁; 0, b₁] p.1 p.2) (fun n ↦ by
        rw [← hlin (2 * (n : ℝ))]
        have hmem := Subgroup.mul_mem _
          (Subgroup.mul_mem _ (hA_mem k₁) (hB_mem m₁)) (hA_mem (n : ℤ))
        have hval := hP _ hmem
        rwa [coe_bruhat_mul, Int.cast_natCast] at hval) t₃
  have hstep2 : ∀ (k₁ : ℤ) (t₂ t₃ : ℝ),
      MvPolynomial.eval (fun p : Fin 2 × Fin 2 ↦
        (!![1 + 2 * (k₁ : ℝ) * t₂,
            2 * (k₁ : ℝ) + t₃ + 2 * (k₁ : ℝ) * t₂ * t₃;
            t₂, 1 + t₂ * t₃] p.1 p.2)) P = 0 := by
    intro k₁ t₂ t₃
    set a₁ : ℝ := 2 * (k₁ : ℝ)
    have hlin (s : ℝ) : (fun p : Fin 2 × Fin 2 ↦
        !![1 + a₁ * s, a₁ + t₃ + a₁ * s * t₃; s, 1 + s * t₃] p.1 p.2) =
        (fun p ↦ !![1, a₁ + t₃; 0, 1] p.1 p.2 +
          s * (!![a₁, a₁ * t₃; 1, t₃] p.1 p.2)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
      · ring
      · ring
    rw [hlin t₂]
    exact mvPoly_eval_affine_line P (fun p ↦ !![1, a₁ + t₃; 0, 1] p.1 p.2)
      (fun p ↦ !![a₁, a₁ * t₃; 1, t₃] p.1 p.2) (fun n ↦ by
        rw [← hlin (2 * (n : ℝ))]
        simpa [a₁] using hstep1 k₁ (n : ℤ) t₃) t₂
  have hstep3 : ∀ t₁ t₂ t₃ : ℝ,
      MvPolynomial.eval (fun p : Fin 2 × Fin 2 ↦
        ((upperUnipotentSL2R t₁ * lowerUnipotentSL2R t₂ *
          upperUnipotentSL2R t₃).1 p.1 p.2)) P = 0 := by
    intro t₁ t₂ t₃
    rw [coe_bruhat_mul]
    have hlin (r : ℝ) : (fun p : Fin 2 × Fin 2 ↦
        !![1 + r * t₂, r + t₃ + r * t₂ * t₃; t₂, 1 + t₂ * t₃] p.1 p.2) =
        (fun p ↦ !![1, t₃; t₂, 1 + t₂ * t₃] p.1 p.2 +
          r * (!![t₂, 1 + t₂ * t₃; 0, 0] p.1 p.2)) := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
      ring
    rw [hlin t₁]
    exact mvPoly_eval_affine_line P (fun p ↦ !![1, t₃; t₂, 1 + t₂ * t₃] p.1 p.2)
      (fun p ↦ !![t₂, 1 + t₂ * t₃; 0, 0] p.1 p.2) (fun n ↦ by
        rw [← hlin (2 * (n : ℝ))]
        simpa using hstep2 (n : ℤ) t₂ t₃) t₁
  have hbruhat : ∀ h : SpecialLinearGroup (Fin 2) ℝ, h.1 1 0 ≠ 0 →
      MvPolynomial.eval (fun p : Fin 2 × Fin 2 ↦ h.1 p.1 p.2) P = 0 := by
    intro h hc
    have hdet : h.1 0 0 * h.1 1 1 - h.1 0 1 * h.1 1 0 = 1 := by
      have hp := h.2; rwa [Matrix.det_fin_two] at hp
    have hfac : h.1 = (upperUnipotentSL2R ((h.1 0 0 - 1) / h.1 1 0) *
        lowerUnipotentSL2R (h.1 1 0) *
        upperUnipotentSL2R ((h.1 1 1 - 1) / h.1 1 0)).1 := by
      rw [coe_bruhat_mul]
      ext i j
      fin_cases i <;> fin_cases j
      · change h.1 0 0 = 1 + (h.1 0 0 - 1) / h.1 1 0 * h.1 1 0
        field_simp; ring
      · change h.1 0 1 = (h.1 0 0 - 1) / h.1 1 0 + (h.1 1 1 - 1) / h.1 1 0 +
            (h.1 0 0 - 1) / h.1 1 0 * h.1 1 0 * ((h.1 1 1 - 1) / h.1 1 0)
        field_simp; linear_combination -hdet
      · rfl
      · change h.1 1 1 = 1 + h.1 1 0 * ((h.1 1 1 - 1) / h.1 1 0)
        field_simp; ring
    have heq_fn : (fun p : Fin 2 × Fin 2 ↦ h.1 p.1 p.2) =
        (fun p ↦ (upperUnipotentSL2R ((h.1 0 0 - 1) / h.1 1 0) *
          lowerUnipotentSL2R (h.1 1 0) *
          upperUnipotentSL2R ((h.1 1 1 - 1) / h.1 1 0)).1 p.1 p.2) := by
      ext p; rw [← hfac]
    rw [heq_fn]
    exact hstep3 _ _ _
  intro g
  by_cases hc : g.1 1 0 ≠ 0
  · exact hbruhat g hc
  · have hc0 : g.1 1 0 = 0 := not_ne_iff.mp hc
    have hd_ne : g.1 1 1 ≠ 0 := by
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
        have gp := g.2; rwa [Matrix.det_fin_two] at gp
      rw [hc0, mul_zero, sub_zero] at hdet
      intro hd0; rw [hd0, mul_zero] at hdet; norm_num at hdet
    let g₁ : SpecialLinearGroup (Fin 2) ℝ := g * lowerUnipotentSL2R 1
    have hg₁_mat : g₁.1 = !![g.1 0 0 + g.1 0 1, g.1 0 1; g.1 1 1, g.1 1 1] := by
      change (g * lowerUnipotentSL2R 1).1 = _
      rw [coe_mul_lowerUnipotentSL2R, hc0, one_mul, one_mul, zero_add]
    have hlin (s : ℝ) : (fun p : Fin 2 × Fin 2 ↦ (g₁ * lowerUnipotentSL2R s).1 p.1 p.2) =
        (fun p ↦ g₁.1 p.1 p.2 + s * (!![g.1 0 1, 0; g.1 1 1, 0] p.1 p.2)) := by
      ext ⟨i, j⟩
      rw [coe_mul_lowerUnipotentSL2R, hg₁_mat]
      fin_cases i <;> fin_cases j <;> simp
    have hrestore : (fun p : Fin 2 × Fin 2 ↦ g.1 p.1 p.2) =
        (fun p ↦ g₁.1 p.1 p.2 + (-1 : ℝ) * (!![g.1 0 1, 0; g.1 1 1, 0] p.1 p.2)) := by
      ext ⟨i, j⟩
      rw [hg₁_mat]
      fin_cases i <;> fin_cases j <;> simp [hc0]
    rw [hrestore]
    exact mvPoly_eval_affine_line P (fun p ↦ g₁.1 p.1 p.2)
      (fun p ↦ !![g.1 0 1, 0; g.1 1 1, 0] p.1 p.2) (fun n ↦ by
        rw [← hlin (2 * (n : ℝ))]
        refine hbruhat (g₁ * lowerUnipotentSL2R (2 * (n : ℝ))) ?_
        rw [coe_mul_lowerUnipotentSL2R, hg₁_mat]
        change g.1 1 1 + 2 * (n : ℝ) * g.1 1 1 ≠ 0
        rw [show g.1 1 1 + 2 * (n : ℝ) * g.1 1 1 = g.1 1 1 * (2 * (n : ℝ) + 1) by ring]
        exact mul_ne_zero hd_ne (by positivity)) (-1)

end PaperLib.Dynamics.BenoistQuint
