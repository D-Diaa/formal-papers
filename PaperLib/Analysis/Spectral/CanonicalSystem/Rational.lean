module

public import PaperLib.Analysis.Spectral.CanonicalSystem.Herglotz
public import PaperLib.Analysis.Spectral.CanonicalSystem.MoebiusSphere
public import PaperLib.Analysis.Spectral.CanonicalSystem.SymplecticProjection
public import PaperLib.Analysis.Spectral.CanonicalSystem.TransferMatrix
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.List.Chain

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Linear Singular Products and Rational Herglotz Factorization

This module develops linear singular-factor products, real polynomial matrix entries, and the
rational generalized Herglotz factorization for two-dimensional canonical systems (following
C. Remling, *Spectral Theory of Canonical Systems*, de Gruyter, 2018, Lemma 5.9):

1. **Linear singular-factor products and real polynomial matrix entries**:
   Ordered products `CanonicalSystem.linearSingularProd`, reduced factor lists
   `CanonicalSystem.IsReducedLinearSingularList`, real polynomial matrix functions
   `CanonicalSystem.HasRealPolyEntries`, determinant-$1$ properties, and closure/degree bounds.
2. **Rational Herglotz factorization**:
   Every rational generalized Herglotz function $F(\tau) = \pi(u(\tau), v(\tau))$ with real
   polynomial coordinates factors as $S(\tau)^{-1} \cdot y$ with $y \in \mathbb{R}_\infty$
   (`CanonicalSystem.exists_linearSingularProd_of_rational_herglotz` and
   `CanonicalSystem.exists_linearSingularProd_of_herglotz_projSphere_poly`).

## Main declarations

* `CanonicalSystem.linearSingularProd`, `CanonicalSystem.IsReducedLinearSingularList`,
  `CanonicalSystem.HasRealPolyEntries`, `CanonicalSystem.det_linearSingularFactor`,
  `CanonicalSystem.det_linearSingularProd`,
  `CanonicalSystem.isTransferMatrixFun_linearSingularProd`,
  `CanonicalSystem.exists_realPolyMatrix_natDegree_le_linearSingularProd`
* `CanonicalSystem.exists_linearSingularProd_of_rational_herglotz`,
  `CanonicalSystem.exists_linearSingularProd_of_herglotz_projSphere_poly`
-/

public section

open Filter Matrix Set Topology
open scoped Manifold OnePoint

namespace CanonicalSystem

private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  rw [← Matrix.ext_iff]; simp only [Fin.forall_fin_two]; exact ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩

/-! ### Linear singular-factor products and real polynomial matrix entries -/

/-- Ordered product $\prod_{k=1}^n (I_2 + L_k z J P_k)$ of linear singular-interval transfer
matrices. -/
noncomputable def linearSingularProd
    (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (factors.map fun q ↦ linearSingularFactor q.1 q.2 z).prod

theorem linearSingularProd_def (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (z : ℂ) :
    linearSingularProd factors z = (factors.map fun q ↦ linearSingularFactor q.1 q.2 z).prod := by
  rfl

@[simp, grind =] theorem linearSingularProd_nil (z : ℂ) : linearSingularProd [] z = 1 := by rfl

@[simp, grind =] theorem linearSingularProd_cons (q : ℝ × Matrix (Fin 2) (Fin 2) ℝ)
    (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (z : ℂ) :
    linearSingularProd (q :: factors) z =
      linearSingularFactor q.1 q.2 z * linearSingularProd factors z := by
  simp [linearSingularProd_def]

/-- Multiplicativity of `linearSingularProd` under list concatenation. -/
theorem linearSingularProd_append (f₁ f₂ : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (z : ℂ) :
    linearSingularProd (f₁ ++ f₂) z = linearSingularProd f₁ z * linearSingularProd f₂ z := by
  simp [linearSingularProd_def]

@[grind =] theorem linearSingularProd_singleton (q : ℝ × Matrix (Fin 2) (Fin 2) ℝ)
    (z : ℂ) : linearSingularProd [q] z = linearSingularFactor q.1 q.2 z := by
  simp [linearSingularProd_def]

@[simp, grind =] theorem linearSingularProd_zero
    (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) : linearSingularProd factors 0 = 1 := by
  induction factors with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Any product of linear singular factors with rank-one orthogonal projections belongs to
`IsEntireRealSL2`. -/
theorem isEntireRealSL2_linearSingularProd {factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    (hf : ∀ q ∈ factors, IsRankOneProj q.2) : IsEntireRealSL2 (linearSingularProd factors) := by
  induction factors with
  | nil => exact isEntireRealSL2_one
  | cons q rest ih =>
    simpa [linearSingularProd_cons] using
      (isEntireRealSL2_linearSingularFactor q.1 (hf q List.mem_cons_self)).mul
        (ih fun r hr ↦ hf r (List.mem_cons_of_mem q hr))

/-- Every linear singular factor with a rank-one orthogonal projection has determinant $1$. -/
theorem det_linearSingularFactor (L : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : IsRankOneProj P) (z : ℂ) : (linearSingularFactor L P z).det = 1 :=
  ((isEntireRealSL2_iff _).mp (isEntireRealSL2_linearSingularFactor L hP)).2.1 z

/-- Every linear singular product of rank-one orthogonal projections has determinant $1$. -/
theorem det_linearSingularProd {factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    (hf : ∀ q ∈ factors, IsRankOneProj q.2) (z : ℂ) : (linearSingularProd factors z).det = 1 :=
  ((isEntireRealSL2_iff _).mp (isEntireRealSL2_linearSingularProd hf)).2.1 z

/-- Any product of linear singular factors with nonnegative lengths and rank-one orthogonal
projections is a normalized transfer matrix function. -/
theorem isTransferMatrixFun_linearSingularProd {factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    (hf : ∀ q ∈ factors, 0 ≤ q.1 ∧ IsRankOneProj q.2) :
    IsTransferMatrixFun (linearSingularProd factors) := by
  induction factors with
  | nil => exact isTransferMatrixFun_one
  | cons q rest ih =>
    obtain ⟨hqL, hqP⟩ := hf q List.mem_cons_self
    simpa [linearSingularProd_cons] using
      ((isTransferMatrixFun_linearSingularFactor_iff hqP).mpr hqL).mul
        (ih fun r hr ↦ hf r (List.mem_cons_of_mem q hr))

/-- A list of linear singular-factor parameters $(L_k, P_k)$ is reduced (non-redundant) if every
length $L_k$ is strictly positive, every $P_k$ is a rank-one orthogonal projection, and adjacent
projections are distinct. -/
def IsReducedLinearSingularList (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) : Prop :=
  (∀ q ∈ factors, 0 < q.1 ∧ IsRankOneProj q.2) ∧ (factors.map Prod.snd).IsChain (· ≠ ·)

theorem isReducedLinearSingularList_def (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) :
    IsReducedLinearSingularList factors =
      ((∀ q ∈ factors, 0 < q.1 ∧ IsRankOneProj q.2) ∧
        (factors.map Prod.snd).IsChain (· ≠ ·)) := by rfl

@[simp, grind =] theorem isReducedLinearSingularList_iff
    {factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)} :
    IsReducedLinearSingularList factors ↔
      (∀ q ∈ factors, 0 < q.1 ∧ IsRankOneProj q.2) ∧
        (factors.map Prod.snd).IsChain (· ≠ ·) := by rfl

theorem isReducedLinearSingularList_nil : IsReducedLinearSingularList [] := by simp

/-- Every reduced linear singular list defines a normalized transfer matrix function. -/
theorem IsReducedLinearSingularList.isTransferMatrixFun
    {factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)} (hf : IsReducedLinearSingularList factors) :
    IsTransferMatrixFun (linearSingularProd factors) := by
  obtain ⟨hpos, _⟩ := isReducedLinearSingularList_iff.mp hf
  exact isTransferMatrixFun_linearSingularProd fun q hq ↦ ⟨(hpos q hq).1.le, (hpos q hq).2⟩

/-- A matrix-valued function $A : \mathbb{C} \to M_2(\mathbb{C})$ has real polynomial entries if
each entry $z \mapsto A(z)_{ij}$ is the complex evaluation of a real polynomial. -/
def HasRealPolyEntries (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ),
    ∀ z : ℂ, ∀ i j : Fin 2, A z i j = Polynomial.aeval z (M i j)

theorem hasRealPolyEntries_def (A : ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    HasRealPolyEntries A = (∃ M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ),
      ∀ z : ℂ, ∀ i j : Fin 2, A z i j = Polynomial.aeval z (M i j)) := by rfl

@[simp, grind =] theorem hasRealPolyEntries_iff {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} :
    HasRealPolyEntries A ↔ ∃ M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ),
      ∀ z : ℂ, ∀ i j : Fin 2, A z i j = Polynomial.aeval z (M i j) := by rfl

/-- The constant identity matrix function has real polynomial entries. -/
theorem hasRealPolyEntries_one : HasRealPolyEntries (fun _ ↦ 1) :=
  ⟨1, fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- Any constant lifted real matrix function has real polynomial entries. -/
theorem hasRealPolyEntries_const_liftRealMatrix (S : Matrix (Fin 2) (Fin 2) ℝ) :
    HasRealPolyEntries (fun _ ↦ liftRealMatrix S) :=
  ⟨fun i j ↦ Polynomial.C (S i j), fun _ _ _ ↦ by simp⟩

/-- Pointwise matrix multiplication preserves `HasRealPolyEntries`. -/
theorem HasRealPolyEntries.mul {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : HasRealPolyEntries A) (hB : HasRealPolyEntries B) :
    HasRealPolyEntries (fun z ↦ A z * B z) := by
  obtain ⟨MA, hMA⟩ := hasRealPolyEntries_iff.mp hA
  obtain ⟨MB, hMB⟩ := hasRealPolyEntries_iff.mp hB
  exact ⟨MA * MB, fun z i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_two, hMA, hMB]⟩

/-- Pointwise inversion of a determinant-$1$ matrix function preserves `HasRealPolyEntries`. -/
theorem HasRealPolyEntries.inv {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : HasRealPolyEntries A) (hdet : ∀ z : ℂ, (A z).det = 1) :
    HasRealPolyEntries (fun z ↦ (A z)⁻¹) := by
  obtain ⟨M, hM⟩ := hasRealPolyEntries_iff.mp hA
  refine ⟨Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]], fun z i j ↦ ?_⟩
  have hinv : (A z)⁻¹ = Matrix.of ![![A z 1 1, -A z 0 1], ![-A z 1 0, A z 0 0]] := by
    rw [inv_eq_symplecticJ_conj_of_det_eq_one (hdet z)]
    apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only; rw [hinv]; fin_cases i <;> fin_cases j <;> simp [hM]

/-- Conjugation by `signMatrix` preserves `HasRealPolyEntries`. -/
theorem HasRealPolyEntries.conjSign {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : HasRealPolyEntries A) :
    HasRealPolyEntries (fun z ↦ signMatrix * A z * signMatrix) := by
  obtain ⟨M, hM⟩ := hasRealPolyEntries_iff.mp hA
  refine ⟨Matrix.of ![![M 0 0, -M 0 1], ![-M 1 0, M 1 1]], fun z i j ↦ ?_⟩
  have hS : signMatrix * A z * signMatrix =
      Matrix.of ![![A z 0 0, -A z 0 1], ![-A z 1 0, A z 1 1]] := by
    apply mat2_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  dsimp only; rw [hS]; fin_cases i <;> fin_cases j <;> simp [hM]

/-- Every polynomial singular factor `singularFactor p P` has real polynomial entries. -/
theorem hasRealPolyEntries_singularFactor (p : Polynomial ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    HasRealPolyEntries (singularFactor p P) := by
  refine ⟨fun i j ↦ Polynomial.C ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) +
      p * Polynomial.C ((symplecticJReal * P) i j), fun z i j ↦ ?_⟩
  simp only [singularFactor_def, ← liftRealMatrix_symplecticJReal, ← liftRealMatrix_mul,
    Matrix.add_apply, Matrix.smul_apply, liftRealMatrix_apply, smul_eq_mul, map_add, map_mul,
    Polynomial.aeval_C, Complex.coe_algebraMap]
  fin_cases i <;> fin_cases j <;> simp

/-- Every linear singular factor `linearSingularFactor L P` has real polynomial entries. -/
theorem hasRealPolyEntries_linearSingularFactor (L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    HasRealPolyEntries (linearSingularFactor L P) := by
  rw [show linearSingularFactor L P = singularFactor (Polynomial.C L * Polynomial.X) P from
    funext (linearSingularFactor_eq_singularFactor L P)]
  exact hasRealPolyEntries_singularFactor _ _

/-- Every linear singular product of length $n$ is represented by a real polynomial matrix whose
entries have polynomial degree at most $n$. -/
theorem exists_realPolyMatrix_natDegree_le_linearSingularProd
    (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) :
    ∃ M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ),
      (∀ i j : Fin 2, (M i j).natDegree ≤ factors.length) ∧
      ∀ z : ℂ, ∀ i j : Fin 2, linearSingularProd factors z i j = Polynomial.aeval z (M i j) := by
  induction factors with
  | nil =>
    exact ⟨1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp,
      fun _ i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  | cons q rest ih =>
    obtain ⟨MR, hdegR, hMR⟩ := ih
    let MQ : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) := fun i j ↦
      Polynomial.C ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) +
        Polynomial.C (q.1 * (symplecticJReal * q.2) i j) * Polynomial.X
    have hdegQ : ∀ i j : Fin 2, (MQ i j).natDegree ≤ 1 := fun i j ↦
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C _).le.trans zero_le_one)
        (Polynomial.natDegree_mul_le.trans
          (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add])))
    have hMQ : ∀ z : ℂ, ∀ i j : Fin 2,
        linearSingularFactor q.1 q.2 z i j = Polynomial.aeval z (MQ i j) := fun z i j ↦ by
      simp only [MQ, linearSingularFactor_def, ← liftRealMatrix_symplecticJReal,
        ← liftRealMatrix_mul, Matrix.add_apply, Matrix.smul_apply, liftRealMatrix_apply,
        smul_eq_mul, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Complex.coe_algebraMap]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    refine ⟨MQ * MR, fun i j ↦ ?_, fun z i j ↦ ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, List.length_cons]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_mul_le.trans (add_le_add (hdegQ i 0) (hdegR 0 j))).trans (by omega))
        ((Polynomial.natDegree_mul_le.trans (add_le_add (hdegQ i 1) (hdegR 1 j))).trans (by omega)))
    · simp [linearSingularProd_cons, Matrix.mul_apply, Fin.sum_univ_two, hMQ, hMR]

/-- Every linear singular product `linearSingularProd factors` has real polynomial entries. -/
theorem hasRealPolyEntries_linearSingularProd
    (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) :
    HasRealPolyEntries (linearSingularProd factors) := by
  obtain ⟨M, _, hM⟩ := exists_realPolyMatrix_natDegree_le_linearSingularProd factors
  exact ⟨M, hM⟩

/-! ### Rational Herglotz factorization -/

private lemma tendsto_inv_imagAxis_atTop :
    Tendsto (fun y : ℝ ↦ ((y : ℂ) * Complex.I)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_inv_atTop_zero.congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by simp [abs_of_pos hy])

private lemma tendsto_finset_sum_atTop {s : Finset ℕ} {f : ℕ → ℝ → ℂ} {c : ℕ → ℂ}
    (h : ∀ k ∈ s, Tendsto (f k) atTop (𝓝 (c k))) :
    Tendsto (fun y : ℝ ↦ ∑ k ∈ s, f k y) atTop (𝓝 (∑ k ∈ s, c k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

private lemma tendsto_aeval_imagAxis_div_pow (p : Polynomial ℝ) {m : ℕ} (hm : p.natDegree ≤ m) :
    Tendsto (fun y : ℝ ↦
        Polynomial.aeval ((y : ℂ) * Complex.I) p / ((y : ℂ) * Complex.I) ^ m)
      atTop (𝓝 (p.coeff m : ℂ)) := by
  have hsum : ∀ k ∈ Finset.range (m + 1),
      Tendsto (fun y : ℝ ↦
          (p.coeff k : ℂ) * ((y : ℂ) * Complex.I) ^ k / ((y : ℂ) * Complex.I) ^ m)
        atTop (𝓝 (if k = m then (p.coeff m : ℂ) else 0)) := fun k hk ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff] at hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · simp only [↓reduceIte]
      refine tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      have hz := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
      dsimp only; rw [mul_div_assoc, div_self (pow_ne_zero _ hz), mul_one]
    · simp only [hlt.ne, ↓reduceIte]
      have hpow0 : Tendsto (fun y : ℝ ↦ (((y : ℂ) * Complex.I)⁻¹) ^ (m - k)) atTop (𝓝 0) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hlt)] using tendsto_inv_imagAxis_atTop.pow (m - k)
      have hmul0 := (tendsto_const_nhds (x := (p.coeff k : ℂ))).mul hpow0; rw [mul_zero] at hmul0
      refine hmul0.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      have hz := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
      have hsplit : ((y : ℂ) * Complex.I) ^ m =
          ((y : ℂ) * Complex.I) ^ k * ((y : ℂ) * Complex.I) ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hlt.le]
      dsimp only; rw [hsplit, inv_pow]; field_simp [pow_ne_zero _ hz]
  have htot := tendsto_finset_sum_atTop hsum
  simp only [Finset.sum_ite_eq', Finset.mem_range, lt_add_iff_pos_right, zero_lt_one,
    ↓reduceIte] at htot
  refine htot.congr fun y ↦ ?_
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, Complex.coe_algebraMap]

private lemma eq_zero_of_forall_uhp_aeval_eq_zero {p : Polynomial ℝ}
    (h : ∀ τ : UpperHalfPlane, Polynomial.aeval (τ : ℂ) p = 0) : p = 0 := by
  by_contra hp
  have h0 : Tendsto (fun y : ℝ ↦
        Polynomial.aeval ((y : ℂ) * Complex.I) p / ((y : ℂ) * Complex.I) ^ p.natDegree)
      atTop (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by
      dsimp only; rw [← coe_imagAxis_of_pos hy, h (imagAxis y), zero_div])
  exact Polynomial.leadingCoeff_ne_zero.mpr hp
    (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique (tendsto_aeval_imagAxis_div_pow p le_rfl) h0))

private lemma continuousAt_projSphere_pair {X : Type*} [TopologicalSpace X] {f g : X → ℂ} {x₀ : X}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) (hne : f x₀ ≠ 0 ∨ g x₀ ≠ 0) :
    ContinuousAt (fun x ↦ projSphere ![f x, g x]) x₀ := by
  by_cases hg0 : g x₀ = 0
  · have hf0 : f x₀ ≠ 0 := hne.resolve_right (not_not.mpr hg0)
    have hnegJ : (-symplecticJ).det ≠ 0 := by simp [Matrix.det_neg, symplecticJ_det]
    refine ((continuous_moebiusAct hnegJ).continuousAt.comp
      (OnePoint.continuous_coe.continuousAt.comp (hg.neg.div hf hf0))).congr_of_eventuallyEq ?_
    filter_upwards [hf.eventually_ne hf0] with x hx
    have hvec : (![-g x, f x] : Fin 2 → ℂ) ≠ 0 := fun h ↦ hx (congrFun h 1)
    have hproj : ((-g x / f x : ℂ) : OnePoint ℂ) = projSphere ![-g x, f x] := by
      simp [projSphere_def, hx]
    have hmul : (-symplecticJ) *ᵥ ![-g x, f x] = ![f x, g x] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    dsimp only [Function.comp_apply, Pi.div_apply, Pi.neg_apply]
    rw [hproj, moebiusAct_projSphere _ hvec, hmul]
  · refine (OnePoint.continuous_coe.continuousAt.comp (hf.div hg hg0)).congr_of_eventuallyEq ?_
    filter_upwards [hg.eventually_ne hg0] with x hx
    simp [projSphere_def, hx]

private lemma aeval_ne_zero_or_of_isCoprime {u v : Polynomial ℝ} (hcop : IsCoprime u v) (z : ℂ) :
    Polynomial.aeval z u ≠ 0 ∨ Polynomial.aeval z v ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hcop; by_contra! h0
  have h1 := congrArg (Polynomial.aeval z) hab; simp [h0.1, h0.2] at h1

private theorem exists_isReducedLinearSingularList_eq_prod
    {factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    (hf : ∀ q ∈ factors, 0 < q.1 ∧ IsRankOneProj q.2) :
    ∃ factors' : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ),
      IsReducedLinearSingularList factors' ∧
      linearSingularProd factors' = linearSingularProd factors := by
  induction factors with
  | nil => exact ⟨[], isReducedLinearSingularList_nil, rfl⟩
  | cons q rest ih =>
    obtain ⟨hqL, hqP⟩ := hf q List.mem_cons_self
    obtain ⟨rest', hrest_val, hrest_prod⟩ := ih (fun r hr ↦ hf r (List.mem_cons_of_mem q hr))
    obtain ⟨hrest_pos, hrest_chain⟩ := isReducedLinearSingularList_iff.mp hrest_val
    cases rest' with
    | nil =>
      refine ⟨[q], isReducedLinearSingularList_iff.mpr ⟨?_, by simp⟩, funext fun z ↦ ?_⟩
      · intro r hr; rw [List.mem_singleton] at hr; subst hr; exact ⟨hqL, hqP⟩
      · rw [linearSingularProd_singleton, linearSingularProd_cons, ← hrest_prod,
          linearSingularProd_nil, mul_one]
    | cons r tail =>
      by_cases hqr : q.2 = r.2
      · refine ⟨(q.1 + r.1, r.2) :: tail, isReducedLinearSingularList_iff.mpr ⟨?_, ?_⟩, ?_⟩
        · intro s hs; rcases List.mem_cons.mp hs with rfl | hs_tail
          · obtain ⟨hrL, hrP⟩ := hrest_pos r List.mem_cons_self
            exact ⟨add_pos hqL hrL, hrP⟩
          · exact hrest_pos s (List.mem_cons_of_mem r hs_tail)
        · simpa using hrest_chain
        · obtain ⟨_, hrP⟩ := hrest_pos r List.mem_cons_self
          funext z; rw [linearSingularProd_cons, linearSingularProd_cons, ← hrest_prod,
            linearSingularProd_cons, ← mul_assoc, hqr, linearSingularFactor_mul_same q.1 r.1 hrP]
      · refine ⟨q :: r :: tail, isReducedLinearSingularList_iff.mpr ⟨?_,
          List.IsChain.cons_cons hqr hrest_chain⟩, funext fun z ↦ by simp [← hrest_prod]⟩
        intro s hs; rcases List.mem_cons.mp hs with rfl | hs_rest
        · exact ⟨hqL, hqP⟩
        · exact hrest_pos s hs_rest

private theorem exists_conj_linearSingularProd {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.det = 1)
    {factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)}
    (hf : ∀ q ∈ factors, 0 < q.1 ∧ IsRankOneProj q.2) :
    ∃ factors' : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ),
      (∀ q ∈ factors', 0 < q.1 ∧ IsRankOneProj q.2) ∧
      ∀ z : ℂ, linearSingularProd factors' z =
        (liftRealMatrix S)⁻¹ * linearSingularProd factors z * liftRealMatrix S := by
  have hSunit : IsUnit (liftRealMatrix S).det := by simp [hS]
  induction factors with
  | nil =>
    exact ⟨[], by simp, fun _ ↦ by
      simp only [linearSingularProd_nil, mul_one]; exact (Matrix.nonsing_inv_mul _ hSunit).symm⟩
  | cons q rest ih =>
    obtain ⟨hqL, hqP⟩ := hf q List.mem_cons_self
    obtain ⟨v, hv, hPv⟩ := isRankOneProj_iff_exists_orthProjVec.mp hqP
    obtain ⟨rest', hrest_pos, hrest_eq⟩ := ih (fun r hr ↦ hf r (List.mem_cons_of_mem q hr))
    let c : ℝ := ((Sᵀ *ᵥ v) 0 ^ 2 + (Sᵀ *ᵥ v) 1 ^ 2) / (v 0 ^ 2 + v 1 ^ 2)
    have hc_pos : 0 < c := inv_mul_symplecticJReal_mul_orthProjVec_mul_pos hS hv
    have hSTv : Sᵀ *ᵥ v ≠ 0 := fun h0 ↦ hc_pos.ne' (by simp [c, h0])
    let q' : ℝ × Matrix (Fin 2) (Fin 2) ℝ := (q.1 * c, orthProjVec (Sᵀ *ᵥ v))
    refine ⟨q' :: rest', fun s hs ↦ ?_, fun z ↦ ?_⟩
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨mul_pos hqL hc_pos, isRankOneProj_orthProjVec hSTv⟩
      · exact hrest_pos s hs'
    · have hconj : (liftRealMatrix S)⁻¹ * linearSingularFactor q.1 q.2 z * liftRealMatrix S =
          linearSingularFactor q'.1 q'.2 z := by
        rw [hPv, linearSingularFactor_def, linearSingularFactor_def]
        simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.nonsing_inv_mul _ hSunit]
        have hJ := inv_mul_symplecticJ_mul_liftRealMatrix_orthProjVec_mul hS hv
        have hassoc : (liftRealMatrix S)⁻¹ * (symplecticJ * liftRealMatrix (orthProjVec v)) *
            liftRealMatrix S = (liftRealMatrix S)⁻¹ * symplecticJ *
              liftRealMatrix (orthProjVec v) * liftRealMatrix S := by simp only [mul_assoc]
        rw [hassoc, hJ, smul_smul,
          show (q.1 : ℂ) * z * ((c : ℝ) : ℂ) = (q'.1 : ℂ) * z by dsimp [q']; push_cast; ring]
      rw [linearSingularProd_cons, hrest_eq z, ← hconj, linearSingularProd_cons]
      calc ((liftRealMatrix S)⁻¹ * linearSingularFactor q.1 q.2 z * liftRealMatrix S) *
            ((liftRealMatrix S)⁻¹ * linearSingularProd rest z * liftRealMatrix S)
          = (liftRealMatrix S)⁻¹ * linearSingularFactor q.1 q.2 z *
              (liftRealMatrix S * (liftRealMatrix S)⁻¹) *
              linearSingularProd rest z * liftRealMatrix S := by simp only [mul_assoc]
        _ = (liftRealMatrix S)⁻¹ *
              (linearSingularFactor q.1 q.2 z * linearSingularProd rest z) *
              liftRealMatrix S := by
            rw [Matrix.mul_nonsing_inv _ hSunit, mul_one]; simp only [mul_assoc]

private theorem exists_linearSingularProd_of_isCoprime_herglotz :
    ∀ (d : ℕ) {u v : Polynomial ℝ},
      max u.natDegree v.natDegree ≤ d → IsCoprime u v →
      IsHerglotz (fun τ : UpperHalfPlane ↦
        projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v]) →
      ∃ (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (y : OnePoint ℂ),
        IsReducedLinearSingularList factors ∧ y ∈ extendedReals ∧
        ∀ τ : UpperHalfPlane,
          projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v] =
            moebiusAct (linearSingularProd factors τ)⁻¹ y
  | 0, u, v, hdeg, _, _ => by
    have hu := Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero ((le_max_left _ _).trans hdeg))
    have hv := Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero ((le_max_right _ _).trans hdeg))
    refine ⟨[], projSphere (Complex.ofReal ∘ ![u.coeff 0, v.coeff 0]),
      isReducedLinearSingularList_nil, projSphere_ofReal_mem_extendedReals _, fun τ ↦ ?_⟩
    rw [hu, hv, linearSingularProd_nil, inv_one, moebiusAct_one]
    congr 1; ext i; fin_cases i <;> simp
  | d + 1, u, v, hdeg, hcop, hF => by
    by_cases hlt : max u.natDegree v.natDegree ≤ d
    · exact exists_linearSingularProd_of_isCoprime_herglotz d hlt hcop hF
    · have hmax_eq : max u.natDegree v.natDegree = d + 1 := by omega
      have hu_le : u.natDegree ≤ d + 1 := (le_max_left _ _).trans hmax_eq.le
      have hv_le : v.natDegree ≤ d + 1 := (le_max_right _ _).trans hmax_eq.le
      let a := u.coeff (d + 1); let b := v.coeff (d + 1)
      have hab_ne : (![a, b] : Fin 2 → ℝ) ≠ 0 := by
        rcases max_choice u.natDegree v.natDegree with hmu | hmv
        · rw [hmu] at hmax_eq; have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hmax_eq
          exact fun h ↦ Polynomial.leadingCoeff_ne_zero.mpr hu0
            (by simpa [a, ← hmax_eq, Polynomial.coeff_natDegree] using congrFun h 0)
        · rw [hmv] at hmax_eq; have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hmax_eq
          exact fun h ↦ Polynomial.leadingCoeff_ne_zero.mpr hv0
            (by simpa [b, ← hmax_eq, Polynomial.coeff_natDegree] using congrFun h 1)
      let r := Real.sqrt (a ^ 2 + b ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hab_ne)
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (sum_sq_pos_of_ne_zero hab_ne).le
      let U : Matrix (Fin 2) (Fin 2) ℝ := r⁻¹ • Matrix.of ![![b, -a], ![a, b]]
      have hU_det : U.det = 1 := by
        simp only [U, Matrix.det_fin_two, Matrix.smul_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        field_simp; linear_combination -hr_sq
      let u1 : Polynomial ℝ := Polynomial.C (U 0 0) * u + Polynomial.C (U 0 1) * v
      let v1 : Polynomial ℝ := Polynomial.C (U 1 0) * u + Polynomial.C (U 1 1) * v
      have hdet_poly : Polynomial.C (U 0 0 * U 1 1 - U 0 1 * U 1 0) = (1 : Polynomial ℝ) := by
        have h := hU_det; rw [Matrix.det_fin_two] at h; rw [h, map_one]
      have hu_rec : u = Polynomial.C (U 1 1) * u1 - Polynomial.C (U 0 1) * v1 := by
        calc u = Polynomial.C (U 0 0 * U 1 1 - U 0 1 * U 1 0) * u := by rw [hdet_poly, one_mul]
          _ = Polynomial.C (U 1 1) * u1 - Polynomial.C (U 0 1) * v1 := by
            simp only [u1, v1, map_sub, map_mul]; ring
      have hv_rec : v = -Polynomial.C (U 1 0) * u1 + Polynomial.C (U 0 0) * v1 := by
        calc v = Polynomial.C (U 0 0 * U 1 1 - U 0 1 * U 1 0) * v := by rw [hdet_poly, one_mul]
          _ = -Polynomial.C (U 1 0) * u1 + Polynomial.C (U 0 0) * v1 := by
            simp only [u1, v1, map_sub, map_mul]; ring
      have hcop1 : IsCoprime u1 v1 := by
        obtain ⟨p, q, hpq⟩ := hcop
        exact ⟨p * Polynomial.C (U 1 1) - q * Polynomial.C (U 1 0),
          q * Polynomial.C (U 0 0) - p * Polynomial.C (U 0 1),
          by linear_combination hpq - p * hu_rec - q * hv_rec⟩
      have hu1_deg : u1.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk_gt
        · simp only [u1, Polynomial.coeff_add, Polynomial.coeff_C_mul, U, Matrix.smul_apply,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, a, b]; ring
        · simp [u1, Polynomial.coeff_eq_zero_of_natDegree_lt (hu_le.trans_lt hk_gt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hv_le.trans_lt hk_gt)]
      have hv1_deg_le : v1.natDegree ≤ d + 1 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
          simp [v1, Polynomial.coeff_eq_zero_of_natDegree_lt (hu_le.trans_lt hk),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hv_le.trans_lt hk)]
      have hv1_coeff : v1.coeff (d + 1) = r := by
        simp only [v1, Polynomial.coeff_add, Polynomial.coeff_C_mul, U, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, a, b]
        field_simp; linear_combination -hr_sq
      have hv1_deg : v1.natDegree = d + 1 :=
        le_antisymm hv1_deg_le (Polynomial.le_natDegree_of_ne_zero (hv1_coeff ▸ hr_ne))
      have hu1_ne : u1 ≠ 0 := fun hu1_0 ↦ by
        obtain ⟨p, q, hpq⟩ := hcop1; rw [hu1_0, mul_zero, zero_add] at hpq
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit
          ⟨⟨v1, q, by rw [mul_comm, hpq], hpq⟩, rfl⟩
        rw [hv1_deg] at hdeg0; exact Nat.succ_ne_zero d hdeg0
      let R1 : UpperHalfPlane → OnePoint ℂ := fun τ ↦
        projSphere ![Polynomial.aeval (τ : ℂ) u1, Polynomial.aeval (τ : ℂ) v1]
      have hR1_eq : ∀ τ : UpperHalfPlane, R1 τ = moebiusAct (liftRealMatrix U)
          (projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v]) := fun τ ↦ by
        have hvec_ne : (![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v] :
            Fin 2 → ℂ) ≠ 0 := by
          rcases aeval_ne_zero_or_of_isCoprime hcop τ with h0 | h1
          · exact fun h ↦ h0 (congrFun h 0)
          · exact fun h ↦ h1 (congrFun h 1)
        dsimp only [R1]; rw [moebiusAct_projSphere _ hvec_ne]; congr 1
        ext i; fin_cases i <;> simp [u1, v1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hR1_herg : IsHerglotz R1 := by
        rw [show R1 = fun τ : UpperHalfPlane ↦ moebiusAct (liftRealMatrix U)
          (projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v]) from
          funext hR1_eq]
        exact hF.moebiusAct_liftRealMatrix hU_det
      have hR1_not_infty : ¬ ∀ τ : UpperHalfPlane, R1 τ = ∞ := fun hall ↦ by
        have hv1_zero : v1 = 0 := eq_zero_of_forall_uhp_aeval_eq_zero fun τ ↦ by
          by_contra hvτ; have h := hall τ; dsimp only [R1] at h; simp [projSphere_def, hvτ] at h
        rw [hv1_zero] at hv1_deg; simp at hv1_deg
      have hR1_not_zero : ¬ ∀ τ : UpperHalfPlane, R1 τ = ((0 : ℂ) : OnePoint ℂ) := fun hall ↦
        hu1_ne <| eq_zero_of_forall_uhp_aeval_eq_zero fun τ ↦ by
          have h := hall τ; dsimp only [R1] at h
          by_cases hvτ : Polynomial.aeval (τ : ℂ) v1 = 0
          · rw [projSphere_of_snd_eq_zero hvτ] at h; exact (OnePoint.infty_ne_coe _ h).elim
          · rw [projSphere_of_snd_ne_zero hvτ, OnePoint.coe_eq_coe, div_eq_zero_iff] at h
            exact h.resolve_right hvτ
      have hu1_lim := tendsto_aeval_imagAxis_div_pow u1 hu1_deg
      have hv1_lim := tendsto_aeval_imagAxis_div_pow v1 hv1_deg_le; rw [hv1_coeff] at hv1_lim
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
      have hrat_lim : Tendsto
          (fun y : ℝ ↦ -Complex.I * (y : ℂ) * OnePoint.affineChart (R1 (imagAxis y)))
          atTop (𝓝 ((-u1.coeff d / r : ℝ) : ℂ)) := by
        have hq := hu1_lim.neg.div hv1_lim hrc
        rw [show -(u1.coeff d : ℂ) / (r : ℂ) = ((-u1.coeff d / r : ℝ) : ℂ) by push_cast; ring] at hq
        refine hq.congr' ((eventually_gt_atTop (0 : ℝ)).and (hv1_lim.eventually_ne hrc) |>.mono
          fun y ⟨hy, hvnz⟩ ↦ ?_)
        have hz_ne := mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') Complex.I_ne_zero
        have hv_ne : Polynomial.aeval ((y : ℂ) * Complex.I) v1 ≠ 0 := fun h0 ↦ hvnz (by simp [h0])
        dsimp only [Pi.div_apply, R1]
        rw [coe_imagAxis_of_pos hy, projSphere_of_snd_ne_zero hv_ne, OnePoint.affineChart_coe,
          pow_succ ((y : ℂ) * Complex.I) d,
          show -Complex.I * (y : ℂ) = -((y : ℂ) * Complex.I) by ring]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [pow_ne_zero d hz_ne]
      have hnot_atTop : ¬ Tendsto (fun y : ℝ ↦ y * ‖OnePoint.affineChart (R1 (imagAxis y))‖)
          atTop atTop :=
        not_tendsto_atTop_of_tendsto_nhds (((continuous_norm.tendsto _).comp hrat_lim).congr'
          (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ by simp [abs_of_pos hy]))
      obtain ⟨γ, hγ_pos, hγ_lim⟩ :=
        (hR1_herg.tendsto_mul_norm_atTop_or_exists_tendsto_neg_I_mul_imagAxis
          hR1_not_infty hR1_not_zero).resolve_left hnot_atTop
      have hγ_eq : γ = -u1.coeff d / r :=
        Complex.ofReal_injective (tendsto_nhds_unique hγ_lim hrat_lim)
      have hcancel : γ⁻¹ * u1.coeff d + r = 0 := by
        have hγ_ne : γ ≠ 0 := hγ_pos.ne'
        have hmul : γ * r = -u1.coeff d := by rw [hγ_eq]; field_simp
        calc γ⁻¹ * u1.coeff d + r = γ⁻¹ * (u1.coeff d + γ * r) := by field_simp
          _ = 0 := by rw [hmul]; ring
      let v2 : Polynomial ℝ := Polynomial.C γ⁻¹ * Polynomial.X * u1 + v1
      have hv2_deg : v2.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hk_gt
        · simp only [v2, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul, hv1_coeff]; exact hcancel
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
          rw [show v2 = Polynomial.C γ⁻¹ * (Polynomial.X * u1) + v1 by simp [v2, mul_assoc],
            Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (hu1_deg.trans_lt (by omega)),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hv1_deg_le.trans_lt hk_gt), mul_zero,
            add_zero]
      have hcop2 : IsCoprime u1 v2 := by
        obtain ⟨p, q, hpq⟩ := hcop1
        exact ⟨p - q * (Polynomial.C γ⁻¹ * Polynomial.X), q, by dsimp [v2]; linear_combination hpq⟩
      let P1 := orthProjVec ![1, 0]
      have hP1 : IsRankOneProj P1 :=
        isRankOneProj_orthProjVec (fun h ↦ one_ne_zero (congrFun h 0))
      have hpeel_eq : ∀ τ : UpperHalfPlane,
          moebiusAct (linearSingularFactor γ⁻¹ P1 τ) (R1 τ) =
            projSphere ![Polynomial.aeval (τ : ℂ) u1, Polynomial.aeval (τ : ℂ) v2] := fun τ ↦ by
        have hvec_ne : (![Polynomial.aeval (τ : ℂ) u1, Polynomial.aeval (τ : ℂ) v1] :
            Fin 2 → ℂ) ≠ 0 := by
          rcases aeval_ne_zero_or_of_isCoprime hcop1 τ with h0 | h1
          · exact fun h ↦ h0 (congrFun h 0)
          · exact fun h ↦ h1 (congrFun h 1)
        have hmat : linearSingularFactor γ⁻¹ P1 τ =
            Matrix.of ![![1, 0], ![((γ⁻¹ : ℝ) : ℂ) * (τ : ℂ), 1]] := by
          rw [linearSingularFactor_def]
          apply mat2_ext <;> simp [P1, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp only [R1]; rw [moebiusAct_projSphere _ hvec_ne, hmat]; congr 1
        ext i; fin_cases i <;> simp [v2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hM_herg : IsHerglotz (fun τ : UpperHalfPlane ↦
          projSphere ![Polynomial.aeval (τ : ℂ) u1, Polynomial.aeval (τ : ℂ) v2]) := by
        simpa only [← hpeel_eq] using
          hR1_herg.isHerglotz_linearSingularFactor_act_of_tendsto hR1_not_infty hγ_pos hγ_lim
      obtain ⟨f₀, y₀, hf₀_val, hy₀_mem, hf₀_act⟩ :=
        exists_linearSingularProd_of_isCoprime_herglotz d (max_le hu1_deg hv2_deg) hcop2 hM_herg
      obtain ⟨hf₀_pos, _⟩ := isReducedLinearSingularList_iff.mp hf₀_val
      let f₁ := f₀ ++ [(γ⁻¹, P1)]
      have hf₁_pos : ∀ q ∈ f₁, 0 < q.1 ∧ IsRankOneProj q.2 := fun q hq ↦ by
        rcases List.mem_append.mp hq with hq0 | hq1
        · exact hf₀_pos q hq0
        · rw [List.mem_singleton] at hq1; subst hq1; exact ⟨inv_pos.mpr hγ_pos, hP1⟩
      obtain ⟨f₂, hf₂_pos, hf₂_conj⟩ := exists_conj_linearSingularProd hU_det hf₁_pos
      obtain ⟨factors, hfactors_val, hfactors_prod⟩ :=
        exists_isReducedLinearSingularList_eq_prod hf₂_pos
      have hUinv_det : U⁻¹.det = 1 := by simp [hU_det]
      refine ⟨factors, moebiusAct (liftRealMatrix U⁻¹) y₀, hfactors_val,
        (moebiusAct_liftRealMatrix_mem_extendedReals_iff hUinv_det y₀).mpr hy₀_mem, fun τ ↦ ?_⟩
      have hU_ne : (liftRealMatrix U).det ≠ 0 := by simp [hU_det]
      have hUinv_ne : (liftRealMatrix U)⁻¹.det ≠ 0 := by simp [hU_det]
      have hA_det := det_linearSingularFactor γ⁻¹ hP1 τ
      have hB_det := det_linearSingularProd (fun q hq ↦ (hf₀_pos q hq).2) τ
      have hR1_rep : R1 τ = moebiusAct (linearSingularProd f₁ τ)⁻¹ y₀ := by
        have hstep := congrArg (moebiusAct (linearSingularFactor γ⁻¹ P1 τ)⁻¹)
          ((hpeel_eq τ).trans (hf₀_act τ))
        rw [moebiusAct_inv_moebiusAct (by simp [hA_det]),
          ← moebiusAct_mul (by simp [hA_det]) (by simp [hB_det]), ← Matrix.mul_inv_rev] at hstep
        simpa [f₁, linearSingularProd_append] using hstep
      have hUunit : IsUnit (liftRealMatrix U).det := by simp [hU_det]
      have hf₂_inv : (linearSingularProd f₂ τ)⁻¹ =
          (liftRealMatrix U)⁻¹ * (linearSingularProd f₁ τ)⁻¹ * liftRealMatrix U := by
        rw [hf₂_conj τ, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
          Matrix.nonsing_inv_nonsing_inv _ hUunit, ← mul_assoc]
      have hf₁_det := det_linearSingularProd (fun q hq ↦ (hf₁_pos q hq).2) τ
      have hf₁i_ne : (linearSingularProd f₁ τ)⁻¹.det ≠ 0 := by simp [hf₁_det]
      have hmul_ne : ((liftRealMatrix U)⁻¹ * (linearSingularProd f₁ τ)⁻¹).det ≠ 0 := by
        rw [Matrix.det_mul]; exact mul_ne_zero hUinv_ne hf₁i_ne
      rw [show projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v] =
          moebiusAct (liftRealMatrix U)⁻¹ (R1 τ) by rw [hR1_eq τ, moebiusAct_inv_moebiusAct hU_ne],
        hR1_rep, hfactors_prod, hf₂_inv, ← liftRealMatrix_inv,
        moebiusAct_mul hmul_ne hU_ne, moebiusAct_mul hUinv_ne hf₁i_ne,
        moebiusAct_moebiusAct_inv hU_ne]

/-- **Remling Lemma 5.9 (part 1 — rational Herglotz factorization)**: Every generalized Herglotz
function $F : \mathbb{H} \to \widehat{\mathbb{C}}$ agreeing with $\pi(u(\tau), v(\tau))$ wherever
the real polynomials $u, v \in \mathbb{R}[X]$ (not both zero) do not simultaneously vanish admits
a factorization $F(\tau) = S(\tau)^{-1} \cdot y$ for a reduced linear singular list and a boundary
point $y \in \mathbb{R}_\infty$. -/
theorem exists_linearSingularProd_of_rational_herglotz {u v : Polynomial ℝ}
    (huv : u ≠ 0 ∨ v ≠ 0) {F : UpperHalfPlane → OnePoint ℂ} (hF : IsHerglotz F)
    (hrep : ∀ τ : UpperHalfPlane,
      Polynomial.aeval (τ : ℂ) u ≠ 0 ∨ Polynomial.aeval (τ : ℂ) v ≠ 0 →
      F τ = projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v]) :
    ∃ (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (y : OnePoint ℂ),
      IsReducedLinearSingularList factors ∧ y ∈ extendedReals ∧
      ∀ τ : UpperHalfPlane, F τ = moebiusAct (linearSingularProd factors τ)⁻¹ y := by
  classical
  have hg_ne : EuclideanDomain.gcd u v ≠ 0 := fun hg0 ↦ by
    obtain ⟨hu0, hv0⟩ := EuclideanDomain.gcd_eq_zero_iff.mp hg0
    exact huv.elim (fun h ↦ h hu0) (fun h ↦ h hv0)
  have hbez₀ := EuclideanDomain.gcd_eq_gcd_ab u v
  obtain ⟨u', hu'⟩ := EuclideanDomain.gcd_dvd_left u v
  obtain ⟨v', hv'⟩ := EuclideanDomain.gcd_dvd_right u v
  set g : Polynomial ℝ := EuclideanDomain.gcd u v
  have hu_g : u = g * u' := hu'; have hv_g : v = g * v' := hv'; clear hu' hv'
  have hcop : IsCoprime u' v' := by
    refine ⟨EuclideanDomain.gcdA u v, EuclideanDomain.gcdB u v, (mul_left_cancel₀ hg_ne ?_).symm⟩
    calc g * 1 = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v := by
          rw [mul_one]; exact hbez₀
      _ = g * (EuclideanDomain.gcdA u v * u' + EuclideanDomain.gcdB u v * v') := by
          rw [hu_g, hv_g]; ring
  let G : UpperHalfPlane → OnePoint ℂ := fun τ ↦
    projSphere ![Polynomial.aeval (τ : ℂ) u', Polynomial.aeval (τ : ℂ) v']
  have hpoly_diff : ∀ p : Polynomial ℝ, Differentiable ℂ (fun z : ℂ ↦ Polynomial.aeval z p) :=
    fun p ↦ by
      rw [show (fun z : ℂ ↦ Polynomial.aeval z p) = fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z
        from funext fun z ↦ by rw [Polynomial.aeval_def, Polynomial.eval_map]]
      exact (p.map (algebraMap ℝ ℂ)).differentiable
  have hFG : F = G := by
    funext τ₀
    obtain ⟨hF_mdiff, _⟩ := isHerglotz_iff.mp hF
    let τ_seq : ℕ → UpperHalfPlane := fun n ↦
      ⟨(τ₀ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), by simpa using τ₀.im_pos⟩
    have hseq_c : Tendsto (fun n : ℕ ↦ (τ_seq n : ℂ)) atTop (𝓝 (τ₀ : ℂ)) := by
      simpa [τ_seq] using tendsto_const_nhds.add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
    have hseq_ne : Tendsto (fun n : ℕ ↦ (τ_seq n : ℂ)) atTop (𝓝[≠] (τ₀ : ℂ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_c, Eventually.of_forall fun n ↦ by
        change (τ₀ : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ (τ₀ : ℂ)
        rw [ne_eq, add_eq_left, Complex.ofReal_eq_zero]
        positivity⟩
    have hseq_uhp : Tendsto τ_seq atTop (𝓝 τ₀) :=
      UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr hseq_c
    have hfreq_g : ∃ᶠ n : ℕ in atTop, Polynomial.aeval (τ_seq n : ℂ) g ≠ 0 := by
      rw [Filter.not_eventually.symm]; intro hev
      have hfreq_z : ∃ᶠ z : ℂ in 𝓝[≠] (τ₀ : ℂ), Polynomial.aeval z g = (0 : ℂ) :=
        hseq_ne.frequently (Filter.Eventually.frequently (by simpa using hev))
      have hall_z : (fun z : ℂ ↦ Polynomial.aeval z g) = 0 := AnalyticOnNhd.eq_of_frequently_eq
        (fun z _ ↦ (hpoly_diff g).analyticAt z) (fun z _ ↦ analyticAt_const) hfreq_z
      exact hg_ne (eq_zero_of_forall_uhp_aeval_eq_zero fun τ ↦ congrFun hall_z τ)
    have hfreq_eq : ∃ᶠ n : ℕ in atTop, F (τ_seq n) = G (τ_seq n) := by
      refine hfreq_g.mono fun n hng ↦ ?_
      have hnoz_uv : Polynomial.aeval (τ_seq n : ℂ) u ≠ 0 ∨
          Polynomial.aeval (τ_seq n : ℂ) v ≠ 0 := by
        rcases aeval_ne_zero_or_of_isCoprime hcop (τ_seq n) with hu'0 | hv'0
        · left; rw [hu_g, map_mul]; exact mul_ne_zero hng hu'0
        · right; rw [hv_g, map_mul]; exact mul_ne_zero hng hv'0
      rw [hrep (τ_seq n) hnoz_uv]
      have hsmul : ![Polynomial.aeval (τ_seq n : ℂ) u, Polynomial.aeval (τ_seq n : ℂ) v] =
          Polynomial.aeval (τ_seq n : ℂ) g •
            ![Polynomial.aeval (τ_seq n : ℂ) u', Polynomial.aeval (τ_seq n : ℂ) v'] := by
        rw [hu_g, hv_g, map_mul, map_mul]; ext i; fin_cases i <;> rfl
      rw [hsmul, projSphere_smul hng]
    exact tendsto_nhds_unique_of_frequently_eq
      (hF_mdiff.continuous.continuousAt.tendsto.comp hseq_uhp)
      ((continuousAt_projSphere_pair
        ((hpoly_diff u').continuous.continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt)
        ((hpoly_diff v').continuous.continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt)
        (aeval_ne_zero_or_of_isCoprime hcop τ₀)).tendsto.comp hseq_uhp)
      hfreq_eq
  rw [hFG] at hF ⊢
  exact exists_linearSingularProd_of_isCoprime_herglotz
    (max u'.natDegree v'.natDegree) le_rfl hcop hF

/-- Everywhere-nonvanishing form of **Remling Lemma 5.9 (part 1)**: if real polynomials
$u, v \in \mathbb{R}[X]$ have no common zero in $\mathbb{H}$ and
$\tau \mapsto \pi(u(\tau), v(\tau))$ is a generalized Herglotz function, then it factors as
$S(\tau)^{-1} \cdot y$ for a reduced linear singular list and $y \in \mathbb{R}_\infty$. -/
theorem exists_linearSingularProd_of_herglotz_projSphere_poly {u v : Polynomial ℝ}
    (hnoz : ∀ τ : UpperHalfPlane,
      Polynomial.aeval (τ : ℂ) u ≠ 0 ∨ Polynomial.aeval (τ : ℂ) v ≠ 0)
    (hF : IsHerglotz (fun τ : UpperHalfPlane ↦
      projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v])) :
    ∃ (factors : List (ℝ × Matrix (Fin 2) (Fin 2) ℝ)) (y : OnePoint ℂ),
      IsReducedLinearSingularList factors ∧ y ∈ extendedReals ∧
      ∀ τ : UpperHalfPlane,
        projSphere ![Polynomial.aeval (τ : ℂ) u, Polynomial.aeval (τ : ℂ) v] =
          moebiusAct (linearSingularProd factors τ)⁻¹ y := by
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    rcases hnoz UpperHalfPlane.I with hu | hv
    · left; intro h0; simp [h0] at hu
    · right; intro h0; simp [h0] at hv
  exact exists_linearSingularProd_of_rational_herglotz huv hF fun _ _ ↦ rfl

end CanonicalSystem
