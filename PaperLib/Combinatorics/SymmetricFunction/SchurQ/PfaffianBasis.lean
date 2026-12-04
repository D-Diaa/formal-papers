module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.SchurQ.StrictBasis
public import PaperLib.LinearAlgebra.Determinant.Pfaffian

import PaperLib.Combinatorics.Young.HookSum

/-!
# Macdonald's Pfaffian Schur $Q$-Basis and the Power-Sum-Doubling Endomorphism

In `SchurQ.SchurQAlg R` ($\Omega_R$), `SchurQ.skewSchurQ R ⊥ (ofPartition μ)` represents
$\theta(s_\mu)$, whereas Macdonald's classical **Schur $Q$-functions** $Q_\lambda$ (*Symmetric
Functions and Hall Polynomials*, Chapter III, §8) are defined for strict partitions
$\lambda = (\lambda_1 > \dots > \lambda_\ell > 0)$ as the Pfaffians of the alternating two-row
matrix $(Q_{\lambda_i, \lambda_j})$ (with a trailing zero part appended when $\ell$ is odd).

This module constructs $Q_{a, b}$, the alternating pair matrix, and the Pfaffian Schur $Q$-functions
over **every** commutative ring `R`, proves sum-of-squares unitriangularity against the monomial
generators $q_\lambda = \prod_i q_{\lambda_i}$ to establish the graded basis
`SchurQ.pfaffianSchurQBasisDegree R n` and global basis `SchurQ.pfaffianSchurQBasis R`, and
constructs the universal characteristic-free **power-sum-doubling algebra endomorphism**
`SchurQ.powerDoubleEndo R : SchurQAlg R →ₐ[R] SchurQAlg R` ($\Theta(q_n) = \sum_{a+b=n} q_a q_b$,
$\Theta(\theta(p_r)) = 2 \theta(p_r)$).

## Main declarations

- `SchurQ.qPair`, `SchurQ.qPair_self`, `SchurQ.qPair_swap`, `SchurQ.qPair_of_gt`,
  `SchurQ.qPair_zero_right`, `SchurQ.qPair_mem_degreeSubmodule`, `SchurQ.map_qPair`
- `SchurQ.qPairMatrix`, `SchurQ.isAlternating_qPairMatrix`, `SchurQ.pfaffianSchurQList`,
  `SchurQ.pfaffianSchurQ`, `SchurQ.pfaffianSchurQ_bot`, `SchurQ.pfaffianSchurQList_singleton`,
  `SchurQ.pfaffianSchurQList_pair`, `SchurQ.map_pfaffianSchurQ`
- `SchurQ.pfaffianSchurQ_mem_degreeSubmodule`, `SchurQ.pfaffianSchurQDeg`,
  `SchurQ.pfaffianSchurQBasisDegree`, `SchurQ.pfaffianSchurQBasis`
- `SchurQ.powerDoubleEndo`, `SchurQ.powerDoubleEndo_qGen`,
  `SchurQ.powerDoubleEndo_thetaHom_of_stablePsum`,
  `SchurQ.powerDoubleEndo_mem_degreeSubmodule`
-/

public section

open scoped BigOperators Finset

namespace SchurQ

open TauCeti DirectSum Finset MvPolynomial
open Nat.Partition (distincts)
open YoungDiagram (ofPartition)

/-! ### 1. Two-row Schur $Q$-elements $Q_{a, b}$ and Pfaffian Schur $Q$-functions -/

private noncomputable def qPairPos (R : Type*) [CommRing R] (a b : ℕ) : SchurQAlg R :=
  qGen R a * qGen R b +
    (2 : R) • ∑ j ∈ Finset.Icc 1 b, (-1 : R) ^ j • (qGen R (a + j) * qGen R (b - j))

/-- **Macdonald's two-row Schur $Q$-element** $Q_{a, b} \in \Omega_R$: equals $0$ when $a = b$,
$q_a q_b + 2 \sum_{j=1}^b (-1)^j q_{a+j} q_{b-j}$ when $a > b \ge 0$, and $-Q_{b, a}$ when
$a < b$. -/
noncomputable def qPair (R : Type*) [CommRing R] (a b : ℕ) : SchurQAlg R :=
  if b < a then qPairPos R a b
  else if a < b then -qPairPos R b a
  else 0

@[simp, grind =]
theorem qPair_self (R : Type*) [CommRing R] (a : ℕ) : qPair R a a = 0 := by
  simp [qPair]

/-- Skew-symmetry of `qPair`: $Q_{b, a} = -Q_{a, b}$ for all $a, b \in \mathbb{N}$. -/
theorem qPair_swap (R : Type*) [CommRing R] (a b : ℕ) : qPair R b a = -qPair R a b := by
  unfold qPair
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [ite_eq_left hab, ite_eq_right (not_lt.mpr hab.le), ite_eq_left hab, neg_neg]
  · simp
  · rw [ite_eq_left hba, ite_eq_right (not_lt.mpr hba.le), ite_eq_left hba]

/-- Explicit expansion of `qPair R a b` when `b < a`. -/
theorem qPair_of_gt (R : Type*) [CommRing R] {a b : ℕ} (h : b < a) :
    qPair R a b = qGen R a * qGen R b +
      (2 : R) • ∑ j ∈ Finset.Icc 1 b, (-1 : R) ^ j • (qGen R (a + j) * qGen R (b - j)) := by
  rw [qPair, ite_eq_left h]; rfl

/-- For `a > 0`, $Q_{a, 0} = q_a$. -/
@[simp, grind =]
theorem qPair_zero_right (R : Type*) [CommRing R] {a : ℕ} (ha : 0 < a) :
    qPair R a 0 = qGen R a := by
  rw [qPair_of_gt R ha, Finset.Icc_eq_empty (by omega), Finset.sum_empty, smul_zero, add_zero,
    qGen_zero, mul_one]

/-- Homogeneity of `qPair R a b` in degree `a + b`. -/
theorem qPair_mem_degreeSubmodule (R : Type*) [CommRing R] (a b : ℕ) :
    qPair R a b ∈ degreeSubmodule R (a + b) := by
  have hpos : ∀ u v : ℕ, v < u → qPairPos R u v ∈ degreeSubmodule R (u + v) := fun u v _ ↦ by
    unfold qPairPos
    refine add_mem (mul_mem_degreeSubmodule (qGen_mem_degreeSubmodule u)
      (qGen_mem_degreeSubmodule v)) (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ ?_))
    have hj_le : j ≤ v := (Finset.mem_Icc.mp hj).2
    refine Submodule.smul_mem _ _ ?_
    rw [show u + v = (u + j) + (v - j) by omega]
    exact mul_mem_degreeSubmodule (qGen_mem_degreeSubmodule _) (qGen_mem_degreeSubmodule _)
  unfold qPair
  split_ifs with hba hab
  · exact hpos a b hba
  · rw [add_comm a b]; exact neg_mem (hpos b a hab)
  · exact zero_mem _

/-- Base-change naturality of `qPair`. -/
theorem map_qPair {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : ℕ) :
    SchurQAlg.map f (qPair R a b) = qPair S a b := by
  let φ : SchurQAlg R →+* SchurQAlg S := SchurQAlg.map f
  have hpos : ∀ u v : ℕ, φ (qPairPos R u v) = qPairPos S u v := fun u v ↦ by
    unfold qPairPos
    rw [RingHom.map_add φ, RingHom.map_mul φ, SchurQAlg.map_qGen, SchurQAlg.map_qGen,
      SchurQAlg.map_smul, map_ofNat]
    congr 2
    classical
    induction (Finset.Icc 1 v) using Finset.induction_on with
    | empty => exact RingHom.map_zero φ
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, RingHom.map_add φ, ih, SchurQAlg.map_smul,
        map_pow, map_neg, map_one, RingHom.map_mul φ, SchurQAlg.map_qGen, SchurQAlg.map_qGen]
  unfold qPair
  split_ifs
  · exact hpos a b
  · rw [RingHom.map_neg φ, hpos b a]
  · exact RingHom.map_zero φ

/-- The `2m × 2m` alternating matrix $(Q_{v_i, v_j})$ associated to a list of part sizes `v`
(padded by a single trailing `0` when `v.length` is odd), with `m = (v.length + 1) / 2`. -/
@[expose]
noncomputable def qPairMatrix (R : Type*) [CommRing R] (v : List ℕ) :
    Matrix (Fin (2 * ((v.length + 1) / 2))) (Fin (2 * ((v.length + 1) / 2))) (SchurQAlg R) :=
  Matrix.of fun i j ↦ qPair R (v.getD i 0) (v.getD j 0)

@[simp, grind =]
theorem qPairMatrix_apply (R : Type*) [CommRing R] (v : List ℕ)
    (i j : Fin (2 * ((v.length + 1) / 2))) :
    qPairMatrix R v i j = qPair R (v.getD i 0) (v.getD j 0) := rfl

/-- `qPairMatrix R v` is an alternating matrix over every commutative ring `R`. -/
theorem isAlternating_qPairMatrix (R : Type*) [CommRing R] (v : List ℕ) :
    (qPairMatrix R v).IsAlternating :=
  Matrix.isAlternating_iff.mpr
    ⟨Matrix.ext fun i j ↦ by
      simp only [Matrix.transpose_apply, Matrix.neg_apply, qPairMatrix, Matrix.of_apply]
      exact qPair_swap R _ _,
     fun i ↦ by simp [qPairMatrix]⟩

/-- **Pfaffian Schur $Q$-element** of a list of row lengths `v`, defined as the Pfaffian of
`qPairMatrix R v`. -/
@[expose]
noncomputable def pfaffianSchurQList (R : Type*) [CommRing R] (v : List ℕ) : SchurQAlg R :=
  (isAlternating_qPairMatrix R v).pfaffian

theorem pfaffianSchurQList_def (R : Type*) [CommRing R] (v : List ℕ) :
    pfaffianSchurQList R v = (isAlternating_qPairMatrix R v).pfaffian := rfl

/-- **Macdonald's Pfaffian Schur $Q$-function** $Q_\mu \in \Omega_R$ of a Young diagram `μ`
(evaluated on the decreasing row-length list `μ.rowLens`). -/
@[expose]
noncomputable def pfaffianSchurQ (R : Type*) [CommRing R] (μ : YoungDiagram) : SchurQAlg R :=
  pfaffianSchurQList R μ.rowLens

theorem pfaffianSchurQ_def (R : Type*) [CommRing R] (μ : YoungDiagram) :
    pfaffianSchurQ R μ = pfaffianSchurQList R μ.rowLens := rfl

/-- $Q_\varnothing = 1$. -/
@[simp, grind =]
theorem pfaffianSchurQ_bot (R : Type*) [CommRing R] : pfaffianSchurQ R ⊥ = 1 := by
  have hrl : (⊥ : YoungDiagram).rowLens = [] := by
    rw [← List.length_eq_zero_iff, YoungDiagram.length_rowLens, YoungDiagram.colLen_bot]
  rw [pfaffianSchurQ, hrl, pfaffianSchurQList]
  exact Matrix.IsAlternating.pfaffian_zero _

private theorem isAlternating_qPairFn (R : Type*) [CommRing R] {m : ℕ} (f : Fin (2 * m) → ℕ) :
    (Matrix.of fun i j : Fin (2 * m) ↦ qPair R (f i) (f j)).IsAlternating :=
  Matrix.isAlternating_iff.mpr
    ⟨Matrix.ext fun i j ↦ by
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      exact qPair_swap R _ _,
     fun i ↦ by simp⟩

/-- Single-row evaluation: for $a > 0$, `pfaffianSchurQList R [a] = qGen R a`. -/
@[simp, grind =]
theorem pfaffianSchurQList_singleton (R : Type*) [CommRing R] {a : ℕ} (ha : 0 < a) :
    pfaffianSchurQList R [a] = qGen R a := by
  let g : Fin (2 * 1) → ℕ := ![a, 0]
  have hval : ∀ k : Fin (2 * (([a].length + 1) / 2)),
      [a].getD k.val 0 = g (Fin.cast (by simp) k) := fun k ↦ by
    have hk : k.val = 0 ∨ k.val = 1 := by have h := k.2; simp at h; omega
    rcases hk with hk | hk
    · have hk' : (Fin.cast (by simp) k : Fin (2 * 1)) = 0 := Fin.ext hk
      rw [hk, hk']; rfl
    · have hk' : (Fin.cast (by simp) k : Fin (2 * 1)) = 1 := Fin.ext hk
      rw [hk, hk']; rfl
  have h1 : pfaffianSchurQList R [a] = (isAlternating_qPairFn R g).pfaffian :=
    Matrix.IsAlternating.pfaffian_eq_of_eq (isAlternating_qPairMatrix R [a])
      (isAlternating_qPairFn R g) (by simp) fun i j ↦ by
        rw [qPairMatrix_apply, Matrix.of_apply, hval i, hval j]
  rw [h1, (isAlternating_qPairFn R g).pfaffian_one]
  simp [g, ha]

/-- Two-row evaluation: `pfaffianSchurQList R [a, b] = qPair R a b`. -/
@[simp, grind =]
theorem pfaffianSchurQList_pair (R : Type*) [CommRing R] (a b : ℕ) :
    pfaffianSchurQList R [a, b] = qPair R a b := by
  let g : Fin (2 * 1) → ℕ := ![a, b]
  have hval : ∀ k : Fin (2 * (([a, b].length + 1) / 2)),
      [a, b].getD k.val 0 = g (Fin.cast (by simp) k) := fun k ↦ by
    have hk : k.val = 0 ∨ k.val = 1 := by have h := k.2; simp at h; omega
    rcases hk with hk | hk
    · have hk' : (Fin.cast (by simp) k : Fin (2 * 1)) = 0 := Fin.ext hk
      rw [hk, hk']; rfl
    · have hk' : (Fin.cast (by simp) k : Fin (2 * 1)) = 1 := Fin.ext hk
      rw [hk, hk']; rfl
  have h1 : pfaffianSchurQList R [a, b] = (isAlternating_qPairFn R g).pfaffian :=
    Matrix.IsAlternating.pfaffian_eq_of_eq (isAlternating_qPairMatrix R [a, b])
      (isAlternating_qPairFn R g) (by simp) fun i j ↦ by
        rw [qPairMatrix_apply, Matrix.of_apply, hval i, hval j]
  rw [h1, (isAlternating_qPairFn R g).pfaffian_one]
  simp [g]

/-- Base-change naturality of `pfaffianSchurQ`. -/
theorem map_pfaffianSchurQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (μ : YoungDiagram) :
    SchurQAlg.map f (pfaffianSchurQ R μ) = pfaffianSchurQ S μ := by
  rw [pfaffianSchurQ, pfaffianSchurQ, pfaffianSchurQList, pfaffianSchurQList,
    ← (isAlternating_qPairMatrix R μ.rowLens).map_pfaffian (SchurQAlg.map f)]
  exact Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ by
    simp [Matrix.map_apply, qPairMatrix, map_qPair]

/-! ### 2. Sum-of-squares unitriangularity and the Pfaffian Schur $Q$-basis -/

private theorem fin_univ_split {m : ℕ} (k : Fin (2 * m + 1)) :
    ∃ (emb : Fin (2 * m) ↪ Fin (2 * (m + 1))),
      (∀ j, emb j = Fin.cast (by omega) (k.succAbove j).succ) ∧
      (Finset.univ : Finset (Fin (2 * (m + 1)))) =
        insert 0 (insert (Fin.cast (by omega) k.succ) (Finset.univ.map emb)) ∧
      (0 : Fin (2 * (m + 1))) ∉ insert (Fin.cast (by omega) k.succ) (Finset.univ.map emb) ∧
      (Fin.cast (by omega) k.succ : Fin (2 * (m + 1))) ∉ Finset.univ.map emb := by
  let k' : Fin (2 * (m + 1)) := Fin.cast (by omega) k.succ
  let emb : Fin (2 * m) ↪ Fin (2 * (m + 1)) :=
    ⟨fun j ↦ Fin.cast (by omega) (k.succAbove j).succ, fun a b hab ↦ by
      have h1 : (k.succAbove a).succ = (k.succAbove b).succ :=
        Fin.ext (by simpa [Fin.ext_iff] using hab)
      exact k.succAbove_right_injective (Fin.succ_injective _ h1)⟩
  refine ⟨emb, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_iff, true_and]
    let x₁ : Fin ((2 * m + 1) + 1) := Fin.cast (by omega) x
    have hx_eq : x = Fin.cast (by omega) x₁ := Fin.ext rfl
    rw [hx_eq]
    cases x₁ using Fin.cases with
    | zero => left; rfl
    | succ x₀ =>
      right
      by_cases hx : x₀ = k
      · left; subst hx; exact Fin.ext rfl
      · right
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hx
        exact ⟨j, Fin.ext (by have hj' := congrArg Fin.val hj; simpa [emb] using hj')⟩
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or]
    refine ⟨fun h0 ↦ Nat.succ_ne_zero _ (congrArg Fin.val h0).symm, ?_⟩
    rintro ⟨j, hj⟩
    exact absurd (congrArg Fin.val hj) (by simp [emb])
  · simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rintro ⟨j, hj⟩
    have hval : (k.succAbove j : ℕ) + 1 = (k : ℕ) + 1 :=
      by simpa [emb, k'] using congrArg Fin.val hj
    exact k.succAbove_ne j (Fin.ext (by omega))

private theorem pfaffian_qPairFn_mem_degreeSubmodule (R : Type*) [CommRing R] :
    ∀ (m : ℕ) (f : Fin (2 * m) → ℕ),
      (isAlternating_qPairFn R f).pfaffian ∈ degreeSubmodule R (∑ i : Fin (2 * m), f i)
  | 0, f => by
    have h0 : (∑ i : Fin (2 * 0), f i) = 0 := by simp
    rw [Matrix.IsAlternating.pfaffian_zero, h0, ← qGen_zero R]
    exact qGen_mem_degreeSubmodule 0
  | m + 1, f => by
    rw [Matrix.IsAlternating.pfaffian_succ]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    obtain ⟨emb, hemb, huniv, h0_not, hk_not⟩ := fin_univ_split k
    let g : Fin (2 * m) → ℕ := fun j ↦ f (emb j)
    have hpf_eq : ((isAlternating_qPairFn R f).submatrix
        (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
        (isAlternating_qPairFn R g).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cast_refl, id_eq, g, hemb]
    rw [hpf_eq]
    simp only [Matrix.of_apply]
    have hsum : (f 0 + f (Fin.cast (by omega) k.succ)) + ∑ j : Fin (2 * m), g j =
        ∑ i : Fin (2 * (m + 1)), f i := by
      rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert hk_not, Finset.sum_map, add_assoc]
    have hneg : (-1 : SchurQAlg R) ^ (k : ℕ) =
        algebraMap R (SchurQAlg R) ((-1 : R) ^ (k : ℕ)) := by
      rw [map_pow, map_neg, map_one]
    rw [← hsum, mul_assoc, hneg, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (mul_mem_degreeSubmodule
      (qPair_mem_degreeSubmodule R _ _) (pfaffian_qPairFn_mem_degreeSubmodule R m g))

/-- For every Young diagram `μ`, `pfaffianSchurQ R μ` is homogeneous of degree `μ.card`. -/
theorem pfaffianSchurQ_mem_degreeSubmodule (R : Type*) [CommRing R] (μ : YoungDiagram) :
    pfaffianSchurQ R μ ∈ degreeSubmodule R μ.card := by
  set m := (μ.rowLens.length + 1) / 2
  have hcol : μ.colLen 0 ≤ 2 * m := by rw [← YoungDiagram.length_rowLens]; omega
  let f : Fin (2 * m) → ℕ := fun i ↦ μ.rowLens.getD i 0
  have hf_eq : ∀ i : Fin (2 * m), f i = μ.rowLen i := fun i ↦ YoungDiagram.getD_rowLens μ i
  have hsum : ∑ i : Fin (2 * m), f i = μ.card := by
    rw [Finset.sum_congr rfl fun i _ ↦ hf_eq i, Fin.sum_univ_eq_sum_range μ.rowLen (2 * m)]
    have h := μ.sum_cells_eq_sum_range hcol (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    exact h.symm
  rw [← hsum, pfaffianSchurQ, pfaffianSchurQList]
  exact pfaffian_qPairFn_mem_degreeSubmodule R m f

/-- `pfaffianSchurQ R (ofPartition μ.1)` packaged in `degreeSubmodule R n`. -/
@[expose]
noncomputable def pfaffianSchurQDeg (R : Type*) [CommRing R] {n : ℕ} (μ : distincts n) :
    degreeSubmodule R n :=
  ⟨pfaffianSchurQ R (ofPartition μ.1), by
    have hmem := pfaffianSchurQ_mem_degreeSubmodule R (ofPartition μ.1)
    rwa [YoungDiagram.card_ofPartition] at hmem⟩

@[simp, grind =]
theorem coe_pfaffianSchurQDeg (R : Type*) [CommRing R] {n : ℕ} (μ : distincts n) :
    (pfaffianSchurQDeg R μ : SchurQAlg R) = pfaffianSchurQ R (ofPartition μ.1) := rfl

private def partSqSum {n : ℕ} (μ : n.Partition) : ℕ :=
  (μ.parts.map fun a ↦ a ^ 2).sum

private theorem multiset_sqSum_le_sq (s : Multiset ℕ) :
    (s.map fun a ↦ a ^ 2).sum ≤ s.sum ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, add_sq]
    linarith [Nat.zero_le (2 * a * s.sum)]

private noncomputable def sqSpanGe (R : Type*) [CommRing R] (n S : ℕ) :
    Submodule R (SchurQAlg R) :=
  Submodule.span R {x | ∃ μ : distincts n, S ≤ partSqSum μ.1 ∧ x = qPartition R μ.1}

private theorem sqSpanGe_mono {R : Type*} [CommRing R] {n S₁ S₂ : ℕ} (h : S₁ ≤ S₂) :
    sqSpanGe R n S₂ ≤ sqSpanGe R n S₁ :=
  Submodule.span_mono fun _ ⟨μ, hμ, hx⟩ ↦ ⟨μ, h.trans hμ, hx⟩

private theorem qPartition_mem_sqSpanGe (R : Type*) [CommRing R] {n : ℕ} (μ : n.Partition) :
    qPartition R μ ∈ sqSpanGe R n (partSqSum μ) := by
  suffices ∀ k : ℕ, ∀ μ : n.Partition, n ^ 2 - partSqSum μ = k →
      qPartition R μ ∈ sqSpanGe R n (partSqSum μ) from
    this (n ^ 2 - partSqSum μ) μ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro μ hμk
    by_cases hnd : μ.parts.Nodup
    · exact Submodule.subset_span ⟨⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩⟩,
        le_rfl, rfl⟩
    · have hex : ∃ m, 2 ≤ μ.parts.count m := by
        rw [Multiset.nodup_iff_count_le_one] at hnd; push Not at hnd; exact hnd
      obtain ⟨m, hm2⟩ := hex
      have hm_mem : m ∈ μ.parts := Multiset.count_pos.mp (by omega)
      have hm_pos : 1 ≤ m := μ.parts_pos hm_mem
      have hm_mem2 : m ∈ μ.parts.erase m :=
        Multiset.count_pos.mp (by rw [Multiset.count_erase_self]; omega)
      let rest : Multiset ℕ := (μ.parts.erase m).erase m
      have hparts : μ.parts = m ::ₘ m ::ₘ rest := by
        rw [Multiset.cons_erase hm_mem2, Multiset.cons_erase hm_mem]
      have hrest_pos : ∀ a ∈ rest, 0 < a := fun a ha ↦
        μ.parts_pos (Multiset.erase_subset _ _ (Multiset.erase_subset _ _ ha))
      have hrest_sum : m + (m + rest.sum) = n := by simpa [hparts] using μ.parts_sum
      have hsq_μ : partSqSum μ = 2 * m ^ 2 + (rest.map fun a ↦ a ^ 2).sum := by
        rw [partSqSum, hparts, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.sum_cons]; ring
      have hqμ : qPartition R μ = qGen R m ^ 2 * (rest.map (qGen R)).prod := by
        rw [qPartition_def, hparts, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.prod_cons, sq, mul_assoc]
      rw [hqμ, qGen_sq R hm_pos, smul_mul_assoc, add_mul, Finset.sum_mul]
      refine Submodule.smul_mem _ _ (add_mem ?_ ?_)
      · rw [← Nat.cast_smul_eq_nsmul R, smul_mul_assoc]
        refine Submodule.smul_mem _ (2 : R) ?_
        let μ₀ : n.Partition := ⟨(2 * m) ::ₘ rest, fun {a} ha ↦ by
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · omega
          · exact hrest_pos a ha', by simp; omega⟩
        have hsq0 : partSqSum μ₀ = (2 * m) ^ 2 + (rest.map fun a ↦ a ^ 2).sum := by
          simp [partSqSum, μ₀]
        have hgt : partSqSum μ < partSqSum μ₀ := by nlinarith
        have hbound : partSqSum μ₀ ≤ n ^ 2 :=
          (multiset_sqSum_le_sq μ₀.parts).trans (by rw [μ₀.parts_sum])
        have hq0 : qPartition R μ₀ = qGen R (2 * m) * (rest.map (qGen R)).prod := by
          simp [qPartition_def, μ₀]
        rw [← hq0]
        exact sqSpanGe_mono hgt.le
          (ih (n ^ 2 - partSqSum μ₀) (by omega) μ₀ rfl)
      · refine Submodule.sum_mem _ fun r hr ↦ ?_
        obtain ⟨hr1, hrm⟩ := Finset.mem_Ico.mp hr
        rw [← Nat.cast_smul_eq_nsmul R, smul_mul_assoc, smul_mul_assoc]
        refine Submodule.smul_mem _ (2 : R) (Submodule.smul_mem _ ((-1 : R) ^ r) ?_)
        let μr : n.Partition := ⟨r ::ₘ (2 * m - r) ::ₘ rest, fun {a} ha ↦ by
          rcases Multiset.mem_cons.mp ha with rfl | ha'
          · omega
          · rcases Multiset.mem_cons.mp ha' with rfl | ha''
            · omega
            · exact hrest_pos a ha'', by simp; omega⟩
        have hsqr : partSqSum μr = r ^ 2 + (2 * m - r) ^ 2 + (rest.map fun a ↦ a ^ 2).sum := by
          simp [partSqSum, μr, add_assoc]
        have hsub_eq : 2 * m = r + (2 * m - r) := by omega
        have hgt : partSqSum μ < partSqSum μr := by nlinarith
        have hbound : partSqSum μr ≤ n ^ 2 :=
          (multiset_sqSum_le_sq μr.parts).trans (by rw [μr.parts_sum])
        have hqr : qPartition R μr = qGen R r * qGen R (2 * m - r) * (rest.map (qGen R)).prod := by
          simp [qPartition_def, μr, mul_assoc]
        rw [← hqr]
        exact sqSpanGe_mono hgt.le
          (ih (n ^ 2 - partSqSum μr) (by omega) μr rfl)

private theorem mul_mem_sqSpanGe {R : Type*} [CommRing R] {m n A B : ℕ} {x y : SchurQAlg R}
    (hx : x ∈ sqSpanGe R m A) (hy : y ∈ sqSpanGe R n B) :
    x * y ∈ sqSpanGe R (m + n) (A + B) := by
  refine Submodule.span_induction (fun _ hx' ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) hx
  obtain ⟨μ, hμA, rfl⟩ := hx'
  refine Submodule.span_induction (fun _ hy' ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
    (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) hy
  obtain ⟨ν, hνB, rfl⟩ := hy'
  let τ : (m + n).Partition := ⟨μ.1.parts + ν.1.parts,
    fun {a} ha ↦ (Multiset.mem_add.mp ha).elim (μ.1.parts_pos ·) (ν.1.parts_pos ·),
    by rw [Multiset.sum_add, μ.1.parts_sum, ν.1.parts_sum]⟩
  have hprod : qPartition R μ.1 * qPartition R ν.1 = qPartition R τ := by
    simp [qPartition_def, τ, Multiset.map_add, Multiset.prod_add]
  have hsq : A + B ≤ partSqSum τ := by
    have hadd : partSqSum τ = partSqSum μ.1 + partSqSum ν.1 := by
      simp [partSqSum, τ, Multiset.map_add, Multiset.sum_add]
    omega
  rw [hprod]
  exact sqSpanGe_mono hsq (qPartition_mem_sqSpanGe R τ)

private theorem qGen_mem_sqSpanGe (R : Type*) [CommRing R] (a : ℕ) :
    qGen R a ∈ sqSpanGe R a (a ^ 2) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [qGen_zero]
    let p₀ : (0 : ℕ).Partition := Nat.Partition.indiscrete 0
    have hmem : p₀ ∈ distincts 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hp0 : p₀.parts = 0 := by simp [p₀]
      rw [hp0]; exact Multiset.nodup_zero
    have hq0 : (1 : SchurQAlg R) = qPartition R p₀ := by simp [p₀]
    rw [hq0]
    exact Submodule.subset_span ⟨⟨p₀, hmem⟩, by simp [partSqSum, p₀], rfl⟩
  · let pa : a.Partition := Nat.Partition.indiscrete a
    have hmem : pa ∈ distincts a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Nat.Partition.indiscrete_parts ha0]
      exact Multiset.nodup_singleton a
    have hqa : qGen R a = qPartition R pa := by
      simp [qPartition_def, pa, Nat.Partition.indiscrete_parts ha0]
    rw [hqa]
    exact Submodule.subset_span ⟨⟨pa, hmem⟩,
      by simp [partSqSum, pa, Nat.Partition.indiscrete_parts ha0], rfl⟩

private theorem qPair_sub_mul_mem_sqSpanGe (R : Type*) [CommRing R] {a b : ℕ} (h : b < a) :
    qPair R a b - qGen R a * qGen R b ∈ sqSpanGe R (a + b) (a ^ 2 + b ^ 2 + 1) := by
  rw [qPair_of_gt R h, add_sub_cancel_left]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj ↦ ?_)
  obtain ⟨hj1, hjb⟩ := Finset.mem_Icc.mp hj
  refine Submodule.smul_mem _ _ ?_
  have hmem := mul_mem_sqSpanGe (qGen_mem_sqSpanGe R (a + j)) (qGen_mem_sqSpanGe R (b - j))
  rw [show (a + j) + (b - j) = a + b by omega] at hmem
  refine sqSpanGe_mono ?_ hmem
  have hsub : b = j + (b - j) := by omega
  nlinarith

private theorem sum_alt_fin_odd (R : Type*) [CommRing R] :
    ∀ m : ℕ, ∑ k : Fin (2 * m + 1), (-1 : R) ^ (k : ℕ) = 1
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Fin.sum_univ_succ,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
    have ih := sum_alt_fin_odd R m
    have hsum : ∑ i : Fin (2 * m + 1), (-1 : R) ^ (i : ℕ) * (-1) * (-1) =
        ∑ i : Fin (2 * m + 1), (-1 : R) ^ (i : ℕ) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, ih]; ring

private theorem pfaffian_qPairFn_sub_prod_mem_sqSpanGe (R : Type*) [CommRing R] :
    ∀ (m : ℕ) (f : Fin (2 * m) → ℕ), StrictAnti f →
      (isAlternating_qPairFn R f).pfaffian - (∏ i : Fin (2 * m), qGen R (f i)) ∈
        sqSpanGe R (∑ i : Fin (2 * m), f i) ((∑ i : Fin (2 * m), f i ^ 2) + 1)
  | 0, _, _ => by simp
  | m + 1, f, hf => by
    rw [Matrix.IsAlternating.pfaffian_succ]
    have hprod_one : ∏ i : Fin (2 * (m + 1)), qGen R (f i) =
        ∑ k : Fin (2 * m + 1),
          (-1 : SchurQAlg R) ^ (k : ℕ) * (∏ i : Fin (2 * (m + 1)), qGen R (f i)) := by
      rw [← Finset.sum_mul, sum_alt_fin_odd (SchurQAlg R), one_mul]
    rw [hprod_one, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    obtain ⟨emb, hemb, huniv, h0_not, hk_not⟩ := fin_univ_split k
    let g : Fin (2 * m) → ℕ := fun j ↦ f (emb j)
    have hg_anti : StrictAnti g := fun a b hab ↦ hf <| by
      rw [Fin.lt_def, hemb, hemb]
      simp only [Fin.val_cast, Fin.val_succ]
      exact Nat.succ_lt_succ (k.succAbove_lt_succAbove_iff.mpr hab)
    have hpf_eq : ((isAlternating_qPairFn R f).submatrix
        (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
        (isAlternating_qPairFn R g).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
        simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cast_refl, id_eq, g, hemb]
    rw [hpf_eq]
    simp only [Matrix.of_apply]
    set k' : Fin (2 * (m + 1)) := Fin.cast (by omega) k.succ
    have hfk : f k' < f 0 := hf (by simp [k', Fin.lt_def])
    have hsum_f : (f 0 + f k') + ∑ j : Fin (2 * m), g j = ∑ i : Fin (2 * (m + 1)), f i := by
      rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert hk_not, Finset.sum_map, add_assoc]
    have hsum_sq : (f 0 ^ 2 + f k' ^ 2) + ∑ j : Fin (2 * m), g j ^ 2 =
        ∑ i : Fin (2 * (m + 1)), f i ^ 2 := by
      rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert hk_not, Finset.sum_map, add_assoc]
    have hprod_f : (qGen R (f 0) * qGen R (f k')) * ∏ j : Fin (2 * m), qGen R (g j) =
        ∏ i : Fin (2 * (m + 1)), qGen R (f i) := by
      rw [huniv, Finset.prod_insert h0_not, Finset.prod_insert hk_not, Finset.prod_map, mul_assoc]
    set P := qPair R (f 0) (f k')
    set A := qGen R (f 0) * qGen R (f k')
    set Q := (isAlternating_qPairFn R g).pfaffian
    set B := ∏ j : Fin (2 * m), qGen R (g j)
    rw [← hprod_f]
    have hdecomp : (-1 : SchurQAlg R) ^ (k : ℕ) * P * Q -
        (-1 : SchurQAlg R) ^ (k : ℕ) * (A * B) =
        ((-1 : R) ^ (k : ℕ)) • ((P - A) * B + A * (Q - B) + (P - A) * (Q - B)) := by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]; ring
    rw [hdecomp]
    refine Submodule.smul_mem _ _ (add_mem (add_mem ?_ ?_) ?_)
    · have hPA := qPair_sub_mul_mem_sqSpanGe R hfk
      have hB : ∀ s : Finset (Fin (2 * m)),
          (∏ j ∈ s, qGen R (g j)) ∈ sqSpanGe R (∑ j ∈ s, g j) (∑ j ∈ s, g j ^ 2) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty]
          simpa using qGen_mem_sqSpanGe R 0
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
          exact mul_mem_sqSpanGe (qGen_mem_sqSpanGe R (g j)) ih
      have hm := mul_mem_sqSpanGe hPA (hB Finset.univ)
      rw [hsum_f] at hm
      exact sqSpanGe_mono (by omega) hm
    · have hA := mul_mem_sqSpanGe (qGen_mem_sqSpanGe R (f 0)) (qGen_mem_sqSpanGe R (f k'))
      have hQB := pfaffian_qPairFn_sub_prod_mem_sqSpanGe R m g hg_anti
      have hm := mul_mem_sqSpanGe hA hQB
      rw [hsum_f] at hm
      exact sqSpanGe_mono (by omega) hm
    · have hPA := qPair_sub_mul_mem_sqSpanGe R hfk
      have hQB := pfaffian_qPairFn_sub_prod_mem_sqSpanGe R m g hg_anti
      have hm := mul_mem_sqSpanGe hPA hQB
      rw [hsum_f] at hm
      exact sqSpanGe_mono (by omega) hm

private theorem pfaffianSchurQ_ofPartition_sub_mem_sqSpanGe (R : Type*) [CommRing R] {n : ℕ}
    (μ : distincts n) :
    pfaffianSchurQ R (ofPartition μ.1) - qPartition R μ.1 ∈
      sqSpanGe R n (partSqSum μ.1 + 1) := by
  set D := ofPartition μ.1
  set v := D.rowLens
  set m := (v.length + 1) / 2
  let f : Fin (2 * m) → ℕ := fun i ↦ v.getD i 0
  have hf_row : ∀ i : Fin (2 * m), f i = D.rowLen i := fun i ↦ YoungDiagram.getD_rowLens D i
  have hv_sort : v = μ.1.parts.sort (· ≥ ·) := YoungDiagram.rowLens_ofPartition_eq_sort_parts μ.1
  have hnd : v.Nodup := by
    rw [hv_sort, ← Multiset.coe_nodup, Multiset.sort_eq]
    exact (Finset.mem_filter.mp μ.2).2
  have hf_anti : StrictAnti f := fun i j hij ↦ by
    rw [hf_row, hf_row]
    by_cases hj : (j : ℕ) < v.length
    · have hi : (i : ℕ) < v.length := lt_trans hij hj
      have hle : D.rowLen j ≤ D.rowLen i := D.rowLen_anti i j hij.le
      have hne : D.rowLen i ≠ D.rowLen j := by
        have hgi := YoungDiagram.getD_rowLens D i
        have hgj := YoungDiagram.getD_rowLens D j
        rw [List.getD_eq_getElem _ _ hi] at hgi
        rw [List.getD_eq_getElem _ _ hj] at hgj
        rw [← hgi, ← hgj]
        exact fun hEq ↦ hij.ne (Fin.ext ((hnd.getElem_inj_iff (hi := hi) (hj := hj)).mp hEq))
      exact lt_of_le_of_ne hle hne.symm
    · have hi : (i : ℕ) < v.length := by have := j.2; omega
      have hj_col : D.colLen 0 ≤ (j : ℕ) := by
        rw [← YoungDiagram.length_rowLens]; exact not_lt.mp hj
      have hi_col : (i : ℕ) < D.colLen 0 := by rwa [← YoungDiagram.length_rowLens]
      rw [D.rowLen_eq_zero_of_colLen_le hj_col]
      exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi_col)
  have hsum_f : ∑ i : Fin (2 * m), f i = n := by
    rw [Finset.sum_congr rfl fun i _ ↦ hf_row i, Fin.sum_univ_eq_sum_range D.rowLen (2 * m)]
    have hcol : D.colLen 0 ≤ 2 * m := by
      rw [← YoungDiagram.length_rowLens]
      change v.length ≤ 2 * m
      omega
    have h := D.sum_cells_eq_sum_range hcol (fun _ ↦ 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at h
    exact h.symm.trans (YoungDiagram.card_ofPartition μ.1)
  have hsum_sq : ∑ i : Fin (2 * m), f i ^ 2 = partSqSum μ.1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (v.getD i 0) ^ 2) (2 * m)]
    have hle : v.length ≤ 2 * m := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have htail : ∑ i ∈ Finset.Ico v.length (2 * m), (v.getD i 0) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [List.getD_eq_default _ _ (Finset.mem_Ico.mp hi).1]; simp
    have hhead : ∑ i ∈ Finset.range v.length, (v.getD i 0) ^ 2 = (v.map fun a ↦ a ^ 2).sum := by
      clear htail hle hf_anti hsum_f
      induction v with
      | nil => simp
      | cons a l ihl =>
        rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
        simp only [List.getD_cons_zero, List.getD_cons_succ, ihl]
    rw [htail, add_zero, hhead, hv_sort, ← Multiset.sum_coe, ← Multiset.map_coe,
      Multiset.sort_eq]
    rfl
  have hprod_f : ∏ i : Fin (2 * m), qGen R (f i) = qPartition R μ.1 := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ qGen R (v.getD i 0)) (2 * m)]
    have hle : v.length ≤ 2 * m := by omega
    rw [← Finset.prod_range_mul_prod_Ico _ hle]
    have htail : ∏ i ∈ Finset.Ico v.length (2 * m), qGen R (v.getD i 0) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [List.getD_eq_default _ _ (Finset.mem_Ico.mp hi).1, qGen_zero]
    have hhead : ∏ i ∈ Finset.range v.length, qGen R (v.getD i 0) = (v.map (qGen R)).prod := by
      clear htail hle hf_anti hsum_f hsum_sq
      induction v with
      | nil => simp
      | cons a l ihl =>
        rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
        simp only [List.getD_cons_zero, List.getD_cons_succ, ihl]
    rw [htail, mul_one, hhead, hv_sort, ← Multiset.prod_coe, ← Multiset.map_coe,
      Multiset.sort_eq, qPartition_def]
  have hmain := pfaffian_qPairFn_sub_prod_mem_sqSpanGe R m f hf_anti
  rw [hsum_f, hsum_sq, hprod_f] at hmain
  exact hmain

section AbstractUnitriangular

private def strictUpperFinset {ι : Type*} [Fintype ι] (wt : ι → ℕ) (i : ι) : Finset ι :=
  Finset.univ.filter fun j ↦ wt i < wt j

private theorem strictUpperFinset_card_lt {ι : Type*} [Fintype ι] {wt : ι → ℕ} {i j : ι}
    (hj : j ∈ strictUpperFinset wt i) :
    (strictUpperFinset wt j).card < (strictUpperFinset wt i).card := by
  have hlt : wt i < wt j := (Finset.mem_filter.mp hj).2
  refine Finset.card_lt_card ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hlt.trans (Finset.mem_filter.mp hk).2⟩, fun hsub ↦ ?_⟩
  exact Nat.lt_irrefl _ (Finset.mem_filter.mp (hsub hj)).2

private theorem unitriangular_expand {ι R M : Type*} [Fintype ι]
    [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (wt : ι → ℕ) (f : ι → M)
    (hunit : ∀ i : ι, f i - b i ∈ Submodule.span R {x : M | ∃ j : ι, wt i < wt j ∧ x = b j})
    (i : ι) :
    f i = b i + ∑ j ∈ strictUpperFinset wt i, b.repr (f i) j • b j := by
  classical
  set d : M := f i - b i
  have hrepr_zero : ∀ j : ι, ¬ wt i < wt j → b.repr d j = 0 := fun j hj ↦ by
    refine Submodule.span_induction (p := fun y _ ↦ b.repr y j = 0)
      (fun _ hx ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ h₁ ↦ by simp [h₁]) (hunit i)
    obtain ⟨k, hkt, rfl⟩ := hx
    have hkj : k ≠ j := fun hEq ↦ hj (hEq ▸ hkt)
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hkj)]
  have hd_eq : f i = b i + d := (add_sub_cancel (b i) (f i)).symm
  rw [hd_eq]; congr 1
  conv_lhs => rw [← b.sum_repr d]
  rw [← Finset.sum_subset (Finset.subset_univ (strictUpperFinset wt i))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : wt i < wt j := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun hEq ↦ Nat.lt_irrefl _ (hEq ▸ hlt)
    simp [d, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hij)]
  · intro j _ hnot
    have hnlt : ¬ wt i < wt j := by
      simpa [strictUpperFinset] using hnot
    rw [hrepr_zero j hnlt, zero_smul]

private noncomputable def unitriangularInvAux {ι R M : Type*} [Fintype ι]
    [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (wt : ι → ℕ) (f : ι → M) (i : ι) : M :=
  b i - (strictUpperFinset wt i).attach.sum fun ⟨j, hj⟩ ↦
    have _ := strictUpperFinset_card_lt hj
    b.repr (f i) j • unitriangularInvAux b wt f j
termination_by (strictUpperFinset wt i).card

private theorem unitriangularInvAux_eq {ι R M : Type*} [Fintype ι]
    [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (wt : ι → ℕ) (f : ι → M) (i : ι) :
    unitriangularInvAux b wt f i =
      b i - ∑ j ∈ strictUpperFinset wt i, b.repr (f i) j • unitriangularInvAux b wt f j := by
  conv_lhs => unfold unitriangularInvAux
  exact congrArg (b i - ·)
    (Finset.sum_attach (strictUpperFinset wt i) fun j ↦
      b.repr (f i) j • unitriangularInvAux b wt f j)

private noncomputable def unitriangularEquiv {ι R M : Type*} [Fintype ι]
    [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (wt : ι → ℕ) (f : ι → M)
    (hunit : ∀ i : ι, f i - b i ∈ Submodule.span R {x : M | ∃ j : ι, wt i < wt j ∧ x = b j}) :
    M ≃ₗ[R] M := by
  classical
  let toLin : M →ₗ[R] M := b.constr R f
  let invLin : M →ₗ[R] M := b.constr R (unitriangularInvAux b wt f)
  have hright : ∀ i : ι, invLin (f i) = b i := fun i ↦ by
    rw [unitriangular_expand b wt f hunit i, map_add, map_sum,
      show invLin (b i) = unitriangularInvAux b wt f i from b.constr_basis R _ i]
    have hs : ∑ j ∈ strictUpperFinset wt i, invLin (b.repr (f i) j • b j) =
        ∑ j ∈ strictUpperFinset wt i, b.repr (f i) j • unitriangularInvAux b wt f j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, show invLin (b j) = unitriangularInvAux b wt f j from b.constr_basis R _ j]
    rw [hs, unitriangularInvAux_eq, sub_add_cancel]
  have hleft : ∀ k : ℕ, ∀ i : ι, (strictUpperFinset wt i).card ≤ k →
      toLin (unitriangularInvAux b wt f i) = b i := by
    intro k; induction k with
    | zero =>
      intro i hk
      have he : strictUpperFinset wt i = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hk)
      have hx := unitriangular_expand b wt f hunit i
      rw [he, Finset.sum_empty, add_zero] at hx
      rw [unitriangularInvAux_eq, he, Finset.sum_empty, sub_zero,
        show toLin (b i) = f i from b.constr_basis R _ i, hx]
    | succ k ih =>
      intro i hk
      rw [unitriangularInvAux_eq, map_sub, map_sum,
        show toLin (b i) = f i from b.constr_basis R _ i]
      have hs : ∑ j ∈ strictUpperFinset wt i,
          toLin (b.repr (f i) j • unitriangularInvAux b wt f j) =
          ∑ j ∈ strictUpperFinset wt i, b.repr (f i) j • b j :=
        Finset.sum_congr rfl fun j hj ↦ by
          have := strictUpperFinset_card_lt hj
          rw [map_smul, ih j (by omega)]
      rw [hs]
      conv_lhs => enter [1]; rw [unitriangular_expand b wt f hunit i]
      exact add_sub_cancel_right _ _
  exact LinearEquiv.ofLinearMap toLin invLin
    (b.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        show invLin (b i) = unitriangularInvAux b wt f i from b.constr_basis R _ i,
        hleft _ i le_rfl])
    (b.ext fun i ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        show toLin (b i) = f i from b.constr_basis R _ i, hright i])

private theorem unitriangularEquiv_apply {ι R M : Type*} [Fintype ι]
    [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι R M) (wt : ι → ℕ) (f : ι → M)
    (hunit : ∀ i : ι, f i - b i ∈ Submodule.span R {x : M | ∃ j : ι, wt i < wt j ∧ x = b j})
    (i : ι) :
    unitriangularEquiv b wt f hunit (b i) = f i := by
  classical
  change (b.constr R f) (b i) = f i
  exact b.constr_basis R f i

private noncomputable def globalBasisOfBlockEquiv {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (deg : ℕ → Submodule R A)
    (b : Module.Basis (Σ n : ℕ, ι n) R A)
    (bDeg : ∀ n : ℕ, Module.Basis (ι n) R (deg n))
    (hb : ∀ (n : ℕ) (i : ι n), (bDeg n i : A) = b ⟨n, i⟩)
    (eDeg : ∀ n : ℕ, deg n ≃ₗ[R] deg n) :
    Module.Basis (Σ n : ℕ, ι n) R A := by
  have hexp : ∀ (n : ℕ) (x : deg n),
      (x : A) = ∑ j : ι n, (bDeg n).repr x j • b ⟨n, j⟩ := fun n x ↦ by
    conv_lhs => rw [← (bDeg n).sum_repr x]
    rw [Submodule.coe_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Submodule.coe_smul, hb]
  let toLin : A →ₗ[R] A := b.constr R fun p ↦ (eDeg p.1 (bDeg p.1 p.2) : A)
  let invLin : A →ₗ[R] A := b.constr R fun p ↦ ((eDeg p.1).symm (bDeg p.1 p.2) : A)
  refine b.map (LinearEquiv.ofLinearMap toLin invLin (b.ext fun ⟨n, i⟩ ↦ ?_)
    (b.ext fun ⟨n, i⟩ ↦ ?_))
  · rw [LinearMap.comp_apply, LinearMap.id_apply,
      show invLin (b ⟨n, i⟩) = ((eDeg n).symm (bDeg n i) : A) from b.constr_basis R _ ⟨n, i⟩,
      hexp n ((eDeg n).symm (bDeg n i)), map_sum]
    have hs : ∑ j : ι n, toLin ((bDeg n).repr ((eDeg n).symm (bDeg n i)) j • b ⟨n, j⟩) =
        (eDeg n (∑ j : ι n, (bDeg n).repr ((eDeg n).symm (bDeg n i)) j • bDeg n j) : A) := by
      rw [map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, map_smul, Submodule.coe_smul]
        exact congrArg (_ • ·) (b.constr_basis R _ ⟨n, j⟩)
    rw [hs, (bDeg n).sum_repr, LinearEquiv.apply_symm_apply, hb]
  · rw [LinearMap.comp_apply, LinearMap.id_apply,
      show toLin (b ⟨n, i⟩) = (eDeg n (bDeg n i) : A) from b.constr_basis R _ ⟨n, i⟩,
      hexp n (eDeg n (bDeg n i)), map_sum]
    have hs : ∑ j : ι n, invLin ((bDeg n).repr (eDeg n (bDeg n i)) j • b ⟨n, j⟩) =
        ((eDeg n).symm (∑ j : ι n, (bDeg n).repr (eDeg n (bDeg n i)) j • bDeg n j) : A) := by
      rw [map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, map_smul, Submodule.coe_smul]
        exact congrArg (_ • ·) (b.constr_basis R _ ⟨n, j⟩)
    rw [hs, (bDeg n).sum_repr, LinearEquiv.symm_apply_apply, hb]

private theorem globalBasisOfBlockEquiv_apply {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (deg : ℕ → Submodule R A)
    (b : Module.Basis (Σ n : ℕ, ι n) R A)
    (bDeg : ∀ n : ℕ, Module.Basis (ι n) R (deg n))
    (hb : ∀ (n : ℕ) (i : ι n), (bDeg n i : A) = b ⟨n, i⟩)
    (eDeg : ∀ n : ℕ, deg n ≃ₗ[R] deg n) (p : Σ n : ℕ, ι n) :
    globalBasisOfBlockEquiv deg b bDeg hb eDeg p = (eDeg p.1 (bDeg p.1 p.2) : A) := by
  rw [globalBasisOfBlockEquiv, Module.Basis.map_apply]
  exact b.constr_basis R _ p

end AbstractUnitriangular

private theorem pfaffianSchurQDeg_sub_mem_span (R : Type*) [CommRing R] (n : ℕ)
    (μ : distincts n) :
    pfaffianSchurQDeg R μ - qStrictBasisDegree R n μ ∈
      Submodule.span R {y : degreeSubmodule R n |
        ∃ ν : distincts n, partSqSum μ.1 < partSqSum ν.1 ∧ y = qStrictBasisDegree R n ν} := by
  have hd_mem : ((pfaffianSchurQDeg R μ - qStrictBasisDegree R n μ :
      degreeSubmodule R n) : SchurQAlg R) ∈ sqSpanGe R n (partSqSum μ.1 + 1) := by
    rw [Submodule.coe_sub, coe_pfaffianSchurQDeg, coe_qStrictBasisDegree_apply]
    exact pfaffianSchurQ_ofPartition_sub_mem_sqSpanGe R μ
  have hsub : sqSpanGe R n (partSqSum μ.1 + 1) ≤
      (Submodule.span R {y : degreeSubmodule R n |
        ∃ ν : distincts n, partSqSum μ.1 < partSqSum ν.1 ∧ y = qStrictBasisDegree R n ν}).map
        (degreeSubmodule R n).subtype := by
    rw [sqSpanGe, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    exact Submodule.subset_span ⟨qStrictBasisDegree R n ν, ⟨ν, by omega, rfl⟩,
      coe_qStrictBasisDegree_apply R n ν⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := Submodule.mem_map.mp (hsub hd_mem)
  have heq : y = pfaffianSchurQDeg R μ - qStrictBasisDegree R n μ := Subtype.ext hy_eq
  rwa [← heq]

private noncomputable def pfaffianLinearEquiv (R : Type*) [CommRing R] (n : ℕ) :
    degreeSubmodule R n ≃ₗ[R] degreeSubmodule R n :=
  unitriangularEquiv (qStrictBasisDegree R n) (fun μ ↦ partSqSum μ.1)
    (fun μ ↦ pfaffianSchurQDeg R μ) (pfaffianSchurQDeg_sub_mem_span R n)

/-- **Degree-$n$ Pfaffian Schur $Q$-basis** of `degreeSubmodule R n` over **every** commutative
ring `R`, indexed by strict partitions `μ ∈ distincts n`. -/
noncomputable def pfaffianSchurQBasisDegree (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (distincts n) R (degreeSubmodule R n) :=
  (qStrictBasisDegree R n).map (pfaffianLinearEquiv R n)

@[simp, grind =]
theorem coe_pfaffianSchurQBasisDegree_apply (R : Type*) [CommRing R] (n : ℕ) (μ : distincts n) :
    (pfaffianSchurQBasisDegree R n μ : SchurQAlg R) = pfaffianSchurQ R (ofPartition μ.1) := by
  rw [pfaffianSchurQBasisDegree, Module.Basis.map_apply, pfaffianLinearEquiv,
    unitriangularEquiv_apply, coe_pfaffianSchurQDeg]

/-- **Global Pfaffian Schur $Q$-basis** of `SchurQAlg R` over **every** commutative ring `R`,
indexed by `(Σ n : ℕ, distincts n)`. -/
noncomputable def pfaffianSchurQBasis (R : Type*) [CommRing R] :
    Module.Basis (Σ n : ℕ, distincts n) R (SchurQAlg R) :=
  globalBasisOfBlockEquiv (degreeSubmodule R) (qStrictBasis R) (qStrictBasisDegree R)
    (fun n μ ↦ by rw [coe_qStrictBasisDegree_apply, qStrictBasis_apply])
    (pfaffianLinearEquiv R)

@[simp, grind =]
theorem pfaffianSchurQBasis_apply (R : Type*) [CommRing R] (i : Σ n : ℕ, distincts n) :
    pfaffianSchurQBasis R i = pfaffianSchurQ R (ofPartition i.2.1) := by
  rw [pfaffianSchurQBasis, globalBasisOfBlockEquiv_apply, pfaffianLinearEquiv,
    unitriangularEquiv_apply, coe_pfaffianSchurQDeg]

/-! ### 3. Universal power-sum-doubling algebra endomorphism $\Theta_{\mathrm{double}}$ -/

private noncomputable def doubleSymHom (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] SchurQAlg R :=
  (thetaHom R).comp ((SymmetricFunction.evalYEqX R).comp (SymmetricFunction.addXY R))

private theorem doubleSymHom_of_stableHsymm (R : Type*) [CommRing R] (k : ℕ) :
    doubleSymHom R (DirectSum.of _ k (stableHsymm R k)) =
      ∑ p ∈ Finset.antidiagonal k, qGen R p.1 * qGen R p.2 := by
  rw [doubleSymHom, AlgHom.comp_apply, AlgHom.comp_apply, SymmetricFunction.addXY_of_stableHsymm,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [SymmetricFunction.evalYEqX_tmul, map_mul, ← qGen_def, ← qGen_def]

private noncomputable def qTruncPoly (R : Type*) [CommRing R] (N : ℕ) : Polynomial (SchurQAlg R) :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (qGen R k)

private noncomputable def qNegTruncPoly (R : Type*) [CommRing R] (N : ℕ) :
    Polynomial (SchurQAlg R) :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.monomial k ((-1 : R) ^ k • qGen R k)

private theorem coeff_sum_monomial_range {A : Type*} [Semiring A] (f : ℕ → A) (N m : ℕ) :
    (∑ k ∈ Finset.range (N + 1), Polynomial.monomial k (f k)).coeff m =
      if m ≤ N then f m else 0 := by
  induction N with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right (Ne.symm hm), ite_eq_right (by omega)]
  | succ N ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_monomial,
      Finsupp.single_apply]
    by_cases hm : m ≤ N
    · rw [ite_eq_left hm, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
    · by_cases hmeq : m = N + 1
      · subst hmeq; rw [ite_eq_right hm, ite_eq_left rfl, ite_eq_left le_rfl, zero_add]
      · rw [ite_eq_right hm, ite_eq_right (Ne.symm hmeq), ite_eq_right (by omega), add_zero]

private theorem coeff_qTruncPoly (R : Type*) [CommRing R] (N m : ℕ) :
    (qTruncPoly R N).coeff m = if m ≤ N then qGen R m else 0 :=
  coeff_sum_monomial_range (qGen R) N m

private theorem coeff_qNegTruncPoly (R : Type*) [CommRing R] (N m : ℕ) :
    (qNegTruncPoly R N).coeff m = if m ≤ N then (-1 : R) ^ m • qGen R m else 0 :=
  coeff_sum_monomial_range (fun k ↦ (-1 : R) ^ k • qGen R k) N m

private theorem coeff_qNeg_mul_qTrunc (R : Type*) [CommRing R] {N m : ℕ} (hm : m ≤ N) :
    (qNegTruncPoly R N * qTruncPoly R N).coeff m = if m = 0 then 1 else 0 := by
  rw [Polynomial.coeff_mul]
  have hcongr : ∑ p ∈ Finset.antidiagonal m,
      (qNegTruncPoly R N).coeff p.1 * (qTruncPoly R N).coeff p.2 =
      ∑ p ∈ Finset.antidiagonal m, ((-1 : R) ^ p.1) • (qGen R p.1 * qGen R p.2) :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hp_sum := Finset.mem_antidiagonal.mp hp
      rw [coeff_qNegTruncPoly, coeff_qTruncPoly, ite_eq_left (by omega), ite_eq_left (by omega),
        smul_mul_assoc]
  rw [hcongr]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [ite_eq_right hm0]
    exact eulerRel_qGen R (Nat.pos_of_ne_zero hm0)

private theorem doubleSymHom_eulerForm (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    doubleSymHom R (eulerForm R n) = 0 := by
  have hsq_zero : ((qNegTruncPoly R n * qTruncPoly R n) ^ 2).coeff n = 0 := by
    rw [sq, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum := Finset.mem_antidiagonal.mp hp
    rw [coeff_qNeg_mul_qTrunc R (by omega : p.1 ≤ n),
      coeff_qNeg_mul_qTrunc R (by omega : p.2 ≤ n)]
    rcases eq_or_ne p.1 0 with hp1 | hp1
    · have hp2 : p.2 ≠ 0 := by omega
      rw [ite_eq_right hp2, mul_zero]
    · rw [ite_eq_right hp1, zero_mul]
  rw [mul_pow, Polynomial.coeff_mul] at hsq_zero
  have hsq_pos : ∀ {s : ℕ}, s ≤ n →
      (qTruncPoly R n ^ 2).coeff s = doubleSymHom R (DirectSum.of _ s (stableHsymm R s)) :=
    fun {s} hs ↦ by
      rw [sq, Polynomial.coeff_mul, doubleSymHom_of_stableHsymm]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_sum := Finset.mem_antidiagonal.mp hp
      rw [coeff_qTruncPoly, coeff_qTruncPoly, ite_eq_left (by omega), ite_eq_left (by omega)]
  have hsq_neg : ∀ {r : ℕ}, r ≤ n →
      (qNegTruncPoly R n ^ 2).coeff r =
        (-1 : R) ^ r • doubleSymHom R (DirectSum.of _ r (stableHsymm R r)) :=
    fun {r} hr ↦ by
      rw [sq, Polynomial.coeff_mul, doubleSymHom_of_stableHsymm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_sum := Finset.mem_antidiagonal.mp hp
      rw [coeff_qNegTruncPoly, coeff_qNegTruncPoly, ite_eq_left (by omega), ite_eq_left (by omega),
        smul_mul_smul_comm, ← pow_add, hp_sum]
  have hmatch : ∑ p ∈ Finset.antidiagonal n,
      (qNegTruncPoly R n ^ 2).coeff p.1 * (qTruncPoly R n ^ 2).coeff p.2 =
      doubleSymHom R (eulerForm R n) := by
    rw [eulerForm_def, map_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum := Finset.mem_antidiagonal.mp hp
    rw [hsq_neg (by omega), hsq_pos (by omega), map_smul, map_mul, smul_mul_assoc]
  exact hmatch.symm.trans hsq_zero

private theorem eulerIdeal_le_ker_doubleSymHom (R : Type*) [CommRing R] :
    eulerIdeal R ≤ RingHom.ker (doubleSymHom R).toRingHom := by
  conv_lhs => rw [eulerIdeal_def]
  rw [Ideal.span_le]
  rintro _ ⟨m, rfl⟩
  exact doubleSymHom_eulerForm R (by omega)

/-- **Universal characteristic-free power-sum-doubling algebra endomorphism**
$\Theta_{\mathrm{double}} : \Omega_R \to \Omega_R$ descending $f \mapsto \theta(f[2X])$. -/
noncomputable def powerDoubleEndo (R : Type*) [CommRing R] : SchurQAlg R →ₐ[R] SchurQAlg R :=
  Ideal.Quotient.liftₐ (eulerIdeal R) (doubleSymHom R)
    fun _ hx ↦ RingHom.mem_ker.mp (eulerIdeal_le_ker_doubleSymHom R hx)

@[simp, grind =]
theorem powerDoubleEndo_thetaHom (R : Type*) [CommRing R] (x : SymmetricFunction R) :
    powerDoubleEndo R (thetaHom R x) =
      thetaHom R (SymmetricFunction.evalYEqX R (SymmetricFunction.addXY R x)) := by
  change Ideal.Quotient.liftₐ (eulerIdeal R) (doubleSymHom R) _ (thetaHom R x) =
    doubleSymHom R x
  rw [thetaHom_def, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.lift_mk (eulerIdeal R) (doubleSymHom R).toRingHom _

/-- Action of `powerDoubleEndo R` on $q_n$: $\Theta(q_n) = \sum_{a+b=n} q_a q_b$
($\Theta \mathcal{Q}(z) = \mathcal{Q}(z)^2$). -/
@[simp, grind =]
theorem powerDoubleEndo_qGen (R : Type*) [CommRing R] (n : ℕ) :
    powerDoubleEndo R (qGen R n) =
      ∑ p ∈ Finset.antidiagonal n, qGen R p.1 * qGen R p.2 := by
  rw [qGen_def, powerDoubleEndo_thetaHom]
  exact doubleSymHom_of_stableHsymm R n

/-- Action of `powerDoubleEndo R` on projected power sums: $\Theta(\theta(p_r)) = 2 \theta(p_r)$
for every $r \ne 0$. -/
@[grind =]
theorem powerDoubleEndo_thetaHom_of_stablePsum (R : Type*) [CommRing R] {r : ℕ} (hr : r ≠ 0) :
    powerDoubleEndo R (thetaHom R (DirectSum.of _ r (stablePsum R hr))) =
      (2 : R) • thetaHom R (DirectSum.of _ r (stablePsum R hr)) := by
  rw [powerDoubleEndo_thetaHom, SymmetricFunction.addXY_of_stablePsum hr, map_add,
    SymmetricFunction.evalYEqX_tmul, SymmetricFunction.evalYEqX_tmul, mul_one, one_mul,
    ← two_smul R, map_smul]

/-- `powerDoubleEndo R` preserves each homogeneous component `degreeSubmodule R n`. -/
theorem powerDoubleEndo_mem_degreeSubmodule (R : Type*) [CommRing R] {n : ℕ} {x : SchurQAlg R}
    (hx : x ∈ degreeSubmodule R n) :
    powerDoubleEndo R x ∈ degreeSubmodule R n := by
  have hx_eq : x = ((∑ μ : distincts n,
      (qStrictBasisDegree R n).repr ⟨x, hx⟩ μ • qStrictBasisDegree R n μ :
        degreeSubmodule R n) : SchurQAlg R) :=
    congrArg Subtype.val ((qStrictBasisDegree R n).sum_repr ⟨x, hx⟩).symm
  rw [hx_eq, Submodule.coe_sum, map_sum (powerDoubleEndo R)]
  refine Submodule.sum_mem _ fun μ _ ↦ ?_
  rw [Submodule.coe_smul, AlgHom.map_smul_of_tower (powerDoubleEndo R),
    coe_qStrictBasisDegree_apply]
  refine Submodule.smul_mem _ _ ?_
  have hone : powerDoubleEndo R 1 = 1 := RingHom.map_one (powerDoubleEndo R).toRingHom
  have hmul : ∀ u v : SchurQAlg R,
      powerDoubleEndo R (u * v) = powerDoubleEndo R u * powerDoubleEndo R v :=
    RingHom.map_mul (powerDoubleEndo R).toRingHom
  suffices ∀ s : Multiset ℕ,
      powerDoubleEndo R ((s.map (qGen R)).prod) ∈ degreeSubmodule R s.sum by
    have hm := this μ.1.parts
    rwa [μ.1.parts_sum, ← qPartition_def] at hm
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, hone, Multiset.sum_zero, ← qGen_zero R]
    exact qGen_mem_degreeSubmodule (R := R) 0
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, hmul, Multiset.sum_cons]
    refine mul_mem_degreeSubmodule ?_ ih
    rw [powerDoubleEndo_qGen]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp]
    exact mul_mem_degreeSubmodule (qGen_mem_degreeSubmodule _) (qGen_mem_degreeSubmodule _)

end SchurQ
