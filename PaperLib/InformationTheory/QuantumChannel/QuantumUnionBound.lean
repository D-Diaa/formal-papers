module

public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.InnerProductSpace.Positive

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Sequential Projective Measurements and the Quantum Union Bound

Theory of sequential orthogonal projections on arbitrary complex inner product spaces and
sequential projective (Lüders) measurements on finite-dimensional matrix algebras:

1. **Hilbert-space sequential projections**: `QuantumInformation.seqProject` applying a finite list
   `P : List (H →ₗ[ℂ] H)` of linear endomorphisms sequentially from left to right, norm
   monotonicity, single-projection Pythagorean identity, Sen's sequential $L^2$ vector-disturbance
   bound (`norm_sub_seqProject_sq_le`), the O'Donnell–Venkateswaran / Gao quantum union bound
   (`quantum_union_bound`) with universal constant `4` on arbitrary complex inner product spaces
   (requiring neither completeness nor finite-dimensionality), and the commuting classical
   constant-`1` refinement (`commuting_projection_union_bound`).
2. **Matrix and C⋆-matrix sequential measurements**: `QuantumInformation.seqMeasureMatrix` and
   `QuantumInformation.seqMeasureCStarMatrix` implementing sequential Lüders updates
   `σ ↦ p * σ * pᴴ`, preservation of Hermiticity and positive semidefiniteness, Gram-factorization
   lifting of the quantum union bound to positive semidefinite matrices
   (`quantum_union_bound_posSemidef`), density matrices (`quantum_union_bound_isDensityMatrix`),
   and `CStarMatrix` states (`quantum_union_bound_cstarMatrix`), together with pairwise-commuting
   constant-`1` refinements.
3. **Single-projection exactness and qubit sharpness witness**: exact Born-rule equality for a
   single projection (`one_sub_re_trace_seqMeasureMatrix_singleton`) and the explicit `Fin 2`
   Hadamard/computational-basis counterexample (`not_classical_union_bound_pauliZ_pauliX` and
   `not_classical_union_bound_cstarMatrix`) proving that the classical constant `1` fails for
   noncommuting sequential quantum measurements.

## References

- Jingliang Gao, *Quantum union bounds for sequential projective measurements*, Phys. Rev. A 92,
  052331 (2015).
- Ryan O'Donnell and Ramgopal Venkateswaran, *The quantum union bound made easy*, Symposium on
  Simplicity in Algorithms (SOSA), pp. 314–320 (2022).
- Pranab Sen, *Achieving the Han–Kobayashi inner bound for the quantum interference channel*, IEEE
  International Symposium on Information Theory (ISIT), pp. 736–740 (2012).

## Main declarations

- `QuantumInformation.seqProject`, `QuantumInformation.norm_seqProject_le`,
  `QuantumInformation.norm_seqProject_sq_le`,
  `QuantumInformation.norm_sq_sub_norm_seqProject_singleton_sq`,
  `QuantumInformation.norm_sub_seqProject_sq_le`,
  `QuantumInformation.quantum_union_bound`,
  `QuantumInformation.quantum_union_bound_of_isStarProjection`,
  `QuantumInformation.commuting_projection_union_bound`.
- `QuantumInformation.seqMeasureMatrix`, `QuantumInformation.posSemidef_seqMeasureMatrix`,
  `QuantumInformation.re_trace_seqMeasureMatrix_nonneg`,
  `QuantumInformation.re_trace_seqMeasureMatrix_le`,
  `QuantumInformation.re_trace_seqMeasureMatrix_le_one`,
  `QuantumInformation.quantum_union_bound_posSemidef`,
  `QuantumInformation.quantum_union_bound_isDensityMatrix`,
  `QuantumInformation.commuting_projection_union_bound_posSemidef`,
  `QuantumInformation.commuting_projection_union_bound_isDensityMatrix`.
- `QuantumInformation.seqMeasureCStarMatrix`,
  `QuantumInformation.ofMatrix_symm_seqMeasureCStarMatrix`,
  `QuantumInformation.seqMeasureCStarMatrix_nonneg`,
  `QuantumInformation.quantum_union_bound_cstarMatrix`.
- `QuantumInformation.trace_sub_trace_seqMeasureMatrix_singleton`,
  `QuantumInformation.one_sub_re_trace_seqMeasureMatrix_singleton`,
  `QuantumInformation.not_classical_union_bound_pauliZ_pauliX`,
  `QuantumInformation.not_classical_union_bound_cstarMatrix`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace QuantumInformation

/-! ### Section 1: Hilbert-Space Sequential Orthogonal Projections -/

section SeqProjectBasic

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- Sequential left-to-right application `p_{m-1} (⋯ (p_0 ψ))` of a finite list `P` of `ℂ`-linear
endomorphisms of `H` to an initial vector `ψ`. -/
def seqProject (P : List (H →ₗ[ℂ] H)) (ψ : H) : H :=
  P.foldl (fun v p ↦ p v) ψ

/-- Definitional unfolding of `seqProject` in terms of `List.foldl`. -/
theorem seqProject_def (P : List (H →ₗ[ℂ] H)) (ψ : H) :
    seqProject P ψ = P.foldl (fun v p ↦ p v) ψ := rfl

/-- Applying the empty operator list via `seqProject` returns the input vector. -/
@[simp, grind =] theorem seqProject_nil (ψ : H) :
    seqProject ([] : List (H →ₗ[ℂ] H)) ψ = ψ := rfl

/-- Applying `p :: P` via `seqProject` applies `p` first and then `seqProject P`. -/
@[simp, grind =] theorem seqProject_cons (p : H →ₗ[ℂ] H) (P : List (H →ₗ[ℂ] H)) (ψ : H) :
    seqProject (p :: P) ψ = seqProject P (p ψ) := rfl

/-- Applying a singleton list `[p]` via `seqProject` evaluates `p ψ`. -/
theorem seqProject_singleton (p : H →ₗ[ℂ] H) (ψ : H) :
    seqProject [p] ψ = p ψ := rfl

/-- `seqProject` converts list concatenation into sequential composition. -/
@[simp] theorem seqProject_append (P₁ P₂ : List (H →ₗ[ℂ] H)) (ψ : H) :
    seqProject (P₁ ++ P₂) ψ = seqProject P₂ (seqProject P₁ ψ) :=
  List.foldl_append

/-- `seqProject P` maps the zero vector to zero. -/
@[simp] theorem seqProject_zero (P : List (H →ₗ[ℂ] H)) :
    seqProject P (0 : H) = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih => simp [ih]

/-- `seqProject P` is additive in the input vector. -/
theorem seqProject_add (P : List (H →ₗ[ℂ] H)) (ψ φ : H) :
    seqProject P (ψ + φ) = seqProject P ψ + seqProject P φ := by
  induction P generalizing ψ φ with
  | nil => rfl
  | cons p P ih => simp [map_add, ih]

/-- `seqProject P` commutes with complex scalar multiplication. -/
theorem seqProject_smul (P : List (H →ₗ[ℂ] H)) (c : ℂ) (ψ : H) :
    seqProject P (c • ψ) = c • seqProject P ψ := by
  induction P generalizing ψ with
  | nil => rfl
  | cons p P ih => simp [map_smul, ih]

end SeqProjectBasic

section HilbertUnionBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma isSymmetric_one_sub {p : H →ₗ[ℂ] H} (hp : p.IsSymmetric) :
    (1 - p).IsSymmetric := fun x y ↦ by
  simp only [LinearMap.sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right, hp x y]

private lemma isIdempotentElem_one_sub {R : Type*} [Ring R] {p : R} (hp : IsIdempotentElem p) :
    IsIdempotentElem (1 - p) := by
  change (1 - p) * (1 - p) = 1 - p
  rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hp.eq, sub_self, sub_zero]

private lemma apply_idem {p : H →ₗ[ℂ] H} (hp : IsIdempotentElem p) (x : H) :
    p (p x) = p x :=
  DFunLike.congr_fun hp.eq x

private lemma inner_apply_one_sub_self {p : H →ₗ[ℂ] H} (hp_symm : p.IsSymmetric)
    (hp_idem : IsIdempotentElem p) (x : H) :
    ⟪p x, (1 - p) x⟫_ℂ = 0 := by
  rw [hp_symm x ((1 - p) x)]
  have h0 : p ((1 - p) x) = 0 := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, apply_idem hp_idem, sub_self]
  rw [h0, inner_zero_right]

private lemma pythagorean_symm_idem {p : H →ₗ[ℂ] H} (hp_symm : p.IsSymmetric)
    (hp_idem : IsIdempotentElem p) (x : H) :
    ‖x‖ ^ 2 = ‖p x‖ ^ 2 + ‖(1 - p) x‖ ^ 2 := by
  have hdecomp : x = p x + (1 - p) x := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, add_sub_cancel]
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq (𝕜 := ℂ), inner_apply_one_sub_self hp_symm hp_idem x]
  simp

private lemma norm_apply_sq_le {p : H →ₗ[ℂ] H} (hp_symm : p.IsSymmetric)
    (hp_idem : IsIdempotentElem p) (x : H) :
    ‖p x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  linarith [pythagorean_symm_idem hp_symm hp_idem x, sq_nonneg ‖(1 - p) x‖]

private lemma norm_apply_le {p : H →ₗ[ℂ] H} (hp_symm : p.IsSymmetric)
    (hp_idem : IsIdempotentElem p) (x : H) :
    ‖p x‖ ≤ ‖x‖ := by
  nlinarith [norm_apply_sq_le hp_symm hp_idem x, norm_nonneg (p x), norm_nonneg x]

/-- Sequential application of symmetric idempotent operators is a contraction in norm. -/
theorem norm_seqProject_le (P : List (H →ₗ[ℂ] H)) (hSymm : ∀ p ∈ P, p.IsSymmetric)
    (hIdem : ∀ p ∈ P, IsIdempotentElem p) (ψ : H) :
    ‖seqProject P ψ‖ ≤ ‖ψ‖ := by
  induction P generalizing ψ with
  | nil => exact le_rfl
  | cons p P ih =>
    exact (ih (fun q hq ↦ hSymm q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hIdem q (List.mem_cons_of_mem p hq)) (p ψ)).trans
      (norm_apply_le (hSymm p List.mem_cons_self) (hIdem p List.mem_cons_self) ψ)

/-- Sequential application of symmetric idempotent operators does not increase squared norm. -/
theorem norm_seqProject_sq_le (P : List (H →ₗ[ℂ] H)) (hSymm : ∀ p ∈ P, p.IsSymmetric)
    (hIdem : ∀ p ∈ P, IsIdempotentElem p) (ψ : H) :
    ‖seqProject P ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  induction P generalizing ψ with
  | nil => exact le_rfl
  | cons p P ih =>
    exact (ih (fun q hq ↦ hSymm q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hIdem q (List.mem_cons_of_mem p hq)) (p ψ)).trans
      (norm_apply_sq_le (hSymm p List.mem_cons_self) (hIdem p List.mem_cons_self) ψ)

/-- On a finite-dimensional complex inner product space, sequential application of `⋆`-projections
is a contraction in norm. -/
theorem norm_seqProject_le_of_isStarProjection [FiniteDimensional ℂ H] (P : List (H →ₗ[ℂ] H))
    (hP : ∀ p ∈ P, IsStarProjection p) (ψ : H) :
    ‖seqProject P ψ‖ ≤ ‖ψ‖ :=
  norm_seqProject_le P
    (fun p hp ↦ (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP p hp)).isSymmetric)
    (fun p hp ↦
      (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP p hp)).isIdempotentElem) ψ

/-- On a finite-dimensional complex inner product space, sequential application of `⋆`-projections
does not increase squared norm. -/
theorem norm_seqProject_sq_le_of_isStarProjection [FiniteDimensional ℂ H] (P : List (H →ₗ[ℂ] H))
    (hP : ∀ p ∈ P, IsStarProjection p) (ψ : H) :
    ‖seqProject P ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 :=
  norm_seqProject_sq_le P
    (fun p hp ↦ (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP p hp)).isSymmetric)
    (fun p hp ↦
      (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP p hp)).isIdempotentElem) ψ

/-- Pythagorean identity for a single symmetric idempotent `[p]`:
`‖ψ‖ ^ 2 - ‖seqProject [p] ψ‖ ^ 2 = ‖(1 - p) ψ‖ ^ 2`. -/
theorem norm_sq_sub_norm_seqProject_singleton_sq {p : H →ₗ[ℂ] H} (hp_symm : p.IsSymmetric)
    (hp_idem : IsIdempotentElem p) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖seqProject [p] ψ‖ ^ 2 = ‖(1 - p) ψ‖ ^ 2 := by
  rw [seqProject_singleton]
  linarith [pythagorean_symm_idem hp_symm hp_idem ψ]

private lemma norm_sum_range_sq (e : ℕ → H) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, e k‖ ^ 2 =
      (∑ k ∈ Finset.range m, ‖e k‖ ^ 2) +
        2 * ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, RCLike.re ⟪e k, e j⟫_ℂ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, norm_add_sq (𝕜 := ℂ), ih, Finset.sum_range_succ,
      Finset.sum_range_succ, sum_inner, map_sum]
    have hsym : ∑ j ∈ Finset.range m, RCLike.re ⟪e j, e m⟫_ℂ =
        ∑ j ∈ Finset.range m, RCLike.re ⟪e m, e j⟫_ℂ :=
      Finset.sum_congr rfl fun j _ ↦ inner_re_symm (𝕜 := ℂ) (e j) (e m)
    linarith

private lemma list_map_sum_eq_sum_range {α : Type*} (L : List α) (d : α) (f : α → ℝ) :
    (L.map f).sum = ∑ k ∈ Finset.range L.length, f (L[k]?.getD d) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [add_comm]

private lemma odonnell_venkateswaran_master (P : List (H →ₗ[ℂ] H))
    (hSymm : ∀ p ∈ P, p.IsSymmetric) (hIdem : ∀ p ∈ P, IsIdempotentElem p) (ψ : H) :
    let Δ := ‖ψ‖ ^ 2 - ‖seqProject P ψ‖ ^ 2
    0 ≤ Δ ∧ (Δ = 0 → ψ - seqProject P ψ = 0) ∧
      (Δ + ‖ψ - seqProject P ψ‖ ^ 2) ^ 2 ≤
        4 * Δ * (P.map (fun p ↦ ‖(1 - p) ψ‖ ^ 2)).sum := by
  intro Δ
  let m := P.length
  let p : ℕ → H →ₗ[ℂ] H := fun k ↦ P[k]?.getD 1
  let q : ℕ → H →ₗ[ℂ] H := fun k ↦ 1 - p k
  let ψs : ℕ → H := fun k ↦ seqProject (P.take k) ψ
  let e : ℕ → H := fun k ↦ q k (ψs k)
  have hp_symm (k : ℕ) (hk : k < m) : (p k).IsSymmetric := by
    have hget : p k = P[k] := by simp [p, List.getElem?_eq_getElem hk]
    exact hget ▸ hSymm P[k] (List.getElem_mem hk)
  have hp_idem (k : ℕ) (hk : k < m) : IsIdempotentElem (p k) := by
    have hget : p k = P[k] := by simp [p, List.getElem?_eq_getElem hk]
    exact hget ▸ hIdem P[k] (List.getElem_mem hk)
  have hstep (k : ℕ) (hk : k < m) : ψs (k + 1) = p k (ψs k) := by
    have hget : p k = P[k] := by simp [p, List.getElem?_eq_getElem hk]
    dsimp only [ψs]
    rw [← List.take_append_getElem hk, seqProject_append, seqProject_singleton, hget]
  have he_sub (k : ℕ) (hk : k < m) : e k = ψs k - ψs (k + 1) := by
    rw [hstep k hk]
    simp [e, q]
  have hvec_tel (k : ℕ) (hk : k ≤ m) : ∑ j ∈ Finset.range k, e j = ψ - ψs k := by
    have hcongr : ∑ j ∈ Finset.range k, e j = ∑ j ∈ Finset.range k, (ψs j - ψs (j + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ he_sub j ((Finset.mem_range.mp hj).trans_le hk)
    rw [hcongr, Finset.sum_range_sub' ψs k]
    simp [ψs]
  have hvec_full : ∑ k ∈ Finset.range m, e k = ψ - seqProject P ψ := by
    simpa [ψs, m, List.take_length] using hvec_tel m le_rfl
  have hnorm_step (k : ℕ) (hk : k < m) : ‖e k‖ ^ 2 = ‖ψs k‖ ^ 2 - ‖ψs (k + 1)‖ ^ 2 := by
    have hpyth := pythagorean_symm_idem (hp_symm k hk) (hp_idem k hk) (ψs k)
    rw [← hstep k hk] at hpyth
    dsimp only [e, q]
    linarith
  have hΔ_eq : ∑ k ∈ Finset.range m, ‖e k‖ ^ 2 = Δ := by
    have hcongr : ∑ k ∈ Finset.range m, ‖e k‖ ^ 2 =
        ∑ k ∈ Finset.range m, (‖ψs k‖ ^ 2 - ‖ψs (k + 1)‖ ^ 2) :=
      Finset.sum_congr rfl fun k hk ↦ hnorm_step k (Finset.mem_range.mp hk)
    rw [hcongr, Finset.sum_range_sub' (fun k ↦ ‖ψs k‖ ^ 2) m]
    simp [ψs, m, Δ, List.take_length]
  have hΔ_nonneg : 0 ≤ Δ := by
    rw [← hΔ_eq]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hΔ_zero : Δ = 0 → ψ - seqProject P ψ = 0 := fun h0 ↦ by
    rw [← hΔ_eq] at h0
    rw [← hvec_full]
    refine Finset.sum_eq_zero fun k hk ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ‖e j‖).mp h0 k hk
  have hinner_step (k : ℕ) (hk : k < m) :
      RCLike.re ⟪e k, q k ψ⟫_ℂ =
        ‖e k‖ ^ 2 + ∑ j ∈ Finset.range k, RCLike.re ⟪e k, e j⟫_ℂ := by
    have hq_symm : (q k).IsSymmetric := isSymmetric_one_sub (hp_symm k hk)
    have hq_idem : IsIdempotentElem (q k) := isIdempotentElem_one_sub (hp_idem k hk)
    have hqe : q k (e k) = e k := apply_idem hq_idem (ψs k)
    have h1 : ⟪e k, q k ψ⟫_ℂ = ⟪e k, ψ⟫_ℂ := by rw [← hq_symm (e k) ψ, hqe]
    have hdecomp : ψ = ψs k + ∑ j ∈ Finset.range k, e j := by
      rw [hvec_tel k hk.le, add_sub_cancel]
    have he_ψs : ⟪e k, ψs k⟫_ℂ = ⟪e k, e k⟫_ℂ := by
      conv_lhs => rw [← hqe]
      exact hq_symm (e k) (ψs k)
    rw [h1, hdecomp, inner_add_right, he_ψs, inner_sum, map_add, map_sum]
    have hself : RCLike.re ⟪e k, e k⟫_ℂ = ‖e k‖ ^ 2 := by simp [sq]
    rw [hself]
  have hident : Δ + ‖ψ - seqProject P ψ‖ ^ 2 =
      2 * ∑ k ∈ Finset.range m, RCLike.re ⟪e k, q k ψ⟫_ℂ := by
    have hsum_inner : ∑ k ∈ Finset.range m, RCLike.re ⟪e k, q k ψ⟫_ℂ =
        Δ + ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, RCLike.re ⟪e k, e j⟫_ℂ := by
      calc ∑ k ∈ Finset.range m, RCLike.re ⟪e k, q k ψ⟫_ℂ
          = ∑ k ∈ Finset.range m,
              (‖e k‖ ^ 2 + ∑ j ∈ Finset.range k, RCLike.re ⟪e k, e j⟫_ℂ) :=
            Finset.sum_congr rfl fun k hk ↦ hinner_step k (Finset.mem_range.mp hk)
        _ = Δ + ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range k, RCLike.re ⟪e k, e j⟫_ℂ := by
            rw [Finset.sum_add_distrib, hΔ_eq]
    have hexp := norm_sum_range_sq e m
    rw [hvec_full, hΔ_eq] at hexp
    linarith
  have hle_norm : Δ + ‖ψ - seqProject P ψ‖ ^ 2 ≤
      2 * ∑ k ∈ Finset.range m, ‖e k‖ * ‖q k ψ‖ := by
    rw [hident]
    gcongr with k
    exact re_inner_le_norm (e k) (q k ψ)
  have hsq_le : (Δ + ‖ψ - seqProject P ψ‖ ^ 2) ^ 2 ≤
      4 * Δ * ∑ k ∈ Finset.range m, ‖q k ψ‖ ^ 2 := by
    have hnn : 0 ≤ Δ + ‖ψ - seqProject P ψ‖ ^ 2 := add_nonneg hΔ_nonneg (sq_nonneg _)
    have h1 : (Δ + ‖ψ - seqProject P ψ‖ ^ 2) ^ 2 ≤
        (2 * ∑ k ∈ Finset.range m, ‖e k‖ * ‖q k ψ‖) ^ 2 :=
      pow_le_pow_left₀ hnn hle_norm 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m)
      (fun k ↦ ‖e k‖) (fun k ↦ ‖q k ψ‖)
    rw [hΔ_eq] at hcs
    nlinarith
  have hsum_q : (P.map (fun r ↦ ‖(1 - r) ψ‖ ^ 2)).sum =
      ∑ k ∈ Finset.range m, ‖q k ψ‖ ^ 2 :=
    list_map_sum_eq_sum_range P 1 (fun r ↦ ‖(1 - r) ψ‖ ^ 2)
  exact ⟨hΔ_nonneg, hΔ_zero, hsum_q ▸ hsq_le⟩

/-- **Sequential gentle measurement ($L^2$ vector-disturbance) bound** (Sen 2012;
O'Donnell–Venkateswaran 2022): for any finite list `P` of symmetric idempotent endomorphisms on a
complex inner product space `H` and any `ψ : H`,
`‖ψ - seqProject P ψ‖ ^ 2 ≤ ∑_{p ∈ P} ‖(1 - p) ψ‖ ^ 2`. -/
theorem norm_sub_seqProject_sq_le (P : List (H →ₗ[ℂ] H))
    (hSymm : ∀ p ∈ P, p.IsSymmetric) (hIdem : ∀ p ∈ P, IsIdempotentElem p) (ψ : H) :
    ‖ψ - seqProject P ψ‖ ^ 2 ≤ (P.map (fun p ↦ ‖(1 - p) ψ‖ ^ 2)).sum := by
  obtain ⟨hΔ_nn, hΔ_zero, hmaster⟩ := odonnell_venkateswaran_master P hSymm hIdem ψ
  set Δ := ‖ψ‖ ^ 2 - ‖seqProject P ψ‖ ^ 2
  set S := (P.map (fun p ↦ ‖(1 - p) ψ‖ ^ 2)).sum
  have hS_nn : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    positivity
  rcases hΔ_nn.eq_or_lt with h0 | hpos
  · rw [hΔ_zero h0.symm, norm_zero, sq, zero_mul]
    exact hS_nn
  · have h4 : 4 * Δ * ‖ψ - seqProject P ψ‖ ^ 2 ≤ (Δ + ‖ψ - seqProject P ψ‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (Δ - ‖ψ - seqProject P ψ‖ ^ 2)]
    nlinarith

/-- **Quantum union bound on complex inner product spaces** (Gao 2015;
O'Donnell–Venkateswaran 2022): for any finite list `P` of symmetric idempotent `ℂ`-linear
endomorphisms on a complex inner product space `H` (not assumed complete or finite-dimensional) and
any vector `ψ : H`,
`‖ψ‖ ^ 2 - ‖seqProject P ψ‖ ^ 2 ≤ 4 * ∑_{p ∈ P} ‖(1 - p) ψ‖ ^ 2`. -/
theorem quantum_union_bound (P : List (H →ₗ[ℂ] H))
    (hSymm : ∀ p ∈ P, p.IsSymmetric) (hIdem : ∀ p ∈ P, IsIdempotentElem p) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖seqProject P ψ‖ ^ 2 ≤
      4 * (P.map (fun p ↦ ‖(1 - p) ψ‖ ^ 2)).sum := by
  obtain ⟨hΔ_nn, _, hmaster⟩ := odonnell_venkateswaran_master P hSymm hIdem ψ
  set Δ := ‖ψ‖ ^ 2 - ‖seqProject P ψ‖ ^ 2
  set S := (P.map (fun p ↦ ‖(1 - p) ψ‖ ^ 2)).sum
  have hS_nn : 0 ≤ S := List.sum_nonneg fun x hx ↦ by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    positivity
  rcases hΔ_nn.eq_or_lt with h0 | hpos
  · linarith
  · have hle : Δ ^ 2 ≤ (Δ + ‖ψ - seqProject P ψ‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ‖ψ - seqProject P ψ‖]
    nlinarith

/-- Finite-dimensional `IsStarProjection` specialization of `quantum_union_bound`. -/
theorem quantum_union_bound_of_isStarProjection [FiniteDimensional ℂ H] (P : List (H →ₗ[ℂ] H))
    (hP : ∀ p ∈ P, IsStarProjection p) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖seqProject P ψ‖ ^ 2 ≤
      4 * (P.map (fun p ↦ ‖(1 - p) ψ‖ ^ 2)).sum :=
  quantum_union_bound P
    (fun p hp ↦ (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP p hp)).isSymmetric)
    (fun p hp ↦
      (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP p hp)).isIdempotentElem) ψ

private lemma sum_map_norm_one_sub_apply_sq_le {p : H →ₗ[ℂ] H} (hp_symm : p.IsSymmetric)
    (hp_idem : IsIdempotentElem p) (P : List (H →ₗ[ℂ] H)) (hComm : ∀ q ∈ P, Commute p q)
    (ψ : H) :
    (P.map (fun q ↦ ‖(1 - q) (p ψ)‖ ^ 2)).sum ≤ (P.map (fun q ↦ ‖(1 - q) ψ‖ ^ 2)).sum := by
  induction P with
  | nil => simp
  | cons q Q ih =>
    simp only [List.map_cons, List.sum_cons]
    have hpq : q (p ψ) = p (q ψ) := DFunLike.congr_fun (hComm q List.mem_cons_self).eq.symm ψ
    have hcomm_apply : (1 - q) (p ψ) = p ((1 - q) ψ) := by
      simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hpq]
    have hq_le : ‖(1 - q) (p ψ)‖ ^ 2 ≤ ‖(1 - q) ψ‖ ^ 2 :=
      hcomm_apply ▸ norm_apply_sq_le hp_symm hp_idem ((1 - q) ψ)
    linarith [ih (fun r hr ↦ hComm r (List.mem_cons_of_mem q hr))]

/-- **Commuting projection union bound**: when the symmetric idempotents in `P` pairwise commute,
the constant `4` in `quantum_union_bound` sharpens to the classical constant `1`. -/
theorem commuting_projection_union_bound (P : List (H →ₗ[ℂ] H))
    (hSymm : ∀ p ∈ P, p.IsSymmetric) (hIdem : ∀ p ∈ P, IsIdempotentElem p)
    (hComm : P.Pairwise Commute) (ψ : H) :
    ‖ψ‖ ^ 2 - ‖seqProject P ψ‖ ^ 2 ≤
      (P.map (fun p ↦ ‖(1 - p) ψ‖ ^ 2)).sum := by
  induction P generalizing ψ with
  | nil => simp
  | cons p P ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hComm
    have hp_symm : p.IsSymmetric := hSymm p List.mem_cons_self
    have hp_idem : IsIdempotentElem p := hIdem p List.mem_cons_self
    have hpyth := pythagorean_symm_idem hp_symm hp_idem ψ
    have hrec := ih (fun q hq ↦ hSymm q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hIdem q (List.mem_cons_of_mem p hq)) htail (p ψ)
    have hmap := sum_map_norm_one_sub_apply_sq_le hp_symm hp_idem P hhead ψ
    simp only [seqProject_cons, List.map_cons, List.sum_cons]
    linarith

end HilbertUnionBound

/-! ### Section 2: Matrix and C⋆-Matrix Sequential Projective Measurements -/

section MatrixSequentialMeasurement

/-- Sequential projective (Lüders) post-measurement operator
`p_{m-1} * (⋯ (p_0 * ρ * p_0ᴴ) ⋯) * p_{m-1}ᴴ` on `Matrix n n ℂ`. -/
def seqMeasureMatrix {n : Type*} [Fintype n] (P : List (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  P.foldl (fun σ p ↦ p * σ * pᴴ) ρ

/-- Definitional unfolding of `seqMeasureMatrix` in terms of `List.foldl`. -/
theorem seqMeasureMatrix_def {n : Type*} [Fintype n] (P : List (Matrix n n ℂ))
    (ρ : Matrix n n ℂ) :
    seqMeasureMatrix P ρ = P.foldl (fun σ p ↦ p * σ * pᴴ) ρ := rfl

/-- Applying the empty matrix list via `seqMeasureMatrix` leaves `ρ` unchanged. -/
@[simp, grind =] theorem seqMeasureMatrix_nil {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) :
    seqMeasureMatrix ([] : List (Matrix n n ℂ)) ρ = ρ := rfl

/-- Applying `p :: P` via `seqMeasureMatrix` updates `ρ` to `p * ρ * pᴴ` and continues with `P`. -/
@[simp, grind =] theorem seqMeasureMatrix_cons {n : Type*} [Fintype n] (p : Matrix n n ℂ)
    (P : List (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    seqMeasureMatrix (p :: P) ρ = seqMeasureMatrix P (p * ρ * pᴴ) := rfl

/-- Singleton evaluation of `seqMeasureMatrix`: `seqMeasureMatrix [p] ρ = p * ρ * pᴴ`. -/
theorem seqMeasureMatrix_singleton {n : Type*} [Fintype n] (p : Matrix n n ℂ)
    (ρ : Matrix n n ℂ) :
    seqMeasureMatrix [p] ρ = p * ρ * pᴴ := rfl

/-- `seqMeasureMatrix` converts list concatenation into sequential composition. -/
@[simp] theorem seqMeasureMatrix_append {n : Type*} [Fintype n]
    (P₁ P₂ : List (Matrix n n ℂ)) (ρ : Matrix n n ℂ) :
    seqMeasureMatrix (P₁ ++ P₂) ρ = seqMeasureMatrix P₂ (seqMeasureMatrix P₁ ρ) :=
  List.foldl_append

/-- `seqMeasureMatrix P` maps the zero matrix to zero. -/
@[simp] theorem seqMeasureMatrix_zero {n : Type*} [Fintype n] (P : List (Matrix n n ℂ)) :
    seqMeasureMatrix P (0 : Matrix n n ℂ) = 0 := by
  induction P with
  | nil => rfl
  | cons p P ih => simp [ih]

/-- `seqMeasureMatrix P` is additive in the input matrix. -/
theorem seqMeasureMatrix_add {n : Type*} [Fintype n] (P : List (Matrix n n ℂ))
    (ρ σ : Matrix n n ℂ) :
    seqMeasureMatrix P (ρ + σ) = seqMeasureMatrix P ρ + seqMeasureMatrix P σ := by
  induction P generalizing ρ σ with
  | nil => rfl
  | cons p P ih => simp only [seqMeasureMatrix_cons, Matrix.mul_add, Matrix.add_mul, ih]

/-- `seqMeasureMatrix P` commutes with scalar multiplication. -/
theorem seqMeasureMatrix_smul {n : Type*} [Fintype n] (P : List (Matrix n n ℂ))
    (c : ℂ) (ρ : Matrix n n ℂ) :
    seqMeasureMatrix P (c • ρ) = c • seqMeasureMatrix P ρ := by
  induction P generalizing ρ with
  | nil => rfl
  | cons p P ih => simp only [seqMeasureMatrix_cons, Matrix.mul_smul, Matrix.smul_mul, ih]

/-- `seqMeasureMatrix P` preserves Hermiticity for any list `P`. -/
theorem isHermitian_seqMeasureMatrix {n : Type*} [Fintype n] (P : List (Matrix n n ℂ))
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    (seqMeasureMatrix P ρ).IsHermitian := by
  induction P generalizing ρ with
  | nil => exact hρ
  | cons p P ih =>
    refine ih ?_
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.mul_assoc]

/-- `seqMeasureMatrix P` preserves positive semidefiniteness for any list `P`. -/
theorem posSemidef_seqMeasureMatrix {n : Type*} [Fintype n] (P : List (Matrix n n ℂ))
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    (seqMeasureMatrix P ρ).PosSemidef := by
  induction P generalizing ρ with
  | nil => exact hρ
  | cons p P ih => exact ih (hρ.mul_mul_conjTranspose_same p)

/-- For any positive semidefinite matrix `ρ`, `RCLike.re (seqMeasureMatrix P ρ).trace` is
nonnegative. -/
theorem re_trace_seqMeasureMatrix_nonneg {n : Type*} [Fintype n] (P : List (Matrix n n ℂ))
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ RCLike.re (seqMeasureMatrix P ρ).trace := by
  classical
  have hpsd := posSemidef_seqMeasureMatrix P hρ
  rw [hpsd.isHermitian.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hpsd.eigenvalues_nonneg i

private def colVec {n : Type*} (M : Matrix n n ℂ) (j : n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 fun i ↦ M i j

private lemma toEuclideanLin_colVec {n : Type*} [Fintype n] [DecidableEq n]
    (p M : Matrix n n ℂ) (j : n) :
    p.toEuclideanLin (colVec M j) = colVec (p * M) j := by
  ext i
  simp [colVec, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma seqProject_map_toEuclideanLin_colVec {n : Type*} [Fintype n] [DecidableEq n]
    (P : List (Matrix n n ℂ)) (B : Matrix n n ℂ) (j : n) :
    seqProject (P.map Matrix.toEuclideanLin) (colVec B j) =
      colVec (P.foldl (fun M p ↦ p * M) B) j := by
  induction P generalizing B with
  | nil => rfl
  | cons p P ih =>
    simp only [List.map_cons, seqProject_cons, toEuclideanLin_colVec, List.foldl_cons, ih]

private lemma seqMeasureMatrix_mul_conjTranspose_self {n : Type*} [Fintype n]
    (P : List (Matrix n n ℂ)) (B : Matrix n n ℂ) :
    seqMeasureMatrix P (B * Bᴴ) =
      (P.foldl (fun M p ↦ p * M) B) * (P.foldl (fun M p ↦ p * M) B)ᴴ := by
  induction P generalizing B with
  | nil => rfl
  | cons p P ih =>
    have hmul : p * (B * Bᴴ) * pᴴ = (p * B) * (p * B)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [seqMeasureMatrix_cons, List.foldl_cons, hmul, ih (p * B)]

private lemma re_trace_mul_conjTranspose_self {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    RCLike.re (M * Mᴴ).trace = ∑ j : n, ‖colVec M j‖ ^ 2 := by
  have hcol (j : n) : ‖colVec M j‖ ^ 2 = ∑ i : n, RCLike.re (M i j * star (M i j)) := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (colVec M j), PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply]
    dsimp only [colVec, WithLp.ofLp_toLp]
    rw [starRingEnd_apply, mul_comm]
  simp_rw [hcol]
  rw [← Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]

private lemma toEuclideanLin_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (X.toEuclideanLin * Y.toEuclideanLin) v = (X * Y).toEuclideanLin v := by
  ext k
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma forall_isSymmetric_map_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {P : List (Matrix n n ℂ)} (hP : ∀ p ∈ P, IsStarProjection p) :
    ∀ L ∈ P.map Matrix.toEuclideanLin, L.IsSymmetric := by
  intro L hL
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSelfAdjoint.mpr (hP p hp).2)

private lemma forall_isIdempotentElem_map_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    {P : List (Matrix n n ℂ)} (hP : ∀ p ∈ P, IsStarProjection p) :
    ∀ L ∈ P.map Matrix.toEuclideanLin, IsIdempotentElem L := by
  intro L hL
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
  exact LinearMap.ext fun v ↦ by rw [toEuclideanLin_mul_apply, (hP p hp).1.eq]

private lemma re_trace_one_sub_mul_gram {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix n n ℂ} (hp : IsStarProjection p) (B : Matrix n n ℂ) :
    RCLike.re ((1 - p) * (B * Bᴴ)).trace =
      ∑ j : n, ‖(1 - p.toEuclideanLin) (colVec B j)‖ ^ 2 := by
  have hq : IsStarProjection (1 - p) := isStarProjection_one_sub_iff.mpr hp
  have hq_herm : (1 - p)ᴴ = 1 - p := hq.2
  have hq_idem : (1 - p) * (1 - p) = 1 - p := hq.1.eq
  have hprod : (1 - p) * (B * Bᴴ) * (1 - p)ᴴ = ((1 - p) * B) * ((1 - p) * B)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr : ((1 - p) * (B * Bᴴ)).trace = (((1 - p) * B) * ((1 - p) * B)ᴴ).trace := by
    rw [← hprod, ← Matrix.trace_mul_comm (1 - p)ᴴ ((1 - p) * (B * Bᴴ)),
      ← Matrix.mul_assoc (1 - p)ᴴ (1 - p) (B * Bᴴ), hq_herm, hq_idem]
  rw [htr, re_trace_mul_conjTranspose_self]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hvec : (1 - p.toEuclideanLin) (colVec B j) = colVec ((1 - p) * B) j := by
    rw [LinearMap.sub_apply, one_apply_eq_self, toEuclideanLin_colVec]
    ext i
    simp [colVec, Matrix.sub_mul]
  rw [hvec]

private lemma sum_fintype_list_map_sum {α n : Type*} [Fintype n] (L : List α) (f : α → n → ℝ) :
    ∑ j : n, (L.map (fun a ↦ f a j)).sum = (L.map (fun a ↦ ∑ j : n, f a j)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Sequential projective measurements do not increase the trace of a positive semidefinite
matrix. -/
theorem re_trace_seqMeasureMatrix_le {n : Type*} [Fintype n]
    (P : List (Matrix n n ℂ)) (hP : ∀ p ∈ P, IsStarProjection p)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    RCLike.re (seqMeasureMatrix P ρ).trace ≤ RCLike.re ρ.trace := by
  classical
  induction P generalizing ρ with
  | nil => exact le_rfl
  | cons p P ih =>
    have hp : IsStarProjection p := hP p List.mem_cons_self
    have hstep := ih (fun q hq ↦ hP q (List.mem_cons_of_mem p hq))
      (hρ.mul_mul_conjTranspose_same p)
    have hq : IsStarProjection (1 - p) := isStarProjection_one_sub_iff.mpr hp
    have hp_conj : pᴴ = p := hp.2
    have hq_conj : (1 - p)ᴴ = 1 - p := hq.2
    have htr_p : (p * ρ * pᴴ).trace = (p * ρ).trace := by
      rw [Matrix.trace_mul_comm (p * ρ) pᴴ, ← Matrix.mul_assoc, hp_conj, hp.1.eq]
    have htr_q : ((1 - p) * ρ * (1 - p)ᴴ).trace = ρ.trace - (p * ρ * pᴴ).trace := by
      rw [Matrix.trace_mul_comm ((1 - p) * ρ) (1 - p)ᴴ, ← Matrix.mul_assoc, hq_conj, hq.1.eq,
        Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr_p]
    have hq_nn : 0 ≤ RCLike.re ((1 - p) * ρ * (1 - p)ᴴ).trace :=
      re_trace_seqMeasureMatrix_nonneg [] (hρ.mul_mul_conjTranspose_same (1 - p))
    rw [htr_q, map_sub] at hq_nn
    simp only [seqMeasureMatrix_cons]
    linarith

/-- On any density matrix `ρ`, `RCLike.re (seqMeasureMatrix P ρ).trace ≤ 1` when `P` consists of
`⋆`-projections. -/
theorem re_trace_seqMeasureMatrix_le_one {n : Type*} [Fintype n]
    (P : List (Matrix n n ℂ)) (hP : ∀ p ∈ P, IsStarProjection p)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    RCLike.re (seqMeasureMatrix P ρ).trace ≤ 1 :=
  (re_trace_seqMeasureMatrix_le P hP hρ.posSemidef).trans_eq hρ.re_trace

/-- **Matrix quantum union bound for positive semidefinite operators** (Gao 2015;
O'Donnell–Venkateswaran 2022): for any list `P` of `⋆`-projections in `Matrix n n ℂ` and any
positive semidefinite matrix `ρ`,
`RCLike.re ρ.trace - RCLike.re (seqMeasureMatrix P ρ).trace ≤ 4 * ∑_{p ∈ P} Re Tr((1 - p) * ρ)`. -/
theorem quantum_union_bound_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (P : List (Matrix n n ℂ)) (hP : ∀ p ∈ P, IsStarProjection p)
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    RCLike.re ρ.trace - RCLike.re (seqMeasureMatrix P ρ).trace ≤
      4 * (P.map (fun p ↦ RCLike.re ((1 - p) * ρ).trace)).sum := by
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hρ
  set B : Matrix n n ℂ := Aᴴ
  have hBB : Aᴴ * A = B * Bᴴ := by simp [B]
  rw [hBB, seqMeasureMatrix_mul_conjTranspose_self, re_trace_mul_conjTranspose_self,
    re_trace_mul_conjTranspose_self, ← Finset.sum_sub_distrib]
  have hcol (j : n) :
      ‖colVec B j‖ ^ 2 - ‖colVec (P.foldl (fun M p ↦ p * M) B) j‖ ^ 2 ≤
        4 * (P.map (fun p ↦ ‖(1 - p.toEuclideanLin) (colVec B j)‖ ^ 2)).sum := by
    rw [← seqProject_map_toEuclideanLin_colVec]
    simpa only [List.map_map, Function.comp_def] using
      quantum_union_bound (P.map Matrix.toEuclideanLin)
        (forall_isSymmetric_map_toEuclideanLin hP)
        (forall_isIdempotentElem_map_toEuclideanLin hP) (colVec B j)
  calc ∑ j : n, (‖colVec B j‖ ^ 2 - ‖colVec (P.foldl (fun M p ↦ p * M) B) j‖ ^ 2)
      ≤ ∑ j : n, 4 * (P.map (fun p ↦ ‖(1 - p.toEuclideanLin) (colVec B j)‖ ^ 2)).sum :=
        Finset.sum_le_sum fun j _ ↦ hcol j
    _ = 4 * (P.map (fun p ↦ ∑ j : n, ‖(1 - p.toEuclideanLin) (colVec B j)‖ ^ 2)).sum := by
        rw [← Finset.mul_sum, sum_fintype_list_map_sum]
    _ = 4 * (P.map (fun p ↦ RCLike.re ((1 - p) * (B * Bᴴ)).trace)).sum := by
        congr 2
        exact List.map_congr_left fun p hp ↦ (re_trace_one_sub_mul_gram (hP p hp) B).symm

/-- **Quantum union bound for density matrices**: for any list `P` of `⋆`-projections in
`Matrix n n ℂ` and any density matrix `ρ`,
`1 - RCLike.re (seqMeasureMatrix P ρ).trace ≤ 4 * ∑_{p ∈ P} RCLike.re ((1 - p) * ρ).trace`. -/
theorem quantum_union_bound_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (P : List (Matrix n n ℂ)) (hP : ∀ p ∈ P, IsStarProjection p)
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    1 - RCLike.re (seqMeasureMatrix P ρ).trace ≤
      4 * (P.map (fun p ↦ RCLike.re ((1 - p) * ρ).trace)).sum := by
  simpa only [hρ.re_trace] using quantum_union_bound_posSemidef P hP hρ.posSemidef

/-- **Commuting matrix union bound for positive semidefinite matrices**: when `P` consists of
pairwise commuting `⋆`-projections, the constant `4` in `quantum_union_bound_posSemidef` sharpens
to `1`. -/
theorem commuting_projection_union_bound_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    (P : List (Matrix n n ℂ)) (hP : ∀ p ∈ P, IsStarProjection p)
    (hComm : P.Pairwise Commute) {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) :
    RCLike.re ρ.trace - RCLike.re (seqMeasureMatrix P ρ).trace ≤
      (P.map (fun p ↦ RCLike.re ((1 - p) * ρ).trace)).sum := by
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hρ
  set B : Matrix n n ℂ := Aᴴ
  have hBB : Aᴴ * A = B * Bᴴ := by simp [B]
  rw [hBB, seqMeasureMatrix_mul_conjTranspose_self, re_trace_mul_conjTranspose_self,
    re_trace_mul_conjTranspose_self, ← Finset.sum_sub_distrib]
  have hPair : (P.map Matrix.toEuclideanLin).Pairwise Commute :=
    hComm.map Matrix.toEuclideanLin fun p q hpq ↦
      LinearMap.ext fun v ↦ by rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hpq.eq]
  have hcol (j : n) :
      ‖colVec B j‖ ^ 2 - ‖colVec (P.foldl (fun M p ↦ p * M) B) j‖ ^ 2 ≤
        (P.map (fun p ↦ ‖(1 - p.toEuclideanLin) (colVec B j)‖ ^ 2)).sum := by
    rw [← seqProject_map_toEuclideanLin_colVec]
    simpa only [List.map_map, Function.comp_def] using
      commuting_projection_union_bound (P.map Matrix.toEuclideanLin)
        (forall_isSymmetric_map_toEuclideanLin hP)
        (forall_isIdempotentElem_map_toEuclideanLin hP) hPair (colVec B j)
  calc ∑ j : n, (‖colVec B j‖ ^ 2 - ‖colVec (P.foldl (fun M p ↦ p * M) B) j‖ ^ 2)
      ≤ ∑ j : n, (P.map (fun p ↦ ‖(1 - p.toEuclideanLin) (colVec B j)‖ ^ 2)).sum :=
        Finset.sum_le_sum fun j _ ↦ hcol j
    _ = (P.map (fun p ↦ ∑ j : n, ‖(1 - p.toEuclideanLin) (colVec B j)‖ ^ 2)).sum :=
        sum_fintype_list_map_sum P _
    _ = (P.map (fun p ↦ RCLike.re ((1 - p) * (B * Bᴴ)).trace)).sum := by
        congr 1
        exact List.map_congr_left fun p hp ↦ (re_trace_one_sub_mul_gram (hP p hp) B).symm

/-- **Commuting matrix union bound for density matrices**: when `P` consists of pairwise commuting
`⋆`-projections, the sequential failure probability is bounded by the classical sum with constant
`1`. -/
theorem commuting_projection_union_bound_isDensityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (P : List (Matrix n n ℂ)) (hP : ∀ p ∈ P, IsStarProjection p)
    (hComm : P.Pairwise Commute) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    1 - RCLike.re (seqMeasureMatrix P ρ).trace ≤
      (P.map (fun p ↦ RCLike.re ((1 - p) * ρ).trace)).sum := by
  simpa only [hρ.re_trace] using
    commuting_projection_union_bound_posSemidef P hP hComm hρ.posSemidef

end MatrixSequentialMeasurement

section CStarMatrixBridge

/-- Sequential projective (Lüders) post-measurement operator
`p_{m-1} * (⋯ (p_0 * ρ * star p_0) ⋯) * star p_{m-1}` on `CStarMatrix n n ℂ`. -/
def seqMeasureCStarMatrix {n : Type*} [Fintype n] (P : List (CStarMatrix n n ℂ))
    (ρ : CStarMatrix n n ℂ) : CStarMatrix n n ℂ :=
  P.foldl (fun σ p ↦ p * σ * star p) ρ

/-- Definitional unfolding of `seqMeasureCStarMatrix` in terms of `List.foldl`. -/
theorem seqMeasureCStarMatrix_def {n : Type*} [Fintype n] (P : List (CStarMatrix n n ℂ))
    (ρ : CStarMatrix n n ℂ) :
    seqMeasureCStarMatrix P ρ = P.foldl (fun σ p ↦ p * σ * star p) ρ := rfl

/-- Applying the empty list via `seqMeasureCStarMatrix` leaves `ρ` unchanged. -/
@[simp, grind =] theorem seqMeasureCStarMatrix_nil {n : Type*} [Fintype n]
    (ρ : CStarMatrix n n ℂ) :
    seqMeasureCStarMatrix ([] : List (CStarMatrix n n ℂ)) ρ = ρ := rfl

/-- Applying `p :: P` via `seqMeasureCStarMatrix` updates `ρ` to `p * ρ * star p` and continues. -/
@[simp, grind =] theorem seqMeasureCStarMatrix_cons {n : Type*} [Fintype n]
    (p : CStarMatrix n n ℂ) (P : List (CStarMatrix n n ℂ)) (ρ : CStarMatrix n n ℂ) :
    seqMeasureCStarMatrix (p :: P) ρ = seqMeasureCStarMatrix P (p * ρ * star p) := rfl

/-- Singleton evaluation of `seqMeasureCStarMatrix`:
`seqMeasureCStarMatrix [p] ρ = p * ρ * star p`. -/
theorem seqMeasureCStarMatrix_singleton {n : Type*} [Fintype n] (p : CStarMatrix n n ℂ)
    (ρ : CStarMatrix n n ℂ) :
    seqMeasureCStarMatrix [p] ρ = p * ρ * star p := rfl

/-- `seqMeasureCStarMatrix` converts list concatenation into sequential composition. -/
@[simp] theorem seqMeasureCStarMatrix_append {n : Type*} [Fintype n]
    (P₁ P₂ : List (CStarMatrix n n ℂ)) (ρ : CStarMatrix n n ℂ) :
    seqMeasureCStarMatrix (P₁ ++ P₂) ρ =
      seqMeasureCStarMatrix P₂ (seqMeasureCStarMatrix P₁ ρ) :=
  List.foldl_append

/-- `CStarMatrix.ofMatrix.symm` intertwines `seqMeasureCStarMatrix` with `seqMeasureMatrix`. -/
@[simp, grind =] theorem ofMatrix_symm_seqMeasureCStarMatrix {n : Type*} [Fintype n]
    (P : List (CStarMatrix n n ℂ)) (ρ : CStarMatrix n n ℂ) :
    CStarMatrix.ofMatrix.symm (seqMeasureCStarMatrix P ρ) =
      seqMeasureMatrix (P.map CStarMatrix.ofMatrix.symm) (CStarMatrix.ofMatrix.symm ρ) := by
  induction P generalizing ρ with
  | nil => rfl
  | cons p P ih =>
    simp only [seqMeasureCStarMatrix_cons, List.map_cons, seqMeasureMatrix_cons, ih,
      CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]

/-- `seqMeasureCStarMatrix P` preserves positivity in `CStarMatrix n n ℂ`. -/
theorem seqMeasureCStarMatrix_nonneg {n : Type*} [Fintype n] (P : List (CStarMatrix n n ℂ))
    {ρ : CStarMatrix n n ℂ} (hρ : 0 ≤ ρ) :
    0 ≤ seqMeasureCStarMatrix P ρ := by
  rw [CStarMatrix.nonneg_iff_posSemidef, ofMatrix_symm_seqMeasureCStarMatrix]
  exact posSemidef_seqMeasureMatrix _ (CStarMatrix.nonneg_iff_posSemidef.mp hρ)

private lemma isStarProjection_ofMatrix_symm {n : Type*} [Fintype n]
    {p : CStarMatrix n n ℂ} (hp : IsStarProjection p) :
    IsStarProjection (CStarMatrix.ofMatrix.symm p) := by
  rw [isStarProjection_iff'] at hp ⊢
  refine ⟨?_, ?_⟩
  · rw [← CStarMatrix.ofMatrix_symm_mul, hp.1]
  · change (CStarMatrix.ofMatrix.symm p)ᴴ = CStarMatrix.ofMatrix.symm p
    rw [← CStarMatrix.ofMatrix_symm_star, hp.2]

/-- **Quantum union bound on `CStarMatrix n n ℂ`**: for any list `P` of `⋆`-projections and any
density matrix `ρ : CStarMatrix n n ℂ`,
`1 - Re (trace (seqMeasureCStarMatrix P ρ)) ≤ 4 * ∑_{p ∈ P} Re (trace ((1 - p) * ρ))`. -/
theorem quantum_union_bound_cstarMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (P : List (CStarMatrix n n ℂ)) (hP : ∀ p ∈ P, IsStarProjection p)
    {ρ : CStarMatrix n n ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    1 - RCLike.re (CStarMatrix.trace (seqMeasureCStarMatrix P ρ)) ≤
      4 * (P.map (fun p ↦ RCLike.re (CStarMatrix.trace ((1 - p) * ρ)))).sum := by
  have hmat := quantum_union_bound_isDensityMatrix (P.map CStarMatrix.ofMatrix.symm)
    (fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact isStarProjection_ofMatrix_symm (hP p hp))
    hρ
  have hsub (p : CStarMatrix n n ℂ) :
      CStarMatrix.ofMatrix.symm (1 - p) = 1 - CStarMatrix.ofMatrix.symm p := rfl
  simpa only [CStarMatrix.trace_def, ofMatrix_symm_seqMeasureCStarMatrix, List.map_map,
    Function.comp_def, CStarMatrix.ofMatrix_symm_mul, hsub] using hmat

end CStarMatrixBridge

/-! ### Section 3: Single-Projection Exactness and Qubit Sharpness Witness -/

section BaseCasesAndSharpness

/-- For a single `⋆`-projection `p` and any matrix `ρ`,
`ρ.trace - (seqMeasureMatrix [p] ρ).trace = ((1 - p) * ρ).trace`. -/
theorem trace_sub_trace_seqMeasureMatrix_singleton {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix n n ℂ} (hp : IsStarProjection p) (ρ : Matrix n n ℂ) :
    ρ.trace - (seqMeasureMatrix [p] ρ).trace = ((1 - p) * ρ).trace := by
  have hconj : pᴴ = p := hp.2
  have hidem : p * p = p := hp.1.eq
  have htr : (seqMeasureMatrix [p] ρ).trace = (p * ρ).trace := by
    rw [seqMeasureMatrix_singleton, Matrix.trace_mul_comm (p * ρ) pᴴ, ← Matrix.mul_assoc,
      hconj, hidem]
  rw [htr, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]

/-- Single-projection exact Born-rule identity: for any `⋆`-projection `p` and density matrix `ρ`,
`1 - RCLike.re (seqMeasureMatrix [p] ρ).trace = RCLike.re ((1 - p) * ρ).trace`. -/
theorem one_sub_re_trace_seqMeasureMatrix_singleton {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix n n ℂ} (hp : IsStarProjection p) {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    1 - RCLike.re (seqMeasureMatrix [p] ρ).trace = RCLike.re ((1 - p) * ρ).trace := by
  rw [← hρ.re_trace, ← map_sub, trace_sub_trace_seqMeasureMatrix_singleton hp ρ]

private lemma isStarProjection_pauliZ_zero :
    IsStarProjection (QuantumObservable.pauliZ 0) := by
  rw [isStarProjection_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    rw [QuantumObservable.pauliZ_zero]
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply]
  · ext i j
    rw [QuantumObservable.pauliZ_zero]
    fin_cases i <;> fin_cases j <;> simp [CStarMatrix.stdBasis_apply]

private lemma isStarProjection_pauliX_zero :
    IsStarProjection (QuantumObservable.pauliX 0) := by
  rw [isStarProjection_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.mul_apply, QuantumObservable.pauliX_zero_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.star_apply, QuantumObservable.pauliX_zero_apply]

private lemma pauliX_pauliZ_strict_lt :
    let pX := CStarMatrix.ofMatrix.symm (QuantumObservable.pauliX 0)
    let pZ := CStarMatrix.ofMatrix.symm (QuantumObservable.pauliZ 0)
    (([pX, pZ] : List (Matrix (Fin 2) (Fin 2) ℂ)).map
        (fun p ↦ RCLike.re ((1 - p) * pZ).trace)).sum <
      1 - RCLike.re (seqMeasureMatrix [pX, pZ] pZ).trace := by
  intro pX pZ
  have hpX_apply (i j : Fin 2) : pX i j = (1 / 2 : ℂ) :=
    QuantumObservable.pauliX_zero_apply i j
  have hpZ_apply (i j : Fin 2) : pZ i j = if 0 = i ∧ 0 = j then 1 else 0 := by
    change (QuantumObservable.pauliZ 0) i j = _
    rw [QuantumObservable.pauliZ_zero, CStarMatrix.stdBasis_apply]
  have hfailX : ((1 - pX) * pZ).trace = (1 / 2 : ℂ) := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      hpX_apply, hpZ_apply]
    norm_num
  have hfailZ : ((1 - pZ) * pZ).trace = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      hpZ_apply]
  have hseq : (seqMeasureMatrix [pX, pZ] pZ).trace = (1 / 4 : ℂ) := by
    simp only [seqMeasureMatrix_cons, seqMeasureMatrix_nil]
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      hpX_apply, hpZ_apply]
    norm_num
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hfailX, hfailZ, hseq]
  norm_num

/-- **Sharpness witness on `Fin 2` (failure of the classical union bound for noncommuting quantum
projections)**: on two-level qubit matrices `Matrix (Fin 2) (Fin 2) ℂ`, measuring the Hadamard
projection `|+⟩⟨+|` followed by the computational-basis projection `|0⟩⟨0|` on the initial pure
state `|0⟩⟨0|` yields individual failure-probability sum `1/2 + 0 = 1/2` strictly smaller than the
sequential failure probability `1 - 1/4 = 3/4`. -/
theorem not_classical_union_bound_pauliZ_pauliX :
    ∃ (P : List (Matrix (Fin 2) (Fin 2) ℂ)) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p ∈ P, IsStarProjection p) ∧ ρ.IsDensityMatrix ∧
        (P.map (fun p ↦ RCLike.re ((1 - p) * ρ).trace)).sum <
          1 - RCLike.re (seqMeasureMatrix P ρ).trace := by
  refine ⟨[CStarMatrix.ofMatrix.symm (QuantumObservable.pauliX 0),
      CStarMatrix.ofMatrix.symm (QuantumObservable.pauliZ 0)],
    CStarMatrix.ofMatrix.symm (QuantumObservable.pauliZ 0), ?_,
    CStarMatrix.isDensityMatrix_pure_stdBasis 0, pauliX_pauliZ_strict_lt⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact isStarProjection_ofMatrix_symm isStarProjection_pauliX_zero
  · exact isStarProjection_ofMatrix_symm isStarProjection_pauliZ_zero

/-- `CStarMatrix` counterpart of `not_classical_union_bound_pauliZ_pauliX`: the qubit projections
`[pauliX 0, pauliZ 0]` on initial state `pauliZ 0` strictly violate the classical constant-`1`
union bound. -/
theorem not_classical_union_bound_cstarMatrix :
    ∃ (P : List (CStarMatrix (Fin 2) (Fin 2) ℂ)) (ρ : CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ p ∈ P, IsStarProjection p) ∧ CStarMatrix.IsDensityMatrix ρ ∧
        (P.map (fun p ↦ RCLike.re (CStarMatrix.trace ((1 - p) * ρ)))).sum <
          1 - RCLike.re (CStarMatrix.trace (seqMeasureCStarMatrix P ρ)) := by
  refine ⟨[QuantumObservable.pauliX 0, QuantumObservable.pauliZ 0],
    QuantumObservable.pauliZ 0, ?_, CStarMatrix.isDensityMatrix_pure_stdBasis 0, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact isStarProjection_pauliX_zero
    · exact isStarProjection_pauliZ_zero
  · have hsub (p : CStarMatrix (Fin 2) (Fin 2) ℂ) :
        CStarMatrix.ofMatrix.symm (1 - p) = 1 - CStarMatrix.ofMatrix.symm p := rfl
    simpa only [CStarMatrix.trace_def, ofMatrix_symm_seqMeasureCStarMatrix, List.map_cons,
      List.map_nil, CStarMatrix.ofMatrix_symm_mul, hsub] using pauliX_pauliZ_strict_lt

end BaseCasesAndSharpness

end QuantumInformation
