/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import PaperLib.RingTheory.ReesAlgebra.JacobianDual

/-!
# Kodiyalam–Lam–Swan Radical Theorem for Alternating Matrices

Over an arbitrary commutative ring `R` (with no assumption on `2` being invertible or regular),
this module develops the characteristic-free theory of principal determinantal ideals, principal
Pfaffian ideals, minor monotonicity, congruence Schur-complement reduction over fields, and the
Kodiyalam–Lam–Swan (KLS) radical equalities for alternating matrices (`Matrix.IsAlternating`):

1. **Principal minors and principal Pfaffian ideals**:
   `Matrix.principalMinors`, `Matrix.principalDeterminantalIdeal`, `Matrix.principalPfaffians`,
   `Matrix.principalPfaffianIdeal`, and Cayley's equality
   `(A.principalDeterminantalIdeal (2 * l)).radical = (A.principalPfaffianIdeal l).radical`
   for every alternating matrix `A`.
2. **Minor monotonicity and matrix operations**:
   `Matrix.determinantalIdeal_succ_le` (`A.determinantalIdeal (t + 1) ≤ A.determinantalIdeal t`
   via row-`0` Laplace expansion), transpose/reindexing invariance, and left/right multiplication
   containment `(X * A).determinantalIdeal t ≤ A.determinantalIdeal t`.
3. **Congruence Schur-complement reduction over a field**:
   if `A : Matrix (Fin m) (Fin m) K` is alternating over a field `K` and `A i₀ j₀ ≠ 0` with
   `i₀ < j₀`, then `A` is congruent via a matrix `P` with `P.det = 1` to
   `[[0, A i₀ j₀], [-A i₀ j₀, 0]] ⊕ A_tilde`, where `A_tilde` is `(m - 2) × (m - 2)` alternating,
   principal minors containing `{i₀, j₀}` scale by `(A i₀ j₀) ^ 2`, and any nonzero
   `(2 * l - 1)`-minor of `A` (`2 ≤ l`) yields a nonzero `(2 * l - 3)`-minor of `A_tilde`.
4. **Field minor-to-principal-minor theorem and KLS radical equalities**:
   over any field `K`, an alternating matrix with a nonzero `(2 * l - 1)`-minor (`1 ≤ l`) has a
   nonzero principal `(2 * l)`-minor and principal `(2 * l)`-Pfaffian. Dualizing via prime ideals
   and `FractionRing (R ⧸ P)` proves over every commutative ring `R` that
   - `(A.determinantalIdeal (2 * l)).radical = (A.principalDeterminantalIdeal (2 * l)).radical`,
   - `(A.determinantalIdeal (2 * l)).radical = (A.principalPfaffianIdeal l).radical`, and
   - `(A.determinantalIdeal (2 * l)).radical = (A.determinantalIdeal (2 * l - 1)).radical`
     (for `1 ≤ l`).
5. **Domain-authentic and characteristic-`2` witnesses**:
   `[Nontrivial]` witnesses over arbitrary commutative rings and explicit characteristic-`2`
   witnesses over `ZMod 2` demonstrating both non-vacuity and sharpness of `Matrix.IsAlternating`.

## Main declarations

* `Matrix.principalMinors`, `Matrix.principalMinors_def`, `Matrix.mem_principalMinors_iff`,
  `Matrix.det_submatrix_mem_principalMinors`, `Matrix.principalMinors_subset_tMinors`,
  `Matrix.principalDeterminantalIdeal`, `Matrix.principalDeterminantalIdeal_def`,
  `Matrix.det_submatrix_mem_principalDeterminantalIdeal`,
  `Matrix.principalDeterminantalIdeal_le_iff`, `Matrix.principalDeterminantalIdeal_zero`,
  `Matrix.principalDeterminantalIdeal_le_determinantalIdeal`.
* `Matrix.principalPfaffians`, `Matrix.principalPfaffians_def`,
  `Matrix.mem_principalPfaffians_iff`, `Matrix.principalSubPfaffian_mem_principalPfaffians`,
  `Matrix.principalPfaffianIdeal`, `Matrix.principalPfaffianIdeal_def`,
  `Matrix.principalSubPfaffian_mem_principalPfaffianIdeal`,
  `Matrix.principalPfaffianIdeal_le_iff`, `Matrix.principalPfaffianIdeal_zero`,
  `Matrix.principalDeterminantalIdeal_two_mul_radical_eq_pfaffian`.
* `Matrix.determinantalIdeal_succ_le`, `Matrix.determinantalIdeal_antitone`,
  `Matrix.determinantalIdeal_transpose`, `Matrix.determinantalIdeal_reindex`,
  `Matrix.determinantalIdeal_mul_left_le`, `Matrix.determinantalIdeal_mul_right_le`.
* `Matrix.erasePairOrderEmb`, `Matrix.exists_congr_schurComplement_of_isAlternating`,
  `Matrix.exists_principalMinor_two_mul_ne_zero_of_isAlternating`,
  `Matrix.exists_principalPfaffian_ne_zero_of_isAlternating`.
* `Matrix.determinantalIdeal_two_mul_radical_eq_principal`,
  `Matrix.determinantalIdeal_two_mul_radical_eq_pfaffian`,
  `Matrix.determinantalIdeal_two_mul_radical_eq_sub_one`.
* `Matrix.exists_isAlternating_radical_witness`,
  `Matrix.exists_zmod_two_isAlternating_radical_witness`,
  `Matrix.exists_zmod_two_not_isAlternating_radical_ne`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Principal Minors, Principal Determinantal Ideals, and Principal Pfaffian Ideals -/

section PrincipalIdeals

variable {R m : Type*} [CommRing R]

/-- The set of all principal `t × t` minors `det (A.submatrix r r)` of a square matrix
`A : Matrix m m R`, indexed by embeddings `r : Fin t ↪ m`. -/
def principalMinors (A : Matrix m m R) (t : ℕ) : Set R :=
  {d | ∃ r : Fin t ↪ m, (A.submatrix r r).det = d}

/-- Definitional unfolding of `Matrix.principalMinors`. -/
theorem principalMinors_def (A : Matrix m m R) (t : ℕ) :
    A.principalMinors t = {d | ∃ r : Fin t ↪ m, (A.submatrix r r).det = d} := rfl

/-- Membership characterization for `Matrix.principalMinors`. -/
theorem mem_principalMinors_iff (A : Matrix m m R) (t : ℕ) (d : R) :
    d ∈ A.principalMinors t ↔ ∃ r : Fin t ↪ m, (A.submatrix r r).det = d :=
  Iff.rfl

/-- Every principal minor `det (A.submatrix r r)` belongs to `A.principalMinors t`. -/
@[simp]
theorem det_submatrix_mem_principalMinors (A : Matrix m m R) {t : ℕ} (r : Fin t ↪ m) :
    (A.submatrix r r).det ∈ A.principalMinors t :=
  ⟨r, rfl⟩

/-- Every principal `t × t` minor of `A` is a `t × t` minor of `A`. -/
theorem principalMinors_subset_tMinors (A : Matrix m m R) (t : ℕ) :
    A.principalMinors t ⊆ A.tMinors t := by
  rintro d ⟨r, rfl⟩
  exact ⟨r, r, rfl⟩

/-- The `t`-th principal determinantal ideal of `A`, generated by all principal `t × t` minors
`A.principalMinors t`. -/
def principalDeterminantalIdeal (A : Matrix m m R) (t : ℕ) : Ideal R :=
  Ideal.span (A.principalMinors t)

/-- Definitional unfolding of `Matrix.principalDeterminantalIdeal`. -/
theorem principalDeterminantalIdeal_def (A : Matrix m m R) (t : ℕ) :
    A.principalDeterminantalIdeal t = Ideal.span (A.principalMinors t) := rfl

/-- Every principal minor `det (A.submatrix r r)` belongs to `A.principalDeterminantalIdeal t`. -/
theorem det_submatrix_mem_principalDeterminantalIdeal (A : Matrix m m R) {t : ℕ} (r : Fin t ↪ m) :
    (A.submatrix r r).det ∈ A.principalDeterminantalIdeal t :=
  Ideal.subset_span (det_submatrix_mem_principalMinors A r)

/-- Ideal containment characterization for `Matrix.principalDeterminantalIdeal`. -/
theorem principalDeterminantalIdeal_le_iff (A : Matrix m m R) (t : ℕ) {I : Ideal R} :
    A.principalDeterminantalIdeal t ≤ I ↔ ∀ r : Fin t ↪ m, (A.submatrix r r).det ∈ I := by
  rw [principalDeterminantalIdeal_def, Ideal.span_le]
  exact ⟨fun h r ↦ h ⟨r, rfl⟩, fun h _ ⟨r, hd⟩ ↦ hd ▸ h r⟩

/-- The `0`-th principal determinantal ideal is the unit ideal `⊤`. -/
@[simp]
theorem principalDeterminantalIdeal_zero (A : Matrix m m R) :
    A.principalDeterminantalIdeal 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa only [Matrix.det_isEmpty] using det_submatrix_mem_principalDeterminantalIdeal A
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩

/-- The principal determinantal ideal `A.principalDeterminantalIdeal t` is contained in the full
determinantal ideal `A.determinantalIdeal t`. -/
theorem principalDeterminantalIdeal_le_determinantalIdeal (A : Matrix m m R) (t : ℕ) :
    A.principalDeterminantalIdeal t ≤ A.determinantalIdeal t :=
  Ideal.span_mono (principalMinors_subset_tMinors A t)

end PrincipalIdeals

section PrincipalPfaffianIdeals

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The set of all principal `(2 * l) × (2 * l)` sub-Pfaffians `A.principalSubPfaffian S` of an
`m × m` matrix `A`, indexed by even-cardinality subsets `S : Matrix.EvenFinset m` of cardinality
`2 * l`. -/
noncomputable def principalPfaffians (A : Matrix (Fin m) (Fin m) R) (l : ℕ) : Set R :=
  {d | ∃ S : Matrix.EvenFinset m, S.1.card = 2 * l ∧ A.principalSubPfaffian S = d}

/-- Definitional unfolding of `Matrix.principalPfaffians`. -/
theorem principalPfaffians_def (A : Matrix (Fin m) (Fin m) R) (l : ℕ) :
    A.principalPfaffians l =
      {d | ∃ S : Matrix.EvenFinset m, S.1.card = 2 * l ∧ A.principalSubPfaffian S = d} := rfl

/-- Membership characterization for `Matrix.principalPfaffians`. -/
theorem mem_principalPfaffians_iff (A : Matrix (Fin m) (Fin m) R) (l : ℕ) (d : R) :
    d ∈ A.principalPfaffians l ↔
      ∃ S : Matrix.EvenFinset m, S.1.card = 2 * l ∧ A.principalSubPfaffian S = d :=
  Iff.rfl

/-- Every principal sub-Pfaffian on a subset of cardinality `2 * l` belongs to
`A.principalPfaffians l`. -/
@[simp]
theorem principalSubPfaffian_mem_principalPfaffians (A : Matrix (Fin m) (Fin m) R) {l : ℕ}
    (S : Matrix.EvenFinset m) (hS : S.1.card = 2 * l) :
    A.principalSubPfaffian S ∈ A.principalPfaffians l :=
  ⟨S, hS, rfl⟩

/-- The `l`-th principal Pfaffian ideal of an `m × m` matrix `A`, generated by all principal
`(2 * l) × (2 * l)` sub-Pfaffians `A.principalPfaffians l`. -/
noncomputable def principalPfaffianIdeal (A : Matrix (Fin m) (Fin m) R) (l : ℕ) : Ideal R :=
  Ideal.span (A.principalPfaffians l)

/-- Definitional unfolding of `Matrix.principalPfaffianIdeal`. -/
theorem principalPfaffianIdeal_def (A : Matrix (Fin m) (Fin m) R) (l : ℕ) :
    A.principalPfaffianIdeal l = Ideal.span (A.principalPfaffians l) := rfl

/-- Every principal sub-Pfaffian on a subset of cardinality `2 * l` belongs to
`A.principalPfaffianIdeal l`. -/
theorem principalSubPfaffian_mem_principalPfaffianIdeal (A : Matrix (Fin m) (Fin m) R) {l : ℕ}
    (S : Matrix.EvenFinset m) (hS : S.1.card = 2 * l) :
    A.principalSubPfaffian S ∈ A.principalPfaffianIdeal l :=
  Ideal.subset_span (principalSubPfaffian_mem_principalPfaffians A S hS)

/-- Ideal containment characterization for `Matrix.principalPfaffianIdeal`. -/
theorem principalPfaffianIdeal_le_iff (A : Matrix (Fin m) (Fin m) R) (l : ℕ) {I : Ideal R} :
    A.principalPfaffianIdeal l ≤ I ↔
      ∀ S : Matrix.EvenFinset m, S.1.card = 2 * l → A.principalSubPfaffian S ∈ I := by
  rw [principalPfaffianIdeal_def, Ideal.span_le]
  exact ⟨fun h S hS ↦ h ⟨S, hS, rfl⟩, fun h _ ⟨S, hS, hd⟩ ↦ hd ▸ h S hS⟩

/-- The `0`-th principal Pfaffian ideal is the unit ideal `⊤`. -/
@[simp]
theorem principalPfaffianIdeal_zero (A : Matrix (Fin m) (Fin m) R) :
    A.principalPfaffianIdeal 0 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← principalSubPfaffian_empty A]
  exact principalSubPfaffian_mem_principalPfaffianIdeal A EvenFinset.empty rfl

/-- Two principal submatrices indexed by embeddings with the same range have equal determinants. -/
theorem det_submatrix_eq_of_range_eq {α β : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix β β R) {f g : α ↪ β} (hr : Set.range f = Set.range g) :
    (A.submatrix f f).det = (A.submatrix g g).det := by
  let ef : α ≃ Set.range f := Equiv.ofInjective f f.injective
  let eg : α ≃ Set.range g := Equiv.ofInjective g g.injective
  let ec : Set.range g ≃ Set.range f :=
    { toFun := fun x ↦ ⟨x.1, hr.symm ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hr ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : α ≃ α := eg.trans (ec.trans ef.symm)
  have hcomp : f ∘ σ = g := by
    ext x
    have h1 : ef (σ x) = ⟨g x, hr.symm ▸ Set.mem_range_self x⟩ := by
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact Subtype.ext (by simp [ec, eg])
    simpa [ef] using congrArg Subtype.val h1
  rw [← hcomp]
  exact (det_submatrix_equiv_self σ (A.submatrix f f)).symm

/-- Cayley's identity for a principal sub-Pfaffian of an alternating matrix: the square of
`A.principalSubPfaffian S` equals the determinant of the corresponding principal submatrix. -/
theorem principalSubPfaffian_sq_eq_det {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating)
    {l : ℕ} (S : Matrix.EvenFinset m) (hS : S.1.card = 2 * l) :
    A.principalSubPfaffian S ^ 2 =
      (A.submatrix (S.1.orderEmbOfFin hS) (S.1.orderEmbOfFin hS)).det := by
  let emb := S.1.orderEmbOfFin hS
  rw [principalSubPfaffian_eq_of_strictMono A S emb.strictMono
    (fun k ↦ Finset.orderEmbOfFin_mem S.1 hS k) hS]
  have hsub := hA.submatrix emb
  exact pfaffian_sq_eq_det hsub.transpose_eq_neg hsub.diag_eq_zero

/-- For any alternating matrix `A`, the principal `(2 * l) × (2 * l)` minors are precisely the
squares of the principal `(2 * l) × (2 * l)` sub-Pfaffians. -/
theorem mem_principalMinors_two_mul_iff {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating)
    (l : ℕ) (d : R) :
    d ∈ A.principalMinors (2 * l) ↔ ∃ p ∈ A.principalPfaffians l, p ^ 2 = d := by
  classical
  constructor
  · rintro ⟨r, rfl⟩
    let S : Matrix.EvenFinset m := ⟨Finset.univ.map r, by simp⟩
    have hS : S.1.card = 2 * l := by simp [S]
    refine ⟨A.principalSubPfaffian S, principalSubPfaffian_mem_principalPfaffians A S hS, ?_⟩
    rw [principalSubPfaffian_sq_eq_det hA S hS]
    refine det_submatrix_eq_of_range_eq A (f := (S.1.orderEmbOfFin hS).toEmbedding) (g := r) ?_
    rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
    simp [S]
  · rintro ⟨p, ⟨S, hS, rfl⟩, rfl⟩
    refine ⟨(S.1.orderEmbOfFin hS).toEmbedding, ?_⟩
    exact (principalSubPfaffian_sq_eq_det hA S hS).symm

/-- For every alternating matrix `A` and `l : ℕ`, `A.principalDeterminantalIdeal (2 * l)` is
contained in `A.principalPfaffianIdeal l`. -/
theorem principalDeterminantalIdeal_two_mul_le_principalPfaffianIdeal
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating) (l : ℕ) :
    A.principalDeterminantalIdeal (2 * l) ≤ A.principalPfaffianIdeal l := by
  rw [principalDeterminantalIdeal_def, Ideal.span_le]
  intro d hd
  obtain ⟨p, hp, rfl⟩ := (mem_principalMinors_two_mul_iff hA l d).mp hd
  rw [sq]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span hp)

/-- For every alternating matrix `A` and `l : ℕ`, `A.principalPfaffianIdeal l` is contained in the
radical of `A.principalDeterminantalIdeal (2 * l)`. -/
theorem principalPfaffianIdeal_le_radical_principalDeterminantalIdeal
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating) (l : ℕ) :
    A.principalPfaffianIdeal l ≤ (A.principalDeterminantalIdeal (2 * l)).radical := by
  rw [principalPfaffianIdeal_le_iff]
  intro S hS
  refine ⟨2, ?_⟩
  rw [principalSubPfaffian_sq_eq_det hA S hS]
  exact det_submatrix_mem_principalDeterminantalIdeal A (S.1.orderEmbOfFin hS).toEmbedding

/-- Over every commutative ring `R`, for every alternating matrix `A : Matrix (Fin m) (Fin m) R`
and every `l : ℕ`, the principal `(2 * l)`-determinantal ideal and the `l`-th principal Pfaffian
ideal have the same radical. -/
theorem principalDeterminantalIdeal_two_mul_radical_eq_pfaffian
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating) (l : ℕ) :
    (A.principalDeterminantalIdeal (2 * l)).radical = (A.principalPfaffianIdeal l).radical := by
  apply le_antisymm
  · exact Ideal.radical_mono (principalDeterminantalIdeal_two_mul_le_principalPfaffianIdeal hA l)
  · exact Ideal.radical_le_radical_iff.mpr
      (principalPfaffianIdeal_le_radical_principalDeterminantalIdeal hA l)

end PrincipalPfaffianIdeals

/-! ### 2. Minor Monotonicity and Matrix Transformations on Determinantal Ideals -/

section MinorMonotonicity

variable {R m n : Type*} [CommRing R]

/-- **Minor monotonicity**: every `(t + 1) × (t + 1)` minor of `A` lies in the `t`-th
determinantal ideal `A.determinantalIdeal t` via row-`0` Laplace expansion. -/
theorem determinantalIdeal_succ_le (A : Matrix m n R) (t : ℕ) :
    A.determinantalIdeal (t + 1) ≤ A.determinantalIdeal t := by
  rw [determinantalIdeal_le_iff]
  intro r c
  rw [Matrix.det_succ_row_zero]
  refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
  let r' : Fin t ↪ m := ⟨r ∘ Fin.succ, r.injective.comp (Fin.succ_injective t)⟩
  let c' : Fin t ↪ n := ⟨c ∘ j.succAbove, c.injective.comp (Fin.succAbove_right_injective)⟩
  exact det_submatrix_mem_determinantalIdeal A r' c'

/-- `A.determinantalIdeal` is antitone in the minor size `t`. -/
theorem determinantalIdeal_antitone (A : Matrix m n R) :
    Antitone A.determinantalIdeal :=
  antitone_nat_of_succ_le (determinantalIdeal_succ_le A)

/-- Transposing a matrix preserves its `t`-th determinantal ideal. -/
@[simp]
theorem determinantalIdeal_transpose (A : Matrix m n R) (t : ℕ) :
    Aᵀ.determinantalIdeal t = A.determinantalIdeal t := by
  apply le_antisymm <;> rw [determinantalIdeal_le_iff] <;> intro r c
  · have htr : (Aᵀ.submatrix r c).det = (A.submatrix c r).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [htr]
    exact det_submatrix_mem_determinantalIdeal A c r
  · have htr : (A.submatrix r c).det = (Aᵀ.submatrix c r).det := by
      rw [← Matrix.det_transpose]; rfl
    rw [htr]
    exact det_submatrix_mem_determinantalIdeal Aᵀ c r

/-- Reindexing rows and columns along equivalences via `Matrix.submatrix` preserves
`Matrix.determinantalIdeal`. -/
@[simp]
theorem determinantalIdeal_submatrix_equiv {m' n' : Type*} (e₁ : m' ≃ m) (e₂ : n' ≃ n)
    (A : Matrix m n R) (t : ℕ) :
    (A.submatrix e₁ e₂).determinantalIdeal t = A.determinantalIdeal t := by
  apply le_antisymm <;> rw [determinantalIdeal_le_iff] <;> intro r c
  · exact det_submatrix_mem_determinantalIdeal A (r.trans e₁.toEmbedding)
      (c.trans e₂.toEmbedding)
  · have h : A.submatrix r c =
        (A.submatrix e₁ e₂).submatrix (r.trans e₁.symm.toEmbedding)
          (c.trans e₂.symm.toEmbedding) := by
      ext i j; simp
    rw [h]
    exact det_submatrix_mem_determinantalIdeal (A.submatrix e₁ e₂) _ _

/-- Reindexing rows and columns along equivalences preserves `Matrix.determinantalIdeal`. -/
theorem determinantalIdeal_reindex {m' n' : Type*} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (A : Matrix m n R) (t : ℕ) :
    (A.reindex e₁ e₂).determinantalIdeal t = A.determinantalIdeal t :=
  determinantalIdeal_submatrix_equiv e₁.symm e₂.symm A t

/-- Left multiplication by any matrix `X` keeps the `t`-th determinantal ideal inside
`A.determinantalIdeal t`. -/
theorem determinantalIdeal_mul_left_le {k : Type*} [Fintype k] (X : Matrix m k R)
    (A : Matrix k n R) (t : ℕ) :
    (X * A).determinantalIdeal t ≤ A.determinantalIdeal t := by
  classical
  rw [determinantalIdeal_le_iff]
  intro r c
  have hfun : (X * A).submatrix r c =
      fun i ↦ ∑ l : k, X (r i) l • (fun j ↦ A l (c j)) := by
    ext i j; simp [Matrix.mul_apply, Finset.sum_apply]
  change (Matrix.detRowAlternating (R := R) (n := Fin t)).toMultilinearMap
      ((X * A).submatrix r c) ∈ A.determinantalIdeal t
  rw [hfun, MultilinearMap.map_sum_finset]
  refine Ideal.sum_mem _ fun f _ ↦ ?_
  simp only [MultilinearMap.map_smul_univ]
  refine Ideal.mul_mem_left _ _ ?_
  change (A.submatrix f c).det ∈ A.determinantalIdeal t
  by_cases hfinj : Function.Injective f
  · exact det_submatrix_mem_determinantalIdeal A ⟨f, hfinj⟩ c
  · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hfinj
    rw [Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])]
    exact Ideal.zero_mem _

/-- Right multiplication by any matrix `Y` keeps the `t`-th determinantal ideal inside
`A.determinantalIdeal t`. -/
theorem determinantalIdeal_mul_right_le {k : Type*} [Fintype k] (A : Matrix m k R)
    (Y : Matrix k n R) (t : ℕ) :
    (A * Y).determinantalIdeal t ≤ A.determinantalIdeal t := by
  rw [← determinantalIdeal_transpose, Matrix.transpose_mul]
  calc (Yᵀ * Aᵀ).determinantalIdeal t
      ≤ Aᵀ.determinantalIdeal t := determinantalIdeal_mul_left_le Yᵀ Aᵀ t
    _ = A.determinantalIdeal t := determinantalIdeal_transpose A t

omit m n in
private lemma exists_tMinor_ne_zero_of_determinantalIdeal_le {m₁ n₁ m₂ n₂ : Type*}
    {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R} {t₁ t₂ : ℕ}
    (hle : A.determinantalIdeal t₁ ≤ B.determinantalIdeal t₂)
    (hA : ∃ d ∈ A.tMinors t₁, d ≠ 0) : ∃ d' ∈ B.tMinors t₂, d' ≠ 0 := by
  rcases hA with ⟨d, ⟨r, c, rfl⟩, hd0⟩
  by_contra hall
  push Not at hall
  have hbot : B.determinantalIdeal t₂ = ⊥ := by
    rw [eq_bot_iff, determinantalIdeal_le_iff]
    exact fun r' c' ↦ Ideal.mem_bot.mpr (hall _ (det_submatrix_mem_tMinors B r' c'))
  rw [hbot, le_bot_iff, eq_bot_iff, determinantalIdeal_le_iff] at hle
  exact hd0 (hle r c)

private def sumRightOr {α β : Type*} (b₀ : β) : α ⊕ β → β
  | .inl _ => b₀
  | .inr b => b

private lemma filter_isLeft_disjoint_isRight {α β : Type*} {t : ℕ} (f : Fin t → α ⊕ β) :
    Disjoint (Finset.univ.filter fun i ↦ (f i).isLeft)
      (Finset.univ.filter fun i ↦ (f i).isRight) :=
  Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by cases h : f i <;> simp_all

private lemma filter_isLeft_union_isRight {α β : Type*} {t : ℕ} (f : Fin t → α ⊕ β) :
    (Finset.univ.filter fun i ↦ (f i).isLeft) ∪
      (Finset.univ.filter fun i ↦ (f i).isRight) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  cases f i <;> simp

private noncomputable def splitFinEquiv {t : ℕ} {S₁ S₂ : Finset (Fin t)}
    (hd : Disjoint S₁ S₂) (hu : S₁ ∪ S₂ = Finset.univ) :
    Fin S₁.card ⊕ Fin S₂.card ≃ Fin t :=
  let e₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
  let e₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
  { toFun := Sum.elim (fun k ↦ (e₁ k).1) (fun k ↦ (e₂ k).1)
    invFun := fun i ↦ if hi : i ∈ S₁ then Sum.inl (e₁.symm ⟨i, hi⟩)
      else Sum.inr (e₂.symm ⟨i, (Finset.mem_union.mp (hu ▸ Finset.mem_univ i)).resolve_left hi⟩)
    left_inv := fun x ↦ by
      rcases x with k | k
      · simp [(e₁ k).2]
      · have hk : (e₂ k).1 ∉ S₁ := Finset.disjoint_right.mp hd (e₂ k).2
        dsimp; split_ifs; simp_all
    right_inv := fun i ↦ by by_cases hi : i ∈ S₁ <;> simp [hi] }

private lemma splitFinEquiv_inl_mem {t : ℕ} {S₁ S₂ : Finset (Fin t)}
    (hd : Disjoint S₁ S₂) (hu : S₁ ∪ S₂ = Finset.univ) (k : Fin S₁.card) :
    splitFinEquiv hd hu (Sum.inl k) ∈ S₁ :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm k).2

private lemma splitFinEquiv_inr_mem {t : ℕ} {S₁ S₂ : Finset (Fin t)}
    (hd : Disjoint S₁ S₂) (hu : S₁ ∪ S₂ = Finset.univ) (k : Fin S₂.card) :
    splitFinEquiv hd hu (Sum.inr k) ∈ S₂ :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm k).2

private lemma card_filter_isLeft_le_two {n₂ : Type*} {t : ℕ} (r : Fin t ↪ Fin 2 ⊕ n₂) :
    (Finset.univ.filter fun i : Fin t ↦ (r i).isLeft).card ≤ 2 := by
  let S := Finset.univ.filter fun i : Fin t ↦ (r i).isLeft
  have hinj : Set.InjOn (fun i ↦ Option.getD (r i).getLeft? 0) (S : Set (Fin t)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    cases hrx : r x with
    | inr _ => simp [hrx] at hx'
    | inl ax =>
      cases hry : r y with
      | inr _ => simp [hry] at hy'
      | inl ay =>
        have ha : ax = ay := by simpa [hrx, hry] using hxy
        exact r.injective (hrx.trans (ha ▸ hry.symm))
  calc S.card
      = (S.image fun i ↦ Option.getD (r i).getLeft? 0).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 2)).card := Finset.card_le_univ _
    _ = 2 := Fintype.card_fin 2

omit m n in
private lemma card_filter_isLeft_eq_of_det_fromBlocks_ne_zero {n₁ n₂ : Type*} {t : ℕ}
    (A₁ : Matrix n₁ n₁ R) (A₂ : Matrix n₂ n₂ R) (r c : Fin t ↪ n₁ ⊕ n₂)
    (hd0 : ((fromBlocks A₁ 0 0 A₂).submatrix r c).det ≠ 0) :
    (Finset.univ.filter fun i : Fin t ↦ (r i).isLeft).card =
      (Finset.univ.filter fun j : Fin t ↦ (c j).isLeft).card := by
  classical
  by_contra hne
  apply hd0
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hex : ∃ j : Fin t, (r (σ j)).isLeft ≠ (c j).isLeft := by
    by_contra hall
    push Not at hall
    apply hne
    refine (Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ σ.injective h) (fun i hi ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hall j).symm ▸ hj
    · refine ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [← hall (σ.symm i), σ.apply_symm_apply]; exact hi
  obtain ⟨j, hj⟩ := hex
  have hzero : (fromBlocks A₁ 0 0 A₂) (r (σ j)) (c j) = 0 := by
    cases h1 : r (σ j) <;> cases h2 : c j <;> simp_all
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, mul_zero]

/-- If a `t × t` minor (`2 ≤ t`) of `fromBlocks A₁ 0 0 A₂` with `A₁ : Matrix (Fin 2) (Fin 2) R` is
nonzero, then `A₂` has a nonzero `(t - 2) × (t - 2)` minor. -/
theorem exists_tMinor_of_fromBlocks_zero_fin_two {n₂ : Type*}
    (A₁ : Matrix (Fin 2) (Fin 2) R) (A₂ : Matrix n₂ n₂ R) {t : ℕ} (ht : 2 ≤ t)
    {d : R} (hd : d ∈ (fromBlocks A₁ 0 0 A₂).tMinors t) (hd0 : d ≠ 0) :
    ∃ d' ∈ A₂.tMinors (t - 2), d' ≠ 0 := by
  classical
  let M := fromBlocks A₁ 0 0 A₂
  rcases hd with ⟨r, c, rfl⟩
  let R₁ := Finset.univ.filter fun i : Fin t ↦ (r i).isLeft
  let R₂ := Finset.univ.filter fun i : Fin t ↦ (r i).isRight
  let C₁ := Finset.univ.filter fun j : Fin t ↦ (c j).isLeft
  let C₂ := Finset.univ.filter fun j : Fin t ↦ (c j).isRight
  have hdisjR : Disjoint R₁ R₂ := filter_isLeft_disjoint_isRight r
  have hunionR : R₁ ∪ R₂ = Finset.univ := filter_isLeft_union_isRight r
  have hdisjC : Disjoint C₁ C₂ := filter_isLeft_disjoint_isRight c
  have hunionC : C₁ ∪ C₂ = Finset.univ := filter_isLeft_union_isRight c
  have hsumR : R₁.card + R₂.card = t := by
    rw [← Finset.card_union_of_disjoint hdisjR, hunionR, Finset.card_univ, Fintype.card_fin]
  have hsumC : C₁.card + C₂.card = t := by
    rw [← Finset.card_union_of_disjoint hdisjC, hunionC, Finset.card_univ, Fintype.card_fin]
  have hR₁_le : R₁.card ≤ 2 := card_filter_isLeft_le_two r
  have hRC_eq : R₁.card = C₁.card := card_filter_isLeft_eq_of_det_fromBlocks_ne_zero A₁ A₂ r c hd0
  have hR₂_eq : R₂.card = C₂.card := by omega
  let eR : Fin R₁.card ⊕ Fin R₂.card ≃ Fin t := splitFinEquiv hdisjR hunionR
  let eC : Fin R₁.card ⊕ Fin R₂.card ≃ Fin t :=
    (Equiv.sumCongr (finCongr hRC_eq) (finCongr hR₂_eq)).trans (splitFinEquiv hdisjC hunionC)
  have hsub_eq : (M.submatrix r c).submatrix eR eC =
      fromBlocks
        (Matrix.of fun i j ↦ M (r (eR (Sum.inl i))) (c (eC (Sum.inl j)))) 0 0
        (Matrix.of fun i j ↦ M (r (eR (Sum.inr i))) (c (eC (Sum.inr j)))) := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · rfl
    · have hi : (r (eR (Sum.inl i))).isLeft :=
        (Finset.mem_filter.mp (splitFinEquiv_inl_mem hdisjR hunionR i)).2
      have hj : (c (eC (Sum.inr j))).isRight :=
        (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjC hunionC (finCongr hR₂_eq j))).2
      change M (r (eR (Sum.inl i))) (c (eC (Sum.inr j))) = 0
      cases h1 : r (eR (Sum.inl i)) <;> cases h2 : c (eC (Sum.inr j)) <;> simp_all [M]
    · have hi : (r (eR (Sum.inr i))).isRight :=
        (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjR hunionR i)).2
      have hj : (c (eC (Sum.inl j))).isLeft :=
        (Finset.mem_filter.mp (splitFinEquiv_inl_mem hdisjC hunionC (finCongr hRC_eq j))).2
      change M (r (eR (Sum.inr i))) (c (eC (Sum.inl j))) = 0
      cases h1 : r (eR (Sum.inr i)) <;> cases h2 : c (eC (Sum.inl j)) <;> simp_all [M]
    · rfl
  by_cases hR2 : R₂.Nonempty
  · obtain ⟨i₀_R2, hi₀_R2⟩ := hR2
    have hn₂ : Nonempty n₂ := by
      have hi' : (r i₀_R2).isRight := (Finset.mem_filter.mp hi₀_R2).2
      cases hri : r i₀_R2 with | inl _ => simp [hri] at hi' | inr v => exact ⟨v⟩
    let b₀ : n₂ := Classical.choice hn₂
    let r₂ : Fin R₂.card ↪ n₂ :=
      ⟨fun i ↦ sumRightOr b₀ (r (eR (Sum.inr i))), fun a b hab ↦ by
        have ha : (r (eR (Sum.inr a))).isRight :=
          (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjR hunionR a)).2
        have hb : (r (eR (Sum.inr b))).isRight :=
          (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjR hunionR b)).2
        cases h1 : r (eR (Sum.inr a)) with
        | inl _ => simp [h1] at ha
        | inr va =>
          cases h2 : r (eR (Sum.inr b)) with
          | inl _ => simp [h2] at hb
          | inr vb =>
            have hv : va = vb := by simpa [sumRightOr, h1, h2] using hab
            exact Sum.inr.inj (eR.injective (r.injective (h1.trans (hv ▸ h2.symm))))⟩
    let c₂ : Fin R₂.card ↪ n₂ :=
      ⟨fun j ↦ sumRightOr b₀ (c (eC (Sum.inr j))), fun a b hab ↦ by
        have ha : (c (eC (Sum.inr a))).isRight :=
          (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjC hunionC (finCongr hR₂_eq a))).2
        have hb : (c (eC (Sum.inr b))).isRight :=
          (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjC hunionC (finCongr hR₂_eq b))).2
        cases h1 : c (eC (Sum.inr a)) with
        | inl _ => simp [h1] at ha
        | inr va =>
          cases h2 : c (eC (Sum.inr b)) with
          | inl _ => simp [h2] at hb
          | inr vb =>
            have hv : va = vb := by simpa [sumRightOr, h1, h2] using hab
            exact Sum.inr.inj (eC.injective (c.injective (h1.trans (hv ▸ h2.symm))))⟩
    have hB₂_eq : (Matrix.of fun i j ↦ M (r (eR (Sum.inr i))) (c (eC (Sum.inr j)))) =
        A₂.submatrix r₂ c₂ := by
      ext i j
      have hi : (r (eR (Sum.inr i))).isRight :=
        (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjR hunionR i)).2
      have hj : (c (eC (Sum.inr j))).isRight :=
        (Finset.mem_filter.mp (splitFinEquiv_inr_mem hdisjC hunionC (finCongr hR₂_eq j))).2
      cases h1 : r (eR (Sum.inr i)) <;> cases h2 : c (eC (Sum.inr j)) <;>
        simp_all [M, r₂, c₂, sumRightOr]
    let σ : Equiv.Perm (Fin t) := eC.symm.trans eR
    have hdet_perm : ((M.submatrix r c).submatrix eR eC).det =
        (Equiv.Perm.sign σ : ℤ) * (M.submatrix r c).det := by
      have h1 : (M.submatrix r c).submatrix eR eC =
          ((M.submatrix r c).submatrix σ id).submatrix eC eC := by ext i j; simp [σ]
      rw [h1, det_submatrix_equiv_self eC ((M.submatrix r c).submatrix σ id)]
      simpa using Matrix.det_permute σ (M.submatrix r c)
    rw [hsub_eq, det_fromBlocks_zero₂₁, hB₂_eq] at hdet_perm
    have hA₂_ne : (A₂.submatrix r₂ c₂).det ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hdet_perm
      have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
        have hz : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
          rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
        rw [← Int.cast_mul, hz, Int.cast_one]
      apply hd0
      calc (M.submatrix r c).det
          = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) *
              (M.submatrix r c).det := by rw [hsign_sq, one_mul]
        _ = ((Equiv.Perm.sign σ : ℤ) : R) *
              (((Equiv.Perm.sign σ : ℤ) : R) * (M.submatrix r c).det) := mul_assoc _ _ _
        _ = 0 := by rw [← hdet_perm, mul_zero]
    exact exists_tMinor_ne_zero_of_determinantalIdeal_le (determinantalIdeal_antitone A₂ (by omega))
      ⟨_, det_submatrix_mem_tMinors A₂ r₂ c₂, hA₂_ne⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hR2
    have hR2_0 : R₂.card = 0 := by simp [hR2]
    have ht_eq : t = 2 := by omega
    subst ht_eq
    have h1_ne : (1 : R) ≠ 0 := fun h10 ↦ hd0 (Subsingleton.elim (α := R)
      (h := subsingleton_of_zero_eq_one h10.symm) _ _)
    let e0 : Fin 0 ↪ n₂ := ⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩
    exact ⟨1, ⟨e0, e0, by simp⟩, h1_ne⟩

end MinorMonotonicity

/-! ### 3. Congruence Schur-Complement Reduction and Field KLS Theorem -/

section FieldKLS

/-- Deleting two distinct indices `i₀ < j₀` from `Fin m` leaves a subset of cardinality `m - 2`. -/
theorem card_erase_pair_fin {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ < j₀) :
    ((Finset.univ.erase i₀).erase j₀).card = m - 2 := by
  have hjmem : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ _⟩
  rw [Finset.card_erase_of_mem hjmem, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

/-- Canonical strictly increasing embedding `Fin (m - 2) ↪o Fin m` enumerating the complement of
`{i₀, j₀}` when `i₀ < j₀`. -/
def erasePairOrderEmb {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ < j₀) : Fin (m - 2) ↪o Fin m :=
  ((Finset.univ.erase i₀).erase j₀).orderEmbOfFin (card_erase_pair_fin hij)

/-- Definitional unfolding of `Matrix.erasePairOrderEmb`. -/
theorem erasePairOrderEmb_def {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ < j₀) :
    erasePairOrderEmb hij =
      ((Finset.univ.erase i₀).erase j₀).orderEmbOfFin (card_erase_pair_fin hij) := rfl

/-- Range of `Matrix.erasePairOrderEmb hij` is `{x : Fin m | x ≠ i₀ ∧ x ≠ j₀}`. -/
@[simp]
theorem range_erasePairOrderEmb {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ < j₀) :
    Set.range (erasePairOrderEmb hij) = {x : Fin m | x ≠ i₀ ∧ x ≠ j₀} := by
  rw [erasePairOrderEmb, Finset.range_orderEmbOfFin]
  ext x; simp

/-- Every value of `Matrix.erasePairOrderEmb hij` is distinct from `i₀`. -/
theorem erasePairOrderEmb_ne_left {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ < j₀) (k : Fin (m - 2)) :
    erasePairOrderEmb hij k ≠ i₀ := by
  have hk : erasePairOrderEmb hij k ∈ Set.range (erasePairOrderEmb hij) := Set.mem_range_self k
  rw [range_erasePairOrderEmb] at hk; exact hk.1

/-- Every value of `Matrix.erasePairOrderEmb hij` is distinct from `j₀`. -/
theorem erasePairOrderEmb_ne_right {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ < j₀) (k : Fin (m - 2)) :
    erasePairOrderEmb hij k ≠ j₀ := by
  have hk : erasePairOrderEmb hij k ∈ Set.range (erasePairOrderEmb hij) := Set.mem_range_self k
  rw [range_erasePairOrderEmb] at hk; exact hk.2

private noncomputable def insertPairEquiv {m : ℕ} {i₀ j₀ : Fin m} (hij : i₀ < j₀) :
    Fin 2 ⊕ Fin (m - 2) ≃ Fin m where
  toFun := Sum.elim ![i₀, j₀] (erasePairOrderEmb hij)
  invFun x :=
    if hx0 : x = i₀ then Sum.inl 0
    else if hx1 : x = j₀ then Sum.inl 1
    else
      have hx : x ∈ Set.range (erasePairOrderEmb hij) := by
        rw [range_erasePairOrderEmb]; exact ⟨hx0, hx1⟩
      Sum.inr (Classical.choose hx)
  left_inv x := by
    rcases x with p | k
    · fin_cases p <;> simp [hij.ne']
    · have hk0 : erasePairOrderEmb hij k ≠ i₀ := erasePairOrderEmb_ne_left hij k
      have hk1 : erasePairOrderEmb hij k ≠ j₀ := erasePairOrderEmb_ne_right hij k
      change (if hx0 : erasePairOrderEmb hij k = i₀ then Sum.inl 0
        else if hx1 : erasePairOrderEmb hij k = j₀ then Sum.inl 1
        else Sum.inr (Classical.choose _)) = Sum.inr k
      split_ifs
      · contradiction
      · congr 1
        exact (erasePairOrderEmb hij).injective (Classical.choose_spec
          (by rw [range_erasePairOrderEmb]; exact ⟨hk0, hk1⟩ :
            erasePairOrderEmb hij k ∈ Set.range (erasePairOrderEmb hij)))
  right_inv x := by
    by_cases hx0 : x = i₀
    · subst hx0; simp
    · by_cases hx1 : x = j₀
      · subst hx1; simp [hx0]
      · change Sum.elim ![i₀, j₀] (erasePairOrderEmb hij)
            (if hx0' : x = i₀ then Sum.inl 0
             else if hx1' : x = j₀ then Sum.inl 1
             else Sum.inr (Classical.choose _)) = x
        split_ifs
        exact Classical.choose_spec
          (by rw [range_erasePairOrderEmb]; exact ⟨hx0, hx1⟩ :
            x ∈ Set.range (erasePairOrderEmb hij))

private abbrev schurPairMatrix {K : Type*} [Ring K] (a : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![0, a], ![-a, 0]]

private def schurPairInv {K : Type*} [Field K] (a : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![0, -a⁻¹], ![a⁻¹, 0]]

private lemma schurPairMatrix_mul_inv {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    schurPairMatrix a * schurPairInv a = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [schurPairMatrix, schurPairInv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ ha]

private lemma schurPairInv_mul {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    schurPairInv a * schurPairMatrix a = 1 := by
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [schurPairMatrix, schurPairInv, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ ha]

private lemma schurPairInv_transpose {K : Type*} [Field K] (a : K) :
    (schurPairInv a)ᵀ = -schurPairInv a := by
  ext p q; fin_cases p <;> fin_cases q <;> simp [schurPairInv]

private lemma schurPairMatrix_det {K : Type*} [CommRing K] (a : K) :
    (schurPairMatrix a).det = a ^ 2 := by simp [schurPairMatrix, det_fin_two, sq]

private lemma fromBlocks_schur_congr {K n' : Type*} [CommRing K] [Fintype n'] [DecidableEq n']
    (J J_inv : Matrix (Fin 2) (Fin 2) K) (hJJ : J * J_inv = 1) (hJ'J : J_inv * J = 1)
    (hJt : J_invᵀ = -J_inv) (B : Matrix (Fin 2) n' K) (C : Matrix n' n' K) :
    (fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) (-J_inv * B) 0 (1 : Matrix n' n' K))ᵀ *
        (fromBlocks J B (-Bᵀ) C) *
        (fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) (-J_inv * B) 0 (1 : Matrix n' n' K)) =
      fromBlocks J 0 0 (C + Bᵀ * J_inv * B) := by
  have hUt : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) (-J_inv * B) 0
      (1 : Matrix n' n' K))ᵀ = fromBlocks 1 0 (Bᵀ * J_inv) 1 := by
    simp only [fromBlocks_transpose, transpose_one, transpose_zero, transpose_mul, transpose_neg,
      hJt, neg_neg]
  rw [hUt, fromBlocks_multiply, fromBlocks_multiply]
  have h21 : Bᵀ * J_inv * J + (-Bᵀ) = 0 := by
    rw [Matrix.mul_assoc, hJ'J, Matrix.mul_one, add_neg_cancel]
  congr 1
  · simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]
  · simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one, add_zero]
    rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul, neg_add_cancel]
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, h21]
  · simp only [Matrix.one_mul, Matrix.mul_one, h21, Matrix.zero_mul, add_zero, add_comm]

private lemma reindex_transpose_mul_reindex {K α β : Type*} [Fintype α] [Fintype β] [CommRing K]
    (e : α ≃ β) (X Y : Matrix α α K) :
    (X.reindex e e)ᵀ * (Y.reindex e e) * (X.reindex e e) = (Xᵀ * Y * X).reindex e e := by
  ext x y
  simp only [Matrix.mul_apply, transpose_apply, reindex_apply, submatrix_apply]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← e.symm.sum_comp]

private noncomputable def schurComplementMat {K : Type*} [Field K] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) {i₀ j₀ : Fin m} (hij : i₀ < j₀) :
    Matrix (Fin (m - 2)) (Fin (m - 2)) K :=
  let M := A.reindex (insertPairEquiv hij).symm (insertPairEquiv hij).symm
  let B : Matrix (Fin 2) (Fin (m - 2)) K := Matrix.of fun p k ↦ M (Sum.inl p) (Sum.inr k)
  let C : Matrix (Fin (m - 2)) (Fin (m - 2)) K := Matrix.of fun k l ↦ M (Sum.inr k) (Sum.inr l)
  C + Bᵀ * schurPairInv (A i₀ j₀) * B

private lemma schurM_eq_fromBlocks {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsAlternating) {i₀ j₀ : Fin m} (hij : i₀ < j₀) :
    let M := A.reindex (insertPairEquiv hij).symm (insertPairEquiv hij).symm
    let B : Matrix (Fin 2) (Fin (m - 2)) K := Matrix.of fun p k ↦ M (Sum.inl p) (Sum.inr k)
    let C : Matrix (Fin (m - 2)) (Fin (m - 2)) K := Matrix.of fun k l ↦ M (Sum.inr k) (Sum.inr l)
    M = fromBlocks (schurPairMatrix (A i₀ j₀)) B (-Bᵀ) C := by
  intro M B C
  have hM : M.IsAlternating := hA.reindex (insertPairEquiv hij).symm
  ext x y
  rcases x with p | k <;> rcases y with q | l
  · fin_cases p <;> fin_cases q
    · simp [M, reindex_apply, insertPairEquiv, schurPairMatrix, hA.diag_eq_zero]
    · simp [M, reindex_apply, insertPairEquiv, schurPairMatrix]
    · simp [M, reindex_apply, insertPairEquiv, schurPairMatrix, hA.apply_symm j₀ i₀]
    · simp [M, reindex_apply, insertPairEquiv, schurPairMatrix, hA.diag_eq_zero]
  · simp [B]
  · simp only [fromBlocks_apply₂₁, Matrix.neg_apply, transpose_apply, B, Matrix.of_apply]
    exact hM.apply_symm (Sum.inl q) (Sum.inr k)
  · simp [C]

private lemma schurU_congr {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsAlternating) {i₀ j₀ : Fin m} (hij : i₀ < j₀)
    (ha : A i₀ j₀ ≠ 0) :
    let M := A.reindex (insertPairEquiv hij).symm (insertPairEquiv hij).symm
    let B : Matrix (Fin 2) (Fin (m - 2)) K := Matrix.of fun p k ↦ M (Sum.inl p) (Sum.inr k)
    let U : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) K :=
      fromBlocks 1 (-schurPairInv (A i₀ j₀) * B) 0 1
    Uᵀ * M * U = fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 (schurComplementMat A hij) := by
  intro M B U
  rw [show M = A.reindex (insertPairEquiv hij).symm (insertPairEquiv hij).symm from rfl,
    schurM_eq_fromBlocks hA hij, fromBlocks_schur_congr _ _ (schurPairMatrix_mul_inv ha)
    (schurPairInv_mul ha) (schurPairInv_transpose (A i₀ j₀))]
  rfl

private lemma schurComplement_principalMinor_eq {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsAlternating) {i₀ j₀ : Fin m} (hij : i₀ < j₀)
    (ha : A i₀ j₀ ≠ 0) (S : Finset (Fin (m - 2)))
    (hT : (insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).card =
      2 + S.card) :
    (A.submatrix
      ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin hT)
      ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin
        hT)).det =
      A i₀ j₀ ^ 2 *
        ((schurComplementMat A hij).submatrix (S.orderEmbOfFin rfl)
          (S.orderEmbOfFin rfl)).det := by
  classical
  let ι := erasePairOrderEmb hij
  let e := insertPairEquiv hij
  let M := A.reindex e.symm e.symm
  let B : Matrix (Fin 2) (Fin (m - 2)) K := Matrix.of fun p k ↦ M (Sum.inl p) (Sum.inr k)
  let C : Matrix (Fin (m - 2)) (Fin (m - 2)) K := Matrix.of fun k l ↦ M (Sum.inr k) (Sum.inr l)
  let s := (S.orderEmbOfFin rfl).toEmbedding
  let T := insert i₀ (insert j₀ (S.map ι.toEmbedding))
  let f : Fin (2 + S.card) ↪ Fin m :=
    ⟨fun x ↦ Sum.elim ![i₀, j₀] (s.trans ι.toEmbedding) (finSumFinEquiv.symm x), by
      intro x y hxy; dsimp only at hxy; apply finSumFinEquiv.symm.injective
      rcases hx : finSumFinEquiv.symm x with px | kx <;>
        rcases hy : finSumFinEquiv.symm y with py | ky <;> rw [hx, hy] at hxy
      · fin_cases px <;> fin_cases py <;> simp_all [hij.ne, hij.ne']
      · fin_cases px
        · exact absurd hxy.symm (erasePairOrderEmb_ne_left hij (s ky))
        · exact absurd hxy.symm (erasePairOrderEmb_ne_right hij (s ky))
      · fin_cases py
        · exact absurd hxy (erasePairOrderEmb_ne_left hij (s kx))
        · exact absurd hxy (erasePairOrderEmb_ne_right hij (s kx))
      · simp only [Sum.elim_inr, Function.Embedding.trans_apply,
          RelEmbedding.coe_toEmbedding] at hxy
        congr 1; exact s.injective (ι.injective hxy)⟩
  have hrange : Set.range ((T.orderEmbOfFin hT).toEmbedding) = Set.range f := by
    rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
    ext z
    simp only [T, Finset.coe_insert, Finset.coe_map, RelEmbedding.coe_toEmbedding,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Set.mem_range]
    constructor
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
      · exact ⟨finSumFinEquiv (Sum.inl 0), by simp [f]⟩
      · exact ⟨finSumFinEquiv (Sum.inl 1), by simp [f]⟩
      · have hk' : k ∈ Set.range (S.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hk
        obtain ⟨r, rfl⟩ := hk'; exact ⟨finSumFinEquiv (Sum.inr r), by simp [f, s]⟩
    · rintro ⟨x, rfl⟩
      rcases hx : finSumFinEquiv.symm x with p | r
      · fin_cases p <;> [left; (right; left)] <;> simp [f, hx]
      · right; right
        exact ⟨S.orderEmbOfFin rfl r, Finset.orderEmbOfFin_mem S rfl r, by simp [f, hx, s]⟩
  change (A.submatrix (T.orderEmbOfFin hT).toEmbedding (T.orderEmbOfFin hT).toEmbedding).det = _
  rw [det_submatrix_eq_of_range_eq A (f := (T.orderEmbOfFin hT).toEmbedding) (g := f) hrange]
  let M_S := M.submatrix (Sum.map id s) (Sum.map id s)
  have hMS_det : (A.submatrix f f).det = M_S.det := by
    have hre : (A.submatrix f f).reindex finSumFinEquiv.symm finSumFinEquiv.symm = M_S := by
      ext x y; rcases x with px | kx <;> rcases y with py | ky <;>
        simp [M_S, M, f, e, insertPairEquiv, s, ι]
    rw [← hre, det_reindex_self]
  let B_S : Matrix (Fin 2) (Fin S.card) K := B.submatrix id s
  let C_S : Matrix (Fin S.card) (Fin S.card) K := C.submatrix s s
  have hMS_blocks : M_S = fromBlocks (schurPairMatrix (A i₀ j₀)) B_S (-B_Sᵀ) C_S := by
    have hM := schurM_eq_fromBlocks hA hij
    change (A.reindex e.symm e.symm).submatrix (Sum.map id s) (Sum.map id s) = _
    rw [show e = insertPairEquiv hij from rfl, hM]
    ext x y; rcases x with p | k <;> rcases y with q | l <;> simp [B_S, C_S, B, C, M, e]
  let U_S : Matrix (Fin 2 ⊕ Fin S.card) (Fin 2 ⊕ Fin S.card) K :=
    fromBlocks 1 (-schurPairInv (A i₀ j₀) * B_S) 0 1
  have hUS_eq : U_Sᵀ * M_S * U_S =
      fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 ((schurComplementMat A hij).submatrix s s) := by
    rw [hMS_blocks, fromBlocks_schur_congr _ _ (schurPairMatrix_mul_inv ha) (schurPairInv_mul ha)
      (schurPairInv_transpose (A i₀ j₀))]
    rfl
  have hdet_eq := congrArg Matrix.det hUS_eq
  have hUS_det : U_S.det = 1 := by simp [U_S]
  rw [det_mul, det_mul, det_transpose, hUS_det, one_mul, mul_one,
    det_fromBlocks_zero₂₁, schurPairMatrix_det] at hdet_eq
  rw [hMS_det, hdet_eq]; rfl

private lemma schurComplement_tMinor_red {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsAlternating) {i₀ j₀ : Fin m} (hij : i₀ < j₀)
    (ha : A i₀ j₀ ≠ 0) {l : ℕ} (hl : 2 ≤ l) (hdA : ∃ d ∈ A.tMinors (2 * l - 1), d ≠ 0) :
    ∃ d' ∈ (schurComplementMat A hij).tMinors (2 * l - 3), d' ≠ 0 := by
  let e := insertPairEquiv hij
  let M := A.reindex e.symm e.symm
  let B : Matrix (Fin 2) (Fin (m - 2)) K := Matrix.of fun p k ↦ M (Sum.inl p) (Sum.inr k)
  let U : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) K :=
    fromBlocks 1 (-schurPairInv (A i₀ j₀) * B) 0 1
  let U_inv : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) K :=
    fromBlocks 1 (schurPairInv (A i₀ j₀) * B) 0 1
  have hM_minor : ∃ d₁ ∈ M.tMinors (2 * l - 1), d₁ ≠ 0 := by
    rcases hdA with ⟨d, ⟨r, c, rfl⟩, hd0⟩
    refine ⟨(M.submatrix (r.trans e.symm.toEmbedding) (c.trans e.symm.toEmbedding)).det,
      det_submatrix_mem_tMinors M _ _, ?_⟩
    have hsub : M.submatrix (r.trans e.symm.toEmbedding) (c.trans e.symm.toEmbedding) =
        A.submatrix r c := by ext i j; simp [M]
    rwa [hsub]
  have hle : M.determinantalIdeal (2 * l - 1) ≤ (Uᵀ * M * U).determinantalIdeal (2 * l - 1) := by
    have hUU : U * U_inv = 1 := by rw [fromBlocks_multiply]; simp
    have hM_back : M = U_invᵀ * (Uᵀ * M * U) * U_inv := by
      calc M = (U * U_inv)ᵀ * M * (U * U_inv) := by rw [hUU, transpose_one, one_mul, mul_one]
        _ = U_invᵀ * (Uᵀ * M * U) * U_inv := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    nth_rw 1 [hM_back]
    exact (determinantalIdeal_mul_right_le _ U_inv _).trans
      (determinantalIdeal_mul_left_le U_invᵀ _ _)
  obtain ⟨d₂, hd₂, hd₂0⟩ := exists_tMinor_ne_zero_of_determinantalIdeal_le hle hM_minor
  rw [show Uᵀ * M * U = fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 (schurComplementMat A hij) from
    schurU_congr hA hij ha] at hd₂
  have hsub := exists_tMinor_of_fromBlocks_zero_fin_two
    (schurPairMatrix (A i₀ j₀)) (schurComplementMat A hij) (by omega) hd₂ hd₂0
  rwa [show (2 * l - 1) - 2 = 2 * l - 3 by omega] at hsub

private lemma exists_signed_schurComplement {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsAlternating) {i₀ j₀ : Fin m} (hij : i₀ < j₀)
    (ha : A i₀ j₀ ≠ 0) (hm : 2 + (m - 2) = m) :
    let e_std : Fin 2 ⊕ Fin (m - 2) ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
    let τ : Equiv.Perm (Fin m) := e_std.symm.trans (insertPairEquiv hij)
    ∃ P₀ : Matrix (Fin m) (Fin m) K,
      P₀.det = (Equiv.Perm.sign τ : ℤ) ∧ (schurComplementMat A hij).IsAlternating ∧
      P₀ᵀ * A * P₀ =
        (fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 (schurComplementMat A hij)).reindex
          e_std e_std := by
  intro e_std τ
  let e := insertPairEquiv hij
  let M := A.reindex e.symm e.symm
  have hM : M.IsAlternating := hA.reindex e.symm
  let B : Matrix (Fin 2) (Fin (m - 2)) K := Matrix.of fun p k ↦ M (Sum.inl p) (Sum.inr k)
  let U : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) K :=
    fromBlocks 1 (-schurPairInv (A i₀ j₀) * B) 0 1
  have hUMU : Uᵀ * M * U =
      fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 (schurComplementMat A hij) :=
    schurU_congr hA hij ha
  have hA_tilde₀ : (schurComplementMat A hij).IsAlternating := by
    have hcongr : (Uᵀ * M * U).IsAlternating := hM.congr U
    rw [hUMU] at hcongr; exact hcongr.submatrix Sum.inr
  let Q : Matrix (Fin m) (Fin m) K := (1 : Matrix (Fin m) (Fin m) K).submatrix id τ
  have hQ_det : Q.det = (Equiv.Perm.sign τ : ℤ) := by
    simpa [Q] using Matrix.det_permute' τ (1 : Matrix (Fin m) (Fin m) K)
  have hQAQ : Qᵀ * A * Q = M.reindex e_std e_std := by
    ext x y
    simp only [Matrix.mul_apply, transpose_apply, Q, submatrix_apply, id_eq, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_eq_single (τ y)]
    · simp [M, reindex_apply, τ, e]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨Q * (U.reindex e_std e_std), ?_, hA_tilde₀, ?_⟩
  · have hU_det : U.det = 1 := by simp [U]
    rw [det_mul, hQ_det, det_reindex_self, hU_det, mul_one]
  · calc (Q * (U.reindex e_std e_std))ᵀ * A * (Q * (U.reindex e_std e_std))
        = (U.reindex e_std e_std)ᵀ * (Qᵀ * A * Q) * (U.reindex e_std e_std) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (U.reindex e_std e_std)ᵀ * (M.reindex e_std e_std) * (U.reindex e_std e_std) := by
          rw [hQAQ]
      _ = (Uᵀ * M * U).reindex e_std e_std := reindex_transpose_mul_reindex e_std U M
      _ = (fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 (schurComplementMat A hij)).reindex
            e_std e_std := by rw [hUMU]

private lemma schurComplement_flip_sign {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {i₀ j₀ : Fin m} (hij : i₀ < j₀)
    (hm : 2 + (m - 2) = m) (hm2_pos : 0 < m - 2)
    (P₀ : Matrix (Fin m) (Fin m) K) (hP₀_det : P₀.det = (-1 : ℤ))
    (A_tilde₀ : Matrix (Fin (m - 2)) (Fin (m - 2)) K) (hA_tilde₀ : A_tilde₀.IsAlternating)
    (hP₀AP₀ : P₀ᵀ * A * P₀ =
      (fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 A_tilde₀).reindex
        (finSumFinEquiv.trans (finCongr hm)) (finSumFinEquiv.trans (finCongr hm)))
    (hS_det : ∀ (S : Finset (Fin (m - 2)))
      (hT : (insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).card =
        2 + S.card),
      (A.submatrix
        ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin hT)
        ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin
          hT)).det =
        A i₀ j₀ ^ 2 * (A_tilde₀.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det)
    (hminor_red : ∀ l : ℕ, 2 ≤ l → (∃ d ∈ A.tMinors (2 * l - 1), d ≠ 0) →
      ∃ d' ∈ A_tilde₀.tMinors (2 * l - 3), d' ≠ 0) :
    ∃ (P : Matrix (Fin m) (Fin m) K) (A_tilde : Matrix (Fin (m - 2)) (Fin (m - 2)) K),
      P.det = 1 ∧ A_tilde.IsAlternating ∧
      (∃ hm' : 2 + (m - 2) = m, Pᵀ * A * P =
        (blockDiagFin (schurPairMatrix (A i₀ j₀)) A_tilde).submatrix
          (finCongr hm'.symm) (finCongr hm'.symm)) ∧
      (∀ (S : Finset (Fin (m - 2)))
        (hT : (insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).card =
          2 + S.card),
        (A.submatrix
          ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin hT)
          ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin
            hT)).det =
          A i₀ j₀ ^ 2 * (A_tilde.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det) ∧
      (∀ l : ℕ, 2 ≤ l → (∃ d ∈ A.tMinors (2 * l - 1), d ≠ 0) →
        ∃ d' ∈ A_tilde.tMinors (2 * l - 3), d' ≠ 0) := by
  let e_std : Fin 2 ⊕ Fin (m - 2) ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  let k₀ : Fin (m - 2) := ⟨0, hm2_pos⟩
  let D₂ : Matrix (Fin (m - 2)) (Fin (m - 2)) K := diagonal fun k ↦ if k = k₀ then (-1 : K) else 1
  have hD₂_det : D₂.det = -1 := by rw [det_diagonal, Finset.prod_eq_single k₀] <;> simp_all
  have hD₂_tr : D₂ᵀ = D₂ := diagonal_transpose _
  have hD₂_sq : D₂ * D₂ = 1 := by
    ext x y; by_cases hxy : x = y
    · subst hxy; by_cases hxk : x = k₀ <;> simp [D₂, hxk]
    · simp [D₂, hxy]
  let D_blk : Matrix (Fin 2 ⊕ Fin (m - 2)) (Fin 2 ⊕ Fin (m - 2)) K := fromBlocks 1 0 0 D₂
  let A_tilde := D₂ᵀ * A_tilde₀ * D₂
  refine ⟨P₀ * D_blk.reindex e_std e_std, A_tilde, ?_, hA_tilde₀.congr D₂, ⟨hm, ?_⟩, ?_, ?_⟩
  · rw [det_mul, hP₀_det, det_reindex_self]; simp [D_blk, hD₂_det]
  · calc (P₀ * D_blk.reindex e_std e_std)ᵀ * A * (P₀ * D_blk.reindex e_std e_std)
        = (D_blk.reindex e_std e_std)ᵀ * (P₀ᵀ * A * P₀) * (D_blk.reindex e_std e_std) := by
          simp [transpose_mul, Matrix.mul_assoc]
      _ = (D_blkᵀ * (fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 A_tilde₀) * D_blk).reindex
            e_std e_std := by rw [hP₀AP₀]; exact reindex_transpose_mul_reindex e_std D_blk _
      _ = (fromBlocks (schurPairMatrix (A i₀ j₀)) 0 0 A_tilde).reindex e_std e_std := by
          simp only [D_blk, fromBlocks_transpose, transpose_one, transpose_zero,
            fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
            Matrix.mul_zero, add_zero, zero_add, A_tilde]
      _ = (blockDiagFin (schurPairMatrix (A i₀ j₀)) A_tilde).submatrix
            (finCongr hm.symm) (finCongr hm.symm) := by
          ext x y; simp [blockDiagFin_def, e_std]
  · intro S hT; rw [hS_det S hT]; congr 1
    let s := (S.orderEmbOfFin rfl).toEmbedding
    let D_S : Matrix (Fin S.card) (Fin S.card) K :=
      diagonal fun k ↦ if s k = k₀ then (-1 : K) else 1
    have hsub_D : A_tilde.submatrix s s = D_Sᵀ * (A_tilde₀.submatrix s s) * D_S := by
      rw [diagonal_transpose]; ext x y; simp [A_tilde, D_S, D₂, hD₂_tr, diagonal_mul, mul_diagonal]
    have hDS_det : D_S.det ^ 2 = 1 := by
      rw [det_diagonal, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun k _ ↦ by split_ifs <;> simp
    change _ = (A_tilde.submatrix s s).det
    rw [hsub_D, det_mul, det_mul, det_transpose]
    calc (A_tilde₀.submatrix s s).det
        = 1 * (A_tilde₀.submatrix s s).det := (one_mul _).symm
      _ = D_S.det ^ 2 * (A_tilde₀.submatrix s s).det := by rw [hDS_det]
      _ = D_S.det * (A_tilde₀.submatrix s s).det * D_S.det := by ring
  · intro l hl hdA
    have hback : A_tilde₀ = D₂ * A_tilde * D₂ := by
      calc A_tilde₀ = (D₂ * D₂) * A_tilde₀ * (D₂ * D₂) := by rw [hD₂_sq, one_mul, mul_one]
        _ = D₂ * (D₂ᵀ * A_tilde₀ * D₂) * D₂ := by rw [hD₂_tr]; simp only [Matrix.mul_assoc]
    have hle : A_tilde₀.determinantalIdeal (2 * l - 3) ≤
        A_tilde.determinantalIdeal (2 * l - 3) := by
      rw [hback]
      exact (determinantalIdeal_mul_right_le _ D₂ _).trans
        (determinantalIdeal_mul_left_le D₂ _ _)
    exact exists_tMinor_ne_zero_of_determinantalIdeal_le hle (hminor_red l hl hdA)

/-- **Congruence Schur-complement reduction for alternating matrices over a field.**
If `A : Matrix (Fin m) (Fin m) K` is alternating over a field `K` and `A i₀ j₀ ≠ 0` with
`i₀ < j₀`, then there exist `P : Matrix (Fin m) (Fin m) K` with `P.det = 1` and an
`(m - 2) × (m - 2)` alternating matrix `A_tilde` such that:
1. `Pᵀ * A * P` equals `[[0, A i₀ j₀], [-A i₀ j₀, 0]] ⊕ A_tilde` (via `blockDiagFin`);
2. for every subset `S : Finset (Fin (m - 2))`, setting
   `T = insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))` (which has cardinality
   `2 + S.card`), the principal minor `det (A_T)` equals `(A i₀ j₀) ^ 2 * det (A_tilde_S)`;
3. for every `l ≥ 2`, if `A` has a nonzero `(2 * l - 1)`-minor, then `A_tilde` has a nonzero
   `(2 * l - 3)`-minor. -/
theorem exists_congr_schurComplement_of_isAlternating {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsAlternating) {i₀ j₀ : Fin m} (hij : i₀ < j₀)
    (ha : A i₀ j₀ ≠ 0) :
    ∃ (P : Matrix (Fin m) (Fin m) K) (A_tilde : Matrix (Fin (m - 2)) (Fin (m - 2)) K),
      P.det = 1 ∧
      A_tilde.IsAlternating ∧
      (∃ hm : 2 + (m - 2) = m,
        Pᵀ * A * P =
          (blockDiagFin (Matrix.of ![![0, A i₀ j₀], ![-A i₀ j₀, 0]]) A_tilde).submatrix
            (finCongr hm.symm) (finCongr hm.symm)) ∧
      (∀ (S : Finset (Fin (m - 2)))
        (hT : (insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).card =
          2 + S.card),
        (A.submatrix
          ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin hT)
          ((insert i₀ (insert j₀ (S.map (erasePairOrderEmb hij).toEmbedding))).orderEmbOfFin
            hT)).det =
          A i₀ j₀ ^ 2 * (A_tilde.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det) ∧
      (∀ l : ℕ, 2 ≤ l → (∃ d ∈ A.tMinors (2 * l - 1), d ≠ 0) →
        ∃ d' ∈ A_tilde.tMinors (2 * l - 3), d' ≠ 0) := by
  have hm2 : 2 ≤ m := by
    have h1 : (i₀ : ℕ) < j₀ := hij; have h2 : (j₀ : ℕ) < m := j₀.isLt; omega
  have hm : 2 + (m - 2) = m := by omega
  let e_std : Fin 2 ⊕ Fin (m - 2) ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  let τ : Equiv.Perm (Fin m) := e_std.symm.trans (insertPairEquiv hij)
  obtain ⟨P₀, hP₀_det, hA_tilde₀, hP₀AP₀⟩ := exists_signed_schurComplement hA hij ha hm
  by_cases hsign : Equiv.Perm.sign τ = 1
  · refine ⟨P₀, schurComplementMat A hij, ?_, hA_tilde₀, ⟨hm, ?_⟩,
      schurComplement_principalMinor_eq hA hij ha,
      fun l hl hd ↦ schurComplement_tMinor_red hA hij ha hl hd⟩
    · rw [hP₀_det, hsign]; simp
    · rw [hP₀AP₀]; ext x y; simp only [reindex_apply, submatrix_apply, blockDiagFin_def]; rfl
  · have hsign_neg : Equiv.Perm.sign τ = -1 :=
      (Int.units_eq_one_or (Equiv.Perm.sign τ)).resolve_left hsign
    have hm2_pos : 0 < m - 2 := by
      by_contra h0
      have hm_eq : m = 2 := by omega
      subst hm_eq
      have hi0 : i₀ = 0 := Fin.ext (by omega)
      have hj0 : j₀ = 1 := Fin.ext (by omega)
      have h0_eq : e_std.symm (0 : Fin 2) = Sum.inl 0 := e_std.symm_apply_eq.mpr (Fin.ext rfl)
      have h1_eq : e_std.symm (1 : Fin 2) = Sum.inl 1 := e_std.symm_apply_eq.mpr (Fin.ext rfl)
      have hτ1 : τ = 1 := by
        apply Equiv.ext; intro x; fin_cases x
        · calc τ 0 = insertPairEquiv hij (e_std.symm 0) := rfl
              _ = insertPairEquiv hij (Sum.inl 0) := by rw [h0_eq]
              _ = 0 := hi0
        · calc τ 1 = insertPairEquiv hij (e_std.symm 1) := rfl
              _ = insertPairEquiv hij (Sum.inl 1) := by rw [h1_eq]
              _ = 1 := hj0
      rw [hτ1, map_one] at hsign_neg
      exact absurd hsign_neg (by decide)
    rw [hsign_neg] at hP₀_det
    exact schurComplement_flip_sign hij hm hm2_pos P₀ hP₀_det (schurComplementMat A hij) hA_tilde₀
      hP₀AP₀ (schurComplement_principalMinor_eq hA hij ha)
      (fun l hl hd ↦ schurComplement_tMinor_red hA hij ha hl hd)

/-- **Field KLS theorem (principal minors).** Over any field `K`, if an alternating matrix
`A : Matrix (Fin n) (Fin n) K` has a nonzero `(2 * l - 1)`-minor (`1 ≤ l`), then `A` has a
nonzero principal `(2 * l)`-minor. -/
theorem exists_principalMinor_two_mul_ne_zero_of_isAlternating {K : Type*} [Field K] :
    ∀ (l : ℕ), 1 ≤ l → ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) K}, A.IsAlternating →
      (∃ d ∈ A.tMinors (2 * l - 1), d ≠ 0) →
      ∃ d' ∈ A.principalMinors (2 * l), d' ≠ 0
  | 0, hl, _, _, _, _ => absurd hl (by omega)
  | 1, _, n, A, hA, ⟨_, hd, hd0⟩ => by
    rcases hd with ⟨r, c, rfl⟩
    let i := r 0
    let j := c 0
    have hij_ne_zero : A i j ≠ 0 := by
      simpa [i, j, Matrix.det_fin_one] using hd0
    have hij_ne : i ≠ j := fun h ↦ hij_ne_zero (h ▸ hA.diag_eq_zero i)
    obtain ⟨i₀, j₀, hij, ha⟩ : ∃ i₀ j₀ : Fin n, i₀ < j₀ ∧ A i₀ j₀ ≠ 0 := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact ⟨i, j, hlt, hij_ne_zero⟩
      · exact ⟨j, i, hgt, fun h0 ↦ hij_ne_zero (by rw [← neg_eq_zero, ← hA.apply_symm i j, h0])⟩
    let emb : Fin (2 * 1) ↪ Fin n :=
      ⟨![i₀, j₀], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [hij.ne, hij.ne']⟩
    have h0 : emb 0 = i₀ := rfl
    have h1 : emb 1 = j₀ := rfl
    have hdet : (A.submatrix emb emb).det = A i₀ j₀ ^ 2 := by
      rw [det_fin_two]
      simp [h0, h1, hA.diag_eq_zero, hA.apply_symm j₀ i₀, sq]
    refine ⟨(A.submatrix emb emb).det, det_submatrix_mem_principalMinors A emb, ?_⟩
    rw [hdet]
    exact pow_ne_zero 2 ha
  | l' + 2, _, n, A, hA, ⟨_, hd, hd0⟩ => by
    rcases hd with ⟨r, c, rfl⟩
    obtain ⟨_, ⟨r₁, c₁, rfl⟩, hij_ne_zero₀⟩ := exists_tMinor_ne_zero_of_determinantalIdeal_le
      (determinantalIdeal_antitone A (by omega : 1 ≤ 2 * (l' + 2) - 1))
      ⟨_, det_submatrix_mem_tMinors A r c, hd0⟩
    let i₁ := r₁ 0
    let j₁ := c₁ 0
    have hij_ne_zero : A i₁ j₁ ≠ 0 := by simpa [i₁, j₁, Matrix.det_fin_one] using hij_ne_zero₀
    have hij_ne : i₁ ≠ j₁ := fun h ↦ hij_ne_zero (h ▸ hA.diag_eq_zero i₁)
    obtain ⟨i₀, j₀, hij, ha⟩ : ∃ i₀ j₀ : Fin n, i₀ < j₀ ∧ A i₀ j₀ ≠ 0 := by
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · exact ⟨i₁, j₁, hlt, hij_ne_zero⟩
      · exact ⟨j₁, i₁, hgt, fun h0 ↦
          hij_ne_zero (by rw [← neg_eq_zero, ← hA.apply_symm i₁ j₁, h0])⟩
    obtain ⟨_, A_tilde, _, hA_tilde, _, hS_det, hminor_red⟩ :=
      exists_congr_schurComplement_of_isAlternating hA hij ha
    have htilde_minor : ∃ d₁ ∈ A_tilde.tMinors (2 * (l' + 1) - 1), d₁ ≠ 0 := by
      have h := hminor_red (l' + 2) (by omega) ⟨(A.submatrix r c).det,
        det_submatrix_mem_tMinors A r c, hd0⟩
      rwa [show 2 * (l' + 2) - 3 = 2 * (l' + 1) - 1 by omega] at h
    obtain ⟨d', hd', hd'0⟩ :=
      exists_principalMinor_two_mul_ne_zero_of_isAlternating (l' + 1) (by omega) hA_tilde
        htilde_minor
    rcases hd' with ⟨s', rfl⟩
    let S : Finset (Fin (n - 2)) := Finset.univ.map s'
    have hS_card : S.card = 2 * (l' + 1) := by simp [S]
    let ι := erasePairOrderEmb hij
    let T : Finset (Fin n) := insert i₀ (insert j₀ (S.map ι.toEmbedding))
    have hi₀_not : i₀ ∉ S.map ι.toEmbedding := by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, not_exists, not_and]
      intro k _ hk
      exact erasePairOrderEmb_ne_left hij k hk
    have hj₀_not : j₀ ∉ S.map ι.toEmbedding := by
      simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, not_exists, not_and]
      intro k _ hk
      exact erasePairOrderEmb_ne_right hij k hk
    have hi₀_not2 : i₀ ∉ insert j₀ (S.map ι.toEmbedding) := by
      simp [hij.ne, hi₀_not]
    have hT_card : T.card = 2 * (l' + 2) := by
      dsimp [T]
      rw [Finset.card_insert_of_notMem hi₀_not2, Finset.card_insert_of_notMem hj₀_not,
        Finset.card_map, hS_card]
      omega
    have hT_eq : T.card = 2 + S.card := by omega
    have hminor_T := hS_det S hT_eq
    let s'' : Fin S.card ↪ Fin (n - 2) := (finCongr hS_card).toEmbedding.trans s'
    have hS_det_eq : (A_tilde.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det =
        (A_tilde.submatrix s' s').det := by
      have h1 : (A_tilde.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).det =
          (A_tilde.submatrix s'' s'').det := by
        refine det_submatrix_eq_of_range_eq A_tilde
          (f := (S.orderEmbOfFin rfl).toEmbedding) (g := s'') ?_
        rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
        ext k
        simp only [s'', Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Set.mem_range, Finset.mem_coe, S, Finset.mem_map]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨(finCongr hS_card).symm a, by simp⟩
        · rintro ⟨a, rfl⟩
          exact ⟨(finCongr hS_card) a, Finset.mem_univ _, rfl⟩
      have h2 : A_tilde.submatrix s'' s'' =
          (A_tilde.submatrix s' s').reindex (finCongr hS_card).symm (finCongr hS_card).symm := by
        ext i j; simp [s'']
      rw [h1, h2, det_reindex_self]
    rw [hS_det_eq] at hminor_T
    refine ⟨_, det_submatrix_mem_principalMinors A
      ((T.orderEmbOfFin hT_card).toEmbedding), ?_⟩
    have hdim : 2 * (l' + 2) = 2 + S.card := by omega
    let t'' : Fin (2 * (l' + 2)) ↪ Fin n :=
      (finCongr hdim).toEmbedding.trans (T.orderEmbOfFin hT_eq).toEmbedding
    have hcong_det :
        (A.submatrix (T.orderEmbOfFin hT_card).toEmbedding
          (T.orderEmbOfFin hT_card).toEmbedding).det =
        (A.submatrix (T.orderEmbOfFin hT_eq) (T.orderEmbOfFin hT_eq)).det := by
      have h1 :
          (A.submatrix (T.orderEmbOfFin hT_card).toEmbedding
            (T.orderEmbOfFin hT_card).toEmbedding).det = (A.submatrix t'' t'').det := by
        refine det_submatrix_eq_of_range_eq A
          (f := (T.orderEmbOfFin hT_card).toEmbedding) (g := t'') ?_
        rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin]
        ext k
        simp only [t'', Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          RelEmbedding.coe_toEmbedding, Set.mem_range, Finset.mem_coe]
        constructor
        · intro hk
          have hk' : k ∈ Set.range (T.orderEmbOfFin hT_eq) := by
            rwa [Finset.range_orderEmbOfFin]
          obtain ⟨a, rfl⟩ := hk'
          exact ⟨(finCongr hdim).symm a, by simp⟩
        · rintro ⟨a, rfl⟩
          exact Finset.orderEmbOfFin_mem T hT_eq _
      have h2 : A.submatrix t'' t'' =
          (A.submatrix (T.orderEmbOfFin hT_eq) (T.orderEmbOfFin hT_eq)).reindex
            (finCongr hdim).symm (finCongr hdim).symm := by
        ext i j; simp [t'']
      rw [h1, h2, det_reindex_self]
    rw [hcong_det, hminor_T]
    exact mul_ne_zero (pow_ne_zero 2 ha) hd'0

/-- **Field KLS theorem (principal Pfaffians).** Over any field `K`, if an alternating matrix
`A : Matrix (Fin m) (Fin m) K` has a nonzero `(2 * l - 1)`-minor (`1 ≤ l`), then `A` has a
nonzero principal `(2 * l)`-Pfaffian. -/
theorem exists_principalPfaffian_ne_zero_of_isAlternating {K : Type*} [Field K] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) K} (hA : A.IsAlternating) {l : ℕ} (hl : 1 ≤ l)
    (hminor : ∃ d ∈ A.tMinors (2 * l - 1), d ≠ 0) :
    ∃ p ∈ A.principalPfaffians l, p ≠ 0 := by
  obtain ⟨d', hd', hd'0⟩ :=
    exists_principalMinor_two_mul_ne_zero_of_isAlternating l hl hA hminor
  obtain ⟨p, hp, rfl⟩ := (mem_principalMinors_two_mul_iff hA l d').mp hd'
  exact ⟨p, hp, fun hp0 ↦ hd'0 (by simp [hp0])⟩

end FieldKLS

/-! ### 4. Main Kodiyalam–Lam–Swan Radical Equalities -/

section MainKLSRadical

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Key prime-ideal step for the KLS theorem: for every alternating matrix `A` over a commutative
ring `R` and every `l ≥ 1`, `A.determinantalIdeal (2 * l - 1)` is contained in the radical of
`A.principalDeterminantalIdeal (2 * l)`. -/
theorem determinantalIdeal_sub_one_le_radical_principal
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating) {l : ℕ} (hl : 1 ≤ l) :
    A.determinantalIdeal (2 * l - 1) ≤ (A.principalDeterminantalIdeal (2 * l)).radical := by
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  rintro P ⟨hAP, hP⟩
  have : P.IsPrime := hP
  let K := FractionRing (R ⧸ P)
  let φ : R →+* K := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
  have hφ_ker : ∀ x : R, φ x = 0 ↔ x ∈ P := fun x ↦ by
    simp only [φ, RingHom.comp_apply]
    rw [← _root_.map_zero (algebraMap (R ⧸ P) K),
      (IsFractionRing.injective (R ⧸ P) K).eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  let B : Matrix (Fin m) (Fin m) K := A.map φ
  have hB : B.IsAlternating := hA.map φ
  have hB_princ : ∀ d' ∈ B.principalMinors (2 * l), d' = 0 := by
    rintro _ ⟨r, rfl⟩
    have hdet : (B.submatrix r r).det = φ ((A.submatrix r r).det) := by
      have hsub : B.submatrix r r = (A.submatrix r r).map φ := rfl
      rw [hsub, ← RingHom.mapMatrix_apply φ, φ.map_det]
    rw [hdet, hφ_ker]
    exact hAP (det_submatrix_mem_principalDeterminantalIdeal A r)
  have hB_minor : ∀ d ∈ B.tMinors (2 * l - 1), d = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨d', hd', hd'0⟩ :=
      exists_principalMinor_two_mul_ne_zero_of_isAlternating l hl hB hne
    exact hd'0 (hB_princ d' hd')
  rw [determinantalIdeal_le_iff]
  intro r c
  rw [← hφ_ker]
  have hdet : φ ((A.submatrix r c).det) = (B.submatrix r c).det := by
    have hsub : B.submatrix r c = (A.submatrix r c).map φ := rfl
    rw [hsub, ← RingHom.mapMatrix_apply φ, φ.map_det]
  rw [hdet]
  exact hB_minor _ (det_submatrix_mem_tMinors B r c)

/-- **Kodiyalam–Lam–Swan radical equality (determinantal vs. principal determinantal).**
Over every commutative ring `R`, for every alternating matrix `A : Matrix (Fin m) (Fin m) R` and
every `l : ℕ`,
`(A.determinantalIdeal (2 * l)).radical = (A.principalDeterminantalIdeal (2 * l)).radical`. -/
theorem determinantalIdeal_two_mul_radical_eq_principal
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating) (l : ℕ) :
    (A.determinantalIdeal (2 * l)).radical = (A.principalDeterminantalIdeal (2 * l)).radical := by
  cases l with
  | zero => simp
  | succ l' =>
    apply le_antisymm
    · calc (A.determinantalIdeal (2 * (l' + 1))).radical
          ≤ (A.determinantalIdeal (2 * (l' + 1) - 1)).radical :=
            Ideal.radical_mono (determinantalIdeal_antitone A (by omega))
        _ ≤ (A.principalDeterminantalIdeal (2 * (l' + 1))).radical :=
            Ideal.radical_le_radical_iff.mpr
              (determinantalIdeal_sub_one_le_radical_principal hA (by omega))
    · exact Ideal.radical_mono (principalDeterminantalIdeal_le_determinantalIdeal A (2 * (l' + 1)))

/-- **Kodiyalam–Lam–Swan radical equality (determinantal vs. principal Pfaffian).**
Over every commutative ring `R`, for every alternating matrix `A : Matrix (Fin m) (Fin m) R` and
every `l : ℕ`,
`(A.determinantalIdeal (2 * l)).radical = (A.principalPfaffianIdeal l).radical`. -/
theorem determinantalIdeal_two_mul_radical_eq_pfaffian
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating) (l : ℕ) :
    (A.determinantalIdeal (2 * l)).radical = (A.principalPfaffianIdeal l).radical := by
  rw [determinantalIdeal_two_mul_radical_eq_principal hA l,
    principalDeterminantalIdeal_two_mul_radical_eq_pfaffian hA l]

/-- **Kodiyalam–Lam–Swan radical equality (even vs. odd determinantal ideals).**
Over every commutative ring `R`, for every alternating matrix `A : Matrix (Fin m) (Fin m) R` and
every `l ≥ 1`,
`(A.determinantalIdeal (2 * l)).radical = (A.determinantalIdeal (2 * l - 1)).radical`. -/
theorem determinantalIdeal_two_mul_radical_eq_sub_one
    {A : Matrix (Fin m) (Fin m) R} (hA : A.IsAlternating) {l : ℕ} (hl : 1 ≤ l) :
    (A.determinantalIdeal (2 * l)).radical = (A.determinantalIdeal (2 * l - 1)).radical := by
  apply le_antisymm
  · exact Ideal.radical_mono (determinantalIdeal_antitone A (by omega))
  · calc (A.determinantalIdeal (2 * l - 1)).radical
        ≤ (A.principalDeterminantalIdeal (2 * l)).radical :=
          Ideal.radical_le_radical_iff.mpr
            (determinantalIdeal_sub_one_le_radical_principal hA hl)
      _ = (A.determinantalIdeal (2 * l)).radical :=
          (determinantalIdeal_two_mul_radical_eq_principal hA l).symm

end MainKLSRadical

/-! ### 5. Non-Vacuity and Characteristic-2 Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness over any nontrivial commutative ring `R`: the `2 × 2` standard symplectic
matrix `altSymplectic R 1` is alternating with unit determinant `1`, nontrivial `2`-minor
ideal `⊤`, and all three KLS radical ideals equal to `⊤` (distinct from `⊥`). -/
theorem exists_isAlternating_radical_witness (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R),
      A.IsAlternating ∧
      (A.determinantalIdeal 2).radical = ⊤ ∧
      (A.principalDeterminantalIdeal 2).radical = ⊤ ∧
      (A.principalPfaffianIdeal 1).radical = ⊤ ∧
      (A.determinantalIdeal 1).radical = ⊤ ∧
      (⊤ : Ideal R) ≠ ⊥ := by
  have hAlt : (altSymplectic R 1).IsAlternating :=
    isAlternating_iff.mpr ⟨transpose_altSymplectic R 1, altSymplectic_apply_self R 1⟩
  refine ⟨altSymplectic R 1, hAlt, ?_, ?_, ?_, ?_, top_ne_bot⟩
  · rw [Ideal.radical_eq_top, Ideal.eq_top_iff_one, ← det_altSymplectic R 1]
    exact det_submatrix_mem_determinantalIdeal _ (Equiv.refl _).toEmbedding
      (Equiv.refl _).toEmbedding
  · rw [Ideal.radical_eq_top, Ideal.eq_top_iff_one, ← det_altSymplectic R 1]
    exact det_submatrix_mem_principalDeterminantalIdeal _ (Equiv.refl _).toEmbedding
  · rw [Ideal.radical_eq_top, Ideal.eq_top_iff_one]
    have hpair : (altSymplectic R 1).principalSubPfaffian
        (EvenFinset.pair (show (0 : Fin (2 * 1)) < 1 by decide)) = 1 := by
      rw [principalSubPfaffian_pair]
      rfl
    rw [← hpair]
    exact principalSubPfaffian_mem_principalPfaffianIdeal _
      (EvenFinset.pair (show (0 : Fin (2 * 1)) < 1 by decide)) (by simp)
  · rw [← determinantalIdeal_two_mul_radical_eq_sub_one hAlt le_rfl,
      Ideal.radical_eq_top, Ideal.eq_top_iff_one, ← det_altSymplectic R 1]
    exact det_submatrix_mem_determinantalIdeal _ (Equiv.refl _).toEmbedding
      (Equiv.refl _).toEmbedding

/-- Characteristic-`2` witness over `ZMod 2`: the `4 × 4` rank-`2` alternating matrix
`blockDiagFin (altSymplectic (ZMod 2) 1) 0` has nontrivial radical `⊤` at `l = 1` and
vanishing radical `⊥` at `l = 2` (matching all KLS radical equalities in characteristic `2`). -/
theorem exists_zmod_two_isAlternating_radical_witness :
    ∃ (A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2)),
      A.IsAlternating ∧
      (A.determinantalIdeal 2).radical = ⊤ ∧
      (A.principalPfaffianIdeal 1).radical = ⊤ ∧
      (A.determinantalIdeal 4).radical = ⊥ ∧
      (A.determinantalIdeal 3).radical = ⊥ := by
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) (ZMod 2) :=
    blockDiagFin (altSymplectic (ZMod 2) 1) (0 : Matrix (Fin 2) (Fin 2) (ZMod 2))
  have hA : A.IsAlternating := by
    rw [isAlternating_iff]
    refine ⟨?_, ?_⟩
    · ext i j
      obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := 2 * 1) (n := 2)).surjective i
      obtain ⟨y, rfl⟩ := (finSumFinEquiv (m := 2 * 1) (n := 2)).surjective j
      rcases x with a | a <;> rcases y with b | b
      · simpa [A, blockDiagFin_def] using
          congrFun (congrFun (transpose_altSymplectic (ZMod 2) 1) a) b
      · simp [A, blockDiagFin_def]
      · simp [A, blockDiagFin_def]
      · simp [A, blockDiagFin_def]
    · intro i
      obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := 2 * 1) (n := 2)).surjective i
      rcases x with a | a <;> simp [A, blockDiagFin_def]
  let r : Fin 2 ↪ Fin 4 := ⟨Fin.castAdd 2, Fin.castAdd_injective 2 2⟩
  have hsub : A.submatrix r r = altSymplectic (ZMod 2) 1 := by
    ext i j; simp [A, r]
  have hdet : (A.submatrix r r).det = 1 := by rw [hsub, det_altSymplectic]
  have h3 : A.determinantalIdeal 3 = ⊥ := by
    have hzero : ∀ j : Fin 4, j ∉ Set.range r → ∀ i : Fin 4, A i j = 0 := by
      intro j hj i
      obtain ⟨y, rfl⟩ := (finSumFinEquiv (m := 2 * 1) (n := 2)).surjective j
      rcases y with b | b
      · exact absurd ⟨b, rfl⟩ hj
      · obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := 2 * 1) (n := 2)).surjective i
        rcases x with a | a <;> simp [A, blockDiagFin_def]
    rw [← determinantalIdeal_submatrix_of_zero_cols A r hzero 3, eq_bot_iff,
      determinantalIdeal_le_iff]
    intro r' c'
    have hle := Fintype.card_le_of_injective c' c'.injective
    simp at hle
  have h4 : A.determinantalIdeal 4 = ⊥ :=
    eq_bot_iff.mpr ((determinantalIdeal_succ_le A 3).trans (le_of_eq h3))
  have hrad_bot : (⊥ : Ideal (ZMod 2)).radical = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨n, hn⟩ ↦ ?_
    rw [Ideal.mem_bot] at hn ⊢
    rcases (show ∀ y : ZMod 2, y = 0 ∨ y = 1 by decide) x with rfl | rfl
    · rfl
    · simp at hn
  refine ⟨A, hA, ?_, ?_, ?_, ?_⟩
  · rw [Ideal.radical_eq_top, Ideal.eq_top_iff_one, ← hdet]
    exact det_submatrix_mem_determinantalIdeal A r r
  · rw [← determinantalIdeal_two_mul_radical_eq_pfaffian hA 1, Ideal.radical_eq_top,
      Ideal.eq_top_iff_one, ← hdet]
    exact det_submatrix_mem_determinantalIdeal A r r
  · rw [h4, hrad_bot]
  · rw [h3, hrad_bot]

/-- Hypothesis-sharpness witness in characteristic `2`: over `ZMod 2`, the `2 × 2` identity matrix
`1` satisfies `1ᵀ = -1` (skew-symmetry) yet fails `Matrix.IsAlternating`, and its `2`-nd
determinantal ideal has radical `⊤` while its `2`-nd principal Pfaffian ideal
`principalPfaffianIdeal` is `⊥` (since `pfaffian 1 = 0`), showing zero diagonal is essential. -/
theorem exists_zmod_two_not_isAlternating_radical_ne :
    ∃ (M : Matrix (Fin 2) (Fin 2) (ZMod 2)),
      Mᵀ = -M ∧ ¬ M.IsAlternating ∧
      (M.determinantalIdeal 2).radical ≠ (M.principalPfaffianIdeal 1).radical := by
  refine ⟨1, ?_, fun h ↦ one_ne_zero (h.diag_eq_zero 0), ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · have hdet : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).determinantalIdeal 2 = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← Matrix.det_one (n := Fin 2) (R := ZMod 2)]
      exact det_submatrix_mem_determinantalIdeal _ (Equiv.refl _).toEmbedding
        (Equiv.refl _).toEmbedding
    have hpf : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).principalPfaffianIdeal 1 = ⊥ := by
      rw [eq_bot_iff, principalPfaffianIdeal_le_iff]
      intro S hS
      rw [Ideal.mem_bot]
      have hSu : S = EvenFinset.pair (show (0 : Fin 2) < 1 by decide) := by
        apply Subtype.ext
        rw [Finset.eq_univ_of_card S.1 (by simpa using hS)]
        ext x; fin_cases x <;> simp
      subst hSu
      rw [principalSubPfaffian_pair]; rfl
    have hrad_bot : (⊥ : Ideal (ZMod 2)).radical = ⊥ := by
      refine eq_bot_iff.mpr fun x ⟨n, hn⟩ ↦ ?_
      rw [Ideal.mem_bot] at hn ⊢
      rcases (show ∀ y : ZMod 2, y = 0 ∨ y = 1 by decide) x with rfl | rfl
      · rfl
      · simp at hn
    rw [hdet, hpf, Ideal.radical_eq_top.mpr rfl, hrad_bot]
    exact top_ne_bot

end Witnesses

end Matrix
