module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.LinearAlgebra.Matrix.ApproximateRankBounds
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.ZPow

/-!
# Evolution Operator Matrices and Hadamard Characterizations

Additional entrywise-power lemmas (`Matrix.entrywisePow_succ`, `Matrix.entrywisePow_two`,
`Matrix.entrywisePow_diagonal`, `Matrix.entrywisePow_eq_self_of_zero_or_one`), column-pair
Hadamard products (`Matrix.colPairHadamard`), matrix representations of evolution operators
(`EvolutionAlgebra.opMatrix`), coordinatewise Hadamard multiplication
(`EvolutionAlgebra.hadamardMul`), and Hadamard matrix characterizations of algebra endomorphisms,
natural-basis transitions, and algebra automorphisms (including integer-power orbits
`G ^ n * A * G ^ (-n)`).

## Main declarations

- **Matrix Hadamard operations** (`Matrix`): `entrywisePow_succ`, `entrywisePow_two`,
  `entrywisePow_diagonal`, `entrywisePow_eq_self_of_zero_or_one`, `colPairHadamard`,
  `colPairHadamard_def`, `colPairHadamard_apply`, `colPairHadamard_diagonal_self`,
  `card_lt_pairs_fin`
- **Evolution operator matrix and Hadamard characterizations** (`EvolutionAlgebra`): `opMatrix`,
  `opMatrix_def`, `opMatrix_apply`, `opMatrix_eq_structureMatrix_transpose`,
  `mul_self_eq_sum_opMatrix`, `opMatrix_stdBasis`, `hadamardMul`, `hadamardMul_def`,
  `repr_hadamardMul`, `evolutionOp_hadamardMul`, `repr_mul_eq_opMatrix_mulVec`,
  `col_repr_mul_eq_opMatrix_mul_hadamard`, `forall_map_mul_iff_opMatrix_hadamard`,
  `isNaturalBasis_iff_opMatrix_colPairHadamard`,
  `opMatrix_eq_inv_mul_opMatrix_mul_entrywisePow`,
  `toMatrix_evolutionOp_eq_opMatrix_mul_entrywisePow_mul_inv`,
  `evolutionOp_eq_iff_opMatrix_mul_eq_mul_entrywisePow`, `opMatrix_map_algEquiv`,
  `toMatrix_evolutionOp_map_algEquiv`, `evolutionOp_map_algEquiv_eq_iff`,
  `toMatrix_evolutionOp_map_algEquiv_zpow`
-/

open scoped Matrix NonUnitalAlgEquiv

/-! ### 1. Matrix Hadamard powers and column-pair Hadamard products -/

namespace Matrix

/-- Recursive step for entrywise powers: `entrywisePow A (k + 1) = entrywisePow A k ⊙ A`. -/
public theorem entrywisePow_succ {m n R : Type*} [Monoid R] (A : Matrix m n R) (k : ℕ) :
    A.entrywisePow (k + 1) = A.entrywisePow k ⊙ A := by
  ext i j; simp [pow_succ]

/-- Second entrywise power `entrywisePow A 2 = A ⊙ A`. -/
public theorem entrywisePow_two {m n R : Type*} [Monoid R] (A : Matrix m n R) :
    A.entrywisePow 2 = A ⊙ A := by
  ext i j; simp [sq]

/-- Any positive entrywise power of a `{0, 1}`-valued matrix equals the matrix itself. -/
public theorem entrywisePow_eq_self_of_zero_or_one {m n R : Type*} [MonoidWithZero R]
    {A : Matrix m n R} (hA : ∀ i j, A i j = 0 ∨ A i j = 1) {k : ℕ} (hk : k ≠ 0) :
    A.entrywisePow k = A := by
  ext i j
  rcases hA i j with h0 | h1
  · rw [entrywisePow_apply, h0, zero_pow hk]
  · simp [h1]

@[simp] public theorem entrywisePow_diagonal {n R : Type*} [DecidableEq n] [MonoidWithZero R]
    (d : n → R) {k : ℕ} (hk : k ≠ 0) :
    (diagonal d).entrywisePow k = diagonal (fun i ↦ d i ^ k) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, zero_pow hk]

section ColPairHadamard
variable {ι κ R : Type*}

/-- The matrix `A * B` whose columns are indexed by pairs `p = (i, j)` with `i < j` and whose
`(i, j)`-column is the entrywise Hadamard product of column `i` of `A` and column `j` of `B`. -/
@[expose] public def colPairHadamard [Mul R] [LT κ] (A B : Matrix ι κ R) :
    Matrix ι {p : κ × κ // p.1 < p.2} R :=
  Matrix.of fun r p ↦ A r p.1.1 * B r p.1.2

/-- Definitional unfolding of `Matrix.colPairHadamard`. -/
public theorem colPairHadamard_def [Mul R] [LT κ] (A B : Matrix ι κ R) :
    colPairHadamard A B = Matrix.of fun r p ↦ A r p.1.1 * B r p.1.2 := rfl

@[simp, grind =] public theorem colPairHadamard_apply [Mul R] [LT κ] (A B : Matrix ι κ R)
    (r : ι) (p : {p : κ × κ // p.1 < p.2}) :
    colPairHadamard A B r p = A r p.1.1 * B r p.1.2 := rfl

/-- For any diagonal matrix `D`, `colPairHadamard D D = 0`. -/
@[simp] public theorem colPairHadamard_diagonal_self [DecidableEq κ] [Preorder κ] [MulZeroClass R]
    (d : κ → R) :
    colPairHadamard (diagonal d) (diagonal d) = 0 := by
  ext r p
  simp only [colPairHadamard_apply, diagonal_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) (ne_of_lt p.2)
  · rw [mul_zero]; rfl
  · rw [zero_mul]; rfl
  · rw [zero_mul]; rfl

/-- The number of strictly increasing index pairs `(i, j)` in `Fin m × Fin m` is
`m * (m - 1) / 2`. -/
public theorem card_lt_pairs_fin (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m * (m - 1) / 2 := by
  let eSum : Fin m × Fin m ≃
      ({p : Fin m × Fin m // p.1 < p.2} ⊕ {p : Fin m × Fin m // p.2 < p.1}) ⊕
        {p : Fin m × Fin m // p.1 = p.2} :=
    { toFun := fun p ↦
        if hlt : p.1 < p.2 then Sum.inl (Sum.inl ⟨p, hlt⟩)
        else if hgt : p.2 < p.1 then Sum.inl (Sum.inr ⟨p, hgt⟩)
        else Sum.inr ⟨p, le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)⟩
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl p) => p.1
        | Sum.inl (Sum.inr p) => p.1
        | Sum.inr p => p.1
      left_inv := fun p ↦ by
        by_cases h1 : p.1 < p.2
        · simp [h1]
        · by_cases h2 : p.2 < p.1 <;> simp [h1, h2]
      right_inv := fun s ↦ by
        rcases s with (⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩
        · simp [hp]
        · have h1 : ¬ p.1 < p.2 := not_lt_of_gt hp
          simp [h1, hp]
        · have h1 : ¬ p.1 < p.2 := not_lt_of_ge (le_of_eq hp.symm)
          have h2 : ¬ p.2 < p.1 := not_lt_of_ge (le_of_eq hp)
          simp [h1, h2] }
  let eSwap : {p : Fin m × Fin m // p.1 < p.2} ≃ {p : Fin m × Fin m // p.2 < p.1} :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eDiag : {p : Fin m × Fin m // p.1 = p.2} ≃ Fin m :=
    { toFun := fun p ↦ p.1.1
      invFun := fun i ↦ ⟨(i, i), rfl⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        dsimp at hab
        subst hab
        rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card (Fin m × Fin m) =
      (Fintype.card {p : Fin m × Fin m // p.1 < p.2} +
        Fintype.card {p : Fin m × Fin m // p.2 < p.1}) +
      Fintype.card {p : Fin m × Fin m // p.1 = p.2} := by
    rw [Fintype.card_congr eSum, Fintype.card_sum, Fintype.card_sum]
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr eSwap,
    Fintype.card_congr eDiag, Fintype.card_fin] at hcard
  cases m with
  | zero => simp at hcard ⊢
  | succ k =>
    have hswap : Fintype.card {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} =
        Fintype.card {p : Fin (k + 1) × Fin (k + 1) // p.2 < p.1} :=
      Fintype.card_congr eSwap
    have hsq : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    have hmul : 2 * Fintype.card {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} =
        (k + 1) * k := by
      omega
    rw [Nat.add_sub_cancel_right]
    exact (Nat.div_eq_of_eq_mul_left zero_lt_two (by omega)).symm

end ColPairHadamard
end Matrix

/-! ### 2. Evolution operator matrices and Hadamard characterizations -/

namespace EvolutionAlgebra

section HadamardMul
variable {ι R A : Type*} [Fintype ι] [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Coordinatewise Hadamard multiplication `x ⊙ y = ∑ j, (x_j * y_j) • b j` relative to a
finite basis `b`. -/
@[expose] public noncomputable def hadamardMul (b : Module.Basis ι R A) (x y : A) : A :=
  ∑ j : ι, (b.repr x j * b.repr y j) • b j

/-- Definitional unfolding of `EvolutionAlgebra.hadamardMul`. -/
public theorem hadamardMul_def (b : Module.Basis ι R A) (x y : A) :
    hadamardMul b x y = ∑ j : ι, (b.repr x j * b.repr y j) • b j := rfl

@[simp, grind =] public theorem repr_hadamardMul (b : Module.Basis ι R A) (x y : A) (j : ι) :
    b.repr (hadamardMul b x y) j = b.repr x j * b.repr y j := by
  classical
  rw [hadamardMul_def, map_sum]
  change Finsupp.applyAddHom j (∑ k : ι, b.repr ((b.repr x k * b.repr y k) • b k)) = _
  rw [map_sum, Finset.sum_eq_single j]
  · simp [Module.Basis.repr_self]
  · intro k _ hkj
    simp only [Finsupp.applyAddHom_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    exact Finsupp.single_eq_of_ne hkj.symm
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Commutative diagram relating algebra multiplication, coordinatewise Hadamard multiplication,
and the evolution operator: `evolutionOp b (hadamardMul b x y) = x * y`. -/
public theorem evolutionOp_hadamardMul [IsScalarTower R A A] [SMulCommClass R A A]
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b) (x y : A) :
    evolutionOp b (hadamardMul b x y) = x * y := by
  classical
  rw [hadamardMul_def, map_sum]
  have hsum : ∀ j : ι, evolutionOp b ((b.repr x j * b.repr y j) • b j) =
      (b.repr x j * b.repr y j) • (b j * b j) := fun j ↦ by
    rw [map_smul, evolutionOp_basis]
  simp_rw [hsum]
  rw [hb.mul_eq_sum_repr]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hnj ↦ by
    rw [show b.repr x j = 0 by simpa [Finsupp.mem_support_iff] using hnj,
      zero_mul, zero_smul]).symm

end HadamardMul

section OpMatrixAndHadamard
variable {ι R A : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
  [NonUnitalNonAssocRing A] [Module R A]

/-- The matrix `M_b(L_b)` of the evolution operator associated with a finite basis `b`, whose
`j`-th column gives the coordinates of `b j * b j` in `b`. -/
@[expose] public noncomputable def opMatrix (b : Module.Basis ι R A) : Matrix ι ι R :=
  LinearMap.toMatrix b b (evolutionOp b)

/-- Definitional unfolding of `EvolutionAlgebra.opMatrix`. -/
public theorem opMatrix_def (b : Module.Basis ι R A) :
    opMatrix b = LinearMap.toMatrix b b (evolutionOp b) := rfl

@[simp, grind =] public theorem opMatrix_apply (b : Module.Basis ι R A) (i j : ι) :
    opMatrix b i j = b.repr (b j * b j) i := by
  rw [opMatrix_def, LinearMap.toMatrix_apply, evolutionOp_basis]

/-- `opMatrix b` is the transpose of `structureMatrix b`. -/
public theorem opMatrix_eq_structureMatrix_transpose (b : Module.Basis ι R A) :
    opMatrix b = (structureMatrix b)ᵀ := by
  ext i j
  rw [opMatrix_apply, Matrix.transpose_apply, structureMatrix_apply]

/-- Expansion of `b j * b j` in terms of column `j` of `opMatrix b`. -/
public theorem mul_self_eq_sum_opMatrix (b : Module.Basis ι R A) (j : ι) :
    b j * b j = ∑ i : ι, opMatrix b i j • b i := by
  simp [opMatrix_apply]

/-- For `OfMatrix ω`, `opMatrix (stdBasis ω) = ωᵀ`. -/
@[simp] public theorem opMatrix_stdBasis (ω : Matrix ι ι R) :
    opMatrix (stdBasis ω) = ωᵀ := by
  rw [opMatrix_eq_structureMatrix_transpose, structureMatrix_stdBasis]

section NaturalBasisOpMatrix
variable [IsScalarTower R A A] [SMulCommClass R A A]

/-- Matrix-vector form of multiplication in a natural basis:
`b.repr (x * y) = (opMatrix b) *ᵥ (b.repr x * b.repr y)`. -/
public theorem repr_mul_eq_opMatrix_mulVec {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (x y : A) :
    b.repr (x * y) = (opMatrix b) *ᵥ (b.repr x * b.repr y) := by
  ext i
  rw [← evolutionOp_hadamardMul hb x y, opMatrix_def, ← LinearMap.toMatrix_mulVec_repr b b]
  congr 1
  ext j
  simp

/-- Column-matrix Hadamard form of multiplication in a natural basis:
`(x * y)_b = A * (x_b ⊙ y_b)`. -/
public theorem col_repr_mul_eq_opMatrix_mul_hadamard {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) (x y : A) :
    Matrix.replicateCol (Fin 1) (⇑(b.repr (x * y))) =
      opMatrix b * (Matrix.replicateCol (Fin 1) (⇑(b.repr x)) ⊙
        Matrix.replicateCol (Fin 1) (⇑(b.repr y))) := by
  ext i j
  have h := congrFun (repr_mul_eq_opMatrix_mulVec hb x y) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

private lemma repr_map_mul_map_basis {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (g : A →ₗ[R] A) (i j r : ι) :
    b.repr (g (b i) * g (b j)) r =
      ∑ k : ι, opMatrix b r k * (LinearMap.toMatrix b b g k i * LinearMap.toMatrix b b g k j) := by
  rw [repr_mul_eq_opMatrix_mulVec hb]
  simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, LinearMap.toMatrix_apply]

/-- Matrix characterization of algebra endomorphisms of an evolution algebra: a linear map
`g : A →ₗ[R] A` preserves multiplication iff `A * (G * G) = 0` and `A * G^{(2)} = G * A`, where
`A = opMatrix b` and `G = LinearMap.toMatrix b b g`. -/
public theorem forall_map_mul_iff_opMatrix_hadamard [LinearOrder ι] {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) (g : A →ₗ[R] A) :
    (∀ x y : A, g (x * y) = g x * g y) ↔
      opMatrix b * Matrix.colPairHadamard (LinearMap.toMatrix b b g)
          (LinearMap.toMatrix b b g) = 0 ∧
        opMatrix b * Matrix.entrywisePow (LinearMap.toMatrix b b g) 2 =
          LinearMap.toMatrix b b g * opMatrix b := by
  set G := LinearMap.toMatrix b b g
  have hpair : ∀ i j : ι,
      (∀ r : ι, (∑ k : ι, opMatrix b r k * (G k i * G k j)) = 0) ↔ g (b i) * g (b j) = 0 := by
    intro i j
    rw [← b.repr.map_eq_zero_iff]
    simp_rw [Finsupp.ext_iff, Finsupp.zero_apply, repr_map_mul_map_basis hb g i j]
    rfl
  have hsq : opMatrix b * Matrix.entrywisePow G 2 = G * opMatrix b ↔
      ∀ j : ι, g (b j * b j) = g (b j) * g (b j) := by
    constructor
    · intro h j
      apply b.repr.injective
      ext r
      have hr := congrFun (congrFun h r) j
      rw [repr_map_mul_map_basis hb g j j r]
      have hLHS : (opMatrix b * Matrix.entrywisePow G 2) r j =
          ∑ k : ι, opMatrix b r k * (G k j * G k j) := by
        simp [Matrix.mul_apply, sq]
      have hRHS : (G * opMatrix b) r j = b.repr (g (b j * b j)) r := by
        rw [mul_self_eq_sum_opMatrix b j, map_sum, map_sum]
        simp [Matrix.mul_apply, G, LinearMap.toMatrix_apply, mul_comm]
      exact (hLHS ▸ hRHS ▸ hr).symm
    · intro h
      ext r j
      have hr := congrArg (fun z ↦ b.repr z r) (h j)
      rw [repr_map_mul_map_basis hb g j j r] at hr
      have hLHS : (opMatrix b * Matrix.entrywisePow G 2) r j =
          ∑ k : ι, opMatrix b r k * (G k j * G k j) := by
        simp [Matrix.mul_apply, sq]
      have hRHS : (G * opMatrix b) r j = b.repr (g (b j * b j)) r := by
        rw [mul_self_eq_sum_opMatrix b j, map_sum, map_sum]
        simp [Matrix.mul_apply, G, LinearMap.toMatrix_apply, mul_comm]
      rw [hLHS, hRHS, hr]
  constructor
  · intro hg
    refine ⟨?_, hsq.mpr fun j ↦ hg (b j) (b j)⟩
    ext r p
    rw [Matrix.zero_apply, Matrix.mul_apply]
    simp_rw [Matrix.colPairHadamard_apply]
    exact (hpair p.1.1 p.1.2).mpr
      (by rw [← hg, (isNaturalBasis_iff b).mp hb p.1.1 p.1.2 (ne_of_lt p.2), map_zero]) r
  · rintro ⟨hcol, hdiag⟩ x y
    have hbasis : ∀ i j : ι, g (b i * b j) = g (b i) * g (b j) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [(isNaturalBasis_iff b).mp hb i j (ne_of_lt hij), map_zero]
        symm
        refine (hpair i j).mp fun r ↦ ?_
        have hr := congrFun (congrFun hcol r) ⟨(i, j), hij⟩
        simpa [Matrix.mul_apply] using hr
      · exact hsq.mp hdiag i
      · rw [hb.comm (b i) (b j), (isNaturalBasis_iff b).mp hb j i (ne_of_lt hji), map_zero]
        symm
        refine (hpair i j).mp fun r ↦ ?_
        have hr := congrFun (congrFun hcol r) ⟨(j, i), hji⟩
        simpa [Matrix.mul_apply, mul_comm] using hr
    have hx : x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
    have hy : y = ∑ j : ι, b.repr y j • b j := (b.sum_repr y).symm
    calc g (x * y)
        = g ((∑ i : ι, b.repr x i • b i) * (∑ j : ι, b.repr y j • b j)) := by rw [← hx, ← hy]
      _ = ∑ i : ι, ∑ j : ι, (b.repr x i * b.repr y j) • g (b i * b j) := by
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul]
      _ = ∑ i : ι, ∑ j : ι, (b.repr x i * b.repr y j) • (g (b i) * g (b j)) := by
          simp_rw [hbasis]
      _ = (∑ i : ι, b.repr x i • g (b i)) * (∑ j : ι, b.repr y j • g (b j)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = g x * g y := by
          have hgx : ∑ i : ι, b.repr x i • g (b i) = g x := by
            simp_rw [← map_smul, ← map_sum, ← hx]
          have hgy : ∑ j : ι, b.repr y j • g (b j) = g y := by
            simp_rw [← map_smul, ← map_sum, ← hy]
          rw [hgx, hgy]

/-- A basis `b'` of an evolution algebra with natural basis `b` is a natural basis if and only if
`opMatrix b * Matrix.colPairHadamard G G = 0`, where `G = b.toMatrix b'`. -/
public theorem isNaturalBasis_iff_opMatrix_colPairHadamard [LinearOrder ι]
    {b : Module.Basis ι R A} (hb : IsNaturalBasis b) (b' : Module.Basis ι R A) :
    IsNaturalBasis b' ↔
      opMatrix b * Matrix.colPairHadamard (b.toMatrix b') (b.toMatrix b') = 0 := by
  let g : A →ₗ[R] A := b.constr R b'
  have hG : LinearMap.toMatrix b b g = b.toMatrix b' := by
    rw [LinearMap.toMatrix_eq_basisToMatrix]
    congr 1
    ext i
    simp [g]
  constructor
  · intro hb'
    ext r p
    rw [Matrix.zero_apply, Matrix.mul_apply]
    simp_rw [Matrix.colPairHadamard_apply, ← hG]
    have hmul : g (b p.1.1) * g (b p.1.2) = 0 := by
      simp only [g, Module.Basis.constr_basis]
      exact (isNaturalBasis_iff b').mp hb' p.1.1 p.1.2 (ne_of_lt p.2)
    have hrepr := congrArg (fun z ↦ b.repr z r) hmul
    rw [repr_map_mul_map_basis hb g p.1.1 p.1.2 r, map_zero, Finsupp.zero_apply] at hrepr
    exact hrepr
  · intro hcol i j hij
    have hpair_zero : ∀ u v : ι, u < v → b' u * b' v = 0 := fun u v huv ↦ by
      apply b.repr.injective
      ext r
      rw [map_zero, Finsupp.zero_apply]
      have hgb : g (b u) = b' u := Module.Basis.constr_basis b R b' u
      have hgbv : g (b v) = b' v := Module.Basis.constr_basis b R b' v
      rw [← hgb, ← hgbv, repr_map_mul_map_basis hb g u v r, hG]
      have hr := congrFun (congrFun hcol r) ⟨(u, v), huv⟩
      simpa [Matrix.mul_apply] using hr
    rcases lt_trichotomy i j with h | h | h
    · exact hpair_zero i j h
    · exact absurd h hij
    · rw [hb.comm]
      exact hpair_zero j i h

private lemma toMatrix_cross_evolutionOp {b : Module.Basis ι R A} (hb : IsNaturalBasis b)
    (b' : Module.Basis ι R A) :
    LinearMap.toMatrix b' b (evolutionOp b') =
      opMatrix b * Matrix.entrywisePow (b.toMatrix b') 2 := by
  ext i j
  rw [LinearMap.toMatrix_apply, evolutionOp_basis, Matrix.mul_apply]
  have hsq : b' j * b' j = ∑ k : ι, (b.toMatrix b' k j ^ 2) • (b k * b k) := by
    have hbj : b' j = ∑ k : ι, b.toMatrix b' k j • b k := (b.sum_toMatrix_smul_self b' j).symm
    conv_lhs => rw [hbj]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    · intro l _ hlk
      rw [smul_mul_assoc, mul_smul_comm, (isNaturalBasis_iff b).mp hb k l hlk.symm,
        smul_zero, smul_zero]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  change (b.coord i) (b' j * b' j) = _
  rw [hsq, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [opMatrix_apply, mul_comm]

/-- For any two bases `b, b'` with `b` natural and `G = b.toMatrix b'`, the structure matrix of
`b'` satisfies `opMatrix b' = G⁻¹ * opMatrix b * Matrix.entrywisePow G 2`. -/
theorem opMatrix_eq_inv_mul_opMatrix_mul_entrywisePow {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) (b' : Module.Basis ι R A) :
    opMatrix b' =
      (b.toMatrix b')⁻¹ * opMatrix b * Matrix.entrywisePow (b.toMatrix b') 2 := by
  have hinv : (b.toMatrix b')⁻¹ = b'.toMatrix b :=
    Matrix.inv_eq_right_inv (Module.Basis.toMatrix_mul_toMatrix_flip b b')
  rw [opMatrix_def, ← basis_toMatrix_mul_linearMap_toMatrix b' b' b (evolutionOp b'),
    toMatrix_cross_evolutionOp hb b', hinv, Matrix.mul_assoc]

/-- For any two bases `b, b'` with `b` natural and `G = b.toMatrix b'`, the matrix of
`evolutionOp b'` in basis `b` is `opMatrix b * Matrix.entrywisePow G 2 * G⁻¹`. -/
theorem toMatrix_evolutionOp_eq_opMatrix_mul_entrywisePow_mul_inv {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) (b' : Module.Basis ι R A) :
    LinearMap.toMatrix b b (evolutionOp b') =
      opMatrix b * Matrix.entrywisePow (b.toMatrix b') 2 * (b.toMatrix b')⁻¹ := by
  have hinv : (b.toMatrix b')⁻¹ = b'.toMatrix b :=
    Matrix.inv_eq_right_inv (Module.Basis.toMatrix_mul_toMatrix_flip b b')
  rw [← linearMap_toMatrix_mul_basis_toMatrix b b' b (evolutionOp b'),
    toMatrix_cross_evolutionOp hb b', hinv]

/-- Two bases `b, b'` (with `b` natural and `G = b.toMatrix b'`) define the same evolution operator
if and only if `opMatrix b * G = opMatrix b * Matrix.entrywisePow G 2`. -/
theorem evolutionOp_eq_iff_opMatrix_mul_eq_mul_entrywisePow {b : Module.Basis ι R A}
    (hb : IsNaturalBasis b) (b' : Module.Basis ι R A) :
    evolutionOp b' = evolutionOp b ↔
      opMatrix b * b.toMatrix b' = opMatrix b * Matrix.entrywisePow (b.toMatrix b') 2 := by
  rw [← (LinearMap.toMatrix b b).injective.eq_iff, ← opMatrix_def b,
    toMatrix_evolutionOp_eq_opMatrix_mul_entrywisePow_mul_inv hb b']
  have hmul : b.toMatrix b' * b'.toMatrix b = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b b'
  have hinv : (b.toMatrix b')⁻¹ = b'.toMatrix b := Matrix.inv_eq_right_inv hmul
  rw [hinv]
  constructor
  · intro h
    calc opMatrix b * b.toMatrix b'
        = (opMatrix b * Matrix.entrywisePow (b.toMatrix b') 2 * b'.toMatrix b) *
            b.toMatrix b' := by
          rw [h]
      _ = opMatrix b * Matrix.entrywisePow (b.toMatrix b') 2 *
            (b'.toMatrix b * b.toMatrix b') := by
          simp only [Matrix.mul_assoc]
      _ = opMatrix b * Matrix.entrywisePow (b.toMatrix b') 2 := by
          rw [Module.Basis.toMatrix_mul_toMatrix_flip b' b, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, hmul, Matrix.mul_one]

end NaturalBasisOpMatrix

/-- Transporting a natural basis `b` along an algebra automorphism `g` preserves `opMatrix`:
`opMatrix (b.map (NonAssocAlgebra.toLinearEquiv g)) = opMatrix b`. -/
theorem opMatrix_map_algEquiv (b : Module.Basis ι R A) (g : A ≃ₙₐ[R] A) :
    opMatrix (b.map (NonAssocAlgebra.toLinearEquiv g)) = opMatrix b := by
  ext i j
  simp only [opMatrix_apply, Module.Basis.map_apply, NonAssocAlgebra.toLinearEquiv_apply,
    ← map_mul g, Module.Basis.map_repr, LinearEquiv.trans_apply,
    NonAssocAlgebra.toLinearEquiv_symm_apply, NonUnitalAlgEquiv.symm_apply_apply]

/-- For an algebra automorphism `g` with matrix
`G = LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap`, the evolution operator
of `b' = b.map (NonAssocAlgebra.toLinearEquiv g)` has matrix `G * opMatrix b * G⁻¹` in basis `b`. -/
theorem toMatrix_evolutionOp_map_algEquiv (b : Module.Basis ι R A) (g : A ≃ₙₐ[R] A) :
    LinearMap.toMatrix b b (evolutionOp (b.map (NonAssocAlgebra.toLinearEquiv g))) =
      LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap * opMatrix b *
        (LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap)⁻¹ := by
  let b' := b.map (NonAssocAlgebra.toLinearEquiv g)
  have hG : b.toMatrix b' =
      LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap := by
    ext i j
    simp [b', Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  have hinv : (b.toMatrix b')⁻¹ = b'.toMatrix b :=
    Matrix.inv_eq_right_inv (Module.Basis.toMatrix_mul_toMatrix_flip b b')
  rw [← hG, hinv, ← opMatrix_map_algEquiv b g]
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
    b b' b b' (evolutionOp b')).symm

/-- For an algebra automorphism `g`, the evolution operator of `b.map g` coincides with
`evolutionOp b` iff `opMatrix b` commutes with
`LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap`. -/
theorem evolutionOp_map_algEquiv_eq_iff (b : Module.Basis ι R A) (g : A ≃ₙₐ[R] A) :
    evolutionOp (b.map (NonAssocAlgebra.toLinearEquiv g)) = evolutionOp b ↔
      opMatrix b * LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap =
        LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap * opMatrix b := by
  let b' := b.map (NonAssocAlgebra.toLinearEquiv g)
  have hG : b.toMatrix b' =
      LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap := by
    ext i j
    simp [b', Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  have hmul₁ : b.toMatrix b' * b'.toMatrix b = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b b'
  have hmul₂ : b'.toMatrix b * b.toMatrix b' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b' b
  have hinv : (b.toMatrix b')⁻¹ = b'.toMatrix b := Matrix.inv_eq_right_inv hmul₁
  rw [← (LinearMap.toMatrix b b).injective.eq_iff, ← opMatrix_def b,
    toMatrix_evolutionOp_map_algEquiv b g, ← hG, hinv]
  constructor
  · intro h
    calc opMatrix b * b.toMatrix b'
        = (b.toMatrix b' * opMatrix b * b'.toMatrix b) * b.toMatrix b' := by rw [h]
      _ = b.toMatrix b' * opMatrix b * (b'.toMatrix b * b.toMatrix b') := by
          simp only [Matrix.mul_assoc]
      _ = b.toMatrix b' * opMatrix b := by rw [hmul₂, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, hmul₁, Matrix.mul_one]

private lemma toMatrix_algEquiv_pow (b : Module.Basis ι R A) (g : A ≃ₙₐ[R] A) :
    ∀ n : ℕ,
      LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv (g ^ n)).toLinearMap =
        (LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap) ^ n
  | 0 => by
    have hid : (NonAssocAlgebra.toLinearEquiv (g ^ 0)).toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hid, LinearMap.toMatrix_id, pow_zero]
  | n + 1 => by
    have hcomp : (NonAssocAlgebra.toLinearEquiv (g ^ (n + 1))).toLinearMap =
        (NonAssocAlgebra.toLinearEquiv (g ^ n)).toLinearMap.comp
          (NonAssocAlgebra.toLinearEquiv g).toLinearMap := by
      ext x
      rw [pow_succ]
      rfl
    conv_rhs => rw [pow_succ]
    rw [hcomp, LinearMap.toMatrix_comp b b b, toMatrix_algEquiv_pow b g n]

private lemma toMatrix_algEquiv_zpow (b : Module.Basis ι R A) (g : A ≃ₙₐ[R] A) :
    ∀ n : ℤ,
      LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv (g ^ n)).toLinearMap =
        (LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap) ^ n
  | (n : ℕ) => by
    rw [zpow_natCast, zpow_natCast, toMatrix_algEquiv_pow b g n]
  | Int.negSucc n => by
    conv_rhs => rw [Int.negSucc_eq, ← Nat.cast_succ, Matrix.zpow_neg_natCast]
    conv_lhs => rw [zpow_negSucc]
    have hmul_eq :
        LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv ((g ^ (n + 1))⁻¹)).toLinearMap *
          LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv (g ^ (n + 1))).toLinearMap = 1 := by
      rw [← LinearMap.toMatrix_comp b b b]
      have hcomp : (NonAssocAlgebra.toLinearEquiv ((g ^ (n + 1))⁻¹)).toLinearMap.comp
          (NonAssocAlgebra.toLinearEquiv (g ^ (n + 1))).toLinearMap = LinearMap.id := by
        ext x
        change ((g ^ (n + 1))⁻¹ * (g ^ (n + 1))) x = x
        rw [inv_mul_cancel, NonUnitalAlgEquiv.one_apply]
      rw [hcomp, LinearMap.toMatrix_id]
    rw [toMatrix_algEquiv_pow b g (n + 1)] at hmul_eq
    exact (Matrix.inv_eq_left_inv hmul_eq).symm

/-- For any integer `n : ℤ` and algebra automorphism `g`, the evolution operator of `b.map (g ^ n)`
has matrix `G ^ n * opMatrix b * G ^ (-n)` in basis `b`. -/
theorem toMatrix_evolutionOp_map_algEquiv_zpow (b : Module.Basis ι R A) (g : A ≃ₙₐ[R] A)
    (n : ℤ) :
    LinearMap.toMatrix b b (evolutionOp (b.map (NonAssocAlgebra.toLinearEquiv (g ^ n)))) =
      (LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap) ^ n * opMatrix b *
        (LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap) ^ (-n) := by
  have hunit : IsUnit (LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap) := by
    refine ⟨⟨LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g).toLinearMap,
      LinearMap.toMatrix b b (NonAssocAlgebra.toLinearEquiv g⁻¹).toLinearMap, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix_comp b b b]
      have hcomp : (NonAssocAlgebra.toLinearEquiv g).toLinearMap.comp
          (NonAssocAlgebra.toLinearEquiv g⁻¹).toLinearMap = LinearMap.id := by
        ext x; change (g * g⁻¹) x = x; rw [mul_inv_cancel, NonUnitalAlgEquiv.one_apply]
      rw [hcomp, LinearMap.toMatrix_id]
    · rw [← LinearMap.toMatrix_comp b b b]
      have hcomp : (NonAssocAlgebra.toLinearEquiv g⁻¹).toLinearMap.comp
          (NonAssocAlgebra.toLinearEquiv g).toLinearMap = LinearMap.id := by
        ext x; change (g⁻¹ * g) x = x; rw [inv_mul_cancel, NonUnitalAlgEquiv.one_apply]
      rw [hcomp, LinearMap.toMatrix_id]
  rw [toMatrix_evolutionOp_map_algEquiv b (g ^ n), toMatrix_algEquiv_zpow b g n,
    Matrix.zpow_neg ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

end OpMatrixAndHadamard
end EvolutionAlgebra
