module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Symmetric–Exterior Decomposition of Asai Tensor Operators

Unramified and local algebraic theory of the twisted tensor (Asai) representations
$\mathrm{Asai}^{\pm}$ of ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n) =
(\mathrm{GL}_n(C) \times \mathrm{GL}_n(C)) \rtimes \mathrm{Gal}(E/F)$ on the matrix space
$\mathrm{Mat}_{n \times n}(C) \cong C^n \otimes_C C^n$ and their untwisted base-change
decomposition into symmetric and exterior squares following Cartier (1979) and Goldberg (1994).

Over a commutative ring $C$ with $2 \in C^\times$, $\mathrm{Mat}_{n \times n}(C)$ splits as the
internal direct sum of the symmetric submodule $\mathcal{S}^+_n(C) = \{X \mid X^\top = X\}$ of free
rank $n(n + 1)/2$ and the skew-symmetric submodule $\mathcal{S}^-_n(C) = \{X \mid X^\top = -X\}$ of
free rank $n(n - 1)/2$. On an untwisted $\mathrm{GL}_n(F_v)$-lift $(g, g)$, the operator
$\mathrm{Asai}^+(g, g)(X) = g X^\top g^\top$ preserves both summands, acting as $+\mathrm{Sym}^2(g)$
on $\mathcal{S}^+_n(C)$ and $-\Lambda^2(g)$ on $\mathcal{S}^-_n(C)$, yielding the unconditional
polynomial Euler factorization
$$
  \det(1 - X \cdot \mathrm{Asai}^+(\mathrm{diag}(d), \mathrm{diag}(d)))
  = P_{\mathrm{Sym}^2}(d)(X) \cdot P_{\Lambda^2}(d)(-X),
$$
its $\mathrm{Asai}^-$ counterpart, and their Rankin–Selberg base-change product identity, together
with rational and complex witnesses and sharpness counterexamples in characteristic $2$ and for
twisted pairs $g_1 \neq g_2$.

## Main declarations

- `AsaiTensorFactorization.SymmetricExteriorSplit.symmMatSubmodule`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.skewMatSubmodule`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.symmProj`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.skewProj`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.isCompl_symmMatSubmodule_skewMatSubmodule`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.symmSkewDirectSumEquiv`
- `AsaiTensorFactorization.SymmetricExteriorSplit.offDiagPairs`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.symmBasis`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.skewBasis`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.card_offDiagPairs`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.symm_add_skew_card_eq_sq`
- `AsaiTensorFactorization.SymmetricExteriorSplit.tensorPairEnd`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.asaiPlusEnd`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.asaiMinusEnd`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.symmSquareEnd`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.extSquareEnd`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.conj_asaiPlusEnd_untwisted`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.conj_asaiMinusEnd_untwisted`
- `AsaiTensorFactorization.SymmetricExteriorSplit.eulerDetPoly`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.symmSqPoly`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.extSqPoly`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.eulerDetPoly_asaiPlus_diagonal`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.eulerDetPoly_asaiMinus_diagonal`,
  `AsaiTensorFactorization.SymmetricExteriorSplit.asaiPlus_mul_asaiMinus_diagonal_eq_prod`
-/

@[expose] public section

namespace AsaiTensorFactorization.SymmetricExteriorSplit

open Matrix Polynomial

/-! ### 1. Symmetric and Skew-Symmetric Matrix Submodules and Idempotent Projections -/

section Submodules

variable (n : ℕ) (C : Type*) [CommRing C]

/-- The $C$-submodule $\mathcal{S}^+_n(C) = \{X \in \mathrm{Mat}_{n \times n}(C) \mid X^\top = X\}$
of symmetric $n \times n$ matrices over a commutative ring $C$. -/
def symmMatSubmodule : Submodule C (Matrix (Fin n) (Fin n) C) where
  carrier := {X | X.transpose = X}
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose = X + Y
    rw [transpose_add, hX, hY]
  zero_mem' := transpose_zero
  smul_mem' c {X} hX := by
    change (c • X).transpose = c • X
    rw [transpose_smul, hX]

/-- The $C$-submodule $\mathcal{S}^-_n(C) = \{X \in \mathrm{Mat}_{n \times n}(C) \mid X^\top = -X\}$
of skew-symmetric $n \times n$ matrices over a commutative ring $C$. -/
def skewMatSubmodule : Submodule C (Matrix (Fin n) (Fin n) C) where
  carrier := {X | X.transpose = -X}
  add_mem' {X Y} hX hY := by
    change (X + Y).transpose = -(X + Y)
    rw [transpose_add, hX, hY, neg_add]
  zero_mem' := by
    change (0 : Matrix (Fin n) (Fin n) C).transpose = -0
    rw [transpose_zero, neg_zero]
  smul_mem' c {X} hX := by
    change (c • X).transpose = -(c • X)
    rw [transpose_smul, hX, smul_neg]

variable {n C}

/-- Membership in `symmMatSubmodule` is equality with the matrix transpose. -/
@[simp, grind =]
theorem mem_symmMatSubmodule {X : Matrix (Fin n) (Fin n) C} :
    X ∈ symmMatSubmodule n C ↔ X.transpose = X :=
  Iff.rfl

/-- Membership in `symmMatSubmodule` coincides with `Matrix.IsSymm`. -/
theorem mem_symmMatSubmodule_iff_isSymm {X : Matrix (Fin n) (Fin n) C} :
    X ∈ symmMatSubmodule n C ↔ X.IsSymm :=
  Iff.rfl

/-- Entrywise characterization of symmetric matrices in `symmMatSubmodule`. -/
theorem mem_symmMatSubmodule_iff_apply {X : Matrix (Fin n) (Fin n) C} :
    X ∈ symmMatSubmodule n C ↔ ∀ i j : Fin n, X j i = X i j := by
  rw [mem_symmMatSubmodule, ← Matrix.ext_iff]
  rfl

/-- Membership in `skewMatSubmodule` is equality of the transpose with the negation. -/
@[simp, grind =]
theorem mem_skewMatSubmodule {X : Matrix (Fin n) (Fin n) C} :
    X ∈ skewMatSubmodule n C ↔ X.transpose = -X :=
  Iff.rfl

/-- Entrywise characterization of skew-symmetric matrices in `skewMatSubmodule`. -/
theorem mem_skewMatSubmodule_iff_apply {X : Matrix (Fin n) (Fin n) C} :
    X ∈ skewMatSubmodule n C ↔ ∀ i j : Fin n, X j i = -X i j := by
  rw [mem_skewMatSubmodule, ← Matrix.ext_iff]
  rfl

/-- Over a commutative ring in which $2$ is invertible, every skew-symmetric matrix has zero
diagonal entries. -/
theorem diag_eq_zero_of_mem_skewMatSubmodule [Invertible (2 : C)]
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ skewMatSubmodule n C) (i : Fin n) :
    X i i = 0 := by
  have h1 : X i i = -X i i := (mem_skewMatSubmodule_iff_apply.mp hX) i i
  have h2 : (2 : C) * X i i = 0 := by
    calc
      (2 : C) * X i i = X i i + X i i := two_mul (X i i)
      _ = X i i + (-X i i) := by nth_rw 2 [h1]
      _ = 0 := add_neg_cancel (X i i)
  calc
    X i i = (⅟(2 : C) * (2 : C)) * X i i := by rw [invOf_mul_self, one_mul]
    _ = ⅟(2 : C) * ((2 : C) * X i i) := mul_assoc _ _ _
    _ = 0 := by rw [h2, mul_zero]

end Submodules

section Projections

variable (n : ℕ) (C : Type*) [CommRing C] [Invertible (2 : C)]

/-- The $C$-linear symmetrization projection $P^+_n(X) = \frac{1}{2}(X + X^\top)$ on
$\mathrm{Mat}_{n \times n}(C)$ when $2$ is invertible in $C$. -/
def symmProj : Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun X := (⅟(2 : C)) • (X + X.transpose)
  map_add' X Y := by
    rw [transpose_add, add_add_add_comm, smul_add]
  map_smul' c X := by
    rw [transpose_smul, ← smul_add, smul_comm, RingHom.id_apply]

/-- The $C$-linear skew-symmetrization projection $P^-_n(X) = \frac{1}{2}(X - X^\top)$ on
$\mathrm{Mat}_{n \times n}(C)$ when $2$ is invertible in $C$. -/
def skewProj : Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun X := (⅟(2 : C)) • (X - X.transpose)
  map_add' X Y := by
    rw [transpose_add, add_sub_add_comm, smul_add]
  map_smul' c X := by
    rw [transpose_smul, ← smul_sub, smul_comm, RingHom.id_apply]

variable {n C}

/-- Evaluation formula for `symmProj`. -/
@[simp, grind =]
theorem symmProj_apply (X : Matrix (Fin n) (Fin n) C) :
    symmProj n C X = (⅟(2 : C)) • (X + X.transpose) :=
  rfl

/-- Evaluation formula for `skewProj`. -/
@[simp, grind =]
theorem skewProj_apply (X : Matrix (Fin n) (Fin n) C) :
    skewProj n C X = (⅟(2 : C)) • (X - X.transpose) :=
  rfl

/-- Resolution of the identity $P^+_n(X) + P^-_n(X) = X$ on $\mathrm{Mat}_{n \times n}(C)$. -/
theorem symmProj_add_skewProj (X : Matrix (Fin n) (Fin n) C) :
    symmProj n C X + skewProj n C X = X := by
  rw [symmProj_apply, skewProj_apply, ← smul_add]
  have hsum : X + X.transpose + (X - X.transpose) = (2 : C) • X := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul, invOf_mul_self, one_smul]

/-- Difference identity $P^+_n(X) - P^-_n(X) = X^\top$ recovering matrix transposition. -/
theorem symmProj_sub_skewProj (X : Matrix (Fin n) (Fin n) C) :
    symmProj n C X - skewProj n C X = X.transpose := by
  rw [symmProj_apply, skewProj_apply, ← smul_sub]
  have hdiff : X + X.transpose - (X - X.transpose) = (2 : C) • X.transpose := by
    rw [two_smul]
    abel
  rw [hdiff, smul_smul, invOf_mul_self, one_smul]

/-- The image of any matrix under `symmProj` lies in `symmMatSubmodule`. -/
theorem symmProj_mem (X : Matrix (Fin n) (Fin n) C) :
    symmProj n C X ∈ symmMatSubmodule n C := by
  rw [mem_symmMatSubmodule, symmProj_apply, transpose_smul, transpose_add, transpose_transpose,
    add_comm]

/-- The image of any matrix under `skewProj` lies in `skewMatSubmodule`. -/
theorem skewProj_mem (X : Matrix (Fin n) (Fin n) C) :
    skewProj n C X ∈ skewMatSubmodule n C := by
  rw [mem_skewMatSubmodule, skewProj_apply, transpose_smul, transpose_sub, transpose_transpose,
    ← smul_neg, neg_sub]

/-- `symmProj` fixes every symmetric matrix. -/
theorem symmProj_eq_self_of_mem {X : Matrix (Fin n) (Fin n) C}
    (hX : X ∈ symmMatSubmodule n C) : symmProj n C X = X := by
  rw [symmProj_apply, mem_symmMatSubmodule.mp hX, ← two_smul C X, smul_smul, invOf_mul_self,
    one_smul]

/-- `skewProj` annihilates every symmetric matrix. -/
theorem skewProj_eq_zero_of_mem_symm {X : Matrix (Fin n) (Fin n) C}
    (hX : X ∈ symmMatSubmodule n C) : skewProj n C X = 0 := by
  rw [skewProj_apply, mem_symmMatSubmodule.mp hX, sub_self, smul_zero]

/-- `skewProj` fixes every skew-symmetric matrix. -/
theorem skewProj_eq_self_of_mem {X : Matrix (Fin n) (Fin n) C}
    (hX : X ∈ skewMatSubmodule n C) : skewProj n C X = X := by
  rw [skewProj_apply, mem_skewMatSubmodule.mp hX, sub_neg_eq_add, ← two_smul C X, smul_smul,
    invOf_mul_self, one_smul]

/-- `symmProj` annihilates every skew-symmetric matrix. -/
theorem symmProj_eq_zero_of_mem_skew {X : Matrix (Fin n) (Fin n) C}
    (hX : X ∈ skewMatSubmodule n C) : symmProj n C X = 0 := by
  rw [symmProj_apply, mem_skewMatSubmodule.mp hX, add_neg_cancel, smul_zero]

/-- Idempotency $P^+_n \circ P^+_n = P^+_n$ of the symmetric projection. -/
@[simp]
theorem symmProj_comp_symmProj :
    (symmProj n C).comp (symmProj n C) = symmProj n C :=
  LinearMap.ext fun X ↦ symmProj_eq_self_of_mem (symmProj_mem X)

/-- Idempotency $P^-_n \circ P^-_n = P^-_n$ of the skew-symmetric projection. -/
@[simp]
theorem skewProj_comp_skewProj :
    (skewProj n C).comp (skewProj n C) = skewProj n C :=
  LinearMap.ext fun X ↦ skewProj_eq_self_of_mem (skewProj_mem X)

/-- Mutual orthogonality $P^+_n \circ P^-_n = 0$ of the symmetric and skew-symmetric projections. -/
@[simp]
theorem symmProj_comp_skewProj :
    (symmProj n C).comp (skewProj n C) = 0 :=
  LinearMap.ext fun X ↦ symmProj_eq_zero_of_mem_skew (skewProj_mem X)

/-- Mutual orthogonality $P^-_n \circ P^+_n = 0$ of the skew-symmetric and symmetric projections. -/
@[simp]
theorem skewProj_comp_symmProj :
    (skewProj n C).comp (symmProj n C) = 0 :=
  LinearMap.ext fun X ↦ skewProj_eq_zero_of_mem_symm (symmProj_mem X)

/-- The range of `symmProj` is `symmMatSubmodule`. -/
@[simp]
theorem range_symmProj : LinearMap.range (symmProj n C) = symmMatSubmodule n C := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact symmProj_mem X
  · intro X hX
    exact ⟨X, symmProj_eq_self_of_mem hX⟩

/-- The kernel of `symmProj` is `skewMatSubmodule`. -/
@[simp]
theorem ker_symmProj : LinearMap.ker (symmProj n C) = skewMatSubmodule n C := by
  ext X
  rw [LinearMap.mem_ker]
  refine ⟨fun h0 ↦ ?_, symmProj_eq_zero_of_mem_skew⟩
  have hsum := symmProj_add_skewProj (n := n) (C := C) X
  rw [h0, zero_add] at hsum
  exact hsum ▸ skewProj_mem X

/-- The range of `skewProj` is `skewMatSubmodule`. -/
@[simp]
theorem range_skewProj : LinearMap.range (skewProj n C) = skewMatSubmodule n C := by
  apply le_antisymm
  · rintro _ ⟨X, rfl⟩
    exact skewProj_mem X
  · intro X hX
    exact ⟨X, skewProj_eq_self_of_mem hX⟩

/-- The kernel of `skewProj` is `symmMatSubmodule`. -/
@[simp]
theorem ker_skewProj : LinearMap.ker (skewProj n C) = symmMatSubmodule n C := by
  ext X
  rw [LinearMap.mem_ker]
  refine ⟨fun h0 ↦ ?_, skewProj_eq_zero_of_mem_symm⟩
  have hsum := symmProj_add_skewProj (n := n) (C := C) X
  rw [h0, add_zero] at hsum
  exact hsum ▸ symmProj_mem X

/-- When $2$ is invertible in $C$, `symmMatSubmodule` and `skewMatSubmodule` have trivial
intersection. -/
theorem disjoint_symmMatSubmodule_skewMatSubmodule :
    Disjoint (symmMatSubmodule n C) (skewMatSubmodule n C) := by
  rw [Submodule.disjoint_def]
  intro X hsymm hskew
  rw [← symmProj_eq_self_of_mem hsymm, symmProj_eq_zero_of_mem_skew hskew]

/-- When $2$ is invertible in $C$, `symmMatSubmodule` and `skewMatSubmodule` span the full matrix
space. -/
theorem codisjoint_symmMatSubmodule_skewMatSubmodule :
    Codisjoint (symmMatSubmodule n C) (skewMatSubmodule n C) := by
  rw [codisjoint_iff_le_sup]
  intro X _
  rw [← symmProj_add_skewProj (n := n) (C := C) X]
  exact Submodule.add_mem_sup (symmProj_mem X) (skewProj_mem X)

/-- Complementary direct-sum relation $\mathcal{S}^+_n(C) \oplus \mathcal{S}^-_n(C) =
\mathrm{Mat}_{n \times n}(C)$ whenever $2$ is invertible in $C$. -/
theorem isCompl_symmMatSubmodule_skewMatSubmodule :
    IsCompl (symmMatSubmodule n C) (skewMatSubmodule n C) :=
  ⟨disjoint_symmMatSubmodule_skewMatSubmodule, codisjoint_symmMatSubmodule_skewMatSubmodule⟩

variable (n C) in
/-- Explicit $C$-linear direct-sum isomorphism
$\mathrm{Mat}_{n \times n}(C) \simeq_C \mathcal{S}^+_n(C) \times \mathcal{S}^-_n(C)$ sending $X$ to
$(P^+_n(X), P^-_n(X))$ with inverse $(Y, Z) \mapsto Y + Z$. -/
def symmSkewDirectSumEquiv :
    Matrix (Fin n) (Fin n) C ≃ₗ[C] ↥(symmMatSubmodule n C) × ↥(skewMatSubmodule n C) where
  toFun X := (⟨symmProj n C X, symmProj_mem X⟩, ⟨skewProj n C X, skewProj_mem X⟩)
  map_add' X Y :=
    Prod.ext (Subtype.ext (map_add (symmProj n C) X Y))
      (Subtype.ext (map_add (skewProj n C) X Y))
  map_smul' c X :=
    Prod.ext (Subtype.ext (map_smul (symmProj n C) c X))
      (Subtype.ext (map_smul (skewProj n C) c X))
  invFun p := p.1.1 + p.2.1
  left_inv X := symmProj_add_skewProj X
  right_inv p := by
    rcases p with ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change symmProj n C (Y + Z) = Y
      rw [map_add, symmProj_eq_self_of_mem hY, symmProj_eq_zero_of_mem_skew hZ, add_zero]
    · change skewProj n C (Y + Z) = Z
      rw [map_add, skewProj_eq_zero_of_mem_symm hY, skewProj_eq_self_of_mem hZ, zero_add]

/-- Forward evaluation formula for `symmSkewDirectSumEquiv`. -/
@[simp]
theorem symmSkewDirectSumEquiv_apply (X : Matrix (Fin n) (Fin n) C) :
    symmSkewDirectSumEquiv n C X =
      (⟨symmProj n C X, symmProj_mem X⟩, ⟨skewProj n C X, skewProj_mem X⟩) :=
  rfl

/-- Inverse evaluation formula for `symmSkewDirectSumEquiv`. -/
@[simp]
theorem symmSkewDirectSumEquiv_symm_apply
    (p : ↥(symmMatSubmodule n C) × ↥(skewMatSubmodule n C)) :
    (symmSkewDirectSumEquiv n C).symm p = p.1.1 + p.2.1 :=
  rfl

end Projections

/-! ### 2. Strictly Upper-Triangular Index Set and Explicit Submodule Bases -/

section Bases

/-- Strictly upper-triangular index pairs $\{(i, j) \in \mathrm{Fin}\, n \times \mathrm{Fin}\, n
\mid i < j\}$, indexing off-diagonal symmetric and skew-symmetric basis matrices. -/
def offDiagPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)

/-- Membership in `offDiagPairs n` is strict inequality `p.1 < p.2`. -/
@[simp, grind =]
theorem mem_offDiagPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ offDiagPairs n ↔ p.1 < p.2 := by
  simp [offDiagPairs]

/-- Twice the cardinality of `offDiagPairs n` equals $n(n - 1)$. -/
theorem two_mul_card_offDiagPairs (n : ℕ) :
    2 * (offDiagPairs n).card = n * (n - 1) := by
  let lower : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  let diag : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have hlower : lower.card = (offDiagPairs n).card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
    · intro p hp
      simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact mem_offDiagPairs.mpr hp
    · intro p hp
      exact ⟨p.swap, by simp [lower, mem_offDiagPairs.mp hp], Prod.swap_swap p⟩
  have hdiag : diag.card = n := by
    refine (Finset.card_bij (fun (p : Fin n × Fin n) _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      ).trans (Fintype.card_fin n)
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext hEq (hp₁.symm.trans (hEq.trans hp₂))
    · intro i _
      exact ⟨(i, i), by simp [diag], rfl⟩
  have hdisj₁ : Disjoint (offDiagPairs n) lower := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂
    exact lt_asymm (mem_offDiagPairs.mp hp₁) hp₂
  have hdisj₂ : Disjoint (offDiagPairs n ∪ lower) diag := by
    rw [Finset.disjoint_left]
    intro p hp hpeq
    simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hpeq
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · exact (ne_of_lt (mem_offDiagPairs.mp hp₁)) hpeq
    · simp only [lower, Finset.mem_filter, Finset.mem_univ, true_and] at hp₂
      exact (ne_of_gt hp₂) hpeq
  have hunion : (offDiagPairs n ∪ lower) ∪ diag = Finset.univ := by
    ext p
    simp only [Finset.mem_union, mem_offDiagPairs, lower, diag, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hcard_univ : ((offDiagPairs n ∪ lower) ∪ diag).card = n * n := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁, hlower, hdiag,
    ← two_mul] at hcard_univ
  cases n with
  | zero => simp [offDiagPairs]
  | succ m =>
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [Nat.add_sub_cancel]
    omega

/-- Exact cardinality $\binom{n}{2} = n(n - 1)/2$ of `offDiagPairs n`. -/
@[simp]
theorem card_offDiagPairs (n : ℕ) :
    (offDiagPairs n).card = n * (n - 1) / 2 := by
  have h := two_mul_card_offDiagPairs n
  omega

/-- Dimension-partition identity $n(n + 1)/2 + n(n - 1)/2 = n^2$ for all $n \in \mathbb{N}$. -/
theorem symm_add_skew_card_eq_sq (n : ℕ) :
    n * (n + 1) / 2 + n * (n - 1) / 2 = n ^ 2 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp
    | succ m =>
      have hsub : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
      have h1 : (m + 1 + (m + 1)) * (m + 1 + (m + 1) + 1) =
          2 * ((m + 1) * (2 * m + 3)) := by ring
      have h2 : (m + 1 + (m + 1)) * (2 * m + 1) =
          2 * ((m + 1) * (2 * m + 1)) := by ring
      rw [hsub, h1, h2, Nat.mul_div_right _ (by positivity), Nat.mul_div_right _ (by positivity)]
      ring
  · have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have h1 : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    have h2 : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    rw [hsub, h1, h2, Nat.mul_div_right _ (by positivity), Nat.mul_div_right _ (by positivity)]
    ring

/-- Elementary symmetric off-diagonal matrix $E_{i, j} + E_{j, i}$ associated to a pair
$p = (i, j)$. -/
def symmOffDiagMat {n : ℕ} (C : Type*) [CommRing C] (p : Fin n × Fin n) :
    Matrix (Fin n) (Fin n) C :=
  Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1

/-- Elementary skew-symmetric off-diagonal matrix $E_{i, j} - E_{j, i}$ associated to a pair
$p = (i, j)$. -/
def skewOffDiagMat {n : ℕ} (C : Type*) [CommRing C] (p : Fin n × Fin n) :
    Matrix (Fin n) (Fin n) C :=
  Matrix.single p.1 p.2 1 - Matrix.single p.2 p.1 1

/-- Entrywise evaluation of `symmOffDiagMat`. -/
@[simp, grind =]
theorem symmOffDiagMat_apply {n : ℕ} (C : Type*) [CommRing C] (p : Fin n × Fin n)
    (i j : Fin n) :
    symmOffDiagMat C p i j =
      Matrix.single p.1 p.2 (1 : C) i j + Matrix.single p.2 p.1 (1 : C) i j :=
  rfl

/-- Entrywise evaluation of `skewOffDiagMat`. -/
@[simp, grind =]
theorem skewOffDiagMat_apply {n : ℕ} (C : Type*) [CommRing C] (p : Fin n × Fin n)
    (i j : Fin n) :
    skewOffDiagMat C p i j =
      Matrix.single p.1 p.2 (1 : C) i j - Matrix.single p.2 p.1 (1 : C) i j :=
  rfl

/-- Every diagonal matrix unit $E_{i, i}$ belongs to `symmMatSubmodule`. -/
theorem single_diag_mem_symmMatSubmodule {n : ℕ} {C : Type*} [CommRing C] (i : Fin n) :
    Matrix.single i i (1 : C) ∈ symmMatSubmodule n C := by
  rw [mem_symmMatSubmodule, transpose_single]

/-- Every symmetric off-diagonal generator $E_{i, j} + E_{j, i}$ belongs to `symmMatSubmodule`. -/
theorem symmOffDiagMat_mem {n : ℕ} {C : Type*} [CommRing C] (p : Fin n × Fin n) :
    symmOffDiagMat C p ∈ symmMatSubmodule n C := by
  rw [mem_symmMatSubmodule, symmOffDiagMat, transpose_add, transpose_single, transpose_single,
    add_comm]

/-- Every skew-symmetric off-diagonal generator $E_{i, j} - E_{j, i}$ belongs to
`skewMatSubmodule`. -/
theorem skewOffDiagMat_mem {n : ℕ} {C : Type*} [CommRing C] (p : Fin n × Fin n) :
    skewOffDiagMat C p ∈ skewMatSubmodule n C := by
  rw [mem_skewMatSubmodule, skewOffDiagMat, transpose_sub, transpose_single, transpose_single,
    neg_sub]

private lemma sum_single_diag_apply {n : ℕ} {C : Type*} [CommRing C] (g : Fin n → C)
    (i j : Fin n) :
    (∑ k : Fin n, g k • Matrix.single k k (1 : C)) i j = if i = j then g i else 0 := by
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ¬(k = i ∧ k = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    simp [hk]

private lemma sum_symmOffDiagMat_apply_diag {n : ℕ} {C : Type*} [CommRing C]
    (g : ↥(offDiagPairs n) → C) (i : Fin n) :
    (∑ p : ↥(offDiagPairs n), g p • symmOffDiagMat C p.1) i i = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hne : p.1.1 ≠ p.1.2 := ne_of_lt (mem_offDiagPairs.mp p.2)
  have h1 : ¬(p.1.1 = i ∧ p.1.2 = i) := fun ⟨ha, hb⟩ ↦ hne (ha.trans hb.symm)
  have h2 : ¬(p.1.2 = i ∧ p.1.1 = i) := fun ⟨ha, hb⟩ ↦ hne (hb.trans ha.symm)
  simp [h1, h2]

private lemma sum_symmOffDiagMat_apply_of_lt {n : ℕ} {C : Type*} [CommRing C]
    (g : ↥(offDiagPairs n) → C) {i j : Fin n} (hij : i < j) :
    (∑ p : ↥(offDiagPairs n), g p • symmOffDiagMat C p.1) i j =
      g ⟨(i, j), mem_offDiagPairs.mpr hij⟩ := by
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i, j), mem_offDiagPairs.mpr hij⟩]
  · have hnot : ¬(j = i) := ne_of_gt hij
    simp [hnot]
  · intro p _ hpq
    have h1 : ¬(p.1.1 = i ∧ p.1.2 = j) := fun ⟨ha, hb⟩ ↦ hpq (Subtype.ext (Prod.ext ha hb))
    have h2 : ¬(p.1.2 = i ∧ p.1.1 = j) := fun ⟨ha, hb⟩ ↦
      lt_asymm hij (hb ▸ ha ▸ mem_offDiagPairs.mp p.2)
    simp [h1, h2]
  · intro hq
    exact absurd (Finset.mem_univ _) hq

private lemma sum_skewOffDiagMat_apply_of_lt {n : ℕ} {C : Type*} [CommRing C]
    (g : ↥(offDiagPairs n) → C) {i j : Fin n} (hij : i < j) :
    (∑ p : ↥(offDiagPairs n), g p • skewOffDiagMat C p.1) i j =
      g ⟨(i, j), mem_offDiagPairs.mpr hij⟩ := by
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i, j), mem_offDiagPairs.mpr hij⟩]
  · have hnot : ¬(j = i) := ne_of_gt hij
    simp [hnot]
  · intro p _ hpq
    have h1 : ¬(p.1.1 = i ∧ p.1.2 = j) := fun ⟨ha, hb⟩ ↦ hpq (Subtype.ext (Prod.ext ha hb))
    have h2 : ¬(p.1.2 = i ∧ p.1.1 = j) := fun ⟨ha, hb⟩ ↦
      lt_asymm hij (hb ▸ ha ▸ mem_offDiagPairs.mp p.2)
    simp [h1, h2]
  · intro hq
    exact absurd (Finset.mem_univ _) hq

/-- Coordinate $C$-linear isomorphism $\mathcal{S}^+_n(C) \simeq_C
(\mathrm{Fin}\, n \oplus \mathrm{offDiagPairs}\, n \to C)$ extracting diagonal entries $X_{i, i}$
and strictly upper-triangular entries $X_{i, j}$ ($i < j$). -/
def symmCoordEquiv (n : ℕ) (C : Type*) [CommRing C] :
    ↥(symmMatSubmodule n C) ≃ₗ[C] (Fin n ⊕ ↥(offDiagPairs n) → C) where
  toFun X := Sum.elim (fun i ↦ X.1 i i) (fun p ↦ X.1 p.1.1 p.1.2)
  map_add' _ _ := funext fun s ↦ by cases s with | inl _ => rfl | inr _ => rfl
  map_smul' _ _ := funext fun s ↦ by cases s with | inl _ => rfl | inr _ => rfl
  invFun f :=
    ⟨(∑ i : Fin n, f (Sum.inl i) • Matrix.single i i (1 : C)) +
        (∑ p : ↥(offDiagPairs n), f (Sum.inr p) • symmOffDiagMat C p.1),
      Submodule.add_mem _
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (single_diag_mem_symmMatSubmodule i))
        (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (symmOffDiagMat_mem p.1))⟩
  left_inv X := by
    rcases X with ⟨M, hM⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change ((∑ k : Fin n, M k k • Matrix.single k k (1 : C)) +
        (∑ p : ↥(offDiagPairs n), M p.1.1 p.1.2 • symmOffDiagMat C p.1)) i j = M i j
    have hS : (∑ p : ↥(offDiagPairs n), M p.1.1 p.1.2 • symmOffDiagMat C p.1) ∈
        symmMatSubmodule n C :=
      Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (symmOffDiagMat_mem p.1)
    rw [Matrix.add_apply, sum_single_diag_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h0 : (if i = j then M i i else 0) = 0 := by simp [ne_of_lt hij]
      rw [h0, zero_add, sum_symmOffDiagMat_apply_of_lt _ hij]
    · have h0 : (if i = i then M i i else 0) = M i i := by simp
      rw [h0, sum_symmOffDiagMat_apply_diag, add_zero]
    · have h0 : (if i = j then M i i else 0) = 0 := by simp [ne_of_gt hji]
      have hS_eq : (∑ p : ↥(offDiagPairs n), M p.1.1 p.1.2 • symmOffDiagMat C p.1) i j =
          (∑ p : ↥(offDiagPairs n), M p.1.1 p.1.2 • symmOffDiagMat C p.1) j i :=
        (mem_symmMatSubmodule_iff_apply.mp hS) j i
      rw [h0, zero_add, hS_eq, sum_symmOffDiagMat_apply_of_lt _ hji,
        (mem_symmMatSubmodule_iff_apply.mp hM) i j]
  right_inv f := by
    funext s
    rcases s with i | q
    · change ((∑ k : Fin n, f (Sum.inl k) • Matrix.single k k (1 : C)) +
          (∑ p : ↥(offDiagPairs n), f (Sum.inr p) • symmOffDiagMat C p.1)) i i = f (Sum.inl i)
      have h0 : (if i = i then f (Sum.inl i) else 0) = f (Sum.inl i) := by simp
      rw [Matrix.add_apply, sum_single_diag_apply, h0, sum_symmOffDiagMat_apply_diag, add_zero]
    · change ((∑ k : Fin n, f (Sum.inl k) • Matrix.single k k (1 : C)) +
          (∑ p : ↥(offDiagPairs n), f (Sum.inr p) • symmOffDiagMat C p.1)) q.1.1 q.1.2 =
        f (Sum.inr q)
      have hlt : q.1.1 < q.1.2 := mem_offDiagPairs.mp q.2
      have h0 : (if q.1.1 = q.1.2 then f (Sum.inl q.1.1) else 0) = 0 := by simp [ne_of_lt hlt]
      rw [Matrix.add_apply, sum_single_diag_apply, h0, zero_add,
        sum_symmOffDiagMat_apply_of_lt _ hlt]

/-- Explicit $C$-basis of `symmMatSubmodule n C` of cardinality $n(n + 1)/2$, consisting of
$E_{i, i}$ ($i \in \mathrm{Fin}\, n$) and $E_{i, j} + E_{j, i}$ ($i < j$). -/
noncomputable def symmBasis (n : ℕ) (C : Type*) [CommRing C] :
    Module.Basis (Fin n ⊕ ↥(offDiagPairs n)) C ↥(symmMatSubmodule n C) :=
  Module.Basis.ofEquivFun (symmCoordEquiv n C)

/-- Coordinate $C$-linear isomorphism from `skewMatSubmodule n C` to `(offDiagPairs n → C)`
when $2$ is invertible in $C$, extracting strictly upper-triangular entries $X_{i, j}$ ($i < j$). -/
def skewCoordEquiv (n : ℕ) (C : Type*) [CommRing C] [Invertible (2 : C)] :
    ↥(skewMatSubmodule n C) ≃ₗ[C] (↥(offDiagPairs n) → C) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨∑ p : ↥(offDiagPairs n), f p • skewOffDiagMat C p.1,
      Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (skewOffDiagMat_mem p.1)⟩
  left_inv X := by
    rcases X with ⟨M, hM⟩
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    dsimp only
    have hK : (∑ p : ↥(offDiagPairs n), M p.1.1 p.1.2 • skewOffDiagMat C p.1) ∈
        skewMatSubmodule n C :=
      Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (skewOffDiagMat_mem p.1)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact sum_skewOffDiagMat_apply_of_lt _ hij
    · rw [diag_eq_zero_of_mem_skewMatSubmodule hK i, diag_eq_zero_of_mem_skewMatSubmodule hM i]
    · have h1 : (∑ p : ↥(offDiagPairs n), M p.1.1 p.1.2 • skewOffDiagMat C p.1) i j =
          -(∑ p : ↥(offDiagPairs n), M p.1.1 p.1.2 • skewOffDiagMat C p.1) j i :=
        (mem_skewMatSubmodule_iff_apply.mp hK) j i
      rw [h1, sum_skewOffDiagMat_apply_of_lt _ hji, ← (mem_skewMatSubmodule_iff_apply.mp hM) j i]
  right_inv f := by
    funext q
    exact sum_skewOffDiagMat_apply_of_lt f (mem_offDiagPairs.mp q.2)

/-- Explicit $C$-basis of `skewMatSubmodule n C` of cardinality $n(n - 1)/2$ (for $2 \in C^\times$),
consisting of $E_{i, j} - E_{j, i}$ for $i < j$. -/
noncomputable def skewBasis (n : ℕ) (C : Type*) [CommRing C] [Invertible (2 : C)] :
    Module.Basis ↥(offDiagPairs n) C ↥(skewMatSubmodule n C) :=
  Module.Basis.ofEquivFun (skewCoordEquiv n C)

/-- Freeness of `symmMatSubmodule n C` over `C` induced by `symmBasis`. -/
private theorem moduleFree_symmMatSubmodule (n : ℕ) (C : Type*) [CommRing C] :
    Module.Free C ↥(symmMatSubmodule n C) :=
  Module.Free.of_basis (symmBasis n C)

/-- Finite generation of `symmMatSubmodule n C` over `C` induced by `symmBasis`. -/
private theorem moduleFinite_symmMatSubmodule (n : ℕ) (C : Type*) [CommRing C] :
    Module.Finite C ↥(symmMatSubmodule n C) :=
  Module.Finite.of_basis (symmBasis n C)

/-- Freeness of `skewMatSubmodule n C` over `C` induced by `skewBasis`. -/
private theorem moduleFree_skewMatSubmodule (n : ℕ) (C : Type*) [CommRing C]
    [Invertible (2 : C)] : Module.Free C ↥(skewMatSubmodule n C) :=
  Module.Free.of_basis (skewBasis n C)

/-- Finite generation of `skewMatSubmodule n C` over `C` induced by `skewBasis`. -/
private theorem moduleFinite_skewMatSubmodule (n : ℕ) (C : Type*) [CommRing C]
    [Invertible (2 : C)] : Module.Finite C ↥(skewMatSubmodule n C) :=
  Module.Finite.of_basis (skewBasis n C)

/-- Exact index cardinality $n(n + 1)/2$ of `symmBasis`. -/
theorem card_symmBasis_index (n : ℕ) :
    Fintype.card (Fin n ⊕ ↥(offDiagPairs n)) = n * (n + 1) / 2 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  have h2 := two_mul_card_offDiagPairs n
  have hsum : 2 * (n + (offDiagPairs n).card) = n * (n + 1) := by
    cases n with
    | zero => simp
    | succ m =>
      have hmul : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + (m + 1) * m := by ring
      rw [Nat.add_sub_cancel] at h2
      rw [Nat.left_distrib, h2, hmul]
  rw [← hsum, Nat.mul_div_right _ (by positivity)]

/-- Exact index cardinality $n(n - 1)/2$ of `skewBasis`. -/
theorem card_skewBasis_index (n : ℕ) :
    Fintype.card ↥(offDiagPairs n) = n * (n - 1) / 2 := by
  rw [Fintype.card_coe, card_offDiagPairs]

/-- On diagonal indices `Sum.inl i`, `symmBasis` evaluates to $E_{i, i}$. -/
@[simp]
theorem symmBasis_apply_inl {n : ℕ} {C : Type*} [CommRing C] (i : Fin n) :
    (symmBasis n C (Sum.inl i)).1 = Matrix.single i i (1 : C) := by
  rw [symmBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [symmCoordEquiv, LinearEquiv.coe_symm_mk]
  have hoff : (∑ p : ↥(offDiagPairs n),
      (Pi.single (Sum.inl i) (1 : C) : Fin n ⊕ ↥(offDiagPairs n) → C) (Sum.inr p) •
        symmOffDiagMat C p.1) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [hoff, add_zero, Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : (Sum.inl k : Fin n ⊕ ↥(offDiagPairs n)) ≠ Sum.inl i := fun h ↦ hki (Sum.inl.inj h)
    simp [Pi.single_eq_of_ne hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- On off-diagonal indices `Sum.inr p`, `symmBasis` evaluates to $E_{p_1, p_2} + E_{p_2, p_1}$. -/
@[simp]
theorem symmBasis_apply_inr {n : ℕ} {C : Type*} [CommRing C] (p : ↥(offDiagPairs n)) :
    (symmBasis n C (Sum.inr p)).1 = symmOffDiagMat C p.1 := by
  rw [symmBasis, Module.Basis.coe_ofEquivFun]
  dsimp only [symmCoordEquiv, LinearEquiv.coe_symm_mk]
  have hdiag : (∑ k : Fin n,
      (Pi.single (Sum.inr p) (1 : C) : Fin n ⊕ ↥(offDiagPairs n) → C) (Sum.inl k) •
        Matrix.single k k (1 : C)) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp
  rw [hdiag, zero_add, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have hne : (Sum.inr q : Fin n ⊕ ↥(offDiagPairs n)) ≠ Sum.inr p := fun h ↦ hqp (Sum.inr.inj h)
    simp [Pi.single_eq_of_ne hne]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- On off-diagonal indices `p`, `skewBasis` evaluates to $E_{p_1, p_2} - E_{p_2, p_1}$. -/
@[simp]
theorem skewBasis_apply {n : ℕ} {C : Type*} [CommRing C] [Invertible (2 : C)]
    (p : ↥(offDiagPairs n)) :
    (skewBasis n C p).1 = skewOffDiagMat C p.1 := by
  rw [skewBasis, Module.Basis.coe_ofEquivFun]
  change (∑ q : ↥(offDiagPairs n),
      (Pi.single p (1 : C) : ↥(offDiagPairs n) → C) q • skewOffDiagMat C q.1) =
    skewOffDiagMat C p.1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [Pi.single_eq_of_ne hqp]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Over any commutative ring satisfying `StrongRankCondition`, `symmMatSubmodule n C` has
`Module.finrank` equal to $n(n + 1)/2$. -/
theorem finrank_symmMatSubmodule (n : ℕ) (C : Type*) [CommRing C] [StrongRankCondition C] :
    Module.finrank C ↥(symmMatSubmodule n C) = n * (n + 1) / 2 := by
  rw [Module.finrank_eq_card_basis (symmBasis n C), card_symmBasis_index]

/-- Over any commutative ring satisfying `StrongRankCondition` with $2 \in C^\times$,
`skewMatSubmodule n C` has `Module.finrank` equal to $n(n - 1)/2$. -/
theorem finrank_skewMatSubmodule (n : ℕ) (C : Type*) [CommRing C] [Invertible (2 : C)]
    [StrongRankCondition C] :
    Module.finrank C ↥(skewMatSubmodule n C) = n * (n - 1) / 2 := by
  rw [Module.finrank_eq_card_basis (skewBasis n C), card_skewBasis_index]

/-- Rank additivity $\mathrm{finrank}_C(\mathcal{S}^+_n(C)) +
\mathrm{finrank}_C(\mathcal{S}^-_n(C)) = n^2$. -/
theorem finrank_symm_add_finrank_skew (n : ℕ) (C : Type*) [CommRing C] [Invertible (2 : C)]
    [StrongRankCondition C] :
    Module.finrank C ↥(symmMatSubmodule n C) + Module.finrank C ↥(skewMatSubmodule n C) =
      n ^ 2 := by
  rw [finrank_symmMatSubmodule, finrank_skewMatSubmodule, symm_add_skew_card_eq_sq]

end Bases

/-! ### 3. Asai Twisted Tensor Operators and Untwisted Base-Change Splitting -/

section AsaiOperators

variable {n : ℕ} {C : Type*} [CommRing C]

/-- The untwisted tensor-pair operator $(A \otimes B)(X) = A X B^\top$ on
$\mathrm{Mat}_{n \times n}(C) \cong C^n \otimes_C C^n$. -/
def tensorPairEnd (A B : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun X := A * X * B.transpose
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- The positive Asai twisted-tensor operator $\mathrm{Asai}^+(g_1, g_2)(X) = g_1 X^\top g_2^\top$
representing the action of the non-trivial Galois coset $(g_1, g_2) \rtimes \sigma$ on
$C^n \otimes_C C^n$. -/
def asaiPlusEnd (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C where
  toFun X := g₁ * X.transpose * g₂.transpose
  map_add' X Y := by rw [transpose_add, mul_add, add_mul]
  map_smul' c X := by rw [transpose_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- The quadratic-character-twisted Asai operator
$\mathrm{Asai}^-(g_1, g_2)(X) = - g_1 X^\top g_2^\top = -\mathrm{Asai}^+(g_1, g_2)(X)$. -/
def asaiMinusEnd (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    Matrix (Fin n) (Fin n) C →ₗ[C] Matrix (Fin n) (Fin n) C :=
  -asaiPlusEnd g₁ g₂

/-- Evaluation formula for `tensorPairEnd`. -/
@[simp, grind =]
theorem tensorPairEnd_apply (A B X : Matrix (Fin n) (Fin n) C) :
    tensorPairEnd A B X = A * X * B.transpose :=
  rfl

/-- Evaluation formula for `asaiPlusEnd`. -/
@[simp, grind =]
theorem asaiPlusEnd_apply (g₁ g₂ X : Matrix (Fin n) (Fin n) C) :
    asaiPlusEnd g₁ g₂ X = g₁ * X.transpose * g₂.transpose :=
  rfl

/-- Evaluation formula for `asaiMinusEnd`. -/
@[simp, grind =]
theorem asaiMinusEnd_apply (g₁ g₂ X : Matrix (Fin n) (Fin n) C) :
    asaiMinusEnd g₁ g₂ X = -(g₁ * X.transpose * g₂.transpose) :=
  rfl

/-- `asaiMinusEnd` is the negation of `asaiPlusEnd`. -/
theorem asaiMinusEnd_eq_neg (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    asaiMinusEnd g₁ g₂ = -asaiPlusEnd g₁ g₂ :=
  rfl

/-- Semidirect-product composition law $\mathrm{Asai}^+(g_1, g_2) \circ \mathrm{Asai}^+(h_1, h_2)
= (g_1 h_2) \otimes (g_2 h_1)$ matching multiplication in
$(\mathrm{GL}_n \times \mathrm{GL}_n) \rtimes (\mathbb{Z}/2\mathbb{Z})$. -/
theorem asaiPlusEnd_comp_asaiPlusEnd (g₁ g₂ h₁ h₂ : Matrix (Fin n) (Fin n) C) :
    (asaiPlusEnd g₁ g₂).comp (asaiPlusEnd h₁ h₂) = tensorPairEnd (g₁ * h₂) (g₂ * h₁) := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.comp_apply, asaiPlusEnd_apply, tensorPairEnd_apply, transpose_mul,
    transpose_transpose, Matrix.mul_assoc]

/-- Semidirect-product composition law for `asaiMinusEnd`: both sign twists square to the same
untwisted tensor-pair action. -/
theorem asaiMinusEnd_comp_asaiMinusEnd (g₁ g₂ h₁ h₂ : Matrix (Fin n) (Fin n) C) :
    (asaiMinusEnd g₁ g₂).comp (asaiMinusEnd h₁ h₂) = tensorPairEnd (g₁ * h₂) (g₂ * h₁) := by
  rw [asaiMinusEnd_eq_neg, asaiMinusEnd_eq_neg, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg,
    asaiPlusEnd_comp_asaiPlusEnd]

/-- Square identity $\mathrm{Asai}^+(g_1, g_2)^2 = (g_1 g_2) \otimes (g_2 g_1)$ connecting Asai
operators to Rankin–Selberg base change. -/
theorem asaiPlusEnd_sq (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    asaiPlusEnd g₁ g₂ ^ 2 = tensorPairEnd (g₁ * g₂) (g₂ * g₁) := by
  rw [sq, Module.End.mul_eq_comp, asaiPlusEnd_comp_asaiPlusEnd]

/-- Square identity $\mathrm{Asai}^-(g_1, g_2)^2 = (g_1 g_2) \otimes (g_2 g_1)$. -/
theorem asaiMinusEnd_sq (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    asaiMinusEnd g₁ g₂ ^ 2 = tensorPairEnd (g₁ * g₂) (g₂ * g₁) := by
  rw [sq, Module.End.mul_eq_comp, asaiMinusEnd_comp_asaiMinusEnd]

/-- For an untwisted diagonal lift $(g, g)$, `asaiPlusEnd g g` preserves `symmMatSubmodule`. -/
theorem asaiPlusEnd_mem_symmMatSubmodule (g : Matrix (Fin n) (Fin n) C)
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ symmMatSubmodule n C) :
    asaiPlusEnd g g X ∈ symmMatSubmodule n C := by
  rw [mem_symmMatSubmodule] at hX ⊢
  simp [transpose_mul, Matrix.mul_assoc, hX]

/-- For an untwisted diagonal lift $(g, g)$, `asaiPlusEnd g g` preserves `skewMatSubmodule`. -/
theorem asaiPlusEnd_mem_skewMatSubmodule (g : Matrix (Fin n) (Fin n) C)
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ skewMatSubmodule n C) :
    asaiPlusEnd g g X ∈ skewMatSubmodule n C := by
  rw [mem_skewMatSubmodule] at hX ⊢
  simp [transpose_mul, Matrix.mul_assoc, hX]

/-- For an untwisted diagonal lift $(g, g)$, `asaiMinusEnd g g` preserves `symmMatSubmodule`. -/
theorem asaiMinusEnd_mem_symmMatSubmodule (g : Matrix (Fin n) (Fin n) C)
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ symmMatSubmodule n C) :
    asaiMinusEnd g g X ∈ symmMatSubmodule n C :=
  Submodule.neg_mem _ (asaiPlusEnd_mem_symmMatSubmodule g hX)

/-- For an untwisted diagonal lift $(g, g)$, `asaiMinusEnd g g` preserves `skewMatSubmodule`. -/
theorem asaiMinusEnd_mem_skewMatSubmodule (g : Matrix (Fin n) (Fin n) C)
    {X : Matrix (Fin n) (Fin n) C} (hX : X ∈ skewMatSubmodule n C) :
    asaiMinusEnd g g X ∈ skewMatSubmodule n C :=
  Submodule.neg_mem _ (asaiPlusEnd_mem_skewMatSubmodule g hX)

/-- The symmetric-square representation operator $\mathrm{Sym}^2(g) : \mathcal{S}^+_n(C) \to_C
\mathcal{S}^+_n(C)$ given by $X \mapsto g X g^\top$. -/
def symmSquareEnd (g : Matrix (Fin n) (Fin n) C) :
    ↥(symmMatSubmodule n C) →ₗ[C] ↥(symmMatSubmodule n C) where
  toFun X := ⟨g * X.1 * g.transpose, by
    rw [mem_symmMatSubmodule, transpose_mul, transpose_mul, transpose_transpose, X.2,
      Matrix.mul_assoc]⟩
  map_add' X Y := by
    apply Subtype.ext
    change g * (X.1 + Y.1) * g.transpose = g * X.1 * g.transpose + g * Y.1 * g.transpose
    rw [mul_add, add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change g * (c • X.1) * g.transpose = c • (g * X.1 * g.transpose)
    rw [mul_smul_comm, smul_mul_assoc]

/-- The exterior-square representation operator $\Lambda^2(g) : \mathcal{S}^-_n(C) \to_C
\mathcal{S}^-_n(C)$ given by $X \mapsto g X g^\top$. -/
def extSquareEnd (g : Matrix (Fin n) (Fin n) C) :
    ↥(skewMatSubmodule n C) →ₗ[C] ↥(skewMatSubmodule n C) where
  toFun X := ⟨g * X.1 * g.transpose, by
    rw [mem_skewMatSubmodule, transpose_mul, transpose_mul, transpose_transpose, X.2]
    simp [Matrix.mul_assoc]⟩
  map_add' X Y := by
    apply Subtype.ext
    change g * (X.1 + Y.1) * g.transpose = g * X.1 * g.transpose + g * Y.1 * g.transpose
    rw [mul_add, add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change g * (c • X.1) * g.transpose = c • (g * X.1 * g.transpose)
    rw [mul_smul_comm, smul_mul_assoc]

/-- Underlying matrix formula for `symmSquareEnd`. -/
@[simp, grind =]
theorem symmSquareEnd_apply_coe (g : Matrix (Fin n) (Fin n) C) (X : ↥(symmMatSubmodule n C)) :
    (symmSquareEnd g X).1 = g * X.1 * g.transpose :=
  rfl

/-- Underlying matrix formula for `extSquareEnd`. -/
@[simp, grind =]
theorem extSquareEnd_apply_coe (g : Matrix (Fin n) (Fin n) C) (X : ↥(skewMatSubmodule n C)) :
    (extSquareEnd g X).1 = g * X.1 * g.transpose :=
  rfl

/-- Multiplicative identity normalization $\mathrm{Sym}^2(I_n) = \mathrm{id}$. -/
@[simp]
theorem symmSquareEnd_one : symmSquareEnd (1 : Matrix (Fin n) (Fin n) C) = 1 := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp

/-- Multiplicative functoriality of `symmSquareEnd`. -/
theorem symmSquareEnd_mul (g h : Matrix (Fin n) (Fin n) C) :
    symmSquareEnd (g * h) = (symmSquareEnd g).comp (symmSquareEnd h) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp [transpose_mul, Matrix.mul_assoc]

/-- Multiplicative identity normalization $\Lambda^2(I_n) = \mathrm{id}$. -/
@[simp]
theorem extSquareEnd_one : extSquareEnd (1 : Matrix (Fin n) (Fin n) C) = 1 := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp

/-- Multiplicative functoriality $\Lambda^2(g h) = \Lambda^2(g) \circ \Lambda^2(h)$. -/
theorem extSquareEnd_mul (g h : Matrix (Fin n) (Fin n) C) :
    extSquareEnd (g * h) = (extSquareEnd g).comp (extSquareEnd h) := by
  apply LinearMap.ext
  intro X
  apply Subtype.ext
  simp [transpose_mul, Matrix.mul_assoc]

/-- Direct-sum intertwining isomorphism for untwisted `Asai⁺`: under `symmSkewDirectSumEquiv`,
$\mathrm{Asai}^+(g, g)$ splits as $\mathrm{Sym}^2(g) \oplus (-\Lambda^2(g))$. -/
theorem conj_asaiPlusEnd_untwisted [Invertible (2 : C)] (g : Matrix (Fin n) (Fin n) C) :
    (symmSkewDirectSumEquiv n C).conj (asaiPlusEnd g g) =
      (symmSquareEnd g).prodMap (-extSquareEnd g) := by
  apply LinearMap.ext
  rintro ⟨⟨Y, hY⟩, ⟨Z, hZ⟩⟩
  have hYZ : g * Y * g.transpose ∈ symmMatSubmodule n C := (symmSquareEnd g ⟨Y, hY⟩).2
  have hZW : -(g * Z * g.transpose) ∈ skewMatSubmodule n C :=
    Submodule.neg_mem _ (extSquareEnd g ⟨Z, hZ⟩).2
  have hexpand : asaiPlusEnd g g (Y + Z) = g * Y * g.transpose + -(g * Z * g.transpose) := by
    rw [asaiPlusEnd_apply, transpose_add, mem_symmMatSubmodule.mp hY, mem_skewMatSubmodule.mp hZ,
      mul_add, add_mul, mul_neg, neg_mul]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change symmProj n C (asaiPlusEnd g g (Y + Z)) = g * Y * g.transpose
    rw [hexpand, map_add, symmProj_eq_self_of_mem hYZ, symmProj_eq_zero_of_mem_skew hZW, add_zero]
  · change skewProj n C (asaiPlusEnd g g (Y + Z)) = -(g * Z * g.transpose)
    rw [hexpand, map_add, skewProj_eq_zero_of_mem_symm hYZ, skewProj_eq_self_of_mem hZW, zero_add]

/-- Direct-sum intertwining isomorphism for untwisted `Asai⁻`: under `symmSkewDirectSumEquiv`,
$\mathrm{Asai}^-(g, g)$ splits as $(-\mathrm{Sym}^2(g)) \oplus \Lambda^2(g)$. -/
theorem conj_asaiMinusEnd_untwisted [Invertible (2 : C)] (g : Matrix (Fin n) (Fin n) C) :
    (symmSkewDirectSumEquiv n C).conj (asaiMinusEnd g g) =
      (-symmSquareEnd g).prodMap (extSquareEnd g) := by
  rw [asaiMinusEnd_eq_neg, map_neg, conj_asaiPlusEnd_untwisted]
  apply LinearMap.ext
  rintro ⟨Y, Z⟩
  exact Prod.ext rfl (Subtype.ext (neg_neg (g * Z.1 * g.transpose)))

/-- Scaling law $\mathrm{diag}(a) E_{i, j} \mathrm{diag}(b)^\top = (a_i b_j) E_{i, j}$ on standard
matrix units. -/
theorem diagonal_mul_single_mul_diagonal_transpose (a b : Fin n → C) (i j : Fin n) :
    Matrix.diagonal a * Matrix.single i j (1 : C) * (Matrix.diagonal b).transpose =
      (a i * b j) • Matrix.single i j (1 : C) := by
  apply Matrix.ext
  intro r s
  rw [diagonal_transpose, mul_diagonal, diagonal_mul, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  by_cases hrs : i = r ∧ j = s
  · rcases hrs with ⟨rfl, rfl⟩
    simp
  · simp [hrs]

end AsaiOperators

/-! ### 4. Reverse Characteristic Polynomials and Symmetric–Exterior Euler Factorization -/

section PolynomialFactorization

attribute [local instance] moduleFree_symmMatSubmodule moduleFinite_symmMatSubmodule
  moduleFree_skewMatSubmodule moduleFinite_skewMatSubmodule

/-- Basis-independent reverse characteristic (Euler-factor) polynomial
$\det(1 - X \cdot f) \in C[X]$ of a $C$-linear endomorphism $f : M \to_C M$ on a
$C$-module $M$. -/
noncomputable def eulerDetPoly {C M : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    (f : M →ₗ[C] M) : C[X] :=
  LinearMap.det (LinearMap.id (R := C[X]) (M := TensorProduct C C[X] M) -
    (Polynomial.X : C[X]) • f.baseChange C[X])

/-- Unramified symmetric-square Euler polynomial
$P_{\mathrm{Sym}^2}(d)(X) = \prod_i (1 - d_i^2 X) \prod_{i < j} (1 - d_i d_j X)$ of Satake
parameters $d : \mathrm{Fin}\, n \to C$. -/
noncomputable def symmSqPoly {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) : C[X] :=
  (∏ i : Fin n, (1 - Polynomial.C (d i ^ 2) * Polynomial.X)) *
    (∏ p ∈ offDiagPairs n, (1 - Polynomial.C (d p.1 * d p.2) * Polynomial.X))

/-- Unramified exterior-square Euler polynomial
$P_{\Lambda^2}(d)(X) = \prod_{i < j} (1 - d_i d_j X)$ of Satake parameters
$d : \mathrm{Fin}\, n \to C$. -/
noncomputable def extSqPoly {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) : C[X] :=
  ∏ p ∈ offDiagPairs n, (1 - Polynomial.C (d p.1 * d p.2) * Polynomial.X)

/-- In any finite basis `b` of `M`, `eulerDetPoly f` equals
$\det(I - X \cdot (\mathrm{toMatrix}_b(f)).\mathrm{map}(C))$. -/
theorem eulerDetPoly_eq_det_toMatrix {C M ι : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι C M) (f : M →ₗ[C] M) :
    eulerDetPoly f =
      Matrix.det ((1 : Matrix ι ι C[X]) -
        (Polynomial.X : C[X]) • (LinearMap.toMatrix b b f).map Polynomial.C) := by
  rw [eulerDetPoly, ← LinearMap.det_toMatrix (b.baseChange C[X])]
  have hbc : LinearMap.toMatrix (b.baseChange C[X]) (b.baseChange C[X]) (f.baseChange C[X]) =
      (LinearMap.toMatrix b b f).map Polynomial.C := by
    ext i j
    simp [LinearMap.toMatrix_apply, ← Algebra.algebraMap_eq_smul_one]
  let _ : AddCommGroup (TensorProduct C C[X] M) := inferInstance
  let _ : Module C[X] (TensorProduct C C[X] M) := TensorProduct.leftModule
  let _ : AddCommGroup (Module.End C[X] (TensorProduct C C[X] M)) := inferInstance
  let _ : Module C[X] (Module.End C[X] (TensorProduct C C[X] M)) := inferInstance
  rw [map_sub, LinearMap.toMatrix_id, map_smul, hbc]

/-- If `b` is an eigenbasis of `f` with eigenvalues `μ : ι → C`, then
`eulerDetPoly f = ∏ i, (1 - C (μ i) * X)`. -/
theorem eulerDetPoly_of_eigenbasis {C M ι : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    [Fintype ι]
    (b : Module.Basis ι C M) (f : M →ₗ[C] M) (μ : ι → C)
    (heig : ∀ i : ι, f (b i) = μ i • b i) :
    eulerDetPoly f = ∏ i : ι, (1 - Polynomial.C (μ i) * Polynomial.X) := by
  classical
  rw [eulerDetPoly_eq_det_toMatrix b f]
  have hmat : LinearMap.toMatrix b b f = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, heig, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.single_apply, diagonal_apply]
    by_cases hij : j = i
    · subst hij
      simp
    · have hne : ¬(i = j) := fun h ↦ hij h.symm
      simp [hij, hne]
  rw [hmat]
  have hdiag : (1 : Matrix ι ι C[X]) -
      (Polynomial.X : C[X]) • (Matrix.diagonal μ).map Polynomial.C =
      Matrix.diagonal (fun i : ι ↦ 1 - Polynomial.C (μ i) * Polynomial.X) := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hdiag, det_diagonal]

/-- Invariance of `eulerDetPoly` under $C$-linear conjugation. -/
@[simp]
theorem eulerDetPoly_conj {C M₁ M₂ : Type*} [CommRing C] [AddCommGroup M₁] [Module C M₁]
    [Module.Free C M₁] [Module.Finite C M₁] [AddCommGroup M₂] [Module C M₂]
    (e : M₁ ≃ₗ[C] M₂) (f : M₁ →ₗ[C] M₁) :
    eulerDetPoly (e.conj f) = eulerDetPoly f := by
  classical
  let b := Module.Free.chooseBasis C M₁
  rw [eulerDetPoly_eq_det_toMatrix b f, eulerDetPoly_eq_det_toMatrix (b.map e) (e.conj f)]
  congr 3
  apply Matrix.ext
  intro i j
  simp [LinearMap.toMatrix_apply]

/-- Multiplicativity of `eulerDetPoly` across direct-sum product endomorphisms. -/
theorem eulerDetPoly_prodMap {C M₁ M₂ : Type*} [CommRing C] [AddCommGroup M₁] [Module C M₁]
    [Module.Free C M₁] [Module.Finite C M₁] [AddCommGroup M₂] [Module C M₂]
    [Module.Free C M₂] [Module.Finite C M₂] (f₁ : M₁ →ₗ[C] M₁) (f₂ : M₂ →ₗ[C] M₂) :
    eulerDetPoly (f₁.prodMap f₂) = eulerDetPoly f₁ * eulerDetPoly f₂ := by
  classical
  let I₁ := Module.Free.ChooseBasisIndex C M₁
  let I₂ := Module.Free.ChooseBasisIndex C M₂
  let b₁ : Module.Basis I₁ C M₁ := Module.Free.chooseBasis C M₁
  let b₂ : Module.Basis I₂ C M₂ := Module.Free.chooseBasis C M₂
  rw [eulerDetPoly_eq_det_toMatrix (b₁.prod b₂) (f₁.prodMap f₂),
    eulerDetPoly_eq_det_toMatrix b₁ f₁, eulerDetPoly_eq_det_toMatrix b₂ f₂,
    LinearMap.toMatrix_prodMap b₁ b₂ f₁ f₂]
  set A₁ := LinearMap.toMatrix b₁ b₁ f₁
  set A₂ := LinearMap.toMatrix b₂ b₂ f₂
  have hblocks : (1 : Matrix (I₁ ⊕ I₂) (I₁ ⊕ I₂) C[X]) -
      (Polynomial.X : C[X]) • (Matrix.fromBlocks A₁ 0 0 A₂).map Polynomial.C =
      Matrix.fromBlocks ((1 : Matrix I₁ I₁ C[X]) - (Polynomial.X : C[X]) • A₁.map Polynomial.C) 0 0
        ((1 : Matrix I₂ I₂ C[X]) - (Polynomial.X : C[X]) • A₂.map Polynomial.C) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        by_cases h : i₁ = j₁
        · subst h
          simp
        · simp [h]
      | inr _ => simp
    | inr i₂ =>
      cases j with
      | inl _ => simp
      | inr j₂ =>
        by_cases h : i₂ = j₂
        · subst h
          simp
        · simp [h]
  rw [hblocks, det_fromBlocks_zero₁₂]

/-- Negating an endomorphism substitutes $-X$ for $X$ in `eulerDetPoly`. -/
theorem eulerDetPoly_neg {C M : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    [Module.Free C M] [Module.Finite C M] (f : M →ₗ[C] M) :
    eulerDetPoly (-f) = (eulerDetPoly f).comp (-Polynomial.X) := by
  classical
  let I := Module.Free.ChooseBasisIndex C M
  let b : Module.Basis I C M := Module.Free.chooseBasis C M
  let A := LinearMap.toMatrix b b f
  rw [eulerDetPoly_eq_det_toMatrix b (-f), eulerDetPoly_eq_det_toMatrix b f, map_neg]
  have hcomp : (((1 : Matrix I I C[X]) - (Polynomial.X : C[X]) • A.map Polynomial.C).det).comp
      (-Polynomial.X) =
      Polynomial.compRingHom (-Polynomial.X)
        (((1 : Matrix I I C[X]) - (Polynomial.X : C[X]) • A.map Polynomial.C).det) := rfl
  rw [hcomp, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [A, Polynomial.compRingHom, sub_eq_add_neg]
  · simp [A, hij, Polynomial.compRingHom]

/-- Product identity $\det(1 - X f)\det(1 + X f) = \det(1 - X^2 f^2)$ for any endomorphism $f$. -/
theorem eulerDetPoly_mul_neg_eq_comp_sq {C M : Type*} [CommRing C] [AddCommGroup M] [Module C M]
    [Module.Free C M] [Module.Finite C M] (f : M →ₗ[C] M) :
    eulerDetPoly f * eulerDetPoly (-f) = (eulerDetPoly (f ^ 2)).comp (Polynomial.X ^ 2) := by
  classical
  let I := Module.Free.ChooseBasisIndex C M
  let b : Module.Basis I C M := Module.Free.chooseBasis C M
  rw [eulerDetPoly_eq_det_toMatrix b f, eulerDetPoly_eq_det_toMatrix b (-f),
    eulerDetPoly_eq_det_toMatrix b (f ^ 2), ← det_mul]
  set A := LinearMap.toMatrix b b f
  have hsq : LinearMap.toMatrix b b (f ^ 2) = A * A := by
    rw [sq, Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b]
  rw [map_neg (LinearMap.toMatrix b b) f, hsq]
  have hcomp :
      (((1 : Matrix I I C[X]) - (Polynomial.X : C[X]) • (A * A).map Polynomial.C).det).comp
        (Polynomial.X ^ 2) =
      Polynomial.compRingHom (Polynomial.X ^ 2)
        (((1 : Matrix I I C[X]) - (Polynomial.X : C[X]) • (A * A).map Polynomial.C).det) := rfl
  rw [hcomp, RingHom.map_det]
  congr 1
  have h1 : ((1 : Matrix I I C[X]) - (Polynomial.X : C[X]) • A.map Polynomial.C) *
      ((1 : Matrix I I C[X]) - (Polynomial.X : C[X]) • (-A).map Polynomial.C) =
      (1 : Matrix I I C[X]) - (Polynomial.X ^ 2 : C[X]) • (A * A).map Polynomial.C := by
    have hneg : (-A).map (Polynomial.C : C →+* C[X]) = -A.map Polynomial.C := by
      apply Matrix.ext
      intro i j
      simp
    have hmul : (A * A).map (Polynomial.C : C →+* C[X]) =
        A.map Polynomial.C * A.map Polynomial.C := by
      simp [← Matrix.map_mul]
    set B : Matrix I I C[X] := (Polynomial.X : C[X]) • A.map Polynomial.C
    have hBB : B * B = (Polynomial.X ^ 2 : C[X]) • (A * A).map Polynomial.C := by
      rw [hmul, smul_mul_smul_comm, ← sq]
    rw [hneg, smul_neg, sub_neg_eq_add, ← hBB, mul_add, mul_one, sub_mul, one_mul,
      sub_add_sub_cancel]
  rw [h1]
  set M₂ := A * A
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst hij
    simp [Polynomial.compRingHom]
  · simp [hij, Polynomial.compRingHom]

/-- General Rankin–Selberg base-change factorization
$\det(1 - X \cdot \mathrm{Asai}^+(g_1, g_2))\det(1 - X \cdot \mathrm{Asai}^-(g_1, g_2)) =
\det(1 - X^2 \cdot ((g_1 g_2) \otimes (g_2 g_1)))$ over any commutative ring $C$. -/
theorem eulerDetPoly_asaiPlus_mul_asaiMinus {n : ℕ} {C : Type*} [CommRing C]
    (g₁ g₂ : Matrix (Fin n) (Fin n) C) :
    eulerDetPoly (asaiPlusEnd g₁ g₂) * eulerDetPoly (asaiMinusEnd g₁ g₂) =
      (eulerDetPoly (tensorPairEnd (g₁ * g₂) (g₂ * g₁))).comp (Polynomial.X ^ 2) := by
  rw [asaiMinusEnd_eq_neg, eulerDetPoly_mul_neg_eq_comp_sq, asaiPlusEnd_sq]

/-- Operator-level untwisted base-change factorization for `Asai⁺(g, g)` over any commutative ring
with $2 \in C^\times$. -/
theorem eulerDetPoly_asaiPlus_untwisted {n : ℕ} {C : Type*} [CommRing C] [Invertible (2 : C)]
    (g : Matrix (Fin n) (Fin n) C) :
    eulerDetPoly (asaiPlusEnd g g) =
      eulerDetPoly (symmSquareEnd g) * (eulerDetPoly (extSquareEnd g)).comp (-Polynomial.X) := by
  rw [← eulerDetPoly_conj (symmSkewDirectSumEquiv n C) (asaiPlusEnd g g),
    conj_asaiPlusEnd_untwisted, eulerDetPoly_prodMap, eulerDetPoly_neg]

/-- Operator-level untwisted base-change factorization for `Asai⁻(g, g)` over any commutative ring
with $2 \in C^\times$. -/
theorem eulerDetPoly_asaiMinus_untwisted {n : ℕ} {C : Type*} [CommRing C] [Invertible (2 : C)]
    (g : Matrix (Fin n) (Fin n) C) :
    eulerDetPoly (asaiMinusEnd g g) =
      (eulerDetPoly (symmSquareEnd g)).comp (-Polynomial.X) * eulerDetPoly (extSquareEnd g) := by
  rw [← eulerDetPoly_conj (symmSkewDirectSumEquiv n C) (asaiMinusEnd g g),
    conj_asaiMinusEnd_untwisted, eulerDetPoly_prodMap, eulerDetPoly_neg]

/-- Pointwise formula for `extSqPoly` as a product over `offDiagPairs n`. -/
theorem extSqPoly_eq_prod {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    extSqPoly d = ∏ p ∈ offDiagPairs n, (1 - Polynomial.C (d p.1 * d p.2) * Polynomial.X) :=
  rfl

/-- Decomposition of `symmSqPoly d` as the diagonal square product times `extSqPoly d`. -/
theorem symmSqPoly_eq_mul_extSqPoly {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    symmSqPoly d =
      (∏ i : Fin n, (1 - Polynomial.C (d i ^ 2) * Polynomial.X)) * extSqPoly d :=
  rfl

/-- Pointwise evaluation formula for `extSqPoly`. -/
theorem extSqPoly_eval {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) (x : C) :
    (extSqPoly d).eval x = ∏ p ∈ offDiagPairs n, (1 - d p.1 * d p.2 * x) := by
  simp [extSqPoly, Polynomial.eval_prod]

/-- Pointwise evaluation formula for `symmSqPoly`. -/
theorem symmSqPoly_eval {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) (x : C) :
    (symmSqPoly d).eval x =
      (∏ i : Fin n, (1 - d i ^ 2 * x)) * (extSqPoly d).eval x := by
  rw [symmSqPoly_eq_mul_extSqPoly, Polynomial.eval_mul]
  simp [Polynomial.eval_prod]

private lemma natDegree_one_sub_C_mul_X_le {C : Type*} [CommRing C] (a : C) :
    ((1 : C[X]) - Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_sub_le (1 : C[X]) (Polynomial.C a * Polynomial.X)).trans
    (max_le ?_ ?_)
  · rw [Polynomial.natDegree_one]
    exact Nat.zero_le 1
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_X_le

/-- Degree bound $\deg P_{\Lambda^2}(d) \le n(n - 1)/2$ for the exterior-square polynomial. -/
theorem natDegree_extSqPoly_le {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    (extSqPoly d).natDegree ≤ n * (n - 1) / 2 := by
  rw [extSqPoly, ← card_offDiagPairs n]
  refine (Polynomial.natDegree_prod_le (offDiagPairs n) _).trans ?_
  refine (Finset.sum_le_sum fun p _ ↦ natDegree_one_sub_C_mul_X_le (d p.1 * d p.2)).trans ?_
  rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_one]

/-- Degree bound $\deg P_{\mathrm{Sym}^2}(d) \le n(n + 1)/2$ for the symmetric-square polynomial. -/
theorem natDegree_symmSqPoly_le {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    (symmSqPoly d).natDegree ≤ n * (n + 1) / 2 := by
  rw [symmSqPoly_eq_mul_extSqPoly]
  have hdiag : (∏ i : Fin n, ((1 : C[X]) - Polynomial.C (d i ^ 2) * Polynomial.X)).natDegree ≤
      n := by
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ natDegree_one_sub_C_mul_X_le (d i ^ 2)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_one]
  have hsum : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
    rw [← card_symmBasis_index, Fintype.card_sum, Fintype.card_fin, card_skewBasis_index]
  rw [← hsum]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdiag (natDegree_extSqPoly_le d))

/-- Constant-term normalization $P_{\Lambda^2}(d)(0) = 1$. -/
@[simp]
theorem eval_zero_extSqPoly {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    (extSqPoly d).eval 0 = 1 := by
  simp [extSqPoly_eval]

/-- Constant-term normalization $P_{\mathrm{Sym}^2}(d)(0) = 1$. -/
@[simp]
theorem eval_zero_symmSqPoly {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    (symmSqPoly d).eval 0 = 1 := by
  simp [symmSqPoly_eval]

/-- On a diagonal matrix $\mathrm{diag}(d)$, the reverse characteristic polynomial of
$\mathrm{Sym}^2(\mathrm{diag}(d))$ equals `symmSqPoly d`. -/
theorem eulerDetPoly_symmSquareEnd_diagonal {n : ℕ} {C : Type*} [CommRing C] (d : Fin n → C) :
    eulerDetPoly (symmSquareEnd (Matrix.diagonal d)) = symmSqPoly d := by
  rw [eulerDetPoly_of_eigenbasis (symmBasis n C) (symmSquareEnd (Matrix.diagonal d))
    (Sum.elim (fun i ↦ d i ^ 2) (fun p ↦ d p.1.1 * d p.1.2))]
  · rw [Fintype.prod_sum_type, symmSqPoly]
    congr 1
    exact Finset.prod_coe_sort (offDiagPairs n)
      (fun p ↦ 1 - Polynomial.C (d p.1 * d p.2) * Polynomial.X)
  · intro s
    rcases s with i | p
    · apply Subtype.ext
      rw [symmSquareEnd_apply_coe, Submodule.coe_smul, symmBasis_apply_inl,
        diagonal_mul_single_mul_diagonal_transpose, Sum.elim_inl, sq]
    · apply Subtype.ext
      rw [symmSquareEnd_apply_coe, Submodule.coe_smul, symmBasis_apply_inr, Sum.elim_inr,
        symmOffDiagMat, mul_add, add_mul, diagonal_mul_single_mul_diagonal_transpose,
        diagonal_mul_single_mul_diagonal_transpose, mul_comm (d p.1.2) (d p.1.1), ← smul_add]

/-- On a diagonal matrix $\mathrm{diag}(d)$ with $2 \in C^\times$, the reverse characteristic
polynomial of $\Lambda^2(\mathrm{diag}(d))$ equals `extSqPoly d`. -/
theorem eulerDetPoly_extSquareEnd_diagonal {n : ℕ} {C : Type*} [CommRing C] [Invertible (2 : C)]
    (d : Fin n → C) :
    eulerDetPoly (extSquareEnd (Matrix.diagonal d)) = extSqPoly d := by
  rw [eulerDetPoly_of_eigenbasis (skewBasis n C) (extSquareEnd (Matrix.diagonal d))
    (fun p ↦ d p.1.1 * d p.1.2)]
  · rw [extSqPoly]
    exact Finset.prod_coe_sort (offDiagPairs n)
      (fun p ↦ 1 - Polynomial.C (d p.1 * d p.2) * Polynomial.X)
  · intro p
    apply Subtype.ext
    rw [extSquareEnd_apply_coe, Submodule.coe_smul, skewBasis_apply, skewOffDiagMat, mul_sub,
      sub_mul, diagonal_mul_single_mul_diagonal_transpose,
      diagonal_mul_single_mul_diagonal_transpose, mul_comm (d p.1.2) (d p.1.1), ← smul_sub]

/-- Unconditional symmetric–exterior polynomial factorization of
$\det(1 - X \cdot \mathrm{Asai}^+(\mathrm{diag}(d), \mathrm{diag}(d)))$ when $2 \in C^\times$. -/
theorem eulerDetPoly_asaiPlus_diagonal {n : ℕ} {C : Type*} [CommRing C] [Invertible (2 : C)]
    (d : Fin n → C) :
    eulerDetPoly (asaiPlusEnd (Matrix.diagonal d) (Matrix.diagonal d)) =
      symmSqPoly d * (extSqPoly d).comp (-Polynomial.X) := by
  rw [eulerDetPoly_asaiPlus_untwisted, eulerDetPoly_symmSquareEnd_diagonal,
    eulerDetPoly_extSquareEnd_diagonal]

/-- Unconditional symmetric–exterior polynomial factorization of
$\det(1 - X \cdot \mathrm{Asai}^-(\mathrm{diag}(d), \mathrm{diag}(d)))$ when $2 \in C^\times$. -/
theorem eulerDetPoly_asaiMinus_diagonal {n : ℕ} {C : Type*} [CommRing C] [Invertible (2 : C)]
    (d : Fin n → C) :
    eulerDetPoly (asaiMinusEnd (Matrix.diagonal d) (Matrix.diagonal d)) =
      (symmSqPoly d).comp (-Polynomial.X) * extSqPoly d := by
  rw [eulerDetPoly_asaiMinus_untwisted, eulerDetPoly_symmSquareEnd_diagonal,
    eulerDetPoly_extSquareEnd_diagonal]

/-- Reverse characteristic polynomial of the untwisted diagonal tensor pair
$\mathrm{diag}(a) \otimes \mathrm{diag}(b)$. -/
theorem eulerDetPoly_tensorPairEnd_diagonal {n : ℕ} {C : Type*} [CommRing C]
    (a b : Fin n → C) :
    eulerDetPoly (tensorPairEnd (Matrix.diagonal a) (Matrix.diagonal b)) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C (a i * b j) * Polynomial.X) := by
  rw [eulerDetPoly_of_eigenbasis (Matrix.stdBasis C (Fin n) (Fin n))
    (tensorPairEnd (Matrix.diagonal a) (Matrix.diagonal b)) (fun p ↦ a p.1 * b p.2)]
  · exact Fintype.prod_prod_type _
  · rintro ⟨i, j⟩
    rw [Matrix.stdBasis_eq_single, tensorPairEnd_apply, diagonal_mul_single_mul_diagonal_transpose]

/-- Product identity for untwisted diagonal Asai Euler polynomials:
$(P_{\mathrm{Sym}^2}(d)(X) P_{\Lambda^2}(d)(-X))
 (P_{\mathrm{Sym}^2}(d)(-X) P_{\Lambda^2}(d)(X)) =
 \prod_{i, j} (1 - (d_i d_j)^2 X^2) =
 \det(1 - X^2 (\mathrm{diag}(d^2) \otimes \mathrm{diag}(d^2)))$. -/
theorem asaiPlus_mul_asaiMinus_diagonal_eq_prod {n : ℕ} {C : Type*} [CommRing C]
    (d : Fin n → C) :
    eulerDetPoly (asaiPlusEnd (Matrix.diagonal d) (Matrix.diagonal d)) *
        eulerDetPoly (asaiMinusEnd (Matrix.diagonal d) (Matrix.diagonal d)) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C ((d i * d j) ^ 2) * Polynomial.X ^ 2) ∧
    (eulerDetPoly (tensorPairEnd (Matrix.diagonal fun i ↦ d i ^ 2)
        (Matrix.diagonal fun i ↦ d i ^ 2))).comp (Polynomial.X ^ 2) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C ((d i * d j) ^ 2) * Polynomial.X ^ 2) := by
  have hcomp :
      (eulerDetPoly (tensorPairEnd (Matrix.diagonal fun i ↦ d i ^ 2)
          (Matrix.diagonal fun i ↦ d i ^ 2))).comp (Polynomial.X ^ 2) =
        ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C ((d i * d j) ^ 2) * Polynomial.X ^ 2) := by
    rw [eulerDetPoly_tensorPairEnd_diagonal]
    change Polynomial.compRingHom (Polynomial.X ^ 2)
        (∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C (d i ^ 2 * d j ^ 2) * Polynomial.X)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← mul_pow]
    change (1 - Polynomial.C ((d i * d j) ^ 2) * Polynomial.X).comp (Polynomial.X ^ 2) = _
    simp
  refine ⟨?_, hcomp⟩
  have hmul : (fun i ↦ d i * d i) = fun i ↦ d i ^ 2 := funext fun i ↦ (sq (d i)).symm
  rw [eulerDetPoly_asaiPlus_mul_asaiMinus, diagonal_mul_diagonal, hmul, hcomp]

end PolynomialFactorization

end AsaiTensorFactorization.SymmetricExteriorSplit

end
