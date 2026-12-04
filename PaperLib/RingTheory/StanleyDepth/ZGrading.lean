module

public import PaperLib.RingTheory.StanleyDepth.Freeness

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Standard $\mathbb{Z}$-Grading and Coarsening of Multigradings

Standard total integer degree `totalIntDegree`, unit weight `zGradeWeight`, standard
$\mathbb{Z}$-grading `zGradedPiece` on `MvPolynomial σ K`, coordinate basis
`zGradedPieceOneBasis` of degree $1$, induced $\mathbb{Z}$-gradings (`submoduleZGradedPiece`,
`quotientZGradedPiece`, `shiftZGradedPiece`, `prodZGradedPiece`, `piZGradedPiece`), and
coarsening `coarsenMultigradedPiece` from $\mathbb{Z}^\sigma$-gradings to $\mathbb{Z}$-gradings.

## Main declarations

- `MvPolynomial.totalIntDegree`, `MvPolynomial.zGradeWeight`, `MvPolynomial.zGradedPiece`,
  `MvPolynomial.zGradedPieceOneBasis`, `MvPolynomial.finrank_zGradedPiece_one`,
  `MvPolynomial.finrank_zGradedPiece_eq_natCard`: total integer degree, standard
  $\mathbb{Z}$-grading on `MvPolynomial σ K`, degree-$1$ coordinate basis, and dimension formulas.
- `MvPolynomial.submoduleZGradedPiece`, `MvPolynomial.quotientZGradedPiece`,
  `MvPolynomial.shiftZGradedPiece`, `MvPolynomial.prodZGradedPiece`, `MvPolynomial.piZGradedPiece`:
  induced $\mathbb{Z}$-graded pieces, graded scalar actions, and direct-sum decompositions.
- `MvPolynomial.coarsenMultigradedPiece`, `MvPolynomial.coarsenMultigradedPiece_multigradedPiece`,
  `MvPolynomial.coarsenMultigradedPiece_quotientMultigradedPiece`,
  `MvPolynomial.coarsenMultigradedPiece_prodMultigradedPiece`: coarsening from
  $\mathbb{Z}^\sigma$-multigradings to $\mathbb{Z}$-gradings and compatibility lemmas.
-/

@[expose] public section

open DirectSum
open scoped Pointwise

namespace MvPolynomial

/-! ### 1. Standard $\mathbb{Z}$-grading on `MvPolynomial σ K` -/

section ZGrading
variable {K σ : Type*}

/-- Total integer degree `(σ →₀ ℤ) →+ ℤ` summing all coordinates of a multidegree. -/
noncomputable def totalIntDegree : (σ →₀ ℤ) →+ ℤ where
  toFun a := a.sum fun _ n ↦ n
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Definitional unfolding of `MvPolynomial.totalIntDegree`. -/
lemma totalIntDegree_def : (totalIntDegree (σ := σ)) =
    { toFun := fun a ↦ a.sum fun _ n ↦ n
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) } := rfl

@[simp, grind =] theorem totalIntDegree_apply (a : σ →₀ ℤ) :
    totalIntDegree a = a.sum fun _ n ↦ n := rfl

/-- Total integer degree of `Finsupp.single i n` is `n`. -/
@[grind =] theorem totalIntDegree_single (i : σ) (n : ℤ) :
    totalIntDegree (Finsupp.single i n) = n := by
  rw [totalIntDegree_apply, Finsupp.sum_single_index rfl]

/-- Total integer degree of `natToIntMultigrade α` equals `α.sum fun _ n ↦ (n : ℤ)`. -/
@[grind =] theorem totalIntDegree_natToIntMultigrade (α : σ →₀ ℕ) :
    totalIntDegree (natToIntMultigrade α) = α.sum fun _ n ↦ (n : ℤ) := by
  rw [totalIntDegree_apply, natToIntMultigrade_def, Finsupp.mapRange.addMonoidHom_apply]
  exact Finsupp.sum_mapRange_index fun _ ↦ rfl

/-- Standard unit weight `σ → ℤ` assigning degree `1 : ℤ` to every variable `i : σ`. -/
def zGradeWeight (σ : Type*) : σ → ℤ := fun _ ↦ 1

/-- Definitional unfolding of `MvPolynomial.zGradeWeight`. -/
lemma zGradeWeight_def (σ : Type*) : zGradeWeight σ = fun _ ↦ 1 := rfl

@[simp, grind =] theorem zGradeWeight_apply (i : σ) : zGradeWeight σ i = 1 := rfl

@[simp, grind =] theorem weight_zGradeWeight (α : σ →₀ ℕ) :
    Finsupp.weight (zGradeWeight σ) α = totalIntDegree (natToIntMultigrade α) := by
  rw [Finsupp.weight_apply, totalIntDegree_natToIntMultigrade]
  exact Finsupp.sum_congr fun _ _ ↦ by simp

private lemma exists_single_of_sum_natCast_eq_one {α : σ →₀ ℕ}
    (h : (α.sum fun _ n ↦ (n : ℤ)) = 1) : ∃ i : σ, α = Finsupp.single i 1 := by
  classical
  have hne : α ≠ 0 := by rintro rfl; simp [Finsupp.sum] at h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hsplit : (α i : ℤ) + ∑ j ∈ α.support.erase i, (α j : ℤ) = 1 :=
    (Finset.add_sum_erase α.support (fun x ↦ (α x : ℤ)) hi).trans h
  have hpos : (1 : ℤ) ≤ (α i : ℤ) :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  have hrem_nn : 0 ≤ ∑ j ∈ α.support.erase i, (α j : ℤ) :=
    Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg (α k)
  refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp; omega
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hji]
    by_contra hj0
    have hj_mem : j ∈ α.support.erase i :=
      Finset.mem_erase.mpr ⟨hji, Finsupp.mem_support_iff.mpr hj0⟩
    have hj_le : (α j : ℤ) ≤ ∑ k ∈ α.support.erase i, (α k : ℤ) :=
      Finset.single_le_sum (f := fun k ↦ (α k : ℤ)) (fun k _ ↦ Nat.cast_nonneg (α k)) hj_mem
    have hj_pos : (1 : ℤ) ≤ (α j : ℤ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hj0)
    omega

section CommSemiring
variable [CommSemiring K]

variable (K σ) in
/-- Standard $\mathbb{Z}$-graded piece of total degree `d : ℤ` in `MvPolynomial σ K`. -/
noncomputable def zGradedPiece : ℤ → Submodule K (MvPolynomial σ K) :=
  weightedHomogeneousSubmodule K (zGradeWeight σ)

variable (K σ) in
/-- Definitional unfolding of `MvPolynomial.zGradedPiece`. -/
lemma zGradedPiece_def : zGradedPiece K σ = weightedHomogeneousSubmodule K (zGradeWeight σ) := rfl

/-- `SetLike.GradedMonoid` instance on `zGradedPiece K σ`. -/
noncomputable instance instGradedMonoidZGradedPiece : SetLike.GradedMonoid (zGradedPiece K σ) := by
  rw [zGradedPiece_def]; exact WeightedHomogeneousSubmodule.gradedMonoid

/-- `DirectSum.Decomposition` instance on `zGradedPiece K σ`. -/
noncomputable instance instDecompositionZGradedPiece :
    DirectSum.Decomposition (zGradedPiece K σ) := by
  rw [zGradedPiece_def]; exact weightedDecomposition K (zGradeWeight σ)

/-- `GradedAlgebra` instance on `zGradedPiece K σ`. -/
noncomputable instance instGradedAlgebraZGradedPiece : GradedAlgebra (zGradedPiece K σ) where
  toDecomposition := instDecompositionZGradedPiece
  toGradedMonoid := instGradedMonoidZGradedPiece

@[simp, grind =] theorem mem_zGradedPiece_iff {d : ℤ} {p : MvPolynomial σ K} :
    p ∈ zGradedPiece K σ d ↔ ∀ ⦃α : σ →₀ ℕ⦄, p.coeff α ≠ 0 → (α.sum fun _ n ↦ (n : ℤ)) = d := by
  simp only [zGradedPiece_def, mem_weightedHomogeneousSubmodule, IsWeightedHomogeneous,
    weight_zGradeWeight, totalIntDegree_natToIntMultigrade]

/-- Every monomial `monomial α c` lies in `zGradedPiece K σ (∑ i, α i)`. -/
theorem monomial_mem_zGradedPiece (α : σ →₀ ℕ) (c : K) :
    monomial α c ∈ zGradedPiece K σ (totalIntDegree (natToIntMultigrade α)) := by
  rw [zGradedPiece_def, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial (zGradeWeight σ) α c (weight_zGradeWeight α)

/-- Every variable `X i` lies in `zGradedPiece K σ 1`. -/
theorem X_mem_zGradedPiece (i : σ) : (X i : MvPolynomial σ K) ∈ zGradedPiece K σ 1 := by
  simpa [X, totalIntDegree_single] using monomial_mem_zGradedPiece (Finsupp.single i 1) (1 : K)

/-- Every constant polynomial `C c` lies in `zGradedPiece K σ 0`. -/
theorem C_mem_zGradedPiece (c : K) : (C c : MvPolynomial σ K) ∈ zGradedPiece K σ 0 := by
  simpa using monomial_mem_zGradedPiece (0 : σ →₀ ℕ) c

/-- In negative degrees `d < 0`, `zGradedPiece K σ d` vanishes. -/
theorem zGradedPiece_of_neg {d : ℤ} (hd : d < 0) : zGradedPiece K σ d = ⊥ := by
  rw [eq_bot_iff]; intro p hp; rw [Submodule.mem_bot]; ext α
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; by_contra hc
  have hdeg := mem_zGradedPiece_iff.mp hp hc
  have hnn : 0 ≤ (α.sum fun _ n ↦ (n : ℤ)) := Finset.sum_nonneg fun k _ ↦ Nat.cast_nonneg (α k)
  omega

variable (K σ) in
/-- The degree-zero piece `zGradedPiece K σ 0` is the `K`-span of `1`. -/
theorem zGradedPiece_zero : zGradedPiece K σ 0 = Submodule.span K {(1 : MvPolynomial σ K)} := by
  classical
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · have hpC : p = p.coeff 0 • (1 : MvPolynomial σ K) := by
      ext α; by_cases hα : α = 0
      · subst hα; simp
      · have hc0 : p.coeff α = 0 := by
          by_contra hc
          obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hα
          have hpos : (1 : ℤ) ≤ (α i : ℤ) :=
            Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
          have hle : (α i : ℤ) ≤ α.sum fun _ n ↦ (n : ℤ) :=
            Finset.single_le_sum (f := fun k ↦ (α k : ℤ)) (fun k _ ↦ Nat.cast_nonneg (α k)) hi
          have hdeg := mem_zGradedPiece_iff.mp hp hc; omega
        rw [hc0, coeff_smul, coeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hα]
    exact hpC ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using C_mem_zGradedPiece (σ := σ) (1 : K)

variable (K σ) in
/-- Canonical `K`-linear map `(σ →₀ K) →ₗ[K] zGradedPiece K σ 1` sending `single i 1` to `X i`. -/
noncomputable def zGradedPieceOneMap : (σ →₀ K) →ₗ[K] zGradedPiece K σ 1 :=
  Finsupp.linearCombination K fun i : σ ↦ (⟨X i, X_mem_zGradedPiece i⟩ : zGradedPiece K σ 1)

variable (K σ) in
/-- `zGradedPieceOneMap K σ` is bijective. -/
theorem zGradedPieceOneMap_bijective : Function.Bijective (zGradedPieceOneMap K σ) := by
  classical
  let v : σ → zGradedPiece K σ 1 := fun i ↦ ⟨X i, X_mem_zGradedPiece i⟩
  let φ : (σ →₀ K) →ₗ[K] zGradedPiece K σ 1 := Finsupp.linearCombination K v
  change Function.Bijective φ
  refine ⟨fun c₁ c₂ hc ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · ext j
    have hj := congrArg (fun q : MvPolynomial σ K ↦ q.coeff (Finsupp.single j 1))
      (congrArg Subtype.val hc)
    have hcoeff (c : σ →₀ K) :
        ((φ c : zGradedPiece K σ 1) : MvPolynomial σ K).coeff (Finsupp.single j 1) = c j := by
      have hcoe : (c.sum fun i a ↦ (a • v i : zGradedPiece K σ 1)).1 =
          ∑ i ∈ c.support, c i • (X i : MvPolynomial σ K) :=
        map_sum (zGradedPiece K σ 1).subtype _ _
      change (c.sum fun i a ↦ (a • v i : zGradedPiece K σ 1)).1.coeff (Finsupp.single j 1) = c j
      rw [hcoe, coeff_sum]
      have hs (i : σ) (hij : i ≠ j) : Finsupp.single i 1 ≠ Finsupp.single j 1 :=
        fun heq ↦ hij (Finsupp.single_left_injective (by norm_num) heq)
      by_cases hjc : j ∈ c.support
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [X, coeff_monomial, hs i hij])
          (fun hnot ↦ absurd hjc hnot)]; simp [X]
      · rw [Finset.sum_eq_zero fun i hi ↦
          by simp [X, coeff_monomial, hs i (fun heq ↦ hjc (heq ▸ hi))]]
        exact (Finsupp.notMem_support_iff.mp hjc).symm
    rwa [hcoeff c₁, hcoeff c₂] at hj
  · have hex (α : σ →₀ ℕ) (hα : α ∈ p.support) : ∃ i : σ, α = Finsupp.single i 1 :=
      exists_single_of_sum_natCast_eq_one (mem_zGradedPiece_iff.mp hp (mem_support_iff.mp hα))
    let idx (α : σ →₀ ℕ) (hα : α ∈ p.support) : σ := (hex α hα).choose
    let c : σ →₀ K := ∑ α ∈ p.support.attach, Finsupp.single (idx α.1 α.2) (p.coeff α.1)
    refine ⟨c, Subtype.ext ?_⟩; change (φ c : MvPolynomial σ K) = p; rw [map_sum φ]
    have hcoe : ((∑ α ∈ p.support.attach,
        φ (Finsupp.single (idx α.1 α.2) (p.coeff α.1)) : zGradedPiece K σ 1) :
          MvPolynomial σ K) =
        ∑ α ∈ p.support.attach, p.coeff α.1 • (X (idx α.1 α.2) : MvPolynomial σ K) := by
      simp [φ, v]
    have hpsum : p = ∑ α ∈ p.support.attach, monomial α.1 (p.coeff α.1) := by
      rw [Finset.sum_attach p.support fun α ↦ monomial α (p.coeff α)]
      exact (support_sum_monomial_coeff p).symm
    rw [hcoe]; conv_rhs => rw [hpsum]
    refine Finset.sum_congr rfl fun ⟨α, hα⟩ _ ↦ ?_
    dsimp only; conv_lhs => rw [X, smul_monomial, smul_eq_mul, mul_one]
    exact congrArg (fun β ↦ monomial β (p.coeff α)) (hex α hα).choose_spec.symm

variable (K σ) in
/-- Canonical `K`-basis of `zGradedPiece K σ 1` indexed by `σ` and given by `X i`. -/
noncomputable def zGradedPieceOneBasis : Module.Basis σ K (zGradedPiece K σ 1) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective _ (zGradedPieceOneMap_bijective K σ)).symm

@[simp, grind =] theorem zGradedPieceOneBasis_apply (i : σ) :
    ((zGradedPieceOneBasis K σ i : zGradedPiece K σ 1) : MvPolynomial σ K) = X i := by
  change (((LinearEquiv.ofBijective (zGradedPieceOneMap K σ)
    (zGradedPieceOneMap_bijective K σ)) (Finsupp.single i 1) : zGradedPiece K σ 1) :
      MvPolynomial σ K) = X i
  rw [LinearEquiv.ofBijective_apply]; simp [zGradedPieceOneMap]

/-- Over finitely many variables, every `zGradedPiece K σ d` is finitely generated over `K`. -/
instance instModuleFiniteZGradedPiece [Finite σ] (d : ℤ) :
    Module.Finite K (zGradedPiece K σ d) := by
  rw [Module.Finite.iff_fg]
  by_cases hd : d < 0
  · rw [zGradedPiece_of_neg hd]; exact Submodule.fg_bot
  · push Not at hd
    have heq : zGradedPiece K σ d = homogeneousSubmodule σ K d.toNat := by
      ext p; rw [mem_zGradedPiece_iff, mem_homogeneousSubmodule, IsHomogeneous]
      refine forall_congr' fun α ↦ imp_congr_right fun _ ↦ ?_
      change (α.sum fun _ n ↦ (n : ℤ)) = d ↔ Finsupp.weight (1 : σ → ℕ) α = d.toNat
      rw [Finsupp.weight_apply]
      have hsum : (α.sum fun i n ↦ n • (1 : σ → ℕ) i) = α.sum fun _ n ↦ n := by simp
      have hcast : ((α.sum fun _ n ↦ n : ℕ) : ℤ) = α.sum fun _ n ↦ (n : ℤ) := by
        simp [Finsupp.sum]
      rw [hsum, ← hcast]; omega
    exact heq ▸ homogeneousSubmodule_fg σ K d.toNat

end CommSemiring

/-- Over a field `K`, `zGradedPiece K σ 0` has dimension `1`. -/
@[simp, grind =] theorem finrank_zGradedPiece_zero (K σ : Type*) [Field K] :
    Module.finrank K (zGradedPiece K σ 0) = 1 := by
  rw [zGradedPiece_zero]; exact finrank_span_singleton (one_ne_zero (α := MvPolynomial σ K))

/-- Over `[Field K] [Fintype σ]`, `zGradedPiece K σ 1` has dimension `Fintype.card σ`. -/
@[simp, grind =] theorem finrank_zGradedPiece_one (K σ : Type*) [Field K] [Fintype σ] :
    Module.finrank K (zGradedPiece K σ 1) = Fintype.card σ :=
  Module.finrank_eq_card_basis (zGradedPieceOneBasis K σ)

/-- Over `[CommRing R] [StrongRankCondition R]`, `finrank R (zGradedPiece R σ d)`
equals `Nat.card` of the exponent vectors summing to `d`. -/
theorem finrank_zGradedPiece_eq_natCard {R : Type*} [CommRing R]
    [StrongRankCondition R] [Fintype σ] (d : ℤ) :
    Module.finrank R (zGradedPiece R σ d) =
      Nat.card {α : σ →₀ ℕ // (∑ i : σ, α i : ℤ) = d} := by
  rw [zGradedPiece_def, weightedHomogeneousSubmodule_eq_finsupp_supported,
    (AddMonoidAlgebra.supportedEquivFinsupp _).finrank_eq,
    Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun α ↦ ?_)
  change (Finsupp.weight (zGradeWeight σ) α = d) ↔ (∑ i : σ, (α i : ℤ)) = d
  rw [weight_zGradeWeight, totalIntDegree_natToIntMultigrade, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

end ZGrading

/-! ### 2. Induced $\mathbb{Z}$-gradings and coarsening -/

section InducedZGradings
variable {K σ M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
  [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]

/-- Induced $\mathbb{Z}$-graded pieces on a submodule `U : Submodule (MvPolynomial σ K) M`. -/
noncomputable def submoduleZGradedPiece (ℳ : ℤ → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) : ℤ → Submodule K U :=
  fun d ↦ (ℳ d).comap (U.subtype.restrictScalars K)

/-- Definitional unfolding of `MvPolynomial.submoduleZGradedPiece`. -/
lemma submoduleZGradedPiece_def (ℳ : ℤ → Submodule K M) (U : Submodule (MvPolynomial σ K) M) :
    submoduleZGradedPiece ℳ U = fun d ↦ (ℳ d).comap (U.subtype.restrictScalars K) := rfl

@[simp, grind =] theorem submoduleZGradedPiece_apply (ℳ : ℤ → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) (d : ℤ) :
    submoduleZGradedPiece ℳ U d = (ℳ d).comap (U.subtype.restrictScalars K) := rfl

@[grind =] theorem mem_submoduleZGradedPiece_iff {ℳ : ℤ → Submodule K M}
    {U : Submodule (MvPolynomial σ K) M} {d : ℤ} {u : U} :
    u ∈ submoduleZGradedPiece ℳ U d ↔ (u : M) ∈ ℳ d := Iff.rfl

/-- Induced graded scalar multiplication on a $\mathbb{Z}$-graded submodule `U ≤ M`. -/
instance instGradedSMulSubmoduleZGradedPiece {ℳ : ℤ → Submodule K M}
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (U : Submodule (MvPolynomial σ K) M) :
    SetLike.GradedSMul (zGradedPiece K σ) (submoduleZGradedPiece ℳ U) where
  smul_mem _ _ _ _ hf hu := by
    rw [mem_submoduleZGradedPiece_iff, Submodule.coe_smul]
    exact SetLike.GradedSMul.smul_mem hf hu

/-- Induced `DirectSum.Decomposition` on a $\mathbb{Z}$-homogeneous submodule `U`. -/
@[instance_reducible] noncomputable def submoduleZDecomposition {ℳ : ℤ → Submodule K M}
    [DirectSum.Decomposition ℳ] {U : Submodule (MvPolynomial σ K) M} (hU : U.IsHomogeneous ℳ) :
    DirectSum.Decomposition (submoduleZGradedPiece ℳ U) :=
  TauCeti.DirectSum.Decomposition.restrict ℳ (submoduleZGradedPiece ℳ U)
    (U.subtype.restrictScalars K) Subtype.val_injective (fun _ _ ↦ Iff.rfl)
    fun d x ↦ ⟨⟨_, hU d x.2⟩, rfl⟩

/-- Induced $\mathbb{Z}$-graded pieces on a quotient `M ⧸ U`. -/
noncomputable def quotientZGradedPiece (ℳ : ℤ → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) : ℤ → Submodule K (M ⧸ U) :=
  fun d ↦ (ℳ d).map (U.mkQ.restrictScalars K)

/-- Definitional unfolding of `MvPolynomial.quotientZGradedPiece`. -/
lemma quotientZGradedPiece_def (ℳ : ℤ → Submodule K M) (U : Submodule (MvPolynomial σ K) M) :
    quotientZGradedPiece ℳ U = fun d ↦ (ℳ d).map (U.mkQ.restrictScalars K) := rfl

@[simp, grind =] theorem quotientZGradedPiece_apply (ℳ : ℤ → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) (d : ℤ) :
    quotientZGradedPiece ℳ U d = (ℳ d).map (U.mkQ.restrictScalars K) := rfl

@[grind =] theorem mem_quotientZGradedPiece_iff {ℳ : ℤ → Submodule K M}
    {U : Submodule (MvPolynomial σ K) M} {d : ℤ} {y : M ⧸ U} :
    y ∈ quotientZGradedPiece ℳ U d ↔ ∃ x ∈ ℳ d, (Submodule.Quotient.mk x : M ⧸ U) = y := by simp

/-- Quotient projection maps degree-`d` elements into `quotientZGradedPiece ℳ U d`. -/
theorem mk_mem_quotientZGradedPiece {ℳ : ℤ → Submodule K M}
    (U : Submodule (MvPolynomial σ K) M) {d : ℤ} {x : M} (hx : x ∈ ℳ d) :
    (Submodule.Quotient.mk x : M ⧸ U) ∈ quotientZGradedPiece ℳ U d := ⟨x, hx, rfl⟩

/-- Induced graded scalar multiplication on a $\mathbb{Z}$-graded quotient `M ⧸ U`. -/
instance instGradedSMulQuotientZGradedPiece {ℳ : ℤ → Submodule K M}
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (U : Submodule (MvPolynomial σ K) M) :
    SetLike.GradedSMul (zGradedPiece K σ) (quotientZGradedPiece ℳ U) where
  smul_mem _ _ f _ hf := by
    rintro ⟨x, hx, rfl⟩; exact ⟨f • x, SetLike.GradedSMul.smul_mem hf hx, rfl⟩

/-- Induced `DirectSum.Decomposition` on `M ⧸ U` for a $\mathbb{Z}$-homogeneous submodule `U`. -/
@[instance_reducible] noncomputable def quotientZDecomposition {ℳ : ℤ → Submodule K M}
    [DirectSum.Decomposition ℳ] {U : Submodule (MvPolynomial σ K) M} (hU : U.IsHomogeneous ℳ) :
    DirectSum.Decomposition (quotientZGradedPiece ℳ U) := by
  let _ : DirectSum.Decomposition (submoduleZGradedPiece ℳ U) := submoduleZDecomposition hU
  have hspan := congrArg (Submodule.map (U.subtype.restrictScalars K))
    (DirectSum.Decomposition.isInternal (submoduleZGradedPiece ℳ U)).submodule_iSup_eq_top
  simp only [Submodule.map_iSup, submoduleZGradedPiece_apply, Submodule.map_comap_eq,
    Submodule.map_top, LinearMap.range_restrictScalars, Submodule.range_subtype] at hspan
  have hind : iSupIndep (quotientZGradedPiece ℳ U) :=
    iSupIndep.map_of_ker_inf_iSup_le (DirectSum.Decomposition.isInternal ℳ).submodule_iSupIndep
      (U.mkQ.restrictScalars K)
      (by simpa only [LinearMap.ker_restrictScalars, Submodule.ker_mkQ, inf_comm] using
        inf_le_left.trans_eq hspan.symm)
  have htop : iSup (quotientZGradedPiece ℳ U) = ⊤ := by
    change (⨆ d, (ℳ d).map (U.mkQ.restrictScalars K)) = ⊤
    rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal ℳ).submodule_iSup_eq_top,
      Submodule.map_top, LinearMap.range_restrictScalars, Submodule.range_mkQ,
      Submodule.restrictScalars_top]
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop).chooseDecomposition

end InducedZGradings

section ShiftProdPiZGrading
variable {K σ M M₁ M₂ : Type*} [CommRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]

/-- Degree-shifted $\mathbb{Z}$-graded pieces `M(-s)_d = M_{d - s}`. -/
def shiftZGradedPiece (ℳ : ℤ → Submodule K M) (s : ℤ) : ℤ → Submodule K M := fun d ↦ ℳ (d - s)

/-- Definitional unfolding of `MvPolynomial.shiftZGradedPiece`. -/
lemma shiftZGradedPiece_def (ℳ : ℤ → Submodule K M) (s : ℤ) :
    shiftZGradedPiece ℳ s = fun d ↦ ℳ (d - s) := rfl

@[simp, grind =] theorem shiftZGradedPiece_apply (ℳ : ℤ → Submodule K M) (s d : ℤ) :
    shiftZGradedPiece ℳ s d = ℳ (d - s) := rfl

@[simp, grind =] theorem mem_shiftZGradedPiece_iff {ℳ : ℤ → Submodule K M} {s d : ℤ} {x : M} :
    x ∈ shiftZGradedPiece ℳ s d ↔ x ∈ ℳ (d - s) := Iff.rfl

/-- Induced graded scalar multiplication on `shiftZGradedPiece ℳ s`. -/
instance instGradedSMulShiftZGradedPiece [Module (MvPolynomial σ K) M]
    {ℳ : ℤ → Submodule K M} [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (s : ℤ) :
    SetLike.GradedSMul (zGradedPiece K σ) (shiftZGradedPiece ℳ s) where
  smul_mem a b f x hf hx := by
    rw [mem_shiftZGradedPiece_iff, vadd_eq_add, add_sub_assoc]
    change f • x ∈ ℳ (a +ᵥ (b - s)); exact SetLike.GradedSMul.smul_mem hf hx

/-- Induced `DirectSum.Decomposition` on `shiftZGradedPiece ℳ s`. -/
@[instance_reducible] noncomputable def shiftZDecomposition (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] (s : ℤ) : DirectSum.Decomposition (shiftZGradedPiece ℳ s) :=
  (DirectSum.IsInternal.comp_equiv (DirectSum.Decomposition.isInternal ℳ)
    (Equiv.subRight s)).chooseDecomposition

/-- Componentwise $\mathbb{Z}$-graded pieces on the binary product `M₁ × M₂`. -/
def prodZGradedPiece (ℳ₁ : ℤ → Submodule K M₁) (ℳ₂ : ℤ → Submodule K M₂) :
    ℤ → Submodule K (M₁ × M₂) := fun d ↦ (ℳ₁ d).prod (ℳ₂ d)

/-- Definitional unfolding of `MvPolynomial.prodZGradedPiece`. -/
lemma prodZGradedPiece_def (ℳ₁ : ℤ → Submodule K M₁) (ℳ₂ : ℤ → Submodule K M₂) :
    prodZGradedPiece ℳ₁ ℳ₂ = fun d ↦ (ℳ₁ d).prod (ℳ₂ d) := rfl

@[simp, grind =] theorem prodZGradedPiece_apply (ℳ₁ : ℤ → Submodule K M₁)
    (ℳ₂ : ℤ → Submodule K M₂) (d : ℤ) : prodZGradedPiece ℳ₁ ℳ₂ d = (ℳ₁ d).prod (ℳ₂ d) := rfl

@[grind =] theorem mem_prodZGradedPiece_iff {ℳ₁ : ℤ → Submodule K M₁} {ℳ₂ : ℤ → Submodule K M₂}
    {d : ℤ} {x : M₁ × M₂} : x ∈ prodZGradedPiece ℳ₁ ℳ₂ d ↔ x.1 ∈ ℳ₁ d ∧ x.2 ∈ ℳ₂ d := Iff.rfl

/-- Induced graded scalar multiplication on `prodZGradedPiece ℳ₁ ℳ₂`. -/
instance instGradedSMulProdZGradedPiece [Module (MvPolynomial σ K) M₁]
    [Module (MvPolynomial σ K) M₂] {ℳ₁ : ℤ → Submodule K M₁} {ℳ₂ : ℤ → Submodule K M₂}
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ₁] [SetLike.GradedSMul (zGradedPiece K σ) ℳ₂] :
    SetLike.GradedSMul (zGradedPiece K σ) (prodZGradedPiece ℳ₁ ℳ₂) where
  smul_mem _ _ _ _ hf hx :=
    ⟨SetLike.GradedSMul.smul_mem hf hx.1, SetLike.GradedSMul.smul_mem hf hx.2⟩

/-- Induced `DirectSum.Decomposition` on `prodZGradedPiece ℳ₁ ℳ₂`. -/
@[instance_reducible] noncomputable def prodZDecomposition (ℳ₁ : ℤ → Submodule K M₁)
    [DirectSum.Decomposition ℳ₁] (ℳ₂ : ℤ → Submodule K M₂) [DirectSum.Decomposition ℳ₂] :
    DirectSum.Decomposition (prodZGradedPiece ℳ₁ ℳ₂) := by
  refine (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_).chooseDecomposition
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hv0 d hd
    have hv1 : ∑ j ∈ s, (v j).1 = 0 := by
      simpa using (map_sum (LinearMap.fst K M₁ M₂) v s).symm.trans (by simp [hv0])
    have hv2 : ∑ j ∈ s, (v j).2 = 0 := by
      simpa using (map_sum (LinearMap.snd K M₁ M₂) v s).symm.trans (by simp [hv0])
    exact Prod.ext
      ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero ℳ₁).mp
        (DirectSum.Decomposition.isInternal ℳ₁).submodule_iSupIndep s (fun j ↦ (v j).1)
        (fun j hj ↦ (hv j hj).1) hv1 d hd)
      ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero ℳ₂).mp
        (DirectSum.Decomposition.isInternal ℳ₂).submodule_iSupIndep s (fun j ↦ (v j).2)
        (fun j hj ↦ (hv j hj).2) hv2 d hd)
  · rw [eq_top_iff]; rintro ⟨x₁, x₂⟩ -
    obtain ⟨c₁, hc₁, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ℳ₁ x₁).mp
      ((DirectSum.Decomposition.isInternal ℳ₁).submodule_iSup_eq_top ▸ Submodule.mem_top)
    obtain ⟨c₂, hc₂, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp ℳ₂ x₂).mp
      ((DirectSum.Decomposition.isInternal ℳ₂).submodule_iSup_eq_top ▸ Submodule.mem_top)
    have h1 : (c₁.sum fun _ y ↦ y, (0 : M₂)) ∈ iSup (prodZGradedPiece ℳ₁ ℳ₂) := by
      rw [show (c₁.sum fun _ y ↦ y, (0 : M₂)) = ∑ d ∈ c₁.support, (c₁ d, (0 : M₂)) by
        ext <;> simp [Finsupp.sum, Prod.fst_sum, Prod.snd_sum]]
      exact Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ⟨hc₁ d, (ℳ₂ d).zero_mem⟩
    have h2 : ((0 : M₁), c₂.sum fun _ y ↦ y) ∈ iSup (prodZGradedPiece ℳ₁ ℳ₂) := by
      rw [show ((0 : M₁), c₂.sum fun _ y ↦ y) = ∑ d ∈ c₂.support, ((0 : M₁), c₂ d) by
        ext <;> simp [Finsupp.sum, Prod.fst_sum, Prod.snd_sum]]
      exact Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ⟨(ℳ₁ d).zero_mem, hc₂ d⟩
    simpa using Submodule.add_mem _ h1 h2

/-- Componentwise $\mathbb{Z}$-graded pieces on an indexed product `∀ i : ι, N i`. -/
def piZGradedPiece {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    (ℳ : ∀ i, ℤ → Submodule K (N i)) : ℤ → Submodule K (∀ i, N i) :=
  fun d ↦ Submodule.pi Set.univ fun i ↦ ℳ i d

/-- Definitional unfolding of `MvPolynomial.piZGradedPiece`. -/
lemma piZGradedPiece_def {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] (ℳ : ∀ i, ℤ → Submodule K (N i)) :
    piZGradedPiece ℳ = fun d ↦ Submodule.pi Set.univ fun i ↦ ℳ i d := rfl

@[simp, grind =] theorem piZGradedPiece_apply {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] (ℳ : ∀ i, ℤ → Submodule K (N i)) (d : ℤ) :
    piZGradedPiece ℳ d = Submodule.pi Set.univ fun i ↦ ℳ i d := rfl

/-- Membership in `piZGradedPiece ℳ d` holds coordinatewise. -/
@[grind =] theorem mem_piZGradedPiece_iff {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)] {ℳ : ∀ i, ℤ → Submodule K (N i)} {d : ℤ}
    {x : ∀ i, N i} : x ∈ piZGradedPiece ℳ d ↔ ∀ i, x i ∈ ℳ i d := by
  simp [piZGradedPiece_apply]

/-- Induced graded scalar multiplication on `piZGradedPiece ℳ`. -/
instance instGradedSMulPiZGradedPiece {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] [∀ i, Module (MvPolynomial σ K) (N i)]
    {ℳ : ∀ i, ℤ → Submodule K (N i)} [∀ i, SetLike.GradedSMul (zGradedPiece K σ) (ℳ i)] :
    SetLike.GradedSMul (zGradedPiece K σ) (piZGradedPiece ℳ) where
  smul_mem _ _ _ _ hf hx := mem_piZGradedPiece_iff.mpr fun i ↦
    SetLike.GradedSMul.smul_mem hf (mem_piZGradedPiece_iff.mp hx i)

/-- Induced `DirectSum.Decomposition` on a finite product `piZGradedPiece ℳ`. -/
@[instance_reducible] noncomputable def piZDecomposition {ι : Type*} [Fintype ι] {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    (ℳ : ∀ i, ℤ → Submodule K (N i)) [∀ i, DirectSum.Decomposition (ℳ i)] :
    DirectSum.Decomposition (piZGradedPiece ℳ) := by
  classical
  refine (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_).chooseDecomposition
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hv0 d hd; ext i
    have hvi : ∑ j ∈ s, v j i = 0 := by
      simpa using (map_sum (LinearMap.proj (R := K) (φ := N) i) v s).symm.trans (by simp [hv0])
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero (ℳ i)).mp
      (DirectSum.Decomposition.isInternal (ℳ i)).submodule_iSupIndep s (fun j ↦ v j i)
      (fun j hj ↦ mem_piZGradedPiece_iff.mp (hv j hj) i) hvi d hd
  · rw [eq_top_iff]; intro x _
    rw [show x = ∑ i : ι, Pi.single i (x i) by ext j; simp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp (ℳ i) (x i)).mp
      ((DirectSum.Decomposition.isInternal (ℳ i)).submodule_iSup_eq_top ▸ Submodule.mem_top)
    rw [show Pi.single i (x i) = ∑ d ∈ c.support, Pi.single i (c d) from
      (congrArg (Pi.single i) hsum.symm).trans (map_sum (LinearMap.single K N i) _ _)]
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d (mem_piZGradedPiece_iff.mpr ?_)
    intro j; by_cases hji : j = i
    · subst hji; simpa using hc d
    · simp [Pi.single_eq_of_ne hji]

end ShiftProdPiZGrading

section Coarsening
variable {K σ M : Type*} [CommSemiring K] [AddCommMonoid M] [Module K M]

/-- Coarsening a $\mathbb{Z}^\sigma$-grading `ℳ` to a $\mathbb{Z}$-grading by summing over fibers
of `totalIntDegree`. -/
noncomputable def coarsenMultigradedPiece (ℳ : (σ →₀ ℤ) → Submodule K M) : ℤ → Submodule K M :=
  fun d ↦ ⨆ (a : σ →₀ ℤ) (_ : totalIntDegree a = d), ℳ a

/-- Definitional unfolding of `MvPolynomial.coarsenMultigradedPiece`. -/
lemma coarsenMultigradedPiece_def (ℳ : (σ →₀ ℤ) → Submodule K M) :
    coarsenMultigradedPiece ℳ = fun d ↦ ⨆ (a : σ →₀ ℤ) (_ : totalIntDegree a = d), ℳ a := rfl

@[simp, grind =] theorem coarsenMultigradedPiece_apply (ℳ : (σ →₀ ℤ) → Submodule K M) (d : ℤ) :
    coarsenMultigradedPiece ℳ d = ⨆ (a : σ →₀ ℤ) (_ : totalIntDegree a = d), ℳ a := rfl

/-- Every homogeneous piece `ℳ a` sits inside `coarsenMultigradedPiece ℳ (totalIntDegree a)`. -/
theorem le_coarsenMultigradedPiece (ℳ : (σ →₀ ℤ) → Submodule K M) (a : σ →₀ ℤ) :
    ℳ a ≤ coarsenMultigradedPiece ℳ (totalIntDegree a) := le_iSup₂_of_le a rfl le_rfl

/-- Coarsening preserves `DirectSum.Decomposition`. -/
@[instance_reducible] noncomputable def coarsenDecomposition [DecidableEq (σ →₀ ℤ)]
    (ℳ : (σ →₀ ℤ) → Submodule K M) [DirectSum.Decomposition ℳ] :
    DirectSum.Decomposition (coarsenMultigradedPiece ℳ) :=
  ((DirectSum.Decomposition.isInternal ℳ).iSup_fiber totalIntDegree).chooseDecomposition

/-- Coarsening transports `SetLike.GradedSMul (multigradedPiece K σ) ℳ` to
`SetLike.GradedSMul (zGradedPiece K σ) (coarsenMultigradedPiece ℳ)`. -/
instance instGradedSMulCoarsenMultigradedPiece [Module (MvPolynomial σ K) M]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [SetLike.GradedSMul (multigradedPiece K σ) ℳ] :
    SetLike.GradedSMul (zGradedPiece K σ) (coarsenMultigradedPiece ℳ) where
  smul_mem d₁ d₂ f x hf hx := by
    rw [coarsenMultigradedPiece_apply, iSup_subtype'] at hx
    refine Submodule.iSup_induction (fun a : {a : σ →₀ ℤ // totalIntDegree a = d₂} ↦ ℳ a.1)
      (motive := fun y ↦ f • y ∈ coarsenMultigradedPiece ℳ (d₁ +ᵥ d₂)) hx
      (fun ⟨a, ha⟩ y hy ↦ ?_) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
    rw [← support_sum_monomial_coeff f, Finset.sum_smul]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hdeg : totalIntDegree (natToIntMultigrade α + a) = d₁ +ᵥ d₂ := by
      rw [map_add, totalIntDegree_natToIntMultigrade,
        mem_zGradedPiece_iff.mp hf (mem_support_iff.mp hα), ha, vadd_eq_add]
    rw [← hdeg]; refine le_coarsenMultigradedPiece ℳ (natToIntMultigrade α + a) ?_
    change _ ∈ ℳ (natToIntMultigrade α +ᵥ a)
    exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece α (f.coeff α)) hy

variable (K σ) in
/-- Coarsening `multigradedPiece K σ` along `totalIntDegree` yields `zGradedPiece K σ`. -/
@[simp, grind =] theorem coarsenMultigradedPiece_multigradedPiece :
    coarsenMultigradedPiece (multigradedPiece K σ) = zGradedPiece K σ := by
  funext d
  refine le_antisymm (iSup₂_le fun a ha p hp ↦ mem_zGradedPiece_iff.mpr fun α hc ↦ ?_)
    (fun p hp ↦ ?_)
  · rw [← totalIntDegree_natToIntMultigrade, mem_multigradedPiece_iff.mp hp hc, ha]
  · rw [← support_sum_monomial_coeff p]; refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hdeg : totalIntDegree (natToIntMultigrade α) = d :=
      (totalIntDegree_natToIntMultigrade α).trans
        (mem_zGradedPiece_iff.mp hp (mem_support_iff.mp hα))
    rw [← hdeg]; exact le_coarsenMultigradedPiece (multigradedPiece K σ) (natToIntMultigrade α)
      (monomial_mem_multigradedPiece α (p.coeff α))

end Coarsening

/-- Coarsening commutes with `quotientMultigradedPiece`. -/
theorem coarsenMultigradedPiece_quotientMultigradedPiece {K σ M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] (ℳ : (σ →₀ ℤ) → Submodule K M)
    (U : Submodule (MvPolynomial σ K) M) :
    coarsenMultigradedPiece (quotientMultigradedPiece ℳ U) =
      quotientZGradedPiece (coarsenMultigradedPiece ℳ) U := by
  funext d; simp [coarsenMultigradedPiece_apply, quotientZGradedPiece_apply,
    quotientMultigradedPiece_apply, Submodule.map_iSup]

/-- Coarsening commutes with `prodMultigradedPiece`. -/
theorem coarsenMultigradedPiece_prodMultigradedPiece {K σ M₁ M₂ : Type*} [CommRing K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (ℳ₁ : (σ →₀ ℤ) → Submodule K M₁) (ℳ₂ : (σ →₀ ℤ) → Submodule K M₂) :
    coarsenMultigradedPiece (prodMultigradedPiece ℳ₁ ℳ₂) =
      prodZGradedPiece (coarsenMultigradedPiece ℳ₁) (coarsenMultigradedPiece ℳ₂) := by
  funext d
  refine le_antisymm (iSup₂_le fun a ha x hx ↦ ?_) ?_
  · rw [← ha]; exact ⟨le_coarsenMultigradedPiece ℳ₁ a hx.1, le_coarsenMultigradedPiece ℳ₂ a hx.2⟩
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  have h1 : (x₁, (0 : M₂)) ∈ coarsenMultigradedPiece (prodMultigradedPiece ℳ₁ ℳ₂) d := by
    rw [coarsenMultigradedPiece_apply, iSup_subtype'] at hx₁
    refine Submodule.iSup_induction (fun a : {a : σ →₀ ℤ // totalIntDegree a = d} ↦ ℳ₁ a.1)
      (motive := fun y ↦ (y, (0 : M₂)) ∈ coarsenMultigradedPiece (prodMultigradedPiece ℳ₁ ℳ₂) d)
      hx₁ (fun ⟨a, ha⟩ y hy ↦ ha ▸ le_coarsenMultigradedPiece _ a ⟨hy, (ℳ₂ a).zero_mem⟩)
      (Submodule.zero_mem _) (fun _ _ h₁' h₂' ↦ by simpa using Submodule.add_mem _ h₁' h₂')
  have h2 : ((0 : M₁), x₂) ∈ coarsenMultigradedPiece (prodMultigradedPiece ℳ₁ ℳ₂) d := by
    rw [coarsenMultigradedPiece_apply, iSup_subtype'] at hx₂
    refine Submodule.iSup_induction (fun a : {a : σ →₀ ℤ // totalIntDegree a = d} ↦ ℳ₂ a.1)
      (motive := fun y ↦ ((0 : M₁), y) ∈ coarsenMultigradedPiece (prodMultigradedPiece ℳ₁ ℳ₂) d)
      hx₂ (fun ⟨a, ha⟩ y hy ↦ ha ▸ le_coarsenMultigradedPiece _ a ⟨(ℳ₁ a).zero_mem, hy⟩)
      (Submodule.zero_mem _) (fun _ _ h₁' h₂' ↦ by simpa using Submodule.add_mem _ h₁' h₂')
  simpa using Submodule.add_mem _ h1 h2

end MvPolynomial
