module

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.Optimization.SumOfSquares.GramMatrix

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Newton Polytope Reduction, Basis-Indexed Sparse SOS Cones, and Parity Midpoint Closure

Foundational polytope, sparse Gram-matrix, and parity-decomposition machinery for term-sparsity
hierarchies over `ℝ`:

1. **Newton polytope basis and Reznick's theorem**: building on `MvPolynomial.newtonPolytope` and
   `MvPolynomial.exponentCast` from `PaperLib.Algebra.Tropical.NewtonPolytope`, we define
   `PaperLib.MvPolynomial.newtonPolytopeBasis f` and prove Reznick's theorem
   (`PaperLib.MvPolynomial.support_subset_newtonPolytopeBasis_of_sum_sq`,
   `PaperLib.MvPolynomial.exists_sumSq_support_subset_newtonPolytopeBasis`).
2. **Basis-indexed Gram polynomials, moment/localizing matrices, and sparse SOS cones**: for any
   finite exponent basis `B : Finset (σ →₀ ℕ)`, we define
   `PaperLib.Optimization.SumOfSquares.supportedPolySet`, `basisMonomialVec`, `basisGramPoly`,
   `basisMomentMatrix`, `basisLocalizingMatrix`, trace duality, and the Hadamard-masked sparse SOS
   cone `PaperLib.Optimization.SumOfSquares.IsSparseSOS A B S`, including monotonicity,
   nonnegativity, and `isSparseSOS_iff_isSumSq_newtonPolytopeBasis`.
3. **Parity types and midpoint closure**: `PaperLib.MvPolynomial.parityType`,
   `PaperLib.MvPolynomial.parityImage`, `PaperLib.MvPolynomial.paritySlice`,
   `PaperLib.MvPolynomial.IsMidpointClosed`, and `PaperLib.MvPolynomial.boundedDegreeFinset`,
   proving midpoint closure for bounded-degree balls and `newtonPolytopeBasis f`.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` witnesses for `newtonPolytopeBasis`,
   `IsSparseSOS`, and `IsMidpointClosed`, plus sharpness refutations on `Fin 1` and `Fin 2`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.MvPolynomial.newtonPolytopeBasis`: half-Newton exponent basis `Newt(f) / 2 ∩ ℕ^σ`.
- `PaperLib.Optimization.SumOfSquares.supportedPolySet`,
  `PaperLib.Optimization.SumOfSquares.basisMonomialVec`,
  `PaperLib.Optimization.SumOfSquares.basisGramPoly`: basis-indexed polynomial subspace, monomial
  evaluation vector, and Gram polynomial map.
- `PaperLib.Optimization.SumOfSquares.basisLocalizingMatrix`,
  `PaperLib.Optimization.SumOfSquares.basisMomentMatrix`: basis-indexed localizing and moment
  matrices for a linear functional.
- `PaperLib.Optimization.SumOfSquares.IsSparseSOS`: Hadamard-masked term-sparse sum-of-squares
  cone.
- `PaperLib.MvPolynomial.parityType`, `PaperLib.MvPolynomial.parityImage`,
  `PaperLib.MvPolynomial.paritySlice`, `PaperLib.MvPolynomial.IsMidpointClosed`,
  `PaperLib.MvPolynomial.boundedDegreeFinset`: coordinate parity vectors, parity slices,
  midpoint closure predicate, and bounded-degree exponent bases.

## Main results

- `PaperLib.MvPolynomial.mem_newtonPolytopeBasis_iff`,
  `PaperLib.MvPolynomial.exponentCast_two_nsmul_mem_newtonPolytope_of_sum_sq`,
  `PaperLib.MvPolynomial.support_subset_newtonPolytopeBasis_of_sum_sq`,
  `PaperLib.MvPolynomial.exists_sumSq_support_subset_newtonPolytopeBasis`: Reznick's Newton
  polytope theorem and half-Newton basis reduction.
- `PaperLib.Optimization.SumOfSquares.rieszLinearMap_mul_basisGramPoly_eq_trace_mul`,
  `PaperLib.Optimization.SumOfSquares.rieszLinearMap_basisGramPoly_eq_trace_mul`,
  `PaperLib.Optimization.SumOfSquares.isSparseSOS_iff_isSumSq_newtonPolytopeBasis`: trace duality
  and equivalence between `IsSumSq` and the dense Newton-polytope sparse SOS cone.
- `PaperLib.MvPolynomial.isMidpointClosed_boundedDegreeFinset`,
  `PaperLib.MvPolynomial.isMidpointClosed_newtonPolytopeBasis`: midpoint closure of
  bounded-degree and Newton-polytope bases.

## References

- Bruce Reznick, *Extremal PSD forms with few terms*, Duke Math. J. **45** (1978), 363–374,
  DOI `10.1215/s0012-7094-78-04519-2`.
- Jie Wang, Victor Magron, and Jean Bernard Lasserre, *TSSOS: A Moment-SOS Hierarchy That
  Exploits Term Sparsity*, SIAM J. Optim. (2021), DOI `10.1137/19m1307871`.
- Pablo A. Parrilo, *Semidefinite programming relaxations for semialgebraic problems*, Math.
  Program. **96** (2003), 293–320, DOI `10.1007/s10107-003-0387-5`.
- Jean Bernard Lasserre, *Moments, Positive Polynomials and Their Applications*, Imperial College
  Press, 2009, DOI `10.1142/p665`.
- R. Tyrrell Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  DOI `10.1515/9781400873173`.
-/

public section

open scoped Matrix
open _root_.MvPolynomial
open Optimization.SumOfSquares

/-! ### Newton polytope basis and Reznick's theorem -/

namespace PaperLib.MvPolynomial

section NewtonPolytopeBasis

variable {σ : Type*} [Fintype σ]

/-- The half-Newton exponent basis `Newt(f) / 2 ∩ ℕ^σ` of a real multivariate polynomial `f`,
consisting of all exponent multi-indices `α` with `exponentCast (2 • α) ∈ newtonPolytope f`. -/
noncomputable def newtonPolytopeBasis (f : MvPolynomial σ ℝ) : Finset (σ →₀ ℕ) := by
  classical
  exact ((Finset.univ : Finset (BoundedDegreeIndex σ (f.totalDegree / 2))).image
    Subtype.val).filter (fun α ↦ exponentCast (2 • α) ∈ newtonPolytope f)

/-- Explicit definitional formula for `PaperLib.MvPolynomial.newtonPolytopeBasis`. -/
theorem newtonPolytopeBasis_def (f : MvPolynomial σ ℝ) :
    let _ := Classical.decPred (fun α : σ →₀ ℕ ↦ exponentCast (2 • α) ∈ newtonPolytope f)
    let _ := Classical.decEq (σ →₀ ℕ)
    newtonPolytopeBasis f =
      ((Finset.univ : Finset (BoundedDegreeIndex σ (f.totalDegree / 2))).image
        Subtype.val).filter (fun α ↦ exponentCast (2 • α) ∈ newtonPolytope f) := by
  classical
  dsimp only [newtonPolytopeBasis]
  convert rfl

/-- Membership characterization for `PaperLib.MvPolynomial.newtonPolytopeBasis`:
`α ∈ newtonPolytopeBasis f` if and only if `exponentCast (2 • α) ∈ newtonPolytope f`. -/
@[simp, grind =] theorem mem_newtonPolytopeBasis_iff {f : MvPolynomial σ ℝ} {α : σ →₀ ℕ} :
    α ∈ newtonPolytopeBasis f ↔ exponentCast (2 • α) ∈ newtonPolytope f := by
  classical
  refine ⟨fun hmem ↦ (Finset.mem_filter.mp hmem).2, fun hmem ↦ Finset.mem_filter.mpr ⟨?_, hmem⟩⟩
  have hsum := sum_le_totalDegree_of_mem_newtonPolytope hmem
  have hsum_deg : ∑ i : σ, exponentCast (2 • α) i = ((2 * α.degree : ℕ) : ℝ) := by
    have hdeg : α.degree = ∑ i : σ, α i := Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)
    rw [hdeg, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [two_nsmul, two_mul]
  rw [hsum_deg] at hsum
  have hnat : 2 * α.degree ≤ f.totalDegree := by exact_mod_cast hsum
  exact Finset.mem_image.mpr ⟨⟨α, by omega⟩, Finset.mem_univ _, rfl⟩

/-- Every exponent multi-index in `newtonPolytopeBasis f` has degree at most `f.totalDegree / 2`. -/
theorem degree_le_of_mem_newtonPolytopeBasis {f : MvPolynomial σ ℝ} {α : σ →₀ ℕ}
    (hα : α ∈ newtonPolytopeBasis f) : α.degree ≤ f.totalDegree / 2 := by
  classical
  obtain ⟨⟨β, hβ⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hα).1
  exact hβ

/-- The Newton polytope basis of the zero polynomial is empty. -/
@[simp] theorem newtonPolytopeBasis_zero : newtonPolytopeBasis (0 : MvPolynomial σ ℝ) = ∅ := by
  ext α
  simp

/-- Every polynomial supported in `newtonPolytopeBasis f` has total degree at most
`f.totalDegree / 2`. -/
theorem totalDegree_le_of_support_subset_newtonPolytopeBasis {f h : MvPolynomial σ ℝ}
    (hh : h.support ⊆ newtonPolytopeBasis f) : h.totalDegree ≤ f.totalDegree / 2 :=
  Finset.sup_le fun _ hα ↦ degree_le_of_mem_newtonPolytopeBasis (hh hα)

end NewtonPolytopeBasis

section ReznickTheorem

private lemma eq_zero_of_sum_sq_eq_zero {σ : Type*} {k : ℕ} {h : Fin k → MvPolynomial σ ℝ}
    (hsum : ∑ i : Fin k, h i ^ 2 = 0) (j : Fin k) : h j = 0 := by
  refine _root_.MvPolynomial.funext fun x ↦ ?_
  have hev : ∑ i : Fin k, (eval x (h i)) ^ 2 = 0 := by
    simpa only [map_sum, map_pow, map_zero] using congrArg (eval x) hsum
  have hsq : (eval x (h j)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (eval x (h i))).mp hev j
      (Finset.mem_univ j)
  simpa only [sq_eq_zero_iff, map_zero] using hsq

/-- **Reznick's Newton Polytope Theorem (polytope form)**: if `f = ∑ j, h j ^ 2` in
`MvPolynomial σ ℝ`, then for every `j` and every monomial `β ∈ (h j).support`, the doubled
exponent `exponentCast (2 • β)` belongs to `f.newtonPolytope`. -/
theorem exponentCast_two_nsmul_mem_newtonPolytope_of_sum_sq {σ : Type*} {f : MvPolynomial σ ℝ}
    {k : ℕ} {h : Fin k → MvPolynomial σ ℝ} (hf : f = ∑ j, h j ^ 2) (j : Fin k)
    {β : σ →₀ ℕ} (hβ : β ∈ (h j).support) :
    exponentCast (2 • β) ∈ newtonPolytope f := by
  classical
  by_cases hf0 : f = 0
  · subst hf0
    have hj0 := eq_zero_of_sum_sq_eq_zero hf.symm j
    rw [hj0, support_zero] at hβ
    exact absurd hβ (Finset.notMem_empty β)
  · by_contra hnot
    obtain ⟨ℓ, u, hℓ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
      (convex_newtonPolytope f) (isClosed_newtonPolytope f) hnot
    let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun i ↦ (h i).support
    have hβS : β ∈ S := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hβ⟩
    let vals : Finset ℝ := S.image fun γ ↦ ℓ (exponentCast γ)
    have hvals_ne : vals.Nonempty := ⟨ℓ (exponentCast β), Finset.mem_image_of_mem _ hβS⟩
    let M : ℝ := vals.max' hvals_ne
    have hle_M : ∀ i : Fin k, ∀ γ ∈ (h i).support, ℓ (exponentCast γ) ≤ M := fun i γ hγ ↦
      Finset.le_max' vals _ (Finset.mem_image_of_mem _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hγ⟩))
    obtain ⟨γ₀, hγ₀S, hγ₀M⟩ := Finset.mem_image.mp (Finset.max'_mem vals hvals_ne)
    obtain ⟨i₀, _, hγ₀_supp⟩ := Finset.mem_biUnion.mp hγ₀S
    have h2β : ℓ (exponentCast (2 • β)) = 2 * ℓ (exponentCast β) := by
      rw [exponentCast_nsmul, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    have hM_bound : u < 2 * M := by
      have hβM : ℓ (exponentCast β) ≤ M := hle_M j β hβ
      linarith
    let hmax : Fin k → MvPolynomial σ ℝ := fun i ↦
      ∑ γ ∈ (h i).support with ℓ (exponentCast γ) = M, monomial γ ((h i).coeff γ)
    have hmax_coeff : ∀ i γ, (hmax i).coeff γ =
        if γ ∈ (h i).support ∧ ℓ (exponentCast γ) = M then (h i).coeff γ else 0 := by
      intro i γ
      simp only [hmax, coeff_sum]
      by_cases hcond : γ ∈ (h i).support ∧ ℓ (exponentCast γ) = M
      · simp only [hcond, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single γ]
        · simp
        · intro δ _ hδγ
          simp [coeff_monomial, hδγ]
        · intro hnot'
          exact absurd (Finset.mem_filter.mpr hcond) hnot'
      · simp only [hcond, ↓reduceIte]
        refine Finset.sum_eq_zero fun δ hδ ↦ ?_
        have hδγ : δ ≠ γ := fun hEq ↦ hcond (hEq ▸ Finset.mem_filter.mp hδ)
        simp [coeff_monomial, hδγ]
    have hsum_max : ∑ i : Fin k, hmax i ^ 2 = 0 := by
      ext α
      change (∑ i : Fin k, hmax i ^ 2).coeff α = 0
      rw [coeff_sum]
      simp only [sq, coeff_mul]
      by_cases hαM : ℓ (exponentCast α) = 2 * M
      · have hα_not_supp : α ∉ f.support := by
          intro hαf
          have hlt := hℓ_lt _ (exponentCast_mem_newtonPolytope hαf)
          linarith
        have hfα : f.coeff α = 0 := notMem_support_iff.mp hα_not_supp
        rw [hf, coeff_sum] at hfα
        simp only [sq, coeff_mul] at hfα
        rw [← hfα]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun uv huv ↦ ?_
        have huv_eq : uv.1 + uv.2 = α := Finset.mem_antidiagonal.mp huv
        have hℓ_add : ℓ (exponentCast uv.1) + ℓ (exponentCast uv.2) = 2 * M := by
          rw [← map_add, ← exponentCast_add, huv_eq, hαM]
        by_cases h1 : uv.1 ∈ (h i).support
        · by_cases h2 : uv.2 ∈ (h i).support
          · have h1M : ℓ (exponentCast uv.1) = M := by
              linarith [hle_M i uv.1 h1, hle_M i uv.2 h2]
            have h2M : ℓ (exponentCast uv.2) = M := by linarith
            simp only [hmax_coeff i uv.1, hmax_coeff i uv.2, h1, h1M, h2, h2M, and_self,
              ↓reduceIte]
          · simp [hmax_coeff i uv.2, h2, notMem_support_iff.mp h2]
        · simp [hmax_coeff i uv.1, h1, notMem_support_iff.mp h1]
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun uv huv ↦ ?_
        rw [hmax_coeff i uv.1, hmax_coeff i uv.2]
        split_ifs with h1 h2
        · exfalso
          apply hαM
          rw [← (Finset.mem_antidiagonal.mp huv), exponentCast_add, map_add, h1.2, h2.2]
          ring
        · ring
        · ring
        · ring
    have hi₀_zero := eq_zero_of_sum_sq_eq_zero hsum_max i₀
    have hcoeff0 : (hmax i₀).coeff γ₀ = 0 := by
      simpa using congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff γ₀) hi₀_zero
    simp only [hmax_coeff i₀ γ₀, hγ₀_supp, hγ₀M, M, and_self, ↓reduceIte] at hcoeff0
    exact (mem_support_iff.mp hγ₀_supp) hcoeff0

/-- **Reznick's Newton Polytope Theorem (support-basis form)**: over finitely many variables
`[Fintype σ]`, if `f = ∑ j, h j ^ 2`, then every `h j` has support contained in
`newtonPolytopeBasis f`. -/
theorem support_subset_newtonPolytopeBasis_of_sum_sq {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ ℝ} {k : ℕ} {h : Fin k → MvPolynomial σ ℝ}
    (hf : f = ∑ j, h j ^ 2) (j : Fin k) :
    (h j).support ⊆ newtonPolytopeBasis f := fun _ hβ ↦
  mem_newtonPolytopeBasis_iff.mpr (exponentCast_two_nsmul_mem_newtonPolytope_of_sum_sq hf j hβ)

/-- **Reznick's Newton Polytope Theorem (existential SOS form)**: over finitely many variables
`[Fintype σ]`, every sum-of-squares polynomial `f : MvPolynomial σ ℝ` admits a finite sum-of-squares
decomposition `f = ∑ j, h j ^ 2` where every `h j` is supported in `newtonPolytopeBasis f`. -/
theorem exists_sumSq_support_subset_newtonPolytopeBasis {σ : Type*} [Fintype σ]
    {f : MvPolynomial σ ℝ} (hf : IsSumSq f) :
    ∃ (k : ℕ) (h : Fin k → MvPolynomial σ ℝ),
      f = ∑ j, h j ^ 2 ∧ ∀ j, (h j).support ⊆ newtonPolytopeBasis f := by
  obtain ⟨_, k, h, _, hf_eq⟩ := isSumSq_iff_exists_isBoundedDegreeSOS.mp hf
  exact ⟨k, h, hf_eq, fun j ↦ support_subset_newtonPolytopeBasis_of_sum_sq hf_eq j⟩

end ReznickTheorem

end PaperLib.MvPolynomial

/-! ### Basis-indexed Gram polynomials, moment/localizing matrices, and sparse SOS cones -/

namespace PaperLib.Optimization.SumOfSquares

open PaperLib.MvPolynomial

section SupportedPolySet

variable {σ : Type*}

/-- The subspace `{p : MvPolynomial σ ℝ | p.support ⊆ A}` of real multivariate polynomials
supported on a finite set of exponent vectors `A : Finset (σ →₀ ℕ)`. -/
def supportedPolySet (A : Finset (σ →₀ ℕ)) : Set (MvPolynomial σ ℝ) := {p | p.support ⊆ A}

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.supportedPolySet`. -/
theorem supportedPolySet_def (A : Finset (σ →₀ ℕ)) :
    supportedPolySet A = {p | p.support ⊆ A} := by rfl

/-- Membership characterization for `PaperLib.Optimization.SumOfSquares.supportedPolySet`. -/
@[simp, grind =] theorem mem_supportedPolySet_iff {A : Finset (σ →₀ ℕ)}
    {p : MvPolynomial σ ℝ} : p ∈ supportedPolySet A ↔ p.support ⊆ A := by exact Iff.rfl

/-- Zero belongs to `supportedPolySet A` for every exponent support `A`. -/
theorem zero_mem_supportedPolySet (A : Finset (σ →₀ ℕ)) :
    (0 : MvPolynomial σ ℝ) ∈ supportedPolySet A := by simp

/-- `supportedPolySet A` is closed under polynomial addition. -/
theorem add_mem_supportedPolySet {A : Finset (σ →₀ ℕ)} {p q : MvPolynomial σ ℝ}
    (hp : p ∈ supportedPolySet A) (hq : q ∈ supportedPolySet A) :
    p + q ∈ supportedPolySet A := by
  classical exact support_add.trans (Finset.union_subset hp hq)

/-- `supportedPolySet A` is closed under real scalar multiplication. -/
theorem smul_mem_supportedPolySet {A : Finset (σ →₀ ℕ)} (c : ℝ) {p : MvPolynomial σ ℝ}
    (hp : p ∈ supportedPolySet A) : c • p ∈ supportedPolySet A :=
  support_smul.trans hp

end SupportedPolySet

section BasisGramPoly

variable {σ : Type*}

/-- The monomial basis evaluation vector `v_B(x) : B → ℝ` indexed by a finite exponent basis
`B : Finset (σ →₀ ℕ)`, sending `α : B` to `eval x (monomial α.1 1)`. -/
noncomputable def basisMonomialVec (B : Finset (σ →₀ ℕ)) (x : σ → ℝ) : B → ℝ :=
  fun α ↦ eval x (monomial α.1 1)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.basisMonomialVec`. -/
theorem basisMonomialVec_def (B : Finset (σ →₀ ℕ)) (x : σ → ℝ) :
    basisMonomialVec B x = fun α ↦ eval x (monomial α.1 1) := by rfl

/-- Entry evaluation formula for `PaperLib.Optimization.SumOfSquares.basisMonomialVec`. -/
@[grind =] theorem basisMonomialVec_apply (B : Finset (σ →₀ ℕ)) (x : σ → ℝ) (α : B) :
    basisMonomialVec B x α = eval x (monomial α.1 1) := by rfl

/-- The product of two entries of `basisMonomialVec B x` equals
`eval x (monomial (α.1 + β.1) 1)`. -/
theorem basisMonomialVec_mul_basisMonomialVec {B : Finset (σ →₀ ℕ)} (x : σ → ℝ) (α β : B) :
    basisMonomialVec B x α * basisMonomialVec B x β = eval x (monomial (α.1 + β.1) 1) := by
  rw [basisMonomialVec_apply, basisMonomialVec_apply, ← map_mul, monomial_mul_monomial, one_mul]

/-- The basis-indexed Gram polynomial `∑ α : B, ∑ β : B, C (Q α β) * monomial (α.1 + β.1) 1`
associated to a matrix `Q : Matrix B B ℝ`. -/
noncomputable def basisGramPoly {B : Finset (σ →₀ ℕ)} (Q : Matrix B B ℝ) : MvPolynomial σ ℝ :=
  ∑ α : B, ∑ β : B, C (Q α β) * monomial (α.1 + β.1) 1

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.basisGramPoly`. -/
theorem basisGramPoly_def {B : Finset (σ →₀ ℕ)} (Q : Matrix B B ℝ) :
    basisGramPoly Q = ∑ α : B, ∑ β : B, C (Q α β) * monomial (α.1 + β.1) 1 := by rfl

/-- The basis-indexed Gram polynomial of the zero matrix is `0`. -/
@[simp] theorem basisGramPoly_zero (B : Finset (σ →₀ ℕ)) :
    basisGramPoly (0 : Matrix B B ℝ) = (0 : MvPolynomial σ ℝ) := by simp [basisGramPoly_def]

/-- `PaperLib.Optimization.SumOfSquares.basisGramPoly` is additive in the matrix `Q`. -/
@[simp] theorem basisGramPoly_add {B : Finset (σ →₀ ℕ)} (Q₁ Q₂ : Matrix B B ℝ) :
    basisGramPoly (Q₁ + Q₂) = (basisGramPoly Q₁ + basisGramPoly Q₂ : MvPolynomial σ ℝ) := by
  simp only [basisGramPoly_def, Matrix.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `PaperLib.Optimization.SumOfSquares.basisGramPoly` is homogeneous with respect to real
scaling. -/
@[simp] theorem basisGramPoly_smul {B : Finset (σ →₀ ℕ)} (c : ℝ) (Q : Matrix B B ℝ) :
    basisGramPoly (c • Q) = (c • basisGramPoly Q : MvPolynomial σ ℝ) := by
  simp only [basisGramPoly_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- `PaperLib.Optimization.SumOfSquares.basisGramPoly` commutes with finite sums of matrices. -/
theorem basisGramPoly_sum {ι : Type*} {B : Finset (σ →₀ ℕ)} (s : Finset ι)
    (Q : ι → Matrix B B ℝ) :
    basisGramPoly (∑ i ∈ s, Q i) = (∑ i ∈ s, basisGramPoly (Q i) : MvPolynomial σ ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, basisGramPoly_add, ih, Finset.sum_insert ha]

/-- Transposing `Q` leaves `PaperLib.Optimization.SumOfSquares.basisGramPoly Q` unchanged. -/
@[simp] theorem basisGramPoly_transpose {B : Finset (σ →₀ ℕ)} (Q : Matrix B B ℝ) :
    basisGramPoly Qᵀ = (basisGramPoly Q : MvPolynomial σ ℝ) := by
  simp only [basisGramPoly_def, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by rw [add_comm β.1 α.1]

/-- Pointwise evaluation of `basisGramPoly Q` equals the quadratic form
`v_B(x)ᵀ Q v_B(x)`. -/
theorem eval_basisGramPoly {B : Finset (σ →₀ ℕ)} (Q : Matrix B B ℝ) (x : σ → ℝ) :
    eval x (basisGramPoly Q) =
      dotProduct (basisMonomialVec B x) (Q.mulVec (basisMonomialVec B x)) := by
  simp only [basisGramPoly_def, map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← basisMonomialVec_mul_basisMonomialVec x α β]
  ring

/-- The basis-indexed Gram polynomial of a rank-one outer product `c cᵀ` equals the square
of the polynomial with coefficient vector `c : B → ℝ`. -/
theorem basisGramPoly_vecMulVec {B : Finset (σ →₀ ℕ)} (c : B → ℝ) :
    basisGramPoly (Matrix.vecMulVec c c) = (∑ α : B, C (c α) * monomial α.1 1) ^ 2 := by
  rw [basisGramPoly_def, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, map_mul]
  calc C (c α) * C (c β) * monomial (α.1 + β.1) (1 : ℝ)
      = C (c α) * C (c β) * (monomial α.1 1 * monomial β.1 1) := by
          rw [monomial_mul_monomial, one_mul]
    _ = C (c α) * monomial α.1 1 * (C (c β) * monomial β.1 1) := by ring

end BasisGramPoly

section BasisMomentAndLocalizing

variable {σ : Type*}

/-- The basis-indexed localizing matrix `M_B(g L)` associated to a polynomial `g` and linear
functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ`, with `(α, β)`-entry `L (g * monomial (α.1 + β.1) 1)`. -/
noncomputable def basisLocalizingMatrix (B : Finset (σ →₀ ℕ)) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Matrix B B ℝ :=
  Matrix.of fun α β ↦ L (g * monomial (α.1 + β.1) 1)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.basisLocalizingMatrix`. -/
theorem basisLocalizingMatrix_def (B : Finset (σ →₀ ℕ)) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisLocalizingMatrix B g L = Matrix.of fun α β ↦ L (g * monomial (α.1 + β.1) 1) := by rfl

/-- Entry `(α, β)` of `PaperLib.Optimization.SumOfSquares.basisLocalizingMatrix B g L`. -/
@[grind =] theorem basisLocalizingMatrix_apply (B : Finset (σ →₀ ℕ))
    (g : MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (α β : B) :
    basisLocalizingMatrix B g L α β = L (g * monomial (α.1 + β.1) 1) := by rfl

/-- The basis-indexed moment matrix `M_B(L)` associated to `B : Finset (σ →₀ ℕ)` and
`L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ`, with `(α, β)`-entry `L (monomial (α.1 + β.1) 1)`. -/
noncomputable def basisMomentMatrix (B : Finset (σ →₀ ℕ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix B B ℝ :=
  Matrix.of fun α β ↦ L (monomial (α.1 + β.1) 1)

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.basisMomentMatrix`. -/
theorem basisMomentMatrix_def (B : Finset (σ →₀ ℕ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisMomentMatrix B L = Matrix.of fun α β ↦ L (monomial (α.1 + β.1) 1) := by rfl

/-- Entry `(α, β)` of `PaperLib.Optimization.SumOfSquares.basisMomentMatrix B L`. -/
@[grind =] theorem basisMomentMatrix_apply (B : Finset (σ →₀ ℕ))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (α β : B) :
    basisMomentMatrix B L α β = L (monomial (α.1 + β.1) 1) := by rfl

/-- At `g = 1`, `basisLocalizingMatrix B 1 L` equals `basisMomentMatrix B L`. -/
@[simp] theorem basisLocalizingMatrix_one (B : Finset (σ →₀ ℕ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisLocalizingMatrix B 1 L = basisMomentMatrix B L := by
  ext α β; simp [basisLocalizingMatrix_apply, basisMomentMatrix_apply]

/-- Every basis-indexed localizing matrix `basisLocalizingMatrix B g L` is symmetric. -/
theorem basisLocalizingMatrix_isSymm (B : Finset (σ →₀ ℕ)) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : (basisLocalizingMatrix B g L).IsSymm := by
  ext α β; simp only [Matrix.transpose_apply, basisLocalizingMatrix_apply, add_comm β.1 α.1]

/-- Every basis-indexed localizing matrix `basisLocalizingMatrix B g L` is Hermitian. -/
theorem basisLocalizingMatrix_isHermitian (B : Finset (σ →₀ ℕ)) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : (basisLocalizingMatrix B g L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (basisLocalizingMatrix_isSymm B g L)

/-- Every basis-indexed moment matrix `basisMomentMatrix B L` is symmetric. -/
theorem basisMomentMatrix_isSymm (B : Finset (σ →₀ ℕ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (basisMomentMatrix B L).IsSymm := by
  simpa only [basisLocalizingMatrix_one] using basisLocalizingMatrix_isSymm B 1 L

/-- Every basis-indexed moment matrix `basisMomentMatrix B L` is Hermitian. -/
theorem basisMomentMatrix_isHermitian (B : Finset (σ →₀ ℕ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (basisMomentMatrix B L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (basisMomentMatrix_isSymm B L)

/-- The localizing matrix of the zero polynomial is `0`. -/
@[simp] theorem basisLocalizingMatrix_zero_poly (B : Finset (σ →₀ ℕ))
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : basisLocalizingMatrix B 0 L = 0 := by
  ext α β; simp [basisLocalizingMatrix_apply]

/-- The localizing matrix of the zero functional is `0`. -/
@[simp] theorem basisLocalizingMatrix_zero_map (B : Finset (σ →₀ ℕ))
    (g : MvPolynomial σ ℝ) :
    basisLocalizingMatrix B g (0 : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) = 0 := by
  ext α β; simp [basisLocalizingMatrix_apply]

/-- The moment matrix of the zero functional is `0`. -/
@[simp] theorem basisMomentMatrix_zero (B : Finset (σ →₀ ℕ)) :
    basisMomentMatrix B (0 : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) = 0 := by
  ext α β; simp [basisMomentMatrix_apply]

/-- `PaperLib.Optimization.SumOfSquares.basisLocalizingMatrix` is additive in the polynomial
`g`. -/
theorem basisLocalizingMatrix_add_poly (B : Finset (σ →₀ ℕ)) (g₁ g₂ : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisLocalizingMatrix B (g₁ + g₂) L =
      basisLocalizingMatrix B g₁ L + basisLocalizingMatrix B g₂ L := by
  ext α β; simp [basisLocalizingMatrix_apply, add_mul]

/-- `PaperLib.Optimization.SumOfSquares.basisLocalizingMatrix` is homogeneous in the polynomial
`g`. -/
theorem basisLocalizingMatrix_smul_poly (B : Finset (σ →₀ ℕ)) (c : ℝ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisLocalizingMatrix B (c • g) L = c • basisLocalizingMatrix B g L := by
  ext α β; simp [basisLocalizingMatrix_apply]

/-- `PaperLib.Optimization.SumOfSquares.basisLocalizingMatrix` is additive in the Riesz functional
`L`. -/
theorem basisLocalizingMatrix_add_map (B : Finset (σ →₀ ℕ)) (g : MvPolynomial σ ℝ)
    (L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisLocalizingMatrix B g (L₁ + L₂) =
      basisLocalizingMatrix B g L₁ + basisLocalizingMatrix B g L₂ := by
  ext α β; simp [basisLocalizingMatrix_apply]

/-- `PaperLib.Optimization.SumOfSquares.basisLocalizingMatrix` is homogeneous in the Riesz
functional `L`. -/
theorem basisLocalizingMatrix_smul_map (B : Finset (σ →₀ ℕ)) (g : MvPolynomial σ ℝ) (c : ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisLocalizingMatrix B g (c • L) = c • basisLocalizingMatrix B g L := by
  ext α β; simp [basisLocalizingMatrix_apply]

/-- `PaperLib.Optimization.SumOfSquares.basisMomentMatrix` is additive in the Riesz functional
`L`. -/
@[simp] theorem basisMomentMatrix_add (B : Finset (σ →₀ ℕ)) (L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisMomentMatrix B (L₁ + L₂) = basisMomentMatrix B L₁ + basisMomentMatrix B L₂ := by
  ext α β; simp [basisMomentMatrix_apply]

/-- `PaperLib.Optimization.SumOfSquares.basisMomentMatrix` is homogeneous in the Riesz functional
`L`. -/
@[simp] theorem basisMomentMatrix_smul (B : Finset (σ →₀ ℕ)) (c : ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    basisMomentMatrix B (c • L) = c • basisMomentMatrix B L := by
  ext α β; simp [basisMomentMatrix_apply]

/-- **Basis-indexed localizing Riesz–Frobenius trace duality**: applying `L` to
`g * basisGramPoly Q` equals `(Q * basisLocalizingMatrix B g L).trace`. -/
theorem rieszLinearMap_mul_basisGramPoly_eq_trace_mul {B : Finset (σ →₀ ℕ)}
    (g : MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (Q : Matrix B B ℝ) :
    L (g * basisGramPoly Q) = (Q * basisLocalizingMatrix B g L).trace := by
  rw [basisGramPoly_def, Matrix.trace, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show g * (C (Q α β) * monomial (α.1 + β.1) (1 : ℝ)) =
      Q α β • (g * monomial (β.1 + α.1) 1) by
    rw [smul_eq_C_mul, add_comm β.1 α.1]; ring,
    map_smul, smul_eq_mul, basisLocalizingMatrix_apply]

/-- **Basis-indexed Riesz–Frobenius trace duality**: applying `L` to `basisGramPoly Q` equals
`(Q * basisMomentMatrix B L).trace`. -/
theorem rieszLinearMap_basisGramPoly_eq_trace_mul {B : Finset (σ →₀ ℕ)}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (Q : Matrix B B ℝ) :
    L (basisGramPoly Q) = (Q * basisMomentMatrix B L).trace := by
  simpa only [one_mul, basisLocalizingMatrix_one] using
    rieszLinearMap_mul_basisGramPoly_eq_trace_mul (1 : MvPolynomial σ ℝ) L Q

/-- The quadratic form `cᵀ M_B(g L) c` of the basis-indexed localizing matrix evaluates `L` on
`g * (∑ α : B, C (c α) * monomial α.1 1) ^ 2`. -/
theorem dotProduct_basisLocalizingMatrix_mulVec {B : Finset (σ →₀ ℕ)} (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (c : B → ℝ) :
    dotProduct c ((basisLocalizingMatrix B g L).mulVec c) =
      L (g * (∑ α : B, C (c α) * monomial α.1 1) ^ 2) := by
  rw [← basisGramPoly_vecMulVec, rieszLinearMap_mul_basisGramPoly_eq_trace_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [basisLocalizingMatrix_apply, basisLocalizingMatrix_apply, add_comm β.1 α.1]
  ring

/-- The quadratic form `cᵀ M_B(L) c` of the basis-indexed moment matrix evaluates `L` on
`(∑ α : B, C (c α) * monomial α.1 1) ^ 2`. -/
theorem dotProduct_basisMomentMatrix_mulVec {B : Finset (σ →₀ ℕ)}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (c : B → ℝ) :
    dotProduct c ((basisMomentMatrix B L).mulVec c) =
      L ((∑ α : B, C (c α) * monomial α.1 1) ^ 2) := by
  simpa only [basisLocalizingMatrix_one, one_mul] using
    dotProduct_basisLocalizingMatrix_mulVec (1 : MvPolynomial σ ℝ) L c

end BasisMomentAndLocalizing

section SparseSOS

variable {σ : Type*}

/-- A polynomial `p : MvPolynomial σ ℝ` lies in the *term-sparse sum-of-squares cone*
`IsSparseSOS A B S` if `p.support ⊆ A` and `p = basisGramPoly Q` for some positive semidefinite
matrix `Q : Matrix B B ℝ` supported on the sparsity mask `S` (`S ⊙ Q = Q`). -/
def IsSparseSOS (A B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) (p : MvPolynomial σ ℝ) : Prop :=
  p.support ⊆ A ∧ ∃ Q : Matrix B B ℝ, Q.PosSemidef ∧ S ⊙ Q = Q ∧ basisGramPoly Q = p

/-- Definitional formula for `PaperLib.Optimization.SumOfSquares.IsSparseSOS`. -/
theorem isSparseSOS_def (A B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) (p : MvPolynomial σ ℝ) :
    IsSparseSOS A B S p =
      (p.support ⊆ A ∧ ∃ Q : Matrix B B ℝ, Q.PosSemidef ∧ S ⊙ Q = Q ∧ basisGramPoly Q = p) := by rfl

/-- Characterization of `PaperLib.Optimization.SumOfSquares.IsSparseSOS`. -/
@[grind =] theorem isSparseSOS_iff {A B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    {p : MvPolynomial σ ℝ} :
    IsSparseSOS A B S p ↔
      p.support ⊆ A ∧ ∃ Q : Matrix B B ℝ, Q.PosSemidef ∧ S ⊙ Q = Q ∧ basisGramPoly Q = p := by
  exact Iff.rfl

/-- Zero belongs to `IsSparseSOS A B S` for every support `A`, basis `B`, and pattern `S`. -/
theorem isSparseSOS_zero (A B : Finset (σ →₀ ℕ)) (S : Matrix B B ℝ) :
    IsSparseSOS A B S 0 :=
  ⟨by simp, 0, Matrix.PosSemidef.zero, Matrix.hadamard_zero S, basisGramPoly_zero B⟩

/-- `IsSparseSOS A B S` is closed under addition. -/
theorem IsSparseSOS.add {A B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ} {p q : MvPolynomial σ ℝ}
    (hp : IsSparseSOS A B S p) (hq : IsSparseSOS A B S q) : IsSparseSOS A B S (p + q) := by
  obtain ⟨hpA, Q₁, hQ₁, hSQ₁, rfl⟩ := hp
  obtain ⟨hqA, Q₂, hQ₂, hSQ₂, rfl⟩ := hq
  refine ⟨add_mem_supportedPolySet hpA hqA, Q₁ + Q₂, hQ₁.add hQ₂, ?_, basisGramPoly_add Q₁ Q₂⟩
  rw [Matrix.hadamard_add, hSQ₁, hSQ₂]

/-- `IsSparseSOS A B S` is closed under nonnegative real scaling. -/
theorem IsSparseSOS.smul {A B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ} {c : ℝ} (hc : 0 ≤ c)
    {p : MvPolynomial σ ℝ} (hp : IsSparseSOS A B S p) : IsSparseSOS A B S (c • p) := by
  obtain ⟨hpA, Q, hQ, hSQ, rfl⟩ := hp
  refine ⟨smul_mem_supportedPolySet c hpA, c • Q, hQ.smul hc, ?_, basisGramPoly_smul c Q⟩
  rw [Matrix.hadamard_smul, hSQ]

/-- Monotonicity of `IsSparseSOS` in the polynomial support bound `A₁ ⊆ A₂`. -/
theorem IsSparseSOS.mono_support {A₁ A₂ B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ}
    {p : MvPolynomial σ ℝ} (hA : A₁ ⊆ A₂) (hp : IsSparseSOS A₁ B S p) :
    IsSparseSOS A₂ B S p :=
  ⟨hp.1.trans hA, hp.2⟩

/-- Monotonicity of `IsSparseSOS` under inclusion of binary sparsity patterns `S₁ ≤ S₂`. -/
theorem IsSparseSOS.mono_pattern {A B : Finset (σ →₀ ℕ)} {S₁ S₂ : Matrix B B ℝ}
    {p : MvPolynomial σ ℝ} (hS : ∀ i j, S₁ i j = 1 → S₂ i j = 1)
    (hS₁ : ∀ i j, S₁ i j = 0 ∨ S₁ i j = 1) (hp : IsSparseSOS A B S₁ p) :
    IsSparseSOS A B S₂ p := by
  obtain ⟨hpA, Q, hQ, hSQ, hgram⟩ := hp
  refine ⟨hpA, Q, hQ, ?_, hgram⟩
  ext i j
  have hij := congrFun (congrFun hSQ i) j
  simp only [Matrix.hadamard_apply] at hij ⊢
  rcases hS₁ i j with h0 | h1
  · rw [h0, zero_mul] at hij
    rw [← hij, mul_zero]
  · rw [hS i j h1, one_mul]

/-- Every polynomial in `IsSparseSOS A B S` is a sum of squares (`IsSumSq`). -/
theorem IsSparseSOS.isSumSq {A B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ} {p : MvPolynomial σ ℝ}
    (hp : IsSparseSOS A B S p) : IsSumSq p := by
  classical
  open scoped MatrixOrder in
  obtain ⟨_, Q, hQ, _, rfl⟩ := hp
  let R := CFC.sqrt Q
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hR_symm : ∀ α γ, R α γ = R γ α := fun α γ ↦ by
    have hHerm := congrFun (congrFun hR_psd.isHermitian γ) α
    simpa only [Matrix.conjTranspose_apply, star_trivial] using hHerm
  have hRR : R * R = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hQ_eq : Q = ∑ γ : B, Matrix.vecMulVec (fun α ↦ R γ α) (fun α ↦ R γ α) := by
    ext α β
    rw [← hRR, Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Matrix.vecMulVec_apply, hR_symm α γ]
  rw [hQ_eq, basisGramPoly_sum]
  simp_rw [basisGramPoly_vecMulVec]
  exact IsSumSq.sum_sq Finset.univ _

/-- Every polynomial in `IsSparseSOS A B S` evaluates nonnegatively at every real point. -/
theorem IsSparseSOS.eval_nonneg {A B : Finset (σ →₀ ℕ)} {S : Matrix B B ℝ} {p : MvPolynomial σ ℝ}
    (hp : IsSparseSOS A B S p) (x : σ → ℝ) : 0 ≤ eval x p :=
  isSumSq_eval_nonneg hp.isSumSq x

private lemma eq_sum_basis_of_support_subset {B : Finset (σ →₀ ℕ)} {h : MvPolynomial σ ℝ}
    (hh : h.support ⊆ B) :
    h = ∑ α : B, C (h.coeff α.1) * monomial α.1 1 := by
  classical
  calc h = ∑ s ∈ h.support, monomial s (h.coeff s) := h.as_sum
    _ = ∑ s ∈ B, monomial s (h.coeff s) := by
        refine Finset.sum_subset hh fun s _ hs ↦ ?_
        rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : B, monomial α.1 (h.coeff α.1) := (Finset.sum_coe_sort B _).symm
    _ = ∑ α : B, C (h.coeff α.1) * monomial α.1 1 := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [C_mul_monomial, mul_one]

private lemma posSemidef_sum_finset {ι n : Type*} {s : Finset ι} {A : ι → Matrix n n ℝ}
    (hA : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Any polynomial supported on `A` that equals a finite sum of squares of polynomials supported
on `B` belongs to `IsSparseSOS A B (Matrix.of 1)`. -/
theorem isSparseSOS_of_sum_sq_support_subset {A B : Finset (σ →₀ ℕ)} {p : MvPolynomial σ ℝ}
    (hpA : p.support ⊆ A) {k : ℕ} {h : Fin k → MvPolynomial σ ℝ}
    (hp_eq : p = ∑ j, h j ^ 2) (hhB : ∀ j, (h j).support ⊆ B) :
    IsSparseSOS A B (Matrix.of 1) p := by
  classical
  refine ⟨hpA, ∑ j : Fin k, Matrix.vecMulVec (fun α : B ↦ (h j).coeff α.1)
    (fun α : B ↦ (h j).coeff α.1), posSemidef_sum_finset fun j _ ↦ ?_,
    Matrix.of_one_hadamard _, ?_⟩
  · simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (fun α : B ↦ (h j).coeff α.1)
  · rw [basisGramPoly_sum]
    calc ∑ j : Fin k, basisGramPoly (Matrix.vecMulVec (fun α : B ↦ (h j).coeff α.1)
          (fun α : B ↦ (h j).coeff α.1))
        = ∑ j : Fin k, (∑ α : B, C ((h j).coeff α.1) * monomial α.1 1) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [basisGramPoly_vecMulVec]
      _ = ∑ j : Fin k, h j ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← eq_sum_basis_of_support_subset (hhB j)]
      _ = p := hp_eq.symm

/-- **Newton-polytope sparse SOS equivalence**: over finitely many variables `[Fintype σ]`, a
polynomial `f` with `f.support ⊆ A` is a sum of squares if and only if it lies in the dense
Newton-polytope sparse SOS cone `IsSparseSOS A (newtonPolytopeBasis f) (Matrix.of 1)`. -/
theorem isSparseSOS_iff_isSumSq_newtonPolytopeBasis [Fintype σ]
    {A : Finset (σ →₀ ℕ)} {f : MvPolynomial σ ℝ} (hfA : f.support ⊆ A) :
    IsSparseSOS A (newtonPolytopeBasis f) (Matrix.of 1) f ↔ IsSumSq f := by
  refine ⟨fun hf ↦ hf.isSumSq, fun hf ↦ ?_⟩
  obtain ⟨k, h, hf_eq, hhB⟩ := exists_sumSq_support_subset_newtonPolytopeBasis hf
  exact isSparseSOS_of_sum_sq_support_subset hfA hf_eq hhB

end SparseSOS

end PaperLib.Optimization.SumOfSquares

/-! ### Parity types and midpoint closure -/

namespace PaperLib.MvPolynomial

section ParityAndMidpoint

/-- The parity vector `parityType α : σ → ZMod 2` recording the coordinate parities of a monomial
exponent vector `α : σ →₀ ℕ`. -/
def parityType {σ : Type*} (α : σ →₀ ℕ) : σ → ZMod 2 := fun i ↦ (α i : ZMod 2)

/-- Explicit definitional formula for `PaperLib.MvPolynomial.parityType`. -/
theorem parityType_def {σ : Type*} (α : σ →₀ ℕ) :
    parityType α = fun i ↦ (α i : ZMod 2) := by rfl

/-- Coordinate evaluation formula for `PaperLib.MvPolynomial.parityType`. -/
@[grind =] theorem parityType_apply {σ : Type*} (α : σ →₀ ℕ) (i : σ) :
    parityType α i = (α i : ZMod 2) := by rfl

/-- The parity type of the zero exponent vector is `0`. -/
@[simp, grind =] theorem parityType_zero {σ : Type*} :
    parityType (0 : σ →₀ ℕ) = 0 := by ext i; simp [parityType_apply]

/-- `PaperLib.MvPolynomial.parityType` is additive in the exponent vector. -/
@[simp, grind =] theorem parityType_add {σ : Type*} (α β : σ →₀ ℕ) :
    parityType (α + β) = parityType α + parityType β := by ext i; simp [parityType_apply]

/-- Every doubled exponent vector `2 • α` has trivial parity type `0`. -/
@[simp, grind =] theorem parityType_two_nsmul {σ : Type*} (α : σ →₀ ℕ) :
    parityType (2 • α) = 0 := by
  ext i
  simp only [parityType_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat, Pi.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

/-- Two exponent vectors have equal parity type if and only if all coordinates are congruent
modulo 2. -/
theorem parityType_eq_iff {σ : Type*} {α β : σ →₀ ℕ} :
    parityType α = parityType β ↔ ∀ i, α i % 2 = β i % 2 :=
  ⟨fun h i ↦ (ZMod.natCast_eq_natCast_iff' (α i) (β i) 2).mp (congrFun h i),
    fun h ↦ by funext i; exact (ZMod.natCast_eq_natCast_iff' (α i) (β i) 2).mpr (h i)⟩

/-- Two exponent vectors have equal parity type if and only if their sum is twice an integer
exponent vector `γ : σ →₀ ℕ`. -/
theorem parityType_eq_iff_exists_two_nsmul {σ : Type*} {α β : σ →₀ ℕ} :
    parityType α = parityType β ↔ ∃ γ : σ →₀ ℕ, α + β = 2 • γ := by
  refine ⟨fun hpar ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · have hmod := parityType_eq_iff.mp hpar
    refine ⟨(α + β).mapRange (· / 2) (by simp), ?_⟩
    ext i
    have hi := hmod i
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_add, Pi.add_apply,
      Finsupp.mapRange_apply]
    omega
  · have hsum : parityType α + parityType β = 0 := by
      rw [← parityType_add, hγ, parityType_two_nsmul]
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    ext i
    exact (eq_neg_of_add_eq_zero_left (congrFun hsum i)).trans (hneg _)

/-- The parity image `(B)_2 ⊆ σ → ZMod 2` of a finite exponent basis `B : Finset (σ →₀ ℕ)`. -/
noncomputable def parityImage {σ : Type*} (B : Finset (σ →₀ ℕ)) : Finset (σ → ZMod 2) := by
  classical exact B.image parityType

/-- Explicit definitional formula for `PaperLib.MvPolynomial.parityImage`. -/
theorem parityImage_def {σ : Type*} (B : Finset (σ →₀ ℕ)) :
    let _ := Classical.decEq (σ → ZMod 2)
    parityImage B = B.image parityType := by classical dsimp only [parityImage]

/-- Membership characterization for `PaperLib.MvPolynomial.parityImage`. -/
@[grind =] theorem mem_parityImage_iff {σ : Type*} {B : Finset (σ →₀ ℕ)}
    {δ : σ → ZMod 2} : δ ∈ parityImage B ↔ ∃ α ∈ B, parityType α = δ := by
  classical simp [parityImage]

/-- The parity slice `B_δ = {α ∈ B | parityType α = δ}` associated to `δ : σ → ZMod 2`. -/
noncomputable def paritySlice {σ : Type*} (B : Finset (σ →₀ ℕ)) (δ : σ → ZMod 2) :
    Finset (σ →₀ ℕ) := by
  classical exact B.filter (fun α ↦ parityType α = δ)

/-- Explicit definitional formula for `PaperLib.MvPolynomial.paritySlice`. -/
theorem paritySlice_def {σ : Type*} (B : Finset (σ →₀ ℕ)) (δ : σ → ZMod 2) :
    let _ := Classical.decPred (fun α : σ →₀ ℕ ↦ parityType α = δ)
    paritySlice B δ = B.filter (fun α ↦ parityType α = δ) := by classical dsimp only [paritySlice]

/-- Membership characterization for `PaperLib.MvPolynomial.paritySlice`. -/
@[grind =] theorem mem_paritySlice_iff {σ : Type*} {B : Finset (σ →₀ ℕ)}
    {δ : σ → ZMod 2} {α : σ →₀ ℕ} :
    α ∈ paritySlice B δ ↔ α ∈ B ∧ parityType α = δ := by
  classical simp [paritySlice]

/-- Every parity slice `paritySlice B δ` is a subset of `B`. -/
theorem paritySlice_subset {σ : Type*} (B : Finset (σ →₀ ℕ)) (δ : σ → ZMod 2) :
    paritySlice B δ ⊆ B := fun _ hα ↦ (mem_paritySlice_iff.mp hα).1

/-- Distinct parity vectors produce disjoint parity slices. -/
theorem disjoint_paritySlice {σ : Type*} (B : Finset (σ →₀ ℕ)) {δ₁ δ₂ : σ → ZMod 2}
    (hne : δ₁ ≠ δ₂) : Disjoint (paritySlice B δ₁) (paritySlice B δ₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne ((mem_paritySlice_iff.mp h1).2.symm.trans (mem_paritySlice_iff.mp h2).2)

/-- A finite exponent basis `B : Finset (σ →₀ ℕ)` is *midpoint-closed* if for any `α, β ∈ B`
with `parityType α = parityType β`, their midpoint `(α + β) / 2` also belongs to `B`. -/
def IsMidpointClosed {σ : Type*} (B : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ B, ∀ β ∈ B, parityType α = parityType β → ∃ γ ∈ B, α + β = 2 • γ

/-- Definitional formula for `PaperLib.MvPolynomial.IsMidpointClosed`. -/
theorem isMidpointClosed_def {σ : Type*} (B : Finset (σ →₀ ℕ)) :
    IsMidpointClosed B =
      (∀ α ∈ B, ∀ β ∈ B, parityType α = parityType β → ∃ γ ∈ B, α + β = 2 • γ) := by rfl

/-- Characterization of `PaperLib.MvPolynomial.IsMidpointClosed`. -/
@[grind =] theorem isMidpointClosed_iff {σ : Type*} {B : Finset (σ →₀ ℕ)} :
    IsMidpointClosed B ↔
      ∀ α ∈ B, ∀ β ∈ B, parityType α = parityType β → ∃ γ ∈ B, α + β = 2 • γ := by
  exact Iff.rfl

/-- The finite set of all monomial exponent vectors `α : σ →₀ ℕ` of degree at most `d` over a
finite variable type `[Fintype σ]`. -/
noncomputable def boundedDegreeFinset (σ : Type*) [Fintype σ] (d : ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (Finset.univ : Finset (BoundedDegreeIndex σ d)).image Subtype.val

/-- Explicit definitional formula for `PaperLib.MvPolynomial.boundedDegreeFinset`. -/
theorem boundedDegreeFinset_def (σ : Type*) [Fintype σ] (d : ℕ) :
    let _ := Classical.decEq (σ →₀ ℕ)
    boundedDegreeFinset σ d =
      (Finset.univ : Finset (BoundedDegreeIndex σ d)).image
        Subtype.val := by
  classical
  dsimp only [boundedDegreeFinset]; convert rfl

/-- Membership characterization for `PaperLib.MvPolynomial.boundedDegreeFinset`. -/
@[simp, grind =] theorem mem_boundedDegreeFinset_iff {σ : Type*} [Fintype σ] {d : ℕ}
    {α : σ →₀ ℕ} : α ∈ boundedDegreeFinset σ d ↔ α.degree ≤ d := by
  classical simp [boundedDegreeFinset]

/-- The Newton polytope basis `newtonPolytopeBasis f` is contained in
`boundedDegreeFinset σ (f.totalDegree / 2)`. -/
theorem newtonPolytopeBasis_subset_boundedDegreeFinset {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) : newtonPolytopeBasis f ⊆ boundedDegreeFinset σ (f.totalDegree / 2) :=
  fun _ hα ↦ mem_boundedDegreeFinset_iff.mpr (degree_le_of_mem_newtonPolytopeBasis hα)

/-- Every bounded-degree monomial basis `boundedDegreeFinset σ d` is midpoint-closed. -/
theorem isMidpointClosed_boundedDegreeFinset (σ : Type*) [Fintype σ] (d : ℕ) :
    IsMidpointClosed (boundedDegreeFinset σ d) := by
  intro α hα β hβ hpar
  obtain ⟨γ, hγ⟩ := parityType_eq_iff_exists_two_nsmul.mp hpar
  refine ⟨γ, mem_boundedDegreeFinset_iff.mpr ?_, hγ⟩
  have hα_deg : α.degree ≤ d := mem_boundedDegreeFinset_iff.mp hα
  have hβ_deg : β.degree ≤ d := mem_boundedDegreeFinset_iff.mp hβ
  have hsum := congrArg Finsupp.degree hγ
  rw [two_nsmul, map_add, map_add] at hsum
  omega

/-- The Newton polytope basis `newtonPolytopeBasis f` of any real multivariate polynomial `f` is
midpoint-closed. -/
theorem isMidpointClosed_newtonPolytopeBasis {σ : Type*} [Fintype σ]
    (f : MvPolynomial σ ℝ) : IsMidpointClosed (newtonPolytopeBasis f) := by
  intro α hα β hβ hpar
  obtain ⟨γ, hγ⟩ := parityType_eq_iff_exists_two_nsmul.mp hpar
  refine ⟨γ, mem_newtonPolytopeBasis_iff.mpr ?_, hγ⟩
  have h2α : exponentCast (2 • α) ∈ newtonPolytope f := mem_newtonPolytopeBasis_iff.mp hα
  have h2β : exponentCast (2 • β) ∈ newtonPolytope f := mem_newtonPolytopeBasis_iff.mp hβ
  have hmid : exponentCast (2 • γ) =
      (1 / 2 : ℝ) • exponentCast (2 • α) + (1 / 2 : ℝ) • exponentCast (2 • β) := by
    ext i
    have hi : 2 * γ i = α i + β i := by
      have := congrFun (congrArg DFunLike.coe hγ) i
      simpa only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul] using this.symm
    simp only [exponentCast_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Nat.cast_mul, Nat.cast_ofNat]
    have hiR : 2 * (γ i : ℝ) = (α i : ℝ) + (β i : ℝ) := by exact_mod_cast hi
    linarith
  rw [hmid]
  exact (convex_newtonPolytope f) h2α h2β (by norm_num) (by norm_num) (by norm_num)

end ParityAndMidpoint

end PaperLib.MvPolynomial

/-! ### Non-vacuity and sharpness witnesses -/

namespace PaperLib.Optimization.SumOfSquares

open PaperLib.MvPolynomial

section Witnesses

/-- Positive `Fin 2` non-vacuity witness: for `f = X 0 ^ 2 + X 1 ^ 2`, `newtonPolytopeBasis f`
equals `{Finsupp.single 0 1, Finsupp.single 1 1}`, strictly excluding `0`, while
`IsMidpointClosed (newtonPolytopeBasis f)` and
`IsSparseSOS f.support (newtonPolytopeBasis f) (Matrix.of 1) f` both hold. -/
theorem newtonPolytopeBasis_X_zero_sq_add_X_one_sq :
    let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
    newtonPolytopeBasis f = {Finsupp.single (0 : Fin 2) 1, Finsupp.single (1 : Fin 2) 1} ∧
      (0 : Fin 2 →₀ ℕ) ∉ newtonPolytopeBasis f ∧
      IsMidpointClosed (newtonPolytopeBasis f) := by
  classical
  intro f
  let e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have h2e0_ne : 2 • e0 ≠ 2 • e1 := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    simp [e0, e1] at h0
  have hf_eq : f = monomial (2 • e0) (1 : ℝ) + monomial (2 • e1) 1 := by
    simp only [f, e0, e1, X, sq, monomial_mul_monomial, mul_one, two_nsmul]
  have h2e0_supp : 2 • e0 ∈ f.support := by
    rw [mem_support_iff, hf_eq]
    simp [coeff_monomial, h2e0_ne.symm]
  have h2e1_supp : 2 • e1 ∈ f.support := by
    rw [mem_support_iff, hf_eq]
    simp [coeff_monomial, h2e0_ne]
  have hbasis_eq : newtonPolytopeBasis f = {e0, e1} := by
    ext α
    rw [mem_newtonPolytopeBasis_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · have hconv : Convex ℝ {y : Fin 2 → ℝ | y 0 + y 1 = 2} := fun a ha b hb s t _ _ hst ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
        calc s * a 0 + t * b 0 + (s * a 1 + t * b 1)
            = s * (a 0 + a 1) + t * (b 0 + b 1) := by ring
          _ = 2 := by rw [ha, hb]; linarith
      have hsub : f.exponentSupport ⊆ {y : Fin 2 → ℝ | y 0 + y 1 = 2} := by
        intro y hy
        obtain ⟨u, hu, rfl⟩ := mem_exponentSupport_iff.mp hy
        rw [hf_eq, mem_support_iff] at hu
        by_cases h0 : 2 • e0 = u
        · subst h0; simp [e0]
        · by_cases h1 : 2 • e1 = u
          · subst h1; simp [e1]
          · simp [coeff_monomial, h0, h1] at hu
      have hline := convexHull_min hsub hconv hmem
      simp only [Set.mem_ofPred_eq, exponentCast_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hline
      have hdeg : α 0 + α 1 = 1 := by
        have hsumR : (α 0 : ℝ) + (α 1 : ℝ) = 1 := by linarith
        exact_mod_cast hsumR
      have hcases : (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inl (Finsupp.ext fun i ↦ by fin_cases i <;> simp [e0, h0, h1])
      · exact Or.inr (Finsupp.ext fun i ↦ by fin_cases i <;> simp [e1, h0, h1])
    · rintro (rfl | rfl)
      · exact exponentCast_mem_newtonPolytope h2e0_supp
      · exact exponentCast_mem_newtonPolytope h2e1_supp
  refine ⟨hbasis_eq, ?_, isMidpointClosed_newtonPolytopeBasis f⟩
  rw [hbasis_eq, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨fun h0 ↦ by have := congrFun (congrArg DFunLike.coe h0) 0; simp [e0] at this,
    fun h1 ↦ by have := congrFun (congrArg DFunLike.coe h1) 1; simp [e1] at this⟩

/-- Positive `Fin 2` non-vacuity witness for `IsSparseSOS` on the Newton polytope basis:
`X 0 ^ 2 + X 1 ^ 2` belongs to `IsSparseSOS f.support (newtonPolytopeBasis f) (Matrix.of 1)`. -/
theorem isSparseSOS_X_zero_sq_add_X_one_sq :
    let f : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2
    IsSparseSOS f.support (newtonPolytopeBasis f) (Matrix.of 1) f := by
  intro f
  refine (isSparseSOS_iff_isSumSq_newtonPolytopeBasis (Set.Subset.refl _)).mpr ?_
  exact (IsSquare.sq (X 0 : MvPolynomial (Fin 2) ℝ)).isSumSq.add
    (IsSquare.sq (X 1 : MvPolynomial (Fin 2) ℝ)).isSumSq

/-- Negative non-tautology witness on `Fin 2`: `-1` never belongs to `IsSparseSOS A B S` for any
support `A`, basis `B`, and sparsity pattern `S`. -/
theorem not_isSparseSOS_neg_one (A B : Finset (Fin 2 →₀ ℕ)) (S : Matrix B B ℝ) :
    ¬ IsSparseSOS A B S (-1 : MvPolynomial (Fin 2) ℝ) := by
  intro h
  have hev := h.eval_nonneg (fun _ ↦ 0)
  simp only [map_neg, map_one] at hev
  linarith

end Witnesses

end PaperLib.Optimization.SumOfSquares

namespace PaperLib.MvPolynomial

section SharpnessWitnesses

/-- Sharpness witness for `PaperLib.MvPolynomial.IsMidpointClosed`:
`{0, Finsupp.single (0 : Fin 1) 2}` is not midpoint-closed because both elements have parity `0`
while their midpoint `Finsupp.single 0 1` is absent. -/
theorem not_isMidpointClosed_fin1 :
    ¬ IsMidpointClosed ({0, Finsupp.single (0 : Fin 1) 2} : Finset (Fin 1 →₀ ℕ)) := by
  intro hclosed
  let e2 : Fin 1 →₀ ℕ := Finsupp.single 0 2
  have hpar : parityType (0 : Fin 1 →₀ ℕ) = parityType e2 := by
    rw [show e2 = 2 • Finsupp.single (0 : Fin 1) 1 by
      exact Finsupp.ext fun i ↦ by fin_cases i; simp [e2],
      parityType_two_nsmul, parityType_zero]
  obtain ⟨γ, hγ_mem, hγ_eq⟩ :=
    hclosed 0 (Finset.mem_insert_self _ _) e2 (by simp [e2]) hpar
  have hγ_val : γ 0 = 1 := by
    have h0 := congrFun (congrArg DFunLike.coe hγ_eq) 0
    simp only [zero_add, e2, Finsupp.single_eq_same, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at h0
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hγ_mem
  rcases hγ_mem with rfl | rfl
  · simp at hγ_val
  · simp only [Finsupp.single_eq_same] at hγ_val
    omega

end SharpnessWitnesses

end PaperLib.MvPolynomial
