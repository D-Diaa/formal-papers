module

public import PaperLib.Algebra.PolynomialIdentity.Formanek
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Algebra.CyclicQuotient

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cyclic Equivalence, Scalar-Valued Polynomials, and Matrix Waring Obstructions

This module develops cyclic equivalence (`FreeAlgebra.commutatorSpan`,
`FreeAlgebra.IsCyclicallyEquivalent`) and scalar-valued polynomials on matrix algebras
(`Matrix.IsScalarValuedPoly`), proves scalar-extension descent for non-scalar and
non-PI-cyclically-equivalent polynomials, and establishes elementary matrix Waring decompositions
and hypothesis-sharpness counterexamples under standard Lean axioms:

1. **Cyclic equivalence and scalar-valued polynomials**:
   - `FreeAlgebra.commutatorSpan`, `FreeAlgebra.mem_commutatorSpan_iff`, and equivalence with
     `TauCeti.commutatorSubmodule`.
   - `FreeAlgebra.IsCyclicallyEquivalent` (with `.refl`, `.symm`, `.trans`, and congruence under
     `AlgHom` and `FreeAlgebra.rename`), and trace invariance
     `Matrix.trace_lift_eq_of_isCyclicallyEquivalent`.
   - `Matrix.IsScalarValuedPoly` (`_def`, `_iff`), universal scalar-valuedness in sizes `0` and
     `1`, and scalar-extension preservation (`Matrix.not_isScalarValuedPoly_mapRingHom_algebraMap`
     and `Matrix.not_isCyclicallyEquivalent_pi_mapRingHom_algebraMap`).
2. **Elementary matrix Waring cases and sharpness counterexamples**:
   - `Matrix.exists_linear_comb_one_iota` and `Matrix.exists_linear_comb_five_iota`:
     linear-generator polynomial `FreeAlgebra.ι K j` (every matrix is a `1`-term, hence `5`-term,
     combination), with hypothesis verification for `2 ≤ n`.
   - `Matrix.exists_linear_comb_four_sq_fin_two` and `Matrix.exists_linear_comb_five_sq_fin_two`:
     every `2 × 2` matrix over a commutative ring is a linear combination of `4` (hence `5`)
     squares, with hypothesis verification over characteristic-zero fields.
   - Sharpness of `¬ Matrix.IsScalarValuedPoly`: over `ℂ` (`n = 2`),
     `FreeAlgebra.commutatorPoly ℂ ^ 2` is not cyclically equivalent to any PI of `M₂(ℂ)` (via
     trace `-8 ≠ 0`), yet is scalar-valued on `M₂(ℂ)` and cannot span `Matrix.single 0 1 1`.
   - Sharpness of non-cyclic-equivalence to a PI: over `ℂ` (`n = 2`),
     `FreeAlgebra.commutatorPoly ℂ` is not scalar-valued on `M₂(ℂ)`, yet is cyclically equivalent
     to `0` and cannot span `1 : Matrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

- `FreeAlgebra.commutatorSpan`, `FreeAlgebra.commutatorSpan_def`,
  `FreeAlgebra.mem_commutatorSpan_iff`, `FreeAlgebra.commutatorSpan_eq_commutatorSubmodule`.
- `FreeAlgebra.IsCyclicallyEquivalent`, `FreeAlgebra.isCyclicallyEquivalent_def`,
  `FreeAlgebra.isCyclicallyEquivalent_iff`, `FreeAlgebra.IsCyclicallyEquivalent.refl`,
  `FreeAlgebra.IsCyclicallyEquivalent.symm`, `FreeAlgebra.IsCyclicallyEquivalent.trans`.
- `Matrix.trace_lift_eq_of_isCyclicallyEquivalent`, `Matrix.IsScalarValuedPoly`,
  `Matrix.isScalarValuedPoly_def`, `Matrix.isScalarValuedPoly_iff`,
  `Matrix.not_isScalarValuedPoly_mapRingHom_algebraMap`,
  `Matrix.not_isCyclicallyEquivalent_pi_mapRingHom_algebraMap`.
- `Matrix.exists_linear_comb_one_iota`, `Matrix.exists_linear_comb_five_iota`,
  `Matrix.exists_linear_comb_four_sq_fin_two`, `Matrix.exists_linear_comb_five_sq_fin_two`,
  `Matrix.isScalarValuedPoly_commutatorPoly_sq_fin_two`,
  `Matrix.not_isCyclicallyEquivalent_pi_commutatorPoly_sq_fin_two_complex`,
  `Matrix.not_exists_linear_comb_commutatorPoly_sq_fin_two_complex`,
  `Matrix.not_isScalarValuedPoly_commutatorPoly_fin_two`,
  `Matrix.isCyclicallyEquivalent_commutatorPoly_zero`,
  `Matrix.not_exists_linear_comb_commutatorPoly_fin_two_complex`.
-/

@[expose] public section

universe u

/-! ### 1. Cyclic Equivalence and Commutator Spans in Free Algebras -/

namespace FreeAlgebra

section CommutatorSpan

variable (R X : Type*) [CommRing R]

/-- The `R`-submodule of `FreeAlgebra R X` spanned by all additive commutators `f * g - g * f`. -/
def commutatorSpan : Submodule R (FreeAlgebra R X) :=
  Submodule.span R { f * g - g * f | (f : FreeAlgebra R X) (g : FreeAlgebra R X) }

/-- Definitional expansion of `FreeAlgebra.commutatorSpan`. -/
theorem commutatorSpan_def :
    commutatorSpan R X =
      Submodule.span R { f * g - g * f | (f : FreeAlgebra R X) (g : FreeAlgebra R X) } := rfl

/-- Identification of `FreeAlgebra.commutatorSpan R X` with `TauCeti.commutatorSubmodule R
(FreeAlgebra R X)`. -/
theorem commutatorSpan_eq_commutatorSubmodule :
    commutatorSpan R X = TauCeti.commutatorSubmodule R (FreeAlgebra R X) := by
  refine le_antisymm ?_ ?_
  · rw [commutatorSpan_def, Submodule.span_le]
    rintro _ ⟨f, g, rfl⟩
    exact TauCeti.mul_sub_mul_mem_commutatorSubmodule R (FreeAlgebra R X) f g
  · rw [← Submodule.ker_mkQ (commutatorSpan R X), TauCeti.commutatorSubmodule_le_ker_iff]
    intro f g
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨f, g, rfl⟩

variable {R X}

/-- Every additive commutator `f * g - g * f` belongs to `FreeAlgebra.commutatorSpan R X`. -/
theorem mul_sub_mul_mem_commutatorSpan (f g : FreeAlgebra R X) :
    f * g - g * f ∈ commutatorSpan R X :=
  Submodule.subset_span ⟨f, g, rfl⟩

/-- The degree-`2` commutator polynomial `FreeAlgebra.commutatorPoly R` belongs to
`FreeAlgebra.commutatorSpan R (Fin 2)`. -/
theorem commutatorPoly_mem_commutatorSpan :
    commutatorPoly R ∈ commutatorSpan R (Fin 2) :=
  mul_sub_mul_mem_commutatorSpan (FreeAlgebra.ι R 0) (FreeAlgebra.ι R 1)

/-- Characterization of `FreeAlgebra.commutatorSpan R X` as closure under finite sums of
commutators `a_i * b_i - b_i * a_i`. -/
theorem mem_commutatorSpan_iff {u : FreeAlgebra R X} :
    u ∈ commutatorSpan R X ↔
      ∃ (k : ℕ) (a b : Fin k → FreeAlgebra R X), u = ∑ i : Fin k, (a i * b i - b i * a i) := by
  constructor
  · intro hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨f, g, rfl⟩
      exact ⟨1, fun _ ↦ f, fun _ ↦ g, by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with ⟨k₁, a₁, b₁, rfl⟩
      rcases hy with ⟨k₂, a₂, b₂, rfl⟩
      refine ⟨k₁ + k₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
      rw [Fin.sum_univ_add]
      simp [Fin.addCases]
    | smul r x _ hx =>
      rcases hx with ⟨k, a, b, rfl⟩
      refine ⟨k, fun i ↦ r • a i, b, ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  · rintro ⟨k, a, b, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ mul_sub_mul_mem_commutatorSpan (a i) (b i)

end CommutatorSpan

section CyclicEquivalence

variable {R X : Type*} [CommRing R]

/-- Two noncommutative polynomials `f, g : FreeAlgebra R X` are **cyclically equivalent**
(`FreeAlgebra.IsCyclicallyEquivalent f g`) if `f - g` lies in `FreeAlgebra.commutatorSpan R X`. -/
def IsCyclicallyEquivalent (f g : FreeAlgebra R X) : Prop :=
  f - g ∈ commutatorSpan R X

/-- Definitional expansion of `FreeAlgebra.IsCyclicallyEquivalent`. -/
theorem isCyclicallyEquivalent_def (f g : FreeAlgebra R X) :
    IsCyclicallyEquivalent f g = (f - g ∈ commutatorSpan R X) := rfl

/-- Characterization of `FreeAlgebra.IsCyclicallyEquivalent` via membership in
`FreeAlgebra.commutatorSpan R X`. -/
@[grind =]
theorem isCyclicallyEquivalent_iff {f g : FreeAlgebra R X} :
    IsCyclicallyEquivalent f g ↔ f - g ∈ commutatorSpan R X := Iff.rfl

/-- Cyclic equivalence is reflexive. -/
@[refl]
theorem IsCyclicallyEquivalent.refl (f : FreeAlgebra R X) : IsCyclicallyEquivalent f f := by
  rw [isCyclicallyEquivalent_iff, sub_self]
  exact Submodule.zero_mem _

/-- Cyclic equivalence is symmetric. -/
@[symm]
theorem IsCyclicallyEquivalent.symm {f g : FreeAlgebra R X}
    (h : IsCyclicallyEquivalent f g) : IsCyclicallyEquivalent g f := by
  rw [isCyclicallyEquivalent_iff] at h ⊢
  simpa only [neg_sub] using Submodule.neg_mem _ h

/-- Cyclic equivalence is transitive. -/
@[trans]
theorem IsCyclicallyEquivalent.trans {f g h : FreeAlgebra R X}
    (h₁ : IsCyclicallyEquivalent f g) (h₂ : IsCyclicallyEquivalent g h) :
    IsCyclicallyEquivalent f h := by
  rw [isCyclicallyEquivalent_iff] at h₁ h₂ ⊢
  simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂

/-- `FreeAlgebra.IsCyclicallyEquivalent` is an equivalence relation on `FreeAlgebra R X`. -/
theorem isCyclicallyEquivalent_equivalence :
    Equivalence (@IsCyclicallyEquivalent R X _) :=
  ⟨IsCyclicallyEquivalent.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Opposite products `f * g` and `g * f` are cyclically equivalent. -/
theorem IsCyclicallyEquivalent.mul_comm (f g : FreeAlgebra R X) :
    IsCyclicallyEquivalent (f * g) (g * f) :=
  mul_sub_mul_mem_commutatorSpan f g

/-- Any `R`-algebra homomorphism between free algebras preserves cyclic equivalence. -/
theorem IsCyclicallyEquivalent.map {Y : Type*} (φ : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y)
    {f g : FreeAlgebra R X} (h : IsCyclicallyEquivalent f g) :
    IsCyclicallyEquivalent (φ f) (φ g) := by
  rw [isCyclicallyEquivalent_iff] at h ⊢
  obtain ⟨k, a, b, hsum⟩ := mem_commutatorSpan_iff.mp h
  refine mem_commutatorSpan_iff.mpr ⟨k, fun i ↦ φ (a i), fun i ↦ φ (b i), ?_⟩
  rw [← map_sub, hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_mul, map_mul]

/-- Variable renaming preserves cyclic equivalence. -/
theorem IsCyclicallyEquivalent.rename {Y : Type*} (e : X → Y) {f g : FreeAlgebra R X}
    (h : IsCyclicallyEquivalent f g) :
    IsCyclicallyEquivalent (FreeAlgebra.rename e f) (FreeAlgebra.rename e g) :=
  h.map (FreeAlgebra.rename e)

end CyclicEquivalence

end FreeAlgebra

/-! ### 2. Matrix Trace Invariance and Scalar-Valued Polynomials -/

namespace Matrix

section TraceInvariance

variable {R X : Type*} [CommRing R]

/-- Evaluation into square matrices kills `FreeAlgebra.commutatorSpan R X` under `Matrix.trace`. -/
theorem trace_lift_eq_zero_of_mem_commutatorSpan_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] {u : FreeAlgebra R X} (hu : u ∈ FreeAlgebra.commutatorSpan R X)
    (v : X → Matrix ι ι R) :
    (FreeAlgebra.lift R v u).trace = 0 := by
  rw [FreeAlgebra.commutatorSpan_eq_commutatorSubmodule] at hu
  exact TauCeti.trace_map_eq_zero_of_mem_commutatorSubmodule (FreeAlgebra.lift R v) hu

/-- Cyclically equivalent polynomials have identical traces under every matrix evaluation in
`Matrix ι ι R`. -/
theorem trace_lift_eq_of_isCyclicallyEquivalent_of_fintype {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f g : FreeAlgebra R X} (h : FreeAlgebra.IsCyclicallyEquivalent f g)
    (v : X → Matrix ι ι R) :
    (FreeAlgebra.lift R v f).trace = (FreeAlgebra.lift R v g).trace := by
  have hzero := trace_lift_eq_zero_of_mem_commutatorSpan_of_fintype h v
  rw [map_sub, Matrix.trace_sub, sub_eq_zero] at hzero
  exact hzero

/-- Cyclically equivalent polynomials have identical traces under every evaluation into
`Matrix (Fin n) (Fin n) R`. -/
theorem trace_lift_eq_of_isCyclicallyEquivalent {n : ℕ} {f g : FreeAlgebra R X}
    (h : FreeAlgebra.IsCyclicallyEquivalent f g) (v : X → Matrix (Fin n) (Fin n) R) :
    (FreeAlgebra.lift R v f).trace = (FreeAlgebra.lift R v g).trace :=
  trace_lift_eq_of_isCyclicallyEquivalent_of_fintype h v

end TraceInvariance

section ScalarValuedPoly

/-- A polynomial `p : FreeAlgebra K (Fin m)` is **scalar-valued** on `Matrix (Fin n) (Fin n) K`
if every matrix evaluation `FreeAlgebra.lift K v p` is a scalar multiple `c • 1` of the identity
matrix. -/
def IsScalarValuedPoly {K : Type*} [Field K] (n : ℕ) {m : ℕ} (p : FreeAlgebra K (Fin m)) : Prop :=
  ∀ v : Fin m → Matrix (Fin n) (Fin n) K, ∃ c : K, FreeAlgebra.lift K v p = c • 1

/-- Definitional expansion of `Matrix.IsScalarValuedPoly`. -/
theorem isScalarValuedPoly_def {K : Type*} [Field K] (n : ℕ) {m : ℕ}
    (p : FreeAlgebra K (Fin m)) :
    IsScalarValuedPoly n p =
      ∀ v : Fin m → Matrix (Fin n) (Fin n) K, ∃ c : K, FreeAlgebra.lift K v p = c • 1 := rfl

/-- Characterization of `Matrix.IsScalarValuedPoly`. -/
@[grind =]
theorem isScalarValuedPoly_iff {K : Type*} [Field K] {n m : ℕ} {p : FreeAlgebra K (Fin m)} :
    IsScalarValuedPoly n p ↔
      ∀ v : Fin m → Matrix (Fin n) (Fin n) K, ∃ c : K, FreeAlgebra.lift K v p = c • 1 := Iff.rfl

/-- Every polynomial is scalar-valued on `0 × 0` matrices. -/
@[simp]
theorem isScalarValuedPoly_zero {K : Type*} [Field K] {m : ℕ} (p : FreeAlgebra K (Fin m)) :
    IsScalarValuedPoly 0 p := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- Every polynomial is scalar-valued on `1 × 1` matrices. -/
@[simp]
theorem isScalarValuedPoly_one {K : Type*} [Field K] {m : ℕ} (p : FreeAlgebra K (Fin m)) :
    IsScalarValuedPoly 1 p := fun v ↦
  ⟨(FreeAlgebra.lift K v p) 0 0, by
    ext i j
    fin_cases i; fin_cases j
    simp⟩

/-- Every constant polynomial `algebraMap K _ c` is scalar-valued on `Matrix (Fin n) (Fin n) K`. -/
@[simp]
theorem isScalarValuedPoly_algebraMap {K : Type*} [Field K] (n : ℕ) {m : ℕ} (c : K) :
    IsScalarValuedPoly n (algebraMap K (FreeAlgebra K (Fin m)) c) := fun v ↦
  ⟨c, by rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩

/-- Every polynomial identity of `Matrix (Fin n) (Fin n) K` is scalar-valued on
`Matrix (Fin n) (Fin n) K`. -/
theorem isScalarValuedPoly_of_satisfiesPoly {K : Type*} [Field K] {n m : ℕ}
    {p : FreeAlgebra K (Fin m)} (hp : Algebra.SatisfiesPoly K (Matrix (Fin n) (Fin n) K) p) :
    IsScalarValuedPoly n p := fun v ↦ ⟨0, by rw [hp v, zero_smul]⟩

end ScalarValuedPoly

/-! ### 3. Scalar-Extension Preservation of Non-Scalar and Non-PI-Cyclic Conditions -/

section Helpers

private theorem lift_mapRingHom_algebraMap_matrix {F K : Type*} [Field F] [Field K]
    [Algebra F K] {n m : ℕ} (v : Fin m → Matrix (Fin n) (Fin n) F)
    (q : FreeAlgebra F (Fin m)) :
    FreeAlgebra.lift K (fun j ↦ (v j).map (algebraMap F K))
        (FreeAlgebra.mapRingHom (algebraMap F K) q) =
      (FreeAlgebra.lift F v q).map (algebraMap F K) := by
  induction q using FreeAlgebra.induction with
  | grade0 r =>
    rw [FreeAlgebra.mapRingHom_algebraMap, AlgHom.commutes, AlgHom.commutes]
    ext a b
    by_cases hab : a = b <;> simp [Algebra.algebraMap_eq_smul_one, hab]
  | grade1 x => simp
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, Matrix.map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ext i j; simp

/-- If `p : FreeAlgebra F (Fin m)` is not scalar-valued on `Mₙ(F)`, then its base change along any
field extension `F →+* K` is not scalar-valued on `Mₙ(K)`. -/
theorem not_isScalarValuedPoly_mapRingHom_algebraMap {F K : Type*} [Field F] [Field K]
    [Algebra F K] {n m : ℕ} {p : FreeAlgebra F (Fin m)} (hns : ¬ IsScalarValuedPoly n p) :
    ¬ IsScalarValuedPoly n (FreeAlgebra.mapRingHom (algebraMap F K) p) := by
  intro hsK
  apply hns
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isScalarValuedPoly_zero p
  · let i0 : Fin n := ⟨0, hn⟩
    intro v
    obtain ⟨c, hc⟩ := hsK (fun j ↦ (v j).map (algebraMap F K))
    rw [lift_mapRingHom_algebraMap_matrix] at hc
    have hdiag : algebraMap F K ((FreeAlgebra.lift F v p) i0 i0) = c := by
      have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i0 i0) hc
      simpa using hentry
    refine ⟨(FreeAlgebra.lift F v p) i0 i0, ?_⟩
    ext a b
    have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M a b) hc
    rw [← hdiag] at hentry
    by_cases hab : a = b
    · subst hab
      have h0 : algebraMap F K ((FreeAlgebra.lift F v p) a a) =
          algebraMap F K ((FreeAlgebra.lift F v p) i0 i0) := by simpa using hentry
      simpa using (algebraMap F K).injective h0
    · have h0 : algebraMap F K ((FreeAlgebra.lift F v p) a b) = 0 := by
        simpa [hab] using hentry
      simpa [hab] using (algebraMap F K).injective (h0.trans (map_zero (algebraMap F K)).symm)

private theorem lift_word_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n m : ℕ} (v : Fin m → Matrix (Fin n) (Fin n) F) (l : List (Fin m)) :
    (l.map fun x ↦ (v x).map (algebraMap F K)).prod =
      ((l.map v).prod).map (algebraMap F K) := by
  induction l with
  | nil =>
    ext a b
    by_cases hab : a = b <;> simp [hab]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.map_mul]

private noncomputable def linearRetractFreeAlgebra {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (g : FreeAlgebra K X) : FreeAlgebra F X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid g).coeff.sum fun w c ↦
    ℓ c • (w.toList.map (FreeAlgebra.ι F)).prod

private theorem wordCoeff_linearRetractFreeAlgebra {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (g : FreeAlgebra K X) (u : FreeMonoid X) :
    FreeAlgebra.wordCoeff (linearRetractFreeAlgebra ℓ g) u = ℓ (FreeAlgebra.wordCoeff g u) := by
  classical
  dsimp only [linearRetractFreeAlgebra]
  rw [Finsupp.sum, FreeAlgebra.wordCoeff_sum]
  have hterm : ∀ w : FreeMonoid X,
      FreeAlgebra.wordCoeff
          (ℓ ((FreeAlgebra.equivMonoidAlgebraFreeMonoid g).coeff w) •
            (w.toList.map (FreeAlgebra.ι F)).prod) u =
        if w = u then ℓ (FreeAlgebra.wordCoeff g u) else 0 := by
    intro w
    rw [FreeAlgebra.wordCoeff_smul, FreeAlgebra.wordCoeff_list_prod_map_ι, smul_eq_mul]
    by_cases hw : w = u
    · subst hw; simp [FreeAlgebra.wordCoeff_def]
    · have hne : u.toList ≠ w.toList := fun h ↦ hw (FreeMonoid.ext h.symm)
      simp [hw, hne]
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_ite_eq']
  split_ifs with hu
  · rfl
  · have hu0 : FreeAlgebra.wordCoeff g u = 0 := by
      simpa [FreeAlgebra.wordCoeff_def] using Finsupp.notMem_support_iff.mp hu
    rw [hu0, map_zero]

private theorem linearRetractFreeAlgebra_zero {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) :
    linearRetractFreeAlgebra ℓ (0 : FreeAlgebra K X) = 0 := by
  refine FreeAlgebra.ext fun u ↦ ?_
  simp [wordCoeff_linearRetractFreeAlgebra]

private theorem linearRetractFreeAlgebra_add {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (a b : FreeAlgebra K X) :
    linearRetractFreeAlgebra ℓ (a + b) =
      linearRetractFreeAlgebra ℓ a + linearRetractFreeAlgebra ℓ b := by
  refine FreeAlgebra.ext fun u ↦ ?_
  simp [wordCoeff_linearRetractFreeAlgebra]

private theorem linearRetractFreeAlgebra_sub {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (a b : FreeAlgebra K X) :
    linearRetractFreeAlgebra ℓ (a - b) =
      linearRetractFreeAlgebra ℓ a - linearRetractFreeAlgebra ℓ b := by
  refine FreeAlgebra.ext fun u ↦ ?_
  simp [wordCoeff_linearRetractFreeAlgebra]

private theorem linearRetractFreeAlgebra_smul_word {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (c : K) (w : FreeMonoid X) :
    linearRetractFreeAlgebra ℓ (c • (w.toList.map (FreeAlgebra.ι K)).prod) =
      ℓ c • (w.toList.map (FreeAlgebra.ι F)).prod := by
  classical
  refine FreeAlgebra.ext fun u ↦ ?_
  rw [wordCoeff_linearRetractFreeAlgebra, FreeAlgebra.wordCoeff_smul,
    FreeAlgebra.wordCoeff_list_prod_map_ι, FreeAlgebra.wordCoeff_smul,
    FreeAlgebra.wordCoeff_list_prod_map_ι, smul_eq_mul, smul_eq_mul]
  split_ifs <;> simp

private theorem linearRetractFreeAlgebra_mapRingHom {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (hℓ : ℓ 1 = 1) (p : FreeAlgebra F X) :
    linearRetractFreeAlgebra ℓ (FreeAlgebra.mapRingHom (algebraMap F K) p) = p := by
  refine FreeAlgebra.ext fun u ↦ ?_
  rw [wordCoeff_linearRetractFreeAlgebra, FreeAlgebra.wordCoeff_mapRingHom,
    Algebra.algebraMap_eq_smul_one, map_smul, hℓ, smul_eq_mul, mul_one]

private theorem linearRetractFreeAlgebra_commutator_mem {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (x y : FreeAlgebra K X) :
    linearRetractFreeAlgebra ℓ (x * y - y * x) ∈ FreeAlgebra.commutatorSpan F X := by
  set mx := FreeAlgebra.equivMonoidAlgebraFreeMonoid x
  set my := FreeAlgebra.equivMonoidAlgebraFreeMonoid y
  have hx_eq : x = FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm mx :=
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply x).symm
  have hy_eq : y = FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm my :=
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply y).symm
  rw [hx_eq, hy_eq]
  clear hx_eq hy_eq
  induction mx using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero, zero_mul, mul_zero, sub_self, linearRetractFreeAlgebra_zero]
    exact Submodule.zero_mem _
  | add x₁ x₂ hx₁ hx₂ =>
    have hlin : (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (x₁ + x₂) *
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm my -
        FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm my *
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (x₁ + x₂)) =
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm x₁ *
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm my -
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm my *
            FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm x₁) +
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm x₂ *
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm my -
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm my *
            FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm x₂) := by
      rw [map_add]
      simp only [add_mul, mul_add]
      abel
    rw [hlin, linearRetractFreeAlgebra_add]
    exact Submodule.add_mem _ hx₁ hx₂
  | single wx cx =>
    induction my using MonoidAlgebra.induction_linear with
    | zero =>
      simp only [map_zero, mul_zero, zero_mul, sub_self, linearRetractFreeAlgebra_zero]
      exact Submodule.zero_mem _
    | add y₁ y₂ hy₁ hy₂ =>
      have hlin : (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single wx cx) *
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (y₁ + y₂) -
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (y₁ + y₂) *
            FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single wx cx)) =
          (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single wx cx) *
            FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm y₁ -
            FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm y₁ *
              FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single wx cx)) +
          (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single wx cx) *
            FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm y₂ -
            FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm y₂ *
              FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single wx cx)) := by
        rw [map_add]
        simp only [add_mul, mul_add]
        abel
      rw [hlin, linearRetractFreeAlgebra_add]
      exact Submodule.add_mem _ hy₁ hy₂
    | single wy cy =>
      have hsymm_x : FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
          (MonoidAlgebra.single wx cx) = cx • (wx.toList.map (FreeAlgebra.ι K)).prod := by
        apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
        rw [AlgEquiv.apply_symm_apply, map_smul,
          FreeAlgebra.equivMonoidAlgebraFreeMonoid_list_prod_map_ι, FreeMonoid.ofList_toList,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hsymm_y : FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
          (MonoidAlgebra.single wy cy) = cy • (wy.toList.map (FreeAlgebra.ι K)).prod := by
        apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
        rw [AlgEquiv.apply_symm_apply, map_smul,
          FreeAlgebra.equivMonoidAlgebraFreeMonoid_list_prod_map_ι, FreeMonoid.ofList_toList,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsymm_x, hsymm_y]
      have hprod :
          (cx • (wx.toList.map (FreeAlgebra.ι K)).prod) *
            (cy • (wy.toList.map (FreeAlgebra.ι K)).prod) -
          (cy • (wy.toList.map (FreeAlgebra.ι K)).prod) *
            (cx • (wx.toList.map (FreeAlgebra.ι K)).prod) =
          (cx * cy) • ((wx * wy).toList.map (FreeAlgebra.ι K)).prod -
          (cx * cy) • ((wy * wx).toList.map (FreeAlgebra.ι K)).prod := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm cy cx,
          FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.map_append, List.map_append,
          List.prod_append, List.prod_append]
      rw [hprod, linearRetractFreeAlgebra_sub, linearRetractFreeAlgebra_smul_word,
        linearRetractFreeAlgebra_smul_word, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        List.map_append, List.map_append, List.prod_append, List.prod_append, ← smul_sub]
      exact Submodule.smul_mem _ _ (FreeAlgebra.mul_sub_mul_mem_commutatorSpan _ _)

private theorem linearRetractFreeAlgebra_mem_commutatorSpan {F K X : Type*} [Field F] [Field K]
    [Algebra F K] (ℓ : K →ₗ[F] F) (g : FreeAlgebra K X)
    (hg : g ∈ FreeAlgebra.commutatorSpan K X) :
    linearRetractFreeAlgebra ℓ g ∈ FreeAlgebra.commutatorSpan F X := by
  obtain ⟨k, a, b, rfl⟩ := FreeAlgebra.mem_commutatorSpan_iff.mp hg
  have hsum : ∀ (m : ℕ) (f : Fin m → FreeAlgebra K X),
      linearRetractFreeAlgebra ℓ (∑ i : Fin m, f i) =
        ∑ i : Fin m, linearRetractFreeAlgebra ℓ (f i) := by
    intro m f
    induction m with
    | zero => simpa using linearRetractFreeAlgebra_zero ℓ
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, linearRetractFreeAlgebra_add, ih, Fin.sum_univ_castSucc]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ linearRetractFreeAlgebra_commutator_mem ℓ (a i) (b i)

private theorem lift_linearRetractFreeAlgebra_entry {F K : Type*} [Field F] [Field K]
    [Algebra F K] {n m : ℕ} (ℓ : K →ₗ[F] F) (g : FreeAlgebra K (Fin m))
    (v : Fin m → Matrix (Fin n) (Fin n) F) (a b : Fin n) :
    (FreeAlgebra.lift F v (linearRetractFreeAlgebra ℓ g)) a b =
      ℓ ((FreeAlgebra.lift K (fun j ↦ (v j).map (algebraMap F K)) g) a b) := by
  set mg := FreeAlgebra.equivMonoidAlgebraFreeMonoid g
  have hg_eq : g = FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm mg :=
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm_apply_apply g).symm
  rw [hg_eq]
  clear hg_eq
  induction mg using MonoidAlgebra.induction_linear with
  | zero =>
    simp [linearRetractFreeAlgebra_zero]
  | add g₁ g₂ hg₁ hg₂ =>
    rw [map_add, linearRetractFreeAlgebra_add, map_add, Matrix.add_apply, hg₁, hg₂, ← map_add]
    simp
  | single w c =>
    have hsymm : FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (MonoidAlgebra.single w c) =
        c • (w.toList.map (FreeAlgebra.ι K)).prod := by
      apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
      rw [AlgEquiv.apply_symm_apply, map_smul,
        FreeAlgebra.equivMonoidAlgebraFreeMonoid_list_prod_map_ι, FreeMonoid.ofList_toList,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsymm, linearRetractFreeAlgebra_smul_word, map_smul, map_smul, map_list_prod,
      map_list_prod]
    have hmap_F : (List.map (FreeAlgebra.lift F v) (List.map (FreeAlgebra.ι F) w.toList)).prod =
        (w.toList.map v).prod := by
      rw [List.map_map]
      congr 1
      ext x
      simp
    have hmap_K :
        (List.map (FreeAlgebra.lift K fun j ↦ (v j).map (algebraMap F K))
          (List.map (FreeAlgebra.ι K) w.toList)).prod =
        ((w.toList.map v).prod).map (algebraMap F K) := by
      rw [List.map_map, ← lift_word_map_algebraMap]
      congr 1
      ext x
      simp
    rw [hmap_F, hmap_K, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, smul_eq_mul, mul_comm c _, ← Algebra.smul_def, map_smul, smul_eq_mul,
      mul_comm]

/-- If `p : FreeAlgebra F (Fin m)` is not cyclically equivalent to any polynomial identity of
`Mₙ(F)`, then its base change along any field extension `F →+* K` is not cyclically equivalent to
any polynomial identity of `Mₙ(K)`. -/
theorem not_isCyclicallyEquivalent_pi_mapRingHom_algebraMap {F K : Type*} [Field F]
    [Field K] [Algebra F K] {n m : ℕ} {p : FreeAlgebra F (Fin m)}
    (hpi : ∀ q : FreeAlgebra F (Fin m),
      Algebra.SatisfiesPoly F (Matrix (Fin n) (Fin n) F) q →
      ¬ FreeAlgebra.IsCyclicallyEquivalent p q) :
    ∀ qK : FreeAlgebra K (Fin m),
      Algebra.SatisfiesPoly K (Matrix (Fin n) (Fin n) K) qK →
      ¬ FreeAlgebra.IsCyclicallyEquivalent (FreeAlgebra.mapRingHom (algebraMap F K) p) qK := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  intro qK hsat hcyc
  rw [FreeAlgebra.isCyclicallyEquivalent_iff] at hcyc
  have hmemF : p - linearRetractFreeAlgebra ℓ qK ∈ FreeAlgebra.commutatorSpan F (Fin m) := by
    rw [← linearRetractFreeAlgebra_mapRingHom ℓ hℓ p, ← linearRetractFreeAlgebra_sub]
    exact linearRetractFreeAlgebra_mem_commutatorSpan ℓ _ hcyc
  have hsatF :
      Algebra.SatisfiesPoly F (Matrix (Fin n) (Fin n) F) (linearRetractFreeAlgebra ℓ qK) := by
    intro v
    ext a b
    rw [lift_linearRetractFreeAlgebra_entry, hsat (fun j ↦ (v j).map (algebraMap F K))]
    simp
  exact hpi (linearRetractFreeAlgebra ℓ qK) hsatF hmemF

end Helpers

/-! ### 4. Unmarked Base Cases and Sharpness Counterexamples (Standard Axioms) -/

section BaseCases

/-- **Base case 1 (1-term decomposition for `FreeAlgebra.ι K j`)**: over any commutative semiring
`K`, every `n × n` matrix `A` equals `1 • FreeAlgebra.lift K (fun _ ↦ A) (FreeAlgebra.ι K j)`. -/
theorem exists_linear_comb_one_iota {K : Type*} [CommSemiring K] {n m : ℕ} (j : Fin m)
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (c : K) (v : Fin m → Matrix (Fin n) (Fin n) K),
      c • FreeAlgebra.lift K v (FreeAlgebra.ι K j) = A :=
  ⟨1, fun _ ↦ A, by simp⟩

/-- **Base case 1 (5-term form for `FreeAlgebra.ι K j`)**: over any commutative semiring `K`,
every `n × n` matrix `A` is a `5`-term `K`-linear combination of evaluations of
`FreeAlgebra.ι K j`. -/
theorem exists_linear_comb_five_iota {K : Type*} [CommSemiring K] {n m : ℕ} (j : Fin m)
    (A : Matrix (Fin n) (Fin n) K) :
    ∃ (c : Fin 5 → K) (v : Fin 5 → Fin m → Matrix (Fin n) (Fin n) K),
      ∑ i : Fin 5, c i • FreeAlgebra.lift K (v i) (FreeAlgebra.ι K j) = A := by
  refine ⟨![1, 0, 0, 0, 0], fun _ _ ↦ A, ?_⟩
  simp [Fin.sum_univ_five]

/-- For `2 ≤ n`, the generator polynomial `FreeAlgebra.ι K j` is not scalar-valued on
`Matrix (Fin n) (Fin n) K`. -/
theorem not_isScalarValuedPoly_iota {K : Type*} [Field K] {n m : ℕ} (hn : 2 ≤ n) (j : Fin m) :
    ¬ IsScalarValuedPoly n (FreeAlgebra.ι K j) := by
  intro h
  obtain ⟨c, hc⟩ := h (fun _ ↦ Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : K))
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M ⟨0, by omega⟩ ⟨1, by omega⟩) hc
  simp at hentry

/-- Over a characteristic-zero field `K`, for `1 ≤ n`, `FreeAlgebra.ι K j` is not cyclically
equivalent to any polynomial identity of `Matrix (Fin n) (Fin n) K`. -/
theorem not_isCyclicallyEquivalent_pi_iota {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (hn : 1 ≤ n) (j : Fin m) :
    ∀ q : FreeAlgebra K (Fin m),
      Algebra.SatisfiesPoly K (Matrix (Fin n) (Fin n) K) q →
      ¬ FreeAlgebra.IsCyclicallyEquivalent (FreeAlgebra.ι K j) q := by
  intro q hq hcyc
  have htr := trace_lift_eq_of_isCyclicallyEquivalent hcyc (fun _ ↦ (1 : Matrix (Fin n) (Fin n) K))
  rw [hq _, Matrix.trace_zero, FreeAlgebra.lift_ι_apply, Matrix.trace_one, Fintype.card_fin] at htr
  exact Nat.cast_ne_zero.mpr (by omega) htr

/-- **Base case 2 (`4`-square decomposition in `M₂(K)`)**: over any commutative ring `K`, every
`2 × 2` matrix `A` is a `K`-linear combination of `4` squares (`(a₀₀ - a₀₁) E₀₀² +
(a₁₁ - a₁₀) E₁₁² + a₀₁ (E₀₀ + E₀₁)² + a₁₀ (E₁₁ + E₁₀)² = A`). -/
theorem exists_linear_comb_four_sq_fin_two {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) :
    ∃ (c : Fin 4 → K) (v : Fin 4 → Fin 1 → Matrix (Fin 2) (Fin 2) K),
      ∑ i : Fin 4, c i • FreeAlgebra.lift K (v i) (FreeAlgebra.ι K 0 ^ 2) = A := by
  let E00 : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 0 1
  let E01 : Matrix (Fin 2) (Fin 2) K := Matrix.single 0 1 1
  let E10 : Matrix (Fin 2) (Fin 2) K := Matrix.single 1 0 1
  let E11 : Matrix (Fin 2) (Fin 2) K := Matrix.single 1 1 1
  let B : Fin 4 → Matrix (Fin 2) (Fin 2) K := ![E00, E11, E00 + E01, E11 + E10]
  let c : Fin 4 → K := ![A 0 0 - A 0 1, A 1 1 - A 1 0, A 0 1, A 1 0]
  refine ⟨c, fun i _ ↦ B i, ?_⟩
  have hsq : ∀ i : Fin 4,
      FreeAlgebra.lift K (fun _ : Fin 1 ↦ B i) (FreeAlgebra.ι K 0 ^ 2) = B i ^ 2 := fun i ↦ by
    simp
  simp_rw [hsq]
  ext p q
  rw [Fin.sum_univ_four]
  fin_cases p <;> fin_cases q <;>
    simp [B, c, E00, E01, E10, E11, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Base case 2 (`5`-square decomposition in `M₂(K)`)**: over any commutative ring `K` (for
instance `ℂ`), every `2 × 2` matrix `A` is a `5`-term `K`-linear combination of evaluations of
`FreeAlgebra.ι K 0 ^ 2`. -/
theorem exists_linear_comb_five_sq_fin_two {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) :
    ∃ (c : Fin 5 → K) (v : Fin 5 → Fin 1 → Matrix (Fin 2) (Fin 2) K),
      ∑ i : Fin 5, c i • FreeAlgebra.lift K (v i) (FreeAlgebra.ι K 0 ^ 2) = A := by
  obtain ⟨c4, v4, h4⟩ := exists_linear_comb_four_sq_fin_two A
  refine ⟨Fin.snoc c4 0, Fin.snoc v4 0, ?_⟩
  rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_smul, add_zero]
  simpa [Fin.snoc_castSucc] using h4

/-- The square polynomial `FreeAlgebra.ι K 0 ^ 2` is not scalar-valued on `M₂(K)`. -/
theorem not_isScalarValuedPoly_sq_fin_two {K : Type*} [Field K] :
    ¬ IsScalarValuedPoly 2 (FreeAlgebra.ι K (0 : Fin 1) ^ 2) := by
  intro h
  obtain ⟨c, hc⟩ := h (fun _ ↦ Matrix.single 0 0 1)
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hc
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hc
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  exact one_ne_zero (h00.trans h11.symm)

/-- Over any characteristic-zero field `K`, `FreeAlgebra.ι K 0 ^ 2` is not cyclically equivalent
to any polynomial identity of `M₂(K)`. -/
theorem not_isCyclicallyEquivalent_pi_sq_fin_two {K : Type*} [Field K] [CharZero K] :
    ∀ q : FreeAlgebra K (Fin 1),
      Algebra.SatisfiesPoly K (Matrix (Fin 2) (Fin 2) K) q →
      ¬ FreeAlgebra.IsCyclicallyEquivalent (FreeAlgebra.ι K (0 : Fin 1) ^ 2) q := by
  intro q hq hcyc
  have htr := trace_lift_eq_of_isCyclicallyEquivalent hcyc (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) K))
  rw [hq _, Matrix.trace_zero, map_pow, FreeAlgebra.lift_ι_apply, one_pow, Matrix.trace_one,
    Fintype.card_fin] at htr
  exact (by norm_num : (2 : K) ≠ 0) htr

end BaseCases

section Sharpness

/-- **Sharpness counterexample 1 (scalar-valued part)**: over any field `K`, the commutator square
`FreeAlgebra.commutatorPoly K ^ 2` is scalar-valued on `Matrix (Fin 2) (Fin 2) K` by the `2 × 2`
traceless Cayley--Hamilton identity `⁅A, B⁆ ^ 2 = -(⁅A, B⁆.det • 1)`. -/
theorem isScalarValuedPoly_commutatorPoly_sq_fin_two {K : Type*} [Field K] :
    IsScalarValuedPoly 2 (FreeAlgebra.commutatorPoly K ^ 2) := by
  intro v
  refine ⟨-(⁅v 0, v 1⁆.det), ?_⟩
  rw [map_pow, FreeAlgebra.lift_commutatorPoly, ← Ring.lie_def,
    Matrix.sq_lie_eq_neg_det_smul_one_fin_two, neg_smul]

/-- **Sharpness counterexample 1 (non-PI-cyclic part)**: over `ℂ`,
`FreeAlgebra.commutatorPoly ℂ ^ 2` is not cyclically equivalent to any polynomial identity of
`M₂(ℂ)`, witnessed by `tr([diag(1, -1), swap]²) = -8 ≠ 0`. -/
theorem not_isCyclicallyEquivalent_pi_commutatorPoly_sq_fin_two_complex :
    ∀ q : FreeAlgebra ℂ (Fin 2),
      Algebra.SatisfiesPoly ℂ (Matrix (Fin 2) (Fin 2) ℂ) q →
      ¬ FreeAlgebra.IsCyclicallyEquivalent (FreeAlgebra.commutatorPoly ℂ ^ 2) q := by
  intro q hq hcyc
  let v : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![!![1, 0; 0, -1], !![0, 1; 1, 0]]
  have htr := trace_lift_eq_of_isCyclicallyEquivalent hcyc v
  rw [hq v, Matrix.trace_zero, map_pow, FreeAlgebra.lift_commutatorPoly] at htr
  have hcalc : ((v 0 * v 1 - v 1 * v 0) ^ 2).trace = (-8 : ℂ) := by
    simp [v, sq, Matrix.trace_fin_two]
    norm_num
  rw [hcalc] at htr
  norm_num at htr

/-- **Sharpness counterexample 1 (failure of spanning)**: over `ℂ`, `Matrix.single 0 1 1` is not a
finite `ℂ`-linear combination of evaluations of `FreeAlgebra.commutatorPoly ℂ ^ 2` on `M₂(ℂ)`
(and in particular not a `5`-term combination). -/
theorem not_exists_linear_comb_commutatorPoly_sq_fin_two_complex :
    ¬ ∃ (k : ℕ) (c : Fin k → ℂ) (v : Fin k → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ∑ i : Fin k, c i • FreeAlgebra.lift ℂ (v i) (FreeAlgebra.commutatorPoly ℂ ^ 2) =
        Matrix.single 0 1 1 := by
  rintro ⟨k, c, v, hsum⟩
  have h01 : ∀ i : Fin k,
      (FreeAlgebra.lift ℂ (v i) (FreeAlgebra.commutatorPoly ℂ ^ 2)) 0 1 = 0 := by
    intro i
    obtain ⟨r, hr⟩ := isScalarValuedPoly_commutatorPoly_sq_fin_two (v i)
    rw [hr]
    simp
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hsum
  rw [Matrix.sum_apply] at hentry
  simp_rw [Matrix.smul_apply, h01, smul_zero, Finset.sum_const_zero] at hentry
  simp at hentry

/-- `5`-term specialization of `Matrix.not_exists_linear_comb_commutatorPoly_sq_fin_two_complex`,
showing that `¬ Matrix.IsScalarValuedPoly` cannot be omitted from Brešar–Šemrl Corollary 4.5. -/
theorem not_exists_linear_comb_five_commutatorPoly_sq_fin_two_complex :
    ¬ ∃ (c : Fin 5 → ℂ) (v : Fin 5 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ∑ i : Fin 5, c i • FreeAlgebra.lift ℂ (v i) (FreeAlgebra.commutatorPoly ℂ ^ 2) =
        Matrix.single 0 1 1 := fun ⟨c, v, h⟩ ↦
  not_exists_linear_comb_commutatorPoly_sq_fin_two_complex ⟨5, c, v, h⟩

/-- **Sharpness counterexample 2 (non-scalar part)**: over any field `K`,
`FreeAlgebra.commutatorPoly K` is not scalar-valued on `M₂(K)`, witnessed by
`[E₀₀, E₀₁] = E₀₁`. -/
theorem not_isScalarValuedPoly_commutatorPoly_fin_two {K : Type*} [Field K] :
    ¬ IsScalarValuedPoly 2 (FreeAlgebra.commutatorPoly K) := by
  intro h
  let v : Fin 2 → Matrix (Fin 2) (Fin 2) K := ![Matrix.single 0 0 1, Matrix.single 0 1 1]
  obtain ⟨c, hc⟩ := h v
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 1) hc
  simp [v] at hentry

/-- **Sharpness counterexample 2 (cyclic-to-PI part)**: `FreeAlgebra.commutatorPoly R` is
cyclically equivalent to `0` (a polynomial identity of every matrix algebra). -/
theorem isCyclicallyEquivalent_commutatorPoly_zero (R : Type*) [CommRing R] :
    FreeAlgebra.IsCyclicallyEquivalent (FreeAlgebra.commutatorPoly R) 0 := by
  rw [FreeAlgebra.isCyclicallyEquivalent_iff, sub_zero]
  exact FreeAlgebra.commutatorPoly_mem_commutatorSpan

/-- **Sharpness counterexample 2 (failure of spanning)**: over `ℂ`, the identity matrix
`1 : Matrix (Fin 2) (Fin 2) ℂ` is not a finite `ℂ`-linear combination of evaluations of
`FreeAlgebra.commutatorPoly ℂ` on `M₂(ℂ)`. -/
theorem not_exists_linear_comb_commutatorPoly_fin_two_complex :
    ¬ ∃ (k : ℕ) (c : Fin k → ℂ) (v : Fin k → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ∑ i : Fin k, c i • FreeAlgebra.lift ℂ (v i) (FreeAlgebra.commutatorPoly ℂ) = 1 := by
  rintro ⟨k, c, v, hsum⟩
  have htr : ∀ i : Fin k,
      (FreeAlgebra.lift ℂ (v i) (FreeAlgebra.commutatorPoly ℂ)).trace = 0 := fun i ↦ by
    rw [FreeAlgebra.lift_commutatorPoly, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have htrace := congrArg Matrix.trace hsum
  rw [Matrix.trace_sum] at htrace
  simp_rw [Matrix.trace_smul, htr, smul_zero, Finset.sum_const_zero] at htrace
  simp [Matrix.trace_one] at htrace

/-- `5`-term specialization of `Matrix.not_exists_linear_comb_commutatorPoly_fin_two_complex`,
showing that the non-cyclic-equivalence-to-PI hypothesis cannot be omitted from Brešar–Šemrl
Corollary 4.5. -/
theorem not_exists_linear_comb_five_commutatorPoly_fin_two_complex :
    ¬ ∃ (c : Fin 5 → ℂ) (v : Fin 5 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ∑ i : Fin 5, c i • FreeAlgebra.lift ℂ (v i) (FreeAlgebra.commutatorPoly ℂ) = 1 :=
  fun ⟨c, v, h⟩ ↦ not_exists_linear_comb_commutatorPoly_fin_two_complex ⟨5, c, v, h⟩

end Sharpness

end Matrix
